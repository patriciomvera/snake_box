import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit112466
namespace Cert112466
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert112466
namespace Q7.Orbit112466
open Cert112466
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s36073 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260753) (lf 87970996813846) (lf 155653)) (node (lf 88858040197222780681601030) (lf 1144039658738401380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027391120) (lf 1080980466318344246) (lf 14027391120) (lf 14027391120)) (node (lf 811051) (lf 1022431474152505358) (lf 811051) (lf 811051))) (node (node (lf 1646745) (lf 3416479) (lf 8117540257918819696672) (lf 1646745)) (node (lf 34637904994319) (lf 9298113870836938735660) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441748119) (lf 9298276008120105762874) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085497268139327664) (lf 15235055652) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10134659219) (lf 12080685152) (lf 8191345265104976052286) (lf 10134659219)) (node (lf 1482905) (lf 954858784151945262) (lf 1482905) (lf 1482905)) (node (lf 1810525) (lf 1144030862041055310) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164312) (lf 16846094424) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832378005) (lf 15301910628) (lf 14832378005) (lf 14832378005)) (node (lf 125908377215173) (lf 16644472952) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132933) (lf 8855473100950141190230) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244303) (lf 7010483402019495477262) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3391835) (lf 7969876227838769135638) (lf 1204359)) (node (lf 11342766245) (lf 810743601981407276) (lf 11342766245) (lf 11342766245)) (node (lf 14295916691) (lf 1080989262411497526) (lf 14295916691) (lf 14295916691)) (node (lf 1663147) (lf 15234924564) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 94566925910060) (lf 127554355527716) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 1144008871808598060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798002144061571222) (lf 125358553464916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007219) (lf 1022431476434206768) (lf 2007219) (lf 2007219))) (node (node (lf 14295408787) (lf 8926117942) (lf 8117540284307098763344) (lf 14295408787)) (node (lf 105015911276699) (lf 8855401021365870575662) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 138546787385422) (lf 69825498701911) (lf 69825498701911)) (node (lf 1007707) (lf 7231790286609372577804) (lf 1007707) (lf 1007707))) (node (node (lf 4228128783) (lf 117656670355534) (lf 4228128783) (lf 4228128783)) (node (lf 8486466154191170060422) (lf 1080983769416859738) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 9298239996915272777818) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277089) (lf 8117423154432903200782) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3408231) (lf 8117288053041151606810) (lf 1351813)) (node (lf 3959775267) (lf 1144013272942362668) (lf 3959775267) (lf 3959775267)) (node (lf 102762974726248130400632900) (lf 131953878499386) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1957999) (lf 124804905009178) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 1144008872278605868) (lf 1044931877553012784) (lf 783705509597364358)) (node (lf 11879686313) (lf 1135006073821823022) (lf 11879686313) (lf 11879686313)) (node (lf 136903762043093) (lf 126458467762266) (lf 136903762043093) (lf 136903762043093)) (node (lf 8389566565) (lf 1022424880303865918) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797335) (lf 138546787041287) (lf 127558247841886) (lf 2214797335)) (node (lf 8523341883) (lf 8855473078959908634670) (lf 8523341883) (lf 8523341883)) (node (lf 139652943790294) (lf 9150566961834990714964) (lf 139652943790294) (lf 139652943790294)) (node (lf 1139548161054703836) (lf 104463000387596) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1318945) (lf 1026937269984591879) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 1144046258828066928) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227529) (lf 9371981942711529554020) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260721) (lf 7010438369321756573716) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598041) (lf 3391859) (lf 127553684439066) (lf 598041)) (node (lf 33538124849165) (lf 125355869110316) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510330671253) (lf 963872581281824826) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718383) (lf 1022435873407041568) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715087) (lf 1035923580867362862) (lf 13288128572) (lf 10805715087)) (node (lf 12550824083) (lf 837765194645454894) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961290) (lf 131956831289446) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147479) (lf 15235334214) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 1116994971229945914) (lf 6107389979) (lf 6107389979)) (node (lf 13356277955) (lf 12483723322) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517712) (lf 9298239993616737894484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3416479) (lf 7674521152677973508110) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 125351037239303) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535523106831) (lf 15435874358) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803273) (lf 1022413881831981068) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 118757188632596) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3424597) (lf 7010555464011580047382) (lf 548871)) (node (lf 783718705347707014) (lf 1117019160485757030) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 131955422724240) (lf 1135024762163740726) (lf 131955422724240) (lf 131955422724240)) (node (lf 1941731) (lf 16845488142) (lf 1941731) (lf 1941731))) (node (node (lf 1006739467) (lf 3539325) (lf 120957017227296) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 8855401020266358947884) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415303) (lf 14362001486) (lf 135804250415303) (lf 135804250415303)) (node (lf 958515) (lf 1130507971215212582) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 125356406268004) (lf 114362363281476) (lf 10403111059)) (node (lf 2039977) (lf 1116988373153202222) (lf 2039977) (lf 2039977)) (node (lf 68725987057749) (lf 1135024762163740750) (lf 68725987057749) (lf 68725987057749)) (node (lf 1693419988264484952) (lf 1044959923018727518) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 990879889287708812) (lf 16107217008) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1026937276495052932) (lf 12080382030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 9372062999808240975958) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277077) (lf 8191075022739054264334) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3539291) (lf 7969930271034297679894) (lf 1335435)) (node (lf 11879653541) (lf 8043564137036567134252) (lf 11879653541) (lf 11879653541)) (node (lf 14698569923) (lf 1135039055815114806) (lf 14698569923) (lf 14698569923)) (node (lf 8389533805) (lf 1022407285433204758) (lf 8389533805) (lf 8389533805))) (node (node (lf 1206973497100812292) (lf 94567060324396) (lf 7231979452087373643814) (lf 1206973497100812292)) (node (lf 62125695688749) (lf 9371981911925203976236) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777753) (lf 138552693194836) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 11811971120) (lf 2023603) (lf 2023603))) (node (node (lf 14295670933) (lf 119855693643830) (lf 8191345275000580702288) (lf 14295670933)) (node (lf 1126004372998013082) (lf 8486484154289517969454) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8523620447) (lf 1135033558256894030) (lf 8523620447) (lf 8523620447)) (node (lf 2056411) (lf 8191029985643268849676) (lf 2056411) (lf 2056411))) (node (node (lf 4228079639) (lf 125353386082382) (lf 4228079639) (lf 4228079639)) (node (lf 4899528773) (lf 131953475846240) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 1035953265466703968) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 107761669537806) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3539303) (lf 7010555466210603302938) (lf 319495)) (node (lf 12550774955) (lf 1144008871808253996) (lf 12550774955) (lf 12550774955)) (node (lf 121510599237843) (lf 954865381221711930) (lf 121510599237843) (lf 121510599237843)) (node (lf 7584210991) (lf 1022435873004388378) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 95666571755566) (lf 108863462883376) (lf 1187857)) (node (lf 132503030833297) (lf 95662746550318) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762026697) (lf 139652607492186) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712114405) (lf 12751495230) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972959257) (lf 12483354682) (lf 5972959257) (lf 5972959257)) (node (lf 8523341871) (lf 9372026949020989390894) (lf 8523341871) (lf 8523341871)) (node (lf 17047478486) (lf 1117009263874277460) (lf 17047478486) (lf 17047478486)) (node (lf 14093884496544902398014) (lf 122055186694156) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1319065) (lf 981902375437156438) (lf 1319065) (lf 1319065)) (node (lf 15638012101) (lf 954865381221548086) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642281) (lf 9298240003512342544486) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473719) (lf 87970862596116) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1187975) (lf 3539315) (lf 96767761055776) (lf 1187975)) (node (lf 97318390243469) (lf 138550008840236) (lf 97318390243469) (lf 97318390243469)) (node (lf 9002984002601856041108) (lf 8855419042361449857082) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510992464) (lf 15235022880) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456909) (lf 1116988374025961518) (lf 14764703804) (lf 11879456909)) (node (lf 99517816152213) (lf 9371783754641110941742) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825607806998102042) (lf 136355548954736) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800631) (lf 1022439175163199568) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698111115) (lf 1089614) (lf 14698111115) (lf 14698111115)) (node (lf 14161600707) (lf 1026922981702271034) (lf 14161600707) (lf 14161600707)) (node (lf 12986944727638820388896) (lf 981902372954128470) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3383707) (lf 8559964868217642598414) (lf 3383707) (lf 3383707))) (node (node (lf 125906229436579) (lf 131950321729632) (lf 125906229436579) (lf 125906229436579)) (node (lf 100949364644900102929465414) (lf 17046683702) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855486620552901755048) (lf 1022431474018287628) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260741) (lf 6493947550754970746902) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3473751) (lf 936831191234347030) (lf 286739)) (node (lf 1035923583015338118) (lf 1135039056553410672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5704933443) (lf 1135026961187029046) (lf 5704933443) (lf 5704933443)) (node (lf 1958115) (lf 1022413882368851988) (lf 1958115) (lf 1958115))) (node (node (lf 1812062219) (lf 3441023) (lf 7010510435711887654948) (lf 1812062219)) (node (lf 105015240155279) (lf 8486484153190006341676) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976631447) (lf 15435874382) (lf 122609976631447) (lf 122609976631447)) (node (lf 811091) (lf 1022435873809694758) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 136351522529400) (lf 122058944790596) (lf 14161240211)) (node (lf 34638710399027) (lf 8043735274921919152174) (lf 34638710399027) (lf 34638710399027)) (node (lf 16980353237) (lf 1080983764853276750) (lf 16980353237) (lf 16980353237)) (node (lf 16712130777) (lf 15571116136) (lf 16712130777) (lf 16712130777))) (node (node (lf 120957017686156) (lf 16643981319) (lf 120957017686156) (lf 120957017686156)) (node (lf 98530627489893313900199942) (lf 1026937275353432148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003056068993060733092) (lf 1117012562409160794) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277079) (lf 91268994875406) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3440993) (lf 8560262110191096102934) (lf 1597603)) (node (lf 15637815465) (lf 98967589666860) (lf 15637815465) (lf 15637815465)) (node (lf 51133264076883) (lf 1144052852273938486) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389500973) (lf 972859989528608790) (lf 8389500973) (lf 8389500973))) (node (node (lf 11610988683) (lf 94566926254124) (lf 7969885243834116915238) (lf 11610988683)) (node (lf 11216124826914795094032) (lf 837768498414829614) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287332425) (lf 125358687682646) (lf 53332287332425) (lf 53332287332425)) (node (lf 1859795) (lf 124807857881148) (lf 1859795) (lf 1859795))) (node (node (lf 5838921751) (lf 126452763508790) (lf 127557308317776) (lf 5838921751)) (node (lf 173726931304492) (lf 1035923578652721198) (lf 173726931304492) (lf 173726931304492)) (node (lf 69825364451407) (lf 1144052852273938510) (lf 69825364451407) (lf 69825364451407)) (node (lf 14020088513050675347548) (lf 6125057699778824273932) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6375858203) (lf 136348502523982) (lf 6375858203) (lf 6375858203)) (node (lf 5436416069) (lf 1080989266974998628) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 1080990361923141728) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 114358739402766) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1368199) (lf 3539307) (lf 7969849208440028119066) (lf 1368199)) (node (lf 11745452171) (lf 8855274919476792344620) (lf 11745452171) (lf 11745452171)) (node (lf 121510330785941) (lf 1080966172667134010) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523735119) (lf 1022407286104293408) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 11678048302) (lf 120958090969136) (lf 5435957263)) (node (lf 1466419) (lf 95663954509870) (lf 1466419) (lf 1466419)) (node (lf 1117012018962530456) (lf 16643981408) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 16980549845) (lf 1044959921273897028) (lf 16980549845) (lf 16980549845))) (node (node (lf 14563877015) (lf 963872583764852794) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866543) (lf 102266661453878) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690051105) (lf 8855464092651374805076) (lf 53332690051105) (lf 53332690051105)) (node (lf 140203773386943) (lf 7010429358823966933006) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11476967587) (lf 1117010364258517078) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1135009369000722486) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 124805308178464) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440955) (lf 7969786154746709934100) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187973) (lf 3424633) (lf 8117423164328507850784) (lf 1187973)) (node (lf 1062946280693907620) (lf 94564443078700) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775720983) (lf 1035930175722487866) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507191877809) (lf 124805576097828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 1144009971924451374) (lf 7969885257028256448574) (lf 14027202705)) (node (lf 1098977826827436180) (lf 119858445107246) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510733439131) (lf 139654620758136) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114800375) (lf 15235416144) (lf 17114800375) (lf 17114800375))) (node (node (lf 981886983751221386) (lf 14227767303) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042054213) (lf 1474638) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892579) (lf 9298140915524447191126) (lf 1892579) (lf 1892579)) (node (lf 3260681) (lf 7010456380421731205134) (lf 3260681) (lf 3260681))) (node (node (lf 6641602578041397330052) (lf 138547525812320) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712209) (lf 126450682937398) (lf 1712209) (lf 1712209)) (node (lf 909421) (lf 1044959917515800588) (lf 909421) (lf 909421)) (node (lf 3293511) (lf 8117261029244364079126) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 8117423158830949711894) (lf 1204357)) (node (lf 7046766631) (lf 1144050653720461432) (lf 7046766631) (lf 7046766631)) (node (lf 6107586579) (lf 131948912312374) (lf 6107586579) (lf 6107586579)) (node (lf 1859787) (lf 1022431474555158548) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 783720902088310828) (lf 11006345252) (lf 13624254603)) (node (lf 131403384938639) (lf 1035922479141093420) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804653068439) (lf 17046683726) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023669) (lf 16845684774) (lf 2023669) (lf 2023669))) (node (node (lf 10182981044251920580612) (lf 102263507337270) (lf 118760544075846) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 9150539919346505515054) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034767) (lf 125351037239374) (lf 53332690034767) (lf 53332690034767)) (node (lf 1121531563521933528) (lf 7010402336126691033100) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375612443) (lf 16912449543) (lf 6375612443) (lf 6375612443)) (node (lf 127008023060679) (lf 1080981570393604182) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 9150612001129799385178) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490079) (lf 855761998687207438) (lf 3490079) (lf 3490079)))) (node (node (node (lf 303109) (lf 3391845) (lf 122055857782806) (lf 303109)) (node (lf 3959791659) (lf 98967590010924) (lf 3959791659) (lf 3959791659)) (node (lf 51133264076821) (lf 119859250413626) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980484325) (lf 15234940950) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723147) (lf 1080958477629521964) (lf 8191345251910836518950) (lf 5301723147)) (node (lf 11879702697) (lf 98967724228654) (lf 11879702697) (lf 11879702697)) (node (lf 103972048106303450790821912) (lf 138552827412566) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2007157) (lf 124809468690492) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 136348368306230) (lf 122060286967896) (lf 963853893275631750)) (node (lf 4228341815) (lf 8486529190285791756334) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 8855401042256591503444) (lf 6376054863) (lf 6376054863)) (node (lf 1139548161054703836) (lf 8560081960708442816524) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6375858191) (lf 963886877416013908) (lf 6375858191) (lf 6375858191)) (node (lf 7047094345) (lf 1080990366486626406) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642343) (lf 1144046255204073568) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506479) (lf 120955809267726) (lf 3506479) (lf 3506479)))) (node (node (node (lf 204817) (lf 3441009) (lf 114359544709146) (lf 204817)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 121510599237781) (lf 7896161328929044070458) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114734831) (lf 1022421579755667488) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 95663954444293) (lf 972881979022753852) (lf 3288604689)) (node (lf 12550840499) (lf 102266258800686) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 131956697071716) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 1022435875957178438) (lf 16443416757) (lf 16443416757))) (node (node (lf 1319065) (lf 1035930177802911802) (lf 1319065) (lf 1319065)) (node (lf 12819243169) (lf 12080382006) (lf 12819243169) (lf 12819243169)) (node (lf 53332555800657) (lf 8855473099850629562452) (lf 53332555800657) (lf 53332555800657)) (node (lf 1148555359906676926) (lf 6124994650483552600078) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013887651) (lf 1117012562409111559) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 14362001462) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388489) (lf 1022401787203895308) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244349) (lf 104463537258516) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1253521) (lf 3187075) (lf 7969930276531855818784) (lf 1253521)) (node (lf 1062946280693858444) (lf 8043735273822407524396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215052822) (lf 8855464078357723643962) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1085498367919587504) (lf 1022435873675477028) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812111379) (lf 1474693) (lf 8117540274411494113342) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 131953073193006) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675162) (lf 116554675683406) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783959) (lf 1022439175700070488) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403094669) (lf 14630821978) (lf 10403094669) (lf 10403094669)) (node (lf 11953940565910847266820) (lf 1474656) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 57731139018789) (lf 1080981565830070358) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244301) (lf 8191048001141289992206) (lf 3244301) (lf 3244301))) (node (node (lf 8412526040113757855876) (lf 1117018060839911524) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12396644407632502259728) (lf 139646433083446) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 909411) (lf 1022401787338113038) (lf 909411) (lf 909411)) (node (lf 3457359) (lf 7010483406417541988374) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 6125057705276382412822) (lf 90119)) (node (lf 88859811084653856798556166) (lf 1080990363332509798) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131955422724240) (lf 117654187327542) (lf 131955422724240) (lf 131955422724240)) (node (lf 614443) (lf 1022438071222370318) (lf 614443) (lf 614443))) (node (node (lf 1646761) (lf 3441021) (lf 8191327234213792120864) (lf 1646761)) (node (lf 34637770711055) (lf 9371900847131911159852) (lf 34637770711055) (lf 34637770711055)) (node (lf 122610110881991) (lf 9372062984415078187066) (lf 122610110881991) (lf 122610110881991)) (node (lf 974965) (lf 16845668388) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 125356405981189) (lf 120959030493246) (lf 10403094675)) (node (lf 2039989) (lf 95663954706478) (lf 2039989) (lf 2039989)) (node (lf 53332555817045) (lf 981902372551442510) (lf 53332555817045) (lf 53332555817045)) (node (lf 1693419988264583272) (lf 14764761180) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14832377997) (lf 15301927012) (lf 14832377997) (lf 14832377997)) (node (lf 954873085387358340) (lf 16912908412) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130307766132901) (lf 9150666042126304673878) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178773) (lf 7674566188674247294990) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3440987) (lf 8191237156723686408214) (lf 1335431)) (node (lf 11879653543) (lf 783720896786710572) (lf 11879653543) (lf 11879653543)) (node (lf 14698602707) (lf 1144039658134208566) (lf 14698602707) (lf 14698602707)) (node (lf 9224444023323630321834) (lf 16845537300) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624369291) (lf 837764097616855084) (lf 96768163708966) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 8486529189186280128556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076770979996205891734) (lf 126458065109076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056439) (lf 1022435874480783408) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283283) (lf 9060335670) (lf 8191327260602071187536) (lf 117110136283283)) (node (lf 105015911211163) (lf 9298122879135705120814) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338135) (lf 139646433230926) (lf 6510338135) (lf 6510338135)) (node (lf 1007675) (lf 7674512144379207122956) (lf 1007675) (lf 1007675))) (node (node (lf 6375612431) (lf 117656804573262) (lf 6375612431) (lf 6375612431)) (node (lf 1035945575462789254) (lf 1135026964945403994) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 131407143297191) (lf 9298276025712291807322) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 8191210130727875624974) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3424615) (lf 8191075029336124031002) (lf 1613957)) (node (lf 3959775243) (lf 11543167020) (lf 3959775243) (lf 3959775243)) (node (lf 102762089264516544363790356) (lf 136351925076026) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211047) (lf 1022421579353014298) (lf 7584211047) (lf 7584211047))) (node (node (lf 79174434898054) (lf 98967724531758) (lf 11811651632) (lf 79174434898054)) (node (lf 132503030833321) (lf 1144013273076580398) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441764505) (lf 131956025983066) (lf 119311441764505) (lf 119311441764505)) (node (lf 8389566549) (lf 972881979761164350) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893719) (lf 138547525812278) (lf 5972893719) (lf 5972893719)) (node (lf 4228309039) (lf 9150620984139798331438) (lf 4228309039) (lf 4228309039)) (node (lf 14967062742) (lf 1026937269984690260) (lf 14967062742) (lf 14967062742)) (node (lf 2089087) (lf 108861046964236) (lf 2089087) (lf 2089087))) (node (node (lf 6509830169) (lf 1117009264746889300) (lf 6509830169) (lf 6509830169)) (node (lf 15638012103) (lf 1144052855897833596) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227497) (lf 9298240002412830916708) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309873) (lf 7969669061156398088212) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3424627) (lf 90170691190816) (lf 598057)) (node (lf 97318390292645) (lf 126455380754476) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406084) (lf 8855401027962940342330) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974385) (lf 1022438072430329888) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 1080959575597105157) (lf 13959299132) (lf 11879456911)) (node (lf 837768498751226002) (lf 8855274920576303972398) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 104576584825608357357961242) (lf 136354877866086) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147447) (lf 16845946950) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 1135009369605242938) (lf 12550627475) (lf 12550627475)) (node (lf 13624713411) (lf 102266661617722) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517664) (lf 9372026969911710318676) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3482023) (lf 7969669057857863204878) (lf 3482023) (lf 3482023))) (node (node (lf 10773348921001831055364) (lf 125353386082400) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 52232238784527) (lf 16107044918) (lf 52232238784527) (lf 52232238784527)) (node (lf 136905372803241) (lf 124803965485068) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178821) (lf 120956211920916) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 7969786155846221561878) (lf 155659)) (node (lf 8486285992611741450374) (lf 1135033558995271782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728595) (lf 119853210615862) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 1022399588717477908) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 3359103) (lf 122056528871456) (lf 1812045835)) (node (lf 97318524510351) (lf 9150548925446248644652) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441649815) (lf 14630469710) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 1022424878693253158) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 126455917879398) (lf 118760409858116) (lf 12013723795)) (node (lf 2039961) (lf 1135002771931119662) (lf 2039961) (lf 2039961)) (node (lf 139103053766869) (lf 1144031961552699470) (lf 139103053766869) (lf 139103053766869)) (node (lf 1693419988130267224) (lf 14898978910) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 120957017735316) (lf 16107233392) (lf 120957017735316) (lf 120957017735316)) (node (lf 1026937276696404100) (lf 131953475846222) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9003074085041039229124) (lf 9372081014206750490710) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293461) (lf 87970459942926) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3318163) (lf 8191291199919214952470) (lf 1597579)) (node (lf 1384613) (lf 783720899605282860) (lf 1384613) (lf 1384613)) (node (lf 14698569875) (lf 1144046255204073526) (lf 14698569875) (lf 14698569875)) (node (lf 7584194605) (lf 1022413882503069718) (lf 7584194605) (lf 7584194605))) (node (node (lf 1206988890263601156) (lf 954857687928700972) (lf 8117423167627042734118) (lf 1206988890263601156)) (node (lf 62125695672337) (lf 9298276000423524368428) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348821) (lf 139652204838996) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056419) (lf 15235153968) (lf 2056419) (lf 2056419))) (node (node (lf 7822230218758660702340) (lf 8926265398) (lf 8560280156475442823248) (lf 7822230218758660702340)) (node (lf 1126002723126591642) (lf 8855419035764380090414) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909938767) (lf 1135039055815114830) (lf 52232909938767) (lf 52232909938767)) (node (lf 2056379) (lf 82472767504396) (lf 2056379) (lf 2056379))) (node (node (lf 6375563287) (lf 126452897726542) (lf 6375563287) (lf 6375563287)) (node (lf 5436416071) (lf 138550545711200) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 1080989262411497568) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162407) (lf 108861181181966) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3309929) (lf 96767358402586) (lf 581639)) (node (lf 11611234443) (lf 102266124582956) (lf 11611234443) (lf 11611234443)) (node (lf 119311307530437) (lf 963872580610670650) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523735143) (lf 1022438072027676698) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 837765197128482862) (lf 114361021104176) (lf 1140973581)) (node (lf 16174686377) (lf 954858784151748654) (lf 16174686377) (lf 16174686377)) (node (lf 136903762026649) (lf 15301640288) (lf 136903762026649) (lf 136903762026649)) (node (lf 16712114389) (lf 15235268670) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893333) (lf 102263507501114) (lf 10268893333) (lf 10268893333)) (node (lf 12819325103) (lf 9298276001523035996206) (lf 12819325103) (lf 12819325103)) (node (lf 139652943790294) (lf 1135023662652194900) (lf 139652943790294) (lf 139652943790294)) (node (lf 14093884496544365527102) (lf 127552744914956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1319057) (lf 117656670437462) (lf 1319057) (lf 1319057)) (node (lf 14564335817) (lf 981886979388424246) (lf 14564335817) (lf 14564335817)) (node (lf 108807751488355205487591464) (lf 9372026979807314968678) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522871) (lf 7231862348601457147924) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253511) (lf 3252619) (lf 855771894291857440) (lf 1253511)) (node (lf 130304007577741) (lf 139649520484396) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 9150566947541339553850) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992432) (lf 16845635616) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940557) (lf 1116988374160179246) (lf 14898937916) (lf 14026940557)) (node (lf 12148056213) (lf 11677581358) (lf 12148056213) (lf 12148056213)) (node (lf 122610379350227) (lf 138554572243056) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986798679) (lf 1130525566220091472) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698373275) (lf 1105998) (lf 14698373275) (lf 14698373275)) (node (lf 14161633475) (lf 1080966177230815290) (lf 14161633475) (lf 14161633475)) (node (lf 827491) (lf 8412697199984778100822) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 82472901722126) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 131950455947360) (lf 99517413531813) (lf 99517413531813)) (node (lf 100949364644900102929465358) (lf 116553870327862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150634525732254580904) (lf 1022435872064864268) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 7010456384819777716246) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 10066821142) (lf 548883)) (node (lf 1384489) (lf 1144046255673950320) (lf 1384489) (lf 1384489)) (node (lf 5704933395) (lf 1144034160575987766) (lf 5704933395) (lf 5704933395)) (node (lf 2056431) (lf 124804502355988) (lf 2056431) (lf 2056431))) (node (node (lf 9597722763) (lf 3473791) (lf 8560081973902582349860) (lf 9597722763)) (node (lf 131403519221903) (lf 9150566939844758159404) (lf 131403519221903) (lf 131403519221903)) (node (lf 118211661586583) (lf 16107044942) (lf 118211661586583) (lf 118211661586583)) (node (lf 811059) (lf 1022438072832983078) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 138550545801340) (lf 127556503011396) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 954858784957300782) (lf 34638710399003) (lf 34638710399003)) (node (lf 138553297944788) (lf 1117012562409111630) (lf 138553297944788) (lf 138553297944788)) (node (lf 16712114409) (lf 16846225512) (lf 16712114409) (lf 16712114409))) (node (node (lf 2214813719) (lf 16644104312) (lf 2214813719) (lf 2214813719)) (node (lf 98531217785703672605851654) (lf 1080980470881976404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 1135026961187078234) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326231) (lf 7010555459613533536270) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 118757322850326) (lf 7158066364012550996100)) (node (lf 1908905) (lf 12081004588) (lf 1908905) (lf 1908905)) (node (lf 48933972369477) (lf 12482887738) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175177957) (lf 1022435872735952918) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021453) (lf 1026915279751708677) (lf 108862791794726) (lf 11611021453)) (node (lf 11216124826914660876304) (lf 12081020974) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526963769429) (lf 126458199326806) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859763) (lf 124808529051708) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 126452897726518) (lf 8191345279398627213400) (lf 84023517546404981246148614)) (node (lf 173731159187500) (lf 1080959575597514798) (lf 173731159187500) (lf 173731159187500)) (node (lf 6376087631) (lf 8043744303011894837332) (lf 6376087631) (lf 6376087631)) (node (lf 14020088513050675347516) (lf 90169349013516) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228046863) (lf 138547391594574) (lf 4228046863) (lf 4228046863)) (node (lf 5973286981) (lf 1117018063994028132) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 1135033558256894048) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408175) (lf 8191327224318187470862) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1630343) (lf 3285391) (lf 8191210137324945391642) (lf 1630343)) (node (lf 12550758563) (lf 9297996777246626889772) (lf 12550758563) (lf 12550758563)) (node (lf 117112149942421) (lf 1116994970222968890) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523735087) (lf 1022408385615937568) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 95666571952174) (lf 122057602613296) (lf 2214731789)) (node (lf 3959873587) (lf 1116988373153005614) (lf 3959873587) (lf 3959873587)) (node (lf 9150562459341049888920) (lf 16912449632) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980549813) (lf 15235317828) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780629) (lf 963872583899070522) (lf 10805780629) (lf 10805780629)) (node (lf 139650796044462) (lf 1474614) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690018385) (lf 9150611997831264501844) (lf 53332690018385) (lf 53332690018385)) (node (lf 1148555360443678942) (lf 81373390077966) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013838499) (lf 1135024762902249558) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 1144016568389681206) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404873) (lf 1022395190134030348) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473723) (lf 8117360107336654782484) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253509) (lf 3449251) (lf 8191210140623480274976) (lf 1253509)) (node (lf 8707655931444491223180) (lf 1035922479140945964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106488855) (lf 1080966172667281466) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 1022421580024102948) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7674638256168252850316) (lf 12080685110) (lf 108864402407486) (lf 7674638256168252850316)) (node (lf 34638307680295) (lf 11677728814) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066907) (lf 139654889193596) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130791) (lf 16846028880) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805797013) (lf 14228185172) (lf 10805797013) (lf 10805797013)) (node (lf 11953868501719538221060) (lf 14228553812) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859779) (lf 9371927891819419615318) (lf 1859779) (lf 1859779)) (node (lf 3293449) (lf 7674539167076483022862) (lf 3293449) (lf 3293449))) (node (node (lf 8412490009117514285188) (lf 1035953267547095140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 53331750412361) (lf 131948912164918) (lf 53331750412361) (lf 53331750412361)) (node (lf 893027) (lf 15234859020) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 8191048005539336503318) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 8191210135125922136086) (lf 1335429)) (node (lf 3288670245) (lf 1144050653854679160) (lf 3288670245) (lf 3288670245)) (node (lf 14430150867) (lf 136347495694390) (lf 14430150867) (lf 14430150867)) (node (lf 1859755) (lf 1022435872601735188) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 783720902222528556) (lf 7969849213937586257956) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 1080958476085887020) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804116066455) (lf 117661971955796) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056437) (lf 124806381404208) (lf 2056437) (lf 2056437))) (node (node (lf 1243039678052057092) (lf 102263641554998) (lf 120959567364166) (lf 1243039678052057092)) (node (lf 94905178124558541550600218) (lf 9298113871936450363438) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701915) (lf 126450683084878) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056315) (lf 7674485122781442850828) (lf 2056315) (lf 2056315))) (node (node (lf 2214780943) (lf 16912539772) (lf 2214780943) (lf 2214780943)) (node (lf 127008023044291) (lf 119858847809626) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 9298185953719744233562) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522847) (lf 9529950222) (lf 3522847) (lf 3522847)))) (node (node (node (lf 565253) (lf 3424613) (lf 127553416003606) (lf 565253)) (node (lf 3154468899) (lf 1026919682630516780) (lf 3154468899) (lf 3154468899)) (node (lf 48933972254741) (lf 12483035194) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906676909) (lf 16845553686) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301985295) (lf 1116987274514333740) (lf 120957419880486) (lf 5301985295)) (node (lf 11879702673) (lf 1026919682764734510) (lf 11879702673) (lf 11879702673)) (node (lf 103972048137830297584074776) (lf 139652339056726) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389599349) (lf 127558583386172) (lf 8389599349) (lf 8389599349))) (node (node (lf 117657945956486) (lf 136348502523958) (lf 127557845188696) (lf 117657945956486)) (node (lf 69823216705591) (lf 8855464071760653877294) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604055) (lf 9298122900026426048596) (lf 8523604055) (lf 8523604055)) (node (lf 139105000128748) (lf 96766418878476) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10551960982613844508694) (lf 981901276059746388) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 7047159881) (lf 1135033562015170662) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243881) (lf 1144050653250650208) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522863) (lf 122055320911886) (lf 3522863) (lf 3522863)))) (node (node (node (lf 335889) (lf 3457393) (lf 118757591285786) (lf 335889)) (node (lf 33538393350181) (lf 117659287601196) (lf 33538393350181) (lf 33538393350181)) (node (lf 134704738771141) (lf 954865382027067450) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194287) (lf 1022424878290599968) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436088337) (lf 95666572099630) (lf 1044939574134423612) (lf 5436088337)) (node (lf 12148170915) (lf 7822257252446690033710) (lf 12148170915) (lf 12148170915)) (node (lf 51133398278219) (lf 136354743648356) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298276040562678857908) (lf 1022438074980466758) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14563942553) (lf 1080966174076698682) (lf 14563942553) (lf 14563942553)) (node (lf 1450145) (lf 131953475846198) (lf 1450145) (lf 1450145)) (node (lf 53332555800609) (lf 9150621005030519259220) (lf 53332555800609) (lf 53332555800609)) (node (lf 9408965512754617893054) (lf 6493929531958414721038) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8338730055520019054755) (lf 1135026961791287386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 14630469686) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388457) (lf 1022405085738827788) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277117) (lf 107762072190996) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1384593) (lf 3219847) (lf 8117504229121800667168) (lf 1384593)) (node (lf 1433647) (lf 954857685445673004) (lf 1433647) (lf 1433647)) (node (lf 103367511432038389123694614) (lf 9371972912422530613306) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8892402629997261095088) (lf 1022438072698765348) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3422724115) (lf 1474567) (lf 8191327250706466537534) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 136351119769646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029609626) (lf 1035944469373550670) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 1044959922616074328) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832328853) (lf 14630838362) (lf 14832328853) (lf 14832328853)) (node (lf 117111478853827) (lf 15302295652) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076773038304280644) (lf 1135024762163822678) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260685) (lf 8559982882616152113166) (lf 3260685) (lf 3260685))) (node (node (lf 1368103) (lf 1117018060974129252) (lf 1368103) (lf 1368103)) (node (lf 12396716465226540187664) (lf 963886874261880886) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 909387) (lf 1022405085873045518) (lf 909387) (lf 909387)) (node (lf 3490127) (lf 7969714098252183502870) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 90170020102166) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1080990363466727526) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16107839632) (lf 1080981565829988406) (lf 16107839632) (lf 16107839632)) (node (lf 109412288176133264657432618) (lf 1044959917650018318) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7379454317793767374980) (lf 3473789) (lf 118757993938976) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 8043744281021662281772) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804653084887) (lf 9372080998813587701818) (lf 135804653084887) (lf 135804653084887)) (node (lf 958563) (lf 1022413883576811558) (lf 958563) (lf 958563))) (node (node (lf 12013707411) (lf 125356406251620) (lf 122058542137406) (lf 12013707411)) (node (lf 16711590057) (lf 1035923578652573742) (lf 16711590057) (lf 16711590057)) (node (lf 68725987057755) (lf 117654187327566) (lf 68725987057755) (lf 68725987057755)) (node (lf 1693419988264583256) (lf 15235514460) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14832279693) (lf 15436128358) (lf 14832279693) (lf 14832279693)) (node (lf 1026930679425286276) (lf 17047126142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644005) (lf 9298239994716249522262) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195157) (lf 7969714093854136991758) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3473755) (lf 7969885235038023893014) (lf 1597575)) (node (lf 1384615) (lf 6862972516317008347180) (lf 1384615) (lf 1384615)) (node (lf 14430134467) (lf 1117019159478976566) (lf 14430134467) (lf 14430134467)) (node (lf 1941613) (lf 1022401787874983958) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 11543814188) (lf 855775192826740774) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 8855464070661142249516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 131955623329876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023651) (lf 1022438073504071728) (lf 2023651) (lf 2023651))) (node (node (lf 14295441557) (lf 116557158711350) (lf 8560262142076933308496) (lf 14295441557)) (node (lf 1126004372998078634) (lf 981880382721572910) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825498701903) (lf 1035953265466703950) (lf 69825498701903) (lf 69825498701903)) (node (lf 2072827) (lf 6124994649384040972300) (lf 2072827) (lf 2072827))) (node (node (lf 6375858209) (lf 119855827861582) (lf 6375858209) (lf 6375858209)) (node (lf 1035945575395639430) (lf 125356405981280) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805189808295) (lf 9372063002007264231514) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227941) (lf 8560145012202737745934) (lf 3227941) (lf 3227941)))) (node (node (node (lf 122887) (lf 3457383) (lf 87971265249306) (lf 122887)) (node (lf 11745468587) (lf 94564442882092) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400632852) (lf 138550948364346) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523751535) (lf 1022425977399590938) (lf 8523751535) (lf 8523751535))) (node (node (lf 95667176464518) (lf 98967724548142) (lf 104465416306736) (lf 95667176464518)) (node (lf 11879686289) (lf 837765192095285294) (lf 11879686289) (lf 11879686289)) (node (lf 136903762043081) (lf 136354072559706) (lf 136903762043081) (lf 136903762043081)) (node (lf 7852564565) (lf 1022435875420307518) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797333) (lf 139646903238710) (lf 2214797333) (lf 2214797333)) (node (lf 69823216672815) (lf 9298194936729743179822) (lf 69823216672815) (lf 69823216672815)) (node (lf 139652943790294) (lf 1035944469373648980) (lf 139652943790294) (lf 139652943790294)) (node (lf 14093884496544902529118) (lf 114358605185036) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6509830161) (lf 1135023663390621780) (lf 6509830161) (lf 6509830161)) (node (lf 14027399365) (lf 12482723894) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 9372026978707803340900) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408183) (lf 8191029990041315360788) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869320014184452) (lf 3473779) (lf 91270202834976) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 131952938975276) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117540287063797563540) (lf 9150548933142830039098) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 1022439171941974048) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026940559) (lf 1080959575597105159) (lf 14496235580) (lf 14026940559)) (node (lf 12148170917) (lf 9150422825756193669166) (lf 12148170917) (lf 12148170917)) (node (lf 104576584825608357357895706) (lf 138553901154406) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800679) (lf 1022435876628267088) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698111123) (lf 1135009369739460666) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 981886985428484154) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600452128) (lf 9298276022413756923988) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3514795) (lf 8117243010447808053262) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499043) (lf 126450683084805) (lf 99517413499043) (lf 99517413499043)) (node (lf 43435743043599) (lf 16643981366) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579048063176) (lf 1022421578413490188) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195205) (lf 127553281785876) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3408215) (lf 96767089967126) (lf 286731)) (node (lf 1035920284480454790) (lf 1144040758250029158) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5839167571) (lf 1026940568519524406) (lf 5839167571) (lf 5839167571)) (node (lf 1941707) (lf 1022405086275698708) (lf 1941707) (lf 1941707))) (node (node (lf 2885787659) (lf 3383707) (lf 127554087092256) (lf 2885787659)) (node (lf 105015240155303) (lf 981879283209945132) (lf 105015240155303) (lf 105015240155303)) (node (lf 135804250415255) (lf 786510) (lf 135804250415255) (lf 135804250415255)) (node (lf 974931) (lf 1022425978204897318) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 126455917895782) (lf 8191345268403510935620) (lf 14161207443)) (node (lf 136351522816152) (lf 1144009971320078382) (lf 136351522816152) (lf 136351522816152)) (node (lf 14832853205) (lf 119853210615886) (lf 14832853205) (lf 14832853205)) (node (lf 136905775456473) (lf 15235530846) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120957017735308) (lf 16643981317) (lf 120957017735308) (lf 120957017735308)) (node (lf 1630279) (lf 138550545711182) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 1026940568519573594) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326229) (lf 6125057700878335901710) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3375457) (lf 114359276273686) (lf 1335443)) (node (lf 15637749925) (lf 9297942734051098345516) (lf 15637749925) (lf 15637749925)) (node (lf 8043744303020015894674) (lf 1135043453861691446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389501029) (lf 124804636573718) (lf 8389501029) (lf 8389501029))) (node (node (lf 1206988890464952324) (lf 954857688062918700) (lf 8191210143922015158310) (lf 1206988890464952324)) (node (lf 11215841098488869093392) (lf 9372062976718496792620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882133) (lf 119861129461846) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056403) (lf 11812167728) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 9060483126) (lf 120960238452816) (lf 1237015)) (node (lf 9224227823600260169882) (lf 9150566940944269787182) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 1135043453861691470) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072701) (lf 7674566187574735667212) (lf 2072701) (lf 2072701))) (node (node (lf 4228079631) (lf 131950455947342) (lf 4228079631) (lf 4228079631)) (node (lf 5973286983) (lf 139650057355360) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 1135032458745249888) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227943) (lf 8117504219226196017166) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3359083) (lf 10335256602) (lf 1171591)) (node (lf 11745452195) (lf 7822257251347178405932) (lf 11745452195) (lf 11745452195)) (node (lf 119311307530389) (lf 102261024473146) (lf 119311307530389) (lf 119311307530389)) (node (lf 7449927759) (lf 1044959918455324698) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 837765197262700590) (lf 118759067680816) (lf 2214731791)) (node (lf 16174686353) (lf 963865983540707374) (lf 16174686353) (lf 16174686353)) (node (lf 1117012018962530504) (lf 15435874400) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 16712114357) (lf 16845881406) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780631) (lf 102263641718842) (lf 10805780631) (lf 10805780631)) (node (lf 17114325179) (lf 9372062977818008420398) (lf 17114325179) (lf 17114325179)) (node (lf 53332690051161) (lf 1144030862041153620) (lf 53332690051161) (lf 53332690051161)) (node (lf 115457101795695841518534718) (lf 5534689832924518449166) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2617548835) (lf 117656804655190) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 102261024309302) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404901) (lf 9372063008604333998182) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359035) (lf 7305703368091958116372) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384583) (lf 3375481) (lf 10737909792) (lf 1384583)) (node (lf 130303739076749) (lf 963864884029276204) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834291348) (lf 9298140900131284402234) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 111225344864161882050265136) (lf 1022408385884373028) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11879587985) (lf 1135002772669693998) (lf 15570108476) (lf 11879587985)) (node (lf 16443154597) (lf 116559910174766) (lf 16443154597) (lf 16443154597)) (node (lf 122610379350219) (lf 139654083887216) (lf 122610379350219) (lf 122610379350219)) (node (lf 7986798647) (lf 1044959922079203408) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073868947) (lf 14227767301) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 1135009372759359546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 8855419057754612645974) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 5903651735997144842254) (lf 3211529) (lf 3211529))) (node (node (lf 125905692598437) (lf 136348368306272) (lf 125905692598437) (lf 125905692598437)) (node (lf 100949364644900102929432590) (lf 6443089974) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579047833768) (lf 1022438071088152588) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162439) (lf 7674539171474529533974) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 7674701301061115166742) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1144046255808168048) (lf 2751782949) (lf 2751782949)) (node (lf 6107619411) (lf 125351037239350) (lf 6107619411) (lf 6107619411)) (node (lf 1958091) (lf 1022421578950361108) (lf 1958091) (lf 1958091))) (node (node (lf 10403029131) (lf 3506559) (lf 96768029491236) (lf 10403029131)) (node (lf 105015105904783) (lf 9298140892434703007788) (lf 105015105904783) (lf 105015105904783)) (node (lf 135804653068487) (lf 16643981390) (lf 135804653068487) (lf 135804653068487)) (node (lf 679987) (lf 1044959919260631078) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 139650057412734) (lf 8191291226307494019142) (lf 1220629)) (node (lf 33539064422427) (lf 8412670156396781273134) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826911) (lf 1135026961187029070) (lf 1826911) (lf 1826911)) (node (lf 16712114393) (lf 5903597691702104670220) (lf 16712114393) (lf 16712114393))) (node (node (lf 2214813711) (lf 16912449541) (lf 2214813711) (lf 2214813711)) (node (lf 98531217821732469624815622) (lf 1135023666410520660) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1144034160576036954) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 7674638246268285353998) (lf 3408159) (lf 3408159)))) (node (node (node (lf 106501) (lf 3490145) (lf 8191345243114743496726) (lf 106501)) (node (lf 1400875) (lf 98967589863468) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 116560715481146) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980517101) (lf 1022438071759241238) (lf 16980517101) (lf 16980517101))) (node (node (lf 774698310208405636) (lf 1026915281966759980) (lf 114360350015526) (lf 774698310208405636)) (node (lf 11879702701) (lf 98967724081198) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332377) (lf 131955757547606) (lf 53332287332377) (lf 53332287332377)) (node (lf 1728691) (lf 124809065988156) (lf 1728691) (lf 1728691))) (node (node (lf 83573018345606) (lf 131950321729590) (lf 8560280160873489334360) (lf 83573018345606)) (node (lf 1564735) (lf 1135002771931267118) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 963886874932985940) (lf 8523604059) (lf 8523604059)) (node (lf 14020088513050138345532) (lf 7010510422517748121612) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6375530511) (lf 138547525812302) (lf 6375530511) (lf 6375530511)) (node (lf 7047028805) (lf 1135032462503542884) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 1144040757645852768) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440943) (lf 118756785979406) (lf 3440943) (lf 3440943)))) (node (node (node (lf 204807) (lf 3375473) (lf 8560145018799807512602) (lf 204807)) (node (lf 12550758539) (lf 9371783753541599313964) (lf 12550758539) (lf 12550758539)) (node (lf 121510599237829) (lf 1135009369000886330) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449731119) (lf 1022413883174158368) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 954858787440328750) (lf 127555160834096) (lf 3288473613)) (node (lf 3691405347) (lf 1135002771930923054) (lf 3691405347) (lf 3691405347)) (node (lf 1117012018962432152) (lf 17046683744) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16443547861) (lf 16845930564) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253525) (lf 102263507648570) (lf 1253525) (lf 1253525)) (node (lf 1564849) (lf 12080234550) (lf 1564849) (lf 1564849)) (node (lf 53332690018337) (lf 9298185950421209350228) (lf 53332690018337) (lf 53332690018337)) (node (lf 1148555360443678910) (lf 5682272792713718054926) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11476983971) (lf 119855827910746) (lf 11476983971) (lf 11476983971)) (node (lf 6107521091) (lf 639030) (lf 6107521091) (lf 6107521091)) (node (lf 136904835915977) (lf 1022398488668962828) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506491) (lf 96766955749396) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384581) (lf 3473785) (lf 104464342564896) (lf 1384581)) (node (lf 1062946280693907596) (lf 1135001672419491884) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151174) (lf 1135009369001033786) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132506789224625) (lf 1022425978070679588) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 102266662068282) (lf 7969930293024530235454) (lf 1204243)) (node (lf 34638307680279) (lf 125356003328046) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245001371) (lf 963886874261880910) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130775) (lf 990910671921840216) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805797005) (lf 14362386518) (lf 10805797005) (lf 10805797005)) (node (lf 11953940559313576148996) (lf 14362771542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859747) (lf 1026938369496318038) (lf 1859747) (lf 1859747)) (node (lf 3326217) (lf 7969687072256372719630) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 1035953267681312868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62128917192783) (lf 136347495546934) (lf 62128917192783) (lf 62128917192783)) (node (lf 893003) (lf 16845471756) (lf 893003) (lf 893003)) (node (lf 3359055) (lf 8559982887014198624278) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 8560145016600784257046) (lf 1597573)) (node (lf 7046766629) (lf 1144052852743716988) (lf 7046766629) (lf 7046766629)) (node (lf 14698586323) (lf 138546787385398) (lf 14698586323) (lf 14698586323)) (node (lf 2056395) (lf 1022438071625023508) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 98967590314028) (lf 104464611000356) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1116987273641721900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061571270) (lf 119860995244116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007267) (lf 1022424879364341808) (lf 2007267) (lf 2007267))) (node (node (lf 1243039678253408260) (lf 1089590) (lf 122059079008326) (lf 1243039678253408260)) (node (lf 94905178115550791936065562) (lf 9371900848231422787630) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510338139) (lf 131948912312398) (lf 6510338139) (lf 6510338139)) (node (lf 1024123) (lf 78074720927756) (lf 1024123) (lf 1024123))) (node (node (lf 4228128791) (lf 17046741118) (lf 4228128791) (lf 4228128791)) (node (lf 963880284776317062) (lf 1026940573888315482) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563297027211302) (lf 9150621008329054142554) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 7674701296663068655630) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3457381) (lf 7010483408616565243930) (lf 1155205)) (node (lf 3959808043) (lf 1080962878159061036) (lf 3959808043) (lf 3959808043)) (node (lf 51132995510293) (lf 125356808634426) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980484269) (lf 1022405086678351898) (lf 16980484269) (lf 16980484269))) (node (node (lf 81605370723237347941498886) (lf 1116987274648551468) (lf 122056931524646) (lf 81605370723237347941498886)) (node (lf 16174686383) (lf 1035926882019491886) (lf 16174686383) (lf 16174686383)) (node (lf 103972048137830297449857048) (lf 14630518874) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121131109) (lf 1859644) (lf 8121131109) (lf 8121131109))) (node (node (lf 117657878806662) (lf 138546787041285) (lf 122060555403356) (lf 117657878806662)) (node (lf 4228341807) (lf 9150611976940543574062) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 9371909876321398472788) (lf 8523604047) (lf 8523604047)) (node (lf 139105000128732) (lf 9395732492) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10551960982613844508686) (lf 116557158809684) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 13490512069) (lf 1144040761269928038) (lf 13490512069) (lf 13490512069)) (node (lf 66527500754985) (lf 1144052852273938528) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211569) (lf 127552879132686) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598033) (lf 3482023) (lf 120956614574106) (lf 598033)) (node (lf 26941055082509) (lf 119858310889516) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 8855392020763685584954) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718439) (lf 1022425977802244128) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 1026916381478387758) (lf 12751192124) (lf 5436219409)) (node (lf 12148170899) (lf 7896044228741662457902) (lf 12148170899) (lf 12148170899)) (node (lf 51133398278171) (lf 138553766936676) (lf 51133398278171) (lf 51133398278171)) (node (lf 8523817079) (lf 1022439174492110918) (lf 8523817079) (lf 8523817079))) (node (node (lf 1777817) (lf 1080966174210916410) (lf 1777817) (lf 1777817)) (node (lf 12752126112) (lf 138550545711158) (lf 12752126112) (lf 12752126112)) (node (lf 53332555735073) (lf 9371981933915436531796) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162371) (lf 7010438366023221690382) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 1135026961925505114) (lf 1351717) (lf 1351717)) (node (lf 119860392116362) (lf 786486) (lf 119860392116362) (lf 119860392116362)) (node (lf 136904835899593) (lf 1022407284762116108) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309885) (lf 108861583835156) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1646737) (lf 3375485) (lf 8191291205416773091360) (lf 1646737)) (node (lf 34637904994343) (lf 8855392013067104190508) (lf 34637904994343) (lf 34637904994343)) (node (lf 122610110882003) (lf 9298239979323086733370) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919390896) (lf 1022439172210409508) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5570207763) (lf 1474695) (lf 8560262132181328658494) (lf 5570207763)) (node (lf 93696104730988573316399126) (lf 138550143057966) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224362949183415074970) (lf 1080980466318344270) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1144050661371723990) (lf 14496325720) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14832328845) (lf 1089632) (lf 14832328845) (lf 14832328845)) (node (lf 125907571876035) (lf 15436513382) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304280612) (lf 1144031961552781398) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293453) (lf 84671925010446) (lf 3293453) (lf 3293453))) (node (node (lf 56628540137507) (lf 1135032459483644004) (lf 56628540137507) (lf 56628540137507)) (node (lf 12396716473473078722576) (lf 981901273039798326) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 909355) (lf 1022413881966198798) (lf 909355) (lf 909355)) (node (lf 3211601) (lf 8117288050842128351254) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286727) (lf 3391829) (lf 91269531746326) (lf 286727)) (node (lf 127005338427555) (lf 1117019160351539302) (lf 127005338427555) (lf 127005338427555)) (node (lf 131955422724240) (lf 1117010363385823286) (lf 131955422724240) (lf 131955422724240)) (node (lf 1958125) (lf 15234875406) (lf 1958125) (lf 1958125))) (node (node (lf 1138699) (lf 3506557) (lf 8191345248612301635616) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 963864884700430380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610110881943) (lf 14227767374) (lf 122610110881943) (lf 122610110881943)) (node (lf 958547) (lf 124805710315558) (lf 958547) (lf 958547))) (node (node (lf 14161191059) (lf 125356405981191) (lf 127556100358206) (lf 14161191059)) (node (lf 16711590041) (lf 1080959575597367342) (lf 16711590041) (lf 16711590041)) (node (lf 68725718605909) (lf 1080981565829988430) (lf 68725718605909) (lf 68725718605909)) (node (lf 13872496543863466164312) (lf 16846127196) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87971266199692) (lf 15436144742) (lf 87971266199692) (lf 87971266199692)) (node (lf 8412670170696942895236) (lf 119858847760462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474179749) (lf 9298276023513268551766) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227925) (lf 8117288046444081840142) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3490139) (lf 108861718052886) (lf 1204363)) (node (lf 15637749927) (lf 95669054717996) (lf 15637749927) (lf 15637749927)) (node (lf 14430134419) (lf 1144040757645852726) (lf 14430134419) (lf 14430134419)) (node (lf 7584194661) (lf 1022405086409916438) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887652990688889487364) (lf 11543830572) (lf 11140562982) (lf 9887652990688889487364)) (node (lf 1450033) (lf 9371972904725949218860) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 136353669906516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 1044959919931719728) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 117656670355510) (lf 118761215164496) (lf 117110136316053)) (node (lf 1126004372998078618) (lf 8412697177994545545262) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338127) (lf 1080990361923141710) (lf 6510338127) (lf 6510338127)) (node (lf 2089211) (lf 7674521151578461880332) (lf 2089211) (lf 2089211))) (node (node (lf 1812127759) (lf 8926265422) (lf 1812127759) (lf 1812127759)) (node (lf 1646665) (lf 126455917625440) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 9372081016405773746266) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260709) (lf 104463134605326) (lf 3260709) (lf 3260709)))) (node (node (node (lf 188423) (lf 3506535) (lf 91269800181786) (lf 188423)) (node (lf 11611234467) (lf 1080958476085542956) (lf 11611234467) (lf 11611234467)) (node (lf 102762974726248130400518164) (lf 139650460008506) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211023) (lf 1022431474957811738) (lf 7584211023) (lf 7584211023))) (node (node (lf 95667109314694) (lf 95666437537838) (lf 107763951239216) (lf 95667109314694)) (node (lf 16174686381) (lf 11677384750) (lf 16174686381) (lf 16174686381)) (node (lf 136903762043033) (lf 138553095848026) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980582645) (lf 990896378270679102) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893717) (lf 12483338298) (lf 5972893717) (lf 5972893717)) (node (lf 8523341879) (lf 9298239972726016966702) (lf 8523341879) (lf 8523341879)) (node (lf 17047478490) (lf 1080980466318442580) (lf 17047478490) (lf 17047478490)) (node (lf 14093884496544902529086) (lf 8191345237617185357836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1297089471455625232) (lf 1144030862511161428) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270277) (lf 102259816349750) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642313) (lf 9372063007504822370404) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 82473304375316) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1106053) (lf 3506547) (lf 7674638256163890004000) (lf 1106053)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 981886979791339578) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 1044959918857977888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715085) (lf 1080959577141149742) (lf 999920069864292412) (lf 10805715085)) (node (lf 12148170901) (lf 9297996778346138517550) (lf 12148170901) (lf 12148170901)) (node (lf 104576584816600607743361050) (lf 139653412798566) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523800663) (lf 1022438075651555408) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627467) (lf 1144016568860000314) (lf 12550627467) (lf 12550627467)) (node (lf 13624729795) (lf 102266661765178) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738332016672) (lf 9372062998708729348180) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3547567) (lf 8191029986742780477454) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 126452897726560) (lf 125905692565667) (lf 125905692565667)) (node (lf 52232104501263) (lf 16912449590) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150666052579048063144) (lf 1022425976460066828) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227973) (lf 5903651740395191353366) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 855766396733718550) (lf 548875)) (node (lf 1035923583082487942) (lf 1135039056419192944) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107603027) (lf 1117012562409111606) (lf 6107603027) (lf 6107603027)) (node (lf 1941675) (lf 1022408384810631188) (lf 1941675) (lf 1941675))) (node (node (lf 5033271307) (lf 3408255) (lf 747687702123823140) (lf 5033271307)) (node (lf 97318524477583) (lf 8412697176895033917484) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631495) (lf 15301640270) (lf 122609976631495) (lf 122609976631495)) (node (lf 974899) (lf 1022431475763118118) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 131953476018288) (lf 120959433146436) (lf 12013756563)) (node (lf 1531963) (lf 7896161322331974303790) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 1026940568519524430) (lf 16980353243) (lf 16980353243)) (node (lf 16712130793) (lf 16846143582) (lf 16712130793) (lf 16712130793))) (node (node (lf 120956615032972) (lf 16644087928) (lf 120956615032972) (lf 120956615032972)) (node (lf 56630687948871) (lf 116560312926292) (lf 56630687948871) (lf 56630687948871)) (node (lf 8707908163813707907236) (lf 1080983764853325914) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162391) (lf 90169483231246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3408225) (lf 8191327228716233981974) (lf 1597587)) (node (lf 1450153) (lf 9371729710346070769708) (lf 1450153) (lf 1450153)) (node (lf 1744981) (lf 1144050653250650166) (lf 1744981) (lf 1744981)) (node (lf 7315693613) (lf 1022431474689376278) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731940491) (lf 963864887317676076) (lf 104464745218086) (lf 9731940491)) (node (lf 11216124826914795126824) (lf 98967723884590) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 66526963769431) (lf 14362083414) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056371) (lf 16845766704) (lf 2056371) (lf 2056371))) (node (node (lf 3691192343) (lf 125353251864630) (lf 122059750096976) (lf 3691192343)) (node (lf 68723570860077) (lf 9298140893534214635566) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376087639) (lf 1144050653250650190) (lf 6376087639) (lf 6376087639)) (node (lf 68726792364093) (lf 87970325725196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6375563279) (lf 136348368306254) (lf 6375563279) (lf 6375563279)) (node (lf 7047028807) (lf 1035953270701211748) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 1144039658134208608) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309863) (lf 8191291195521168441358) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3457387) (lf 7674701303260138422298) (lf 1237127)) (node (lf 12550791339) (lf 837764095133827116) (lf 12550791339) (lf 12550791339)) (node (lf 121510330785989) (lf 1026922976333381690) (lf 121510330785989) (lf 121510330785989)) (node (lf 7449927727) (lf 15234973722) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 11678031918) (lf 8191345257408394657840) (lf 3288473615)) (node (lf 8855234388183685070992) (lf 981880382318624814) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 977398781112287384) (lf 16107044960) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 16980549861) (lf 1022431477776384068) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253527) (lf 954865384510095418) (lf 1253527) (lf 1253527)) (node (lf 17114325167) (lf 9372080992216517935150) (lf 17114325167) (lf 17114325167)) (node (lf 53332690051153) (lf 8486529211176512684116) (lf 53332690051153) (lf 53332690051153)) (node (lf 140204310257855) (lf 6493920524759159963662) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11208532131) (lf 1035945571099918422) (lf 11208532131) (lf 11208532131)) (node (lf 15638143177) (lf 1116994970222805046) (lf 15638143177) (lf 15638143177)) (node (lf 136904835916005) (lf 9298276037806919712880) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391803) (lf 7674638249566820237332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646727) (lf 3408249) (lf 7969849211738563002400) (lf 1646727)) (node (lf 792728653582860428) (lf 981879282807193644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 1026922976333529146) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510795824) (lf 1022413883442593828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027071633) (lf 1144009971790233646) (lf 7969876249829001691198) (lf 14027071633)) (node (lf 16443154581) (lf 117659421818926) (lf 16443154581) (lf 16443154581)) (node (lf 122610379350171) (lf 138555109113976) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986667575) (lf 13959454800) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073868939) (lf 14228168788) (lf 120409073868939) (lf 120409073868939)) (node (lf 1613893) (lf 1144016572014116922) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 9150566962934502342742) (lf 1876195) (lf 1876195)) (node (lf 3227913) (lf 6493947546356924235790) (lf 3227913) (lf 3227913))) (node (node (lf 125906229502117) (lf 138547391594592) (lf 125906229502117) (lf 125906229502117)) (node (lf 100949364644899552838074382) (lf 125351037091894) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052578913616040) (lf 1022439170599796748) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211591) (lf 7969687076654419230742) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 7969849206241004863510) (lf 1138821)) (node (lf 3288670247) (lf 1135043454599921784) (lf 3288670247) (lf 3288670247)) (node (lf 6107586627) (lf 126450683084854) (lf 6107586627) (lf 6107586627)) (node (lf 1958059) (lf 1022425976996937748) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 3539327) (lf 855774093315112996) (lf 11476770955)) (node (lf 105015105872015) (lf 1026915279752134700) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609976533143) (lf 16912449614) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395718072385586) (lf 15235072038) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1243006692703223812) (lf 139650057429118) (lf 114362497499206) (lf 1243006692703223812)) (node (lf 94905178124558541550665770) (lf 8855392014166615818286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034775) (lf 1144034160575987790) (lf 53332690034775) (lf 53332690034775)) (node (lf 16712016089) (lf 6124958620587021942796) (lf 16712016089) (lf 16712016089))) (node (node (lf 4228128795) (lf 16912523388) (lf 4228128795) (lf 4228128795)) (node (lf 118210990497987) (lf 1144030865665278036) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273252903) (lf 8486529214475047567450) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440927) (lf 96766553096206) (lf 3440927) (lf 3440927)))) (node (node (node (lf 172037) (lf 3514795) (lf 120956346138646) (lf 172037)) (node (lf 3154485291) (lf 981883686356729900) (lf 3154485291) (lf 3154485291)) (node (lf 51133264076869) (lf 117660227125306) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175177901) (lf 1044959918186889238) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171471) (lf 1035922481221517356) (lf 118758396592166) (lf 1171471)) (node (lf 132503030849709) (lf 981883686490947630) (lf 132503030849709) (lf 132503030849709)) (node (lf 103971162662587912732344344) (lf 136353804124246) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9224480056518695862450) (lf 124809334456380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963853893275631750) (lf 131950455947318) (lf 120960775323736) (lf 963853893275631750)) (node (lf 34638576148527) (lf 1144009971320225838) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364418639) (lf 8412679184486756958292) (lf 69825364418639) (lf 69825364418639)) (node (lf 114852565098911132447113276) (lf 7231871351402665394188) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6375858199) (lf 139647037456462) (lf 6375858199) (lf 6375858199)) (node (lf 5973352521) (lf 1144039661758300260) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498665) (lf 1135039055815114848) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457327) (lf 8191345238716696985614) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598023) (lf 3408241) (lf 104463939911706) (lf 598023)) (node (lf 6862972516324592599178) (lf 11543363628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134705007239381) (lf 1144016568389845050) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175194343) (lf 124805307662368) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 963865986829303854) (lf 936853181466918972) (lf 5435957261)) (node (lf 3691405331) (lf 1144009971319881774) (lf 3691405331) (lf 3691405331)) (node (lf 1117012018828214424) (lf 126459138850916) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 16443547829) (lf 1022431477910601798) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877013) (lf 1026922978548154426) (lf 14563877013) (lf 14563877013)) (node (lf 1564833) (lf 119858847760438) (lf 1564833) (lf 1564833)) (node (lf 53332689952801) (lf 9371972926716181774420) (lf 53332689952801) (lf 53332689952801)) (node (lf 1148555360443547838) (lf 5903633721598635327502) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12013854883) (lf 1117012562409111557) (lf 12013854883) (lf 12013854883)) (node (lf 6107521035) (lf 14227767350) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803301) (lf 1022399588180606988) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522875) (lf 9932603412) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646725) (lf 3506553) (lf 108862389141536) (lf 1646725)) (node (lf 1062944631225090188) (lf 7896161321232462676012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151126) (lf 1144016568389992506) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587536) (lf 1022431475628900388) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675923) (lf 1474565) (lf 114361960628286) (lf 1543675923)) (node (lf 34638307581975) (lf 126455514972206) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 981901273039798350) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783975) (lf 1022438076188426328) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832378011) (lf 14362402902) (lf 14832378011) (lf 14832378011)) (node (lf 97926681115941660810297348) (lf 14631207002) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1035945568885276758) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 8117261024846317568014) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113556504708) (lf 1080989263820882020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62128917192777) (lf 138546787237942) (lf 62128917192777) (lf 62128917192777)) (node (lf 892971) (lf 1022399588314824718) (lf 892971) (lf 892971)) (node (lf 3440975) (lf 84672461881366) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 104463671476246) (lf 1138823)) (node (lf 7046832169) (lf 1144052852877934716) (lf 7046832169) (lf 7046832169)) (node (lf 14295916739) (lf 139646433230902) (lf 14295916739) (lf 14295916739)) (node (lf 2056363) (lf 1044959918052671508) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 98967590330412) (lf 114360215797796) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1135001672419639340) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191327264458147414166) (lf 14227865684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007251) (lf 1022425978875985968) (lf 2007251) (lf 2007251))) (node (node (lf 12147925139) (lf 1105974) (lf 127556637229126) (lf 12147925139)) (node (lf 94905178124557991190806554) (lf 963865984212058158) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690001999) (lf 136347495694414) (lf 53332690001999) (lf 53332690001999)) (node (lf 1040507) (lf 6493920523659648335884) (lf 1040507) (lf 1040507))) (node (node (lf 6375612439) (lf 17046757502) (lf 6375612439) (lf 6375612439)) (node (lf 1035937878814244998) (lf 1035947773143072858) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777095) (lf 9298194960918998990938) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244321) (lf 7969849201842958352398) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3359079) (lf 7969714100451206758426) (lf 1220741)) (node (lf 3154468875) (lf 1116991675178090540) (lf 3154468875) (lf 3154468875)) (node (lf 64327135043605) (lf 126456320278586) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135039063399366828) (lf 1022413882771505178) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 96216999387275) (lf 1135001673023848492) (lf 127554489745446) (lf 96216999387275)) (node (lf 132503030849681) (lf 1080962878293278766) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441764553) (lf 125358956118106) (lf 119311441764553) (lf 119311441764553)) (node (lf 8121131093) (lf 2056252) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677910037) (lf 138547391594550) (lf 127558113624156) (lf 1677910037)) (node (lf 69823216705583) (lf 9298185929530488422446) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612375) (lf 981901273442500692) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105000063196) (lf 7969849200743446724620) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10551960982613441822734) (lf 116557293027412) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14027399367) (lf 1135039059573309552) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642341) (lf 9150621013826612281444) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244337) (lf 6493929535256949604372) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335897) (lf 3359091) (lf 122056126218266) (lf 335897)) (node (lf 33538393350157) (lf 11543511084) (lf 33538393350157) (lf 33538393350157)) (node (lf 134704738771093) (lf 9150539925943575281722) (lf 134704738771093) (lf 134704738771093)) (node (lf 16040911023) (lf 1022431475360464928) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 1035923580733145134) (lf 13153894460) (lf 9731956877)) (node (lf 12550824099) (lf 8043618181331607306286) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 139653278580836) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121147495) (lf 1044959921408114758) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1116994971095728186) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 139650057355318) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 9150666041026793046100) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227907) (lf 7305586271203111387150) (lf 3227907) (lf 3227907))) (node (node (lf 10773096719422698307588) (lf 125351037239301) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 52232238784583) (lf 15301640246) (lf 52232238784583) (lf 52232238784583)) (node (lf 136904835899561) (lf 1022408384273760268) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 114359142055956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384601) (lf 3391869) (lf 114359947362336) (lf 1384601)) (node (lf 26941189316623) (lf 9150539918246993887276) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748167) (lf 9372026955618059157562) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367650955440) (lf 1044959919126413348) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1812127763) (lf 12080685134) (lf 118760007204926) (lf 1812127763)) (node (lf 1482921) (lf 139649654702126) (lf 1482921) (lf 1482921)) (node (lf 9224371956382669815962) (lf 1117009263874179150) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 15235481688) (lf 2039929) (lf 2039929))) (node (node (lf 10805747853) (lf 1106016) (lf 10805747853) (lf 10805747853)) (node (lf 125908377182403) (lf 16107602032) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 8486529212276024311894) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326221) (lf 6493974567954688507918) (lf 3326221) (lf 3326221))) (node (node (lf 56628540203047) (lf 1144039658604183652) (lf 56628540203047) (lf 56628540203047)) (node (lf 16107839688) (lf 116554675683382) (lf 16107839688) (lf 16107839688)) (node (lf 811083) (lf 1022425976594284558) (lf 811083) (lf 811083)) (node (lf 3244369) (lf 8191075027137100775446) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p36073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178433b8a3b87961c62484c30b0c3e1cac75f830316d224245da8905065e02149418a3b016609d294bc6a30d36057438c529586de1102949c5411e1d1e8e3d1876ca52345943e247718ee204644298788a51f12f48ebc06523ae206a3ffc7ff0edd4a3640c87ff90d61ffa500c61f0c2646ec042804d05491e9643587a493ff27fc5008084a51703940425289881e140c2705287912647ac92b528582ba0212684c5311a114a0e16682cb01094a0615b927f8cb60a82236d14f0d8617d4398446588ca1a7c236527da4b613f4311842b0852092c1238032a43f1c9c330921e8faf1c84169816122da138c3eb87e1105149ee39386f70cba1d5293cc723067620d28bfd17f103d49663779258a49308e412081de8e831c943688740a3f349243aa480f90e6203a285c41d0a152136302866923f221323fdc8370ff549de0ae822f24eb03c404252738fc21f5a938c2b5053949be15a82a0a4db1f248f5c85d1089222e391833b23d51f3639182d306720c5a3a3c88b0f9a1c7c3a3868f062d49ae4178562a4d3461443e515385a61c8c306860b0c0e454c18b815f066a13fc353875aa4cf105428b84e0a4cb1c8c0b0851d09c9498e440882ea4c305ac194525f82d6455a3fac88d0fe94976372864b0e89496e30c86b109f9496609882fca4af0e3c2cc52078ed2481a92ac0e301851cee31a873aa4a70f24042525183fe0a22927c3f10b6219da195c72b22860cac8a282df05c2483a926d1d700c9450e395862104a609548a1524b882a11da924c6a90649491e3228744a48b056418652438cb619f2427c84f0c09490632c8752a47f1be43a9520d8e561ad416f82e1241a13fa91ec72b09f21ad419647618ec221fa194c72b049e0d2c194523b849e188a912d225101d48e635086b508cd48de395824f06a2198419286a90eb548d6446881ea40f1c8427284e30bf6481a3a5c71f0e9548ce395825502de0caa39ec6d10a221cf2918c6510e9548be32c8758a45b04c480d48358dd21d223b4c71d1116223c3b4876110fa208491647658eca20d2916c4e509c617d43438730a457042409e52298e560ca2910c4ab08ed134631892210e891336266808109a1129620f84210065127e25286a7093d489e329871f0dd20d143a3522590e62242911c71f0e621d8c38f86e50c961d1a2cec56d0b3948863b18734a43f0d443aa521d844e08842c6521b8ae215d410552198ed221343025217844e19e2413c765104d4856395832aa2e714c438f92130e6221f43b4881f111645ca909c53107a6194438f86830d0e1d1420284e0a4232204410520f87b648361ec8032880b1014410520b8c7a09c2904d1f51121481e3468744a40b15cc2ba8032a4070fd487b52018dce14dc3a251ff8cd647f643f888110ad47ee8a48854a3f3223442a51f78c8a1f3e38f87468f77075c10847b38ade18ec8df4763a3c2222a1f2c56d0f9e1f4c3b087630f66210442782890b3a0f9430247678ece1eea3dac7b523eb21cc42151f38c2e181c13851f18c2e184c19251ef908a217440851ed8e9a477414251eb85a60c5a8f4c3f50512180c1f551e7847a0b4c18f51e582a204d23a2c71f0e89478e40f91e1911a21f28efc85d0f6d47763db885d112504de06380c5004e01e409b51db8412197c10651d9820204aa8ebc8530ee147561b0839ea3a7010c04c80b4a3a3010411081cf03e9473e3c2887b0f39473621184f8820b041c08286b6a3970b6419251c98d521ad424e51c788fa121435b51c5807e055404251c38b420f0c8da515f865e457a8e0c223044209c28dfc72b0492188a8dec15d079e46ea8dac051236946ee0288225010946e627a8622a36f21ec3de51b5841a00c41d051b3892a123c35b51b1877e101a8d7c053078602128d6d08d0cce41fa8d5c5710e4e1bdc35b51a982fe0bc28d3c35706b643123d1c87b0f45468602891a0a34708848d151a586ae42ba8d1c051039e0832146c28d233d4686106801b0109467e0288223041d1fb643c87eca33b1c9c3789198a3371c743e687d50ed21d9443e882709c6139434385f50e6d4666330834f0ea906f619e80bb0379465e124827702fa0caa8cac7250c721b3c39d519386120c2c04251918e3e1ba41a3874ca31f0f34042518da31a1cdc43e87690f9a217c18b86010d2d46362f985f70d2e0c5c8c5c86310e61f428c4c079099d461e37a84c50939461644687cca3071c7c16986e9063e459c3a35181a2d615828bfc88d105910163b0888e87ff0ffc03e84048bcf179c27f51578e56455a8bec63d04e945ee16c82f0a2f312ac2b051778ade162a8bac129031545ce38f865107a61d1434684e0a2e31b1c392850f0e7945be1e38718a2db058418f516ba29220b28b4c6c722c71c9439e515f8e3e458c3b4887d22be1f3c3b0888f0e921d2c34185f10e65457e18c868922bd459e447916591021f3a8b1c71f0f9a222c18c868f0e911d062888740a2c31c9439d515f863617dc399515d8e560c928adc3c90bd9456638f881f10421da43b0887d111e1cc42f88744a2af0924194515582c208f42718695063d454e169831ca2a30b7c106514f8e42103c28384e0a29b0d841de86c90d960e1a8a5c72102c20c6a8a4c88d1115451e3688740a28b13f435a832aa28713f42f3c429085600ca285c50b09ed17962f280830bcd) (ReplayFast.packedGroup 6 0x265c15f8733108a1c7402184d100ce006c03a833511e6082495788c3120a23d4485862d047a0b4c18b81ff0dda193c1f288fe913307fc2cd4845807a010494f929711e91ede32987478e3a1d1a399d2b100ce01d400d8209255e010401e92b50086134439992b311e61edc44e88c3122a242c1a281ff2122098479a47b780ce01d400d8209007a010402187b7122a1ba446189051216194c11b83450ad607fc85490911e6a15e412e859b0f6a0a123dbc899118222dc1a281ff21491cce0338075003601cc10492af008200f495a871d00e2006400b8335069a030409a891511e61ba4399889d1186242c329823703fe1edc8018f8d1e6206d412f91ec8f6f08dc329825b04c247b479281b51e2d1cce02184d1120a01d400d8067008200f495a8209255e0d3448a86e9066a1c7431686c1113a230c485865303fe423c3db885d110a1cca3dbc2370ad600f402187b7108a0a142cd825d0af23cda95cc6c10c5a4ade38e8732a55f15c495752b5858e092413952b38de224228a7c3d3229d4ac601f80410d9a45ea957c5d10de6210a956c1fb054e0a12955c5d10cae19e28f0c4150a5a138a3a3c73323c21d1a3fcc85d0ff14aa62968744a54f00fc01e8019002e06440c384ef02e146de21d91b688ff11fc35b52a585c61ada951c723047a0cdc18b529f858e09e2486c03d0082243294ec03f008245ea949c03d00820adc1228272a50f185c33e518da3be1f4a431c8730816218a8c5d18b0d2d1ec644687b09e0315e47884e99842a3a5271dd28700c926160329287015924361248276921319643aa48438cae16a240fc81f111a20b42b047f78cb60af433c44d18ade134238dc84310e61fda268c6c90bae162a15fc2bf007a0104486861f121219d413985d10e521c9c38d872b09a120f642e883c89a326744c28947132e22944bc86e50c960cbc4be850509a1242615f803f008624342e889090d5a184c34d867d132e0b1c15e8e3b12de1c5c23444d18a36134271dc6c10e521c9c38d872b133a26144a388a512f2233c372832f0a0e103c19f918d05a624723b7c86b0ede01923ffc7ff00c91e8e03287a303bd20ee41d887311052da60a78084857f243415f8e3b0c2619f45b4929c8f1f21e43c740ed82b203b271dc04d00a61c5c71d8f011d31218644088610d2d3c067798ee307c2382274cc6ad009e014c35184a313463c042398ee29c77013c71d48d78a0a45ca15fc90d16d20afc46b489f865e227a46bc7170cea235c8c947718ee2019246bcf011d5e1ab4351861f0c26013c026805100a638ec7048e99053e3b8c251827f08e6235a8dbce830232206640b878590f61e1215fcb691212243415f87170cea17442d886ff00d2032407580ef01ca20623bbc777236e0aca741c3b309792066360862d0aee15ac38d8eaf1e0239ac6fa8e09029200d404480451d062064398888510ba20f42be857b043609741d98065014e4a1e6b8876c903310bc78081490d5a1a6c280855b08c6475477183ad097a20644358e898f3e071a741c7290716144c76a8f07086e156c64f4d738a0a35ca6d3c50512fd35ce2838c9e98633c3c3938c311a1735cc28b85190a36342a6b9cd731a4614ac6be4d738a5a14c46824c318e521c9c6188d951a07343429b8d6898631ca43938965177735cc28f8d1692cb14842928d029043331c669850319510afe30982bf0cfa2da44108965066a187c3098bbb054203948c94bbb8e4e1cac5dd8c31190a34261a28ae698630cec19b8b4e97771c9c3958b6d97a23a0c61849658e4e1cac50f89650676250a410c90d0e2e17442d8890916d20c0c489856b0e4e1c6c35686a310420e8c6848b6d025a2f0c5008bba9a131ca43938bc3174614c45c648218d5a1a8c684812d16da145424e882096db1c9c5b68bc317761b946d34b6d8e562db26d3cda70e4e1c6c5f382fb0f961f8444b8bc30c961d326d3c2d316b91f1e43987c69a131ca439386ad0d4634226c5c513032134c6439886390c61a5a684c4a32526208639487271a12369c698852b1b150afe486890916d2208418582be94031b9432584a3094214541c6874d2412166215fc5e30ba21a8c94f85b10ad61ca438d86ad1d120afc5008085235e0cd40278a0b0946192c3728d09250e274a744c5d1253e1cac1aa9283233e259450588ed12860cfc74452a1a3d61f4a94fc727143e4a761859282a5370cdc61851ef8dd611d48f78598904320843938cf2a50f1d3494389b49ae321ec3bb4d099ae214b46844d719ae214dc68a48218e5220846c989dd2536149468a4821921a17445b488211b664a742638d7b0a5a1b94325872b18ea0a9c38d82c7057a2a7c59a8239067e47b40ff8c1ca53b27c49414821921a1744395851b0e3624242b585b110424a6e5b48f0f0e521c9c2a084c725054a660ad80ed81da0212944c33b1d070cfc56a48218a362594505864b0dca250c4da833b07a61d34449888f10ba2204422882124ae274c2609289138924364848b690c2619e433b890d0082010c7898e830af23b5294bc32f1139243607886a3045e4a5c3558613010a46ec02985a9060624347898e990b2e3b8a744c1ff1d1124265b486ab0c261a6c18589090bae19e433b858b0b1a08bc0788043010a008c1178303058e07c2484cb690c26242411785e30cf12da635186130d36)) (q (ReplayFast.packedGroup 6 0x4bde11985eca4d711b493552f585420a8c126820c8f871f0c3b652f38136031a978c76d0f860ac2977d01f08e643fa976c24f22b94bae0ce856288db48443b0846ca5d31b548bb525581364952973c09b01854b9633092e38de21d4a970c2bb0572021296fc6390e814b7620e84f6a5b70d3c96cc6610eb14b56367863925a94b5e0b0905aa5ab143c39c52d38df24662968c0e501894b3e25985030ac14b360ca8564a597120c26a52c98eca15828bcc50922f14b1e7c5819d1ed54b1611885e8a587103c162c3d309c10b0616282c101094b060848134a5771afc2598700a53f1db43e182b2a4fb127c24e84270269499e2578700a4af08f418f5249846217b28fcc0e3018947be283846ca3cf08dc42751e1a16e165c88c519786c20e828c1c5b50e0145b6256870094031c7c5004985806a26128aac72924f9451639591969e6f0cf48aa48b784724b02446c04d257522062b691ee8faf0ce43eb446d8e3a11b22f3c7290bcd21ee1a18f368b1715bc2c548798dd6495a439c72723f121c6395914490d71c8c8b648698676460a433c729116d219631b929e90bf08bc076485d8e3e478242dc0392491214e3909266826f013c09b483f866e479a41ac71f106920e61e5840086371c8c18d457b8ad615ea08bc037022d16662b6859883c300e40f041e38072078a0efc03903bd0dd601d837486e700ec1b9437780760dda055c0350155029e01a80a6815300d405440ad806a02b2099c047026502f602280bc84070124101420580920812100c0490401047601b811c86f300ec1bc411b806e046a08cc03702310e4e0258392872b012c1ca439180960e423a4c71f0e91166e2b6859a900f22044034837910220e23b9c88d0ee5202e446883e9003223440547e990a61fa23d3c8530f4d1dee429877a8f83214c3e047e790a6200200ac86b00291f8643587e68f5b21ac3d6478790d61e1a3e5c7e10f951e6e3f0879a902720dc4094799906e1e62427c85d109d212e42e885a901321cc43847eb90e620223efc7df0fd520763ef881c90071f7c40147f38fbe1fca415c82b10951f7641587dc8f8720ac3e147af90561eba3d4c82b0f511f9643d87e48ebb21e43ae47ab90f21eaa34bc8690d2d214643386968eeb219434b477390be1a5a302c8510c0901963ba80648edb1dcc032476b8eda01923afc76b00c900563af8014a4631c7c91843178e460c5a18fc723063d0c663918318863b1c8c18e47318e3a1cc239bc71d0e6d1cd638e87348e9b1c7c3a644e58e421392274c72109d1138639084e089c71c8427144e78e42139a2bec56b0af915fe2b5857e86cf014c1b35041809a4102460c5731181479602791e4a5671c9c95949098e4e242292ac04d24a9210e2b88842857f1c9415f5281848a4a02917c727245d1cee392873aa4831c9c920523f8e4e48fa3ddc0510f75476e02891daa28f1c948a3473d8e4a1cf290ec56f2439476601f91d8a3ab014c8ea520b8492482a915c04f245548063289200a39b1ca48e651cb8e56472a8e1c22723854666393919884130144104420b80a2082a106c0510419084602882108743014c1d043a580a60e921cfc053073d0e76029839c8747014c1d147578e4e1d5a3aac7270ea91d6639387588ea71c9c3a9475b8e4e1d6a107c051041d07ce02081f289f71ca427d44f98e5213e2196c72b065913fe39484fe89ef1ca427b44fd8e5213f2285c7290a15076e2ba81da86db15cc1b640c7809a031a2d7c5710b5d04e60278138827b013c09e413b809e04ea062c04d0189030602680c08187013406140b5807a02d2095c03f025504d602781348b1b15bc2c645918ade16422d6c5710b5916ae2b885aa8b5315c42d445a78ae2169a0f8c04103e107e602081f883eb01040fa41f7808207da1c2c04307090e0e02183828713010c1c4438780860e1a1c5c04307150c9e39583268b1f15bc2c745938ade164a39fc7250e7d1ce63928738a15301348544f8d8e3a3e32422c0411089134631984d0a52718dc949525b8e52496a90dc05124354536021914ca5830cbc0b0919b22953cce12f825b1e654afe1c7911e8ebb1d7400a518da31a0a2295ed069209606547cb52bb8182027404fc09f0c454ad68239065032a3e42958d0bf0cce42d294bc6b7022645ba931c61b04aa094c35b91ed884a109c01951dda0da438c2af90e4a2df186c8b751b7828e00ec8db516f8c32029490251518322062c04a80b4a1530394820436786ce0e7a847c69d0d4a1c62820c09f0185400e0268051053d3e36390872318d93cde329853d017646448ee82889e6b1b24798c5d70e313c5e78b8053093d3c967d3827f215d162e364916f0b15230e48588c29e2f1bd424f84a106d20e7a485c5250a363452461cd210a62364a460c3c1078e0db245bc6cb083a1ada422c06d004607d21f2d0411ffa069c7c343258d96132438c4067857e01d4033899707ca1fdc2e88325116e0c0c42248b786060afc1f289970086134445b890500ea1fdc2e88067064a467447a891511e60cec31886c111ea08e448a890b0c961d1a45bc3e525262272192c2bd0cb6093c1a5829d22a20c921f2c30307c9226619f833712891cce2b6864f0dda22621f2c2bf132e1ccc02184d1108a0f9495988c3120a23d448a862d0f6f1b0411e833f0f6d21fe931887e87cb) (q (ReplayFast.packedGroup 6 0x2c053400d80c20174006801128f9520624593388f531c5c186477d8f521df2a3fc779014d51f6053947ba87a0462a3cc0f9023151de20485cd070951d63c28118a8e70b7401954718126037c061546f8f9e51b68b38316a8d708a40fa51ffa3fe1cc2a34c6d902520bc411581f2a8cf141428d93caa4a7010c9295465812602d2a31c423094151864048702a8bf14b49bb545d8db21294234545b8be21f3a604c6e30dc23022a2cc77310d9419e06780cd20cd3dfe06d80d11efd3f2e01b803b00723f2aa2bc3b71dd9515676c8e910b2e3beaa28c5f10e61512631886c3256d500e8f684a0a32f0ef48cb53e7901222420efc1cd03bd478613481f28f771eec66751b38dd24ff23ddcb7f0f761524a2484ef05b24854129861b28aa2f8c194850d0a1e13ac39593e7111e1d84a2891b30d7233ac28094030e6146ce5f193e71122202437486b7238e46cc37d8ce1042233a465286bf0966478438054518dea5142a2ac7bb19d9514e0ff887aa8a31cac16c86cd242a186c35b544f871a0fb2a26c14d0275512e07080c4a8931eec2a35447834e3e02a22c6d305b2458430792148f774e7c3dd84ef28870d34a1f5441881a4f8aa1fc32724521aa430b8754a87b1dec3c45439a49a50e2a1dc6dd0e914e6e1a8939aa873206c25c4d83a87234e42598d82a87312bc2558d5ea86f042409c5435846e4eeaa19c74b0e9217c43418730a86304c417d542f8c2e0cb28a5c23d229550b636e93fca8571b6435b468f9052209c93988950d1d50a631e9160a84f0f3c2f75425868e20d2a11c603063d50861a487488d1f0d043a587490bfa1a3c18f541f8692194c3a5541d8b6215f29cfc34d273a4e7c8b0541b8dbe34c2a0cc6d322c1505e19e823d10d5505619e823d105249cc4355413848a09d2a08c2450541503e06980aca81b058418e540b8c5a18c45525409881e138aa03c66106a21d6aa02c1ef05e1500e5bf82d90c4a18b43188a6519b207bc8a2540185b2498c8e553ff8ece18129fec7310ec61d229fdd26324294fe637d86b6a7ef1b5c8bb52ff8d961cac20d86f509821284185813525fe0b842b886b6a7eb17fc27053078b621cca97fc4c1260e4bfa9f9c34d23e31d5c3ac86a923e14fc63788756a7df024c019538b8cc24e2a9f6c6310e614f761a693dd0eb1464632593d1112246429e0c34b27814fae1a593e9856a0d729d8d3b109c94f9e8c893e50ca62c1a9f2c65123214f8e09893e1895a11da9efc2d316d54f7630b91caa2b3456490353db829604d29ecc2d924291eee3dd8546a7af07bc2c653d58c622992904d2090e6549b693682f8a7a70a240d382fca7a315b43768d30a79f0b6419353cd867231fa9e5c7690e914c1e03b9306a3cf19548f353c98db204a423453c7826212bc23b53c584aa48a29e1c33905a6058418f860324c94f0612791caa77f04c480b53bd84720cbc3e653bb8176195414353b38326065c80b53af827a48ac0858326a6771dcc43e47bb8f76330a544c2d324b122de041807f09ad1eee9d7850117c61eec99d8ceb02c22f8c19c8501116e2be48cc86f917c6415c0bb922b06ba407c15a813115114cee39093b3199d1eee3dd8c4127362be23ddc7bb1881349e1b084688f770d0c13d927b0a861be43aa86172452457497987bb2676349c9dcc1ff215d4ebe9d78cc2a76f4cd423b53b582621bbc910c40d24414ebe1a68f8d0a02333c1a78be3275e2be49d9c161107e1f54413926527630f4c64953af869a31029d6c62104e94e8e9d18cfca75704c4377924aa7530f4c05d865507d54e9e1698318a74b054409d53a387a649929d0c225041d4e7e303860f10e54e7634c86a123e21d529cdc661049e21ca9ccc6d90252119a9cbc46708ca4e5636a8384a727106c233539184a645729c7c07908114e360a68134a7170d3c3ad53898f0a1daa9c3c1ef270b18ec2c9538380f2135a9c0c5f50e614dfe31e8738a6fb11ac0ad83c709a94dee124915ca6f30b6435b53778dba1aec9b05375911e1d8439853738c5a1b043985371813a031a9b7c24923954db6129936b84aa12929b4c1e504e14d662079358a6cf0d941c153658dee19743a9536386964bb29b0d15909c217d42fd87310ec61d129acc6c30a0e11b48ac84e1111e4d629afc82f105a1d848a4935d8e6217c43a2535ba29213849acc5fb0e894d5e41e857aa6ab00a417153538b624d461c685a6a69f209c271534d84924d2e0b59214a67702ec7d3521d8b4e16b4303865f243a4cec10453498b6212a43805347883a118a9a2c763256d4d0e32f85a6a683074c0f8533f82d60caa99ec16b09f94cee0e7858ca6730d841ce52c9a592221a99bc19308ed4cd64098850a667197437b83c1079e169a998c65d0dee16bc2d3932f844e17ba996c41b08c54cae0c9901ea65305f40795327826a128a992c34f24f54c8e83f907707c23e2a990c3dd0c454c7e1138208a63b221c398531ba422138298cc373262f1f7c03253158c721b3c39c531390f21c04988c80b10d94c3e2d88700a61b421483b847320014c2e3b0880c8b1717742c553078dea1314041808100fa1b2c20d8325235e0f24983530981360302983c4690946040409a53058ec221ba981c1092603053c09a52ff8dea3c5c0a7813524fa00bc1cf52fd846617a297dc6bd0b6a1c0a97cc2492429) (ReplayFast.packedGroup 6 0x15c42b9839f094555b6ac18e632ada3982ac1d5830abe157477b55839dce156c77255818c06139aabfc56f0aea08b40fa557d9da610ec77f557b9cb610ec73055798a2e55de20a84e2905715bc2b98455070d1db6415876caaeb15c42b98483074155ce77f8ef10abe39a2ab8c3c5070955be16182330cf155b62ac8e5eaad70f14a5555678ade15c4037806d0bd155962b7857113ce278c2d989eaaabb1f0c1565555a3a20a72a6ac0eb080128ee352869d079a28eaa3ac3c10e31341629e8d04a7af08ac0fa4d038e86342c68151d7856e19e28e1c56f0ae2020403f85e8863320a49398318a36b0f3433a94ae8b4b05a40b280328b47191436e87ce89271b5c9eb4057808e015c7b5448ba3ae12da02bce091c0e012c0248fab1f22124c2d085a500ae168c38c848b29a9168e2d19554a29b075c17147ab8c7645da249c0491f22012c7d58e091c0e4534106802d03ae015c24991b50271015e0248f910b46015c36587aaa29b01241128f908b47015c36c9565029e168a4e0d475102d168e2d180570db201247c8804b1f56382470395668b47168c0258fab07820ef404080570db211a420d84210271168e0948057aaba012c7d589c100ae3ea48a689e10dae555202bd1c31ea627040258fab0b46122c7da849708763eec237800500aa015c08c878d103a12dc2aa85531f163ec4ab4c0ef0801470eaae82ef23b127861b083869383012c7d585a309163ed424b8fbb08de55740248f9107320f0c1df83bd23463ef47d88fa91f1e154c2bc89c108763d4c8ec86d713c12706004805500ae12dc1bb89078fd2206a2d1c5a3010204ea2d1c9071f6a012c7d580491f22470c7de813d2aba012c7d5802f005a04041d08f530b46555436b83871f5210ec4e0857905da3e3aaaac0490f563e422d1c04b1f5601247c885a30d321b348a686c92aaa3ea47c7843b0af22702483c04b1f5601247c891c31f7a55740a883c109a61b348a686c91f5247447c78579120d559e09c802f29a216941d0449ba9a204d2249c49309361adaaaed55d2acb012c7d58e071c12126ca689300aac71e743c28116aabb01247c8804b1f5655742d28e071c125586a68813caabb0124aae8f90aabf0da41d251b5810201fc8da555d829e04e4016955b844a0832aacc5a10b4a1c628ecc14b23b1555e0e781f0aaab07d48e8822d0b514e4616f9390a63f16bc98f85a6aaa7164c1169176aaa30fd4575416f82de4f12a73c6bd29cd553e3789522aa9b03bc078835ca2d712cc36e916b0ac5552e0709308aa9314f42948b02a41b1ad490655478c42094c12a85e6aa8b10542745543869a48baaa0c2c70cf154fe37487cea9b7536c436553d8df65002a9dc02d03e9507633f81dd283954e62808730aa6f15c437d942aa4d71414259926aaa6b18d4a0c542b883650aaa99c86d0e0954c637384150d0154be9a287448d0314149b0467f8d02181c33f552d8ada21e2a95c6c70e7554a60a68138aa4f1ad427584f322860cb2a92c73123c60b12a91c34d0ea9207e40f82c4a2ff45fc96755218dc21414257951f8e624c1438052cd87ea0f4c32386290a0a1cc4442887d110e1fe491a876507d64b34272531d904e18a498e551d8a7e1d6a989c6470ada16e4989551b829e04ea405c80b10f9483627f83db24195466211849ca5531b9c9544e898ede3a22a8bc63b04e954562df8700a2e7141c8b95513912220243805473848e092ca395511a4e6225c3e7550f81aa0ab40538d710f7920de41b8700aa1b1c049888598aa171f3c2fe8316aa131c0ca83c80910b1541637d85a6aa07173432b8676aa03196491f54ff909e1dd29b3d36707060d8424e54fd87920e2aa7dc3c9070953e68f184e2a9ef1a2434187c705f522061c78880a9eb16c4153866aa9e7073c10454d78c8a1b742df94d70f9d4dae35a94cb26d64852a78c3d907095376a6e8892a9df07bc31d8270a9db518444854eb8b7e15f441b8702a9d3106c26a54e78b7e15ea41bc83710dd4d5e9ab8874a9cb19a42ac8700a9c745243e754e184f209d40f2824b0065537e20e850d27315376425866aa9b745243a2516ba2d61d129ebc63b27ad50063959400a9af47ec3344a958a122a0636187308f971ccc0ff88490f960bf253cd4d7152a29e42828a80952b140c2848a94a9b3178c0338084a9af29ec5468507153d53560a787150e22534e09c94d1821a042c35b54cf8cbe0a72a66c43b290d532e16f8253242953261d4835f0232529c1b954c78c7616323d5c14f044a0c32100c7ab040209ec060459f8b3e0e7aa62c0d3006a011c07b8770a98705640709252a9830bac09554bf8c6617aaa5ec6d70b251e4e3f98792a97710ec1af8372a97319743ad54b78abe44e2a5ac3730eff1f7c3bf54b38bda52c603f84d4a95f03c420454ad80f21352a55c0eb080d52a61e183a295171a64353846694ef2a2c25984af14ed2a2e53f84ab1515529e3ef878ca94b056c26a54a38cce4502a50c7170bd947fe31491fea93f0ebc3b7549d82625134819549b8c1a188413854998c7a525e3698738a92b08cc1e787170bdd116e225845b0d6d524e8f58774a92316041c2546581be5192a47c25903e152362c38386a917161c1c25489821e1adaa43c0f702311c3638685eb0df61352a42c1d303e916162c281f4a907161c2f7547d822e)))) (q (q (ReplayFast.packedGroup 6 0x28a9bac62926e959f6314967c9383051c4e0477d842a1df2177c15505dd470630491c0a8ef0f14a3b470d878e1c329f1c6ef27c5464638f9190a4c71cac9314f378e463cdaa88c6e92a21241e1d6890686f30ec41bc54c582825312a59c3cf29651f2e37687caa59b149c96654418dde5102b40c2d32d0159fe32e967eaa7f1914a9f448182a21202b33c14f2ccd595e1e29656a95b08bca5655bf81c656faab7c6372add5a160a28118a98708cca6154bb875a52eaa66c1432999528611994a08f7714543dd56838a525092236c50708d94bee36f92fa90f3193443c566d82a259b2b0ac22d2c2952461e694908b0b08b42c255f182b657b2a2ec12328b9578611595e08297052caf847af845a1eba3d4c2330f515846113961083bf08540ef54e78c4e539aad8c6092b6153060aa94c08b3f0f0c2cf552d8c9a54b2a81c6332a05478611491e0a0cf03448334f7f81ba3dfa9eac62927a9502e314940aa7cb14f49f2483f8e4620faa79c22129e5015e022805693c30ef44f0482b878e20aaa5cc6f729714e1e36b938686cf0efc1b342bf8c160afa8eac3bd23a9544619d951111155a0611c833b062d59fe37b931e814752240518170a6eb4dd4a9f564b85ba592ab3ed3452a7d20660a38818a8270adca0953a98a664ea2b3dc6f1248159e6b0585a690e70d34439546f8be217dca3756778512180c1f75675879e135a942c22f250959ce1c2802b016959c611481f0acdf08c42f7490782860d7c2398377120e12e2b36c48d027112062408138acd71b542c85669877e0e8ab0ac3c92c290de606b8378accf0c3437a813886f30de43bf80acaccb020c03e826923c200a405a56638df616b29fbc1f127ee07ca14cc6c90b19018e031805b015a1dfc1ba40bd801e02f204fc2510532027ab30c0e525cd597e31b867aacbb00ec3f0876f00120dcab2dc0e326115966331840280c34cc42f2400d80c201740065657808603ac0429655804a0e12b29c6f5094d594607580b4ac9f028c0508622ac9b1b54b11564b85b600cab24c03103e5591e0728400ac8b05b4019529185a60bf49488316ac871be448453798e564de2b20c16702c64812b1fc28b2c7b038c446563ba3fa19bab1cc5730ae21ac4352849d2c6f0efc1cf54ad845609ba151c07d29590a6e1518617053558d68b186c70da62e02b19d1cb0da6183c39c563189f613f42118548ac5f221441e857eac5b15cc2b78386ac5703849735629884614fc27b527f857a49fab13c0bb1f614c4e37584ad2625589611e8868a90f04fca4344bba49a206c25d56238c661632a44c1112911588604480cb0151099e1338622ac3f0f04042561d8e221c54082561b8cc60ffab0cd5d9085e0e0a13cc3c9070509be137860f04f151760138021003200b4a2e548b8792522a3c9c1330f260e52b0bc15b2b9d27064e084b8ac2b161c2f555638abe558c0e347a982ba1ea2b09c20d23b6169ab08c5a10419583e1e183a0ac1b057438b83cf09a5582e1b083bd070558261e384ceac0f198493d955b0539581606b80a8ac07022c054439187560e42b00c233010957fe28695fd883a13f2afdc0c5069e1522afcc0e1018557de2eb86330cf157aeaf595f2abeb0f041ce55f38f3a071aaf8c101027157ae6b887e52bd557be20e84f8abdb0f2c26a55eb86e6003c054549f8096527aaf4c01900420212af3c017003e0212176c2ed05ca1adaa3ecd7128f957961e59568abc70d8c1c241e190c221042ce400d80c6097400681e10f4a1e9c3bc8789014e002c08c55e185ca07d2aefc2330bd50bbe09582e705de1adaaeec14528f1026604b80990c45576e24395d2a91b0f24a4655578442555aaecc0370ee1575e01b8147076e1dc2aeac6d122c5574e0a89436aba3106c25355cf807a039c04247ef87520d7c1c883730fca1fba6b9c6bb256d20866b98821197a142464e4d739ae62082145c28b0526188aae6c0eb013202d23bec0ab0efa077aae5c0f9022d520e03c808108011ebe1e49482840b1ebc10248198232206425b44918922043409c55c982124792ae3c3a3074a01f401580c0a31301f48c455c5842a07340f155c3846608ac2c655c1883613043658468a6730ef499c55bf851e082c01480c0ab7b00ec1d9924cab77383c2cb8e16ab7311cc71b55b79df6155478455b581364812ad9ce490abe391aad8c61b2b61207e207881e9c03033470055b184ee51ac13a55af9c1a051c73055ad8c7a56ae34e91609a9f16e46a755a981ae02b2acfc3cb295d3b462d98ce297672ebc5d985b917613b3e7678ed107623bb274cd59f1d3239faad3c149028a386a8e0c61b0ae215d48e0820c9d2b037c74a55a5808200f413b55a38116029aa35c56f0aea51aaad0c15708b2135aacfc21d043239b2767c3b9076a3b3a3d1c1cd0f45567606980db1bd1566e3b7876b0ef251f63c2947cab3311841c4559785d65632acaceed0abe3bea74ac09301813a167428ea7042e3a52742c21f04323a12abac3c12ae9399677c8e611cca154c72f4ef99df23b942aa8ee89df3157c2ab8ef89c33386c2af8e18ab2703e48db54d78c4e535a760ce1508763b026adcd530b66356aac8cca7194616d4650558f976216d45dc558d8ade15d49eb558bab1236a42df8db0ab1316d42dc8daa9cb715e472d558781b24a7aac2c6a50d62) (ReplayFast.packedGroup 6 0x3c42b9ec773100a21b4b9e57d582be145427d57d386921f3a921c2bd24854cde29d9336afa30aa433557cf85525372be6d3152f8236aabe5c62b14bd5f26698882309c15f1e2df856b0dba1c7c35f8893112220f440497211a615f161a085a2af8718d4a0c8b9a900f1b8435f8806af8318d439f48078ad616fc40357bfaa3a1854b1457bd904a5c961e99724af77150c3ab57b9858e0d72bdbc2bd05355ed630b8274af6718cc8bb545ba8b61cc2bd8c4ad21fd5a8eb5096a309ed5ebe0b483db09fd5eb6328853d0e895eae31b8274af2b0ad413a947128215c2e163863725020914bca53778ada5c2a325c53526ed1676325859caf530cfcbbc57a780fa4cc2bd2c42f10415c262df8da8a6a71b84256840d101e202423a93532e115e8e66585bf199d51261979448af43150ca5c51e3a3c65caabcfc18b032202540b855bf844656faba7c87d246a5d3abced64f030d5e6e0b88186af3351c40c3540ba8161cc2bcbc2a92775452e19e914aa6271afc6578ccf191a4c4c6664115995e332c66784ad02295e56a388274af2758a430a9752af2318841ec83db2b4a00caa4cc50f29315e3e30a9786af1b14fca80578b8df21adabc2d1630d3e1a84bc257898a2a4ff2bc3c4230a7e13fabc2c16b0a1e4854bc1c62109f95e06020803f05e15dfe330951d8df25472bbec6a90eb5443e32b910eacf34e046d6510f8b9a59e48bb468f82c214d434784e29fc73f8c89b843b221d5dee698921127e95de632987ceae23496cb8884fc9a0b14ec682576f8ca65dbabbbc5bf29ce10dc38054e3a9c621f2bbac3c70939101620282c4aee75afc4474d239a4614f429a8d0c9a4736542998d22aee305843479714aedf1944581523b8cb648eabb6d0e521be10ec7eb576b8a6a2a32bb4c8c31b795d9e6338c7518ee1b74bb2c53526b15a3632d968caec70f1c26b57618786127abafc69f094d5d76393866124755d6e0b593cead7b318462696bd18e15d6637c853f0ead5d5e8428fb5033640cabaac4ad150d5d4e29f923eaea343ac7cd81b520255d3e633971d18995c46214842b2e22188a9dfc4ad277d5d2616c9748a0e33e8480c819b20e15d3636b86f904f10e2e1e2838aa7034dcc66544e7881e48443b084e72702334aba5d6cf263d45fe1fa851922fe4a52ba4c35125d94a562819294ae8f19742d357458dc2201ea2c9708822b1afc2df86270e1621d4437883d100e15f422281dd022a0bc2961c3c70715280628a94b8884b010c020859284f315bc9bc82d9084a280413c816703d247b294ac51925851a3635f87eb10121c2c38285b10d1a4a548bb574382aa04aaba0c16b049e4f62b9fc1fb1085506e2b6941aae7b5c24b94d72908815cee2d8867aae73478c9b957378a0e3322b9ac6190d6d5cce1dd84baa41f0b6c9075731ac961adab97c6c30e3a1034b81514f8a56453ab96c57906e9062601e803f03115cae2839408ad8f141cb6354318dde50c2b94c5b106de45da760cec11d895c9e37985a6ae4b19544275723895a43e2b90c7010866539ab8fc05100a616bab8ec5070a664b0ab8dc16b2d395c660cc819509c2180c143459b8c8616e436f859aaa331be4a8c4b27956e124c59357178b721b7c381571582c25b82b89c6470cd55c0e2b69702a54b00bc01892a4ae2309441268032ae1f47aca96570d88461adab85c64d24315c2635f9708ada71afcb6956ff8d7e5bfab84c6e122d95c1e31385bf0cd15c163e884e70bfe34c2b81c6eb1a615c0609684a6adff15b436f96bead3f0b6cb4f56fd8cba1bdc2d456fb820604aab7cc723104620a469892730c020c7ab7bc1e704e15a7e123969eadeb0914b6ec56f0c764e1cb6e96f0885b10b40b856f3808200f41374279a97a09e42c653e18dc24f82b78d38704f2124ab77c02f02e15bb6a448170a80b1b5ca0256ebac16163ab74c6fb10855b9e07480b4adcb05e413b43dd82f20bac137436386c60f72b71cf871ffa06d484356e1881e14cc1e984e8adbf093c9145547aa8e483490a54eb8c4e53aab6ec3630c455b6e324866aadb31bcc2d456d7832203a48a856d5ac161642b69c6e1095a1c12b68c15702555b3e029839b00655b36973829aad97054409c56c98b723702b63c40f09cd5b16b0591770786554a91ed23d0c4213eab61d1c923ca129ab60c02b0185554eaa985ed22ed10b6015842cad7f1c842078860ad7b1afc98956bbaa8e483419641e18dde15b41c781e110a20bdc409847aad73164caa981f0a63747ac2ce52a9a5521054296931b111d5ade90c8854ad6b0b1cb59c6370cf95ac611e82d303fe0a1617c82852d5f477c3e452ad8cae19ec9568842a6d3091c9b456ad907a212c2be825b0cd55aae2d8866aad534bcc063809d24295a9e31686c10af9483e35a82dd241e13fab52d6a10b4a13e427d842b2d470f6c01956a188520f6427b569f83ca076ab4ec2d925f11f3695b92690f994ffe1e993ff27755a6e31b824904e15a662df9697a9da168ab4ac63512121a648b05693846617baa6ec6450c4e168c2df94dcad231bc43aa526d83fe49b4b47c5b50e655a3612286370c455a2e39f91630c0e1a643aa5509aa1219aa9a2d3450f9d5a2637681ff24da5a1e2d98732a9b30ad41638b169a9f16fc6a741e18ada07829fdc5e129b1280639593fa8c3b15b450040a38c3a)) (q (ReplayFast.packedGroup 6 0x318444792110a6a138a461c8c319a93b0e37d8ec298e315ac99d93729187230c6388bab0dc65d92461cc7101720b64193815f09b21b8c1a3976511861d24764c88f24225b84690416d85c205b41934ec78dfe10bc266922b277e35ea638cc7119793b0e2e686570c664c7c42194f32dd536ce26b84a29b531becb9f4d778e564d8c359923a98e302e4bad8b7898c30d14bbc4c09858e5a6a601c16b2f0648a205cc0b917b92d6625686bf2e790bce15a9518817302e48ca82f290f345dcb05921c85e730ec16986e305e621e435f8b59180630246d78d7524f612b46d495892dfe21bc3834c0998062d6461d82d30dc621e435f856b2d7e21bc37186bf199e16fc8b68cae98070bcc05c8cd50df21d543038ba5a8322de25accb591979201e206880696b30bcc05c850f2d163352179cbdd18760bcc65e8b318dba1afcbef4a97848a5e52179c0b905e62a5c96a8c149533108c9fc4a9790f20bcc60c8c3b2f8a16fc36e86bf29d90bce17992d501710bce61d833b05a621e41798a2a939b1b4c19d82d30dba143ca4c8739139a183411c8a0094572ea446c8ba485e730ec19d82d310f202e4179949913990bce05c86d318760cec16986dd0e461afc11c850f0e721834500840b08460bcc34b886124e6223c18f97d524f1280619d82d309ee13f428a815f2fce1d224e6ca9b152e2366be385a290f302e4b4a8cd5017218d4a0c8b59187621e436e80b90d7e5f7cbe148798172214628797c0902318d4a0c82c706ba056418685ff845647ccab742f38dfe10bc266856b1d8612b46ba41e18a76510205cc0b905e6078217ac88310fa34c491a93f485e70ce45ee41e1817231d45e6871d10a20784633840f05e648bc8f796430a2a0bd463093e1101a48448a742f3817231d442881e118ce2f34371871d2e9e17fa0f0cbcd0e3a5d64630840d03c231ccb5e94b90a2a4f8c400886d2da507862068bcd0dc61afc917927b0a2a31c4626864d071e07849f182f326362042428cc77179a0d1c05c47bf907e4a8439940b9817230ea23ac23728a502e642880b919a510c60e581fd879a100205cc47514021c8c39486bf0dfe10bc05c84cd28361b8c0fe8ec921fe12b46bc8d7d2a7e0abc44884311a6107f639187bf0cae07f431b82c72f725ad4b7986790392072c1e6956f0b62173404289e3139a15acba247bfa83607f416386ff085e133476590ff153212b458f93a1277235da0fec6ff085e1334a24975521fd02e623a8a010e461afc5ee80b903fa33543df82af199d1efe76486e30d7e333c5bc953f2d32224466588091a62124c218930e855f19149ba40b98d7e02e432b86fb2e3e07f431b82c72f725ad4b79918f0cf107f6a248a5e8173512476586630e52297c16397b9218a2a640e593a1018a42bc79280571f4e085c59b88d91662552458180b9055e07f48c887bf0826104400a447594021c8c35f927b2eb23b1c5158c1d1b6635ec604840d10c2203442084751b6e16e443c8d209457300c37f842f2eb2133493d90ff289228ac2568659150e0b1cb5a970b218a4b4458f93a11e49300e37f842f2eb2300a54cc65b2d1a0914a4d91a3053928ae35f9313145652e432e86f70a2a14fc54c86290e62220c9a98cae95331bfc21784cd0e464cd46bc4a2ba8924c4c51587230d7e2a647638ccd199e16e4b8bd745195d546612294ee9533108cbbf951d0a7e5efc30386170c2a13fc0af817d04ee2de40f79381110621f44049185107e2cc4b8b8b3294571afc54d86290e62221444191eb14562a64a5c85150a7e5462515c5b92e5e1ccc543977f14554c4e39186ff085e1404bdf84cd262652e428a9335195d546637f842f099a1c8c99a8a86a6271404bdf9312a8371bfc2178c03899a5ec46014c0b8a7e5462500c2d317b921465008f8d0d7e302c371885118ea319c207850723de31dc76497dca3df103c63a86e30d7e49ec638941b104617fcb218c61229f453c6264475a4f636cc3719643245e35ec28a84ad08ea0e3c6904ec78dfe10bc266856d1d8612b46bb485198161b8c50086bf1d9221446c996bf111e3b1c6de976924f13b1e4288ec71b26302c5008f8d2c865e92763c6ff085e35ec26697b090a33b2460586e314021afc4288cbd081e141cbb3485194023b2460586e31f1a1afc65e840f0a0e21446988827110647bc28a922f1d8d463e0e481cb2ade463a605d7f118152806bf7974f2fde0b4cbf9964314015fce37f842f099a5ec463057efafde5fc660e8507085e144c8815581ab020c7abf7cc6705a6302abf6d2792ef622442fc8d30aecf5f7466a4a0185a65d9a2ffc40f0d7e31d463985070c521cc4441887d1a62506c91a85ff18e2280427057a58dc65e947638cd2afd7505c59a57e9847221aa763c40f0d7e10bc66786290e62220c7638d30ae431afc2df97209d8f144c7634837886a20daa24c239065e51249348316906f16fc41b94e6ae9f1afc1698c7518ce31cc28386292e9e1cc2bf3d167063d5f96ae484a6afc717f418f57df8a6a5f7a3dac7b505115f86113820e8b3707fc2cd57df86720b4c391840f02c25f6c27486030bfe462c43557dd8e3a2184698888f1106516a99ac2d3095a103437186bf06724f8c7619334afb70ce416981612df15f6636e9246aef71c843a288912ef6223aba2c6bf081a5d12bebc5710bca) (q (ReplayFast.packedGroup 6 0x91414f53f58c1a185433c53e18df6197c2d453bf80f601e418653818ca22c2a9bac1032da14d9e32b85aaa68b21b48a48c6115e14cee99c85aa8ba7174c37d86570732169a99ac6532c494c6e1549434a543187c150514f8492545a761c0b917b92e96bc79752966751bc9a24a99881e2cca445c87d0bfa461444548798ae22a6221ad3e514e109e632f950483c31bec43c41898cae1bec2e685a6817302e421a834d19aa062421a80b906962e9405c833515e6333c2d18891101e3b0c217897f12fa332c0f086cf0c7232bc8a7827916f13b0e37186bf18c215dcbd194ec974b062431a8ba485f3143cbc24189817210d41a68cd503121b8cbb28cd2831302e421a834d066a1afc217818905f2364c4108d95055e363a17cc0b9086a0d3466a843501720cd435f8cd3199e0be428082ae86571afcbbb4189997a02e41ab818885f325fc4be933e831310d405c834d19aa334c21a80b906964a8421781890a0205aca6586e3066a1afc21785e7081a2bcc6308891111e1f1c3b082f9270207fc6578ec3199906260b5818906564c6c0c6801f00d25a7405a52a18dc61afc1689233269a4a842808cd315e63184447876127da297a98dc16b0312062c195921d80424872950c16b031206341958069016947c6169872102c25f6cb829580a317042c09e516d8c6e19e26bacd75062d35f619793bd1aeb49a439b4435886a30ec65e86e30d7e103c64697db2e2935a6a8d90329667141c2f3d7dd0be617e4a718730886b10d42f38cd31457143c403c63d0e7d18168f888908bcf10d405c85e7069e18144038a2b1666334c28791630e7e1a7c369860d09fa057c52f82d301720cd411c831f0fa6477c8b64b338dfe10bc266872301720d3c37186bf1b6e2ccc6bc850f081a12b409891630e7e462c34f860d09f928ae66989cd8a1e5e4a403c43518ea143c8b186d316c1181605c834f086a1b8c35f86ff085e214432c8c75166a5d4c39182d3099a35ec20684ad02623bf4a4e90852316218482d880d033251022f3c4350bce30ec39182d3139a18145158dbd1afa4b544038dae945702e419a85a32f8e22444078a2b25aa07846ba4a2b83c235ea302c9cd05a61c8c37186bf1b6e36e43028d790a1e102c0f097cd101a15ac43049cd99aa108c30289cd25aa334a4e6c2d301720cd42d197c71b5a273451546059b6e36e496a89cd1751179e21a885119a510d621a80b90dfe10bc6b492a1069e30ec16985e7199e18145bc918f89265bc49c383c900620d84b3f92f68c0b332c38e856b0b7e5c5a2f3c42f08461be429f97af199e18145bc842309265bc49c383c9003a009401883d9231e179a302caf31996192411e86290a7e108c169871d0dc615ac98785012c5213e41e8815f0c0a49cc41f530f8c521c7435f873118e22214441883d10125c82950cd69086a02e41a982b519aa02e461d8353048a0b4c5bc94ef199e02e419a953f2f8e332a949c53d1a3949be322967ca3e33bf4698518b85a6057c915883f1c62462a8f7c5bf2d5910d621a8b789d8f1b5c5ac4435886a1c7437f842f1ad218dc1638ec7099a335461d8caf0cb20b4c25686791dfa16c4ba24ec7af1a3352461c131017640cc09b8fb4886b1ca405c842f0e860d4c15e865b086a230cb7a938110fa45249f28c8c886b02e43a183530cb61c7439486e30d7e10bc2808d69048a5bd431b929304e2400c6658c3b03ba07942b5862d05a65a9428a94251126224441e8d31086a15fa6b4c0b911870cd461d8a5f05a651221b1d6cf0b5d0456287933e81732f7405c811526de230c9cf83631755278e330926e86c7230c05c836323e12406314873086c702e408a936f11864dec35489091ad23b1c9cf939105c2455c0af8167120247bc28a86b50d421bfc21785430a264a8431d96c5261e0d8c3d9930113c54c3eaa9917701020f3c99352a1a70221f491a9409173548ee1e28406a43b01ac09551ef8a0e2e6a480c65d0a862404ba54ec7817204548ab81671ad2230c9bd86a912120b8412493910dfe198415a829d054251c476391a304dd3b1e33082b505425bcc2a1979525ce5b3c31d97a69ad302e492f811493c71974108923a822b04545bc44e782d6150a08ac0b911864e7c35f842f27820b648e5975b279e183c0af91ef2f024c3c08a882113c62bcc27393d50e6221f491a972b12fe5d342978cae93c702e4461939f2eb610bc410851327821bfc4ea8b252e9a13346b444e781720b64bc088c3273e27c476386f92801045605c975b279e4c3c0b180b911864e7c217882102be47bc8e5861705b24f0435f8cbd081e139c90e8841022a02e416c97812396095430b93c12722230c37c974b28024a844f15313845e4712763c0b911864e7c1a18ec6a43b487428a852f0eb61be458f530f81725d6c46195432c86150a950d68f199935a66b483432e4548ee881903705ee42ea8f7c0b92396185c9e088c3273e1afc21786990dae24243ad85152476487432497cb104232f420784e723de138c42b82a9104e19ac44385bf2cf147be2178a9f14f247ba90ecb35243a2c9291dcdb71b1e487628391efa3c6502a461c8c319a9464603c82cea31f582cbf29366a2db2ae4bcb8b88a29f1b8c5798ccf195e318437d8893199a47ac2cd48c396f202e446186e32eb64f04b1993cf0a02057c65e840f15e6) (ReplayFast.packedGroup 6 0x12cc28485e7081632fc66c82c70c6e323ca72c52927ca4ff49af8561112217dc1f8880914021c0430a973aa8cf519c2868cbf29af0cec37188b30869519e93786bb086a0cec37188b302521b6419d86e3197e1074a6f846b09520f1ca788a010bfa2a32937c6010d7610d43718b7b0c5a49bc19d8b730a124ff42928b70a4df0cec5bd856b0c5a455493753818a1a57ba937d26f0a1a2dda937cb7f16ee10749378ab318c21b44449526f8c6e0b1c8e9c24504ea09c4059968aa2ab146c28293fc9a6f14a49fe48b382c2519a300c6bb086a0cec37186450b4618a415788931122142442588090f4a1804a7287418b622dcc2498ca08c031b8c19d84350d760abc3d285050a0222cc300815f2d2e04a436c8cbf083a537c3a084fc8c030cec2d1888f22ca224440486e305a61c8c18f8601120734c4205969a91671b8c19d84350d760abc3d285a3111e4594449884b0a0a140433186290c8a506c39188b302be0c545bb841d09fa0ffc5b883d107ea5ab2459c6450cc60cec1699335063e2dec11a863b0daa10945bb88fd15660ad41ff8b7104e20fd40f3866920b216c42d2837f22ed1e962d188911012535c2ac9514886b02e419d84350b46223c8b2820305a61e944598d4b153e240c6c991d30a1a072c9c04903840622cc19d84350b46223c8b287a51a6e2a7a459d67d0f4b080c21a80b90676168c449883d11221b8c16987230f4a352c5d589031b261b64404850d29be22cc2548dad092616c4384490384061e945d582d3067610d42d1888f22ca104c6d682f32fd51e9619d84350d7649bc2d180b92d321e9415785010c52224c42586452d2a057c18a89031a7e26fc4de8b8f1a8618eca4c86170c424552481c33b0dc62de44819697892616c4b4b490382521b646c6841d12055ab6777884ead374e642548704ad330584b4ac2d30dc60cec35d8435055e140431480b90b46223c8b28893109620f444886450e460c7c11a8b792932332cb4a86d911655a5619d86e32d323282a7ac23914d1526624994f529dd1e9635d87a4886b333ca4c889706761b8c187843509b25a5416386372de65a6c1228b7912fe09c413a94ef03d6079405980b1094a54e429a81610a024f2ab4dc43502c24cd45795695a93259f61998a5ea847508c2744435886a32f2a9cc1290db24e6423583c7010a0e140e4802f2f3d17fe16382f105b617fc8d382091e4954666309335111e057c3b09539031510d644b8435058e18dc394841d0a1a59f432d824504e209d405994712d160a7c36c812929be54648d1846b078e53c42b8968cad17091432d863728e20a7c8d191d10b9a1b548bb965f07021002b3ec89729321aec19d86e316f2537c254976f151b59e43e74435a9320ccc35d88970dc62a3451c94df095210d4b3cc8912c67202438254998406334a1ccc279073253529e3c33b16661f3a8f7c38508d5240ea6f8a010e8311ac1e394f08da308f4481841187a22802199c32f2835080e19d86e305a61c8c10183330b46224c448883d08221b442888741262a18f44598a610b46223c8b297e8916720244594d3785a65fa23d2c6e32d3110468ca833b06661b8c3d2841119410cce39e83329663146c93c888f154b48448b293c2947b124c2d887028667080c44b8333194a080c28d9279111e459490897c10a024f0a199c6e30d7e0cca481c7230ca608f442748979d86327a42dc6d322c51e96598820384061e9442d873d112d22ce2b586bd10c658ca44bc33b0b4622543b28897262a140464e84b32816322a44bc413197d216e1018cc30f5b18d4a0c8b768f4b080c761873d1a7d142e39182390c56213a209c33b0dc6104635e969886670b4c39185030a36103cbf6420390a24b54287872d06761b8c10186d10e82107430686250c7a142c27e8a010a2a057c11c927911262244447883d101245949d383332c662982199c6e3083a280411c8aa50d7a28f4199812929be1f6423584a90f4a0dbc380857f0b8a216a101c85125aa143c19d967d0c8a168cb3c88931122203c101815f0822104c30686250c7a13f427d8a590816108c28a889723de1b8c9e38d368827143ca4b8b7288230cec2d18891101259e437182438d7e0906259870484070cec2d1888f22ca0b4c18f823904062964a4c8b7284070b4c19d85a3111e459418f82390482090c30093a7107e224440487c70e5a1b8c39186bf096623646988701082610442e485b906661f643d6820305fa011c00a88b32932240ab3ec851194a2144287968b02be59f430684fd0d3e458ab45c6bf0a1e1b8cb3e860d0c7a5a2c11c8a64ad170cec1698723063e21a450087d10bf2218ab3ec50f292e2dfab3cc0b9193d58cea73951506de12a423155158d7a5452b12c3f5191d56262929230912f08e4b40951124e6191444b94531a8d47be35e91ee8c0b3b0c25986bf0dc61bfc169872308de148420684cd0c0a49e28e9c50d083a2a7c11c831f1756057c36c812909fa063c8e9846aab030f1c235538184720c7c9c08baaaadf021418680b303de09ba9c0c15f22e910169c085310809554e169831f107e08e4516551786de11aaa82c63d283153b6368873aa9c7091413854538a5249e2a1ac4a10df64752a0dc6e30d76222aa05c52507ea15829c0c6510a621d32599c6532701222e169833b28de4adc4458b32a7f3))))) (q (q (q (ReplayFast.packedGroup 6 0x196c2d888950eca223c8b2889110120ccc0f5843504060cec37182d309ba0c7c0af850b048632a2285c50d083a57bc27e85150c1a19ec1f895cd0aca07040c644dd866607ac10194f486cb16c444791651122224c19981eb086a080c19d86e305a61c8ca7a831f02be0d942808ceb0c8a16e41cc8a6919ca32a431586bf096618142088d3119723bf413c848323991046391840b0d22104442743998c8a107420883ff07323bbc1fa8c968733142c534436585a60cec4479165040610d40f5833329ea0c7c0af85b1112a1d9444888930dc60e641b284dd040610d439481eb0dc60b4c3918d611b86284450786bf096618145df93d11a62361436b8dc91dfa21e413c8483241d0d96391850d083a104478183648733080c21a86e3112a1d9444981eb073233ac26ecca90966502c64b43998d22102c391850d08220d961ff912d19d61914332884e866707ac10186e306660e6435c86bd0d7e13745da8d5529be04a4286841d08d60f1ca788a01047a0d9459f44dd87321afc0f5820319521b8c10181eb06660e6435e8365278e22444048b830926537c2d884a90e110e663718203086a07ac1998399278e224440484dd0bce09061208ca88bcf1b8c286841d040607ac5c194df02521b64346846b167e0f1c11e95e314011046301841089bb1b8c4488809147a179a1ccc1eb0406137419984350bce180434694530ad60ad40f5843504060cec37182d30e4622444048d31048a32a425988d9081a1c046758cb90b6216d431b865b2cbe33941cc82748d1b1b8c16987230a1a1074a6f81290db211ac1e383852d42145448192788c0307ac10183648bcf07ac1018b82866707ac21a82030dfe0ccc35c86bd0bce276c4ee8d9b1746124c9c383c90d19179e28d9279111e45941b285e70c7610943008493270e0f244cd868d85fe0c04160956e8c030b4ca0b8ac08bcf0b4ca0b8b3e86cb091415a8cdd29de2e0a199c33303d6080c6638b3108690cce0f5843504061b8c280882106ca1b542f38601066622444048ba303de04a493786b505e1180610181eb06ca179c1798ba28bff242c93c45e783d610d410182d30a3649e4447916509ba505c57e44dd85e62e0a1b2c20303d6331c1018435104214040f5833b0dc60b4c391830f0a3649e466e8997133622442b587a51a6233ac26e82c70c6e4cd457e946717050cce93c8c610a362cba0f5c1eb06661aec21a833b0dc60b4c1b28501268a143451985e70dae17fc31285f10f9e296434688908bff1b5c300860d07b60f642128a6c8bcf474c35d93fd0a4a295a1b2c1eb06661aec21a833b0e861b8c1699345146634dc36b856f0bfe179c1b2840b0c1a0f6c1ec842514da17dc2f887cf10d2229c448815f2c9613e45398a590d1b12cc3464a738e52537c8e3854894db1ca49fe92230a4a14844548a732c9621e453645ff8dc610d435d833303d64d14519850914b2537c25485290bfd34de0f5833323a61aec21a833b0dc634dc16986e3086a1aec19981eb14661c8c2848a6114b2240ca2953458dc60cec35d833303d610d454693450bee17c4434816114b94d168aa93fd0a4a29ba8e9c62d14c12a362828a5c86cb0cec1698364920715ac4488809120518062f3840b27fa1cc428a887d09fe45248c294d886cb179c2058a0109ee17dcbc441eb8d760cec37181eb06ca14043688a3d0dc60cec35d83650a021b4421a86010a1a09045b948b3a6be1582368c86f10da1d848a4945a8c030cec371843511662dda1b2c1eb0c021b8c3688a8d23a64e1c17996f106ca0f645008235047a53bc1638af8a3a72a3436881eb0c76180435d843506761b8c1698b7316fe12cc28482c70bce102ca728b70951b1b440f586010d761b8c20e8a8d05e649bc436914924f23184aa44a8d883a1b5431d8b7f11fa0b1c5468ab3047a4cd4500815f0c42526c13a81e703da5e44090846b03160e040e495ce951b0b1c31d91d28da307ac35d84350dc61b44a6b8c9d16ee12cc24982f30b624d1438046d183d6506c35d833b0dc60b4c36885f70be21cbc3e785e71122102c404926f151a2dda937c49326924e62546c16110d11b460f5863b0daa109435d843506761b8c37f91550da22ddc249938702520f24a8c897b10be0bfc431c3012add1b465bb82f315e107ae371833b086a1aec546862d03d6140469b41eb83d62a34316856b0d7610d4101833b0dc60b4c39195392cfa49e493788931122218c368567d8a2a14946438509152a179c43e840b2292461427c94d98f9e057cbf1526f8dc60cec1018435151a07ac35d86012a7218b4937874324f24ff44498509107a5364652896f12e62bb431b865b048a09d413880b303ba07942be96a50b6216d4b2f8ca308020efc13c8548aa731aec3169155104254e20f5c6e3067610d435d8a8d0c5a45540f585010a1a54e69fe8525191507ae93781290db21b8c19d84350d762a3431691550ad618040f5841d29be11ac25483c7070a5a8428a85ffacf249e20f5c1290db20cec3a182d30e460c3c4bc897b19860b1c31b946715e2318499a95191122057c0e58d31031e0d4c20580b12a7203040f585fea8cf091413a8271016602c40f581e5094a54e2546d4670d7610d419d86e32cfa140465084b32d1617c4546568ba7fa1494647567da9ae519c30086bb086a0cec37182d31942) (ReplayFast.packedGroup 6 0x202c35f86e30bfe181448585f314532c9c398490b8dc6080c0f085ff0d7e1c8c1698c71197634c4441873119be2a943128ec68c0b078410184ad197517fe48586050bfd180631a860090a72184406852327c517fe10181e1101617fa346d21110a517fe37f81e1085e133405c86bf04061b8c1698723145234c42ff88830d1928a62598efc8bff1c8c16986e30406078465d97450bfe33cc66f86cf0c722d62405c40d197515a619c831e83c307842b4853f10161404b148615247d2736280834f2f7d202e0f085692f1a202a419ca7326e5202e2b481e10a7e4d9435f8833017212cc371880b0c522c9c54a480b86722dfc1698833289207842b4853f0df24e2c21786ff15f2202c66c918f14c9202e4058ce0920718e4212483383c215a429f950103c215a44e6853f0df24e2c05c8ceb0ad21be457e8339047a240c672865d096633ac64b8903106633922b4c569151e080c51480b88ad32a942b486bf085e1bfc5988b3310c62e1c5cfc6311af92e1e1018a6a90c75bc4012886296672a3c48548638c661b5c21282c72de24e1c249837d0bb6218a598c0b909662a3c35f82030dc6337c6799373164f58cc4414aa584062e12548c4371fb52a3e2b4885103c129ce2da88a694df01f49c148378c1a1ce22b4c3390ad202e410188371453142467948378ad220dc35f82030dc60b4c5148cf328921a34441880919be2e1451e8a6a94db0fd464c4a29a61e33ca2b4c3390ad1283e31389db8b7e5454a8387a48ad320dc0f0850f25aa02e425982030dc60b4c39183ff0ad2179c66f45698ad2589489645698966189c2df95150ad23262485c20319e521ee8c2883e906f080c67647a58c8e0fd433443998c8619a2146c6392831078621782d303c21be43d288370cb202e425989db0e5a14244848335069e5404a248af10a2644dc78284830732242c66081ff10f642ec319820f051a485a485c6590df2242c0c48637151d0e6628486e326e6202c4418cc110120e64ba34a018966220c44388090eca4aec927856093b71e944ed8cc68f6b07fc3da968e93b720dc3d287ac92171c9cb3f85af006200a40ea932090f732fc37185b5257621d48f5968f15e120de43d88370a123b0a41bc87b0a0207843d286f90dc60b4c391890b017212cc2f3883713b62cbc19b823d0c92240c6cf8d1507ea149c05d87b90b624aec43a87f910960fac2fa86688f7319742d4974703f60e3414483ed0ff61ee24edd315197d20de96981e08bcf1afc41b85e6921736848b186d3174121ee0f087a50df21afc37182d3017212cc43d890b0c524c3c3988885110621f48ef87c71012461495d85b10b72276c500865d0b5207ec5078337047a19249e9883e941f2c9c6be8a2894030b4c5948d97173e0cdc24994491521276e3148731110e1d9437c938b0a2a15841fa8d0f170e124c6be8a6e92171e9466148a7a60a4aea405d37310165a3a43dc7a5198621ec45348338c920fd429380bb121615840fd88330b5e1fe4a27490b8a4e02ec2b082890f6220b2481c6e30b72166c98892ba914f1e94663487b81721e9437182d3232a32fc19c84b30b7e189ca8a8c8b0ad320241fa856890f31d9c144449b8e4e1be435b84a72392054424d456990b220c43e885610cd215a42fe8199063d20ee31c86cf09661afc3f588090cc91e963d285031d8507860f0883b0406332241dc2030f4a141c67947a5881e1afc371833923e11c2616992a28d1b1cc43148cec83c318140f04665ae524aea302c63504061806a0c8b8483c3080c66480b909661afc10186e305a61c8c28186010d9e18e40f085b125762a9443741e18a06103c217917706de110440287730ada078467346018d7e180495d886f2d7e15ac66f460199be17fe2df8cec8bcf15aca2c9514862f08f418b450b8c8e0fd4b8344dd8776122a23ac83b0e6110d669f84af1a65104e1b0838488234594908942286cb1b543d54243895e34ea120c6370cb6475a101c203086a07ac12085ff05a60cec4479165082608e412081eb040621ac663424183d6080c3718241278e090c209823903d6080c120872305a6224435e86e30ad634c444983650aee179c40491eb086a325c57e8ca92d1e4aec67285b10822103465c44119b5221ea1ccc5b12575090e20981eb0406090437188911012224c21a82430732104457e8cdd170632a431986d7257616c48bb858d2c1653cc9b3847519c910460f58203192d0e66599884b192e2bf467582a90c560cce1fa866e848707ac10182410676223c8b283332aa6057c3a1850d083a57bc92d84fd07b60f644cd8398848310d4a29833303d6080ca7a889304861c8c16988910ad61b8c35e8d31082618bc208880903d610d4101824088270ccc0f5820314d1104635e857703d6080c371850d0d1a10443288b8c86cb07ac101841319d5090e19981eb040653d412183650dc610d44488809257607ac1018ca905a60cec4479165063e057c15e865b0e86143420e95ef24b6280431083db07b2400c1ccccdd132e1b545c1964b14e50d9637184351122202495d833303d6080c65488930a1a0e6467542438b62223c8b28729066607ac101833b0dc60b4c1b2865b057a090c28084dd14d208e418f815f19ba265c4cd8b830c661b5c33d971122ee0f641e2838289bb1074a7a8a010c1a1fda121c365057a)) (q (ReplayFast.packedGroup 6 0x8f43eb8bf49b231b34629869919022aaa6c3c507194d34b6b7c84e899030d344844c2d8bd619fa5a5c63723e619f217ec2fd071a5c02555c6d90d9a329c5a592ad0a7a1b343698aab19dd301e2558d86955707ac98786270d9a2aac54a8cd095574ab498786450d9a21f48a487450dd21b9c60392ad261e191443e91490e8a1ba43a58aab066a497436686a10d320d046169233278205b48ae9391184a24e430b974a985b1b345e74aaba55a4c3c32281eb0c4e2aac36686d31b46364454a887d22922aac95686cd0e8a1ba46074b4b8d9a3252555c6cd0db2329c55581eb0c5a4ab4366917319292aae95681eb0ad61b3436986a11b9e34b431393e319024f045a586470e3e0d2461696e102be5a7490a8aab046a0aa49ff4c2d904e22549f28c2ca7c714c4bb853d38c8a1d2a9c1c40d09564e0a9e8c40f0a0e54929e3c239065e1f329dbd7bd2e394e3e1fa8a9510fe45e29c1c72305a604c437793b6a55b4ab4982c6d30d9a33ba956c6cd0db2329c9879305255a07ac3669359198a14249b988870eca0ffc64a852707ea44bc8bc853f196d4d663668cd0a61f1b34674530583d6308c366971d19294ab63668cf0a3c7478c54a43998b660e62937c71d0ad6141cb92888526e53cdeb8788249847141cb9c41eb83d61b5c3668cda83d71b5c36c81eb1941308691a91851e6d214e34c91988da30d3c48441eba4de308c36e8ec303d618a49828a9483d71b4436b8af524de308c76192ad152a17c431288530dae1b44610865703d61b7425985090d721d149af856111220fc440492bb0b624c3a956c6b918461b7476184b3164d308659d93c118411b4661186dd24de3b0c259850910a61b5c35c86990ca64d6436887cf2576224c44788950b62477c3b08765152a17dc31286290a5215841f892ad19b14d661a48c22a6af194cbe95315866a472a988c3c3045a17ba857c629152937061f896b495470cd4bad4853a4de308c36e976524de308c98886530dba2a8c19a87cf111e1d844298631152a3b0a429c8530dae1a8465f934d14c10b5e16b801498474c5436b8cde981b2a5428e91e29547214c98a931104f61b5c9c88aa3042230346118d9783fe0d0c8574c0da62209ec429939104222a8c9ab926f10a62a8c36f86d72eb65d946064aa390a64c54988926f0dae1ae46e086dd0ca60d249b78aa30f9e223c3b093ed2eb6141c6cb5357868a4ee298ad3150dae357c61e5349869a5d6a3adc34d2396185c3ad53458d421a7c0b592150c4213fa990c6610ea94c4698893c110a71b5c429531581721b5c5ef53118dae2bd2987c2bd0cf507ae93786d70a4a4f0462781eb17dd4c1643e91490a52491a954c48709994a8e36f86290b72547a610cc7901723082937c6d70da63372927c0e101813bbe1e98eee9abf0d349ce4d5b86820d1c5e74853987a214c5ef4d59984602e463d4d519aa2357c2da8d589a9f353c6ad51f1858e175c33f476d8cb21bc48f845cb8eda172a91fc1a11f71488e12396f6a42f0b1cbd5520f88c6060423451f18c66175cafb8f350b1649dc33b51d7ac9e5bb28e4d43d290d463e04d8170a2a70f848165147a0da0654798d4711f353c0e1e696009dfb3eec0cd90389ddf1944954473f8a1e1cfa763c5210dce491a6e4c3f50c52158443f87309b8b1b743a24dc38daa16326d4c6d50dea13047984d9f8a0a4dca6cdc1d905c5361628d93589afb146c6b6c74b08da223a6b5c3cd25f9358620d84c10941355634387309a7f1fe41f747a3842a1e8a69dc13b026a1bd4a684d378d8e1ce2699d0cd1faa10ec8634d0fa5f616d49ab4c6185c20cb23b8c14701f21dc25dfc12b030d2ed609486d905e114ae20a852b0589218e094938710c650141bf9472970f03dcaec4b598ade5f5a598c3b52e592a9628d95308b3b1b942ce4481821a1202542c04d298528f61e794a090e3074caf048378a1e05ac90a86a1106e21c2431c63b02524e1c0f78277280a0dfc058964a90c30ad4a7147758a2218f48a34773828a57622ffc5b51b89179e3fd87d486571bdcba341e182be061a05cc72305a61b8c0f088530bce12b420685ff0a021afc21786ff0172133428185091dfa2ddc5c187750ee6214498a883d10da2dfc1958b7a8bcf17fc28081e10dc60b4c39180b90966142465c97c1262a32d42f38cb090a717fc28081e10d7e10bc37186ff05a61c8c05c84cd0966142477e885b1972103442945ff90c210340f08b75154a218420681e10d7e10bc37186ff0bfe02e426684b321ca0cbc593937314b6218c65845ff950a2a94430840d0bfe078421786e30dfe0b4c05c84cd096644dc8728a3d065e13bc598905b062643fc1a7918f14b52cce040938e950b2184207840d03c232b2539d4f32da928f659986d7150a2a94430840d0bfe078435f86e3196a18a4398888310fa20248c292bb147a16c42dc8a5b196608e4197915314e52cce5528861081a078437182d3166332d49878cb0950b2a94430840d081e078435f86e305a635b4314930f0e6235ac4418809257616c42498d7d15092a96430840d03c21bfc21784cd017212cc89b8cb90a1e10342078cac951f1964b5a4a738dee5d1c99c9176921716c4658849314b5218630286ff03c210bc26686bf0dc60b4c3918efd10c221bc382480b8b7216d45d8460589663b0a2ffc20303c2) (q (ReplayFast.packedGroup 6 0x212c3d293b68fdf1b643f78c9c939b47f43d247efa7c64d6411d87ef0cc245cc54e81eb0b7e18b436c89cd110a212c3d28cf527ff0d3ca8e49cda6e6273464d53e3a6b22a740f586d90dc212bc5078c86a6ef0584a06869509c54d6636c8c9e8fdf45cc54e81eb0da61b649bb93e319f21ae436c86d303d62a748b9937727c616fc11d882126e62214441883d23d62024a73926715da280465187ef26b14f8e2df862d193e1e9442b876110424dca9bbc6d903d62a748b98d91276e16fc316871d0476327c5768a0119461e9411e86df10ae21549bb8a0f0ec20f44257937319361404b144d91a3fe36429dbc6d9190d306e299885382c20f4c60d87d3104a4f8ca0b41bd8a4e0cf40b083d3037a214c3e98825276d4f8e34a84e890a7070c05d865507a60cf411e87230ad6477c3fc8c1b12da4eec14493a90c4e085c1f9c3f32b0d1e56429823a837b05841e981bd0f2a48448b293b789d21a5492b4cf78dc20e3c3268cf6a3ff357c11dc6d9047647fc65552678dc2499a9adc2c70cfd4d6636f864f0b3125b62b5896ca6a718dca0953058c4e1e949828858a3ff07ac8ff823b153a1b5c67393519d8620ce36f850910654d2631693d0914f229c54a534581722fe299ec6372a8148ce33b92330cf14cc617f8208a46703c420051ff84761b4c6794d178a4e345a36bc23b153a1b6436b8a011956311c87cc0b917d1280654e8a011d861b6464f8a0194021b5c0f586d30db243e461a91ff2662208464e937302c221f491a9232a6631b6436690f9153a28040f5862d0d324ab464d84cd0dc212bc64389db194a230e4848c8719360d3c5eb88c315d94ab632e9752a3ff149c64350f9a1f2149c36b91ff153943e635c8a010a122a7425981eb1a3e220c32e86cd0da61b6434c935321f2144c95693150b620cac2a18483226d4c562598d1f11064c16404870aa55b44cc999815d09ad43e654e86d721f24d928ffcc3301722f5287cc53f184730dc551c0b917b1280654e86d90da632a436b8c4501722f9a36bc23b0da61b5c679865d0d32548a36bc23b0db21a7c34c86d714021974a914a018a0232ac1eb97368daf08ec36b8a0119922a8cb4e8a6b0db232ac0f5862d0e3a15ac9e08aff046e4edc64c4a0184761b5c551969d14d626744cf86d919562a740f586b90d425d0457f90f919da195c5f495470dc6145490a860f1d8628049b94aa38dae08ec6118aa2a1f316fc32482a923fd308e0af86d704761b6465581eb184608ec36c8cab2dc23262551c16b19911b5e0f593050dae0d34a5c851526e621f491a92ad2e551b5e1a693050cba2a8c54e81eb0dae1b3436986d90d3252e428a937311064d4cbad8cad0c0a144c87c93330906320499853058db24c149a48c9ca61f5c6c52c530583d61b641a694b90a2a4dcc43e923526092a8e11d81eb0db20cd45518cab29724dcc43e92350a2a5d6c64e9305a4664ab60af93cea4671394593c3d3190d2a8e19a8aa324f608ec6649315047607ac3168235049e2bfc9378c9884772a7411d8b270a523b0a6d1c50726e5361e29e8c8a99ef16d4a864bff8da63152593c23b0db22c9c11d8515153a1b6429e8beb04064d146244bc798b6080c5ff4b278a6a14f467b423f8b6208fa4b8d23526b525b631791e689b71b4c64b441986aa19fa20bc50107af05acbc193d887ab080c5f342d784062f8a11dca9d04762c9c76142d58406290a11dca9d0476080c6c3423b8476364211fc65726a108ee36c86d31952368c36c93c115da2f1c350934d03d62a7436e8bc726de0cd43a4888f0ec24ae4908889311225a740af830f0ca6096454e81eb0c5a1b7438f856b0db21ae464e83310fb22f5c4b689710476213c26d83d507ae34c416a82d68477180c11d823f09d2105c20c8014978f2c9c36c8a7b27822a740f5862d164e15ac36c869f178e140458986dd0e3e194c11b87451126213c1e8933c978f4f040f5862d0e3e15ac36c8bc715da507c11b88932e4a321a5e3c6d919392c5e3228653162d2c9e5e38b2724661b4c36c8501104225bc4b9933ea4672f1c5938da322e71b4c36c8ca89b472a7436e81eb0db21ae4316937327fa21f41a491492f5a4f045804b279b462f1c9e08b27153a1b7425986b922e659e43a451738da60d2456a4b27953a12cc36e81eb0d722c9c68f4dcf8dba5f649f395149b472a7425986dd0d7259e4a124bc7953a07ac3698bc7284a080c44787611b46347c6224da3953a2f1c1018d918db230d25e3cbc71b0f1b645eb4bc7978e223c3b081eb1a3e1b4c5f34bc7953a1b743a497ad06822f1a584c529283d2a765849359260a07ac3168a9d152a21f48a486cd0a5250945f24d498ec61d2a54ec6cd153a33c268fc62d15290c6e19e831a91170cbc4454b098d9a1b646534ae595a60cec5724aab858e50745a54a9d8d9a334436686d9194e1b345f28aab0d32490428a8a9d0cb25d4c58481eb0ad61b3435c9383196d2a7654e86cd19892c26555869919021b346214a9d8d321b6436681eb0ad62aac982871d0c5a361c54e8b09153a4c140f5862d15561ae434c92410a2a4f4260dc23d2e492c261e98d491902466462f8b19047a5ef49324a9d8db21b349828d87155607ac6c88b092e7233fc0b086b90d3a1a6ca0496c70a3a0f4460d968d173e2a72584cd8719fe347c584840f0a3a) (ReplayFast.packedGroup 6 0x4a46664850519a949a62ba857324d12ede5db85b3177911d623a857aa51705247444e9d9c2210ec74e52718c121a740c18738a4d73a04755825d1be517a62b7857100fa01ec2f44dcd8ae23732934c5a524b549161e3962c9b9b49142df85b31b9949162b785712d92371a90fc6671d5547fe11481f2a3cf1ac42b785730d3a0f1c2338388a3070424ada5173879e17a2203c3cb080d35366a68cd0a01f0f344ed4f998c1e185c33c4f8d80aa5e04a004d4d9d8635326e2c3cb09ad37061e5928a9b773b0c6684db3a11244b42ab913c9b4b422489b855f2259368e84f825d1e89364676189bc9b1318ec2e782989abf15742ad912699f31b7428d85030d7e18144b8953299eb18143824c6d89821c62631c41528bd178e2f085e3010931267d883e7222d30a635d92a2984716c4bd94c1ba25e44741f08fba97931b7c8c14bbb8ca23712509c65d0dee5c7a3c0c5d12e4d16762ce8781142528560278053094d284e50985292525284e28a8a1514262f224f5c6a92d8527a63998c3e8b3b1e0463f853d18a10bf637281ff244e0d14449889123d61f1c17e859c84771b242e7823a8f03308c1a68c1b13d205ac3c049e993d2149c29c8d7893d327a42918d0693d314544f489eb1775306e60d975918c5308e628852718e5306e29c8c5098230d04a10916724ad2ffe08093da97fb014cb0f4bfb826a36ca569c34706922b4a5e8c51d0a5236925e4c16b2a8d2eee0b596ba96574964b5782888f035e1c30a951c8edf4bcc7d740bd80ca1dbc3f98781017a0e4a3a3c32f04720cfc3298746960f08bc1674a8986722a22573c0c126124f1256ec1951f452aae1df83a0953b04c49484a7580aa1ca430c83db2e6129ce394973509fd294e31893c6949b14cc2724a0190fa1cd218dc23d0635276e2b8856f0bd51d1e3a389db0d1251b24edc7cf0d061d1a4e6c629256d25b6374950a9283089492246d9848a1b6249ec2330619230e11681f290eb0b7c129832c90e73e64835819b201d214e809819b1f3520ce1bf846a8f6b105429686e726c11e5632c88728db3198493846d7812a00ca369c7292e191b363028dbb0956362226dc05505b25e04a9e44ad9a162eea1b8c5af262216a211dc6f70cba0cac53985a883d749a418b405580aa2a7436681eb0dae136c9a88c9080ab07ac54e86cd047601541b88ec288833e140d98ffa80ab1ae40f58a9d0d9a08ec2568cf70da61b5c67240158f0e005402a811686e3347c44188092da508ee54e81eb0d9a3b0c2208d1f1106202435c86050f2a1b8c38085b12a2a02e444287f923be20cc3da86d904761a641b8853f0eb65e3461f865d065616a41a1838d03f61fbc628437186e22a740f586cd1d861104419823b140233021b8c1eb153a1b3476184411a3e21f491a88830d724a5428e83708f2b2a743668ec3088207ac4198a4c88832a743668ec30f6a1b6411d81eb0da61ae43ca80b917ee02e449e8941037a1104608978d18511e5654e86cd1d8608ec0f586d30d721a643ca8bd11902230c614479583d62a7436686d90f6a08ec369869910a621d43ca89cc90eb21d454e86cd1d861ed436c827b04761b4c350869919021d6c1a687bb0a7e5aa41a180bb1b42140c7d0487584761b4c34c8c811a55214e54e86e30d9a181476186d9047607ac36986270b7e19244ed951510ea212c33582a917fe0d349b78a74905f2f8c05c8c408fdf195405d85272ced1ed68ff8a9d18461b323cac6592ea63b0c64087950172250449e8c11037a2fda3cacf8d18aa31b494a83d3104a1fe44b693a91b82294a36cc6cd04762a7434c87b512121e5436c8acd01720d3456e46d984761a6492086590d9a2a740f586d30db25d4c76188531a3e20bc43e86e3246a1fbc567482f8c0a3b0c32c97530a2a347c41985091106221c40487652576158428985b107e244dc33f848323f20cac88d8fb907c22c123dac82f0d9a08ec54e86990f6a2c84602921f0172318a3dac6cd04762a740f586991d8646644298b070f6a20cc59592ad1681293636b8be0939b30a405c8c7c905f20bc42948c388822fda429c6cd04762a74369869923322b5405c8d5f15cd20be0f58a9d0d9a16fc313882f1d86273468f482f84761a648cc8aea8fdf5c7456447b58d9a07ac35c8533269111b602487a2888b1c8c60d4441896616fc98243718a0612cc20787eb08820dc42228da324d611b443e8145105e48d4967940901b603e408b87890fce0fec2df93148d9b1b343f7917323fe07ac36c87b51a8e3174282937310fa48d49d147b58d9a07ac8b9862d0e3a47fc11d856b0db21ae434c86d1248214543da88c318b62c4c4298cf891871454316871d0a0a4dcc442887d246a461446183d309ca0f4c3fc883d0ad6058456d91e7275229341f88aaa91874f0c62447b58a2a18b438e856b17922b2c4298bea8d9b1b643da8bfd0f6a2a749ac823b0d9a1b6434c8cf50cb25d4c26688c317f533d63da87ef0db230023dacd910db208ec3f79359153a327436687b519fa1964ba984cd19ea12bc6b4c1311ad11ed636c87ef194a1b6411d9359153a4edc64e86cd0d321964ba984cd0f6a2c3c461c4af11851ed611d869912120cd432a823d0db207ac54e80bb0f6a1b5c65153b78fde08ec36c86990da232923f7d173153a4d640f585bf0c5a1fbc2829373110a)))) (q (q (ReplayFast.packedGroup 6 0xe467698b871da6516c7698b631c0e1e8c07080c525ce1a941c891990a8d1e8e30486110cee423c788945528390f9e308856f0c1215c42f282310cf90e469fd925a81f73b4c07d83911da60f9cb1683c50ae2475477083e11de10f9e76980b716c620ac2b891d507ce3b74358856f0ae61a745c3846702ee4fec0c183850106151c69287a3019603446f44d258d4a18441ac87548f4715d42b786090c3609d40f9857123aa08343d183e11c8e3a3c7508eb31bd202443f9c21704be09fca8747a3808a379c76c8e171d1a39d43f98eb1006a0edc0a382610f452e1e2b78573078e0e125b1d4011da51ede317832f0f6d0e462b891d51cba0f841c840fb9da615c407d8b6323aa39725b1ced30ade15ccab88ed328b602dc4158b630306479a5b1c0b71dd2385c3f980d1008a010c2b785731bce02241c291e700de020c1e38ed9028e05dc8b78e45175a03d41c4842f0a2251e473c878904b21dec05347f38ae2475476b40fb9da603ec3f9482b8302372a3f9d4011de10e4e09f8b8681fb15bc2b880fc872315bc2b995711cbd03f633a92c481f73b4c9ac8b631da60e34a2d856f0ae215d42b98385010603ec07e8d2481f715bc2b98ed3071a487c5b18e63070a020c2308e0d0a2210bc415945b1cce39846e880d1008a15c42ba80fb1a5203f610693e281f7051c01b83ab0d824dcc9ed8883043a575c032801301fa03ec3f983932e060e42a2dc56f0ae653ea5b1cb631da5516677b84731c69515e197873696c7186405b80d1008a010c30d86b30ade18242ba857316c6372c41581770302029490a8389070a14440378083079200cc07a8e7906b609d273cc42f0d6615bc2b8857503e651a4a2b94591cf2575c1068e98a8b328d475a8ebb043a575aa2bca351c252d8e0c18b62a43f02dc76985011b9639a25b1c17f23cd28d65b18b8d065e28d28f3c6b10ade15cc34e8389070a0f1c2334dcb8ade15cc1c4838500de479c0908dca9dd315c48ea4d039e22487c778496592ca340a76ecee907c23b7223ac6c10c5a11d2a2acef11e1a154c77f5453829a50daa27c04f02120a3a1f3c3e307ce3b5aa24c6a50d62013c02984a2951b29a45468a5ea847182434e8738a83b2aac66853ef809a4fbaa0dc3cb2b41486e0ab95ec955715bc2b8958a8daf15c42b98aaa851f15d42b9803d0dad088e111828f2435504e04580d5014d503604480a6a7130a449844e8b81f23a2a949c04904321daa745c145022d37f613081de9b9b033406c8dfc9b9700fc9494d5d8b6a16cc6744a0d941a064c0ca8df69ab3013402882a4939b19ac8fe89cc985715c42ba822304192f0608e8bb780960ebc9c44a0d9c4e069c6fd481785a608e46ba45ff81ea04d2142c6092b55019e1428f11050a18443048bb71ab22f045db861b0d6615c4153835522ba17fc0338dcb185631fc376864f066e5ac2033c22f102e0574186869d0c12458414286110cee019c1e58917250517fe117881702ba0a1430886b30ade18242b8869d06065e042ff8677059a0f2c9418a0d13fd2f065db881702ba0a1430886b30c121a746ae822f17820c0cbc085ff0cee1fdc16683cb11e202125e0c22f102e05741868bc10d3a18248b08817050a184433b87f7059a019c1e588f1232535765db8609050a18446acc6790bfe0c0c5e04bb79b9a0c0c5db4a1b83fe3a2a40bc2850d4a1a7438c8817281a15d42b782850c12184433c82cb058e07cc359861b06aa457434e873b0cee1a9438c8e811e22286c6ae8ebd04c237cc6ac8b6f0602595c74e540d8d660a1430486110cf20b1c165869d0d4a1c64358856f0aea5034234815528d20c32a06c2850c121844a008676902f17fc78844bda8aa12f440b8785023256ec70f53e3a7c639722ffcdcd0ade15c467485ff1b95502ea0583bb07723b92a05d4571df550062b785732ae14fee2b785730a1a0e229f1ce530b2e399a9e3d3c71e214f6e31686c12c5e4dca6e3c5710aea556a6accd591b8d12ee23984ba9abb15bc2b88d5d1aad4f1e74b85971dc14ab6abd8e0ca01f15e473c4e9d9e223b4c2bc8e809c7f396c7334d6b9d3a3a8a5ded5931c7d2eb630d86b325590a165de828506062eb25decbbd050a1c5c2b8857504660834308861b0ade182434e830b1ad60d541ab9003053e4584ab980e5079a4fec97e4d6b8ae215d4119820d0c22186c2b7829d201e0af46b54bbd850a0c0c5de8285060615c42ba8233041a4f1c74b81ff15854f1e142830316bd2ef62b88bbc81db08cc2b7857125fa03b49b0500f850a0c0cabf87170c361acc304869d2ae60d6c8b0915d04e22dbc75e42858ae215bc2f28233201e17ac1e786110c361acc30496b50cfa490c153835b06aa55cc8ae8284a78b2fa46558cf10172311a142ccd1154236d463b8b37183e1b7c16982390c9e07fc19b8284a76f0f3c1184aa78466403a118c23113b5286e2b7857114362a9a9d1c56f0aea47fa5e1ce5504b6395a5b7cbc314820cbc5b753618c22182433e53598ade15cc1c45351aafa388298acddb1caa09747284e259c4a37e40cd8e3ca6230f3c4ed530580fa01ec4ed52cf86de11a2526c3d314993a2e73685791d152ab62848caa955313bc2a34a1b955a16d45544a0d941a16d450d4d5d9aba16d46b352adac82485272dce5b1ca14a4e0bf817322dd2ede2b78571176d) (q (ReplayFast.packedGroup 6 0x3fe200ec01d233a267218cc31909c5134e31489c68743093c41b401d922a240c48a83a1003910fe37c9462874319840398019002e01dc1d0892112be24e409a81712ea6134c4e88dbb026200fc0218523095638c47e19021087e4e0a490c3a10cc2006400b81712ea626bc03b80730cc2006400b81712ea6134c1d08d91129602e448e43a18cc201cc00c801700ee253c492817106725d4c26989b9074226f200ec915003a253c4de807300ee135c492833907424b4c4dc43a180e6006409a8925138612bc098834f202d007600e8cd11d860076039801d00ee135c1d0892708de0e744a580b9124224a49928930925312cc494494b80ee0074237839d0966252c1a7927b12b224a61c79118924f249c9698950924f12cc33080b9124e5d4c96b8928935f249c05c8950874324e403980710032007403a8077069e466493d86f92342281c1d0813913a212ac4d7838f2162409417b90f0938f147c9c749a7a7da22924b1c2611139255e4ab82ad12c524fe49782ad127d24569cd8914934b18b431888b493431aeca904915a7822452481c945138e286405c89668fe3140450c86e3143a1aec51445378a6e268429089a68a6f149429b89ca8f2718149514413856a5bca156c6cf12050816028804d0c42185415242018a6a14f44d2405d877a104a02dc27f0559016633383b925e100464ef800106de1ac4359856f0aea1a7400880591c4e060c0bf81751c6a382c2358113087a01746fb80cf00b638ac71b91e11c5246a42bc8b9080b7016406880cf1c5e03f47154059802201644ef817f1cd1016600889df00020dbc358869d040205d40be8e0d1cc611ac21e80591caa033ca388dfa80b3277c008800106de1acc2b785750d3a478402c82f100b637ea100c01113be1ac4359811300ba080435886b30226004430c818324e213f41028793034e392a3c9c00106de1a74358846b104108163588619030613f4000836f0d3a11ac938805d1042380a100ca0d1c79016e0688b911cbe03f471f40598aea00442b791e113be016402d80c90d621acc02e811302ea4c24148820080bb00f42ba857327dd00464ef805900020dbc358869d1be603546ea8dd11a861b5c0088e9f1caa38ac7518473241e01740c08e111ad603dca64405d8002373475240119ba237546a186d71be6032c4ef80c900020dbc2b7857101fa0044615835b1c4e37ec7308e671ca64f8c72e82f708e639646bf82911cb64c24acb8186802337cc06589df0022088c1ad8dfa8023374407e8dd51a861b5c4ef805900ba016c0008dd906b6398472993e31cba0d7c23983950f261fc400882049bb3277c1ad8e269a871a943588d43094537466e88df29bab37cc06b8ef12bca37526ebc6110c12178c33c4dd593be39a26e8c0d71de1373621b8c9a9a870efcac24b8787820e7a4efc0d3019a2e1cace8dd313be375cb308dd093bf034c5c389df2b3a03f46f880cd1ba6088c6ef8b631bce165c6e6804d2306350a6e6c0010ade15c402089f30af237726a1c0d3170e37645c380d313be03346e9959d1a86065c6f24d4385224b425c3c0cd28e2381a5b1c5710ae658da07ec3cd01f92aae007837293cb048423549df9bd251c46e6479f81b2071a000ced3170e000225ed43d2c050e261d5924c81f70ebc926405f823a1e14af940019da6516c000805f1df608646e38e9080bf00043cf80010712086425e8ed3280203ec6e38e8f0abe017c02d82130ade15d46e38e0f1bbe3a640f9825913c90e2625e800100be016c1098ed3280203ec2b785752b2a387c1c481f304b2277c6f889e5a8fa57ca4f0c0e32711277e000879f871215bc2ba91e11b8e3a1225ec0012b2e0e266e38e9880033b4c555856f0ae656640008e4d1db20e2407d8ed328023b9406d8efb2b4e386c01b949f0f3d0e260008ed315565004a0580fb0ade15c477c84bd1bd60e248cb89e1092e10bc2308e33298a38621c4c4bd1baa00046f58ed32802502c73c80fb1da62aaca008ee501b615bc2b98389085e1184ad38e190ed635c4aec800b015112f607d8ed3155650040008ee501b6502c2b785732b32569c70c8389070a10bc1de8e791cea05f4ad940019da6500407d81c12ae62aac7699401281639346a1856f0ae60e24230842f16c603ec0a485711cfe00044ef89e50b6a371c25e4e7f9cf24a2a6a1ced3280203ec06d80d91a8656747508e179d2a0ad4a32479f8f3e071c07d4dd5806e00e401a8e171ba939e66e38dca9c9b3ba47694b639da615c48ea8ed30ade15cc1c480fb02923b4c55594012b2a39346f88eed01b6502c76f804b006a1dac3c2842f08c2122c70f846f16c65a140a780f50271393676f804b01f63b4c55594011dda036caca8149281615bc2b995991c3e0e2401b842f09161dac5b18785289e57747264e7581f25762723c21f0436565c73f4e458466494a70bd5971bb912de23984b69c030edc1fc928d096d2aae769856f0ae653ec7699401155537a606c80d31bc137460c98dd8955703ecac186110c122aaa6e5c04b00923a326a2d4591db5343e35e8d0e9557423c668867715563c426a1c0db1c0134a66a285b51a8534966688ec3171d2d8e77d95b91dbd20ae06183918126026c0c742019cb239441118e53039a03d404980df1c1a389c17b82010f06045a07dc0fb072239a23d1c2332389) (ReplayFast.packedGroup 6 0x74360862d002e01c401f801b118e08f444581e10036251403888cf065e00f4450401b80e600fc03888f91386233c00e86c10c5a237402a87b703c2005c02180b9003623bc44c8903047a35d4197978100ea1ad49e484a90fe1006e03888cf00820cbc00d4041914a00f647c80552f021aa401e80412de60d54156c75500ef181c30b827680e700fc03889c3119e0074360862d03c2005c50c88e9127208f419b8d75065e22ec4d396f32d120d5493d8a06807f01c447c89c3119e015401f80430a0201cc19797810d6a11ac03a8509055901d6021803f11f20154bc086b508d600f4455819106b65bca039c071003a233c95c887d230a01ca00dc071003a233c95c887d230a01dc441880900ea005c00d82090d821c24371889d0e0501de4e1801711d21c2449c40738a0223e44e188cf00aa005c20982ad0a12249438488d480e301c40398501119e007431688dd11f2015401f80432f021ad4235894f152a2552039c071119e4dcc00e407191f2237448c89c312be1b8c00b88cb03c2259c03a801b0412233c00e86c10c5a15ac38e8055007e010c4428883107a47ac4048d312d1e102c61f96fd0b6215ec3838433095211a44a7401d91ba251c47c81e1002e01cc038803d00360104021807500ee271c00e938713fe5bcc104892f10ca0a9c19b83032d2627dcb7e8649114627ca00ec9c7119e23e402080430fa60074a5e88b5065e24bc384927311120c5c4e189f8862f35cc467401d914a1f4c47c8303119e0cbc4e38017003601d410488df10ae007421283370e1249cc44492b70d760c5c4fc4425925e18cc49a401d91f201540f0807300e201d403b86630c920aa433584250b6227fc4fc96fd0039237e46791650ec21c2495b86bb12711f4e46788f90082010c31294bd13490c5e020804311f201542c885b1297a18cc46786890d760c5c67487d30b9e47ac49a8733140523764dc88f8919f1edc4cb48bf9f7a441c14190be91471bb4b58489d83c2005c47785b10b6a5bf446f488b867a35d23dbc7b711f20154bc089b928321aa430387550ea60d5c95342ad9b2227b200ec2ad00391ede0f0899c855b16fc2da8a0283c322fc3db8537055a078448847b7938e1edc0f088dd0f6e0784038801700ea0b3c01e8041113a0d4684a888b1e750ab60f088bf055a228c1a889050f6e271c46788dd921e0aa444e48cf8f6e271c1a294dd121d0d464518203138e0d140f088bf06a218f4b7995a5054e092446794dd12ad228e45f88a311ba18f448648dd91ba22fc03a87b700ee0ab437f85ef03c20d4400b8071059e23cc49f803d008216fc8498f3912c64302479c7b7126923763db8935054e5bcc4e382a91141228e0f089c7119e228c15382a92de62272467c7b7121d228e0f08351127e271ca6e833f11e9078645f87b7138e194c1a895051372078436e88a3126a24fc45086bd0c4e16fc154950891471edc4e38351068a080c4ad88a32f9e255a0f0c03f117e26e43db95050606271c329803d19d222ec49c895f046e0aa41a28869234e078245fc351132d222e13090c2884b010402184250b221894b5547b791161edc01e88bf119e097479e48cf8f6e222c45f8041213122fe01e80411e65222e4459535138e1edc11b865311e6489c1a2889323be0a1c05d88fe91170d444e387b7046e0d244f78b091126477c9dd89b28f6f00f4020886506a21edca9a889c8f6f00f40208865117d14de363942886a325f41a885370f6e223c3b090af12dd1ede00b8b09119d14de1a88017007e010c29b887d2292233c4be8ec712ea57044e8898e8a6f1edc28083510c5219149b985371126212c00b80410086233c4c088f92cd64e1c2d897d1114914de021803f06a21edc28089010d76263cae085371d8e25d229bc9cb0dce0d4429b92468f6f00fc02187b70d9611ac35a978111f11ede4be803f0086119425483510826263c36a86dd1302283c4b4435186a223e23c0c6570f010d461a8888b007a010443287b71141222e1a889350f6f0c0c4d74351923a23e44c4896f06a2005c4dc87b711ba232c46386c111151ede1a889810f6e251a48ec9bd1239274636e9356939301548bd49c7802e233a4dec9bd13870c0c47c49bd91f21b0c01f804100aa26bc445917b128d26e602a929c935f015401f803d0082269c101917b114621944ad49a7807a01046748865117525e692387631201005e00b88f891171ba4445481786760cbc40b4393808e0e4a00bc303002d256637985d10e31163e319858e92970a848ed829a802f263c00b891d0406251c9e088f89257146cbec49278a4a2eea458c5250ca254ba00ec5b913e5005e00e80171339104e039803f008601dc23294e908d50d4602080430daa18cc2c940198c521cd200bc017124e466200bc97d002e46744c740178a02143420988b1002e0d4497686a9280e145401f80430d6a1a8423484a92e921aec64087bb1b9223fa00bc03f007a006400b979a916314444cb44138a22265c280919d082605dc194898f0d76252c4aa88b1173e24aa4a5c50d12961454291851d27161be44e4494b8a0214348ce841302ee0ca44c7894b10fa461491a8979128e25449e1832f11412546932860326ed252e35d89a6926306bc0d38ffe92533e240d58f56924f00fc02189218d321a9c23549158d6a11a241bd03d288e))) (q (ReplayFast.packedGroup 6 0x4d7c975874880131404205864a800f5604233400589823342001c009000e0014001801528fd31c601a80d5249931b636e851b0e893196287937e8bf317ec2fc97c8985752d4b024bfd944e02ec52b49f982d627e25fbc56f0d921ada341c6830a364d3a5fac63b0531016610f8058962f055c22e96088c3b1ba437a84c10836104c2d882fb025a1872150c24f06960a82341c51b112a1d2428d88950e961944374851b112a4f4c58b868317e52c5e44a88870a361414a19474d877e591a341c8950a361d2c34188950a36194441a8bf68d071a0cbe040438796010a341c68317fa2fd428d889527a654ac615873d18ba3004374874d162e4f045c94c2b97fa146c44a93d30d0654ac29b8bf50faa1cf453e823910d60b4c6004bfd97ea146c44a943b17fa48c467f4bfd8a221a0e280851b112a221c5fe92310e921d2c34185f10e622fda5fec51b112a20d25fac51b112a50ec4438bfd246220d49e98bf497fb35f42f88a9497eb2fdc5f9952b17e919962598664979f026405a4bc7ad3a092416c94050c7607bcb724bbb85525b6a5d6c34d2565175e2eb8676972318b45c84b97820a5b42039c03b006e18140394b918d8215fa5b4c50d13a12b9606a82171c76504a54cc1df0f4e29d63c4801a802f005c6eb4a29802e370250ec0172c81286600b8bac81db005c0764a07802e49a22f1c0170bc5280e00b8a7493ff005c5fe49f9802e5aea3b6c0170ed9218e00b886293ef005cba54363802e0d8a4f9c0172a8d045600b811493df005cb5149ed802e5b3a4f5c0172dad278e00b96a493bb005cb2549d1802e4cfa2d2c0170b49272e00b9526938f005ca7049c5802e4db24e1c01726d526f600b920c9377005ca0149b9802e47b24d9c01725c126be00b9262934f005c8a849a5802e4a5a4cec01722dd0b0600b82c0932f005c94c485f802e217a4c7c0172285262600b9282894b005c2524981802e48124bec017237525d600b91bc92df005c8d74033802e00ca042c017010925a600b863729c1259e01a825f253d258e79e825d2131257e5728345067e2f3a4adc6b12a2e00024abc7272f15255600b936d0d6a4dac8ae815f066a4f2a4a7c6b10d4e1ab434f9560928f17dc2fe8d490e61082e330865d0415251600b83cb24e924fe96381b30342400249cc14308e60f847004015806e005249ac523270524be316926e8713012c1c4405b819e016a40bc631102d249616c8f8c923f1ad44f5446d807211b248ec6c52691246635e8cf692273b0c5e349118d864f4247fc6c111fd228605088a0921f18c4a2b490d8a5e4eaa408c5371021006e09f801a887f14fc21f46d9869e1b6208bc34f022d241602a937885e3015417846db80aa1b6a46ac41b11a9161602a85848f731bdc3dc4903832e5c6247fc71d18e123e63618a9885eb1c8417a48f58dce4cda376c6ed24d923ce237949c91df01548d444358c0a10d2474c60d2f212376319910e8c331af4a7540a38c32028a340c51b0d01045e12289e2803703dc08b400facba1de40548003001e006a1c4c0db0711232e4659075211606e47c548cb919644140d08fba919706940d18fa6918f005c0b595272d7522ee81b81a71f71159e0ca8f6487af1becb8f43d187a2141428189c487a326ec28489dc8743106c26084428403267c4bf896b07420fd44c5806f07ae00941c289830a4a0804029804d0ace21444cd850912e60f44479456791de223c3b0937310a2266a1e8c42300a6014446a88c7132612a435e88cb0b6216d49b38986874301bc1eb8025070a25ac1e880bb12fe149410083a1085e22ec03783d7004a0e141e8897f12d614941008053033606cc91888950eca159c25488c70a9223a44bb48bb809e40ac46e8548874302ec46888bb0a4a01ac027806f12e614244cd83a112920d0491888950eca442421b8567033640a48b484d690d310f407b813f29910f464bf896b0a4a194410088ef11261fe41f5860307a258c448f815f10d205ac4a448efa7ca247a3e1c2170f86016a46fc6990d3e128a45dc04d1175237621188d124c223ba1ebc3d711f922ee45d8fac87af25ac4bf852507ae23741008053009a237c479c5491835237e21188df0a1223be4a4891f12e6080c46a899291bf01347dc88bb80a644b41f0911a87af25fc100896b0a4a22ec2a4842307ad237646f88dd133523a6239911491bf244c96a820091bb18e4a4b48d580a6013c26088cf8dea128a465c6dd2a265eb2463c42300a6013c9a38699094522ee029804d183522d6029804f0846594a455c1a1033a3d9a452c55920f908064cf854700a601341008c1b12d5228e85787631d8d228600b82532c89227624393a49133053c09a813b09325342445c25f28251fc600b91928d2f005c78144df881e1ba4322833b2d7e1a5ca7f888f24e61d3426f831e8fa70f1ca40437786be0ea41bb47b784560baca9d94c08e370d7c21e83728e0f1cac16c95368b3301f403d85ec8af7166438d83e8888f1aec3618d4088871b2c233443384c21df2212c6e1095e5452209c6f50d9631b218bc14701b6558a0f0c05505ba0bc203ac6051b7612ac6324073888e1a1c2214071802e4a12021c01724ed010631985d7053100fe00b804f16d100f66b19535172d007600b96d706b9006e01d83b12631005e47c8055002e0b44bc04017919e) (q (ReplayFast.packedGroup 6 0x30aa6e8c62309ea475a6e6d4a706ed37060a889fe8fbb27fc1e793428f17572c189878b0fba0cc267dc4af121933e62078cf897d70b8448f4b0186920d1c5634683881e1a0a2cdccfb17d633fc2cd8b009b4733a41fa8c949b2b4f4cbec8ad292633fac81e819b1ee120de41b81ad032e06a47ab4837906e06540c98f5c9253004c498819303323d9a009c013126224a2009cf6d1fce06d4821400ba36e10ec005801318550f8e8e480a687bf306c1f183df1f55003e1d8800e86a30d444b1cf3312c517e62fc977a8c0707fc29c838f0c05364631882370e3a0f4c32a8d91109e209444282c50d0e4fb26c8c6910d0a54926bfc8590f4922063268880960f03a45834d7d848a35d62b7863b0c4525b68c2914905a60cec4b64d7383f233423a3c6310e8d34fe11c832f2a212cae90492268f93106c25f84688c0702ec32a925916561f243018d3e945301345144d6b878a52ba2d3c151044a27fc10691db2cda169a6b0c0372b3535662c396492915355e07096c10739352607583c5080134ee1ce9339083e11a268ac15b099d343620786658d7e1992498c195126123d603f919090ff23d443f4d0b83ae0832543ca4502622a1a582c12d07ca064c0cd8f7695c3157c82c4a5596a60b4c5b04917866e0cfc5f4487f922e2952362c0e3010919b63368f2301aa3f3a336c0d701ba3c7a2d4d0051f1e066c83144df8c0e16ba1c5c82d0ac5089e0288227010907e68b881f8863f437c1c590e283f307e4181831f16f219b45a984df0e7a2dca26fc303232a1b1c5bd856b2a562dfc39091610c4a181c8b18501081e1b142d48b6104720b4c26f8b8525c614543eb45a995c21b1c8b0860f002a485443f86e905a25dca0fcc30316f20c7c0fc815f06062b8436391630a0216a43418415081e2dcc2608b748b530c0c00a8b8503f20c0c36391610c12181c39285a88bfb46049e941d383a607da2d4c6f125c652242a1817126aa471a0fcc1f9063f0c0c5bb41f99a1607e43a1854683f354ac36383ff22c605dc6858515232a0c0c29b830903f20c2c0be815f15c2458431286070a020054686919d0de25a44979871926060d542a185b101e625bc2ea85a90946102c27188251052212c93985fd063e19b6181853714650c7e1ff8b050cda0c7c5e9466d9b4619b218fc239063e0b4c5a94b0597c64f7c5b58239063d17f62fe8b0517c64f7c18f8b6a960b19243238643160934362a38d0b8d8e458c0bb952b0d8e0ffc8b0860725c646541818537061207e41858ae10c1e18248b187251a7634340298d0b1a4612b456d90750dea2b1478b835502fa12843f8955901e61ad404d81db1375342ea9583ff1a16422a686c6c722c2181c97186c722c21824392830b1a76127c256908b093e12b4a9583ff1a170c0c5bc8d05a96e44ba67bc60f0c0e0a7c1aa82a499eb098463bc57914c1308e03e8083059d304e37a8d6097a731045b2cc3b07ea30ca574d04b20b2199c8304ae18d8e458430383352d222b8400a8c4706722fa2570c303068e2d4a562c6f515892b6e2ab8555224d2b16bb087189563183c3038d5891fb0d1c1a48aae91eb23d447e4aa5954a31dc60f8337166d2a965528ae1068a2f32552c33f06762b42511ca2314930d0c19e834917a5289657483471589288e5578339068e2ba22d4c6f32e3e16bc2d483c30fe11756107897d0de61754a3a85a694070c240fc49c38a523412256cd0b0959267e22a92c292cb020c03f84ce895b25942568d94852b0a54854862292ab0d2456d49178692289247fc349156123f65248337145d23d619f833b144521fe29493d290d70f641ed803290bb108c4ab477f83fe193c1a1823d05a64634435464b80f6082230cc3d9140511462b2887f0e690bd635b8463007b0dbc000401588a2192c9cf8cf10efe216ca22817b13920774325939f0e7a35340af8501232a0054371803d0f36202441182f5199100f69cf803d0c32355a3cdc6bf19e91dfe9cf8b848c974e7c2fdc3031709148635e946089c309248be4451a73e2fa217ac51d281100569cf816b022a511448b4009801233542fd852109c2005400484510d6a102c286850119922fa4623851705a62e141818cf10d7623fc17a8cdf121e501453545fb8012144467945218012267c4e2852109c20054004850d0892113c20d84510d6a102c2808545129e270c8ae815f02fa0cd42fd851709c62fa441188290262203c3cd8fc5205e3ca4811847b037e52ec3bf96208bf7304c296c1310a4640e2290c00919a91386004841b19750056004841b197600243778be88013106c00480150dce2dd200ac0090a1a00545bb4477946e0cbc5b24015802a002423b851b0816140447e89550d1e2d8223bcb790013002423b830319a111de00a80090606106c2868501198a32dc552921319290056288800919de0c0c5c140098a1a1444004840b083632e42708501002a22444478895101e48443b284770a56331a270c5210a5a364a23bccd3095e158c68a88f510b900569008d212402140468a86dd0a421d142fd8749095e25c4270882d1046158c407819d08ed0026286841b001232b4227869f0a1a140400a86bb1122223c404876126e6240465e8cbf1986308c93340158d761b7420585010c96148400a874510fa5142325d2010a1a343200ac8010d761b74257852108ee) (ReplayFast.packedGroup 6 0x1aa41eb80690b4d0f5e1e492532bce5c7c8f980b4817f000c11982a702520154331877109520f3ca4a8a3d02ba197c5da850108aa13549c386fb07ae021434d82dd05b60b942c9835d2332183419a8bc1015e02fc1a88cf701e658441f8891f0a2a297c2fe8a6a97830b6c16e89dd13da0db234dc15d079e135433194950aee28f421795371daa388c7358145023a1e243f4879f06ee3b8c24183ff0d352ed600182330ee20f3c4ed8663292a04a402a846b0b022ed45e081908ee3000c11981290cc64f24a2d83c922b65a4c32f85811b821abc3b88bc12f3937069e48bb58006198c3d78bb49a2f297c1fa8a568f172f3c04c806913b91dc63b885e50f16456a3b8c65f0ee12f0635486af0bde17b41bf865f0fa602644ee481d895a444488e8fbb225e3d241af8dd68fa7197cb8f478da0b237a483f478b80da0dfc4ee47718d520f24b8f89dd06c20dfc99785ae8e371c9c119812928b60f243d7915b2d260bc4509865d0b020dfcb2789dc8bff554457945c1819e3e0a2d3c0af13b912de03489a6890304a49cc84650d6a0aae3d782f0801b17b4509808480070a9c094842f2c36003457480030556199c7ef80f902361e243bd8e0c85573d2c7f280f902361e243bd888b21d9000eb0d800d054e2ba40018159025210bc0c180e7096e199c10f8fdf21c600dc07c811b0f121e9c240902d027e169c2e0822b13fe445c15580fa8b83438c02a82f10fa6427a2d3c4b70cce04a4b0d8fdf090240b409f8047006e000c871821f001a0a9c574842f224e0eec3b882ab85561e2c1ab90f6890310bc25b86670252586c7ef800d054e2ba407c811b0f121e9c001818301ce013c2e085a70456120468b45a7a1c60bc40f085a7213d12de00180e70306586c00682a715d20564094842f1fca03e408d87890f4e1fa425b85ff2262037489f903b103a08ac4ff911f07561c6c1c99113042e0f1c3c6481da1da015417890a10fa71ad412d81df000e1e364be92b08bff12dc21781292c363f9400682a715d203e408d87890fd21e9c00180e70306013c2ff913f0f1a1f4c11596171b820f1c88f871b22251f4e87682f103c242842d3c2db04b6077c2d392b08f1b0eac1d8911f0fa6444a2ffd61b226112de21781292c363f9400682a715d203e408d878d103a000c073818302b24e6423286b505e208ac05685ff226244fc89d911f207615640a383b7096d17fe00181830b834e6420d84212a5102b602983bd0109003600181592c3604a42178175015a199c10f8fdf1e8a438c06a825f258240b41c983e3074e0ebc2e08089222e00347d88053213e03841158084815b10bc7a58fe501aa43b412f80ad0ef21e1c00d811b0bfe40ea001c12900062f040c34de9832640b25e0d61b235a0a9c0018ae9085e04a45e086671fbe3bcc778821f01b201546f48199205a22648974bc1a35a0a9c5748f1100aa064c0cc8f13207622648a04003ac3646b47268129085e2f04746866702523f7c0a28f45043e03640c890e308aa097c8848003076a3582746cf4b1fca46b40a2811d0f121dec06c8e8d21d92f06b0d91ad1c9a04a402a842f02fa3a7c75086671fbe44b45e08551222e44bc1e0848306d13a86898855d227d3a7e8d68e9f0cce1e7c7ef4e9fa35a1e7c7f24e919a163a2e8d182f09cbb086c4c24e4dac3604a42178e5d1d1646b47268667043e3f7c89383bb1d2139368d68f4b1fca39343cf878923ba1dec12f940e9d23051408e8789006e03641c9924d20223c9c12f80029d1b097c0564e8b9cba39fe0948e63a606061a01ec05528ba00f4a684e5dac360a9c0948055085e39748d68ae91d1639fc7314e8b81b2199c10f8fdf224e00dc0a28e8b07761e1473a929300ae4ac40cb8e95052e43da73fd1ad1fca3c443cf81991a0a3c4c44c4e63832640ea72ed61b025210bc0be939908ca106c99c8e5d0cce46b47ef9117178300dc10f80d9028a2f0272ed61b025210bc7f291ad0f3e39742ae855f22693976895855b224938be0288e2e9cb7047400d8147206539667958e331e85393608e801b028e40c271dc0451ebd31de12e8c76826703dc0994e33875e0e4a1b4d339073a0da42354e31a076066c7de4e2f93ba00cc0e782f09c57066c0d08fc09c533f1c0cd8f529c4f5a7c05884a49c3f03bc203812901de48ec2324e1981de056420381292732119435a841f078a0bc41c2822b0926383eaf3965081f7012c07d479f828a04748e7879e80bf051402f4e0d8cce0a9c7a290e311162ba26fbc29729e510260e58409247637da705c19d1ea13806a55956b1bef0f2c2344de9854e198c1c983a729562ba40c991ac9a2f04a402a8183000e585c9cc4c318c762b7e3649176939f054426a469b8d3637a23e4c473139d1a8e0ad96088d3730c475f8d171bee060468b8df70d36380435686a3142a37dc0c187270c3e184c305872b0e4a0d6c13a81cb06ae2b7c042469b8d5a1a8c34d83bd2ee91a6e394869b0e4a1f242894adf92fa0a7417f8adf16dd381e217960a9bef37dc7834adf9d9a2b7c7874e018d5a1a8c0a6815b094137de2a78f0e9a2f3bac2948eeb0e521c9c5e5c51d1a2d2b7e394872b0a3637dc5e5834515bd37de19d833f159d37a67798e6b0aae3c3a6f3c7270e5215126efc3b106be30aa174c05505d21ada6ecc2692dcd375e1d88dd58112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0418180bd08aa1124286883706f20a8c2e7866d2bb6232a336c66d0d37120c465466d8cda1214465466d8a8e129a2e7c303017a1154224927b0df217fc48f966b117e170e331866d0d3633421bcc669045e10bc33189ff0b860b3c12c938706f22074178879f10aa173c46596630a891e7e93d891f0df213541d385cf80ae38c42e785bb028a35843cf491f8e4e0bb43088754903b1aa416e82e500ee1d542a3891f103920de1ad8129012e061c05e84550a1a015415a93c119ee45dc41b946912fb00a44bac02d02e120de094822f06b6025c0c382bb27820c0405e84550a1a1aa416e919913fe10bc0b895e70a8e12fc40e4097860203a405e850d012e25f425f883692930824a79893185b60bc241bc35506b6150c4654097860204a411780e906aa02f40be835b0a1a198c04b82cf04d20784415803f097e04e2415c837127e24c204bc0e9056a5b9c3b88097097e0a9433084ad0a8a417c7dd81ad22091b168cc91f88b93150c40e45c3809e0544a1b84bf01090aae7ea8f3b01f32ba407c811b0f121dec3f482ab219512f606b84bc8b7717242e185bb1b7d171e7a2940d1f610de67c58f2f01120de21c8c04d0d8904767ea9069028a04743c487e90ef63cec155d0d5218e0ee4555960481bf3ea47cd8fbd19ea3e3a05ec003025210bc15580bd0926037c9cc89750d6a106c0c8818f05e2514c0f2835b0722252206fc129017a0bfc15584930006015406f81c903960d6c1f186a70836107405f8545095a434a06fc0bd02520aac249819101660bfc41581e500aa171c1c8800702ba037a2e3c129017a0aac249819101660bfc4e6818b0006171a1c8c04d072212924e6c12904d220aa4bac0b102524e64232841f084238bc1c2806f1c4d20ae02a82f10d6a05741f1c46b000e595404240bd817a0f8c07081291055215642a9131075e445a42ac3b90756447a1f1c0bd0cc6387c1f145a78396101a1f1c0bd02520f8c0018055085e0d6c4e693990836253c4ba88550b4d2736094818f000610bcae4897510aa3f524bac0031e75169e232842f0b4e0ef469d49499faa215479d49438196035c7ca485590aa1de43c394872019169e7e88fcf1fa615642d34939a90e04740a3900a90ab58847cb479f9e8a3c747a580d11cb10f8e05e82ab0cc605d41f18e190f3d0f8e1ad80030252537c9cc8a8b08360f8a3cfc0bd06b604a40ba800300aa1e7c00384bf0d4e10741f1c94f017e15141f1479f817a072407382ff02ea0aac1ad8ae906ae4f3c001808512920d6c8618313234d1dc6af380b48cd319a43b880d701a23c523b8cf2d01963e0a334c0d301b6033478d40bd8cd202f238dd0451f16069c800466980f604a44d340bd825202f40c845fd9f62066c81645c7a606102225bc2a3134d037e02680df010902f6a3280bc89034e2c74a40bd8902000c334840902521204155866906020c0c2178663160e03a41aa827b13fe12dc05e85c720023e2c0d990748b8f24fc881855d21ed02f602b8cd10e1600dc2fe90011f16423483f9077027e171c2e485b907c2034405e470b9c523f2225bc4b712891ab68338f7f1f291a6e2dc97088cdb368c2df96248cd304a4ae4818a8bfb051408e87850f3a071c49f80db21ed173e7158e0b1e9902661e280988b4f3f447e7866d1f7e3d3c49c8fcc89034e6435a812908ca06440c582f1012a12dc240807d134d12de09484b68903107c25281e907090aae18185b10252198c1558775090212a4a4a8a3d280a07bc4318bc70d521f4c509971f1292185c32091f306b6062c0af85a711da250c99a8a1e8b4f18a4a4c88591012264c35d870a8b330f3c26a43d7a0d23f5484a8145023a1e243d387e9218e57141bb90a30b424322155c663060212041e794e9090228f4a4a8301046604a402a846b0f5e0f5c0e582aa87af04a417889eb07ad160e2ae90ca89bf18a435d89cc88133e5c834819b20190f8e825900d0356434a001c30300050de67978fc907c6400204cc0eb1c1d00361e4836100ba173c1cf40038006003420d8099079e0d8e0ae84d4815f21543344099801a107420d86a7015e002404c80bf86ae5eea04cc00d015e00240948663000602fc2f286b505e2160c97b806f03d2129404c8661089e4e1c1e6841f0836583c2cc82a7085e0d743a880c506c617fc1ef82a914ad0d8e83f912f1fbe2b6c3cf40bf817e003204cc6b10d5a0264bce40bf80124d9420e841b0a8502be001866309010036001823300aa198c0578159017e1aa417281cb12de0aac0069495147a11544ba84df0b25003605f82e5054e02bc331800302b208cc0e582ab030609bc02a8129081214344b782dd026a1aa49e484a307922a14929800d095a15141a88c1b11510aae119812900aa4e642358007292a28f41bf947724a6003410040bf815e000c0948055085e198c155818308120bc43d78469079e525451e94a50aee54dc76a8df51d7e3bcc12f8378815f000c11982a70252015433180bf0b4e0f3ca4a8a3d02ba17f435482dd05b60b9410483d708aa13542c9860707fe4c7c1b189ff015e03cc04d818687af04a402a846b03220dfc1eb45fd8b4e000c09482ab08aa1a6a155c6630252000c02a82ab08d5169e05f8003054e04a433193c90f5e0bc416c83c92d260dfc119915b0f5e04a41ae830107ae061c38d835287af) (ReplayFast.packedGroup 6 0x383c0c64e4da74a198c1ff8097233a512c71dc5ef1c5538be04b873d150938ae7d89059034e40b245dc8bb20b938a614891f8986330c45fb407181d201c2713cde115d2064c3c682cf0cce40ea618cc312cd60b94711c22b2681386670c9045200206a483a4e1f9e763d2c3338f449c33386482b819d1fed38660cb932a9c2f01bc03584d49c1b38347ea4b3387962ccc26a4e0fa8e21c6a706cfe50cce3f7a705c1951f4d37d64108d6ba25a4344333913e960b198c2b8856f22e6340a38dc71b160a3df40cd8ff6960b06540c98f6a8acf038c03843e59ad62c142b383e49bd306a47ce4de1a35a41a26ebcffd03663e1a6e0c095016916be277851283af16bcb3f81d723550a6697482992682116a2e0c6b30d6217026dfc06f00d6133a6d1c1e5006524c602389309ad72c147f84d61ad42232a195d33306565bf41ce80310411082e0e7820a9a7705741864d0b810652c213bc6090c3609da682c41d2d4247ba67bc6090c3609d25fac60d27592ede30397b495b7129456d4bb58b7e16e466b4baf87820e8a419c6d510652b6e36a883300652aae36a94c6950b2e0c5bb850516f124b65ee83f517a909b649683f51245099e136826683db132436587ab17ea079c0f6845b2bd20b8a225c44b0b760e124e6c663101616fc5d747c3828a1f0a4d9c033094a0db24c0c505198925d6314862b14d1256e0a28e74929300dc01d80351e41250e9df92e6927308946854931809638ea48fc543208257f22f7cb7907ea2dc203fd18f01e501861e785ef00c201fc40e48f58a7e05c2465c02b2ddd21560ce9034906f00041378de11d363a9c67a8e6e903b0f0496547d381060c323cfce9510551ab634e895a8d375b9c6ec93848cdb108420e979e8b9f17fc1548a328b9316ec1cf45c1822626022ddc573254916a661188f509a911c61e594aa807b011c01e41df81b21ab208dc66125e9024e04986ac817b064c0ce819f20a502b67b086671ed1024e06e85c080bf074c0fb85750d6d00f602480451eb1000e21786630252000c05e80970126077c23883ff007a00249e4805f030603840a68303289a04d417f8a8501ea0b74af480ad1faa435479d90cd1d5e432c08d95370702432401b85bb01ae051c5db403d88e2025c39385a9029a04ec09a86f90079017e8668fd5219641a406d805e8b5311c473f80bd02fa16a2238c093012e02f40018129085e198c1ff8471030605dc7ea90cb1e76412c25e893888e3024c04b80bd0a1a000c094842f219a41a47ea900d21960edc2af80f7103211bc238854321a50b3e167904a8b53077c0949798889f198c1bccda319a1077e33183ff03be113c0a680bd02ee060c0498097000604a421781cb026a0bfc01680f505ba5174af483811faa3ceca34811b128609643c4877b06f10dee1bd904903663fa2227c0bd03be05dc049800307233e5c82581a720190dee0d681a720110de6ad180a701123dba0efc66307fe077a167d069032640320efc093012e000c094842f0d5a433483490cb1faa017e2af805e8127025c0948663045e0c041ad83790892077c09480e307220b3c0499309030d024e02681290126389c13493c906f60bc20efc12906aa025c05e850d00aa077c23486a708365eec00441df82520d6c1aa830103be061c96083d6889353cc498933087af24fc7d390750336407a0f0cadb1a09077e05e844f06f20d541ad8301025208bc04b850d085e198c0be80e9160e02b412c826905e2078435482db04120f5c0ef437b86f627720efc1350946151425681df21150f5e99397ba86f30d6c180822f012e02f428681290cc60ad49e083d7279235ac1bc804d28ca0e440c3837b0702026c4ee897528d10f5e353919900110de615d835506b60c04094822f012e02f42868379030e112435393c9015a16a496083d70a8e127a2d4c4490d4e1aa43528355017a143402a89570cc2150c3ac444986b60aec1aa8301045e025c05e850d233200249e480ad07ae151c93e437985760ad4180822f012e1dc4b73802906f21aa4353946907024f221bcc2b5017a08bc18082bb0ee201bc0be93c106aa0d6c1818097233200249e480ad24a60e049a183790cc62f4c2e19061220e0c4c87643d78a82232a0efc5a91c52396c3c487a703be4ad2155c60f049a09149fb411d81ae032c7d840f99fde067482840978cc60ffc0018097219603e40268097017a11540018129085e0f5c17f8301023a072c0bb8085079e0aaa08ec30106060bfc1eb80f9012e02f42868003025201543318187013604741e78a3d13b6166438386fb02e23abca44411d87ae04a404b80bd08aa000c217811c87af51c407cc0970006432c04b80bd08aa11240018129085e198c17f8303060203e41e79495147a276c2cc85770df6164cb8f808503963abc17683d681f3025c05e8455000604a421785c91e7604747ea817701f1172604b80bd0006060c0be92bc812f198cacf8129012e0d6c70b9255030d025e1aa835b012e0de683f8fb1034243da04bc35b02520d541808303045e02f422a84490cc6025c1e79495147a0f9c2cc86fb06f2164c4a486fb0d3616ba2c9c0550c0e184c176859286f31f4c4d94097825208bc1bc8949025208bc028809706aa0c0405e84550a1a10bc15d89b313fe12fc2e4919924f61aa4745437986b6025c094818706aa)) (q (ReplayFast.packedGroup 6 0x170e2d98d8c8b533e4c7ad81a91edd13ee832900703363e42279c34906822892273c19f03463d920efc1df21ed12064108f0488f3348c2948bca87c70f8c5898b1b0a0a2c421e8c3d1137e27c428389d488bf1a64baf444b99a2244c6a644038bbe53f21f1c3e30a06142459743e3964a141c59a43dfa25e528c869439192be0e446418337185d0e464af8b4c80c32ed4030432b8c0e183c14e431994ba0aa457842e38dce1d14912847884cb21acafe407780ee411480081ab2115025e072930880ef01dc0c98199207101867688cda80bf0184266809702960b8c04b845d0cc6017c9b2806104ca0f8c90d832b06324b6c2d442e386b6099603082650999099e0bc801284cb025c030866304ca0f2c201807b025234ea132c05f25b6025c0a5806126ca198c13294b305460314133426580be4d943318a3d00be4b6ca258097029605cc1c8406180c2017c1aa93f080c3017c9718727012e1844030817f0296055c9b286630606587451e812b02f21324a558e2682e305e438d406180be4b8c30886f1012e1c9c030845906061c545cb4061812e052c02f815700c209940818171060604aa0b8d2e30c2e181c13a92e525e604a40b84265831a018604b817300be4b8c30a84fb00c1025e9d2809705c609940be83df00be0cac00943e3879e4922171c05f04ca0cac1f1809701d20f7c9b286632b3e1334a59844b012a37046ec8aab05c5112e1ef818a885b068c0cf8f6a87c7017c9f8835504cb0f8c1e58265054659621f1c05f012e09941ef93650cc652cc13392db1d29099604b866308e2017c04b86f1090209941efc09700be0f7c1ac875727e21a64353818326fa13321efc05f26ca4b6c1ef95f1012e3a54331817529660e421efc09700be4b8c331847102ea18540c184fb1bea4b6c74a8e2f117502fe1ef8c491835025e05f84cd012e02fc1b2cd0b1a750d8e800908b036a3e2a195ce2925b247e218cc36505c50b9e14a888c841b1d5c3ac86a9285d02fe18180be83b3103c18c40bf80be4fc410695d3017e278433183ff06b2076205fc66300be0ffc10692e525e602fcae982658e2e099a0b8c66307fe05c2106c187017f017c1ab93f08027004c49480779fee067c82f40618de202fa02fc061099a017c0ab80611a1604a41864061923e017c0bc82650aea15c402f891f0206055c030812b0ade0c1410694c10e2e55d4922807684cb247c02f80610e4e1bc408184e701260bba0ecc5ef01bd028e429906c80c31c5c02f812900c101de74e93c719ad018603b835500be247c03086f10e4e11742268c3100ee05ec8b486630c7e017c48f87510de2117c08187270cc60ffc2a184e71a06219c6cd8dd080ef017c378845f0e4e11742268c3100c2198c3aa86110d6e0ffc43882e70bde44c488490e3213e33d47a2406180be1c5c226845f08ba1bc4393836500c21d5403b959704ed01de226845f0d6e21c41aa826e80c352b430880770d6e0baca42405f865651c448f832b02fa017c26686ad0cc6247c02f81d9079e0cac04a872700c25b9c92482652cde49ec32e86f71aea1b5427a80a30d360c8422d406180be247c195809500c20a8c05a406180be076448f832b0cc6025435687271c2e0184a5986d50c761bdca44922315b5076648f832b02fa07620f3c9dd05e1076602f84cd1c2e0a8c48f832b012a576c3938663166637040ba81d90e9e079c171933306c50b8e1718e310b86037a0f3c6ad0daa52240f341d98656247c0ba81d883cf2aac0f38ada8657180c331805f099a025c599891f2bb6056ca528177103a0f1c2f7912d222e3f7c816886922110b8e84685c320fd09ae806819d2189099e6f08e310812199c06f420fa5e60f5a0f6c0cd01a63c7202fd61b0e2e017a0b8c3e301bd024e279842c80bf07b43a88171231225946df919d0d463a5448f809503f2017caed87270b5e38ec6e082590a8613cc27a8165140e0cac5d78267041e24c41b68fcb0066091c0ed862305a209ac6f080931ad61fc41d382e31f62383486587c321690b8e2ff855d191a2f746578299199907b68ce86a31d2a017c48f81d9abb60f5a0b8c6f10d960c0c192919d0d463a5448f809500be576c393866303da1d441a683551a063784a44817d02e219b427a886708d60b8c22581d91aea17f41f1c5cf081107b637886cb06120c0c265919d0e4e5eec3aa84f309de18441ae80e9160e05ac0f683e28d47017c301c91f0a8613bc0c842998686180a06fc5fd20fd017e1ab891f0de25eecb1587550cc2185c30384f302b61c9c14c84cf0d46162c0ba835b04ea387c38a830300be0d445fe80de8533247c37897bb0eaa185c30384ef09e61c9c19286cb08d60d6c273809702ea09d422586cb0c22181cae182989c4b052c415411ba4f6046a506ca0d1c492c1681d900d0cce40b20efc667220d024e0ef8092923f247c266891f1c562c149d29189233a03141aa882a960b38ac331891f2312101c4b2919d0de21c9c582960d0e2a0c0ca8d8b97030e3a541c84e2b86b638aa6f4cde91fda3dcc0d9904e9bd339346f48f609c9b06b40d390149c57467448f8d15274a0f3c8c48663080e03141c8cae91c560e44333903b034e3ef271dc3c71c1f05742674df59a2a07e41e785131be9247e48f850d0a85247e70782a30cc62ccc04b891f113a38ea707d3a51c9a) (q (ReplayFast.packedGroup 6 0x137e2dc84de9af716c45954d31881a524a5a4cb490cf91bbe37782d31a61359632d82b72d65301e30686150ced077e0ef90c48cdb35ec33690728fe7318c81e81b71fcd022604487f293971a7435892cf0001090e4e584fc8223090c2598c068127044404942e999ee0ba413742438486359217ac69d0d661ac417a4daf983a36ba62ccc5f095e31626d7cc9b096632da6d2ce3d035a37ea07cc0f9207e41bc0d48ffa8bb736942ed9017034e3e7a2edc1a9035a3d8a2a9c5530bb5364e6c98d7503523d9a570cae1208935f66be82452aa9154e0f085528bb7078484244e78bb6176404241d183a247fa048c4e720de139c81f81ad1f09022e04580911e3936967ba905103663fba6d1d0a90ce619c4b1f4d93835a35d23bbc25f0eee222a6bdc66d1b4935d67d19053034e406a4b9c9731335359e5db95f7048d352e06a80cf1e3125ce2848972828f050c0a38fc08883359c2204add9a96065c56e4d4ba0a606847bc466d8cda352a6a6c2bd2cb5352e05e8ff3034a3faa69ac629199d1c3e389870f0d6d321630786170cf5154e845855320fd318e0d581b11ff1307625784ab194d2e6e8228f8b035a41d2543c6711b4519b60cb8193203503e69d980f889cf139c82881951f3d139e0cb81a11ee90b0e882819d2071029e64280a703f233447618c9f2baa029e16180a713a212b2053c2c30a92029c194818b031a052c74a8012814f0b0c2a48c850cda44cc843814909ce05e40a58f47206a034c0e3879d1ae2029c1a5819d2201029e8438f4701a6052c81a90e7014e2a1c6ba825f2cb6433a053cf4704b2029c04492f31f6d2156124921689cf421c273834b22024ebc42a44e783223a5491584e68cdb0b0c4e8866d173604a44104b9b858627445424b8f9f46406c0cd907293e31cac15a936304de2fd45db8d7d10e119b63368191058615249e08e9524560d8a336c2c313a21524642866d13e235ec6de8b8f06964ebc60e834724592e3e64289f11a9636f46bd86e71b26057c1f18ec9284127c65cd8507171d19b6161866d0322152491c93631d2a058c6e0807902720d8a336c191058627442a480b32456208491c9363086b4c241b142c39b7212b46e882c31b72152464284351042439c1818dae886b0154094866c858736e42a48c851ba20b0c256882122660c0c6688d4d1b7627c421a8c631a6937466dc8549095a2a1489e4db9990a36e42258303190a2de26dcd4df16f129b65368dd720e136ce3168cca97570c0c185812a96cf2eac5b3832f147136be6dd89f118b60cbc53d4d41887a3f8221ac4351a81369682181a91ffd368e33982c7084135d60a584e688c71a9c2314247858e18dc4328275295a091c0fa466d8cda119a4afc95f1ae9363620e84429aeb4f345f1495f868e2f8a4a8c95f12a1359e0ce81a11ec52c761548b1c9abf3cfc87790fd19ea426a556caad19e535660758dc09a7b093c1a5927e91671b7425988b29a470f141df836c9a2318c48e943d5988a0f546774c858a92107a47fc34111fd320e35d942c98ff0cbc5194c6f8dba536c3814c498d7a1c0a617d4fb2ae219ea616cf051dfe156c734454d8a9a30ba366c6cd1a7a12bc2558d668aa315446d2441f883e30b2183c6cb268d0c16183830498631a7c3538718985f30c461785550aae4482618d081210e154c83d454f8bc61c622a6c54d0a9d30be894855f226530b684491370aaa44f227cc41d0a9213e260dc21f2499229687f855b20e915466af90850ab241fa2a7cc2d114a420a20fcc1b083d15362a685510a9e41e2616c55b0aba448a210c0eb179d107e845855b22710b0e9cc812922ea1ad4210841f03220bc404a8da2824f048c093803305864da260dc54d0aa242124fac9f518e930667c481b31ffd305630686150cf92f2ea0e8b58969f2d3c94d8c84977738a4968867c976b080c5ed4b959b5e31bc1018c1493eb27d46de4b4d9b7231cc1018c1892bf0d044af491795fe245c6234b498cae28946164b33994e140c66243e78c2218241f386768bf3146c281840f0bf12c4e32c96b29623409c81d8597200d2b8e88e91410b2e42f256dcaf10a0a2bf2555c3cf079619ea536ca6d033a066c7d04a6da03206847b24a3d8796591a512c3cf079619fa4fbc001076a0ea476f49f5840630724f8cdbb1a95275635f8b94916b143c50342c989de22d2161c2c3059202124dfd10520ea155c87b49658a3a149c688481f8a06207a182c305010920b64b8882c92bf0d24571495198fe0cf45a44931a78e27d2145d0410515159e026856685270a4c8fc492994da335248fc4bf0986579a45dcdb3117641fc2a8912e9177153c2ae908a8eaf1be43ab44e7adc6139c81a819b1f6d225e314963b003121ae0d78f8090d33c9413e82811f2116a62d48869035206b47b548699efa06cc7fb45a99f4e407c0d3905686f70dec2d4486784062b42429c89719a10e561af83a9072907660b081d8903f146440f445588aa5d8a419d4230f871e4c782436386c610b62168efc8f73440c81b81b31f711e4e5038820801f035c00746838a061a0a3acc62b17751d4631487a480b7085c02d4133827e04ca351c41f10651a6e1168d5884170884105463f8caa1ee22bdc64d0af518ee35f87928c0714744a8405981ba01622fec6fb13ed177e43196dc8b9f44f482e81b12205) (ReplayFast.packedGroup 6 0x3a7449840718606002c38b8bb900e239a430886090cee3c447788f050aba5592038c00b0d3a088c38b860922c20a945dc8c2d0992565c0388a3a985b48743e14bb9854a002c38b8b5bab2e061451dc27714350a9618182a48acf4f1c50242c9807e0d541eb42a5854a088c51d89ea854b088c00582c90992159c1528b0781e220e250dc0010ade3af47888df319ea3a02152c22328d6002c38b86090c22186c33b8dc706aa0a9450d42c99476182434e800b22c2088c117815d160e0f2c0788e0f0ee20b22583ca3b0446182434e800b22c21c5c30886771b8e0d5458382c91b7e31da583c6110c3651941528b069477088c00587170c224cf4acf800b0c22088c15a8717267a371ca358a1b9e223bc42f7800106de15bc2b88bb117722d6c50d8abe8593144c63b82c9030d088e51d800b04460f2c30486110cf2186ca558c2c9a03096c12f8ddc98ef15d42b985130b4a061a616c275177b206c14742239476088c181958c8447340c30886090cfa15bc1118cd894771c5c005495b80020ea41d88ed6851f186c304827300020dbc2b78edc844700047808e80808b39a4710895b1c9d005e02282231b95002e00581551cc20a3c00b818c933b394471f8bc314c10a3e005828f030a0554352869d0e3228ec4ce8697020203945064a3b809e3a0a50ec30316cd267634b80e513390a3e00595970d5618242b885750ae60a3c081955b143a0bd4ab68d3702f225fc50380331042021c73d8ded1d6e10cc7494a1d801605ec147c0170016565cab98277051e39446ed8e5704c2297a147c0170016565c13b86090d3a458430d86b3242a55cc77280010076277c1818dc716ce3a1c7088e7100920854744401780161aac304818505ea496c69b84808017002c6168017051e0642005c00b1cd125be000856f1bc639c463b8eba8daf01bc0348400801715bc352869d0e3215c40058a3b25fa198c07e89df002e05f476280010076186c304857504ea230c7558ebd0616371c74b8e6d258201246a186d71cea4bc4ac3827b04fe097c04b8dd2802f002c0c3801701fa423a00bc0eb0c360c0cac6830906161824138877100de005c1ff45e993be395406a8dda886f58e4256400b93960004772800b2ada17a41478e8f193e10dc21e8e1a851f272c000897f140e1bfc304828f1a6e03d44108dff1ded17a6005925b13961bfc68081f91041002e4e585e903f2002c2d78e6480170c0c0fc817d001656c44bf8a1d16cd17a637f86110c361acc2f481f906060d5490a95732d2234246fa8aa5056a2d9a24bc4970275206e000836f0c1215d411593f68bd33a8c9b08ee50dfe1a9434e87192ae608cc8e185e90606371c4b7958d1cf22ef440d4ea393be397c06e8e549cc30c0c7304e83809a283273ace750001398608186ab025605ec17a4e1d9ca208547294e119cae052475a400b9dca1bfc0008eb51d66378c0058e129bff46dc70e4df580023ad470995931c81206e76286ff000200ec9268e89103639846fa8e82977b00047368ea3177a3842022c04b008a37fa772c00107620ecc7724ec5ab4e56ba747c6ff00023bdc7738e1d001637b26fac00106de4ab2684c6ff00023b1470a95931c852556000836f26a23aac4aa8eca96db2db46fa8d089cef3a3c10a8e769cdb086c10b8e6c9a5333447618d289dc7292c16a8a6a9dbb3a749358a60939f184430489ce9db318443048ed90cf1276e037806d13b53b66553867c9dab533c04e95f89da7196473f4ed1a0663ed40d990fe84bb3d0484e825d21893b2620e937d1c5d3b1ea6694a729753ac687b855f21fd21be35d886e9d4f0d0c19e8bcc9c4f19647134ea580aa1aa4a694ea1859a185c307898909ce19dc1e297b29d3f116426649cf890e273a746c4a508cd2e6e39491b88f672e6c0d081971ef907d65db826f17ea1ecc0fa4e8b8c665ae26c1c3b7253d273e55589ce95c303bc8d847d395c2416a2acd0e921ca156487146db81021f4a22bc4570db512266748d83091139fe33f94bf0cf939d61d483b31db10f561ea8cf295074e5c1e4846492ab2a0c1a089549cdf150cb2185469baf19642a34b018d32375a48bcb01122d39ae20d95d113fe128207dc21901f5309e3718c269cb700dc01d8fda9a4f106c34f8d27093d396654982a9165921a643490c521460a0c7cb45c98c1e4a1a24acc1503fa4fd2247c495091e1722726c41b08d513762ad84dc984b1b743748c24984f1b7c6134e3d82aa24f26a3cd23080126ee24f805313751a7e34c869f094130963728c249a03000470e8e4b2b263bda244cec31a8d11fe244847e98af199c1fe4a4193da084251ccd0118ad131e26384c5010928de5208a390a3628da71dc871242938c611291da967316e42df8b388b930f0c2e44e2f883a119a715c5ef16fd35feac78ce892e347d42fa8d7e871725c41c549a199120fd465a486f8b7224048fe87508d1b499c4d0886f0bea1a326b1c3ff0aa12c7685a966921652a0e6b18b1d1505175e31985d69c4f18cc33e4e178d762402706c3d318650b5616a8a669bf732541018bd49beb4a245a74de18296534c6ebc6a708d12a8e5518c9a9ba31aec3804d2f99e243e46554d019a5e4d146804dbd8d921c626dcccb704062f626c4c1ef1b11271636a97b28247472c4e289048227048c089457b871e15ea17ac6a505e9)))) (q (q (ReplayFast.packedGroup 6 0x1ce40fb8eba8447005c076800b14de22dc0388e67044620e477642238016157442941f794322d9a038c00b2621010e008856f0ae2010c28181f7140e01c20fbc00b116a2cca07ec0110f2503b6355801105ea20ca074c00b0ade15c44c989870b6a260a038ccc10b6a32fa030c00b0c2215bc3048571276e01c2021c00b0ade15c4ac840179e0a00460058011002e01ac03784d700d201bc200800b13b6014c028856f0086000c4228930808701bc00583e713b6014c02885710acd005e00894490016276c0298051009e15c477f8e39278e1f2477040118c121a748b086b30d3a1ac400b86a5002205ec53981850086002c030941b0d4a18443a980fd2b2e09dc21b822280c31acc34e86b1002e1a94008817b14e606040c280e90a2604a4ad84043850a00440c080430022005c00586a50d62186c359856f0c1215d434e817b04ea286453980e928360f4403081f728d2144a030c61b0c1209d400586b30ade15d41528837044625bc6808a6100c233447618b6728d229ea074c6b30d3a1ac400b86a5002205ec5398a190a2611640948e6516ce0a7472b4061800256dc2aa900e80870614008c04306b60042021c61b0c12010c13a806110361844304867901d90186359861b0c12010c13a85750ade230c1788011002e1a94358869d02ee29cc0304043830600460218017002203a4000803b1cd238847888df313be05141da8a3b27460964a3e92931b8e3a5a074c00b276e03f44e58e6510a5010e0088017051e1a7439d8017002205f4021828f01d208c44e594652dce009c165891f2d962832147c56f0aea4784147856f0aea4784076404380220b1c359869d0d62005c352817d14e656b42898e0100850a3e35982f100164edc07e89cb1cca3492118c6b30d3a1ac400b86a502fa29cc289404580164c12008c0170c221ac4304869d008a065c33c80ed103633dc0758e01080e00420cbc00b154d018630d860904e6184435287531e1a49ac51b40458c22182433e804380162f2c7868ef10aae39a200bc04506b6011403080fd16b61a94022861106aa1d54030804301fa2d8c4fb8017032e2aa40c341978c2203f42b7857523c205f4076933d1b8e519474c81971cd10186022835b0c121a748b08a19008a01845ad83551d961a9430887550c1219dc50c80ed27464fa448b40ed9e22002c000836f0d6615bc2b88e9d05e22eca030c00b00020dbc35286110d6215bc2b893b70bca08c4ab986630786005cb5a83551b8e24249d1806116ce4f2422540619cae277c0764045808a0604022800b00020dbc30d86090aea061413a80612b42020c1e793f7051d0186022818502f60f440308b631cea17a430d860904ea000401d856f2b2e39e415288371c8e25bc68083ff0cc60acc94f87bd029235c4724888b1bd5018630486110cf6186c13a856f2b2e20dc0308d010c12184433d95731a062a6a152c61b0c1209c4000836f0ade2672022c2a500161a9430886b10d661aac304869d008a05dc0c18471139e269451e867c88e3186c304818304ea002c2b785710bca2ef2022c4810c12184433c82a52aea27dc0058e7908e2206c67b80b3016205f420385c123823a8c9548e85008911c6304861b04e2286c30486110cf215e42388d028af3002c67486b305e215bc2b88ce110163c42240c2a5001615bc2b883cf2bbd01162178044832f3b14000803b06de277c3b581970f0a38547218ec12bb90a964e586110c120a941e8c00b0ae215bc76c85e4832f36940cb81a11bf10a9633c801081db3b9470880ec853b39040cc8eb88023002c000836f26a200445ac40718cfa1792008c00b0ade15c46a7801080c3002c2b7857100e23aec0308cd881db03b470e81c70f421f9c1fe8e7681db000401d80651d12200c1fe8e5e8023002c2b785711aa1002e076800b00d220e4008400b853a182469b80ed00160a94240817324b60f4421785790eef266c6d3897a8af303b4029895b053a01340008edb1c063b9c6f6835f1ba90f4614e925b01da013402783d089030a7400880ed0042007c037800b0d4a184435886ad031e345450a82012a9e23d2152c29d01da0134027800b02fe05d4356925b10420a9214ec29d002303b4005800106de1ac4304869d241e004469b806687a30f44152ce4b1c6a069c7014067a892014c027897712fe25cc6a2401181da1a9434e87192ace198c0298e75009e0044036800b0002184430d86b30ade18242ba81770302060c90a82a501fa09d40f982f106ae1d5403384811d6a3a6c7388e131c5a086c21d8392890301b42ba856f03e6186c3089003009e004402688ff06f639cc7218de504361dda152c00b0c121a7407686a50e32559c308835b0cf903b600580ed01de0a941e587f0854b002c0ac80ed01de1a5c84740ed81da002c2bc82a5140e182469b885f09921202111c2231d7115e61528a0701da1c5c00585792b2e05fc14745798c1234dc3568480854b03b414ec29d06b6002a14ec00b0306186c30482750e2e206c50d40ed81da182469b86ab05ea1f0a111c0010ade3c246f78cf51cf903b6005835b0d4a1a7438c800b01da1784304800106de1844358861b0302483c50c818304ea0d5c6e38755053a2552038c0011ce215e475d400b8446002c0ae8717045e0a94acb807101e2371c02189ff126300041b7856f0ae2) (ReplayFast.packedGroup 6 0x171e31186332ce5047608e95a90b8d0786ae481e090870b840b192f890771ba48aa4831809e1c6a40fcb0d06862fe2405d1a3039e476cb9348058cbe4752400c1351cd51f5e1978a208ccb147428282d3047a19923d5ca3f000629fa332c7d70d0e147428281611842495c43e87d50e62209c2fa92648aaf155c8f2463983fe411a23bc477174516465fb86c90b221eac1768e228ac7327c7618d728a2f316c2838c668a23000c5a64247ad6a535412344258b9a210caab962286f3019c1bc851110a6143c64e8517194e1b8460e8501232a3284a8a881310ed0de6033851110a63074331850f084a33141bc881f1929109628888530a1e019c212851f0a2e322a212c067084a1b843cd886d10025102212c0670dc214444298c1d0a1e14045ed880b22fe21dc2128c8f0dc2202c43b840d0d9e18e441d8665104620c440284e30ac620040c99220921733a40018b809113214c0018b78822b31044c581151985202e255850310251da65ff871a80cf1da40fc8cb700ce4e7c39e880a80cf1da40fc8caf197614a40338cb510a253b42a284cd1b5e44e2033ccaf197614a43b481f9196e5f64448888919624b540338cac911332ec3b481f9196e32bc29497d91122202436e85bf1891019e40487eb0dba1b3c31c92df00ce326a301c5050c051f262a192368ed32dd41818cb90ed232ec393890b196a2f64488888927820d3c3e48c3714b60ce419790dc91132f6465b86bb195e0154577834312620d3461b8aa302522224656850d1d9124c65778bd924f632cc9d093b8922324441ae951b057a0b3445a93091c3124465ec8659196e1aec657834d069e30dc5778aa302522224656850d29be062c0c882a310725ad46e0488985a625dc2829417173e49cc52d888910c64dcc658490b996e1da465d8caf000636bc485834d1015242e65c8caf193614246148cb30d7652e428a8dc919111da665c8769060632da3b4ccaf0ed22bbc584888f0ec248444488809069214a436e86bb1216326c4988c370e0a12a4a6f8cad0a0a481c9f6815f2d3a296a485c6bb0a12347c48893ed12151da69e08931186d146e28287688717103c28d838a926336e41818b74923f51bc4b68a0087cb06340c58e9517fe0f92488c6dd287624169f392ba8dd715b43758d312a5923ce11e86eb03fe2a72426c56b0b7e2132409c8270eca204cabc85630326492a461c131206623cc9158137210a416c0ca8fb4916b0d6c1eb48998c8e4862446c88d1aba2d042df8b42911b2cf459c8b3a91171aeca8f486b832a3eea14fc5c9053d217611296cc886b10d403b483792fa061a419d10520ea067c80f466d8c5a3362131c21d213102f633682630179206e12492f902fa5eaa405caa3186d120631b8480853b0d2414e480398722ed466247f384062f5a3eec62d197d1f266b2857521524a02152c85502fa0a923e1cbd7040630d23dec5351ad91ece3228d6c8f270b54525478b96a602e45c0477d82622c422bdc6eb0af51dde36186c11aa51d8e6fd8c328ea7025c1b1473986aa4572000c00117351c3e0008ea488ff000423f46d38002558235bc0011bc1048e00081228d67000438746b18002368a356c001150d1086000842085cf000417346ab8002534a2c9c0010b251a96000878a852b000414a469d80022172311c001179d186e0008b968c23000444c46098002255a2f4c0010da5175600091d68937000424d45c18002593a2bcc0012eb915d6000968c813f000404f4573800258f22b8c001120915be000948885db000417642ef80020bba2b4c0012c39159e000942a8aaf0004a68445b8002116a279c001111904160008104898b00048e34481800246fa238c0010c45112e00086b6886f18c453540f98a662442048c091026e03e2203c76327a50f9e30786170ced0f4609e813b004e01e4061400d801a128a1dacf370a550bd610b821b21210ace91583d6854b30241248e3a853b0d1c567428f8d822dea145cbe304063102142d31d1499038e8fc800101c60a2a13bc74309e5074610f955c817b19b40e887f3017a3faa131c1a50fe5090e1218263036206940dc8f6c84c7090c56e9043035a3e22121c24304c621ac81e42638332068c7b8424395ba41ca118c0010e262262116c3350f65089e1dc8c568447057c6c941f7848648f2083c107175507460cc8c62832f0b4c2b4401181020042005c4c5001503f629193b481db1b7461340e98d762752038c26303a1019e2818d0c80c308942ea4045806a2b92021c6b51781005e56d8af28023020c3ee400b8d3e2b12000c69d0c12002c0088001008601bc035806109ae1ab400b81730e720112030c0110c121a7439c80430d56004417a806680870044a118011140e005c41086ad02522a12000c00b0ae20004028805313b6010c9f18986808700040748042808b496c3bb4043801600044ed804f009a38dc0cd8e048003005c000804300221ab40948a070c121a7439c8a848087002c2b785711a52010c07e40019e22065c076801104461ab40ab8017001615d42b980011cce4edc02283cf00e2089c1168e531ca2281c0908033010e01846ed93150ef9018600886090d3a02c439c8bc31519000600886ad085e00041b785710aea15cc0308ecf1dda157409081290066021c0fb8df118560d7c5c38ede83ef0044304869d0162)) (q (ReplayFast.packedGroup 6 0x1bc2ca85eb08310dce36e83730d760dd4637437380a601444fe8c4925f616c49b38a0a8593013401186330592490c05d88ec859318cca81804d00460b2492180bb11c10b263198025009a008c1649243017623aa164c3352462223c3b08373059201341c1c0bb00450dd62d8841885931aec31987432486226c16493ec86e70cd4918889110120dcc2d8935a86e71aec3728702804b014c0268025066702fc4b54025804a0c5ea95899a804b014c3c08335062e223c3b0874305921d0c9b98549004a01bc46a838309a2260a18bd25d246226aa172c051009a5eda167d7d90dba2412164c50104010b1632c8a13009a01b415e834f25e90ade359893c84d74b2439a42698c8e0cca130c51905890406545939302021192123c4230e521bd45fb4219831a4dd40c842158b9a5bf20ebc6f703ad01d603a8c5883e7204c44340ab865e02aa0f6c05513ba112a0f5c637056e4fe40e7827083c719c45db41cd8a4645e20ccc51d184106565d794a90e3105c6518832f16b9053616986e91821051624f869f083650d4996411d80fa0204041880081ff40740d38fa481f73ac483a40f1a0ea382c82b40c98aae12349d240ab83d64ada04cd6b5267a0f34123408b8a2a4bfc25640638e7a158a02bc69908c5008e7cd80631f16008c0ba804f008b0d5c2d4402380c63e2c0298fab00a23e440278f6b004601b402b8f1d006a02640b98f7d011603fc0228fa907520d7c064921d085e0dcc3f187e10eba1de40e680ab291e3e3a064cf1d00c63e2c04c81731efa022c0288f9105d610cc7c7404581320094037804502520e0a022c04f1ed6018c7c5809902e63df478e80531f5601447c88057243a051422e8fb502860d6c046825f0089026678e8f530192009403783851ea6013c7b5801b0f1201447c880991f1e04fc0318f8b00a63eac02b85871f7a08641d78c7101b1032678e80631f16032412f80d986b60232064c0531f563ea40278f6b1e3a006c3c4877b023a57947638fb48133098454c40699b9a0462031c0531f56008c03680c900d23e3c0f8884504b215dc06c8f1d03da03c47a980991f520d7c03180531f563ea41d48259009e3dac0a08057130902660288f910b0e3ef410c809881e300d4422857700da008c0f88259009e3dac0a080531f5601447c88057243a10bc0788fa90b0e118422e8fbd1f723ed410c847309b903c60298fab243a0514217803500ae0d7c1bb87e500c61daa06cc0c900d23e3c422806d004607c40288f91009e3dac134808d042e036407d80f11ea503ee0278f6b0382014c7d580991f520ea41c9871b087a05f47dc409980a63eac0278f6b004a01bc2c383831f7a10bc7194069809e3dac0a080531f5601447c8806b00da00e410a80691f5203ec0a68f531532006c12c878901320e247d8414d809e3dac078c17901e103ee0348fa900a23e4410a80390192013c7b5814100a63eac02b8f1d03da098454c8f53243a1184217814508ba3ee47da84730ab6122a034c0511f2208540278f6b0282014c7d58057075201a478e81ed04c22612034c06902e23d4a034c0511f22013c7b5806b00d201b40378194819301447c8804f1ed601ac034806d00de05347a980c903da036404680fb1f1e065654c82590ee103ee00f8dd88193013c7b5814d1ea6006c3c487e90ef61e1401b81410382014c7d580511f22009402b80fb1f7a06547c782e503321daca458fa906be03242bb8374819301447c88217011a008c03681f323c2096478e80c9023906660298fab00d600940368e0907520eb47d48fb5291a161c386845a832b013c7b5814d1ea6006c3c487a7006e05040298fab00a23e44035806d00ae08540e68dfd03c60e249268f1d0aee3ec41d496571f5105360278f6b0282014c7d580511f22009403782eb02523e3c0a681711e3a098423683a907063ea20b8c04f038205c20a6c1c103da05e4418414587520eb47d4845d1f6903c60c98f7c8193084c10b808d079a03c4164408d811a41a4064900d028a412c0d48357218905160469069028a58ac7cb4145811a41a4064900d0366469a086c0292c0d03260a692c120960d5c0644101893a1b5402e40c9829a04d401390c50396032207ac05504564f5c364830c819306b40618f9681530534960409b84de2edc5fa8d7c811f51ecb10408d838203d41678409021a40340cf90d32cc2432c080809b0192011c13581451d5a3aa418b90d10b063a240ca81c703323cec3ce87a11ae21f9ca0780a907f20ff4315808f011a5c4c32396b6862f03d480681c1059e10240cf90d302f63f54135810d2cc2432c080809b0192011c0a2831721aa06649268a74862f03d480681c1059e10240bd8fd501ee59848658387085e0ec418b90cc8763057438b9674870f070407a8409059e40340cf90d32cc2432c04d80c9028a03dca4387850f3a071c2af90cd02ba1c5c40e8455219253248634199843a086484a8df72145065607a81c128e21022086c037006a3f540bc8f3a82030edc1d583b1219a43248638483267103d607a90d303324c0c82540f5a602042482581951f2e04047ea810d021603d4013802f10ee433475780c300fa01e407290cb0abe0edc09d846f093220642178d33070e2fdc4294877913a21da064c0c9018521de0a890d303324b048254145828205148068bff1fa9) (q (ReplayFast.packedGroup 6 0x4c6c643441797ae105c61a8b730406102a20bcb7305fa2f5c374922711262244425875914b22f1c650852108170c0c65343878a9e441a17ec235194a54d45b942358b06327c6548ca7070e11ec65587c3193e08d46518ca9194e0e1c23d8cab0a5249744478761112647ac35d86df082e3274410868122b24fb4205869502be296497c83290d522f5c576854705f9105e35d823519463294211841714b221545eb94711a7a2bb4595968f0e81105e9f6841716e511ee65286592c865d4c9698bd7066a0d3464e8aed0cca30d21c3cc9f193613346d78d6917ad08d611a8b72858b14041ac8820847f28ac64e4235994a08d4a9a8ca8846b160c653823f186a08d43f98caa846b08fc61a8055046a1bec46e8ca10e5a0b1435a82dd05b62f5c23d8501104214fc1c3447b993e195c9b9887d246a46149e1975319390b1664f872d0c1217a42058c9d104205846cf851d29f108fe11a86fb0b06329c11f8c81195508fe37d805505b217a464e857108160b1436e853527b2472c0af83350e92223c9088b2709d108d62d28cab046a326c2c18ca7047e1a9c5eb8203186a11ec318930e88f7080c61a83470a761b8435d841727f908fe5eb805511ba328464d85a5195614ec2c18ca70dc2080c0989425186a22442b8880f0a42102c11f847a8b4b326c2c186f7193e13346d786d111862f5a11acc87193a0f4c64d852f0b06329c37086bb0e3a1694655854b2f5a1ed43288f0b1126223c908954502be058461a93d921d608d4397884e8b4b1bdc1e9852f082a160c65386e10d762f5c6408c3502c25f6caa2458386062dca1c1c245070515e62e484311f3115b63e3879689e7185c30780e509e5155e28286bb0d19153e8ca85e489cf0414ba141ed829250e200fc01f03d9137e00f8b6889bb007c75044db803e3a32263c01f098d048e00f8122894b007c27341f7803e07da24cc01f2625049e00f81268917007c2a74305803e0c12053c01f014d099600f826483cf007c0f3446d803e26ca021c01f0085118e00f89f888b7007c7224455803e2282228c01f118d10ce00f89448833007c4b44409803e1a5a1fec01f0f450fee00f85e287f3007c30c43e1803e136a1d8c01f0ed90ea600f88628733007c4f94393803e23a21c3c01f13dd0e0e00f85de86eb007c4f14373803e573a1acc01f13a10cce00f85a4862f007c4e34311803e26f2172c01f24a50b2600f89b8858b007c4d742c1803e0b0214fc01f132d09b600f885e840b007c4c74201803e26220cdc01f0949037e00f91c48067007c0194085803e0212068c01f0fe102ae00f892480df40cc800855f205901b61fa845080d706cc7f94053833e3e02028d007216611cc85b404f8c4e0e62026c82d0ac1009636185091165008e19b866480430d54b21401f8dae007c026804f040200841b18aa90e35008600f8201009a013c0bb8044803f0094028804d142601b4029801f25b626ac03588d31246008c0ff81b52179007e037806d14260144010801f009a26ac011806b034e248c09889a325a623d431c88d280d7248c50989ab00a2013c80f9007069e07fc4694053804a01b4029804d0046037c1ab806a80df0d340cd806d015601bc46d920311a501be055834d00da284c026806f13ce26ac05d83f51f3901be1a6806f00da01449dc40ab869a066c037806d1426014450293b911cd01be1a6893700da066c464804d124602ec1368f9c80db01b402683430706248a036c3350156066c03688eb0de21d5430b91cb118901b619a80ab0336239c4698a1311c201b403786ff0b7217b406888da833708145588578815702ac0cd829f0672232214fc0ab067a066e4668343123503461fa913081570cd4509805300da01bc55893210d321be437885ed22c202ac5088a0b136a274c0cd8a16815701b4509806f066a4c8437885ed040a19843938ab108e2091437c8053009a014414d82a701a202ac4ae8c3f12c2254c0cdc5b9257d02ae19a804d00a20a6c10286610e4e2ac4238824526421bc437c82a7142602ac19c893a815702ac14f864d03350a7e2b6871d06220cbc44f88b9115e000c2dc9745115902ae49982c905ee02aa0cdc4df067224da068c9ad135626c44a688a90c860cbc26f4025804a066c06882e512460d0c469425b8b5205dc3dc40d1833600943318053009a013c011901f21ee43cc1d580d104b63f62068c02521ee014c87983ab009a008c068804f203e066c331801b0f121f9c1fd425b81a20fec3fe8d71034e588482b81791e8102ae026802300a6013c055419b804a014c026804f004601ac0d980aba2a6409a035d0f707c243ca012c0250a2a014c0268332804b0094055806b142601b4037825b033509fe1aa867c84b702ac18b406b943e54ac03540ab804a0a7c12d833501560b240268023058a0d54046827f11a102ae32c85d70de226a431686c1058a3204b5a892311a6253445482d301550b26026802300a6014485983e12169096e012825b053f26dc026802300a202ec06f88f106b2196c14f425b80da01bc509819b86aa3b4a06fc04d00a64c8c011804f01be066c1f09026804b009412d806b8c6a5064035806d0619096e012896b05920cd4918888f0ec222444048893107a1944029805106e6285c4fd92b906ea28249b386570b625ad41aa96a7117a096c046437580da) (ReplayFast.packedGroup 6 0x50c8098141008e067405190dd2cc22784871808d076e12e486f8453056e43b410f87ff044d0ade83680d3006a00ec2178143202605040238ebf056e38f4190914d0dfe429c10b928e8973034caf543c19e7a00ec22e90df085e04a40c68143202641b40a0819d01464374b3089e121c60234007821f0f5243b21b3d6610b410d7e99c90de82f3050c051403b8286404c83685a1007643940a1901320da0504023810302f23cf4069819d01464374b3089e121c602341db94c121320d4472e403b8b72327c6dd81570972050c809906d0282011c75f836721c6036c2db847d099e2c5c1d383c1079e437c87090ed00760d7c2c29099043a4c5c59845b78b72327c6dd8ebf0ad21c4417743678b72327c6dd815709723afc1e584cf06ce16da2dcc157097241b475f85a521d2157487183cb099e0d9c26b85b788fa15a417745b58286404c83681790b4116968368143202605ec2d0c193209916162b494c08973050c809906d033e43aa066c0cd20d9125e10b90a6891f438c24790c286ef4ce4bb6414382860d5c1bb90dc8923184402a86a10d3212441129301092e0adc016961286ef0ddc7cd84b9035a41322c1c35b218512e60548142872b437cbb68dde86ef050cafc80272601050e0a193032099050e8a38bff1cc5033606980cd1e623cf2032c14308e6437c87683af006a011c2c190c309720ddc48387e30fbe1fb41ca85950b2e16f4853858500c912e602390ed21be11cc0a1858321860ebc01a85a10fda205425c85c50ebe034c1ad906c8b43160c86183af006a0e542ca85970b6a16dc85394390b0b56fc0658f9a8b070ebc01a80d5043e1dac3af94390fca1fb41bb85b5072915f6b238f9a8acf04fc02381dd04da02340ba821b1e7a0d4406a89848ac70f042418d148a9f05dc8264537ac563e6a25ec3ad076643841b090de891b12f4a3c430582ba0c1426a429f891a159a114c229053d040620d810086cf133c37a84d683ab0d842cf94912c2216840ea836708e114862a184fd0c2a5a442a444bb827e00dc02383ad0975123e35883fe88f71eec63941af9aea06ae23d81af03563d7223dcf71036a3faa222c6cb0c210e7e20d84a1094e12fc1cf411d9816042408e839e881f0d34091438b80060b1218cc42b00650b3e19e83d30a66058422286910d0a1a2c3498d2c853b1c841e98898809b1cf416281f91b7611ec00a829d232a123c02682cf26c60b445ab8b9d068e2362167d19508f60c645ce404d8c0a1afc36e86450e3e103c281853518da17e4026838b059e373c449888f05a2199c8ef921126c650244818aba891f0a740fc8b80853b07e400a93c1053a2b4c247868302be5112247d3c1002a11ec0fc939f053a2f446ca8891101e224c8f5919500aa36646078b2d2d0e03f46ce8d6f07c20d54a148e5901190a769e0801508f60a7444886dd091d0a7636e91f712560a72247c8090f3511ee23c806308f61eb4a9a801503f233e45c0447b80c611e400a81f919d233e466144798e7a0b1218cc015053a0c62233c25502ce48a218cc5a3112620f431386bd0b7e53742be82a703ba482c18c442d88465ebc00f44178d76242a09ec14b274a04f409d894f08ce1194017808127290d4e2938dc8862f1b2c2a1841b0982104c4ac861109460c0c24742d783f20de20f5c02b004e02c418b41e197fe061a04cd50503d64e7c04c880703d618f48a286a1285102660f59195013221c49bd409983d61dd440380990ac60924a14834b05f2151c33186a1242a0ffc23c96a902ee422c0f0842c852b27345c0423fa8120b120f5c1eb047e0a540f5823f188e08fc0f590f9082d0a560fc8cf0847f201c3ba82c50eea14dc04c823f0a1e214c1388c3922fe30ca138c0b917b602e48bf8bd4847f143c3ba853710a602646628379131a264462192d3232a2bec64a81bd19b50416082856f030d07ae0fc81eb188607ac11f8cc50eea214c1a081610d060b1211fc1eb18ca1b1c5c041eb83d608fc63286cf187a080c63286cf17bd08fe20b80990b7e1dd42b18529059d07ae20b8b770eea2d8420785630a061a3a04cc7750132158a08ad33d079a5ad204cc1150c7a1c9404c8743058e50a4be088110d42206c0f54099822a08fca8291950cb2026211fc63d0e4a0b1ca148811002a07ae1a9865b048a1fdc92182710b0a0a540f5411588f61dd411f81f919d211ec08a939f145613a4634411583f233a423d8ced05ae045223dc1f919d2105c23d882e89d302e45f1447b882e07e400a8cf919d1105e3ba82c48817041409542e781ca0b9a162c2fd0cc60b145768c870176102c6548c9f07fe0fd47d88e9523f24dc48be90cb05522962205c2c515da102c655841700ce321c17e84e9069a30d45eb8c9f09d20cd433183f50a4e0ffc332847b225d13a639686632eb2327c1ff88210a260fd4896447b8a7e327220bc2fd193e11bc1628aed190e198c05d83f507fe0e1e7d8944b026e4bcc3c642c5870e0b1464d438788164b4c65542c5881632ac8ce8ca7069e0bf433182c5002a30d493d8ca317ae16e419c8386858b321c29c8c9f05fa321c2058cab233a329c65486bb08de017c1a7866307ea36bc1ff90f51b920b1461a833917ad102e2058aed0b06329c5b993c10f85102e5b9840b05fa105c2d885bf19422dcc2498a5917ae0d14913889323be))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6a0e3c6f1248214549598335233a071c0b0919b06364e9c56341c7975a071c07b8c9c838f0ec43ee919d0d861cdc43e918515e21c241818b5681ef1bc492082bf062d03ae589916d01ee03ac204403980720d54959404b80960124859419f82d6067a0e0cb6d169d067e2a4839883271c8c377418f8e5210b20bcc65d03ad05c61aa88b482db0d0c47940f7860603da032c6d500c9056635e8bc882930884405414388a2300a099c61f09e5049e32c933c824318a433641198d5e1c3a008c07d0021043e31b812682173b5414d40f7858e359a06dc6af0d49034e26484cb010900e616680d10bc2034c1f38c0706160d5401c939122ba48a435086a90d6a043c24588c101af059c0194039859a034406b84c900720d6c06982c703f2029c28685410aa6287401540d7859a0c2c1aa8039057a0b1c1ad80db01ae370405a9465004e04e441540db86160c0c15f812b0ad2009c06080da81af0b341858039057a07e41ad80cd030e50dc21a40d3859a03442f0830b06060d5401c82bf05960af416381f906b610cc3398671078a029c2b9842101a6035c06d80cd030e4b040158b6f138623fc5c740db814e05ec71240d7814e1b2c19286b7160205ec41540d381a60c9458086a902f60c9a069c51302da05ac5df4039857e0b2c16382cd03f20d6c18186f5098e034418585e1091630c420980390ce619c41df8421230e237c8ec80cd830e16bc0c840398dea0b3416584c70616122c35082bd01a2174c8cf85e118620d5479a82c70606280c23781f906b60f9c8ae81db019a00e43e980fb23ba2dbc0348313068a2b6201cc6ff154a287486b906b21b2425c85290db0292036c01c821d00925cca066d303094612841cb83330a8d032e0b5854681530e5c251404d85f20132051c50317b502768fc85a880d305c45a8406587021294bd94037815200da01dc6a1122900de19382e1271900d609a813b084e042c304402b805603340158143202600d47cd80cb034e00ec79e4035a8e200ac75f8f3d01ae0354247402b81ce023c01a855923ba00ac7cd81432026069c2a740358056050c051803521c20efcab4403580563e6c07390e50286404c01a8fd701ee04fc02383ad036a43ac03295d902f203bc01b90df01ce43940a1901308e60eb401a8fd701ee04fc4e080690b8a07f4876406587e2039c87280351fae10bcbb6843908760f146a490e908020c7c07791950b5e061a01bc3c5024100ae07390e501a6023c073809d21c2019487191dd01c2039c0a19013006a3f5cafc944b28e200ac0438f3d072a00dc08c812184260564042411981ee04fc0239618806f09ec0a19013006a3f5c09f8037008e0f2487680590b05019607390e50286404c01a94712c8e3cf41e283cd2eda019204ec08f01ce050c809809d20da0d9c8ee409d81c251c4b1595f920823cf4a25904d013a1d340a19013006a3f5c07b813f008e3afc8718119100a11c4b05805d085e16042c482632bb104660738143202600d47eb813f2eda1232047c0e721ca04cc87080351fae023c08c81432026063c8368193209a028c0ce90dd13c2023409086050975063e07390e5006a3f5c047811908720f04874413381ce00d404781191c0e5db208cc0e721ca050c80980351fae03dc09f8ebf103204641db83b307760eb425e878321c6437c87690e129221e3c2cf813303aa429c17b90dd05ce10c4051408f81ce43940a19013006a3f5c07b813f008e11bc23990e1033e04643c4808f2b7a0d7a047c1432026067c07390e508e64384237818f20da084c04790ed043e160a047c1590286404c01a8fd701ee04fc1e18d5706e6023a0cfc0e721ca050c809847321c211bc01a8376831f07040a190130146064c0ce904d21ba089c9794121842e086c8538df72131039e0738143202600d47eb80f7027e04840c7819f2a9605d4047cf9b011e3cf20cfc18f0242050c136418f8286404c826818f032641b20c7d04d0242050c80981a728963e6a090c1432026048415b812102ea3cf40a19013006a3f5c07b813f01ce023c29b412181ce048487181430146050c80980351fae41b406d827b01ee04fc02381190f121e140ce87c10f3a43740e38291052e023485382170ee60fdc15840e78242050c809842f01ce41b4051819f033a43ac86e818f2312120c87082290286404c8368193209a09b697980a2845341b48718143202600d47eb813f006e089c1c48a74831f050c809906d0146064c973904c81cf056c21780351fae0f04874843d21be0f1c26b80e7078e050cba880e101a1039e21780351fae0f04874843d21be0f1c68a846f02b6135c09090e30286404c073813304da1e42073c12121c610bc2b190e1075600d47eb83c121d210f486f83c702b6135c0a1901301ce063c2b39098831f0f1c0a19013006a3f5c09f8037008e08a4046835721ba0d0c02c871721d9039e01a818f01ce03421e0c143202605dc15bc2b7209909b60a19013006a3f5c09f8037008e09b438b808d21da03741dc8c1a82430f2c1e0904d0286048480943c1abca59840bc42b783520d5c86e426384c643b2113ce29052e125c0464121834e15f201ac03502e641340a19013035243741ab803481a70e9c1db964721c500ee0ba904c806b16d42d28f3d21d20f04872818d007641b42ad8125024204a40698035085e) (ReplayFast.packedGroup 6 0x19fc60a8633094a19f46bb92f301e6025409482f103d2161c0cd8b010b25086609980710b920d348e541ed843204a40f6421983da01c4512830305b204cc2e492150cfe015439582f10466057498180850546131423f95d12a6e58549e092f3265224820f6c071060604cc33f815d2ce9040e2a880a7265a214a038c2cd060601c409982d909321ce41aa860f0c2e0f9c9e78229079e0f0c08181ed02f6067e2a8885280e30b6402a82f10e720c0426e807082af00249e4413382ae04cc10c819e83eb0c0417f808482af04cc10c854b00aa1cec181815705b208849b791cb27220bfcaa6860f060210240428f99078a0d6c9fb81f505e108869e092d1026608642a5951b04420d5c0094221a78204cc10c854b00aa1cec181815705b20d5c05381f50a2605f4178844910aa00249e4822126721a6c9b3421982660d3464087952a864f3c17f954d0d4e188418080851a4611542a141f583ea107c0948852826704cc37c8c80826704cc16c9215043203bc0728301258208b42a38362845b0b64099934a84330bfc18082d9026648549608157010a0efc065849e826708641ab82490432093c191813304aa59443b4818684330c0402a93cf2582093c099825304aa0b24310815705fe05ac0b180331a4602140778547093e0d849e4873b1042144c53641f58252144a0abc30307960b640ab815d05e208ac04280ef145201543958dc509aa131414f836282af055c18181291b8907b6310825504a611b20f2d6cd2dbd03c611680f0829f053c24841cf843e085c85f40cf8c520f4c32385190ea20fd4134852b07d60fa42b08565043e033c1d781ec8363220c448935c835706ac0db81b903623d520b6d39103e90556a38829a82835a4436d409b80f6217204bc24504ea182c04d408b8412476c1504089801e0d5c0ba9156801f0a440aa808b001e13848a7826f0e221c5443882490e5648540b6844a801f073c137914f0282474404581550522138439581e513e2210c0c8818d04324794226842f0d96130422e84ad001e075c00b834925e62e3c19087110895003e85c90cf1e8e439c04482171f6e025c00741e5849209bc8a782b0839f05ac1cc408b8492453c1378871053209248a7826f10e248540f2815505225eac2708bb7260621c40b582b71826022c05391d1039e556c0048296856f1edc6c5408b82d61cac3658c130116029c0bd800908d21acc02e96d907be2b8c67042b190e20a661ab915c852f1bcc2b841e584925eac1ff416d89e20024289414186060552007d0351e8e443484391290282003a0aac291049213848a7826f295a21c48ae921526060d5c9b1815502da06440b58513001215c49df843482db09bc8a78bb709c20924bd58291295a21c48ae921502aa0a5c1ab93030dfa05b402e849f133e06420b6c29104de453c5db8bf509c20924bd594ad10e2457490a8155052e1bf4353869906ae1cac0b5884302ce064414c8d3b08fe07940b642999602144a14bc87126c653cc1ab8371052e0a620aac3dd02aa0c3214cc6fb05320574a1385ab054627fa14ccb01014e05ac28942978f5e01742d54291976e0d341484295852a35fa148d77d26f509b60aa96fa83af4a44679412b82ae080401c812b02521b6a095c157059610cc0958039099a08041e7835b180e008426688531176055c242847d0a8e2304394963102d2007cb7d412b82ae08041e782cb08660b344ff80391d3e04ac31a8bff0cee1cfc6eb845f0e7504ae0ab820100723a7c22c83cf078e0b2c21982cd13fe0b1c0c2851308461ca40bd845902ae0f9c60380a503ae13fc242801f0256186c01684572ce2163a131c4c3097e080211ac355245d08a616582cd06020b9433b4227844e3f8a000c16502d6366c000422788722a4206ac0dd01aa3d12110c6fd0ae1087611c832f0a3a05848cd8603063a209c3448887121d086e8cd887d246a180a109c33b05a61ba448f41d98d7659e20eac92723f6142a0e3c3bf0bc219fa0d3c6f11b7905b61b6803281d70b4c11e864f03fe1ccc3df87cb1092069c43c407f80fe0d5c959407f8de20ec48ce82bf03f2198c03f978d038e075403381d901d62bf45638af515e62bdc36081310ad60e3c49a82350d961b4c0ca902681d707645d6807f2f1a019c0ea81c703f205b418180eb00d231fc169829919c905b60e3807f2f1a019c0ea92b3066a0ec40fc816d06062d4a0b6c23d0e1205b409887d119ca335ca7b862d0f9907668ce807f2f1a019c0ea81c715d62f540ec816d192107665d681f9060603ac51a41d788520db20ead19d00fe5e3432c80390ba25c9c957867f077e0e7420080310c95071e5d6919d15b201fcbc692b3066a00e45e28c3b1866019c0ea85d1038e30fc423884903fe0e3c3fd87670fdd07565e2806702622b6461980bb0cfe4b44a41813b1ed5071e2d885d113d101fe5d6807f01ef0c0c5b0407f8de249045d6919d057e07e4181830b01d603dc03f81c7062e144a0e3c2bf07ca35640c88103062e04aa03fc1c703f22eb401c830301d611dc0b0830b0de20afc33f87170e260fec5b385510fa605f42b7807e81d70c2c32c803901d5071e0e380f7975a07e407b8820838f07e40e38cc7038e1bc49208515175a05840ea914b0faa209c07b823e83ab1bc4920851525660cd45d6919d03f22b5407b82d303b2)) (q (ReplayFast.packedGroup 6 0x3dc62141fda5a60a5c61983530c62292c3168c3d0c4a095418c8c411876590c61c85050cb21bfc56c8bbb01763ee411683a9044e049c9df81fc86a7095461c8c3b052e141435d8731110a1fe412a8c390632310461d851d052e141437c86d115b236449d48a4b07e22a3a18cc2970d76095461c8c3b259a30ca12ac2972f1a310412a96290a02143461d82c50d8603dc621860506a630ca12acc3b04aa0b1418c82970cc60ffc5e98509225e13b489643198c2a149c291975318950956331861506322b6461993ff04a90c661ea831918650f563318615189a5d4c12a431987b609ec063866307fe2f4c12a80bb0a4e14fc7d7425580ce017c1ff8bd304aa2b6461d851f233a310c257912309da2f1409e8131205109561ff8bd307b609ec0639626836b21d4b6f9229064e185c12a82e10bf905fe4b28d8f0a6634720a9c27f030205cc8e68153097e0e242e74153830205fc0a9808507fa52b4115867f036a0d441d78d6a84ff072c1ab818102e60c6413f872727e21bc429083030e2a1134273427f863206040a980d106061c4438a84c908161ca46f384ad04fd0f3e1db8cd4879b333c6618505057d0c66266812906c90876282821c84ff13241c4913c836b09bc1a88a6480a706d40294229849e4dc2113c65904fd05761e7815d010906b61138c9e81ff10c438c40ad9bd20dec33380ff035a3dec0d480ac835b06cc0d68ff481ff0dec6f4866701fe08a215bc7290632007a00ac015056d033600a80cc80d3005403443cb802a2e321e1c01507a9044600a8110838300540e043c1802a27d21dbc01515590ece00a8b6681d3005407443b1802a0f8a1d7c0151519005e00a801683af00540eb43ad802a16ba1d5c01512e90e7600a8a84872b00545b74389802a20821c0c01514f10de600a8dac86ef00544cc4373802a2cba1b8c01516890dae00a8ac086cf0054591435f802a31521a4c01519dd0cb600a8db68647005456a4321802a31d218fc01519a50c7600a8d208637005459a4317802a2c2a17cc0151a550ba600a8b4685cf005467942d7802a31f216ac0151b410b0e00a8c96857f005467542b1802a2bf2150c015198d0a7e00a8be6853300545c14297802a3112148c01513290a3600a8a6884e700545164271802a2a7a129c015167d081600a8cdc83ef081443a81f7065a0f641ed824585c200ca11fc21f0b9502d6394857501690786121947103c202f20abc36b0856055a11cc05502521434764818a83e7141429186bb0dc212bc0f9890083370154094819b08d508b600a8512844305cc7644151a1fe44142aa9074829b0544355400587420884717814d000a32542938359045a299c1d48b80845b310c1978b8117ca08b467881f98a7e07e2110c0551701053639483a10836393400394f11a0a58a427e851502be05ac6788b8100062f946ad8ce9188605348af82d50aea2bea082c359269a05ac276831081df01fc32c96b5024e045411082ff03ea02cc43281ef01de1bdc2f540ef80aa1c9c92080ef0a86041420c842905d908860e482ff044103be31b81eb26d2015432c87272f1a0b240fe94d50baa03bc1748186833314140b0851d033221f448086870d125054271423787ae4bcc70c422d86765a048b38834844f089c7f18d412215081e9f08279040e27b2067d295019d088e11182c32115088e0db81a52001002609493c900121192110c3cd01de0212105c5b10b7e124c5ef41f98df25a840c741af8c2e082cadf827280d7088c0d7806b1ef107566748a7d14a202e4523411f8de616b2051c15d0e2e1662031c1771ac1013608f8186802b018c026801504422d841018b5280c70134a9a80150e86088403185111225018ea9a80150442018c6208003058a028c67c8c38814700540fc822125aa30f40ea876280c70054a9a81f90442080c5f18003058a33e440192d517be07545ea4059827e016200ac01500c6028c8ca8b7a814708841468bdf187a02e423c4063802a018c6238b6110b6028c2878c3881472d84a9a8c410442541452594190c4a1c8405192d3186638345e98ad90c8e08dc42640a396c254d462082d710b5026605d8c5080c7018c04c80a30c0233b2051c01500c602640fc822d1709026604c873d058a07e4a9a878a8133088439e82c50172026405192d3047229946618c9315f218bc16742398e7a0b1411081f904e2214a051c73d058a088430281f910a613345f180a306f244da031c22103f2214428782390e7a5e4c03182c500ce36bc05c86e117aa283c5f1423990a200540fc8b8519da08b600193c4845341548278667209108860fc809904520884533422983f208a46624221844208e40fc82290e7a334459981610a3a08fc4149273032e2f92110c04d044108a62879634844307e46214219954233445228203149d002e00580d083db184c950419f95b2219c59b415787b600ca081c49509fd025618081ed060604cc04a819f026607b403885c905b2485418180952a6a214c2d78552812b04cc038867f046607b4181810305b204cc2e492150cfe30545e386372d662d2c5db93690cae585404a85eb28ba0f0c2364103826607b410c82d900e219fc11980550442040c38380a702520bc434d8228820704cc0f6830300e219fc02a85eb0792055c0814229801211a2110c1ed05b204cc03885c9242a) (q (ReplayFast.packedGroup 6 0xbdc56b8ad106462b344518aca80c353cc104806123e64e442a4839514460ecc2949104810700d402f835724f60044099835b0cfe512c5d78059a89a4e845f1886916821df45904011806a09fc1ad813306ae004493d93210d521bc4a528d0b06ca0f1c08d8e91010500461ad808d006a09fc099867f06ae0044a5283c71cb6133413d8365008e4f04001895e80230c0c073827b02b60d6c046803504fe04cc1ab801105360cac0708309010a07941e38e5b0466011c4308395068e01a2008c035289a1c4438a827b02b60d6c046827f026619fc1ab822500b2072c04289ff01a600440a48939078e3f2c043895f008d01661129391065258ac045404783fa43dc8838fd9008e0162043c1df160a06dc0d483df0126379c225408384660bc201ac10b06060154041835b02660d5c073803501ba04bc93d93a1010d04be52480c881bb0f849e793a102d103261ad808d0cfe3b3487b910703be032406e83b9043e2f8c80f804706b6023409780bf12ce3d0205fc1751d2a16a201ac08d00aa19fc01a80bf1d9a43dc88381df019203741dc821f17c6238c472901f025e4bc205fc055122e1cac9e782d9098a11fcaa580bf15920d1c40f403580aa056c393927b0eae1be43aa803508fa512c30382ed0b1a073a085c08302660d6c33f83570396030c1158225061222dc085815324f61d5c37c8755090e512c3038dc3039f2234883903b03663ef20a9c08d0cfe2afc0ef92b1122e00dc58282f7155d042e1128087a89621a2041c1cb010e4b4c099815b06b619fc1ab80c3010608ac112830909ae042c19581e50056370c4308069072a0d1c14a91068187131c69d4087a5a609ec099815b06b619fc1ab830305fe4f04046815301c202144ff83c7097e09e40f681cf065608cc430946501860d4404381d52a1e387a119c32b0556055413a93f7005257e20f6c939234623bc13783511dc5054e17f805502b60d6c0998357053607b40e589ff04f224e474884c502a504ce11981cb02b904460888852812b04cc04a835b0b920d5c8e542b7a6062e92128c5cd042a53ccb26424d849a094415b4223844620ca1eac50d09f10f4e05d8b7086fb5a741ee89c886a717741be8ade868b2de416290af16fd0c6620390ae862b14242828c9c84c3141490887611aaa0982010c5430042151a125c17d0fa507be668819f078208645e68747183d079e1d9802a821f124c9c381ef29de17641bf824b021e079a14ed23507a6098428c84e50d220c5414e41bb8faa1e6441387d1101e2434abc855b03750b8e3fa87b10c9202ec29391e8837704c429181ba85bb07a4640406d99d218a403642b38daa10920d4cae903522c12156c33d02c23e9c979905681eb1a6407a82ac852f4c0c630930082db4dbca56816c84cb422491f910284ab1d4c03b40f1856603c2103c0f1289a16a20fed51b203d07ce2828bda83d31be4354834d064e05ac2a193f282d30d74aa5886882af05ac116412dafc2467c9fa4113a1561eec85640f780822f12059c0b3242d02d601c95f6808303dc6238297186602d461f8169187a30ec292925d111e1d8402082c5152a18c4525815716c1010607b8c47186630ec29280b5187e0a5c92e8891101205a461e86510dd22d84001812907523104525863111ae30e420e94df0a1a12a435181f318860014020806703d20e3c19982e304ca04b416e811283e7537c25486bb0e0905a65b082970c5a15dc05a8c3f186603dc62380551876149446b925d1872224444788090ec22a549b982c50a0204a4a6f841d000e34142548159000a15220abc2f3092635ec56c40b583e603dc62386e903fa31045b08c3b052e055c3198c3d0d82183461980b5149618c407b8c470ca2149446b87451872224444788090ec22a5439882c50a02537c96e95ff095215240b2816904aa081a0abc297186602d45258631057a197c07b8c472556310c35d8c3b124e235c448888f187220243b08a950e620b1428094df025212a455582550cf65354af28190816b0af402a863705e64da443092ab03d630f40ee8c43187603dc62382970c5a1b049a980b3124e235c449888f187220f43b080b50afe2a549b9815707260dbc162850113c907f60fe80f7188e0a5c61986e9058a30ec36185250a1225e20f9c0f7188e0a5c56c834503e63104a9f888f0ec20c6416290af18750c6662081fd80062d820f9c0f7188e2b641a28c330ca21ba414b8c3b0f9e223c3b081f3058a1b0c2848d1f27da30f452585cd09262d820f9c0f7188e2b641a286e91866194414b8c3b0f9e223c3b08891101207f4254825503e630f43608d9f26e630e42808729083a0c643828c4286331e0437986cb098213241b495f5025216ea12ac2970b6217446e88c4283fb03dc6238ad9068a1ba46198651052e30ec3e7888f0ec209542e681fc84ab03dc6238ad9068a1ba46198651052e30ec3e7888f0ec207cc0fecc3d1b3e30e4a6f8b6083e7195c31986d52f66370ca7996e9267503de61d829701ee310c0fe806704aa30e418c81f318810c6607b8c4303fa019c14b82551872155c2d885050d76049c5e28a4b19f64c2c9f6425581ee310c0fe8067095e09542668d691789095607b8c4303fa019c2578bc51ad207f40338bc5026203dc02f82a3274a310441c902d0a1a40dc2ae9001294a0d6c51241fd83fa) (ReplayFast.packedGroup 6 0x142458740318de20d6c0138755052603c2017c0bb070d00a601480350de24c8493d93a11b2e00a4017838f06062d52017c0310de24c8493d93a100a200a40178035004e1d5430393f10e4e01a403780a321e501be01886f1264249ec9d08051005200bc01a80270eaa185c39396692b8e557c8cb94a9032a21a42c888bf0d420d6c39c85b301f62fbc19b8c4e80d314541fa80c90b6216cc0d38bdf03fe2c72028c031005200bc01a80270de24c84959927b2742014425590ff216e07fc1418bf31f6a0e3cae3911880a300c4378932124f64e840148035004e4acc393806f00d20e3c5f98cfd03fe1b2c028406f80621bc4990927b274200bc01a80270eaa185c95996692b8e0e8ca54819510d20c94350835b18021ce407d833718b901a685981ff17c500c601386f10e2a1c9c0a6801101a500a6013802924f64acc02f8ce0805300c401a80270de24c8493d8727005201a4046871300de1b4c13e80a880df1c4c028c6d327420142034c6f1005e009c39391b506b603ec38986d3261a067403740298de21c6493d802f006a009c3aa932125660c2c18493a1005202344348069010a038407280fb04fa42dc85a855f20c901a603e80c480530154350861724f60d6c39c802b187e01a403e8c231ac602bc04080c1005203d2034c35b058252bc034833701f502be015835b1846020407a802d027205c2040c3ff015e03ea018c02f006a009c37887550c2e4c84959927b2cd2571c1d283a3032a00c404086a1042221a4611835b0e7203ec2a8802b01ea30fc057c313049500be01386f124f600bc057819500aa2e9a057d27b005e00d406e80af21e50376013927b256600bc6d8805f0de2346c01a9321017602bc87f8fa708e604dc80f40af8686305a051d0b304fa0a0c04680e31f5500be01a80270de21d5432093f10a2a4c84959927b005e0cb418e805f071e028c87980af0b6254b442391f50ff621643ac827101ba19ac2fa80bb07dd0376303827d050242cc7d58e95035d02be88f81a70b660de2051c02725660cb437887550c0e4c8493d95c7074a0e8ca54803106a608441bc85b3117d00be01386f124f61c9c0578501014652a401740a3804e1bc4057850101460374bdd86f10d961c643aa861526424fc43938d8d2bfa08c40b9823681bb4fc428a86f1015e037438e8727193e10343618c8d071e2204375911f08720b443898fdd020e112a051c0dd004e4acc02f8d1d071e028c88f40dd815e140401386f10eaa1854959927b0e4e16c4073838f005e037402f8cce81bb16c428086f10e3230c40d3911900aa1b2c64f850708723f7413684fd0b86363a017c3a5175e557c8cb83a3005e0c9417781ac815f00d401386f10eaa190430b9321256649ec057910301ba039c1c7911b2b8e0e947dc80310506084485d40dda27e52a488d838f1a3a18a406e40af806a009c37887550c82185c959927b1a6a03fc0578c9f0d9606540858d1d01bb037442091f50ec221649b9866b0eb234645c482a729de29c2085c3ff071e445c1818e2a81ff009c2d880ff00be16cc0d38cca81ff4acc01380e70b6200d49f880ff071e49ec5d790f3067a11ea07fc6f125661c6402a8ba881cf16c468e805f0b66069c68c40af8d8600d437893f125661c9c0578d1d120222148f580dd8e662fb2057c6c30e3a54b41da88410ec24dcc375890105a2363c6d584eb17ed00d6378932115e6009c01a805f0de24fc428a932124f602bc1818abd019216c42d981a70e32094c36584d3162903261fa857b12e254b2057c6f126420c0c55a40a9a5de43ca01ac6f126424acc1818abe804f1bc499080a901922b64013975925660374073832106be08dc1fa80bb28963ec401a80ae81cf032401380a92eb21bc49908237289616a40b9817707421ee418a851681bb0b5c6398c69046e1414a25825a81930c0c01380a92eb21bc43aa932124f64e8418480c901a70d7436283d6819300aca2580bf06b616a44348bb7011a25f43eb827303e2258a057c0ff15c2237a013c0c90e4e1bc49f886110d92111405497590eaa1904990927b0056034c0138ad90762094c1b8831706e60c6c31385b307ea0a7405740d38056032439386f127e2184402a86b9088a02a4bac932101a6009e9f88727088a2ffcbac86f12642053c1859303026a009c063886906b608b40c540d38c522b641d8890115722ad455b829d10f9032639386f127e218443648055088a02a4bac851526424acc06480d501a62afa06acc6918a2317448e8c7881a708f45c58b93176224bc5d040c985d20b5c17c82d501760ab2054c0a90de21d5430b8296815302a4378943f2642083a054c6f10eaa185c393944303964e749c8915d0ade059c06880110d6a02a2061c3030dea0ca40b3939102c60b2418480c301a202a6054803281270d1c1a18a2e81174bcc0f040879a221cc2041c3f50585018633b83c5246501661ad8222809726041a4404798fe0a6201ad6430b4d0046af28035008e52941e384cd01ce020c008827f02660d6c33f835706ca015400180c912a24f3c09181771241011e07380830022056c1ad808d006a09fc09983570dfe1c541818309039602144ff80d3074e0f1c72d8061023e011c0258e9515ce035448b81fd220e077c7ec91a521e604fc2cb823e808f5134046867f10d2011c02c8b052562)))) (q (q (ReplayFast.packedGroup 6 0x57c48c8369006205e46d84041801a01040138050808301bc661807100d20afc2868029083a33a435d800d17c6019c0208c93095e294c5328b7f07520154094823919b2001c0af891906d200c40bc8ce080df00a4034806e80eb07a4207407180d200840068489099a34e46b48be2805300a4661406986062dfa01ac6f908360d3c01a400d9986008417e84df084601a437a86cb09821c642868443060e2ffc006406980d201be674828b19d901a601f80658a1a5e4a02cc53f0df20e7cae4811c807f008417e40278a4600fa010c021057e333c2178be32d06223c3b08345199e0afc5f180270a521b0c2848341236602e4674805900c63624179849319c22be42d880ea80c74f5415f405982420afa013cbe3004e0164010c02119d9016615f8ccf0dd236146614027805203da010c02119d2009c1a68be300b2002c032830316d5002e013834d233a0d5437882b72f26108c29f8ba5087e4d9425392f3170e018c0be83ff01e6002a032c2bf199e01941818b9880cb142436180fd126a20342f98761150101660108ce9004e2f8c1a6919d199e259402c8ad901320afc013834d18d23144b8e882523be467456c8655066a10bc06a80f9047617dc9288ce080b3009c19a919d06062e8466782bf0cca2afa010c4e9004203da028c5271a0d008630286ff085e0c3c0108be300a2133402c87bb06b2150a02cc1e9069a4e2c3ad90fb06862afa028c34d03d202ac5bf403f8a72347201cc34d004d00d63938117056a51c404b82ed04dd00ce0aa809680630ce409881170db202dc0fd81bf0ada2a22010c59d02fd00761aa8033004200e400e885300621d0c16382bd059a0d6c573803513d6050c09585470a9900d601982bd059a0d54573801d058e0d6c116815702de5b9c01f818680670af401a802100720074429803106aa0d6c0198277075a26fa01ac35506b600d40f0403f97fe20aa01ac021007200744298031057a0d541ad827701f601a42664021807200744298031058e0af416582cd06aa0d6c3398671160e520c01a80210e52188c0668bff061a01c413b88a522060eb404e4035960e00e400e885300620af41aa835b083e0544116846304ed00c600e803906aa00c428a8235006a118c4298527147100d60188515046a007401a4031806200e400e885306aa590c15e835b007e01640328051160e301c0378157075a596c48b95c9171d01be2118355057a13fc034c487013901960328039003a214c01f805906aa590c16382bd05960b341ad80fb0aa613bc48b93cf02de1b6cb7380df0199019601c801d10a600fc02c872906aa590c15e835b0d5a0194066815108c6245a032c17b06aa0af45ff809c80b31ca41aa801d2c860edc163835b13d600cc3588bff14d900fe1aa801d2c8600d601c885306b608b40198b070a8e107a019c35b058e27ac2a8812b28ca0192018c02b003a0b1c15e803906aa0d6c42984cd00621c9c11a82dd006600fc2a8867513d61ab40a58034807f0eb4048403586b6007411a80cd06aa0b2c16680df005a0bac48486992c4600e442982c70aa206341e28d4d0882357a019c85314ee044419780748063007401c835b10a61b3426682bd059a0d542a480c502a23ecc0d09082803b00d416582cd007e0b2c16680df003a0d5415e835b0f3e061a00ec2bd059a4c241aa80312c8600741638059006602040f3403386b60d5416682cb058e007401882632c8601a4042805900664c0c0a2403382f605f428686690a8e01bc9c8816302ce00cc1cb803f1a4d01be1d9808e80b30d6c018826300d20d54b218059010201ba042c6750ce619c41df923280df01a41aa80312c86098c00e82c7057a0d6c037850d1cde01662a983bf00b101a61aa80312c8601a2037c02b072a23fc452826480d301bc034408189be151a037c2cd059600e400e86db01bd01a6034854709de0b1c166835b134d01a6018826308360074165849f093a0424b3340659a9a0632028c2cb059a0572018c2cb0072007469d801d058e0af416582cd06aa0d6c018850d00a21c9c484865905ba00b434c86a701be00fc23485c7030e3534465897d070a59c4b11867500ca24fc07d406587662bcc753887280b30af41aa835b01160b2c166803f02e1014601a80310a1a0b2c16683550a8a00fc02c4035803a00e436d4031803a0b1c166835506b6269c0928201014e00b632c8140803b0b341aa81f5003a2c1c1e2812900d10076163835506020b340fa80650062098c1ad802d025200742868034805b046409c802d28d100d61aa854300b100c6094835b057a11241aa82c7059a07d4018850106020194038803929be01a41b7845b077a01449b380fb23ba154c28a80350722070443f80ed1a221aec197873115b230fc43e864f1a1e45243a28c7a806b0d6c1aa82c7059a07d4a6f830100ca01c448486a9006901a658089090011014601c835519a20d6c15e84490a020c0416681f500ca01c4163845b077a4d9c02882d10d52242410c8aa503de2e540cf83c10dda1b0461f88171b6901461ad807106020b340fa8065058e00d617894692cca20da018c129003900a61ac816b0f760e62013d27b25661bc49908027005200c402f8b211b0230149d08d9680631bc4990927b00624e84014802727e25eeca8d8237289621a41038367163e05cc2778d8d0f72) (q (ReplayFast.packedGroup 6 0xc400d40118002003404c88530022007c1a7817704aa154a00fc0010132214c00680d3003a1a9c20f84f701be10c405b4011a456023cba9400d8002023cba9807f09990006006834f003a00043a786f70df21bc4354850d06ea4b7431080b701be049c0ed9615290657b402b400d801a000437c86f10d321074286812929be001e00382a30609003600086f90de21a6420e808f0a1a003400f8011241e0884023401f803a0d72006c02d004255342004001801a1c9c20e86d508960004286841d07f20b6c09495fd0d460cca000c72701a6107400686d50896020404780012bfe016c00f918b003a008403884310e35007e286800d0a7e4734b50801f00b10036286800d00de022c044811b1a920642044c08900de003428689a700fe4efa045c01d01a601bc28684650a7e107423586cb001a0a8c41c8d0b01da02144d34047abfe18341ec835b01a90036037850d011e0044232841d008e57fc30683d915060032023c0d309ea05ac044806f0a1a0044232841d0396011c6a39570808f046c015804716c101be044801d00fe4efc36d8e3d080201ba02dc60d01c6016a044c41d07f257fc20e808f2ea61c9c1fc808908e2021409640898e4e107402a844b05b602842b880ab04ae0074077401f883a1bdc047872702120204049812b0daa03ec225837f0112124c06d801f07f209342e0809f0149022604986f7015e0492039c6bb0eed01ae034873080b742a406f4031826e00c47ae81a31ff1012605680e0806706ac0354025895a151400dc13f171d0056124830f04b2210c012969d23964f041aa930106fa53cc015808d06621f643ed87870f820d5c1ee80151d2a13ec385805b00363daa00ac24923960d5c04a800306aa0df4b8d8bc70029009603180b1006602445c2825910a614a4044925f06b2041419a850102221904045874b1126477c0628ab3004a0d2403489470512338c0ff8be4804b309455980c5053203a442985290e9622443f5889323be251c1438289058a012410b807322d6009406b81c307e5035e64a8c870c0a07641e540c587a62aca044c03301220924059801d1086151c0448148816300cc26f81450a8e00ee39582490166024406280d70162007404481390202041c0be86a10d52014c01d801306c22fac36941018202029a0a4d3010869051626f8249006602cc048801d108647942a38089086902460428090828714041ac81d6812302441a58a9680670a645c080170066050c3148b81002e05ac1ac83990a0214546418b8482870e7470b887d2292168c5c24033802e0cd40a082b527d62504019414191fa2d7c1a18ac2827f22ac60c413997fe099a09bc031034a06e47ab40198a3a086c00c41338c5209a442b876104c242bc64e412f883a537c9c095ff07aa12141fc412da9be14340948303002212da030c0930925005e33180168017198c005400d80c20032095c2510019025604a800c805b00b4006401d803a0032093c12d00190496159800c80db198c03641238cc60d12059c0b30019009e013800c8243089c006410f821e0032077c0ef001904762bc800c8207040c006411b951e003203fc07f001904660e3800c822b04540064117824e0032089c663082d0446240800c8217078c0064109842a0032083c81b001903fe152800c81f7271400640218042003207ace8b001903ce73f800c81e3375c00640ed96920032075c6631341039e917800c816b02d400640e1990a003206fcc150019037642a800c81af485c00640d5985e0032069d24100190336512800c8193198c91d40c1a3e2003205bd3f5001902be120800c81571b4400640a99b520032051d367001902760c4800c813715d40064099acf6003204bc4d10019024e2e6800c8123196c006408f8cb20032045c6570019021631b800c810318cc00640758bc20032038c679001901be33f800c80d31aec5c0406385ba005a020c093148500e6365817702e6004426d40298a8e26ea00bd39b069a01040f4800d00c600a42a180ab002d00a600680412736018c1a68467018e14fc0b585ff07fe4ebc6f44017801a01049cd806300d200e41a68543170200a41588ab50d76005c9668b28802f005c43740698072214c03a8ab880c70d3401c93dd08c608340af801700c60c6c5818cd1164a1aec1424063a9722e041b586bb120221f491a8ab510de2934594405385be0912028d471012d01060f4834d0eaa09eca21939126064bcc718817110d100d6117809a806306dc0294027803a4aaa010c01d1c4d0036015802105fa2dfc15f8be300820ea40908ccf00620ce4013800d057e14143328035057e4dcc3988b3b233a105a020c031057e0cbc532403f9b3e00d643e9235230a4f0a018c031001a13641e640318062009c07b802105fa003426c80350f920d3401a800d09b25e8401f403580820afc01c8ce90d760034194815f006a018c398887d246a4ec2020c34d005200fe57c9391007e3382014d3912cfe06d41cd8028807f2f8c1a1859503fe08440894027804e33b2018c00d09b205fa013c027007d00a60b180d6804f333c006853517c650944478761057e0d1c6cf8cd916fe0c0c01384171075009e1d48062801b01bc014804118e600346bc8be300d233a415f8cc300e2009c68e850d083a1aec5298a9b17520ea402a8129273208e46d580070952) (ReplayFast.packedGroup 6 0x137c1cc8501058a1454157831917b9009e361838b051d001e0028025000e0b1400284df0e86151c01380670dce00dc00493d3111e1d8400382c5000600d4480868716ee10145b8403580060e72013c03700124f4c4478761000e0b140018629000a4bfc1ce806a801314d46c34007806e191400280070a2a14a43de853b0a7a019c645816b0622091c6dd4007800a00dc36193d3111e1d8448085010f660d6418c8cbc800b001407b8037000e080c5c08b710ca234fc519833b16f2562444787610072224c42585250e860024314961b04d21d4415385b1006a0f7a004c00501ee00dc003800916ee080c5c08b710ca234fc519833b16f2562444787610072143452a808516f22dc4ac488910f8e1d0c0138b7d0c3a019c2a4813d0a5900e65bc8037058a048c68f8b7b018202d404b8d490215002600280090a622dc2004c00701ee49e444a8765111e1d84908889310961fe419d86e9006e001452a88f9058a13641018b8111ee23ec5bc839d1b3e2dec5b88eef019e02a4033400796a600161818037000a2f7407b8be50dba1aec0038793065e18c44588bd4800f00145f286dd006e2f7400386290006082c45382c4800f00145f28bdd000e21b48a4803c800f00dc0028be50d761b745ee8743000e16c495d8701058a12a41d4800929be2f7c1b781f308e9001e00e808503d64da40028be5006e2f742498bdf000e21840ee8039007b249c5ea40399126223c41e87611722347c9b9836f058a14040cd4007806e00142498bdf0c5a007404281eb26d22f9435d86dd17ba03dc56397a9067e223c8aa87611006347c9b982c50a02537c0cd82ff09520174104815901462f82002c0f704060cec3748037007a0c0c0018cd1003a0014109832f14ce043c66d86c10c5a00e49fe40058606334409480550a02012ca6f841d000a001a01ec037058a00f4284830310a500f601b86c301ee080c19d86e9102e0abc1818dbb14ce00e49fe81b10c5a47d466d82f300c2124c57d930719c500e62928c94806f0a7c3a180390786005401582b10ca6489c449884b006e00f2020c0e127b100f604a8298806f0eac1468037056100e61818298806f0aa4019866e806b104c2a4403381060c7a015c34b0035005e000892d00560004019844f002e2d9405c850d058900ce01980008057000401582c5000617ba015c001005607e42f7402b885e0004015885300670c0c2f7402b8002005c5b2805f07ea03ac16282c30956103485785090d863bd44418193125900a6294976a8033007c00d834b00524c0c00c4029a116061c82f8e9510d5007e1ab801b80360d6c015801f004a119c0b5817702ea4e441818039061205b40f8825d0702440a00dc35d0052007c031816b0a8e4c0c00d402b803e00ac981925502e100ae012801f002a0d740ba8f41011a00ac12f816b02ee0ebc8814029a4aa007e031832908ce00a492780370066007c0fb8546803f0ca42338029249e0d6c01b837b039648a4307832705c21a8402993cf10ea455c01280630302060c6a5801f06c22524b5c81d304ba00cc2a48a4109060e5c01e82f50bb610040a38de91a2e360a00fc029006e0ca4233924f006607240e5835b2452188419382e10d6a1aa4029806306da007c02485470a920f24286804f17f5007e914862108ce00a419386b500a60db40e580c9003d00a691486170c1e0c9c170832922ae1cac01481871d2a20ac09a80790c4500a69148bff045220aa00fc01d003e0d72012c33500524f3c0128063028100a601292f32606018c19a80290196006a014c35b004a0cd40318037017e0364015846702da493c020825f009900961278335052e00d415c835b27820cd4031936306524e44354816b02ce009469d802900ad0096194816b06b60aec03180c324aa009201ac335006a0d749c88329049e0c2402c4035866a00d202cd62b129500d69c883292782093c4a1803480af15141114035806a252a027c40305c9013678e81b31e55011e9d485e7282d01162978161082a1b841698131067210443e282fa8063385c44291eb0b3602e431d8bf0805b586c87a401986c64bcc03b401199a20d2400b801118d6314c31480f9259a044c62f4011869218a4393802d0a3a00440b091e31702000c00c8661070633fc03992cc805b344c025802d0a4e0fd44ec89d7069218a41978b811526000c64e8447026642bc6e48885110e12c425a884b0eca1e942b285b1038a124c0e88d99067a08f405d804f0c7e3672016c52707ea191c1a486290e6a01b444b826b110a21f40e181c5109646143d283bb005a2a4c9de8c0e805b27644eb825903a21c2460740198c5205840cc91e3163100460b086290a0a478c00c832f0f5500360b081bb032d0006018802d00220d3c979800100fe214c29f922b001a36bc1ab97568063000403f8853002200b429f922b003a00341ae962b1b5e3b42016c0110a7e546c01680450e3500b600e802d28960d5c00f810d2bf100b60089471000201fc429801d001a023c393802d00fa01ec9df80e501e6154437b8187009a13ac177402d8a7e57ec1ae401f86b60472008c08f2ea6023c008801f005a00c4009894f027613fca41860d024100c60478011003e00b4000809910a600341a792d10aa500b6a8e80bd07a2090a00fc01101a6007435381cb0205004600880e68037))) (q (ReplayFast.packedGroup 5 0x640028b85043a29ac2828be91a5e0ea401f8cde8013001c07b800b0022019c004807f001e08740098be51486155c2d88116802714bc00380f702c21414abb88230f8e0b4c19c9430801f33440228bdc8013019c004800f11110026314852f02c214140cc80092aee0b144138003110e2acc8ce806a802303dc00581610022004c10e819900120b140018a33156619841a782b500a25042009c62925a62bcc1678c8c80231be400580f700fe02ac0088853191a2f7457980bb059e1dfc6d9812b1999004603f808f003a03dc0058013043a290c0118a268017002c07b8011003a023c03f8cc517b61aec5298a5d0027046c08a840101de4efa008cbdb16ee000c16280b906060042005c001002e002c162850d2c3601940338003027a40b40988b52801710bc0058853001f0c0c5bc400b8d86005c0008509215e221c3b281cd00ce1be4211800b0a7e4e2cbd7800f0a4e3724b0d80c70c0a3ebc05d8afa801f005c00090af110e1d940e680670a1210bc07b8b71084614fcbd786f9271600040058055031e0fe434e849b06c2010c0188c94801318a460640078056001c002806319a9001e00980050012018c012801b19922fa41aa816b09be0e641628515000e1924857888510fa477c3fc884b193224a498d80bb0ea20b8c1f68a6b0b6207ec0ff838d002a047c673400782d60e6428a84df058a0014031814317d2003c5358437003233c437184b3000e222c44385b10eca15845c283f10081006600285fa801f0d6400a8249269a021405986a901fe162c068400980260024002806314d6018c002801b06aa147426c8c990a8e02ec0078e951f75004e002806315fd002603180050a3a14146c88c98800f00149f68b850d760c0c6784005800e00143a1802b003e007400480150492210c06e80b31d2a4c040688075019a046461888cf0a92029c009803b02ad002600c8b7900320014004816b02be00dc29480270a362dda00cc005000e0252004c007000a0254002802b15662d4c002801f0032061c00494cb244e223c3b08a330a02001c01b863127da2a0435c828f058a118407a4019806e001c00280090a020094015801909be0e6416285150d86251c01388931122223c8ef87f9101e1d8404393ed0e62289c5218a5f0be217d407e806717fa295c14483ef03fe0e3404e8a62804f0014015941f284a2b1a00cc009030a00143a180270052151c00c4027806e001c0028501004a18c45a98b790a5246cc00c828f00d203c405a4009800a007c0c6818b28ca1da2003c039001200dc0038027000a00949e9888f0ec2240401c8035071100e60028025006e001c013816b06b2) (q (ReplayFast.packedGroup 3 0x586c017400b800a000c1738017063e46741a78349095e00b2004c00500060b9c03180f706720c7c0068045047a0d248ce82b0800f001400182e700c603dc14f82d3000a000c173806301ee0c7c96982b1058600ccb0d80bb0a4e011c1508ba50a7e1dba001c00701ee0014004800b00322e1400280031a5d002e00285fb000a003c1e78cf10d76002c664801d01ee2fa45298a6b170a021437186bb000a1ca409794df26d2057c0b284a90726026c57f883f2c661f42007c00519e21aec0058cc90e52007407b8be91a5e294c5358085170a04bc1d4936902be059466f839326e6026c43e887b15fd002e0028cd501ee) (ReplayFast.packedGroup 2 0x60014173800700020a8414f800b0012019a005c00500060b9c03180f7000e0a7c169800105420c7c1bb829125a60b0c1588047037a0fc40108204800f001400182e700c603dc14f8339000e019c02f80090542005c00582b10586)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36073 : (runProg 6 (evenMask 217) (s36073,get4 s36073 0) p36073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h38 h64 h78 h91 h92 h94 h96 h102 h103 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36073 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R (R Z7201 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z938,Z4692,Z938,Z938⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R Z5469 u91 91),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2732 53),Z6078,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3875,Z7479,(R u68 Z172 68)⟩,⟨Z1137,Z5155,Z1137,Z1137⟩,⟨Z2219,Z5584,Z2219,Z2219⟩,⟨(R Z2911 u128 128),(R (R Z6398 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4286 u26 26) u112 112),Z7791,(R u65 Z415 65)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R Z5258 u103 103),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2348,(R Z5716 u103 103),Z2348,Z2348⟩,⟨(R Z3073 u64 64),(R (R Z6688 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4490 u38 38) u102 102),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1752,(R (R (R Z5360 u26 26) u38 38) u102 102),Z1752,Z1752⟩,⟨Z2598,Z5807,Z2598,Z2598⟩,⟨Z3385,Z6937,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,Z7267,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5057 u26 26),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2119 121),(R Z5495 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2751 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4130 u91 91),(R (R Z7566 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1179,(R Z5177 u112 112),Z1179,Z1179⟩,⟨Z2238,(R (R Z5666 u38 38) u102 102),Z2238,Z2238⟩,⟨(R u121 Z2934 121),Z6470,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4326 u91 91) u103 103),Z7833,(R u78 Z473 78)⟩,⟨Z1485,Z5281,Z1485,Z1485⟩,⟨Z2407,(R (R Z5736 u103 103) u112 112),Z2407,Z2407⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6740,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4518 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1815,(R Z5393 u26 26),Z1815,Z1815⟩,⟨Z2649,Z5833,Z2649,Z2649⟩,⟨Z3472,Z7005,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3786,Z7303,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5087 u26 26),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2157,(R (R Z5528 u38 38) u102 102),Z2157,Z2157⟩,⟨Z2806,(R Z6254 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R Z328 u79 79),Z4186,(R Z7650 u94 94),(R Z328 u79 79)⟩,⟨(R u96 Z1219 96),(R Z5206 u26 26),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2271,(R (R Z5682 u38 38) u102 102),Z2271,Z2271⟩,⟨(R u57 Z2951 57),Z6570,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4363 u91 91),(R (R Z7852 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u15 Z1569 15),Z5303,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2448 u103 103) u112 112),Z5765,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R Z3209 u94 94),(R (R Z6855 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z758,Z4567,Z758,Z758⟩,⟨(R u68 Z1853 68),(R Z5414 u26 26),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2678,Z5856,Z2678,Z2678⟩,⟨Z3548,Z7044,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3835,(R (R Z7397 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1093,(R (R Z5132 u38 38) u102 102),Z1093,Z1093⟩,⟨Z2180,(R Z5552 u112 112),Z2180,Z2180⟩,⟨(R u117 Z2847 117),Z6330,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4236,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R Z5228 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2316,(R (R Z5698 u38 38) u102 102),Z2316,Z2316⟩,⟨(R u57 Z3002 57),(R (R Z6650 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4412,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1689 65),(R (R (R Z5328 u26 26) u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2475 u64 64),Z5784,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3331,Z6911,Z3331,Z3331⟩⟩,⟨⟨Z887,(R Z4651 u112 112),Z887,Z887⟩,⟨Z1984,(R (R (R Z5449 u38 38) u91 91) u102 102),Z1984,Z1984⟩,⟨Z2709,Z5982,Z2709,Z2709⟩,⟨Z3620,(R (R Z7166 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,Z7229,(R u1 Z11 1)⟩,⟨(R Z964 u91 91),Z4700,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5479 u91 91),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u117 Z2738 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3879,(R (R Z7485 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1155,Z5161,Z1155,Z1155⟩,⟨Z2223,(R (R (R Z5654 u38 38) u102 102) u103 103),Z2223,Z2223⟩,⟨(R u57 Z2918 57),Z6416,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4292 u26 26),(R (R Z7807 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z5265 u103 103),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2360,(R Z5723 u103 103),Z2360,Z2360⟩,⟨(R (R Z3077 u28 28) u64 64),Z6702,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4498 u38 38) u102 102),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1763 u102 102),(R (R (R Z5366 u26 26) u103 103) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2605,Z5815,Z2605,Z2605⟩,⟨Z3417,Z6943,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7278,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z5065,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2126 121),(R Z5504 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2755 53),Z6178,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4148 u103 103),Z7597,(R (R Z250 u14 14) u38 38)⟩,⟨Z1186,Z5186,Z1186,Z1186⟩,⟨Z2242,(R (R Z5670 u38 38) u102 102),Z2242,Z2242⟩,⟨(R u121 Z2938 121),(R (R Z6489 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4338 u91 91),Z7837,(R u78 Z485 78)⟩,⟨(R Z1497 u94 94),Z5287,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u15 Z2411 15),(R Z5745 u103 103),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6761,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4532 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1822 4),(R (R Z5399 u26 26) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,(R Z5838 u112 112),Z2661,Z2661⟩,⟨Z3495,(R (R Z7015 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3792,Z7334,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5101 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2163,(R Z5532 u103 103),Z2163,Z2163⟩,⟨(R u53 Z2810 53),Z6274,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,(R Z4196 u91 91),(R (R Z7672 u64 64) u128 128),Z334⟩,⟨Z1224,(R (R Z5211 u91 91) u103 103),Z1224,Z1224⟩,⟨Z2282,(R (R Z5686 u38 38) u102 102),Z2282,Z2282⟩,⟨(R u121 Z2974 121),(R (R Z6597 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4376 u38 38) u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1573 15),Z5309,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z5771 u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨(R Z3234 u64 64),(R (R Z6882 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4590,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1860 68),(R Z5421 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2684,Z5864,Z2684,Z2684⟩,⟨Z3577,(R (R Z7081 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3841,(R (R Z7433 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1114,(R (R Z5136 u38 38) u102 102),Z1114,Z1114⟩,⟨Z2186,Z5562,Z2186,Z2186⟩,⟨(R Z2880 u64 64),(R (R Z6346 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4242,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u68 Z372 68)⟩,⟨Z1322,Z5234,Z1322,Z1322⟩,⟨Z2321,(R (R Z5702 u38 38) u102 102),Z2321,Z2321⟩,⟨(R u57 Z3012 57),Z6662,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4470 u38 38) u102 102) u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1700 65),(R Z5334 u26 26),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2480 u64 64),(R Z5789 u112 112),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3341,Z6915,Z3341,Z3341⟩⟩,⟨⟨Z899,(R Z4658 u112 112),Z899,Z899⟩,⟨Z1998,(R (R (R Z5453 u38 38) u91 91) u102 102),Z1998,Z1998⟩,⟨Z2715,Z6006,Z2715,Z2715⟩,⟨Z3637,Z7176,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R Z7251 u94 94),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),Z4716,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2091 57),(R Z5486 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2742 117),Z6122,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3883,Z7492,(R u1 Z186 1)⟩,⟨Z1163,Z5167,Z1163,Z1163⟩,⟨Z2228,(R (R (R Z5658 u38 38) u102 102) u103 103),Z2228,Z2228⟩,⟨(R u57 Z2926 57),Z6430,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4302 u26 26),(R (R Z7816 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1448,Z5269,Z1448,Z1448⟩,⟨(R u78 Z2393 78),(R Z5728 u103 103),(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u92 Z3088 92),(R (R Z6710 u64 64) u128 128),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4503 u38 38) u102 102),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1787,(R Z5376 u26 26),Z1787,Z1787⟩,⟨Z2610,(R Z5820 u112 112),Z2610,Z2610⟩,⟨Z3427,(R (R Z6970 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,Z7285,(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z5073 u26 26) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2137,(R Z5508 u91 91),Z2137,Z2137⟩,⟨(R u53 Z2762 53),Z6213,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4162 u112 112),Z7613,(R u78 Z262 78)⟩,⟨(R Z1207 u32 32),(R Z5194 u26 26),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2253,(R (R Z5674 u38 38) u102 102),Z2253,Z2253⟩,⟨(R u121 Z2942 121),(R Z6542 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4350 u91 91),(R (R Z7842 u64 64) u128 128),(R u15 Z512 15)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R Z5293 u112 112),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨Z2415,(R Z5752 u103 103),Z2415,Z2415⟩,⟨(R Z3179 u64 64),Z6793,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4544 u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1831 4),(R Z5404 u26 26),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R Z5843 u112 112),Z2666,Z2666⟩,⟨Z3536,(R (R Z7026 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3809,Z7365,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z5111,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2169,(R Z5538 u103 103),Z2169,Z2169⟩,⟨(R u53 Z2820 53),Z6294,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4208 u38 38) u102 102),(R (R Z7684 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1235,(R (R Z5215 u91 91) u112 112),Z1235,Z1235⟩,⟨(R Z2291 u112 112),(R (R (R Z5690 u38 38) u102 102) u112 112),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨(R u121 Z2978 121),Z6622,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4386,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1594,(R (R Z5313 u26 26) u91 91),Z1594,Z1594⟩,⟨Z2458,Z5775,Z2458,Z2458⟩,⟨Z3257,Z6892,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z843 65),Z4610,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5429 u91 91),Z1871,Z1871⟩,⟨Z2697,Z5895,Z2697,Z2697⟩,⟨Z3593,Z7113,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3860,Z7457,(R u68 Z164 68)⟩,⟨(R Z1124 u94 94),(R (R Z5141 u103 103) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2196,(R Z5567 u112 112),Z2196,Z2196⟩,⟨Z2895,(R Z6362 u94 94),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z379 68),Z4252,Z7777,(R u68 Z379 68)⟩,⟨(R Z1339 u94 94),(R (R Z5250 u38 38) u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2328,(R (R Z5706 u38 38) u102 102),Z2328,Z2328⟩,⟨(R u121 Z3026 121),(R (R Z6670 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4475 u38 38) u102 102),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1726,(R (R (R (R Z5352 u26 26) u38 38) u102 102) u103 103),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5794,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3355,Z6923,Z3355,Z3355⟩⟩,⟨⟨Z911,(R Z4668 u112 112),Z911,Z911⟩,⟨Z2030,(R (R Z5459 u91 91) u103 103),Z2030,Z2030⟩,⟨(R u53 Z2721 53),Z6022,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3649,Z7184,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,Z7261,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4726,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2102 57),(R (R Z5490 u91 91) u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2747 117),Z6146,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4122,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u65 Z208 65)⟩,⟨Z1174,(R Z5173 u112 112),Z1174,Z1174⟩,⟨Z2234,(R (R (R Z5662 u38 38) u102 102) u103 103),Z2234,Z2234⟩,⟨(R u121 Z2930 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4314 u91 91),(R (R Z7826 u64 64) u128 128),(R Z462 u14 14)⟩,⟨Z1470,Z5274,Z1470,Z1470⟩,⟨Z2403,(R (R Z5732 u103 103) u112 112),Z2403,Z2403⟩,⟨(R Z3099 u128 128),Z6722,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4507 u38 38) u102 102),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1799,(R Z5386 u26 26),Z1799,Z1799⟩,⟨Z2634,Z5825,Z2634,Z2634⟩,⟨Z3465,(R Z6992 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,(R (R Z7291 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5081 u26 26) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2149,(R (R Z5524 u38 38) u102 102),Z2149,Z2149⟩,⟨(R u117 Z2784 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z296 15),Z4176,Z7627,(R u15 Z296 15)⟩,⟨(R u96 Z1213 96),(R (R Z5201 u26 26) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2266,(R (R Z5678 u38 38) u102 102),Z2266,Z2266⟩,⟨Z2946,(R Z6558 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z543 u91 91),(R Z4358 u91 91),(R (R Z7847 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R u15 Z1565 15),Z5298,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2419 15),Z5757,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3205 u128 128),Z6827,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z725 15),Z4554,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1837 4),(R Z5408 u26 26),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2671,(R Z5849 u112 112),Z2671,Z2671⟩,⟨Z3542,(R (R Z7033 u64 64) u128 128),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3828,(R (R Z7387 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1076,(R (R Z5128 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2175,Z5542,Z2175,Z2175⟩,⟨(R u117 Z2834 117),Z6314,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4225 u112 112),(R Z7736 u94 94),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),(R (R Z5223 u38 38) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,(R (R Z5694 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u121 Z2982 121),Z6634,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),Z4402,(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨(R u96 Z1640 96),(R (R (R Z5320 u26 26) u91 91) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2465,Z5779,Z2465,Z2465⟩,⟨(R Z3261 u128 128),Z6904,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4639,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),(R (R (R Z5445 u38 38) u91 91) u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2704,Z5966,Z2704,Z2704⟩,⟨Z3601,(R (R Z7144 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3866,Z7474,(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),Z5149,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2214,Z5573,Z2214,Z2214⟩,⟨(R Z2907 u128 128),Z6382,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4266 u26 26) u38 38) u102 102),Z7787,(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R (R Z5254 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2344,(R (R Z5710 u103 103) u112 112),Z2344,Z2344⟩,⟨(R u121 Z3037 121),Z6678,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4482 u38 38) u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1738 u38 38),(R (R (R (R Z5356 u26 26) u38 38) u102 102) u112 112),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2576,(R Z5798 u112 112),Z2576,Z2576⟩,⟨Z3375,Z6929,Z3375,Z3375⟩⟩,⟨⟨Z916,Z4682,Z916,Z916⟩,⟨(R Z2052 u38 38),(R (R Z5463 u91 91) u103 103),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2726 53),Z6038,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3684,Z7193,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,Z7202,(R u1 Z8 1)⟩,⟨Z940,Z4694,Z940,Z940⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z5474 u91 91) u112 112),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 Z2735 53),Z6086,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3876,Z7480,(R u68 Z173 68)⟩,⟨Z1146,Z5156,Z1146,Z1146⟩,⟨Z2220,Z5585,Z2220,Z2220⟩,⟨(R u57 Z2914 57),(R (R Z6400 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4289 u26 26),(R (R Z7793 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R (R Z5261 u103 103) u112 112),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2349,(R Z5717 u103 103),Z2349,Z2349⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z6697 u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4492 u38 38) u102 102),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1760 u102 102),(R (R (R Z5361 u26 26) u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2599,Z5811,Z2599,Z2599⟩,⟨Z3412,Z6940,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,Z7269,(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z5058 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2121 121),(R Z5498 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2752 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4134,(R (R Z7577 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1180,Z5178,Z1180,Z1180⟩,⟨Z2239,(R (R Z5667 u38 38) u102 102),Z2239,Z2239⟩,⟨(R u121 Z2935 121),Z6474,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z476,(R (R Z4328 u91 91) u103 103),Z7834,Z476⟩,⟨Z1487,Z5283,Z1487,Z1487⟩,⟨(R u15 Z2408 15),(R (R Z5737 u103 103) u112 112),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6742,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4520 u103 103),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1816 u103 103),(R Z5395 u26 26),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2658,Z5835,Z2658,Z2658⟩,⟨Z3489,Z7006,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3787,Z7304,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5090 u38 38) u91 91) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2158,(R (R Z5529 u38 38) u102 102),Z2158,Z2158⟩,⟨(R u53 Z2807 53),Z6258,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4190 u26 26),(R (R (R Z7651 u64 64) u94 94) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨Z1221,(R Z5207 u26 26),Z1221,Z1221⟩,⟨Z2272,(R (R Z5683 u38 38) u102 102),Z2272,Z2272⟩,⟨(R u57 Z2952 57),Z6581,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4364 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1570 15),Z5304,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z5768 u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3211,(R (R Z6868 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z765 15),Z4578,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1854 68),(R Z5417 u26 26),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2679,Z5858,Z2679,Z2679⟩,⟨Z3550,Z7048,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3837,(R (R Z7410 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1103,(R (R Z5133 u38 38) u102 102),Z1103,Z1103⟩,⟨Z2183,Z5555,Z2183,Z2183⟩,⟨Z2859,Z6334,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z366 68),Z4237,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 Z366 68)⟩,⟨(R Z1282 u91 91),Z5231,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2318,(R (R Z5699 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u57 Z3003 57),(R (R Z6652 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4414,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1692 65),(R (R Z5329 u26 26) u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2477 u64 64),Z5785,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3335,Z6912,Z3335,Z3335⟩⟩,⟨⟨(R Z888 u26 26),(R Z4652 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1986,(R (R (R Z5450 u38 38) u91 91) u102 102),Z1986,Z1986⟩,⟨Z2710,(R Z5990 u94 94),Z2710,Z2710⟩,⟨Z3632,(R (R Z7169 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,Z7233,(R u1 Z12 1)⟩,⟨Z966,Z4704,Z966,Z966⟩,⟨Z2083,(R (R Z5481 u91 91) u112 112),Z2083,Z2083⟩,⟨(R u117 Z2739 117),Z6102,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3880,(R (R Z7487 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1158,Z5162,Z1158,Z1158⟩,⟨Z2224,(R (R (R Z5655 u38 38) u102 102) u103 103),Z2224,Z2224⟩,⟨(R u57 Z2920 57),Z6418,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4294 u26 26),(R (R Z7811 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R Z5266 u103 103),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z2380,(R Z5724 u103 103),Z2380,Z2380⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z6705 u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4500 u38 38) u102 102),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1764 u102 102),(R (R Z5369 u26 26) u103 103),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2607,Z5816,Z2607,Z2607⟩,⟨Z3418,(R (R Z6945 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7280,(R u65 Z30 65)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R Z5066 u112 112),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨(R u121 Z2128 121),(R Z5505 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2757 53),Z6186,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z4150,Z7601,(R (R Z253 u14 14) u38 38)⟩,⟨Z1198,Z5190,Z1198,Z1198⟩,⟨Z2243,(R (R Z5671 u38 38) u102 102),Z2243,Z2243⟩,⟨(R u121 Z2939 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z490,(R (R Z4342 u91 91) u112 112),Z7838,Z490⟩,⟨(R Z1498 u94 94),Z5288,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2412,(R Z5748 u103 103),Z2412,Z2412⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6763 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4536 u103 103),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1825 4),(R (R Z5401 u26 26) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,(R Z5839 u112 112),Z2662,Z2662⟩,⟨Z3498,(R (R Z7021 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3799,(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5103 u38 38) u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2164,(R Z5533 u103 103),Z2164,Z2164⟩,⟨(R u53 Z2817 53),Z6278,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4198,(R (R Z7677 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u96 Z1226 96),(R Z5212 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2284,(R (R (R Z5687 u38 38) u102 102) u112 112),Z2284,Z2284⟩,⟨(R u121 Z2975 121),(R (R Z6598 u64 64) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4378 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1581 96),Z5310,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z5772 u112 112),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3235 u64 64),(R (R Z6883 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4594 u112 112),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1862 68),(R Z5423 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2691,Z5865,Z2691,Z2691⟩,⟨Z3579,Z7087,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3854,(R Z7444 u94 94),(R u68 Z161 68)⟩,⟨Z1118,(R (R Z5137 u38 38) u102 102),Z1118,Z1118⟩,⟨Z2187,Z5563,Z2187,Z2187⟩,⟨(R Z2881 u64 64),(R (R Z6348 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4244,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u68 Z373 68)⟩,⟨(R u92 Z1328 92),(R (R (R Z5247 u38 38) u102 102) u103 103),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2322,(R (R Z5703 u38 38) u102 102),Z2322,Z2322⟩,⟨(R u57 Z3013 57),Z6664,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4472 u38 38) u102 102) u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1703 65),(R Z5336 u26 26),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5790,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,(R (R Z6916 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z901,(R Z4660 u112 112),Z901,Z901⟩,⟨Z2001,(R (R Z5454 u91 91) u103 103),Z2001,Z2001⟩,⟨Z2716,Z6010,Z2716,Z2716⟩,⟨Z3641,Z7179,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u1 Z16 1)⟩,⟨Z970,Z4718,Z970,Z970⟩,⟨(R u57 Z2093 57),(R Z5487 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2743 117),(R Z6130 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3884,Z7510,(R u65 Z202 65)⟩,⟨Z1165,Z5169,Z1165,Z1165⟩,⟨Z2230,(R (R (R Z5659 u38 38) u102 102) u103 103),Z2230,Z2230⟩,⟨(R u57 Z2927 57),Z6434,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z436,(R Z4308 u26 26),(R (R Z7817 u64 64) u128 128),Z436⟩,⟨Z1450,(R Z5270 u112 112),Z1450,Z1450⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5729 u103 103),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u92 Z3093 92),(R (R Z6712 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4504 u38 38) u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1788,(R Z5378 u26 26),Z1788,Z1788⟩,⟨Z2611,(R Z5821 u112 112),Z2611,Z2611⟩,⟨Z3430,Z6973,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R (R Z7286 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R (R (R Z5076 u26 26) u38 38) u102 102),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z2138,(R (R (R Z5521 u38 38) u102 102) u103 103),Z2138,Z2138⟩,⟨(R u117 Z2780 117),Z6214,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4165,(R (R Z7617 u64 64) u128 128),(R u78 Z268 78)⟩,⟨(R Z1208 u32 32),(R (R (R Z5196 u26 26) u38 38) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2254,(R (R Z5675 u38 38) u102 102),Z2254,Z2254⟩,⟨(R u121 Z2943 121),(R Z6546 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,(R Z4352 u91 91),Z7843,Z517⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R Z5294 u112 112),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨(R u15 Z2416 15),Z5753,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3180 u64 64),(R (R Z6805 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4546 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1833 4),(R Z5405 u26 26),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,(R Z5845 u112 112),Z2667,Z2667⟩,⟨Z3538,Z7028,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3823,Z7367,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z5113,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2171,(R Z5539 u103 103),Z2171,Z2171⟩,⟨(R u53 Z2821 53),Z6298,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4212 u103 103),(R (R Z7686 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),(R Z5219 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2292,(R (R (R Z5691 u38 38) u102 102) u112 112),Z2292,Z2292⟩,⟨(R u121 Z2979 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4388,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R (R Z5315 u26 26) u38 38) u91 91) u102 102),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2459,Z5776,Z2459,Z2459⟩,⟨(R Z3258 u128 128),(R (R Z6900 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4616,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),(R Z5430 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2698,Z5954,Z2698,Z2698⟩,⟨Z3594,Z7114,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3861,Z7458,(R u68 Z165 68)⟩,⟨Z1125,(R Z5143 u103 103),Z1125,Z1125⟩,⟨Z2198,(R Z5568 u112 112),Z2198,Z2198⟩,⟨Z2901,Z6366,Z2901,Z2901⟩⟩,⟨⟨Z384,(R (R Z4254 u26 26) u91 91),(R (R Z7781 u64 64) u128 128),Z384⟩,⟨Z1352,(R (R (R Z5251 u38 38) u102 102) u112 112),Z1352,Z1352⟩,⟨Z2334,(R (R Z5707 u38 38) u102 102),Z2334,Z2334⟩,⟨(R u121 Z3027 121),(R (R Z6672 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4476 u38 38) u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1734 u38 38),(R (R (R Z5353 u26 26) u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5795,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3357,Z6926,Z3357,Z3357⟩⟩,⟨⟨Z913,Z4674,Z913,Z913⟩,⟨Z2035,(R (R Z5460 u91 91) u103 103),Z2035,Z2035⟩,⟨(R u53 Z2722 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,Z7185,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,Z7262,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z4728,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2112 121),(R (R Z5491 u91 91) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2748 117),Z6150,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4124,Z7534,(R u65 Z212 65)⟩,⟨Z1176,(R Z5174 u112 112),Z1176,Z1176⟩,⟨Z2235,(R (R Z5663 u38 38) u102 102),Z2235,Z2235⟩,⟨(R u121 Z2931 121),(R Z6454 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4316 u91 91),(R (R Z7829 u64 64) u128 128),(R (R Z465 u14 14) u26 26)⟩,⟨Z1471,Z5275,Z1471,Z1471⟩,⟨Z2404,(R (R Z5733 u103 103) u112 112),Z2404,Z2404⟩,⟨Z3105,Z6725,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4508 u38 38) u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1805,(R (R Z5390 u26 26) u112 112),Z1805,Z1805⟩,⟨Z2635,Z5826,Z2635,Z2635⟩,⟨Z3467,(R (R (R Z7000 u64 64) u94 94) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R (R Z7292 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5082 u26 26),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2151,(R (R (R Z5525 u38 38) u102 102) u112 112),Z2151,Z2151⟩,⟨(R u117 Z2786 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4178,(R (R Z7629 u64 64) u128 128),(R u15 Z301 15)⟩,⟨(R u96 Z1216 96),(R Z5202 u26 26),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2267,(R (R Z5679 u38 38) u102 102),Z2267,Z2267⟩,⟨(R u57 Z2947 57),(R Z6562 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4360 u91 91),(R (R Z7848 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨Z1566,Z5299,Z1566,Z1566⟩,⟨(R u15 Z2420 15),Z5759,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z6828 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z728 15),Z4560,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u4 Z1838 4),(R Z5410 u26 26),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2673,(R Z5851 u112 112),Z2673,Z2673⟩,⟨Z3543,(R (R Z7035 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R (R Z7391 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1087,(R (R Z5129 u38 38) u102 102),Z1087,Z1087⟩,⟨Z2176,(R Z5544 u112 112),Z2176,Z2176⟩,⟨(R u117 Z2836 117),Z6318,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4228 u112 112),(R Z7739 u94 94),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),Z5225,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2300,(R (R Z5695 u38 38) u102 102),Z2300,Z2300⟩,⟨Z2998,Z6638,Z2998,Z2998⟩⟩,⟨⟨(R u68 Z590 68),Z4406,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R (R Z5323 u26 26) u91 91),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2467,Z5780,Z2467,Z2467⟩,⟨Z3263,Z6905,Z3263,Z3263⟩⟩,⟨⟨Z859,Z4642,Z859,Z859⟩,⟨(R u117 Z1917 117),(R (R (R Z5446 u38 38) u91 91) u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2705,Z5970,Z2705,Z2705⟩,⟨Z3602,(R (R Z7151 u64 64) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3868,Z7475,(R u68 Z169 68)⟩,⟨Z1129,(R Z5150 u112 112),Z1129,Z1129⟩,⟨Z2215,Z5576,Z2215,Z2215⟩,⟨Z2908,Z6386,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4267 u26 26) u38 38) u102 102),Z7788,(R u1 Z395 1)⟩,⟨(R Z1364 u28 28),(R (R Z5255 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2345,(R Z5712 u103 103),Z2345,Z2345⟩,⟨(R u121 Z3039 121),Z6682,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4484 u38 38) u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1740,(R (R (R Z5357 u26 26) u38 38) u102 102),Z1740,Z1740⟩,⟨Z2581,(R Z5800 u112 112),Z2581,Z2581⟩,⟨Z3376,Z6930,Z3376,Z3376⟩⟩,⟨⟨Z917,Z4684,Z917,Z917⟩,⟨(R Z2053 u38 38),(R Z5464 u91 91),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2728 53),Z6042,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3686,Z7197,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R (R Z7214 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z941,Z4696,Z941,Z941⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R Z5477 u91 91),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2736 53),Z6094,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3877,(R (R Z7482 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1151,Z5157,Z1151,Z1151⟩,⟨Z2221,Z5586,Z2221,Z2221⟩,⟨(R u57 Z2916 57),Z6402,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4290 u26 26),(R (R Z7795 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u92 Z1435 92),(R Z5263 u103 103),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2351,(R (R Z5718 u103 103) u112 112),Z2351,Z2351⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6698 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4494 u38 38) u102 102),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1761 u102 102),(R (R (R Z5362 u26 26) u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2601,Z5812,Z2601,Z2601⟩,⟨Z3413,Z6941,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,Z7273,(R u65 Z27 65)⟩,⟨(R u92 (R u68 Z1004 68) 92),Z5059,(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨(R u121 Z2123 121),(R Z5500 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2753,Z6170,Z2753,Z2753⟩⟩,⟨⟨Z225,(R (R Z4142 u38 38) u102 102),(R Z7588 u94 94),Z225⟩,⟨Z1181,Z5179,Z1181,Z1181⟩,⟨Z2240,(R (R Z5668 u38 38) u102 102),Z2240,Z2240⟩,⟨(R u121 Z2936 121),Z6478,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4330 u91 91),Z7835,(R u78 Z479 78)⟩,⟨(R Z1495 u94 94),(R Z5285 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2409,(R Z5738 u103 103),Z2409,Z2409⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6751,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4524 u103 103),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1817 u103 103),(R (R Z5397 u26 26) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2659,Z5836,Z2659,Z2659⟩,⟨Z3491,Z7007,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3789,(R (R Z7306 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5095 u91 91) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2159,(R (R Z5530 u38 38) u102 102),Z2159,Z2159⟩,⟨(R u53 Z2808 53),Z6266,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4192 u26 26),(R (R Z7659 u64 64) u128 128),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1222 96),(R Z5208 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2276,(R (R Z5684 u38 38) u102 102),Z2276,Z2276⟩,⟨(R u57 Z2954 57),Z6582,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4366 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1571,Z5305,Z1571,Z1571⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z5769 u112 112),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R Z3232 u64 64),(R (R Z6873 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z4584,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1857 68),(R (R (R Z5419 u38 38) u91 91) u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,Z5859,Z2681,Z2681⟩,⟨Z3574,Z7050,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3839,(R (R Z7422 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1105,(R (R Z5134 u38 38) u102 102),Z1105,Z1105⟩,⟨Z2184,Z5556,Z2184,Z2184⟩,⟨Z2871,Z6338,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z367 68),Z4239,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 Z367 68)⟩,⟨(R u92 Z1316 92),Z5232,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2319,(R (R Z5700 u38 38) u102 102),Z2319,Z2319⟩,⟨(R u57 Z3010 57),Z6654,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4416,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1694 65),(R Z5332 u26 26),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2478 u64 64),Z5786,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3337,Z6913,Z3337,Z3337⟩⟩,⟨⟨Z895,(R Z4653 u112 112),Z895,Z895⟩,⟨Z1990,(R (R (R Z5451 u38 38) u91 91) u102 102),Z1990,Z1990⟩,⟨Z2713,Z5994,Z2713,Z2713⟩,⟨Z3633,(R (R Z7172 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,(R (R Z7237 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z967 u91 91),Z4708,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u57 Z2086 57),(R Z5482 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2740 117),Z6110,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3881,(R (R Z7488 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1160,(R Z5165 u112 112),Z1160,Z1160⟩,⟨Z2225,(R (R (R (R Z5656 u38 38) u102 102) u103 103) u112 112),Z2225,Z2225⟩,⟨(R u57 Z2921 57),Z6422,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4296 u26 26),Z7812,(R u65 Z428 65)⟩,⟨(R u92 (R Z1444 u91 91) 92),(R Z5267 u103 103),(R u92 (R Z1444 u91 91) 92),(R u92 (R Z1444 u91 91) 92)⟩,⟨(R u78 Z2381 78),(R (R Z5725 u103 103) u112 112),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3086,(R (R Z6706 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4501 u38 38) u102 102),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1765,(R (R Z5371 u26 26) u103 103),Z1765,Z1765⟩,⟨Z2608,(R Z5817 u112 112),Z2608,Z2608⟩,⟨Z3420,Z6946,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R (R Z7282 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z5071,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2131,(R Z5506 u91 91),Z2131,Z2131⟩,⟨(R u53 Z2758 53),(R Z6194 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4152,Z7602,(R (R Z254 u14 14) u38 38)⟩,⟨(R Z1203 u32 32),Z5191,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2245,(R (R Z5672 u38 38) u102 102),Z2245,Z2245⟩,⟨(R u121 Z2940 121),(R (R Z6491 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,(R (R Z4344 u91 91) u112 112),(R (R Z7839 u64 64) u128 128),Z493⟩,⟨Z1499,Z5289,Z1499,Z1499⟩,⟨Z2413,(R Z5750 u103 103),Z2413,Z2413⟩,⟨Z3158,Z6787,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z719 15),(R Z4540 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1827 4),(R (R Z5402 u26 26) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,(R Z5841 u112 112),Z2663,Z2663⟩,⟨Z3501,Z7023,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3801,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),Z5105,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2166,(R (R Z5535 u103 103) u112 112),Z2166,Z2166⟩,⟨(R u53 Z2818 53),Z6286,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4200,(R (R Z7681 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u96 Z1228 96),(R Z5213 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2289 u112 112),(R (R (R Z5688 u38 38) u102 102) u112 112),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u121 Z2976 121),(R (R Z6600 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4380 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1583 96),Z5311,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2455,(R Z5773 u112 112),Z2455,Z2455⟩,⟨Z3237,Z6884,Z3237,Z3237⟩⟩,⟨⟨(R u1 Z814 1),(R Z4596 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1863 68),(R (R Z5424 u91 91) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2693,Z5867,Z2693,Z2693⟩,⟨Z3589,Z7111,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3858,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u68 Z162 68)⟩,⟨Z1121,(R Z5139 u103 103),Z1121,Z1121⟩,⟨Z2188,Z5564,Z2188,Z2188⟩,⟨Z2882,Z6350,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z377 68),Z4248,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 Z377 68)⟩,⟨(R u92 Z1329 92),(R (R Z5248 u38 38) u102 102),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2323,(R (R Z5704 u38 38) u102 102),Z2323,Z2323⟩,⟨(R u57 Z3014 57),Z6666,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z644,(R (R Z4473 u38 38) u102 102),Z644,Z644⟩,⟨Z1706,(R Z5338 u26 26),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5792,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,Z6917,Z3352,Z3352⟩⟩,⟨⟨Z903,(R Z4662 u112 112),Z903,Z903⟩,⟨Z2002,(R (R (R Z5457 u91 91) u103 103) u112 112),Z2002,Z2002⟩,⟨Z2717,Z6014,Z2717,Z2717⟩,⟨Z3642,Z7182,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,Z7259,(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z4720,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2095 57),(R (R Z5488 u91 91) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2744 117),Z6134,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3885,(R (R Z7511 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1169,Z5170,Z1169,Z1169⟩,⟨Z2232,(R (R (R Z5660 u38 38) u102 102) u103 103),Z2232,Z2232⟩,⟨(R u57 Z2928 57),Z6442,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z440,(R Z4310 u26 26),Z7820,Z440⟩,⟨Z1455,Z5271,Z1455,Z1455⟩,⟨Z2401,(R Z5730 u103 103),Z2401,Z2401⟩,⟨(R u92 Z3094 92),Z6716,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4505 u38 38) u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1789,(R Z5380 u26 26),Z1789,Z1789⟩,⟨Z2613,(R Z5822 u112 112),Z2613,Z2613⟩,⟨Z3462,Z6976,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3762,Z7287,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R Z5077 u26 26) u103 103),Z1023,Z1023⟩,⟨Z2141,(R (R Z5522 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u117 Z2781 117),Z6218,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z277 u102 102),Z4166,(R (R Z7622 u64 64) u128 128),(R Z277 u102 102)⟩,⟨(R u96 Z1210 96),(R (R Z5197 u26 26) u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2255,(R (R Z5676 u38 38) u102 102),Z2255,Z2255⟩,⟨(R u121 Z2944 121),(R Z6550 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4354 u91 91),Z7844,(R (R Z540 u79 79) u91 91)⟩,⟨Z1553,(R Z5296 u112 112),Z1553,Z1553⟩,⟨(R u15 Z2417 15),(R Z5754 u112 112),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3182 u64 64),Z6809,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4548 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1834 4),(R Z5406 u26 26),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,(R Z5846 u112 112),Z2668,Z2668⟩,⟨Z3539,(R (R Z7030 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3826,Z7368,(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),Z5114,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2173,(R Z5540 u103 103),Z2173,Z2173⟩,⟨(R u53 Z2822 53),Z6302,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4214,(R (R Z7687 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u57 Z1250 57),(R Z5220 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2293 u112 112),(R (R (R Z5692 u38 38) u102 102) u112 112),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 Z2980 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R Z4394 u112 112),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R (R (R Z5316 u26 26) u91 91) u103 103),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2461,Z5777,Z2461,Z2461⟩,⟨(R Z3259 u128 128),Z6901,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4624 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1888 53),(R (R (R (R Z5443 u38 38) u91 91) u102 102) u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2700,Z5958,Z2700,Z2700⟩,⟨Z3595,(R (R Z7117 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3862,(R (R Z7460 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R Z1126 u94 94),(R Z5146 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2210,(R Z5570 u112 112),Z2210,Z2210⟩,⟨Z2904,Z6374,Z2904,Z2904⟩⟩,⟨⟨Z387,(R Z4258 u26 26),Z7782,Z387⟩,⟨Z1353,(R (R Z5252 u38 38) u102 102),Z1353,Z1353⟩,⟨Z2336,(R Z5708 u103 103),Z2336,Z2336⟩,⟨(R u121 Z3028 121),Z6673,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4478 u38 38) u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1735 u38 38),(R (R (R Z5354 u26 26) u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5796 u112 112),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3359,Z6927,Z3359,Z3359⟩⟩,⟨⟨Z914,Z4676,Z914,Z914⟩,⟨Z2038,(R (R Z5461 u91 91) u103 103),Z2038,Z2038⟩,⟨(R u53 Z2724 53),(R (R Z6028 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3680,Z7186,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,Z7263,(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z4730,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2115 121),(R (R Z5492 u91 91) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2749 117),Z6154,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4126 u26 26),(R (R Z7538 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1177,(R Z5175 u112 112),Z1177,Z1177⟩,⟨Z2236,(R (R Z5664 u38 38) u102 102),Z2236,Z2236⟩,⟨(R u121 Z2932 121),Z6462,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R (R Z4322 u38 38) u91 91) u102 102),(R (R Z7831 u64 64) u128 128),(R (R Z466 u14 14) u26 26)⟩,⟨Z1472,Z5276,Z1472,Z1472⟩,⟨(R u15 Z2405 15),(R (R Z5734 u103 103) u112 112),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6730 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4510 u38 38) u102 102),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1813 u103 103),(R Z5391 u26 26),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2639,Z5829,Z2639,Z2639⟩,⟨Z3470,Z7003,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3780,Z7298,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5084 u26 26),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2154,(R (R Z5526 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u117 Z2788 117),Z6234,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z304,Z4180,(R (R Z7631 u64 64) u128 128),Z304⟩,⟨(R u96 Z1217 96),(R Z5203 u26 26),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2268,(R (R (R Z5680 u38 38) u102 102) u112 112),Z2268,Z2268⟩,⟨(R u57 Z2948 57),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4361 u91 91),(R (R Z7850 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨(R u15 Z1567 15),Z5300,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2421 15),Z5760,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (R Z6847 u64 64) u94 94) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4562 u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1848 68),(R Z5411 u26 26),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2675,(R Z5852 u112 112),Z2675,Z2675⟩,⟨Z3546,(R (R Z7036 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R (R Z7394 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1088,(R (R Z5130 u38 38) u102 102),Z1088,Z1088⟩,⟨Z2177,Z5547,Z2177,Z2177⟩,⟨(R u117 Z2843 117),Z6322,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4230,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),Z5226,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2302,(R (R Z5696 u38 38) u102 102),Z2302,Z2302⟩,⟨(R u57 Z3000 57),Z6642,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),Z4408,(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5325 u26 26) u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2469,Z5782,Z2469,Z2469⟩,⟨Z3317,Z6908,Z3317,Z3317⟩⟩,⟨⟨Z864,Z4644,Z864,Z864⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R (R (R Z5447 u38 38) u91 91) u102 102) u112 112),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2706,Z5974,Z2706,Z2706⟩,⟨Z3603,(R (R Z7157 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3873,Z7476,(R u68 Z170 68)⟩,⟨Z1134,Z5153,Z1134,Z1134⟩,⟨Z2216,Z5582,Z2216,Z2216⟩,⟨(R Z2909 u128 128),Z6390,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4268 u26 26) u38 38) u102 102),Z7789,(R u1 Z396 1)⟩,⟨Z1367,(R (R Z5256 u38 38) u102 102),Z1367,Z1367⟩,⟨Z2346,(R Z5713 u103 103),Z2346,Z2346⟩,⟨(R Z3050 u91 91),(R (R Z6685 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4486 u38 38) u102 102) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1741,(R (R (R Z5358 u26 26) u38 38) u102 102),Z1741,Z1741⟩,⟨Z2582,(R Z5801 u112 112),Z2582,Z2582⟩,⟨Z3378,(R (R Z6931 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z932,Z4688,Z932,Z932⟩,⟨(R Z2056 u38 38),(R Z5465 u91 91),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2729 53),Z6054,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3690,Z7198,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R (R Z7226 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z956,Z4698,Z956,Z956⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5478 u91 91),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u117 Z2737 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z175,Z3878,Z7483,Z175⟩,⟨Z1153,(R Z5158 u112 112),Z1153,Z1153⟩,⟨Z2222,(R (R (R Z5653 u38 38) u102 102) u103 103),Z2222,Z2222⟩,⟨(R u57 Z2917 57),(R Z6410 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4291 u26 26),(R (R Z7796 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u92 Z1436 92),(R Z5264 u103 103),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2354,(R Z5721 u103 103),Z2354,Z2354⟩,⟨(R Z3076 u28 28),(R (R Z6700 u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4496 u38 38) u102 102),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1762,(R (R Z5365 u26 26) u103 103),Z1762,Z1762⟩,⟨Z2602,Z5814,Z2602,Z2602⟩,⟨Z3415,Z6942,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R (R Z7277 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z5061 u38 38) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2125 121),(R Z5502 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2754 53),Z6174,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4144 u38 38) u102 102),(R (R (R Z7596 u64 64) u94 94) u128 128),(R Z249 u14 14)⟩,⟨Z1182,Z5182,Z1182,Z1182⟩,⟨Z2241,(R (R Z5669 u38 38) u102 102),Z2241,Z2241⟩,⟨(R u121 Z2937 121),Z6486,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z482,(R Z4334 u91 91),(R (R Z7836 u64 64) u128 128),Z482⟩,⟨(R Z1496 u94 94),Z5286,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u15 Z2410 15),(R Z5743 u103 103),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6758,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4526 u103 103) u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1818,(R (R Z5398 u26 26) u112 112),Z1818,Z1818⟩,⟨Z2660,Z5837,Z2660,Z2660⟩,⟨Z3493,(R (R Z7008 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3791,(R (R Z7331 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5098 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2162,(R (R Z5531 u38 38) u102 102),Z2162,Z2162⟩,⟨(R u53 Z2809 53),Z6270,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4194 u91 91),(R (R Z7666 u64 64) u128 128),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),(R (R (R Z5210 u38 38) u91 91) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2278,(R (R Z5685 u38 38) u102 102),Z2278,Z2278⟩,⟨(R u121 Z2973 121),Z6585,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4374 u38 38) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1572 15),Z5308,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z5770 u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨(R Z3233 u64 64),Z6878,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4586,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1859 68),(R (R Z5420 u91 91) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2683,Z5861,Z2683,Z2683⟩,⟨Z3575,(R (R Z7052 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3840,Z7428,(R u68 Z159 68)⟩,⟨Z1108,(R (R Z5135 u38 38) u102 102),Z1108,Z1108⟩,⟨Z2185,(R Z5559 u112 112),Z2185,Z2185⟩,⟨Z2878,Z6342,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z371 68),Z4240,(R Z7763 u94 94),(R u68 Z371 68)⟩,⟨(R u92 Z1317 92),Z5233,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2320,(R (R Z5701 u38 38) u102 102),Z2320,Z2320⟩,⟨(R u57 Z3011 57),Z6658,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4418,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1698 65),(R (R Z5333 u26 26) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2479 u64 64),Z5787,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3339,Z6914,Z3339,Z3339⟩⟩,⟨⟨Z897,(R Z4656 u112 112),Z897,Z897⟩,⟨Z1995,(R (R (R Z5452 u38 38) u91 91) u102 102),Z1995,Z1995⟩,⟨Z2714,Z6002,Z2714,Z2714⟩,⟨Z3635,Z7173,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R Z7248 u94 94),(R u1 Z14 1)⟩,⟨(R Z968 u91 91),Z4714,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u57 Z2089 57),(R Z5485 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2741 117),Z6118,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3882,(R Z7491 u94 94),(R u1 Z182 1)⟩,⟨Z1161,Z5166,Z1161,Z1161⟩,⟨Z2226,(R (R (R Z5657 u38 38) u102 102) u103 103),Z2226,Z2226⟩,⟨(R u57 Z2922 57),Z6426,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4298 u26 26),(R (R Z7814 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1447,Z5268,Z1447,Z1447⟩,⟨(R u78 Z2384 78),(R Z5726 u103 103),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u92 Z3087 92),(R (R Z6708 u64 64) u128 128),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4502 u38 38) u102 102),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1782,(R (R Z5375 u26 26) u112 112),Z1782,Z1782⟩,⟨Z2609,(R Z5819 u112 112),Z2609,Z2609⟩,⟨Z3422,(R (R Z6958 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7284,(R u65 Z32 65)⟩,⟨(R u92 (R u68 Z1013 68) 92),Z5072,(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z2136,(R Z5507 u91 91),Z2136,Z2136⟩,⟨(R u53 Z2760 53),Z6210,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4156,(R (R Z7604 u64 64) u128 128),(R u78 Z256 78)⟩,⟨(R Z1204 u32 32),(R (R Z5193 u26 26) u91 91),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2248,(R (R (R Z5673 u38 38) u102 102) u112 112),Z2248,Z2248⟩,⟨(R u121 Z2941 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4346 u91 91),(R (R Z7841 u64 64) u128 128),(R u15 Z499 15)⟩,⟨Z1509,Z5290,Z1509,Z1509⟩,⟨(R u15 Z2414 15),(R Z5751 u103 103),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3178,(R (R Z6792 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨(R u15 Z720 15),(R Z4542 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1828 4),(R Z5403 u26 26),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R Z5842 u112 112),Z2665,Z2665⟩,⟨Z3505,Z7024,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3806,Z7364,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5108 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2167,(R Z5536 u103 103),Z2167,Z2167⟩,⟨(R u53 Z2819 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4206 u38 38) u102 102),Z7682,(R u4 Z340 4)⟩,⟨Z1231,(R Z5214 u91 91),Z1231,Z1231⟩,⟨(R Z2290 u112 112),(R (R (R Z5689 u38 38) u102 102) u112 112),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u121 Z2977 121),Z6606,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z4382,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R u96 Z1588 96),Z5312,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2456,Z5774,Z2456,Z2456⟩,⟨Z3256,Z6889,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z840 65),Z4604,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),(R Z5428 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2694,Z5869,Z2694,Z2694⟩,⟨Z3591,Z7112,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3859,Z7456,(R u68 Z163 68)⟩,⟨(R Z1123 u94 94),(R Z5140 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,(R Z5566 u112 112),Z2189,Z2189⟩,⟨(R Z2883 u64 64),Z6354,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4250,Z7771,(R u68 Z378 68)⟩,⟨(R u92 Z1330 92),(R (R Z5249 u38 38) u102 102),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2325,(R (R Z5705 u38 38) u102 102),Z2325,Z2325⟩,⟨(R u57 Z3015 57),(R (R Z6669 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z645,(R (R Z4474 u38 38) u102 102),Z645,Z645⟩,⟨Z1712,(R Z5339 u26 26),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5793,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3353,Z6920,Z3353,Z3353⟩⟩,⟨⟨Z908,(R Z4666 u112 112),Z908,Z908⟩,⟨Z2003,(R (R Z5458 u91 91) u103 103),Z2003,Z2003⟩,⟨Z2718,Z6018,Z2718,Z2718⟩,⟨Z3644,Z7183,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,Z7260,(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z4724,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2100 57),(R (R Z5489 u91 91) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2745 117),Z6142,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3886,(R Z7522 u94 94),(R u65 Z207 65)⟩,⟨Z1172,(R Z5172 u112 112),Z1172,Z1172⟩,⟨Z2233,(R (R (R Z5661 u38 38) u102 102) u103 103),Z2233,Z2233⟩,⟨(R u57 Z2929 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4312 u26 26),(R (R Z7822 u64 64) u128 128),(R (R Z461 u14 14) u26 26)⟩,⟨Z1469,Z5273,Z1469,Z1469⟩,⟨Z2402,(R Z5731 u103 103),Z2402,Z2402⟩,⟨(R u92 Z3098 92),Z6718,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4506 u38 38) u102 102),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1793,(R Z5381 u26 26),Z1793,Z1793⟩,⟨Z2623,Z5823,Z2623,Z2623⟩,⟨Z3463,(R (R Z6981 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,(R (R Z7289 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5080 u26 26),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2147,(R (R Z5523 u38 38) u102 102),Z2147,Z2147⟩,⟨(R u117 Z2783 117),Z6226,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z281,Z4170,(R (R Z7626 u64 64) u128 128),Z281⟩,⟨Z1212,(R Z5200 u26 26),Z1212,Z1212⟩,⟨Z2264,(R (R Z5677 u38 38) u102 102),Z2264,Z2264⟩,⟨(R u121 Z2945 121),(R Z6554 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4356 u91 91),(R (R Z7845 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1564,(R Z5297 u112 112),Z1564,Z1564⟩,⟨Z2418,Z5755,Z2418,Z2418⟩,⟨Z3183,Z6810,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z724 15),(R Z4552 u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1836 4),(R Z5407 u26 26),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2670,(R Z5848 u112 112),Z2670,Z2670⟩,⟨Z3540,Z7031,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3827,(R (R Z7369 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1070,(R (R (R Z5127 u38 38) u102 102) u103 103),Z1070,Z1070⟩,⟨Z2174,(R Z5541 u103 103),Z2174,Z2174⟩,⟨(R u117 Z2833 117),(R Z6310 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4220,(R Z7735 u94 94),(R u4 Z347 4)⟩,⟨(R u57 Z1251 57),(R Z5221 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2294 u112 112),(R (R Z5693 u38 38) u102 102),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u121 Z2981 121),Z6630,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4398,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R (R Z5319 u26 26) u91 91),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2463,Z5778,Z2463,Z2463⟩,⟨(R Z3260 u128 128),Z6902,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4637,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1891 53),(R (R (R Z5444 u38 38) u91 91) u102 102),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2703,Z5962,Z2703,Z2703⟩,⟨Z3596,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3863,(R (R Z7473 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1127 u94 94),Z5148,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2212,(R Z5571 u112 112),Z2212,Z2212⟩,⟨(R Z2906 u128 128),Z6378,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4265 u26 26) u38 38) u102 102),(R (R Z7786 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5253 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2342,(R Z5709 u103 103),Z2342,Z2342⟩,⟨(R u121 Z3036 121),Z6674,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4480 u38 38) u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1736,(R (R (R Z5355 u26 26) u38 38) u102 102),Z1736,Z1736⟩,⟨Z2560,(R Z5797 u112 112),Z2560,Z2560⟩,⟨Z3373,Z6928,Z3373,Z3373⟩⟩,⟨⟨Z915,Z4678,Z915,Z915⟩,⟨Z2047,(R (R Z5462 u91 91) u103 103),Z2047,Z2047⟩,⟨(R u53 Z2725 53),Z6034,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3683,(R (R Z7187 u64 64) u128 128),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R Z7264 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z4732,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2117 121),(R (R Z5493 u91 91) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2750 117),Z6162,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4128 u26 26),(R (R Z7556 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1178,(R Z5176 u112 112),Z1178,Z1178⟩,⟨Z2237,(R (R (R Z5665 u38 38) u102 102) u112 112),Z2237,Z2237⟩,⟨(R u121 Z2933 121),Z6466,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4324 u38 38) u91 91) u102 102),(R (R Z7832 u64 64) u128 128),(R u78 Z472 78)⟩,⟨Z1473,(R Z5278 u112 112),Z1473,Z1473⟩,⟨Z2406,(R (R Z5735 u103 103) u112 112),Z2406,Z2406⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6736,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4512 u38 38) u102 102),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1814 u103 103),(R Z5392 u26 26),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2645,Z5830,Z2645,Z2645⟩,⟨Z3471,Z7004,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,Z7302,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1039 53),(R Z5085 u26 26),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2156,(R (R Z5527 u38 38) u102 102),Z2156,Z2156⟩,⟨(R Z2805 u102 102),Z6246,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z310,Z4182,(R (R Z7632 u64 64) u128 128),Z310⟩,⟨Z1218,(R Z5204 u26 26),Z1218,Z1218⟩,⟨Z2270,(R (R Z5681 u38 38) u102 102),Z2270,Z2270⟩,⟨(R u57 Z2949 57),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4362 u91 91),(R (R Z7851 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1568,Z5301,Z1568,Z1568⟩,⟨Z2439,(R Z5761 u112 112),Z2439,Z2439⟩,⟨(R (R Z3208 u94 94) u128 128),Z6851,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4564 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1851 68),(R Z5413 u26 26),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2677,Z5854,Z2677,Z2677⟩,⟨Z3547,Z7041,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3833,(R (R Z7396 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1090,(R (R (R Z5131 u38 38) u102 102) u112 112),Z1090,Z1090⟩,⟨Z2178,Z5548,Z2178,Z2178⟩,⟨(R u117 Z2845 117),Z6326,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4234,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z5227,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R (R Z5697 u38 38) u102 102),Z2310,Z2310⟩,⟨(R u57 Z3001 57),Z6646,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,Z4410,Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z5326 u26 26) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z5783,Z2472,Z2472⟩,⟨Z3321,Z6910,Z3321,Z3321⟩⟩,⟨⟨(R Z885 u26 26),(R Z4649 u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1982,(R (R (R Z5448 u38 38) u91 91) u102 102),Z1982,Z1982⟩,⟨Z2707,Z5978,Z2707,Z2707⟩,⟨Z3613,(R (R Z7162 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3874,(R (R Z7478 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1135,Z5154,Z1135,Z1135⟩,⟨Z2217,Z5583,Z2217,Z2217⟩,⟨(R Z2910 u128 128),Z6394,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4270 u26 26) u103 103),(R (R Z7790 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R (R Z5257 u38 38) u102 102),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2347,(R Z5714 u103 103),Z2347,Z2347⟩,⟨Z3052,(R (R Z6686 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4488 u38 38) u102 102) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1746,(R (R (R Z5359 u26 26) u38 38) u102 102),Z1746,Z1746⟩,⟨Z2585,Z5802,Z2585,Z2585⟩,⟨Z3380,Z6934,Z3380,Z3380⟩⟩,⟨⟨Z935,Z4690,Z935,Z935⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R Z5466 u91 91) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2731 53),Z6074,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3691,Z7199,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36073 ok36073)
