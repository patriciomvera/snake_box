import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s20729 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1022413883174158368) (lf 155659) (lf 155659)) (node (lf 130304007577765) (lf 7969840199041750106134) (lf 130304007577765) (lf 130304007577765)) (lf 712787) (lf 3211535)) (node (node (lf 3288473613) (lf 127558583386206) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 936836689732173856) (lf 33538930286613) (lf 33538930286613)) (lf 1810593) (lf 3408241)) (node (node (lf 14563942553) (lf 7305577264003856629774) (lf 14563942553) (lf 14563942553)) (node (lf 140200551866527) (lf 8560145035292481929272) (lf 140200551866527) (lf 140200551866527)) (lf 7584194637) (lf 98967723868206)) (node (node (lf 99517413499043) (lf 7969714097152671875092) (lf 99517413499043) (lf 99517413499043)) (lf 14698537163) (lf 2056403) (lf 139654889193596))) (node (node (node (lf 1253521) (lf 1022424878559035428) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 7674584212968361459744) (lf 26941189316623) (lf 26941189316623)) (lf 119311441748119) (lf 3227941)) (node (node (lf 1204243) (lf 666609716973174796) (lf 1204243) (lf 1204243)) (node (lf 4228325415) (lf 6789194543922755797030) (lf 4228325415) (lf 4228325415)) (lf 134705812644005) (lf 3359103)) (node (node (lf 2214764557) (lf 6936696425724523053070) (lf 2214764557) (lf 2214764557)) (node (lf 125907571876035) (lf 855787289602146364) (lf 125907571876035) (lf 125907571876035)) (lf 9298240007367613317292) (lf 119858847760436)) (node (node (lf 11678318759) (lf 990893083023835156) (lf 11678318759) (lf 11678318759)) (lf 130306155323589) (lf 17114783959) (lf 138553766936676))) (node (node (node (lf 1400971) (lf 1044959919931719728) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651726) (lf 6936804522011184791584) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1794139) (lf 3473723)) (node (node (lf 12080816274) (lf 990883186882166796) (lf 12080816274) (lf 12080816274)) (node (lf 12685107379) (lf 855775194974240806) (lf 12685107379) (lf 12685107379)) (lf 7584161865) (lf 112160789856286)) (node (node (lf 52231030431767) (lf 990893082621181966) (lf 52231030431767) (lf 52231030431767)) (node (lf 117661570236615) (lf 990910678028714046) (lf 117661570236615) (lf 117661570236615)) (lf 1974385) (lf 139650460008506)) (node (node (lf 15637749927) (lf 120956211937300) (lf 15637749927) (lf 15637749927)) (lf 52232104501263) (lf 16980549821) (lf 1022398488803180558))) (node (node (node (lf 9961593105864873607183) (lf 124809335308356) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 797232803100295312) (lf 7305766425083811184672) (lf 797232803100295312) (lf 797232803100295312)) (lf 52232909938719) (lf 3391835)) (node (node (lf 3825410071) (lf 7674701295563557027852) (lf 3825410071) (lf 3825410071)) (node (lf 139100906021037) (lf 855780692532379696) (lf 139100906021037) (lf 139100906021037)) (lf 1958125) (lf 102266124582956)) (node (node (lf 10805829777) (lf 1044956069359321102) (lf 10805829777) (lf 10805829777)) (node (lf 15638012103) (lf 1044956073117417542) (lf 15638012103) (lf 15638012103)) (lf 16175145137) (lf 1753174)) (node (node (lf 11745452195) (lf 6936768487716607623190) (lf 11745452195) (lf 11745452195)) (lf 12396716465226540220432) (lf 2089201) (lf 1022431474555158548)))) (node (node (node (node (lf 1335435) (lf 1130507970812559392) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 990896381692985366) (lf 103915460010125) (lf 103915460010125)) (lf 14430134467) (lf 3162391)) (node (node (lf 5436219409) (lf 6789041407241773760524) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995749) (lf 120957017243680) (lf 103915996995749) (lf 103915996995749)) (lf 1712289) (lf 3391859)) (node (node (lf 14698143891) (lf 5903633721598635327502) (lf 14698143891) (lf 14698143891)) (node (lf 139650796044446) (lf 990900782021263416) (lf 139650796044446) (lf 139650796044446)) (lf 8389501005) (lf 117659421818926)) (node (node (lf 125905692598437) (lf 7674584206371291693076) (lf 125905692598437) (lf 125905692598437)) (lf 8043708269824413548682) (lf 1728691) (lf 8412679181188222074958))) (node (node (node (lf 1646745) (lf 1022418281623388198) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 7010510433512864399392) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 118211661586583) (lf 3457325)) (node (node (lf 12013707411) (lf 7674521151578461880332) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 8560081975002093977638) (lf 1515577) (lf 1515577)) (lf 134705543946405) (lf 3473791)) (node (node (lf 156134677938196) (lf 7969714093854136991758) (lf 156134677938196) (lf 156134677938196)) (node (lf 1026932878649893058) (lf 990900782289698876) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7584210991) (lf 139650057355316)) (node (node (lf 3288670247) (lf 7969840197942238478356) (lf 3288670247) (lf 3288670247)) (lf 121509793800333) (lf 1007707) (lf 1022405085738827788))) (node (node (node (lf 9887797121270329483274) (lf 124809335210040) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 62125695688749) (lf 7969822190140798730272) (lf 62125695688749) (lf 62125695688749)) (lf 1558312547387064394) (lf 3227975)) (node (node (lf 10256777031044749778962) (lf 990888684440387596) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 9224227824150620029098) (lf 6936804530807277813808) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 131957033566408) (lf 138549069316126)) (node (node (lf 12819112095) (lf 846754801579950094) (lf 12819112095) (lf 12819112095)) (node (lf 5436416071) (lf 7969930296323065118788) (lf 5436416071) (lf 5436416071)) (lf 13577312605488510992432) (lf 119860458373196)) (node (node (lf 12416589993) (lf 6789122477532624715798) (lf 12416589993) (lf 12416589993)) (lf 114912858267791) (lf 9335178535360133824700) (lf 1022424877082640398))) (node (node (node (lf 113811198828687) (lf 1022435875957178438) (lf 113811198828687) (lf 113811198828687)) (node (lf 1080961228892078224) (lf 855771896439357472) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 69825364418639) (lf 3277151)) (node (node (lf 5972893717) (lf 7674737324360576057356) (lf 5972893717) (lf 5972893717)) (node (lf 138551150198956) (lf 7674737344151785357360) (lf 138551150198956) (lf 138551150198956)) (lf 1958115) (lf 117659287601196)) (node (node (lf 11208532131) (lf 6936651393026784149524) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 120960238469200) (lf 15638077641) (lf 15638077641)) (lf 958547) (lf 131956025983066)) (node (node (lf 1417261) (lf 990888685111476246) (lf 1417261) (lf 1417261)) (lf 132505178595533) (lf 3514795) (lf 1044959918052671508)))) (node (node (node (node (lf 1597603) (lf 1022435873407041568) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 936831192174034966) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 981902380672499858) (lf 3326231)) (node (node (lf 14026940559) (lf 990869992742436876) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025317) (lf 6789194542823244169252) (lf 134702591025317) (lf 134702591025317)) (lf 1859747) (lf 3187075)) (node (node (lf 14698373267) (lf 7010438366023221690382) (lf 14698373267) (lf 14698373267)) (node (lf 13356277955) (lf 990910677626060856) (lf 13356277955) (lf 13356277955)) (lf 16175177933) (lf 138550143057966)) (node (node (lf 1026915284316102818) (lf 7010555462912068419604) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 12249124497688531386380) (lf 1024117) (lf 9371909873022863589454))) (node (node (node (lf 1006739467) (lf 124809335062566) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 6789194540624220913696) (lf 97318524477583) (lf 97318524477583)) (lf 1108004270019068054) (lf 3244337)) (node (node (lf 14161207443) (lf 6789122472035066576908) (lf 14161207443) (lf 14161207443)) (node (lf 101716906541208) (lf 990893084231794726) (lf 101716906541208) (lf 101716906541208)) (lf 9003056068993060733092) (lf 6641611579735509680158)) (node (node (lf 18144022421519) (lf 990883187016384526) (lf 18144022421519) (lf 18144022421519)) (node (lf 1630279) (lf 972880879913992252) (lf 1630279) (lf 1630279)) (lf 8523735087) (lf 125356405981236)) (node (node (lf 3825541157) (lf 7674701299961603538964) (lf 3825541157) (lf 3825541157)) (lf 8117504253868195217548) (lf 2056411) (lf 1022420478901846028))) (node (node (node (lf 112159850864778) (lf 1022435875286089788) (lf 112159850864778) (lf 112159850864778)) (node (lf 11216124826914660876304) (lf 7010609512704666730528) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1126020867820241098) (lf 3244369)) (node (node (lf 86871620378770) (lf 990893082486964236) (lf 86871620378770) (lf 86871620378770)) (node (lf 4094124077) (lf 7231970450385677025328) (lf 4094124077) (lf 4094124077)) (lf 131957033337000) (lf 113260301500446)) (node (node (lf 10671546511) (lf 990899679691046926) (lf 10671546511) (lf 10671546511)) (node (lf 5973286981) (lf 8560262135479863541828) (lf 5973286981) (lf 5973286981)) (lf 16175194289) (lf 117661569302606)) (node (node (lf 1400875) (lf 7674566193072293806102) (lf 1400875) (lf 1400875)) (lf 1071971074416623758) (lf 1720444884831944766) (lf 1022399588717477908))) (node (node (node (lf 927837191354318991) (lf 124809335406672) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12550840499) (lf 8560172043696106668064) (lf 12550840499) (lf 12550840499)) (lf 12913148743045081579550) (lf 3457381)) (node (node (lf 10268893333) (lf 990906276626694156) (lf 10268893333) (lf 10268893333)) (node (lf 4228341791) (lf 120958090985520) (lf 4228341791) (lf 4228341791)) (lf 1859787) (lf 1409068)) (node (node (lf 12013854883) (lf 990874391325884436) (lf 12013854883) (lf 12013854883)) (node (lf 5302231115) (lf 1044953867785846872) (lf 5302231115) (lf 5302231115)) (lf 2007267) (lf 131956697071716)) (node (node (lf 90673421238059478307651596) (lf 7674674279463350894614) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14027448465) (lf 3227913) (lf 1022425977131155478)))) (node (node (node (node (lf 335897) (lf 1022408385884373028) (lf 335897) (lf 335897)) (node (lf 8707709974640019669132) (lf 6493992592248802672672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 52232775720983) (lf 3244321)) (node (node (lf 11879587985) (lf 6936642381429482881036) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 8560118002699601379364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 13134604257418382180388) (lf 3416479)) (node (node (lf 119859250970770) (lf 8559964868217642598414) (lf 119859250970770) (lf 119859250970770)) (node (lf 14161600707) (lf 7231979464182001549372) (lf 14161600707) (lf 14161600707)) (lf 15906676909) (lf 125356003328046)) (node (node (lf 385063) (lf 8560081965106489327636) (lf 385063) (lf 385063)) (lf 114912724082829) (lf 16980549861) (lf 139651802185806))) (node (node (node (lf 13624254603) (lf 1130506872374657072) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 7674638256163890004000) (lf 105015105872015) (lf 105015105872015)) (lf 1549287205854838808) (lf 3277113)) (node (node (lf 204821) (lf 990879888347234316) (lf 204821) (lf 204821)) (node (lf 11585104751533025091634) (lf 990895283255083046) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 196819964198950) (lf 95668115193886)) (node (node (lf 52229017165839) (lf 990888684574605326) (lf 52229017165839) (lf 52229017165839)) (node (lf 118211393151171) (lf 990899682912272446) (lf 118211393151171) (lf 118211393151171)) (lf 17114718415) (lf 125356808634426)) (node (node (lf 7046897705) (lf 990906277163565076) (lf 7046897705) (lf 7046897705)) (lf 1695823) (lf 1711436586065756220) (lf 1022435872064864268))) (node (node (node (lf 1171471) (lf 124809335259198) (lf 1171471) (lf 1171471)) (node (lf 132503030849705) (lf 990895282852429856) (lf 132503030849705) (lf 132503030849705)) (lf 16980353229) (lf 3227993)) (node (node (lf 117658348609682) (lf 7969840193544191967244) (lf 117658348609682) (lf 117658348609682)) (node (lf 8389107765) (lf 990895283926171696) (lf 8389107765) (lf 8389107765)) (lf 892971) (lf 95669054717996)) (node (node (lf 855771900802154638) (lf 8560226076996030562318) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 7047159881) (lf 8560226107782356140102) (lf 7047159881) (lf 7047159881)) (lf 16175177937) (lf 138552290541646)) (node (node (lf 11745468587) (lf 8560009908611962896406) (lf 11745468587) (lf 11745468587)) (lf 62127843434569) (lf 17114783935) (lf 1022418280415428628))) (node (node (node (lf 2214731791) (lf 124809066037336) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 891800693458386976) (lf 12550824083) (lf 12550824083)) (lf 1810649) (lf 3457383)) (node (node (lf 10805780629) (lf 1044956069225103372) (lf 10805780629) (lf 10805780629)) (node (lf 8523341871) (lf 990895284463042616) (lf 8523341871) (lf 8523341871)) (lf 9224444023323630321834) (lf 112161729380396)) (node (node (lf 10773348923201055662114) (lf 6789122476433113088020) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 13758980291) (lf 2023651) (lf 138554572243056)) (node (node (lf 95119232770189) (lf 7010609507207108591638) (lf 95119232770189) (lf 95119232770189)) (lf 16174948553) (lf 3195149) (lf 124804636852246))))) (node (node (node (node (node (lf 286731) (lf 1022418281220735008) (lf 286731) (lf 286731)) (node (lf 103915728511117) (lf 990895282181341206) (lf 103915728511117) (lf 103915728511117)) (lf 745555) (lf 3244303)) (node (node (lf 5435957261) (lf 5460875833932270125068) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 8560226086891635212320) (lf 31339638464533) (lf 31339638464533)) (lf 1777873) (lf 3457393)) (node (node (lf 14564139161) (lf 7674512145478718750734) (lf 14564139161) (lf 14564139161)) (node (lf 140200551768223) (lf 990899682509619256) (lf 140200551768223) (lf 140200551768223)) (lf 7584194605) (lf 102266258800686)) (node (node (lf 125905692565667) (lf 990879888884105236) (lf 125905692565667) (lf 125905692565667)) (lf 13893197963) (lf 2056371) (lf 8855464088253328293964))) (node (node (node (lf 1384593) (lf 1022431475628900388) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 738678306127511584) (lf 34637904994319) (lf 34637904994319)) (lf 135804250415303) (lf 3260709)) (node (node (lf 1543675923) (lf 8559955859918876213260) (lf 1543675923) (lf 1543675923)) (node (lf 4228325399) (lf 6936768496512700645414) (lf 4228325399) (lf 4228325399)) (lf 128108474179749) (lf 3383707)) (node (node (lf 4093911061) (lf 7010483402019495477262) (lf 4093911061) (lf 4093911061)) (node (lf 125907840311491) (lf 8560145037491505184828) (lf 125907840311491) (lf 125907840311491)) (lf 1957999) (lf 131953475846196)) (node (node (lf 11678310562) (lf 7010609506107596963860) (lf 11678310562) (lf 11678310562)) (lf 114912724033677) (lf 17047675094) (lf 1022395190134030348))) (node (node (node (lf 1663115) (lf 1022420481854636088) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715618958) (lf 7010591498306157215776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12765696389844703002698) (lf 3522875)) (node (node (lf 12080840853) (lf 6936768482219049484300) (lf 12080840853) (lf 12080840853)) (node (lf 12685107371) (lf 891803991993270310) (lf 12685107371) (lf 12685107371)) (lf 7584161833) (lf 113260301500446)) (node (node (lf 52231030431759) (lf 828740403070435342) (lf 52231030431759) (lf 52231030431759)) (node (lf 117661570228418) (lf 120959030509630) (lf 117661570228418) (lf 117661570228418)) (lf 62129856716849) (lf 112162668904506)) (node (node (lf 11879653541) (lf 1044956069761974292) (lf 11879653541) (lf 11879653541)) (lf 114912858300615) (lf 16980484317) (lf 1022405085873045518))) (node (node (node (lf 113810124972175) (lf 124807723860036) (lf 113810124972175) (lf 113810124972175)) (node (lf 1080961229026328744) (lf 7674701306558673305632) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 69825364451407) (lf 3473755)) (node (node (lf 5972893719) (lf 990896381021896716) (lf 5972893719) (lf 5972893719)) (node (lf 139100905971885) (lf 7674728336952530599984) (lf 139100905971885) (lf 139100905971885)) (lf 1941731) (lf 102266124582956)) (node (node (lf 88521290481808) (lf 1044913185855619086) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027399365) (lf 990910679236673616) (lf 14027399365) (lf 14027399365)) (lf 132506789224625) (lf 138552827412566)) (node (node (lf 12550791339) (lf 7010555464011580047382) (lf 12550791339) (lf 12550791339)) (lf 12396716465226540187664) (lf 2072817) (lf 1022435872601735188)))) (node (node (node (node (lf 1597579) (lf 1022424878290599968) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 855766398881218582) (lf 130304812884133) (lf 130304812884133)) (lf 14430134419) (lf 3211543)) (node (node (lf 9731956877) (lf 7231763265011608305676) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 1044956070567280672) (lf 103916265447589) (lf 103916265447589)) (lf 120960776274080) (lf 3424627)) (node (node (lf 12550660235) (lf 6493929531958414721038) (lf 12550660235) (lf 12550660235)) (node (lf 1144019321196232862) (lf 891813887597920312) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 8389500973) (lf 119858445107246)) (node (node (lf 125906229469349) (lf 6936723450620822208532) (lf 125906229469349) (lf 125906229469349)) (lf 1679437) (lf 9224480056518695862450) (lf 8855401038958056620110))) (node (node (node (lf 1646761) (lf 1022420480646676518) (lf 1646761) (lf 1646761)) (node (lf 97318524510375) (lf 7674593220167616217120) (lf 97318524510375) (lf 97318524510375)) (lf 135804116066455) (lf 3408175)) (node (node (lf 14161191059) (lf 990874390789013516) (lf 14161191059) (lf 14161191059)) (node (lf 1405154423310975000) (lf 6936804525309719674918) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 9003074085041039229124) (lf 3506559)) (node (node (lf 156134677938188) (lf 990879888481452046) (lf 156134677938188) (lf 156134677938188)) (node (lf 125357748953282) (lf 990906279847919676) (lf 125357748953282) (lf 125357748953282)) (lf 1040495) (lf 113261777895476)) (node (node (lf 3825541159) (lf 990895282047123476) (lf 3825541159) (lf 3825541159)) (lf 130305886822541) (lf 1007675) (lf 1022408384273760268))) (node (node (node (lf 112711552835723) (lf 1044959920468590648) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215841098488869093392) (lf 990893083829141536) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832853203) (lf 3260743)) (node (node (lf 118207768879251) (lf 792710506539778060) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548349) (lf 990893084902883376) (lf 1548349) (lf 1548349)) (lf 131957033566376) (lf 139648580960286)) (node (node (lf 88521357582479) (lf 7674701296663068655630) (lf 88521357582479) (lf 88521357582479)) (node (lf 5973286983) (lf 990906280384790596) (lf 5973286983) (lf 5973286983)) (lf 13577312605488510795824) (lf 131955086458956)) (node (node (lf 15637815465) (lf 6936696430122569564182) (lf 15637815465) (lf 15637815465)) (lf 1071971074416656582) (lf 2089087) (lf 1022431474152505358))) (node (node (node (lf 783713206245908618) (lf 124809335324742) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 434227) (lf 8560145022098342395936) (lf 434227) (lf 434227)) (lf 52232641437727) (lf 3318163)) (node (node (lf 3825475609) (lf 7969885229540465754124) (lf 3825475609) (lf 3825475609)) (node (lf 138551150149804) (lf 990906279042613296) (lf 138551150149804) (lf 138551150149804)) (lf 2056431) (lf 119858310889516)) (node (node (lf 11476967587) (lf 7010438369321756573716) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 1044956073788506192) (lf 15638143177) (lf 15638143177)) (lf 1666398940121677874) (lf 1785946)) (node (node (lf 24741897609229) (lf 792716004097916950) (lf 24741897609229) (lf 24741897609229)) (lf 114912858316945) (lf 3383707) (lf 1022405086409916438)))) (node (node (node (node (lf 106663500726410) (lf 124809335013408) (lf 106663500726410) (lf 106663500726410)) (node (lf 8707709976289488486564) (lf 972859989193064470) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5973254165) (lf 3375389)) (node (node (lf 10805715085) (lf 5903624713299868942348) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 6936768495413189017636) (lf 103915996881045) (lf 103915996881045)) (lf 1876069) (lf 3219847)) (node (node (lf 14698373259) (lf 7969669057857863204878) (lf 14698373259) (lf 14698373259)) (node (lf 13624713411) (lf 972878680890736696) (lf 13624713411) (lf 13624713411)) (lf 16175177901) (lf 139649654702126)) (node (node (lf 1026919682362613922) (lf 7674638249566820237332) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 12249124496039062568972) (lf 8389566517) (lf 119860592590926))) (node (node (node (lf 9597722763) (lf 1044959919260631078) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 6936768493214165762080) (lf 105015240155279) (lf 105015240155279)) (lf 9076770979996205891734) (lf 3260721)) (node (node (lf 1466515) (lf 6936696424625011425292) (lf 1466515) (lf 1466515)) (node (lf 12416516248) (lf 8560118003799113007142) (lf 12416516248) (lf 12416516248)) (lf 9003074083391570215076) (lf 95668115193886)) (node (node (lf 34636831121431) (lf 747675609777618958) (lf 34636831121431) (lf 34636831121431)) (node (lf 12027664488512367419458) (lf 120958896291900) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 17114734831) (lf 131953475846196)) (node (node (lf 7046766629) (lf 990896381558767636) (lf 7046766629) (lf 7046766629)) (lf 8707800064226900869260) (lf 2056379) (lf 1022424876948422668))) (node (node (node (lf 918828891648401546) (lf 1044959920737026108) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318524526761) (lf 7231970441589584003104) (lf 97318524526761) (lf 97318524526761)) (lf 14832853197) (lf 3260753)) (node (node (lf 963857191877664914) (lf 7010609501709550452748) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 68723570860077) (lf 7305757426680649449520) (lf 68723570860077) (lf 68723570860077)) (lf 1080992018976014504) (lf 9371873817837565493278)) (node (node (lf 12819095703) (lf 7969885230639977381902) (lf 12819095703) (lf 12819095703)) (node (lf 7047028805) (lf 120959433162820) (lf 7047028805) (lf 7047028805)) (lf 132507191877809) (lf 119860592590926)) (node (node (lf 3154485291) (lf 7969714098252183502870) (lf 3154485291) (lf 3154485291)) (lf 1071970524325265550) (lf 14093884496544365527102) (lf 1022405086275698708))) (node (node (node (lf 927837191354310794) (lf 124808529166416) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12148170915) (lf 7674737335355692335136) (lf 12148170915) (lf 12148170915)) (lf 12913288357382577635358) (lf 3359079)) (node (node (lf 10805780631) (lf 936825694615896076) (lf 10805780631) (lf 10805780631)) (node (lf 8523341883) (lf 1044956071641022512) (lf 8523341883) (lf 8523341883)) (lf 1859755) (lf 138550008840236)) (node (node (lf 8338730055520019054755) (lf 8559964871516177481748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6107537483) (lf 2007251) (lf 1867876)) (node (node (lf 103915728511147) (lf 7969822184643240591382) (lf 103915728511147) (lf 103915728511147)) (lf 14027432137) (lf 3260681) (lf 1022431474689376278)))) (node (node (node (node (lf 598041) (lf 1022413883442593828) (lf 598041) (lf 598041)) (node (lf 8707709976289488437388) (lf 6789140497428692369440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 48934106488855) (lf 3277089)) (node (node (lf 14027071633) (lf 7010429357724455305228) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 990896382632509476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 134706081112293) (lf 3473789)) (node (node (lf 119859250970762) (lf 6125039686479826386958) (lf 119859250970762) (lf 119859250970762)) (node (lf 8338874188302428700867) (lf 7674701321951836094524) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16980484301) (lf 102266661453876)) (node (node (lf 96218610196643) (lf 6936804515414115024916) (lf 96218610196643) (lf 96218610196643)) (lf 112713566560397) (lf 16980549813) (lf 9371927891819419615318))) (node (node (node (lf 1171595) (lf 1022424879364341808) (lf 1171595) (lf 1171595)) (node (lf 7010555477762724118670) (lf 990888685782564896) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14564384969) (lf 3359035)) (node (node (lf 434197) (lf 720652912501719052) (lf 434197) (lf 434197)) (node (lf 11585104751533025091626) (lf 8560136018197622521894) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1908841) (lf 9297942726354516951070)) (node (node (lf 52231030448159) (lf 792711606051405838) (lf 52231030448159) (lf 52231030448159)) (node (lf 963883583378350274) (lf 990900782423916606) (lf 963883583378350274) (lf 963883583378350274)) (lf 17114718383) (lf 131953878499386)) (node (node (lf 11342766245) (lf 936830092662407188) (lf 11342766245) (lf 11342766245)) (lf 52232238784583) (lf 1711436586065690684) (lf 124809334849548))) (node (node (node (lf 9961448981879765196810) (lf 1022425980218163268) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 132503030849681) (lf 846764697184600096) (lf 132503030849681) (lf 132503030849681)) (lf 138553297944780) (lf 3277145)) (node (node (lf 1253401) (lf 990895281510252556) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 846773493277622320) (lf 8389107757) (lf 8389107757)) (lf 909387) (lf 95669054717996)) (node (node (lf 1318945) (lf 990910674807488526) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 972886377472131142) (lf 13490512069) (lf 13490512069)) (lf 16175177905) (lf 139651802185806)) (node (node (lf 11611234467) (lf 6936723451720333836310) (lf 11611234467) (lf 11611234467)) (lf 12396716465226540220488) (lf 17114718399) (lf 1022420479438716948))) (node (node (node (lf 3288473615) (lf 1044959922616074328) (lf 3288473615) (lf 3288473615)) (node (lf 837768498751226002) (lf 8560181050895361425440) (lf 837768498751226002) (lf 837768498751226002)) (lf 14832836769) (lf 3359083)) (node (node (lf 12416393365) (lf 5903624714399380570126) (lf 12416393365) (lf 12416393365)) (node (lf 8523341855) (lf 8560136028093227171896) (lf 8523341855) (lf 8523341855)) (lf 1941613) (lf 8412679162496524402732)) (node (node (lf 10773348927599102173218) (lf 6936696429023057936404) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 14698520779) (lf 2023635) (lf 139654083887216)) (node (node (lf 103915460059277) (lf 7231970436092025864214) (lf 103915460059277) (lf 103915460059277)) (lf 16174948497) (lf 3244301) (lf 1044959918186889238))))) (node (node (node (node (node (lf 548875) (lf 1022420480244023328) (lf 548875) (lf 548875)) (node (lf 130304812916909) (lf 846759199626461206) (lf 130304812916909) (lf 130304812916909)) (lf 6107619411) (lf 3260687)) (node (node (lf 3288604689) (lf 5903597691702104670220) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 972865486751203360) (lf 33538661720085) (lf 33538661720085)) (lf 14564335777) (lf 3482023)) (node (node (lf 7969822190145161576596) (lf 7969660050658608447502) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015844126878) (lf 7674737348549831868472) (lf 105015844126878) (lf 105015844126878)) (lf 8389501029) (lf 112161863598126)) (node (node (lf 125906229436579) (lf 720657310548230164) (lf 125906229436579) (lf 125906229436579)) (lf 14698504387) (lf 1859795) (lf 125358016593996))) (node (node (node (lf 1646737) (lf 1044959919126413348) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 6789149504627947126816) (lf 34637770711055) (lf 34637770711055)) (lf 119311441649815) (lf 3309861)) (node (node (lf 10134659219) (lf 6493929530858903093260) (lf 10134659219) (lf 10134659219)) (node (lf 3825524759) (lf 990888686185218086) (lf 3825524759) (lf 3825524759)) (lf 134706081079493) (lf 3408255)) (node (node (lf 4093911053) (lf 7305631307199385174030) (lf 4093911053) (lf 4093911053)) (node (lf 125907840344261) (lf 990899682778054716) (lf 125907840344261) (lf 125907840344261)) (lf 925807) (lf 1474612)) (node (node (lf 1384489) (lf 7231970434992514236436) (lf 1384489) (lf 1384489)) (lf 121510062301325) (lf 1024123) (lf 1022398488668962828))) (node (node (node (lf 1155085) (lf 1022424879901212728) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 7305739403486046912544) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1558312547588464722) (lf 3350935)) (node (node (lf 1237015) (lf 7010555458514021908492) (lf 1237015) (lf 1237015)) (node (lf 12819325107) (lf 990906278371524646) (lf 12819325107) (lf 12819325107)) (lf 132506789388489) (lf 131951999451166)) (node (node (lf 10805829783) (lf 7010609502809062080526) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 1044956072580546622) (lf 1646665) (lf 1646665)) (lf 62129722695761) (lf 7896134307331279798330)) (node (node (lf 12416524453) (lf 1044916484390502420) (lf 12416524453) (lf 12416524453)) (lf 114912858300559) (lf 16980484285) (lf 1022413881966198798))) (node (node (node (lf 113811198713999) (lf 1044959921273897028) (lf 113811198713999) (lf 113811198713999)) (node (lf 1080961229026328720) (lf 7969849211738563002400) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 52232909873183) (lf 3490139)) (node (node (lf 2214797333) (lf 8560145011103226118156) (lf 2214797333) (lf 2214797333)) (node (lf 103916332548268) (lf 990899681972748336) (lf 103916332548268) (lf 103916332548268)) (lf 1941707) (lf 112161729380396)) (node (node (lf 1335331) (lf 5903633724897170210836) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 972891875030270032) (lf 14564270277) (lf 14564270277)) (lf 16174948529) (lf 139652339056726)) (node (node (lf 12550758563) (lf 7231916392896497319958) (lf 12550758563) (lf 12550758563)) (lf 12396716465226405969936) (lf 17047716080) (lf 124809334915092)))) (node (node (node (node (lf 1335443) (lf 1022425977802244128) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 8560145016600784257046) (lf 130303739076749) (lf 130303739076749)) (lf 14698569923) (lf 3227927)) (node (node (lf 10805715087) (lf 7674485122781442850828) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 1044923081460269088) (lf 103916265447573) (lf 103916265447573)) (lf 1876195) (lf 3252619)) (node (node (lf 14698143883) (lf 6789077437138304417806) (lf 14698143883) (lf 14698143883)) (node (lf 139650795946142) (lf 990906279579484216) (lf 139650795946142) (lf 139650795946142)) (lf 7315497005) (lf 131953073193006)) (node (node (lf 125906229502117) (lf 990883187419037716) (lf 125906229502117) (lf 125906229502117)) (lf 44535388872717) (lf 2007157) (lf 117661569302606))) (node (node (node (lf 109962438312080) (lf 1022424878693253158) (lf 109962438312080) (lf 109962438312080)) (node (lf 97318524510351) (lf 990883188224344096) (lf 97318524510351) (lf 97318524510351)) (lf 1108004270019068102) (lf 3457327)) (node (node (lf 1237139) (lf 8559964867118130970636) (lf 1237139) (lf 1237139)) (node (lf 12416614568) (lf 7010591501604692099110) (lf 12416614568) (lf 12416614568)) (lf 9003074085041039229092) (lf 3539327)) (node (node (lf 156134677839884) (lf 720654012013346830) (lf 156134677839884) (lf 156134677839884)) (node (lf 125358017388738) (lf 936852082894962748) (lf 125358017388738) (lf 125358017388738)) (lf 909359) (lf 9298122882434240004148)) (node (node (lf 7046766631) (lf 846758100114833428) (lf 7046766631) (lf 7046766631)) (lf 130306960629901) (lf 2072827) (lf 1022413881831981068))) (node (node (node (lf 112711552868493) (lf 1022424880169648188) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 828750298675085344) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832853195) (lf 3457357)) (node (node (lf 118208171548823) (lf 8560081960708442816524) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124085) (lf 8560118009296671146032) (lf 4094124085) (lf 4094124085)) (lf 1080992018976014504) (lf 112160789856286)) (node (node (lf 105014166282391) (lf 990896381156114446) (lf 105014166282391) (lf 105014166282391)) (node (lf 7047028807) (lf 8560226106682844512324) (lf 7047028807) (lf 7047028807)) (lf 16175194345) (lf 1671244)) (node (node (lf 15637881001) (lf 7010483406417541988374) (lf 15637881001) (lf 15637881001)) (lf 936862535504150670) (lf 1720444884832075870) (lf 124809334865934))) (node (node (node (lf 927828394321764490) (lf 124807858077766) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3959857203) (lf 7305793446681575456800) (lf 3959857203) (lf 3959857203)) (lf 69825364418591) (lf 3342687)) (node (node (lf 5972959257) (lf 990900779068473356) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 936845485825196080) (lf 1564735) (lf 1564735)) (lf 1958091) (lf 125355869110316)) (node (node (lf 12013838499) (lf 7674521155976508391444) (lf 12013838499) (lf 12013838499)) (node (lf 8560262142083443769540) (lf 120960775340120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2023669) (lf 138553095848026)) (node (node (lf 33538393350181) (lf 6936804516513626652694) (lf 33538393350181) (lf 33538393350181)) (lf 14027448521) (lf 3178761) (lf 1022420479572934678)))) (node (node (node (node (lf 335889) (lf 124805307940896) (lf 335889) (lf 335889)) (node (lf 8707655931444491223180) (lf 120956346155030) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1761367) (lf 3490077)) (node (node (lf 11879456909) (lf 6493920523659648335884) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 8560081973902582349860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 57731139018789) (lf 3375485)) (node (node (lf 102265185779850) (lf 990874390923231246) (lf 102265185779850) (lf 102265185779850)) (node (lf 14161584323) (lf 120958627856440) (lf 14161584323) (lf 14161584323)) (lf 16980484325) (lf 7896134300734210031662)) (node (node (lf 1026919682631049378) (lf 990888684977258516) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 12249124497688531337228) (lf 958565) (lf 9371927887421373104206))) (node (node (node (lf 1155211) (lf 1022418282294476848) (lf 1155211) (lf 1155211)) (node (lf 131403519221903) (lf 7010555469509138186272) (lf 131403519221903) (lf 131403519221903)) (lf 1108004270018969750) (lf 3309873)) (node (node (lf 1728659) (lf 7010483400919983849484) (lf 1728659) (lf 1728659)) (node (lf 101716906541208) (lf 7010609516003201613862) (lf 101716906541208) (lf 101716906541208)) (lf 7047012391) (lf 7527055295275178770462)) (node (node (lf 52229017165847) (lf 6936768483318561112078) (lf 52229017165847) (lf 52229017165847)) (node (lf 113812943986883) (lf 1044956072446328892) (lf 113812943986883) (lf 113812943986883)) (lf 16175194319) (lf 112162668904506)) (node (node (lf 3825606697) (lf 8560145015501272629268) (lf 3825606697) (lf 3825606697)) (lf 8707854109071898132620) (lf 1711436586065756268) (lf 1022425976460066828))) (node (node (node (lf 112161729912970) (lf 1022424880303865918) (lf 112161729912970) (lf 112161729912970)) (node (lf 97318524526737) (lf 7674692299359418548256) (lf 97318524526737) (lf 97318524526737)) (lf 16980353243) (lf 3342673)) (node (node (lf 117657945956498) (lf 7231970430594467725324) (lf 117657945956498) (lf 117657945956498)) (node (lf 8389107771) (lf 7674692308155511570480) (lf 8389107771) (lf 8389107771)) (lf 909421) (lf 9371909846634584522782)) (node (node (lf 12819095695) (lf 990900779202691086) (lf 12819095695) (lf 12819095695)) (node (lf 5973352521) (lf 1044956072983199812) (lf 5973352521) (lf 5973352521)) (lf 132507057856721) (lf 131955220676686)) (node (node (lf 3959791659) (lf 990879889018322966) (lf 3959791659) (lf 3959791659)) (lf 1712209) (lf 14093884496544365527102) (lf 1022407285298987028))) (node (node (node (lf 1187857) (lf 1044959922079203408) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 7969885240535582031904) (lf 12148170899) (lf 12148170899)) (lf 12913288357382577569822) (lf 3408231)) (node (node (lf 12416393367) (lf 8560262104693537964044) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 7010609525898806263864) (lf 69823216705583) (lf 69823216705583)) (lf 2056363) (lf 139649520484396)) (node (node (lf 1351717) (lf 6051252713483388846100) (lf 1351717) (lf 1351717)) (lf 6107553867) (lf 2007219) (lf 139653278580836)) (node (node (lf 97318390292621) (lf 990893083158052886) (lf 97318390292621) (lf 97318390292621)) (lf 16174948557) (lf 3293449) (lf 1022435872735952918)))) (node (node (node (node (lf 598057) (lf 1022418281489170468) (lf 598057) (lf 598057)) (node (lf 1433647) (lf 6936714450018637217824) (lf 1433647) (lf 1433647)) (lf 52232641372183) (lf 3178789)) (node (node (lf 14027202705) (lf 7674512144379207122956) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 8560145024297365651492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 130307766132901) (lf 3506557)) (node (node (lf 119859250872458) (lf 6493974567954688507918) (lf 119859250872458) (lf 119859250872458)) (node (lf 1613893) (lf 7969849227131725791292) (lf 1613893) (lf 1613893)) (lf 16980484269) (lf 113261777895476)) (node (node (lf 95668787273890) (lf 7674674278363839266836) (lf 95668787273890) (lf 95668787273890)) (lf 121509793849485) (lf 16443547829) (lf 125358687682646))) (node (node (node (lf 11476787339) (lf 1022431476434206768) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 792721501656055840) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564384921) (lf 3391803)) (node (node (lf 99516071190675) (lf 8560009903114404757516) (lf 99516071190675) (lf 99516071190675)) (node (lf 11585104751532957909034) (lf 7674701309857208188966) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7584161893) (lf 98966650126366)) (node (node (lf 34636696838159) (lf 7305739393590442262542) (lf 34636696838159) (lf 34636696838159)) (node (lf 113263121064130) (lf 990906279982137406) (lf 113263121064130) (lf 113263121064130)) (lf 16040714415) (lf 1523770)) (node (node (lf 11879653543) (lf 990910675210141716) (lf 11879653543) (lf 11879653543)) (lf 44535523106831) (lf 14020088513050675347516) (lf 124803965763596))) (node (node (node (lf 9961593097067841052682) (lf 1022431477776384068) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 132503030833321) (lf 8560136014899087638560) (lf 132503030833321) (lf 132503030833321)) (lf 52232909938767) (lf 3342681)) (node (node (lf 1677910037) (lf 846753702068322316) (lf 1677910037) (lf 1677910037)) (node (lf 103916399665325) (lf 8560136023695180660784) (lf 103916399665325) (lf 103916399665325)) (lf 614443) (lf 98967589650476)) (node (node (lf 1297054836638023696) (lf 972855591146553358) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14027399367) (lf 8560262136579375169606) (lf 14027399367) (lf 14027399367)) (lf 132507057660081) (lf 119861129461846)) (node (node (lf 12550774955) (lf 7674593214670058078230) (lf 12550774955) (lf 12550774955)) (lf 12396576851988690042896) (lf 1148555360443678910) (lf 1022424877485293588))) (node (node (node (lf 5435957263) (lf 15235514462) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 7969930276531855818784) (lf 1482805) (lf 1482805)) (lf 1810641) (lf 3457387)) (node (node (lf 14563877013) (lf 6789068429939049660430) (lf 14563877013) (lf 14563877013)) (node (lf 105015911243935) (lf 7674701319752812838968) (lf 105015911243935) (lf 105015911243935)) (lf 7584194661) (lf 9298122878036193493036)) (node (node (lf 10773348927599370633253) (lf 7010483405318030360596) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 13758980235) (lf 2023603) (lf 2064508)) (node (node (lf 103915728511141) (lf 7305757412386998288406) (lf 103915728511141) (lf 103915728511141)) (lf 8855378520966094717072) (lf 3326221) (lf 1022407286104293408))))) (node (node (node (node (node (lf 1204363) (lf 1022421579755667488) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 7674701301061115166742) (lf 130304007577741) (lf 130304007577741)) (lf 14698602707) (lf 3293455)) (node (node (lf 5436088337) (lf 6493893502061884063756) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740197) (lf 8560262115688654241824) (lf 101716973740197) (lf 101716973740197)) (lf 1777825) (lf 3359091)) (node (node (lf 12550660243) (lf 990873291411587086) (lf 12550660243) (lf 12550660243)) (node (lf 139650796044462) (lf 7969885253729721565240) (lf 139650796044462) (lf 139650796044462)) (lf 7315693645) (lf 113261375242286)) (node (node (lf 99517413531813) (lf 8560009907512451268628) (lf 99517413531813) (lf 99517413531813)) (lf 14698504331) (lf 1859763) (lf 9298185946023162839116))) (node (node (node (lf 1384601) (lf 1022413883576811558) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 6936723457217891975200) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 135804250415255) (lf 3375405)) (node (node (lf 1220755) (lf 6936651388628737638412) (lf 1220755) (lf 1220755)) (node (lf 4228177943) (lf 792724800190939174) (lf 4228177943) (lf 4228177943)) (lf 130307497435301) (lf 3441023)) (node (node (lf 4093812749) (lf 7674566188674247294990) (lf 4093812749) (lf 4093812749)) (node (lf 112163609419970) (lf 882808887366418492) (lf 112163609419970) (lf 112163609419970)) (lf 8523751535) (lf 138550545711156)) (node (node (lf 2751782949) (lf 7674692292762348781588) (lf 2751782949) (lf 2751782949)) (lf 130306155323533) (lf 1040507) (lf 1022399588180606988))) (node (node (node (lf 5167751181) (lf 1022435875017654328) (lf 5167751181) (lf 5167751181)) (node (lf 1450033) (lf 7674674284960909033504) (lf 1450033) (lf 1450033)) (lf 1558312547588464714) (lf 3547567)) (node (node (lf 5838725143) (lf 7674638245168773726220) (lf 5838725143) (lf 5838725143)) (node (lf 12819325099) (lf 936839988267057190) (lf 12819325099) (lf 12819325099)) (lf 132506789388457) (lf 1294366)) (node (node (lf 10805829775) (lf 990895281644470286) (lf 10805829775) (lf 10805829775)) (node (lf 4899528773) (lf 8560181070686570725444) (lf 4899528773) (lf 4899528773)) (lf 62129454063665) (lf 113262180548666)) (node (node (lf 15637749925) (lf 6493974572352735019030) (lf 15637749925) (lf 15637749925)) (lf 131405666967751) (lf 16980353213) (lf 1022420479036063758))) (node (node (node (lf 113811198697611) (lf 1022431477910601798) (lf 113811198697611) (lf 113811198697611)) (node (lf 1080961229026295952) (lf 990896382364074016) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 69825364451359) (lf 3162463)) (node (node (lf 3825410069) (lf 7969876222341210996748) (lf 3825410069) (lf 3825410069)) (node (lf 138551150198964) (lf 8560172052492199690288) (lf 138551150198964) (lf 138551150198964)) (lf 1941675) (lf 113261241024556)) (node (node (lf 2617548835) (lf 6789077440436839301140) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 8560262142076933308496) (lf 15638012101) (lf 15638012101)) (lf 8892402629997261095088) (lf 125358956118106)) (node (node (lf 12550758539) (lf 7674638250666331865110) (lf 12550758539) (lf 12550758539)) (lf 14027448525) (lf 3416479) (lf 124804502634516)))) (node (node (node (node (lf 1597587) (lf 1022431475360464928) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 990906277297782806) (lf 130304812884109) (lf 130304812884109)) (lf 14698569875) (lf 3277079)) (node (node (lf 11879456911) (lf 7969633027961332547596) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 8560036937906308562980) (lf 101716973625493) (lf 101716973625493)) (lf 1859779) (lf 3449251)) (node (node (lf 14698373279) (lf 6936651389728249266190) (lf 14698373279) (lf 14698373279)) (node (lf 4765294659) (lf 936849883871707192) (lf 4765294659) (lf 4765294659)) (lf 16175177957) (lf 1425454)) (node (node (lf 810742502202319010) (lf 6936768486617095995412) (lf 810742502202319010) (lf 810742502202319010)) (lf 12249124497688531386436) (lf 8389566565) (lf 9298122896727891165262))) (node (node (node (lf 1138699) (lf 1022431475763118118) (lf 1138699) (lf 1138699)) (node (lf 105015240155303) (lf 747685505382268960) (lf 105015240155303) (lf 105015240155303)) (lf 972895731106496662) (lf 3211569)) (node (node (lf 12013723795) (lf 6493974566855176880140) (lf 12013723795) (lf 12013723795)) (node (lf 12416614552) (lf 7674674288259443916838) (lf 12416614552) (lf 12416614552)) (lf 8707908163813707907236) (lf 94568603549726)) (node (node (lf 1302559) (lf 8560009904213916385294) (lf 1302559) (lf 1302559)) (node (lf 125358017413317) (lf 990910677894496316) (lf 125358017413317) (lf 125358017413317)) (lf 8523735119) (lf 119858847760436)) (node (node (lf 3288670245) (lf 8560136008302017871892) (lf 3288670245) (lf 3288670245)) (lf 8707854109071898132676) (lf 2089211) (lf 1022418279878557708))) (node (node (node (lf 94567664820362) (lf 1022431477239513148) (lf 94567664820362) (lf 94567664820362)) (node (lf 11216124826914795094032) (lf 8560118000500578123808) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 14698569931) (lf 3178833)) (node (node (lf 118208171532435) (lf 6936804511016068513804) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570860085) (lf 7010609521500759752752) (lf 68723570860085) (lf 68723570860085)) (lf 128108407095464) (lf 7896134291938117009438)) (node (node (lf 105014166282383) (lf 855762000834707470) (lf 105014166282383) (lf 105014166282383)) (node (lf 5436416069) (lf 990910678431367236) (lf 5436416069) (lf 5436416069)) (lf 16175194321) (lf 139651667968076)) (node (node (lf 8560118009301034123428) (lf 7305631311597431685142) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1071971074416656526) (lf 1720444884832075838) (lf 1044959917650018318))) (node (node (node (lf 927837190414786698) (lf 1022435876628267088) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 483379) (lf 7674728328156437577760) (lf 483379) (lf 483379)) (lf 69825364353055) (lf 3514795)) (node (node (lf 5973155865) (lf 7969930265536739541004) (lf 5973155865) (lf 5973155865)) (node (lf 4228341807) (lf 8560226095687728234544) (lf 4228341807) (lf 4228341807)) (lf 1958059) (lf 131952938975276)) (node (node (lf 11476983971) (lf 7969669061156398088212) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1044956074325377112) (lf 1663051) (lf 1663051)) (lf 2056437) (lf 139652607492186)) (node (node (lf 26941055082509) (lf 7305739397988488773654) (lf 26941055082509) (lf 26941055082509)) (lf 16174948559) (lf 3211529) (lf 1022424877619511318)))) (node (node (node (node (lf 598033) (lf 1044959918857977888) (lf 598033) (lf 598033)) (node (lf 8707709976289488486540) (lf 1044917583902130198) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 52232775721031) (lf 3178785)) (node (node (lf 14026940557) (lf 6789068428839538032652) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 990893084097576996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 13134604257418583777348) (lf 3391869)) (node (node (lf 119857371824266) (lf 675618015739559950) (lf 119857371824266) (lf 119857371824266)) (node (lf 13624729795) (lf 1044956072177893432) (lf 13624729795) (lf 13624729795)) (lf 15906676941) (lf 8855364992568851546158)) (node (node (lf 1026919682631073957) (lf 792714904586289172) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 114912724082885) (lf 958517) (lf 125358150811726))) (node (node (node (lf 11476770955) (lf 1022420481317765168) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 7305703374689027883040) (lf 105015105904783) (lf 105015105904783)) (lf 1108003719927611542) (lf 3227961)) (node (node (lf 1220629) (lf 7674566187574735667212) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 7674692302657953431590) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 196819964198982) (lf 8043564129339985739806)) (node (node (lf 34636831121423) (lf 7674638246268285353998) (lf 34636831121423) (lf 34636831121423)) (node (lf 118211393167559) (lf 1044938474623057980) (lf 118211393167559) (lf 118211393167559)) (lf 16175194287) (lf 113262180548666)) (node (node (lf 7046832169) (lf 990900779605344276) (lf 7046832169) (lf 7046832169)) (lf 8707854109071898083468) (lf 14020088513050675347516) (lf 1022431474018287628))) (node (node (node (lf 112161729937549) (lf 1022431477373730878) (lf 112161729937549) (lf 112161729937549)) (node (lf 132503030849709) (lf 7969840204539308245024) (lf 132503030849709) (lf 132503030849709)) (lf 139103053766861) (lf 3178841)) (node (node (lf 117658348617879) (lf 7674692288364302270476) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094074925) (lf 7969840213335401267248) (lf 4094074925) (lf 4094074925)) (lf 893003) (lf 9371927861033094037534)) (node (node (lf 105014031999119) (lf 990906276760911886) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047094345) (lf 990906280519008326) (lf 7047094345) (lf 7047094345)) (lf 132507057856689) (lf 1687630)) (node (node (lf 3959808043) (lf 720658410059857942) (lf 3959808043) (lf 3959808043)) (lf 62127843434573) (lf 17114783983) (lf 1022408384810631188))) (node (node (node (lf 1140973581) (lf 124809335472216) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 990900780410650656) (lf 12550824099) (lf 12550824099)) (lf 14832836817) (lf 3424615)) (node (node (lf 14563877015) (lf 120955675066380) (lf 14563877015) (lf 14563877015)) (node (lf 4228243487) (lf 7674692312553558081592) (lf 4228243487) (lf 4228243487)) (lf 1663147) (lf 8855355984270085161004)) (node (node (lf 10773132750418941878306) (lf 6493974571253223391252) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 13893214411) (lf 2056439) (lf 1966192)) (node (node (lf 103915460059301) (lf 828744801116946454) (lf 103915460059301) (lf 103915460059301)) (lf 14027432081) (lf 3326217) (lf 124809334931478)))) (node (node (node (node (lf 1188989886728962064) (lf 1022420480512458788) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 34637904994343) (lf 7010501426313609642016) (lf 34637904994343) (lf 34637904994343)) (lf 119311441748167) (lf 3195173)) (node (node (lf 7674638256168252850316) (lf 990873291277369356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424645268) (lf 1044956070835716132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 134705812644037) (lf 3539325)) (node (node (lf 981886983952547978) (lf 6789122473134578204686) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 6778626117) (lf 990896384243122236) (lf 6778626117) (lf 6778626117)) (lf 15906480301) (lf 117659824472116)) (node (node (lf 11275657378) (lf 7969822183543728963604) (lf 11275657378) (lf 11275657378)) (lf 121510062301381) (lf 138554908639412) (lf 125358956118106))) (node (node (node (lf 13624270987) (lf 124809335144496) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 8560081971703559094304) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 119311374549144) (lf 3440955)) (node (node (lf 10201768082) (lf 6936723446222775697420) (lf 10201768082) (lf 10201768082)) (node (lf 12819341499) (lf 990896382766727206) (lf 12819341499) (lf 12819341499)) (lf 7047258153) (lf 102265185058846)) (node (node (lf 52228882882575) (lf 7674674275065304383502) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661167575234) (lf 936853182406590526) (lf 117661167575234) (lf 117661167575234)) (lf 1144046262788145326) (lf 138550948364346)) (node (node (lf 12416524455) (lf 8560262109091584475156) (lf 12416524455) (lf 12416524455)) (lf 52232238784527) (lf 16980549853) (lf 1044959917515800588))) (node (node (node (lf 9961593105863934074890) (lf 1022435875822960708) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 132503030833297) (lf 7231979448788838760480) (lf 132503030833297) (lf 132503030833297)) (lf 69825364451415) (lf 3359067)) (node (node (lf 2214797335) (lf 8560136003903971360780) (lf 2214797335) (lf 2214797335)) (node (lf 139100906021045) (lf 990896383437815856) (lf 139100906021045) (lf 139100906021045)) (lf 13355992209000642461738) (lf 7896017206044386557996)) (node (node (lf 10805829785) (lf 120955809284110) (lf 10805829785) (lf 10805829785)) (node (lf 14564270279) (lf 120959567380550) (lf 14564270279) (lf 14564270279)) (lf 16175145169) (lf 131955757547606)) (node (node (lf 11611234443) (lf 990883187553255446) (lf 11611234443) (lf 11611234443)) (lf 101553901283135817486237712) (lf 2089213) (lf 1022425976996937748))) (node (node (node (lf 2214731789) (lf 127558584336488) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 990906277968871456) (lf 33538930286629) (lf 33538930286629)) (lf 14832771233) (lf 3285391)) (node (node (lf 12416458905) (lf 6936642382528994508814) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866543) (lf 990896383974686776) (lf 140200551866543) (lf 140200551866543)) (lf 8389533805) (lf 8855464070661142249516)) (node (node (lf 95119098552483) (lf 7674566191972782178324) (lf 95119098552483) (lf 95119098552483)) (lf 13893198019) (lf 2056419) (lf 2080894)) (node (node (lf 97318390243469) (lf 7674692293861860409366) (lf 97318390243469) (lf 97318390243469)) (lf 1728595) (lf 3162383) (lf 1022408385615937568))))))
set_option maxRecDepth 524288 in
private def p20729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125a5bcc1cb09a10f3627683cc8d470c4419f469986e62dd226cc5a509b115a62d285688d2307245d1468d88c62e0a342c2f317111a0e2d58b788cff169c61c46738a522f5a21ac1e1086919be1778bd08cdb00d45d342bb8b560aea2e8c5a70ba119ae35186728c4719fc31146338cfe18ca302c67f0c09194e33f86528c9719fc325460d8d1a1832324c68d0c911856337861489bf1a1426f46678d0a1a0a322c6450cd91976322865c8cab191432a46358cd618d2312c66b0c4917de3488666803f17dc00f45f58bea007a2f7c5ef003d17b62f6801e8cc30c7c28385950726011410c81750931175635286990cc2110a2e9c5a70ba50ade2d582b6857b16ac15e42b98b560ae22dac5a50b6916ee2d285ba8b53169c2ea44438b52110a222c5a9088911262d48448988f0fa46234c1783b2305a055c0950155199624686648d4f07743534bdb8a7a2f6a5f3c52f17cd2f262d98bc8978f06ec5e34b9f839a2e7a62cc035175517762d785dc88a316c42284173892205ca18dc48f063512b624684ac8963123425842c98b660b22257c48d095d12ce24684b28b9316b42e44c5781120d246154c5580d600f401fc03f09f11de63bc871104921bca18cc33f091e0c642c54c5389e6079c0f2858b18a31024205801298972a8c56482a513c12ca659484b515710f1604883c51895313e1e18c4d862e0cf2625c03f00d9312647189b30242299a623c535188b0ddc1e74c439382048447b4c4194c2248c1de8a628b7b16942de44b98a5a066425c45b78b4a16da314c6850c5130fe1ba8b74987b14d41f783d0955b066455645b98b4a16e25bcc1d716f130ee0f984f89873101422f844491cb117c2e6463b936a23940908a6a8b7b16f431d4c37883e162a61ac5ab03ae0bbc15b46418c5a1902619c1a7106519c6342867098630bec35f4c2f8a5612da616c15d0ca619fc30d45f18d1a17c400f4c2b87c6306e60d801e983b007c60e8176985310940ac465982ba196421c46898cae182634886088ad71a64344856a984f007c2f8868d0c62093a60fcc1f0c19181e31a866b0c0d309605180c8984703dc0684c2187f600b22ffc6910bfd196632c8c1f8d1a1862349c2f30e7d17e634985f8983b187c2f74c1b8be21a343284c198c06188634686208237040c01641198236001c08c4c1784ae305629b82409827101c18c833a8c8f16c429c83810bba15ec22846438c8e190a33cc6850cf12f4e2d582f317a530462d5826f05e20ada607cb8b0d2930365f484f8981714ac2e644479802111a5ccc377075d19f61b3802c8be717cc00f46378d1a18da2f5c5eb0b99137e33e84de8d4314dc11e4697881a004a2f3c5e70d2d17ae2d486a10d4a17ac2f386950cc22e62604c1e309f1301e03483ce980b16cc0f182ff0a760b242be85dc8cbf1a8c32f44478b52111c26dc4db0b99174e29785d29807031c5054c018b4a1a8435285eb0bce1a5433085688c73007c31c82aa8ad3111c22284d70ad216d25ffc0ad01b109962d983010bb9098e132802304c510d60cd8244885f10d42bd842e8b9f14c42d382f90b9d2ff61c1837f00252fee2d3852b0b9d2fe61bb8be297ef12440ce467b8bd619ec26f4665973a070425645e98bd219925fac4630b4e2fcc2da86950bd61a845c14bf388c60dd429785a70ad217345c3844297e31a643304bef808604441c2801286fb0df41bc801297db17345c3cb870cc12fae00781168d4f0b8428e8212845f08bc13346778cee1a9a5f4c48f0922004a5f3c4690b992f9634d864d8d0a19325f1c51f176d2f862938bdf8b4e173a5eec17103452f6e03481e305fa09025ecc1e304812f362468519176d1a3e5e686a08cef1a3c33b4bd783a609241134bd5812a099a5e9c26f056d2f460eb826f057917362d385cc979f197c5e6c6a30d2918b6342862c8c7318e42f9c67f0be52f2e188833c853f06ec0b48192852b0a542ba829e8157080c02740a9815602a42c54bc984e20b221e3c35d078e0ff253ec57d0b1210b253acbc914ea0d2453e4bc986960d545394bc782d206425e2c1d903b606725e1ca61069a29aa5e0cbb709f216c408f4bbb837a06ec1094a71977629c41a78a8294db29b41a4834714dd29b6539834f14d92efe4068349101d2ef65de8a7b068e29c25dec34d06a629b25ddc35706a629ba5dcc35b06ba0eba5dbc5b303ba13e25dac1bf00592ece182853b06112ec60ec851f06f613e25d7c0ff02c52eb61b0802c975708240274ba9809e014428f8212974f0afc08a4ba58126058a5d1c56105662e8601484d0973f0da42af84d08c3f1a4c30f4b9d837605a40cf4b9b837a06822dec5eb0d2a16f25ccc445088e15a426b85bc972f07745cac21904262e4e01a8b91812a0142345c5a705f61752343c3690059136626c85bd0c7f1a542f586870ad5136626c856b056e1a2c347863e971f02940604b7d8b622df21e9c53d07a52e36084810d00252e2e351863a9713169c13782bd16f6173a5c3c5e70d492e16138829c895712342554b838b4e14bc2e64b818646004a5bfc5b1080e2df61c0845096f71a9431ec6990c792de613682b689ab169c32f86610bd6179c34a86a50b6a13542e642af8bfe1a4432742ad855e009c1564b7784ee067a5bac5a90806110a5b9c6a30d41132e010802704d11326264802b0995) (ReplayFast.packedGroup 6 0x285226dc40308c6136a644cc890b9934465e784489a1716d45e78bd69a0314e4132466b8cd61a5266ac407085932e628c82168d5b190c3568bde98a70e041e54c4583860982313c67b0c4d308e0e682b297330f9c5cc4c1989fe16442da4b8584e22e1414b80fb017d2f0e2c982cf0b6d299628c8cb8945316cc62940cb801a001c0658c2e816302a451440af816202bc2c54a5f8066022c02780511a1201ac2fec3770a7a17f2521c08d076f051c0b143b1876e13941d843ad875a0e7427c4a2981f202fa50fc519095919f604185ec8c6b108c19f462189ce13dc1da45f58b3a12ca1e8c02100a10f361e683d0849b17d431a824c8c3b009c66a460d8a723112300c4e109da0ed22fec51f199117ee0568c2289470d342f8441f8056099a1f5c4e509ee084a1edc51d00bf166c2e4404987320e9c27c400194d2000451a8049013a298c1a78a5f012a22d404789231a160d2453083eb14ca345c30686a28093000451a8d171a3a298c1a4835714c229ac0e58bac80030fac532800114c20d246894001800222d4024834500be008c04b808b14c60d3c52f8311064e2f2c62384d080bf0fac532805f084a273468b8001116a01245d681c1039a28a41528a4282ef02cc01a82c10239017e1f5860114c901261a28a6b17860d5c1a98a6314be0e8c688400187d629940008a6b06ae344a000c001143e345c1a281c7083e297c68085f9062217f4016401d82da064a00dc1bb0339005e25184d280070f241a04001800225f468b880880030f6c00181ef1a2e0d14533812714a2347c5148167083e297c00089230062088401683eb14ca005c00e81cd08ee290c53182831a1605dc60c805e80030fac5328d17002e00741a2803b0cfa0734521828302ee187431086090bf611dc531834914c20c4424f83270716006c00080489a3f345c1a283f7838200b21edca6b06ae0f6a001c345000629ac5e1835706a6298c52f831107ee0c9a001c00314be107e1a783db9a3a298a001c1ef1a2e00741a283db005e0004001803112460244531834914c20c44195849302f21874304841f1013029c05f441f868a0c4424f897d14ce049c528801b868a0c4419383eb14ca345c00d8807101210fc20a8425083e108c22989cd0b16032416080b3025e047a2feca6106920fdc53143db804607bc00b83451a3e0e2c02485fd0caa0fdc5318d0b07b615042684d1f868a0c9c1888a611a3e0d24491809114c5347e123804500b2027c68ec3eb14ca11dc53345f989460caa1f5c34b14c20d4452f835514c60d645358d17002e0d145e583b90792248c68e838b07460fac45a867d006207040e381cb1452287c51a822103de34342fc80489a3b0d2c530835114be0d146884d1b806a014268cc041022d345e68b8a6506a2297c1a58a6106220d141938d1714ca0d4452f835514c60e7c5334d17887a18062418a6306920d3c53086a314bd17e62fc86009a2b146427c81f90959344e2418a629a230c441934d0f86720c9a686c03100bd1836018801b002e105421289cd027e0174301860d0192309405080bf12f9342e1a283b906922f2c530449f893e0caa684c033011601b2683c037012e0142682c1c30325340e1aa808718553406251832e99ff101c2184cfd80f601e451c43e1810e01f448e43db87b6005c1f04cfb8a6a0f3a67cc35510e933de07d829c8c4b18942fa4cf5805200ac1594cef804633ba679c0f5056519163228610985f3144218467797f619dc6174cf18afa16242184cef80420aca676c1d7045133ae01482b28d470d6c3514ce982ce05da673c1ff0321339616682d70dc11bee282850b0df5338e07e80c299c303cc06b4cdf811a01c266ec035022d336e01d811699b3022c02b4cd785b631b62c88c6c8933141c24c4cd58042099a309c65f0c25334e28485ba99a3011c1c945d185f61742341c2cf0d05333e2c885b8999b076410b4ccb83b20902664c1d909f1331e282850b0dfd33162018444998714ec17f85dc89330c7c24c4cc1831a0a72629c27118a62f2265fc2c10b1532f65fe84f898e31674638468f8b6a1a3c2e84c838b3a12aa26ac5931905111e2c984d5088d32ee07880d0997306342564cb785b2164c2dc4cb589ee085a659c26f057132c607b80d6995f06fc0d04c0d822604441638c0c995b03fc1594cab84e20a62654c2bf0231329e2d085dc9427284c098895c994b082c27c4ca381e60342650c18d193f146425944d789ae16d264ec53d09f1326e15f8308993307741644c9784e2162a1efcc1b07bd3256282858f0b69324e0ee8bc8992300dc0274c8f8302084a646c40309b5316e1bd8c5a8ad30c5419344db8b22110e2b484d508861a9426d4c8b96e6136c2214c898d1e16da643c5b7181e0ae2642c50517e9320e16c85b6990315ac3524c7f83c60912634c51518d131f601d806a98f702b407a80d098f307342684c778482090c0f0819e98eb18d42fa4c7383c60b22039c03b00e52e0e2838b8298e3063414b4c6f979e16da636c50b0b6d15a65f885e70ad131ae30485ec98d316642554c67807601b2632c3e706ee0f2a631c1c10479318628485b498bb075c62e4c5f979e16d262ec2d50b6e303c15d4c5b88a6114261cc1cb09992f5e1ba844297a302b40684ba78bea18d41284ba3885e10b420580d09713101c2284b83863e)) (q (ReplayFast.packedGroup 6 0x372a23dc0b9002a001c0078a330242230c56c80ad08f627846e88da315a2341c56a834f0be6186c6aa4d07812e0e946838ba89baf104c6da83a915a111ee03a80871a360e9456a421b88f62b5a108c21109ce086a6e8c36b1ba22b5a6eacad71ba711ec56c4dc7931e104c56b45f9931e003c6e38ad7082617e45684dd186ce373e2098ad0802b005456481ab15460694006819e9b9b02cc05a858a9b9704046cb4dc788f22b6200cc14714bd00560d28019131e32b400a8a32851f106456d4019834a003407d82b1051e36e200acdc715ae02b44f08019002a355430b8609015a27840508adb0832367a6e4c19d154535560ae81211b56230a60fcc1f1aa9371e0d28dc582060aca60fcc1f02b9370e1b3832a9b830d8419f4dbf831e34cc0c94dbd875201426ddc09300a136e60cf8aa29b6f02b44f04db588260c9c568431186220d6c1934db38b4236526d8c349066536be0a280d69b5b0d7c19d4dab906e20e4097813114be24d26d4c0ad01a9369e019808b00a12eb60e38bac851f06ac0d38ac9051e2a4a6bfc03517510a460538d7e82db05b413d40a9815202fa143c291050e162a6d2c34907760f726d1c3a9064d36860e684ce9b3f04d46aa4037806e00e427c4d9d877e04e402e45f986ce17e2691c1bb1a45366e0aa8c7c9b33022c0274d97812600b26cac5390bb90f6e17183da846b0c54196422d845a08d427c4d93883603225d0c027174136461b08c4c802f0d9c00b4d8f8022064a6c6c34106860094005806e9aff03f405f4d5f834e059c0bd4d5d810a34a201ec03d045a01ba343c09d0d0d2e461098b91043130c601d8be88d9730c43a082f10d9530c61798c308fb71f6c40e8843050a1f6267bc0790f9530ce2a3880e90831f4c0748810904b2104432834f10e918963128c33104933a61428ce88fab158426447c781da03943f14329811600cc035417d9abe13cc28e817d065208640e18216865314746af817d004615c467b85c882fb123428e85711abe0ca42798587092236240be8021012a1f520bec51d1abe15c42e4817d005a1f1c67bc4591a351f1e06d851d1abe0ca424685711aba33dc2798587092208640c9827d0532029c07880fd17d200bc01d87af1afe214c3d888510f8e1fb41ac81b900fe04c42f685ff00b60874152819d105535fe09287bf0f721e8c1ac81b91b191ebe42181250f5d05f66ae8cf7065214742b88d5f0b920094014802b068a05f23eac2190326202414c417d9b1207a43ea8853108606e40758d7f03fe346c69d881f07520e943ed884d109e12540be4d7f901235fa3eacd8902461f5440487a49b1b01e431c47d583d207fc68d8d3b0faa0ea41d287e90fb21f843ee81b104fe1254075817d810e05f26c4c4f30b0e12342488571042e084c69d8d889a0b12342488d049b170d941954d898532064a6c3c48d091e10ca6c1c0f1014a02fa67bc3290a3a15c46af85c90bc6161c2b88cf7052e0a640c384810922200c05380bf01e21fac152819f0ffd33de24684911b0612044018805050209fc3e987fd19ee064a6c2c3030bb9360e240848d0992205c399c48d0e651f6e6c187db04fe1f526c1c2810506207a6c0c5470eed33de013818701850ca61948ceb891a073467584ce983b0e940284819855a33dc1594625836606b440c417d8c4a05f2420c35706a621723e8c16718391e7607d8808865314742b88d5f0b9212042f1832887a301fc04387b6865314742b88d5f0b9213cc42083d1042608640e4832901f60aca219c3a906590ca62c3848d091e15c414e8d6b056a040c07a843307520ca2219c5790b0a10cc2468d491b021f7c3f487d10fba1f8c3ea841b092a1e726c0c123109a104c42843d190f20a3c6af83d103fe35f66be8d7f8f4a1ec409087da8f4b048c3d24d7d900a1f4c6bdc1270f5135e640b880d096a1ffa1e8c51d09e6357c10b81c50ae2172422c83d1056535266a487d29aef0a3c43c48418a3a357c2b885c908fa21026bac1c9056535ce019806e9083123c4208cf506792eee5dd819e908314742b88d5f0b9213a427884f30b0e21040e48455079e023c133823300d20b2408c47a5824a1e92420c51d0ae2357c2e484f31ae6085a413c827108206a44194827836e06b44134d7389d213c41e7808b006611640284d718c1e03226b7c7e90fae12d43ef4d6d8046008415a4d6b805200ac15a4d6981e6359e0a681629acb03e40614d63897a1dda6b0c0a701811cce39884bd0e65357e2e385e31a85357624685e30991356e1a485ee9ab30d8c6a34d57891a07342678029056921e6246849110f1355606f80c89aa715e42c284309aa30dac2674d4f8922067a6a6c4dd0891352e2468491038e064a6a4c80b082620421e8c03507a1351e246848f065535161cf83630651350e24684c90ee61ddc25e887e9a831eec09087e49a5317c46944d3f98ea092a69ec103005a07240e28214821b04340848be890f307140c947f990da21e420d87f89a77029c69cc03517d134de2cc85c894cb16745324d35853e348c699c519095534c607b84251a5f0d7c21f4d2d86220caa695c381079d10a6214842b0b1534a630c815c9a4f06fc0cf4d25814a03c406a4d2382d2063a690c095009d347e13b81e50591347625981c70955345e08780d08abb023463e45538aba154c27c4d13818e) (q (ReplayFast.packedGroup 6 0x25245028139121d252609a8131129124364868a4d139204fc48f490d92ba27dc09c890c99270b746494e13880611945eb4e1187ce0f3a5c0c59d17010eae1cd83ab09f1383e18b8bb69c1b100c7034e0b817626aa704c61d1bd1228e09181251145381e1b984489c0b00dc02848978246049444b4e039b6e045a700c1cb04cd37fe1bb8c069bfb138427683ae9bf7146c5cc4b818a2e12ac5c084ac9bf306140094ddd9bae37741934beb80162faa6fbc2fd01a537d600f865507b937ce02388c89be3009401481629bdf00ac21f4ded812e18426eccbc7047a09140e18dd89bd708f411d853d18cd37a604c8162981f072c1344b13981e1142583cb1313e610745834b03962226842098b029bcf100c2244de5842e369c6654de3862212ac6f0c3611a39377e04e82688d2f16cc2c58dcd02261a5a68ecd1d09a212aa6eecdd700560d9c0c784ac9bb709146ecc08f04d12e060c28b809baf12cc68e818e9bab095c5ed4dd38a2214d41bb8c470796366469683b2980f14f460345d591ca101422f85d49ba300d402a4d0788b2341a647c1db191d034e0f18bc8814b02940694dcf870e004a206c40d070a1142608c37b17c5303e2c284f88b6f16dc6078c109b97144c6e4c1dd0425371e0e684d29b73076428984f89b6f101c62d4c218012003408b46278492074c31381f0978700240ed8b9087f30fe461046839786303c34144b9897a12e26dac26d059a0ae2606c5b3181936262718d889a2b123468a4d0381da340a6d8c02110112b561ac8ad495a30d2c5684cbb814a32ea6d1c26f1b450ac607a82b09b3b01f46ce4d9381c6364a674c1a719d134de04a8d36884f03dc213483985be20e200bc1c7002d07060e0819e9b5716846614d0d80ee3432673c1c319cd33f603e8cfc87c302241f04cc789fe331a612c0dd184919be2d5866e992f022c64b4d998066366207cc0f9101134b61ad8d2c9ae7022c6b94ca186ca351a627c59d19412f4e1ae8c4e97970d6c5e546ad85e61ab45e94da383aa0bcc15b495d826204d44a1427584ea25724cdc1211335333612b8ccc9abf2e1c2d44d5586f62e2208dc1c9023534de0e181ff04d1109e21380d488ff0c9c23f832a80af025c02b4d078a36172264bc0331a1214f40354c838a7a31f25b2c0e30be100fe0c78c83032100f6047806f007a00fa5adc3bf027e018256ec5350ace2b5e27283ce95ab06e407785f095a7144c2b34ad1882e10e2500c0950c2127ee0478c7c855f01dc01883bf1b3a0abc1ee439f873e27ec1a88a01069e120c4ff43a5812e0e9468d4ac9846e13e24fec4e109de084a1cfc39f13fa0d244ff834b09062802551c313064d18ce319861a95270244037468783961a1a4f0c043008213e21cfc39f13c10e8e04b83a28ccb19940cf49e193fe0d545008479140525761398012873f0c441cf8a02803705a400d479b8a6a0ddc28884f88f2b044400947918b66325a1c7c371071d1b5e26a826b0c7d1b5624785850af210b4369c35d0679090e12186d50da6117436b424384861e44232879a848711ac23087948477090c277823a845314a411449358a2a34da41ccbc90b36139c2e448378d4a18f465944a389460eba342c18302e519f60468c668c6b002c00781148c47024c308c035009d17e60eb86848aab25745b283bd16b5128e28f804f0761124e2f9865b08710a3e35183cc84370c9c1888313079502e628784ac802b36dc00a80b900561054013821b087e2b5a10dc28f002b005410d84891465005610d8a3315aa00540718dd488ff145c2564015802a029c4c7417b83f213e20b3c3bb1b61005605c8015001e128c311855508fe17cc568835715ba07040e381cd15462a4c5648167050605ec2498dc28aab086c51988371072020c03e88c3003224d2251c60f184a04bc10d8a33017208e6013802302c5086e00a80a1001e037c05a80b309462b5404382390be6183c10d44a3814e263c0038d54893f0124028447f869e17ca05cc0a7017108e61a2835706922b74569883710720d3c1aa8ad115ae127c31a858a817302b44f080b915ba341c56b85f9131e0054006823915a6106c3088a330aaa2b4423f80750126023404d84a3118624d456a8603077a343410e84b51b9115566838dc688ff155456a847f15b10e8e1d180508aab02e456e8d0715ae17e44c7867d001a067c2aa467d86b200540038ad91b7a230c33e8609184a04bc0b1461195ae001c0908d550c22230c56c836d004a36f211ccd0715ae263c11c835b1b9d184600781211186375c56c423993c218446af8adb025e04d409f8141146624d4567808d18fa08e42aa802c8c2302e456e8d0715ae17e4308865d15b610641ac84389abf27846838ad70bf2028414780c89a0f17e405c8add131e0054050800f1ba628cc6838ad306be120c56a808706ae02b409089e1118636ac2f686090192105419f4d079a0e120c56a4d558242230c56c8c1d812e3072683c01501722b742fc898f1ba628cc04384a30c3202b46aa89e098970e2c19345f9931e03940748dd51465155607980ff189511ee1b485190aaa134a10dcd9f15b502e62fc8a93131e02e405d847b1a0e230c56c821b1ba20054006800f082636d4568839f06562b54249808306aa17bc30f8d5f1b71341e003809300a2341c56b841315a20ea456c4d0786d6) (ReplayFast.packedGroup 6 0xbb4649873d05ea1c3c5d88392872b07ac3ab8ed717ca14142d487611b6e0e4e5fa876a83d73b5c5f2850503a616342b8856f0a6a17f45fc870f0e7a0bd462e41d195b2251c1108ab882eb3b5c5f286750e9a2f940e98ed703d60e54338849902ea0c7c32685050b4a1d5c378852f06e2144c724839309ba07440228e7b0e1d0e563388ed7170612ec5f2862d0a0a16940e985710a6a0fbc378851315a6091c12b870f09ba0dbc1ca44dd8a62317c28343958a622edc1e7873d00b20bd467641eb97ca3ae434e86150ce23b5c24c8b8303660c7c32685050b4a074c2ce857303d6137463784df07de14d42a0839489bf14ac26f439583d20dbc1b9876b16fa374423c83cb05b6011c696812b072a340c4734c6f9dae2f94282831f0ce212642d281eb0ead317e16e8ea90e7907ae326837103d6386226ec4dd03d530fe35285e71dae32545f247d18826268a2dec5e103a5166e6378c3e897315cc2b68436871f0b5417985bc83a7074c2e5859b0bc908a627e831f071e3ae20e9c4b90eae3b643e8877f17ca3b5c2b8856d1b2a14e42fa805905da1ddc2018c950d361a54316865f1716317c39e8bf905fe1bc438781d3049208a262fc2d51c7512e625c8c5f0d8d3b6e2018d0a98bf3b5c5f285050b1a317c76cced90fa116de0ea82d30b6d3b662b98ed897cb166c3be47d18b361f443be438f97ca0e3a3e8c7771dae325434d86710e9a12f45c144b98efe15b4529877709721c3a33ac69b192912e676b859b0efa1f4433a84b89db3316c3b54ed78b3a1dca76ac57318b53b4e71e847d16f93b461b081c709a50b1e1638c0d172a06045f74d5f9c1a2f3c75c467f88be357c33f4ec786ea3b1a767c5730ada114427685dc8f4312f43d041eb83d60e4a766c53907953b2e1af833e9d9302641344ec78a5e1752762c5270ba933ee0348c0707a60fb419f47d18bce32522b5c1e119f509ae13585970ad5102e205811c84570024006811c82df06f40b7822b0339069e0d387d09d8700c402d4ec18406280275fc42307993af628883f50acd32760f18c9c9d77101422e8bd6807301546cc805700720f3a73dc257042930262d98c089c73164473d4a058242281267dc5b11c712d6e1f78cfa8b2b01f45ad44998b2a126275cc59118c133262d68cc8970716545c1478789fe1e1a36bc5930dad32ce01184d28b7b16f46594eb79cd6023c0ac4c4398862a2275ac2ef0d650fa61f483ca9d670b5461a4eb1805200841fe42b984de0bc415c4c3584de30d215bc1d7056d3a6e22a84071d361722031c063013d38662978e189d5f14d465e4ead9b4e0f3a755c12312e139262848e489d5316ac29881d709bd3a762d68e9c9d4f076429b825704793a9629b823e99a319346684ea388d21d722d4c52f08d216a2750c1d9047d3a7e31a833c8bf314c42fc43238a2e0df419180129973077465c432386460eba256c59d09593a7629e8cc89d3715b421842bd84de0af22e6c4671cda173274cccd71cf339e434a45b589fe16d274bc4f309de16cc13285a11b9a346274ac271053a029c5c24e9381762702739c0450721115e1bd84571ce615cc22846ad83aa1ab2748c00d0229136616a84d89d1f2e7411e4d4d9a9a0af2746c5ab03aa38661b88e1891cb19fc5c388e493c3278408e4dd387d2374a745c1d50a06137a6ddc0351b7539ce28d8e729d13278408a4e8780d214f460384f704813a1665384ed17113a0e03481589d0313bc10b4dcf881a373c2284e7f8a26085a6f3c13b1815135e5f885e709ae379a73ec69d196d39ee16a85b89cf3197c6624cc7998e16d273bc3851b9d19162d0858a88e7191423942898512162a717c40702a610c25f6c53b194d029607880a48cc315f42ee45078c9a19c42838e2f0cc11a665f686989bcb076428982571bc939d62318c3e9ce7115c2e44e718a6a0fa42b34c8d88be3232737c53117bd2ec62d88537176139b65c38cc49cd7056401d806e981314dc6044e6988ce32326dcc5371b711026218842f08120cf2733c5af0a76302220fc025083d39962d7853b1761398e228857b0bb9317e62f8e129cc30b0c27c42658b42099272fc51107d2388272ec377076531ae63580c89c6727847194e5b85c2326272cc33d085d332628e817d1991395e1b2832e9bf316845294d858a2a12ca256cdf90959294e29d8d84916722cc52a838d14a5395629b830c89b309bc2c884d89ca70d642494e5187ce122a727c2750b15136620084d89c9b12742904e4b86a2124a6ffc3e71bfd39261b884de9c8f13dc10a4673833219ca722c5a119a9390e28c84ae9c833904240847d150139065b48489151138fe0c1832a871f0f5c1c74e3d8702301a71dc44909ba0aea71cc53d070213e271bc035023926965298121134938d60a481629c67373408e4b8d881a2e32309ce0d0c2604b2718c4cb1ae938be0e884de9c5b14e42fa4e2b86ca0c9a712c40306ea1122708ca8d125e04fc4ec45f586ee3842256c5f51c4a12b2714c3650915389e6278a651c4b0d9c19347878a0213f43c34e2387ce38861bb83b4823f003c08f4cc18b3a330270fc4e50acd143630a812c83e3011c28681f09c3b009c01082609c3726ac46d812114b1386628684de9c2f274c09f89289c2b24844e5813f14b528160938a5886270c4c1c4495d9256275409f8a88921f)))) (q (q (ReplayFast.packedGroup 6 0xaac1e7880f179601f41df880d177e16dc6508811085a03a420b87891b0e1ea409388050b8e1e3c282858f192a1a6c3388497097a12fc61545b7855638a46a344cd815a34e2155ccb31025093e00380bf814e351c01480be82970efc1e08866800f2184266800708fa2172003c00710c5035e10a82ea8157123c2db4007810e001c3ee80a70522217c07680d702ba186431b814b04fa02ac3ce88448297001c06087dc81af04d409c87ef17ea1f22055c0ed09220aac0d281ab033e20b2003c62f10aa035c0a5880b049e20ec0428007108a182c3d980ab01ce218c09d815d0c3218dc155462f8296202c091884d049e20ec0428007108a182c3d980e70c5e19b405080ad10c61fbc09a8d95183d18be127883b0296202c0428007108a039c097815302ba1fbc4318617014636543048d9e8c17218409084cd8902202a127c007108a124412787b302421334405424f800e2114248824f099b3484666882c849f202c0918ec11099035e0038845016e06d40d8883b1a0a2082055c007108a1234248827d05060a04410884d04120652032c1bd04622fda003c00708fa2182003c0d7107631bc41680070c3e02ac0d4814b1016039442e8065049e215426682210f92087434885f10ca2055403983b907c5133642e869100ca309a212c5c705d1093e0d4821f0d22309a0e5c09301fe38d20abcb650c05035e06b880b0297120443040d781ae3b04248848d19ce2084637882d000e187c4268ce903d2280206bc1210f6502ae42e848d0922022403e808310761f243d980ab19ce1334426882103d233a2032c34501ad001e637882d000e1fbc06e8d030c16052c2f7807502ae019442e41578112021c41d880b029b07246564065905a01941ae836910b612d44324065905a001c3f780dd1a06182c0a585ef014615e42c3857f0ae2019442f8d530632216c6c982a7025e2154638883b010a2eba032c82d000e1fbc06e8d030c16052c2f78065184a0a9c42a8c7110760214242880a82971fbc247834501ae052c432834d10b60cf419f83c9082a218c3e4813f1849052e0e68bc281af123412740659b2a218a003c007039620ea003c14b10aa03d441684e909e6123c12381a9029a08fc0ab80d701a2001c3178425004a01940468091067a202c42e885b01ca356a212c0f50296215427984e9048e053411f815701ae0344003862f105a06a4246882510160394212482581ea052c42a84f309d2091c0a6823f02ae0344003806d01ae18bc41681a90af2209442f8ba301d20f242f7835510b9209627484f1090a2f92317c57900ea0224042806d10ba202c1e48485174505360a588550c5e01d4040808500f61ecc40587c900660534035462f905a06a4317814b10aa123441284258bde0d142128da110c9209607a80e51ace202a317c0f500460aca127cda11049072e0e48cf2829703d4416814b043e35d441d414b905a18bc0a5883b0352072c42e8089049e1a4624685410a8e132443241cb905a052c41d81a9173e219421286910bde02140e5469181ca072e244880a8297072407a882d0d22072c4328dc5035a217c07485ef00ea052c42e8ba5096a216a5d2c35d0059052e043808300fa202c3d987c902962e92681c1a9035a20ec68188649b2b10542478419083a217c765885a98e331c43e48d45811e08ce1198d9a975f2ebc4054c71827e218a0e5c48d068a10940e58864884b0d14638834d084a216a690c2a110aa0a943f780991ad134162c38571186a0a646824d03891a1f52266c0331a4102ae01980aa8397072c2b084cc99f30bcc38147c580f202143e24ced84ae1792666c1bd033d210e248848f0076029c0094803857e0b9a3ecc15319751ebe421880302461ebc69d87d8987f30fc3bd4cc1891a34b243dc87b06b20d5c437487b99f221ea659c48d091e3512645c38b065932160148d4698e30d4c1ac885e98df12446934be9820e042c5f44c33847e0c323a0c2ef0e81213e1b581cb0c811ff6246849118651ec63d8884d071a213a0f7c7a9100207bc3fe4c5f837a2fda40dc1b1036a206a128c1b5010a0942212c48f084a0cfa62ec025196530fe38982490de930d6246849103fa30ce0e181909863205c6198800985b13c424684e3091e0d8c1da832c97eb02b46184be5884a0f2a5e1c3690c8128a60ba8a2897631c2c12486ea95af138456b4b5f96d2257c1de8b5e970f0f9c1e64b838a32060c5e14b5b9d721d2a556c51f173126ae74e8306878f0d741e383fd078613e24d2c51d0b91239e59289ab08262cba296cbcb085d066629681988a1b011c286869c91a7048446948d58d2a197c703467d880a2f5a2dbc35d067d0e1e0ba85b109e20e1c727450b8a1616da320c48d099d137626e869485a70b4c6d1422785e62f820ccc2ef186a066432082268ceb071c0c8462d82ea0a7414c81c51959110e202845f0885135628484d48bfb0bdc55645bd85ba09c4660879d18e10b1e16e82c68b5300ec0ac441186f610421f4c37707d116760d78d3e8b1b14b425b456f8a263332163c2c71925141e0a3867c89bf269446a44dd96e6173a24ccc2d07c90e5632f8c8a87272e1c34641eb87022d6a0e9cb43026e257a0bac5bd0efe05d40f5839303a616746e9875687273b543b58ed7190a2f920f5c175187e3b5c5f2850503a615c40f58757072a) (q (ReplayFast.packedGroup 6 0xe5434a41ed83da09fc36e468583b61a1224fc09703f200dc24f468981c610e4344869090430be467c480d8e960924382480b877e01821d2c38116fe0e94756426b84d61a92403cd2d0c0920161b98d1118c11ffe01a81148ff30d8c1fe47f79d62122a3fac15f02c200b23f9c0210dfd1fc62dd8bcf1d751fbe0d081a30056004419e47e38b6616c408c467f8a6219fa3f0c8c915d60e3457241df842e077c0ee81148a6714cc72a438980860e22322c5af0c891f7629a83ef180e01a427b8241187a096412d8337005a057c3ebc0cd02b11f4e29d819c8c4f14a431347cb8b223b6a3e4c5b31939135e2c884d68f8b11646fd47c380ee3b0a3dfc17519551e460ba8790852f05d414b429d82ea0a7214cc1750531167e0ba859e8abb051c2ae47bb8b563a2a313c5030c4d1b5e2d286d68f6f05d474a47b58b622c4a3d9c17517091eb60da8d5c800b04fc06e80a3083a00146b847ab85b60b6436e44dd89ba318215cc2d505711ea61708934826f04dc09e89d0869b06a463a834c8c9704dc09989168c0b0f9c63283cd192e1802199c2e905d60b0414dc1750535023e04788ef069623a2047c34906aa23aa02ec08f18fa01b41bb822c800b1814325805d000a0cca3d3c0770bd9154e5e985528f4b009401184d08f4701a429e82fd18fd1e861a78357168d02a607e80a88f3f101422e8d0a8f1f088c1108abe8f1324e4498821f12991d16005800f02391bfe01a8e031a351a4607180c88ce31474108821702d6064a336c07d077a018231bcb3d11c60e3459c462f89ee0eca312c137027a271a307c405089106660eb81988c1714d41f78c528b6f264446281211469166e1b985d48b2b143c25945638ada17722a2c4ff0b750a1650d8285148112165108a83092a29ba23bc0eb133d10de2d08cfe885b0cf421b43d18b22331a167c26d0b2e14241678c86879316540ae434d8442092a054cce302ea02a2127c5ad0b660b9a119c1f5192102ae11984890156093c003831d09e2138c1d78da710e201f43e6424f890208ce0f78075049e203c03e80890f8620041198562849f02ac0f783a5102502ae1a681ef0156093c24284771025093e04181ef090e203a055c5790b0a10c41a680ab0792020403b81ef09121f0c400824f00ca35e21e4c0ab069a01dc04181ef09d213c440787cb028e0f2c03a8c6681570d3403b8083000e02ac3e5886f10860e8e20987e0869b07bc3d484810f7507be03f8079069a07bc1e887a3049e01943df87ab074612d43da41ef810e0d341e481ef00ca20bc2168857054e13343f9442d869a0f240f7807504650f2603c83c908fa1f321e4c42d07470f241d1442d869a0e94127834d00ca20c443f84b510d50e8e24786d2849f0da4127434d810a021c3e2842d107a00cc60e883e80b30d342f94007800e3284003848d091e370c02c40bf8f6e04843f04059874602fc2cd805888671234248882719ce189202cc3a3086606b42a280bf00b231bc3eb81210f5510ce2a283a3017e01643f4843310f20a2c09188528b3710cc246849119ce31bc4134545874602fc6bb843398de18921d1c0bf0f3a0e8c00385b7091a123c3f1832d0752182c3dc43a3800e12342478c8b000e16dc65980590a8a16dc0038cb310f602fc1d1859b0866183c3ce87de8c1f32cc3ce87e107761f9a219c5b7000e32cc43d83a300b203b4246848f003e19543058433000e32cc3db87b51b4a1ef22cdc05901da001c659848d091e351c196802907520f4400f865507ba1edc090860e8a8b01d40f783d1006636f21d1ccc1000d02fe00385b7091a123c2cd80bf074610cc3df43a3800e16dc2cd80bf00b20e8c659887b091a123c1968d2d07160ea43dc87b7010e1164229862f1b061e942a2462f8f6a1ee43d3841b0925166e279848d09c612440d2859b036e06e40d981ad106a20744148191186a2eea2cdc1a50922212c0d5819f106502fe2cd8059000e048405f87e88b3701641d180070b6e32cc43d860b0b3602fc3f1459b80b201fc0038125196612342478d47065a00a41c5845908a6183c2a2c48d003e124c32a83e507ba15143d084bd0b221e7c22e859a8c1f20243f0460b824201622dbc0071ab201640ad848a8b2b18cc125442d810a01fc3d643b781da037c3fa43a381da03ac42341ef810e33da02cc00703de01640468c85076d016602c81ef09021f320f7c059000e123424787c31b8635640f780650ffe023c5fa87eb054e08cc40341ef885a205c1d184e909e612342718c310ace07bc10a8d630dfd158e40380650ffe0a9c3f5442d9b4e0ea440943a38746356421688431a0910b627484e31862159c3bb43a390f235dc14587d310260e8c1d48da6874735ec40242ab89d213c41e7424f891a158c61c414b82961d4202cc059000e13a4278824f055610b401a83a3079e2f2c0a58579085a13342c2800709d213c402c803507460f3c5e584371b0e16540038bcb194212fa2cac4e909e201641e785790fca21f443887f7027e3094367860f02922fa430285dd10b21d142ca82f50efd10b6003842d185a351a216c059000e13a42788cb3079e2f2c216814b829621cc1de886c885b001c6508bcb0b0a15e421684970ea212fe3fc84bf082e10643f844bf90d210743fa449781e636ba155c24f00b2001c2bc84e909e2161424688150fa6) (ReplayFast.packedGroup 6 0x29cc318428992fe32c42b48a951556177c2d78a2b1562167c5598ac90702113c633828914b61764571ca0d0d8d2b26610811905ba064a559c487090611e44d7497f9556121c571897f08f2120c2438569156616bc5644ae388f2120c243856915662aac2d780f7157a2b260fb89af15922aba2b4c3650ad203dc21f4a9580562a52564cac90a32296a564c4af14b52af629d85db0a7239aa559c5df135e2abc52d8ab189da139453284ab0ac7200c2b14aaf91f204844e14569890e120c555847906ca395c1888569064e2a8c2288beb1d9a114453285190bbe200c3a28e671cd52aae0128021087d2aa62cc85f0952f0dac2688a95804e10fa50dc1031bde37124f1c41f0c3a10fa18ac365062a11fa3e9c5af0bba13e41bd8a948c63310c6248a971892166403f863080b705a43e940318062016a4d1c20518751e864f189a3152206cc566428985121e824d7ca1b14fd25fe29d85db0a7236a473548df976e38ca45bc97f024e22da451c8a311be04844d7489d8246049444e4aa189c213bc274828904292a765128971915604844b8478f8f1e1e2248dcbc9032518c65de8a3b0be218c4125821f0446246a166c2cd05b21cfa476c12111d92a6e025804d09452a5e09d86c68433138c2798218952b373415f89e09507138c279821694f72a2c47c8125166929ae5458b350246270a502ca330a8e29524c1c4e5196922e62708e80913f227c45c8982913f386c0928123113d22e650288b891df0c040ac48bd94ba261c09388bc81bb23bc06e493794d624dc4ec4a7386be0d020fbc1f7194929c629d8e8e876b147c1da489182422242537c4e10429293e6d4815893db2314378484787ae1d32153c847153908364f68af5054e2aaa0bdc20d02f528ae2728e4692eb12f439c405b80b608841118abc850b2a0c53984b5145509fe142897512f209fc4bd4a2181ee36a2141c28312fd249e5408927078229ca4a5c13b0272252a141ca47050628824e8c1c31bb6098a3d0cdbf003a274203fc07f149d130626087a116b20d1c5a640dd81ba2594070897894b712f43b94a0d90f628344b144c38a8213242614a0d827604d45064a53834a06842cc44c39346130c56689e39346278a03fc08500fd293e03f8089010222da08fca35147a05044e3400b8016047a51cc2c50b151ace35982490d5d25261e6835f06fd1fb64a487ec940f138465348dd920623724f8c92f13b204f453547a186921e824c4c989036206e454f49dd93ba2bf450382a51579277651c89f10542277251cc2a3054e2aba512c2a3054e2ac249bc2a3054e2892441c937124d00ce04580331106342250ec20d03f205fc65e4a1b9476151c5454a1789a213240e38d8486ff14e41e783cd06fe0cfa4f5c3c11609279e042808715dd0f8604283e0933b14ec63b490b933a25fa116c22d04c522c645883e091df039447749039216240c09c89ea93cb06bc0da8a1a9163022445849a3836e06bc0da89ad1531231e4d188c693c726b44cf49d18922162a4d6c1a51a6a16624d1c34f06ae2b9a4cfc1b103722a524cec9770a8e261a4c9ca310a8e293a4c8c7a70bfe34324c4ca9703662c5a4c2c1bd005925f61ea8a7106ae0d243518a7a850b0a141408283143925be4f2838d13cd1896312890b9206242a4b6c4e703c2076401f4639837218e223bc7bb08ed259e0188d9c8403080472640dd81ce039406e89c8918f2bbc1a98ae2910f2ecc564830480ff221c03f8087118d221e4578083147101de443891d00ee22ba03cc07912da259a498c931124d25b6041807d1109259e45b8077124d01e603f808700f2223202ccaef00b22ba249bc9d1027e2a02498c13714c5240e0988135127523be07580df12cd23ae045802c87c333f41f0893691d3070c0e4829a91c7106442c48dd923a271c09f8a3c8c4b189409889e2910f01fc03c888691a71a4426848c584921c3a45ac97f12da04c4481487381ca21ca458c07b124d226e44d86e507ae1b9a44dc541049220341eb870691270d245ae435b86b600b2445c07b01022212441ca5300dd21ee09c8131142d21ce07480dd13a521b606f80ed12dd18e61ac863890d3054c5ff486790421c4a432c4e309e20eca2ccc59910ca06dc0d48ab290cb166455081ad159916660d581b9036a2aa2118c231037a067228ac5990a2a3784634400587820012294c88b1106104c447414f829e337a0f6c99d134e26240f6899283af075c294486389920d845e58d1c90c3340429c857917f1111620284610889217e0ec885d891a146427c428982ea0a2242dc1c303fa09a242cc3590372124a0c7c1f902d6063a3ddc0e901da03bc4bc46638752346a314c0a31b3d150e54d8aff050626ca0b8c171033d0e462d4811c83e307c444e8087112507c6041807f12fd0756023850303aa0dcc70686630c9a18a41c881f10a861eea3d6c0eb0f590af60ea82bc907b049c0928984904f209c45a8a51024e25f2413c83d0246209a42bc8dd135a048452d4855964e26b42098b30909b2e6c0b94847936a0a0c5804237846e0f1427c48458a6a34aa41ec8d3134520ee1398190870f101c32242bb83ae0bd415d4385870a0e1a41bc837044d20b657b8b1b05422ada413c97d024a226a33dc127116114a6294867a8c2702ec0238612904b011c05d889e8d23071c0e6829a872b))) (q (ReplayFast.packedGroup 6 0x7346e2474190421d0443348a592de22920d9c1b30372166414f8a9092ef0ddc766496398520f32487c0ad19b9202e4878e148f13041c3c4422f837a08ba23bc0e508ed155e1788eb48403155c100407d80fa202a4a4c1b5133d21b6072886c87d314d41f441d383a6257409d8135141124de09a81391229074e0e98a888c4b08240b94037806e189248dc159015a004a171c2e31b31181e15f860c849701ec0308607049518be2d682e10c5d24661e682ab186d240e1af833c8c5f18bc08e47a1935a1e82480c5b3197d23e62d982c117d2162a478c2a30542277a476c5991a46267a470c0350c220b8408e46258c4a013a251c3770945237e27b817317f9230e1dd83bf120122f65b488f7071a2d4a0d8c9e5143206c451848b1938e28c41518a34915f23b44db48a984122eac01181908f271e4c231845f0f191e4e75187928c6718cc0ae48a39b4e2ab46cc489591e2151c47c4891951a28f42a38a809117222c043808515d9222e51e8089150109564c98a4684a70954129802c9107265c4e2854713751bb656d8b370a8e2cb2281ca7f1372048447844fd89fa140c37641978646065a3c2c09118f912f625e878490f7029c08e483b86d6347426447d38fa62d5a306c2e905ce082414d44b3830612ca105c20b1c2108de11b8c54800b29b400240778c1a01da002ca3d146e24744bb8005138d1f4e1e089568f1f22d444181210f1d1ed616882d50de51e3e4548131111905b627784e1042a2a840b64789821618c613b80128c5f05f46e643838706298a312c51f03f613e2306c08511150f861f088b08b3b06ac55d428996022c8c14089b480b71e3c3c4805b15bd005e148848308f20a242ce80170c1a00ec08c80b5822a02d45be460d8a7234ac08c4017802e2aac2a08289152a09a42ef8a1b0c1a31f417f8625180918364a4859c8707238409089b085130a4423c8483051216740aa89488513005c2ce8383090e28842a08159152e2a545558a1b00d2120c1348288862b2b6418a8a3a8ad318342b48895024a263a306ca33115e049c4bb43839bda01566cc8539079e18341c180548b3b0a44510859c841721ec10589188b3b005c5558541152a09a42ef848708f218442ce803b18ce01bc0aa8a1b113e1896174833303c629c2310c40d17d516763108017155618442a08a9504d2121c23c86c70bbe167446e899d13d9188600b8aab0c22121c23c85df02b21676101889e8af7283c58682a5158915a609081231185158e273862e82e32e740b8829a898329c414d43b5876a28ea254c8a31179047e312811e889f224448343b5919204844ca439b89c613c41d7432386460a621b2ca0514b90c8e41d8294862b04944644203857e0ba207bc4b10a41016e1128aa4802f0a4423c8203002e14e463286a31559005e2a08a97002d012e2d78dcd1c660c0408b40179436150400b805b04062a5423c804b0bb60c8c2ec85df090603dc2cf83148647147c0fa8bd5180a0c0c08c837b0f690c5628f85af1b1237341da83eb1536237c18a8c5a81ef080c02585db00b616bc2a0848d01ee34dc0fa83ab1c8503de2d7805b0096176c5328a95002e17640198479090628842438a73064621745e280f6864729942ec803307d6060c0cf80f78bbe1c944d78a6b06460c0436389030a8e03da191c2cd1651012e101805b152a005c50d848708f216bc2a0804b17aa14ec227404b890e120c23c85af1b12012c2b685d70735012e02585af0bba13bc27689fd15360d9425481831b9a0c8a227c5dd0ada0e6e1cd8a5b14d50e6e699839b1a290ed628f817b076a323c1be436595360d941958011081a246c3a2441184ea0a621dac193003a05ec008800d0822162a101caab1a36016a07ec3eb079d03de5b48135141d016e00b805b01fa10fc1b5848708f2338c5328a5b14f5016e00b848708f2227a00bc541152e005c246847914b621fa00bc5410bbe2aac148801703f6083c68d80f714422a5c02d40f78bb6176440181750fa5016e50d8aab0522005c68d838b04062a5424384830b5e016c52f8e2d133a29cc0d080f70d8e240c506854713b903de2cc80dd050a22c44be85f1126e19442a383dd147a0eec51b405b890e0a4406e8aab002e346c10781fb0412080c241847903d216bc0ac8abd09f20eac1bb83791c8635cc6d68a5b043a13044d789e7153e167457940178a822a5c23c8483090e2aac54a805b07620d94310851f1a7a10fc07b801703fa0ed41bc832b0c02177c5328563143d005e1d883b506f20cac28f86210b5e150410a80170952060c1be8dcd0bb229c4144c1a118922a744d7405b8a822a5c23c85af0a82016c0fe820503e6278c29d84f903ee12bc537848708f2296c54541f786ca2a8a081caaf1515016e54a8aab0bbe121c24184790ad225fc658810300520d7c1448ecd18ce016c0fb8451143615ea105c13512c507de6108119057e26740ce844e80b72aac4bf810306be120c1448ecd18ce00a46588569090e2a5423c85af041607dc02d85db135e113c76784ab14b62b8a227c1e902320b7415a80dd0c61040e4bf85df090e120c23c843f02060a24227857b08a204644d781dd042a1464537ca5b155d15ee2c4857b0536200c17385dd03ba29ba227c1030512036c4bf8569152a2aac243848308f207a42d781f700b614ec2ed853918fa) (q (ReplayFast.packedGroup 6 0xa3c35486a505c6199c5f8818509a613f446385990a961dac7068df485c705d401380fb052e378c0c842499762092417143358ebe11a43b4418185be05d468382710b66147464983db172e0554083810b08fa06041e68013066a282a282c0550a0a08d22cdc80d0ded163e467899b1481158e6b0889e8a370afc6244505821e14142b1851b08b20f9c3e28e210d4636645c345058bc6043c28284590ac5163668f8bfc8ac71dfc295876b0ec2166c3a6450585c21ea44d28d610992279c2ba8a6b0292396a234c59b0e95115e389870d0e121c2c455870485c71bd4374859b0dc901563be823505c6110c18085e108d2324c2828d010af2043c3b5870f1926178429c85b308ae0ddc1f3897700aa13e41988bc909f6145c16589e70b7619ac2c644578b4a1ddc378874d05b6115a234c77d08860b8c11a8d010afa0c04087858f05d61eac164846900ab0f9c4bb80550ac5163e1808d010afa043c4308c99059611a63b5874d06e6334c34a865f0c1e1d82221c4430ef9117e0aa85f488af011c1b98626807314d46cc8c470071110e11a844305c617941f7858f08ae2fa46ff8df7021e301c165836f0b461e441ff84690ed5115e11a82e308861dfc2f2858f08ae1c3c298876108be17ac2c9c2db0de1163e5f4858e8a0b0bf40348bdb0a0a1e8a234cd1108d1163e29a85b303ba0b742898bf91361141626581bd1d92293a221c4430ef9135646a84d488870b8c11a85e50b1e1dfc22b87250b2632dc22185048b1f0bf46ea8bdb0f460bac12c8b7718e5141634a8b730b9e1c22202c2d90e510b8e3be82e3046a0c0408785e1080a324c3b587610eee13fc3ab86f105b61fc2202c23505c6115c3b084050bc21dda202c4ff080a14142c8879e8a0b13fc36b872a88af043c3b5439585b20b6c36f4393872639d217ac2d90e3d0b8e171863f05c608d417a83950eb61d9475d85e90d3a32543ba85bd19ae1bd21cac2e3046a0bd422b85050dce1d4416d83948a0b0dd42dc852f05b61754374445799260bb417e845708c630042e944578ea219fc38342e3846a17e411a82e3021e1dba171c23508ae0b8a234cc6d19a61be2171c2e308d2043c3ae446997ce1a942f3810f19ae1baa22bc2f5046a043c64982ed0b7a1d743a9876708d214142c7868e872b31b4202845f07290bd611a82f508ae18fe3c087631d8e1d6217ac23508ae0bd416c871d0e521c7c5f9844285eb08d422b863f0eb61ca417a87648c7f16e438e8a110ea1115e22b85f9821e1db222bc10f05c61dbc08784570d4a179c65b872e88af2f9c3ae42e3821e1d4a16bc72d05ae1bf215dcb8f018600847354235846a1cf2041c0831be909b650d8e82846b18fc2ef877f0c7e178c31f826d0ec208d447285270eed08d6518823505761daa168c2490e110aee22a83db05c63744168854108aa0f6c13182bb187e1bd46f9874e85770f6c15d870e85a310341c08cfa85770aec16886f085c7115428d83e70f8a388c22b82e3051d08d63b5845516fa15cc35682350bf21dfa11acd6108aa0b9422b89351ba208d444f848711cd17e62fc83811d3a1c3a356c2cb134a1b72136c73d0c7e177c31f877f146209b433ec6ad0cfa1d82356c5270ea623943c6426d8efe178c3bb826d08aa0f6c37882d10a4e1ab2136c26d0efd075616881d484db1d5c2d587250ec209b42cb8be70802320233ec46917ce1a945f8867d0ed51dee2f1877a9463178c3bb46018c020ec43518c64943f37041e64a1b815a047239fc5090e7d18fe3be87610e7a09bc31f4389862e0e2250cc257182e3a9c6dc8da7173a28aa17ac40508ba28645eb42bb85ea0aea50cc5e91cf928462c984428c7f16942c884010c7e38e2506c8af14ed282e2d183188ac71a8c2b1481580d214f41298cca8f7b20543f381210f7926ee12f8a0091e70b9c174827303020a6a465c8cb147922ee47989bb02422a0242bcc430b8e20f641e8856857739bc5bd82ba9143228454480eb162922865788b1504a22a2241ec83d1176048c450422584460894553419b833608ea502c9d3182906ce4a481b3153206bc566437b8b621394276837b1c0927ce4368873130106ce0db81b290cb001c18e886493cf296c3bb400b8f7e002c20844c5898e131401649e586c62a8a4f1c4e509da159a4efc3cb19060f324eec35906aa2daa4b5c0e301d225aa4e9c4e709de159a098c94f141604c4534487b806a21ea259c51909652726197832d0056363a02bc0e31391012604b804900ad272607789c881bf03ac06f89f28093324402449c59512048c4e049b78a7a217a4d6c0971a3518e6077863881c303844e941e183c226b2455c3731d891ed602380c711551b7667282d10db91cfe2c88c888de71eac37982d70e4d1b863da86e105b61cfa4dac1c3007d26c60838b9503023aba4cbc92d027a275a4b8c54f1361232e4cb8121119523064b889d4889f113c4954633918226340908a2c84a309440428632835306dc0d781a9151d246675f89189363156427c49af942204cc59f49ad833608fa4cfc25f05d5096e12c825b0059097e12e825f0059264e29a8e1f0795263e15f815892ff1444738468d86720fa22dccbf30b721a545b9868c92fb1cec17a870c92bb00247484925877e0eec49243d392ba24dc50a813112bd08b6131822d07a525be01384d090cf) (ReplayFast.packedGroup 6 0x35cc3ab821d08c6222c1e48af083f338dc68f8935032a07e428e812c811717042f540878eae118c3bf40018002175400e8033010e0ab428281530116095413fc6a707d627f4664830684ab24d414f85a481931f141d783790859022e2458ce3151224d46e881971a0e09fc25c8d2d0f8a183a043c00102aa054c01a85d50b5a141400e848b19c600cc2e082bf02ee246471b82e5014207a4104862f08460ab418381b1043a021c49382830e55021e15680dd07c2141420a812f0eee03241ec87568003175400e8001055a122c67189350e4a1ddc264825480030ab42ea85c1006a141400e848b087a10ec67185eb02b2366404588eb041218bc17088e1034a108c050800105061c92000c12f02b2369c1c58d9903d200cc2828415010e000410e80dd09fa0d24064400181ba1d046b98001077237d22f5c0cf084e108447c8e368bab00cc2f245c39d56280a2d2ca2d13aa0a9452544fd939e29841518a4488ef0eec1df895486cb2494493425586ca0954140890a86a7275c52682a5145d065e0cb819500460024027408f90e627cc071896480b313f431f8b6706a62d22018c599080a01fc0ae86170c32186c2ff85f10b4a023c02c803108ed16fe456812112e501f6448807d0cf911de2ea847715aa25622d2c35706aa17545b8896711e9168e24282830e610f761ee84fd86aa196223bc88911fa048448f440588ee1eec335439f83460684004802300dd021e0448087116103262f68d3f0be2182430c80c902ba271a07ec9fd01f90abe30b861b0c12194c064839f07ba27fa13dc089010a295202bc0ed00ad04762d289ca803b00cc28285eb003a179423c85c70b8616fc13d80cf055e054c01a8d1b023a008c04a8d1f1cb61a9c0c98de314f90f3631386ec855f17ac6e8801c84f700cc2f285bf0b8611e428285eb003a12046d38159085e0bb41988de30efe279c33b41c38eb61dec1eb874e819700d4309401d8bd600cc28284810bca11e423e85ad0b8e170c2df827b0cfe2e3c065815302a2042c5f482af0b46077472d8b9114fa070c6f1801c855f00cc2f288570a0a0abc1888a7d079a31cc1318569187e101423184fc855f347c15744fd91361d5213dc0330bca171c23e8479090217ac282827b062210bc5c7885702a6054427e882684f700cc2f285bf0b86171c2d6847d0902141433f80cf171e215c0a981510456209c13d868f02fa10a427ec3cd0efe1dac23184fc8d1f08ac157cdd7055d19fe01985e50b7e170c2e38479090217ac6b08505085e378c15745eb806617aa335c66b149119f648e8547125d19ee42682148cd7039c07589808bab223c2ea89288cb30d3c1ab8b508aab17c46fa86510aaa36941df89528c7f0d441ac8b4c8c4f220c091889088bf117c52b4613845630bc067811c8c1f1c7439484630e4117e63a088268bd711642f245d5824224122e9c5d312f603a452b45d381da03944d440cb8196227445b440b95ee102c4ff45a98cf625e22d2c9690242229a2a5c9f9054a2ad2065c9a70196152a171c2e30de9165e0be85a288bf26a409088d888170a9455b40cb8242235a019c5e10a0a00cc16680cb0e490b3629c8db316fe0e040aa847d079d032e2ef85050b4200cc68082e7059a032c70585391b66117c22d42bb938a2cca019c7250bbe00ca096c5c9113e15d401a82c9023900ce01982cb05ce043c3b587571c4a17a434e8ccf0ef900ce0198b8f025a1024705428993ce29aa096c033025a14142d081530bba13bc1648df917ba15d42708b8f055a11e453e8bcb10c612ac4f382890576102616c877c85772aec1508afa825b00cc0a98b8f0a0a033c2cb812d1d0a1692096c2cd006605445c7859708f211f43be8cb70d3a185415d8045017604b215dc2ad0a0a10540978079017625ec4d489a708ee0d5432c42af8992279c25440338b2e14142d0803306020b9c16680cb02aa0abc01a82bb08f2382a15dc5a1086210dc20542af8b42032c16682e7113e20f423c847d086210dc05d83ff0ed61df44bd88ff113226a44d384d506aa0aba065c0c30182338c06540338b2e14146fc85a1057605642d48e6b1d6e00cc54980250f4a102423c83b50a06360408145a585ce047401a889e8b2f1c9428285970b4234042d245978e4a165c18085a58bbe0b9c1668d650902382a1a6c07b0699165e2ef85a50a0a05142d084870902043c2ee84ed09c237e4204842f0862107c3f78bb907fe051c02d85970ed61c4440287048b4b177c15685051bf20b341738481090e16945c78e0a8b4b10bc3f78a0315720a9457c45a383ba147445c898309f108ce04a82330759152e53f85c714a914c629b8de48a0b115c0c044fd85e61cda234c9e709922c5a22bc5df00a910165d88768872b0b3438d82d50e4d0b5e1ca82d6866b10143c042f98e461da437786130e950b8e17c86d8830308d402a8181021e178c3bf867d05c50c564f3810285c71d7c3b48ec70ea906f60de8ec8851f2684525812111a109261708481029226942ba8e5a830308d402a8505021e0b7c6fb81810efe0b8c2f181751a0e115c298833504920a3a171c481029220e2147c23500aa0b7c6fb87b70036178c131827102ea341c6e8810f0ad20c543ce88090b8611f403f828f1792347c27784f705c60f2a147c0db004e00a4298833507720bb40aa8e6f079a))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc23e856682f311f424080010a0a25fc1c585410bc636dc23c8d61085e01dc5e5807d00b235cc1f08159055a200c2cc81790816306c1f241798002178c1568033025e05e4204860e82f3166403b8d2906a505962a58af4819316cc6e48d4b02f5023e45f898b0242289a045c5b31cc101f628889e3076501de436808e800b01dc53a85ed07be17fc1b28c41125a29e451e82230cd900062828001006636dc12a8b7f1712043c2728d61000a01f417385c10116121c0a2842f0622218c6f1822c811700042828255021e00cc6b0800500fa0b942068b7f1886022c21d843d0906140c0b280c902aa09b43ab8365077622ba0b2c0010a0a095408780331ac2001403e82e5171213b427b8a2b02ca05545c68c4902d208f43a04165800a00042828255021e00cc6b0807d05ca2e2451583b516fe0b9c6db808b0906140c0e1840d1c56170427684e51076040c0b285471892332c4be416598d20a7c7508306811700042828255021e00cc6b0800500fa0b9c2e082e5171213b427b8db7091607ec4f280cd02a2054c5c68c4909661d041208687062901f65c484e5113e121c0a28e9b0bc90016000850504aa35845c484f11b6e36ec6e8837b171a009401180051706134c14440058066141400082551b6e36ec4d6848b0bca2e24278837b0042008c15a8b8d02ca1034715809500ea00946e881e91b4e35840878b7f0882105409782090b8212cc26981b304da022c0a9830701ba0874002807d0792231a03ec0dd036634a2002c0dd14da00140bc85ed049a12142ff807c811714140008255081a043c5c484ed09e236dc6dd8da7135a122c1bd8025006617942e08023171a38ac6e884b309a6082404a8d611996022a136c407084634c42164255800200cc22a85e4841f174c52b8a4110b229720fdc48b03632f4c217417987c229b40d885f30bde19a430f817914460d94238401d83f6083c27c40018002359400e425393da1dda125c3b11bfa228c2fa42498ada15cc218412d82921e2464c401d803a04b400080330bca24d42828487049234b40a2842e8493007409680010066179449a8487099224d4116c9e7040d08ae5b189b908262d2a103c9c316de104c5aa41ff93ba0d5c5b7419b8066141420a812f010e2da44e08b6d142a028c1aa8688825b000401985e5090e14140a2842f03fe0cdc00e814902be04b4124881504561d040d182ad03d904b600080330bca121c2828145085e07fc19b8339003a12240a38ad7025a388c19385c1142e1fd40a482cb02c2057c172810705860b0408580130336216c4c2817283371414217851503360ab4581820715be18dc5a284bd0b35081e10382a313d1081e17c88c505c507fe01981f58ed61dfc1c98756825b14140008487028a10bc019801d0912057c0b08149028e188c0968339066e346c01a84a31d823a1c62c81770bca0ab42e08e5b08fe1d041fb81ed95fe28241528abe825b10bc1078c591a3605dc76085e50b82396c3a28bcb10c60cf428a8dfd005631dc045c741055a1c944f382a6810f021c3b54069868e0d2c5a740019ac2022c0008483003a141444f80690a0a0004241808b003a227c4d683e70daa0e646f6803317c604b417e853e825b0004045801d113e37b40ee8107135a0e9c019812d0bc9022e6b0800109061414019808b1006054c15f842f05ca07b41e189aa83db1414000848301160afc0a9842f06ba1d1419e408b8002120c282801d0066022c17282e700d2312462187410ed61dfc2318757032f09b40218e9c80d31d144d68e3707ce0fcc034408b80660b04045801d0a0a065c6218be90586093c000848300660bac2e2876b0efe118c3ab83ed1ca20fc40f683c7085d07b617585c50b822fa41608107049e00cc28280cd02a210a422781ed10b608b44c288de83db31241da8bdb04460b8c38088250e09065e1608001006637b4045ce5b0bc901a60678e588003007401985050916338c21d843d0002227c621808b0bca01a417080c904a60c1a064c033113e17941708c4904a61d02034c5e50b82093c172826305821dac04380691231022e00e8505091600046718c43087a10ec045889f057e055404f802d034a0b940f483b5006604bc3b587250efe0c1c05d8463043a092c483408b8a0a00742458001087a10ec01982ad19c631241da828f0a06310c3b587770efe151c23181030eae018c1fb82a10c6500362118c368003141400e848b19c600cc000848b087610f404a898514023b0468d81f5040e07fc2f289a5126a15b42b9857502e60034096837d02a62a6c69684b8801b10ec00780cf1b160322000c2ad001a05541f0815300021754282801d0066022c49a8197134a12e413f848b19c60f8406e812f053e3b442cc857b14d60d5c69441978a0a122c67185c3126a037420a812f0c22065c62e8a6b1312057430b86190c1217c4612835703d9022e00681550a0a00742458ce30baa16b401985c102ee246404541f988ee1f4a045c77f0ed61c943ab84631d25003600e85050916338c00080350baa10f421d8033025e022c49a81f9001e00340678d8b12361dac06e88a311d6069412a41f9926a38dc0fc86a70c223174144408b803a14142458ce30002175421e843b006604bc045815901ba36646d388eb04120b840d2876b0e4a09546ff87410a8509566cc81e90efe) (ReplayFast.packedGroup 6 0x22e41088983179a064a074cd41102503862db85470c75037e08f85470c76025409989f081bb0e0c45a81371262048444640d78446113a065c22b0a8e081a064c35706aa224a02bc05701be038452440958b7e2762031c06301ca03b44df4063950e03a44c3403d919a26640908a3e80730bf40f18c14806700e40b24031934e235c0908a54802b1b8c0cc86da800b0ab40008505002a121c0a28d65085e00c40028d55021e0c442f182e7072a239a002c505000a00542438145000210bc2ad8551006600f4031810702160b045f482c301160c5c00985e30ab60bac12b81fd0cf5018e2f182e6807b00c400a81450a0a0014243842f049200042ad85510b9200f41ca86f317d2383c096403d8a0a00040028015090e051401880331aca10bc2b285510336397c19b821b11cd00ce0028015090e05146b280310002051c04c85651a36311c0cd40318902005600a8001000a159428280310ac6178c245843b087a267a018c015000200142b28505091610ec21e89ba802b0004002855b0ac215942a88505082a00542f18479007a2e3c0a8840500f200c42d8810f089a04341ca82e709f2117c01b84a902de018c72940318a0a00f406680cf08f200042f18015000a156c2b085650aa200c412782e7133e0bac0fe81f302160b045f48257176e19ec757801306fa0c4c18b836c806300f40a98151171e14140678001002a00142b285510066209c01887dd079e16343a0403d88f2141421780010bc60054002855b0ac215942a884151ac20374082803d006e12a404a81b9021e36dc1ca831108be016426f84390826196c0f885f2807b093c173899f05d6263c5f4833704ae00f204ac4791ac2041406e8505085e00042f18015000a15842b28033082a04bc01b84a9006206e419b825f04b61bcc5cd845f06b210e4249865703e201e43048155184a00e44fc40638372167200ac001000a156c2a88505012a346c23c845300c61334064801480c7001404a8d1b0a0a00cc0008a0104ba35842298479085e0414016833703e9005604a80148073083415182a113b500561198e04800b00042f180050002141400a8b7f1712043c084839505ce00e42b18d65028a121c2178bcb11cd00e617384f11aaa37441bd89ad1cee009401189e31706133a00ac0050002141400a80391aca051c0a2806305d60b9c1618513042a121c244815f02c210bc5d68add0335021e51288f113e9018e01c81451aca005400280010a0a018c2438489085e066c72f83371a1e239a031c3950de6077473f4039802a001400080330a0a3584621889f049e0bac17382c30a2608540838be9010e0fbc757848b00c605fc21e843b005900560008015028a051c6dd8c470912359424380050335005600280010a8200cc282812f002a16cc01c82eb10060b0c0f48be901960fbc3cd848b1b4e258a065c2ad010e228201cc505000a00cc00080cb002a00e404382ba8073041c2d9853500720fbc5f4851303ba37242458ad31d5e287421d8183099d032e0618ce30042346c1fa848a802b001400080330a0a04bc1ca82e710f638dc00a80cf055a0b9c1ca8af901ba150452c8b3304a2021c0f480388143270409388f680fb02141e4400580fa1154282803300fa358408782e7014200140008535074a101c24081eb1da605542fc40a180fa1154282803300fa35840978001000a043c084839501420b9c23c82ad090200dc3bf87570a5e032c41385f90d2614c4667874d0e7a1bc4746869a819715a422f812f02a610bc5e584df06a2104c3d6897a81430b9c22685b10a82374468d8dbb1a7207a46dc80211ada030c0658479080a0282065c3070e822bd2050c3070efe20845288251159d00de2c78897006d01f600280010bc6116a002c001006614140028151188e178c6db80870efe1c943b584470ef900c6043883c800b0004002855f006221942a685110a0a01f42e382eb05ce2edc5fc84791b2210ba03ec0050062120423c8d610a0a10bc41e80010abe36dc2888033055a041404380631cba131469640378b522902018c001000a153428880330a0a0e741d485e31b6e11e46b08031019e05442668e370bea022c03e808710a900c623c85051b6e00042f1839d000a15342888249019200c405082e717d200da050c505000200142a68479049236dc21780c9006218446b084810bc60e742af851100661054097807d014103262d9857701950286156810506c200d4288838b009a03245d68e370e8a2ea4050801503b20cf41dc827b00ee0abc183877f10420574528403187520094011864100620eb203ec39501921bca018c18f0b2a133a002c481000a00044bf85110a8200cc28285e307ea11e475e8d6113a614dc018807d02ee10bc53e815302f62e7406b4031871604bc1d48d7300b20ab45ce83e1006105de4bf8bca8063294c20284af0be2186432883e502ba168a002c48102f22e3c000897f07161504097815102a60fd423c82ad02ee01f45e58599080a00c4002828482f70b242fc41778002178c75e84e909d614140bc82ad08f20fd46db815302a22e3c066897f07160ea40bd82eb041205dc0268e43039e167c016842906d905ee23c80010bc601641568599080a0f8400085410066141420a812f02f6083c24c882c82f71bcc0f48087003e2e9c32a83e515d905e6000851102f2)) (q (ReplayFast.packedGroup 6 0x59e2a3856882bb1acc2b44125907a2e4c1e64065824a01920a5c2d10dd104965d0880880cb116c0328125000205d42f285a11c8a0b347178a0710c5049622d810d821e08d2032c45b00ca1794722843706c20432090cdb31d3d04364b78bd0817f04ec0a180be81d71d1c1eb874281c71b341eb86d0817f05e449040ab9b4e05ec405406588b6014403280ab0896113431a895d17fe02fc26487a51b8207046278d1b13be1b844138c67101605bc607823a817f001c5ff80770c6a05d42f285b10bb61764182858b1b9a02fc10e82750ffe3a2401d807901c60a5401b81c7040212742b4832309a606d40f483451a7d038e003883d02ea33d41438dc70676327c370880b09be117c018841311861b0a055c06500a20ba462784c880cb001c02885e508b616c41738395089a2ffc363880b0076297c08a883d09be117c03288270826050409d896480cb001c2ec88871b9a126c2cf405188b6014413880650f7e33d44694065800e09c40ba85e5089a02ac46985d719ea1324032808a80a3179422d8051180a1134071883d01d214e41e787a518f903a63638bff00e61d5c405846b05ea1d8a071c7a51a3501462f2845b05d607742d8844d022613243d2885d0a3201442eb853b015612847008214817f001c2d88dcd0c6a045401d8a1e811f137c22f808f0356392a055c00708962402044c6c905b21af2032c49d053501861f3824a809b0f540ff401f836a007a017c4eb02d9007e15488ec800f007c2438006803f001c07c802e800f0134241801f000e0c741cd804d091e204c0f7808900c20d7c19e82ab1b4e0a440744061803e21f4278887f000e21c41a784e909c621ac1e5830f077602ac2a085e10ace0f8c3bf86510c9e12d432485ff1062059c62f806508da087403087cc8157007c43883bb10fe001c18e839b091a1ddc25e831f0f2d0226003801f10e20d3c0f7848d109e13241b5883f0a8217846d086410efe21240d2887d01d61eb42378c2a809b01342f0877f003e13c42c2808907de114443e86d50f25022600f848a809b007c6a1402f803e001c43b84130fc9007e23e84790902007c0be8007063a161c24684e3092200bc2f185c7099235f44048d610f3a009c01f8296805f11640be8dd0803f120400f8d83017d007e05f8089003e04842c3815d005e1ff40a587fd0b0e15c40e48818805f123c2c285790862210c1558343024a12fc24880a7002600bc07180ab038613a424684e30ace1e743d7804d032a2f1c13e8aa90c7235e4301810c809b161c026829705ad05762c3848d092219d43ce814b852e3582090c5850af210c407180ab038613cc24684e30922123c54182190faa35dc5dd81ad0bda17fc053884300260aac0178343097e35e40868e53024902fe00f80891af901364328007063a12343d881b910a612f43c1401f9a7613340d98089038613cc2c3848d09c61244055804d0faa339c5c98a01053a0e2c0f480bf0fb62eec0d781ad003e1954090854107ca20bc0d3882282431ccc09040bf8b0e12342488ce7053a0ab2026c5850af2022421880ab0366070c003831d09d213c42c3857f091a12442b8814b009a0a643d080bf03260a7c01583190be20f2c6a48d6f0c32057400281231a121fb205fc5870532138c27485670fb61ccc0908852809b02240a581b30b0e00d405f829d039e138c27485670af217942ee818308b60e2c026817f1b360554602811882ff16142bc84310156070c0038491091e0aac1a1817f1a4e10cc6b784130aa9060e22981d8817f13cc43c80be829716142bc84310b0e123c6e084bf19d60a646a587db0e3d048640b81230fd102fe6b68ba8811302246c180be821b21d44408d9d0f9d02fe2c2857908620224247884305560d0c0c14089811221942bc848f08b61104086818f017e2fd41558bff19aa0cf40148bd0817f15e427480bf05d204846a289fb0bba33b205fc5850af210c40d981c309d213cc271848f05d20b9c10a8187051604846a7814b0ace06b42f285cb03320d0c1dc819b015617b42fb87bd08ea02ac24680bf026a30ac52d87fa833316142bc8431030712fc3b0414b89d213c4246848f1b82133c1e5802518cd04862c285790862001c18e848f05560d0c6a484bf091e0aac1a1814b0241022669d8ec1099a07c4044857909d213c42c28587091a138c248848f0ae210c401a88a9033207cc1c581f50ace18346e088f9079634242c28579086206cc0e1848f05560d0c0c141f58af213a42c386070bba17920f9c1f10b0e116c0c7860c83e315e42748585091a138c266843103b2114c0f885670bc236846ab80250c220b74221811883e316142bc84cd086213a42f285dd19520afc11a41d999de346a0dcc007103e125442941ad83b206e40d6882883b3212c0d58832839f001c18e84e30922071401f408983de203c0448800835f207c0d3882a8333066440d81af1039038e1db80e28387001c1a7835110dd06ce3e388408337001c18e8d48824b04944084199903620d20c7c491091e044c3ca4121800e0c7429481210f81038e40880e30fd5060e0c1855510dd060e003801f0cba104c3f38ad10fbd04963dc812510a105fe00383a310dd05ee05687fe82f323ec093888482ef32ec14d416f8aae1afa0b2c5830166278209bc59f0d2d04b6498854713e1047e35986c481db) (q (ReplayFast.packedGroup 6 0x76003868d0a6a14441bb85b309f21b1c0f281e7020e004a007c00108a61dfc3be876b191a1d82000c001008e116c1888e45021a011c22d85e100020c44226844b1d9a003c00e8635064e009401483671a36319c5e8807900ee00b405b82e7072a35ac41e84a9006e117c471811c805b0ba437080f700621b1200ec0070002011c22d844d089601941888e450bc23b3400780510b5e2ffc03f82ad005a0bac02280331726007429d8a530d8e0f8403b820b005e1d5c3bb8e5302fe11ac441403380661b1a022c5af00e6319c29d885f008900ce3c78757108e1dda016c45b062239145ff82ad020a0444089844d1d9a301468f80730026068c04f81dd193215f42ee84e1172a27240c48321005a01d40458b93011e0224019408f80e62ffc15681050222202c06480e90c4d022e04786c680ff001c1888ecd001e39145ff807702260c743c882711926175c6e880ab011613ec29084a7053633bc718806d17b201fc3638caf11ba082c017878f01ba1de40d4835916b6037c615859b0d360dc466840ab980a01cc047826302ba1dda032c5db00ca3034252859e801f001c6c180e1001e20243c88113004217642eb806d1926132c5ec86c704a6237204fc09f015600ca04fc0bf1015019600385af0bb228e2023c77d08b6030404f877f0bca019402340c188b6043c04fc09f0d8d02de31a8e27065900c66e88635064e0094015836704d200c204fc00708b6179400083110c1616c4097844d0182027c31a8327065a00940148d1b18ce2f4407b8db91c4e0c2c173808e813f001c00085e50182116c22683110c1616c42a0812f022202dc28981dd1b7213e4039854d0aa20f8404f8663004a008c010832f064e16f40088d6d033a03262cc840503d2345c01788dd04160d645d3409f800e179400080b703ba116c22685b10a2613e42a883110c1604bc6dc807307c215340f48111022603042a081df013e085416082dd0036272434281890f2a0c8401680db01be0ac42cc80c90efe11bc3ab40c987c222ec0648ba71195037e01788dd04160d640db8ba6816f116c188860b016d030622d83110c1604bc0708d61101200a419785bd016d023e0478826808b0094197400f8182030c007804481bb037c06e40e18c6a2024022c029064d000602285e10001031e1ac8156808b011422d810f018e01943be40c7808a000422d810f0efe1df4023c0070b62333c34a8b731716011c71e87570a5e2f7c1768a190de20b4c39e404790422fea022c001008a116c3be82cb05aa1dfc02386e10b221cd4184853109ba1c0a023c113089a001c08882d9017e1c9428981dd178214cc64940458d8e1df43bf8ccf0d3a185434a8b730e9a164428480c7025204ac0bf8045008e22cc37882dd071e1cf2063cde717f502de05b80bf8b261df205bc77f0eae1d343be846f0a5e1cfa055c6af05b61b2204ac6e905b61d8a03ec7930485019616a873c807b33d463c40018eee00046c1845b007a043c11a84370bc900f63be8001016e00f46b0402f805e385c09c8135122500f6363803d00c7306434a8b8b05721cf201ec45b024a324c2c8874d0de216d416d850c805f284c54240018eee019422d803d021e0004003845b046a101c0ba85e5086e168432280cf02a6177429284e109561e1c52d806300fa12a41658425005e091c2a486810bce15143be407d94b608d42f28df908b60b34292812f008a37445c98d1b03d233bc3be816d0a8a294c3c3869b0d2a1a743338b8b0c2a1524095873d0cde01f2047c0bf107900f6003845b0b62179401e8407086e1684722808f02ea0e143c880af17a218d408a8029007604842ed83cf0679023e22d80650bca00f421b808f17da2f44010861d1a360384363818302cd023e156840508b601942f2803d086e10540bc82e7072a05ec5e884a9006e0084047403d80ca00f4055817502e22ffc363812d018e025452d8c4f095612c427084e702f9025604a863a818f17940ba80e1012a296c62784ab0962031c2738a70812b02540a08133151904b65c9812c82fb2e744e84171800e019422d803d015605d42f285b10bb22ffc4ae86351b9a004c01d86c70416296c62780f785d21b8440540ab85ce0ab41ca80f717fe257436380ab101600c4118803281ef2ffc36380ab10163514018403d800e116c03285e5007a05d4138812502fa324c225844d17fe1e442eb86c701ee38c44748263053625b40b889d081ef001c2f280c71cce078c53880f6818f27b43a68761018e229209bcb9d13a229c2092c00704e205d42f285b10bb2112c2c5403d88b601942f28059055a10145ff817902fa1b1c01e82eb0de6301440589fb006100f62f286c7089a16c401e8137180a04944fd841f06fe03a201ec1e90bca0ab403f80e102ce060c10e853b1986217c2b684c314b634fc01e418381760bdc3804137800e07742d882c103fa08144d18e431cce19ec2eb813682ff02ec392417d822611342258da71726374468d81dd004a008c1bf899d0682068418d87951a3e09dc3124179800e116c226844b0bca16c42ed85d9058a200c17f858b0b3e2f343798dd104c600c20b3c8830276242a096cda702f6082c46e812d0a8e252c4d740318062059c254416f85aa1cea047c0310a8e15a46a2822f011d0386070838282db0b5439b873904521cd2047c079011d) (ReplayFast.packedGroup 6 0x177c4ce80ed009a02d44a380e7163d04061dc833d012d03b6578895f1686088c387404d800a121c24085e11be208e42ef8d6501b21344049804c81b7232444a8776809b01344ab80e7167901362ef82eb03d2178402680db01ce24e44b081b50a8e2e9a073c00501c3050c36340db968a360456f40d9800a2c544a08acb01b2200c4ce8aff0286088c35c40d995f202d637980890729024e07780e71379023e4ad890708262542045c005031d01f65a1813f1299008e01180e080ef0464283803b016901466b0845b121e0f4c02886b10d6e1aec35a840309a901460e88051024624ac5168221147501464ca898d0442241a025c04b02ce052404484810c4212246f8809303ba35fc2d980191b760c340288dfd00ee38fc06c407782ce02240498d690292058c080804b061a36ec2d9801903ba35fc0e580f90f7e120402884891bfa044421785230a3e022c076807d126a2ccc58a89c105020cd435e85cd0e4101460498b9d032d012e0b381490112120431084890126058c08080db039603e43df8df11b76147c1c58d6903ba35fc2d98019006a07a460280770bb6176400d808f00a2012c07684a104920cfc0bc81a9034a2bc20d4c91712660a944a141a580f601645548651069a06941ee83bd077e2b0a0d2cac702f31b1c3ab84650ed5059e0448c93006a36ec64c858904f2001462d811681b3036462d411381f21efa076c23902f10366089879508961032044c1dd1cfe02240b385e4811322e40d285d9117206940b28983060202243ec8c7b17a202b406c87bf004e2e2461080ec811322e40d281650602260c3108c05011212242ae8df1079e069e19e8133812e1d5a044c8b902ce06940ee8e7f02ca084465c830105da301400d82170b66069c03c810d0f0a0f4c044813314f6071c23d413383a20412044c089030e11ec09941a782ca06620d2c6611931068e6f882eb0de6239c5f5832680e3169c135868a806701c429a803281af066406b83b4833b2b045708221129d052e2d581d681ef052c3af40c5818a03da0cdc2f3106d066628d889e816f1f8c05b40478b5e011a044c0050111059e2d98596813f13d40b34049813e012202ec03b00b9021e04381ec832f3a84648823e832b147c2d785e11c5a065402a8044832b059471141938aee1604218418f9ada058a0c4cb2113f204fc4a2418391d209a20bfc7d11631004e207801280ef14e403b417d80a20b1a0bccc210325022e1bb808a8143028459941718a36113c0a18c4282df13bc2ed8bc8815f0244057416d82ca0f6a0b4c21d0619059e27784e7012200ca0b2c47d090211e40864061900e01820aec5410bbe01543ab4135826a248a0abc355185502ce05986310229025e0fc8b5e80a7025c029413393ce29ea096c3e70c01015602a8776801f05d413a800e80ab1df402a826f025a1c3c16a82ef056e190c34f8c18825b37e422b40558e7a14e413280548257076c2b785371a12144c12b8ea102d2084a094c3e70219020e1c68082824b00ec4054047994633842d08046824302b40a28ca2823b04744a18b0f077a2c2a08ec11d127a0eec49f411d877e27aa07bc0f7160d044629e8bca821b000424541059ac61c62016c3a1072e00b207bc41b08322c2a070c1bf1bd500c628980308003038400084550ed5038600085df01c2000422c874c81c300042f180e101ee000408284550efe1ddc293869908c61d5c70685e90d562f8417681970e81041607b86f10eee075439e40f78002038400282df1bee38342f486ab0e1e173c3bf40e18002177c07085e30001038600080e108aa11643a7874908b21b043a584670a4e33142f486ab0d15038600084550efe1dac1b980e10d8d03a640487be81c3119c5ba85e90d561742000c47d0001037e01d8a9281bb02446334007800e0592006c007001903260038a188183001c2b54049800e012205fc00712e102de0038e888163001c48040af800e08da025c007009502ae00383868153001c4f0409f800e127a02ec00700b902560038552811f001c1d54019800e0062045c0070f9101fe003864480f3001c0544077800e2fe2039c007181101960038e6480c7001c6dc4051800e3042023c007015d01160038a5e806f001c0584033800e3152018c007176d00b600384f8801f001c2c54001801e0004229876a801f1df40078033005a08d42f08df900621a545c5870f1d661cf2019c007001e00b4002830102ea09c422b85a11b6628a432282cb07fe333c34a865f08920dd43ab402d8d8e1df4007802d000100c660c816f199d00b601685e100c61dda016c02d0bc200cc23280308067178426b862b0eee001c6d587570e1e14e417b8bf90ce61bc2018c5911d3233142f4869d192a32dc2da87230ee216f4377402d805a178470985e90d3a16442da8776805b00b42308760805b17840188751000e04bc29c8e2d17f200b404a86fb1cf216ea018c007025e11143ab85e90a7238b434e8bf907a200b600385af14be0ddc4bb85170d460eca007c00f0ef900762338e6d08ce302a007c00108a6003c3b5401582ea06142ca400f8efe003c26d8756801f0004229876b001e1dfc000802d0d4a179c35486791cd217941f48331003a1b1c0028dff0a5612dc25d897f048e325400a8a650ee500563708c6d002900b673485e5003a1b1c6ff874117f5)))) (q (q (ReplayFast.packedGroup 6 0x17842ef80550a0e006c00c80051926178401e82c30a7609140de8030807b006400d85e10016177c02a802309120aa40b280970fde021a011c15d0ea900660b286211be2006c24481650b5e008c28380190c8e36cc09680370ed5008e03681a68017008c005808502ea011c00d8c93090e12240b285df047200f465680d300a203e4199403d8aba18846f8823900da0cf465681a1085e047401e80810e290216005812100160ab4011801b090e12240b285af1aca021428380191b6604b43108df1064e2c0a042c6211be201b419e842f010204743a8406d9b660dfa01ec33d085e020408e85fd0d9d008e002801b0016051c2f0803d02c2324c13881830062042c0a2804b0586008a018c53b17b1008e0b086110bc2060c2ef8055090e12240b2803100da10bc0118caf00b501b63f7805a806317840b0818302be177c02a848709120594036803119ea021404483410b4230ba044c48902ca025a042c15d0e2d00c602a812f053600c45d6842f004500c658b89f512822c444688031159501b6036829b030a13240828b1680db0a2c6578172807b03e40054023810204740ae878a8017002c6b0803d00460594036812f121a02b40688bff00421bfc14740839b662ffa036c00b010500f6011806d00160594002803b00d60ca4010803c80db078c29d8dab0046002c0364081818a2c1c4fb841713dd01b62f081650bbe35840368079802e1dda036c10d16060244016c5af005a0d8c3fc832700aa1882020c04116f2318c268404186d60da4086403d81860a3a011c2ad001700f4363801b001600f413885e102ca010401d80230536029c08b86471b62319a011c03b192638c46778c7d00da078c29d823d0c8e3084011819e8083002c01e8271003605940e98c7b02ed002e2f0801b007a01440b28c9300f213bc27b82c31cc6010468c80a7001633bc308889e80f3324c2d78bc905160a4c03c828f008a1844486802117a101e6131811f1595014600d8c930bc2078c29d8dd9030a062c29d8a71033e274201ec01b1926178402881e30a7604dc0288c051b56177c00d8c9302ca00f42458291152a3714199403d80a2042c2ef801b0bc2041c02a8271192637b401e829b0216177c2f0810700aa05944048029004e3ac42688b8108d100f660285e102ca33bc67a828d007a0ff45c0831480a3042c2ef801b0bc2043c1388c9302ea0594028815900f2099403f8e97019a05bc6c18c5101020ccc0b98cef19ea2ed2040c28b030a11a203cc01b00a205640838c9302ca28840868ded01aa349407a828e80a305942f085df00aa037c2458151021601bc00d8c931b3216bc67780510b4201e4147405182ca17841318d8d159603dc58a89f5083a2c22025c2710c5900de2ef877d1abe1d3200dc1650602006c2ec86c706020bfc17685af006e0f4c024cbff197602b45e887f3033100de1948785033201e4086401b8bc20bfc1808e09006e006c0a78df1091205946b282bf0096188c02487570142025c609817880930c0417f812102ca188400d814f1be2121c24485d908620cec0994037860208e465685d90b5e05d401b401b8bb2006c1808175047232b42d78037806e0afc3df401b803e0c046b284870912176c0b285df009234ac2fa801b0345012617f8021060231f200dc5e10bbe065417f85db003e187418082ff057e012c0448da7135a34ac07e801b00a1000e1ae8002806735846214031836e020406387c2805f12242ac855f0aca1784018848304fa022c3df808d014a00cc363890d005e082c46e877f0ec218e42368085009100ce2d983c5012201cc019408d8bc200c42f184428117178401885e3088611f41f7848918f6037403dc3d30d8d012603d892c806317840248bc9090616cc05f803102a606c2018c5b3009215642b2854f04e22f2401880af07f2022c61940498092078c186808c800300045c4408d8062023415980e8811b012411c803100922f4424186c703c6027c00081d2809300c408383f901d207143d9403f844a24cc10f893a8063120c13885b30abe156401880fb01ea0a741f7809b01ea009c0ee81e50a5a00fa018c5590a9e120c13885b30f7e0a5c07880bd0092024c046803102d6026e0d880be806315642af854f004e2ff4018803f062210ba049c54f0abe159475e408d8ab2157c2b28027011210bc188803f00221b4a045c1bf03760a5a03ac09d188901666db804d88a6145c5cc8605081a0c9419f401f800a120402681631be208e46cb808b1bd2007c58a8d6502b600147208481090e2db41aa80ef11ee2bc40da808d12be1e9c2ff80a119362d0c11187c3027a048450a401f800a120424381630136023403a808b1bd2007c6b2809302420162049c00502c6023424081210d8e023e0a181411229020e00286c680b326cc5048b4115fe253459e896b15be028c09f841906aa06d4635401f800a01340b18df10472365c0458de9000a1204243809b011a08e46f88d650c42326c080801f134223440938af8803f001431080750126007c2a085e3016a2b645958b2f036a055a00fc0930bca24d43388c5d003e036c195808f00b205a44c8404d800a058c04d808d00ea37c411c8d97011637a424384810bbe359431080d90126013440180b501422b6446d8b2b128e2cbc0da83bf06aa020c6fa8c4b1649013600284810472) (q (ReplayFast.packedGroup 6 0x1fe263800e80fb158400740798ab6003a03bc559001d01c62a8800e80db153c007406b8a9a003a034c537001d019e29a800e80cb144c00740638a1e003a030c257001d017e1fa800e80b30fbc007405787f6003a02ac25d001d013612c800e803b159c007400b80021dfc002801d02ca003c005803b03d50076363804d00021d84236853d070216c40b2800f07de182c0f580631a5a019c6e9801d117a1d32026c381000216c402689b702ca003c228840d0a1e15cc0608ddc80a7051c03b403d828200f2028c45300b20182027c07d1411011e16e803f008d01260008180808f0434017c02f001d010e2a0800e80170fbc29a884500162aac035404187de043201fc149192500f609f8134806f000c184400980121df201ac009072900ce004820280630024199400f8012003a016c00905d100ae00482e6804f2d0459c84131365008e0928114803b33640298d2a803700d43088cef0821005e2038dce8027004c5be40098bc61ddc00d801700060014363872500121d8200dc0170036000c3bf816502ea05b416f88391a0e21a4378874d0ec222ac3b5810f1ba21ed436340178bc61ddc00181650036005c41c82ed0efe2f843528bf105be00043b581751a0e38343a640178002005a00dc0030efe178c0b2873d0eee0bcc11386a50c7a0af437883db1b6a1c9200bc017002b001400a401780061dfa00ac76b003a1b1a007c0030bc900263bf852708da10040384001801211f4241848916fe10340078015000236dc1e280ad09da13944d680b71976113c62180e10091005600a8db7001211f44d6848309122dfc206800f02a6360c62440158012120c244847d16fe1034007815302a203340878407015a373c00084ed09ee000c3a08005086a09041fc8ddf02da1792004cdb7080e16c400b800302ca2e240878b8d021200242f1801b087610f424381f705221dfc0028385002a109c0118da702aa227c62482e901922082011c4ed02b20c1c12d81e1099e278a00dc0090bc6005c0b28b8d021e2dfc086812102be006c6788cf5101223cc3168004802f005c09085fb0219005e203801702ca2df200bc017001300243bb4017802e0bb46db85e106120c34011810d08f22e245f78291193604ac6e88198804737c400dc481090e103472c4017802e120400b8b7f081a37c42438e58802f0024086843d002e37146ba81cd08f22e244f18776802f043423c810d0b620a4400b86c707a601140198c49003305044604017821a0a445c48043081a02cc14d8b9d010d002600484e502ca2e22004cdb7002e36ec004854100060594243848917122dfc124842f062231346f1886301f200a401585410032006c06587e080373b242f2816d003d006625e8206802f00246db841502ca2dfc206800f0522120c00b81650006110400c874f07ae1e6200cc503141e2da453f89b91b4e18a449b8472802f005c0b28b7f00121034007848305222e24276836f1b6e006408785b10036038c17d83d3008a066200dc5031372374405d817d0e4900662a080030bca059400c82f30e7900662808be10d52193400c80eb1ce6140a00ccbe10d4a18f40cd8db50596017c39240179b6e1d32007c42f0da60432004c541001e0594004400f82ca054c5c484ed194e0544090804309ca043c2068b7f019e15046db8407000a0e14213842b021a26b46c184ad001e3124264810305e625d2007cd83006e1e62004cdb716fe04842fd87f717a1000e00185e102ca177c004800f0eae0154363873d05e2006c3b58b7f0c8e1d844348d12801f000c2ef877d0bc21ddc27f80090f961dac2c88165001e1b1c39e850b05e21bc400b874d1aaa01943b08bff060a300a00bceb90d2a2e2c15c400f800a1df43bb84ff0f961dac5c6817504e602ac11a40098006177c3be85e10eee13fc2c88165002e1d5c00c86c700121dac22e83750b6a1d8434a8df90e1e052c39e400982ca000c2ef877d002e1d5c00c86c700123a1411a400980061cf400181650bbe1df400b875700321b1c181870f0bb20bb45c68009081a17843bb84ff0b5e1a0c392800f080e115a00cc46b08ca1d843b585a11d0a2e246db840705da1d341c2873d059e1c9200bc0030bbe1df42f087770b22059400b8db316fe0bb43b584030031006e00185df0efa178420185910eee00662da86950cbe2e2c39e826f1a99005e00185df0efa178402a86c702ca1d84230876b0c8e0bb426c873c8017122c2ae8d2a8007002c154801b0bc205942ef8019002e01540858023000a324c138802711de000c6fc839f010d000e2f0801902ca00c400d800b002e001464980190bbe05942f08107021601540118271004e23bc09782a90906037c048800300ae078c29d8c05008200f4404829309963ac401689491702279c5b089e700d22a2c6ae8af2807b060c260402780aa05440138da91a4a00a40108341009e00de621844f07822832013c00502ea0aa4066807f10121084628829b021a06146f684c90629005e0138019003617840b285df0d8e1ddc01b803d1d0a005c08680dd07a500f63ab87770efa13fc3b581790f9500de2f08777003600640b286471b661dac00b8129006d00c603c848a804f006c2f0816517a2020c5ff80270042319c6d58e8504ce06840bc870f007e067200cc12100360064002803101a6051c01e40318032) (ReplayFast.packedGroup 5 0x1c6c181588013001c0538013000e32ec03d4007800e003c0048cef0c22066400686c718f60062006c007001e002c0048cef0c22227c161803319ea09c40ba85b300921414085801502a2003408d842f0116122a006c505002e043421e800d10ce2ed4048809d00dd005e0a8850500be01645498069047a2ed421e842f0712025200ac505001e33bc308889f0066002c0ba87d7003635d400b80248013001c007800b02ea1efc0188033001200540cc801d0a0a00843eb801b002e01d4012c0d70e1d00860a882a311810076003801503321b1c00e803b006a006200ec0250d8d0056003800f00161efc01981751b3218446f6802100361b1c5e880148037141408381590916109c21080b080130b0c1478ec11b322e7404b805b0e1d001e0088049000e017c02c89ad0012227a003c0490e8a006c282848b087610f4003401b803e00b400d889e800f1d140498007008601a4033806b0e820c1c4818a67167a2d1459d8adf168626cc07281b70776315a003c09300ca007c00e800710ce1a4414d818d1aa100a6474826080130b2c004402582e2227a00cc0191885005e042804d0071004e0008cda80230464000c165000601240088013000600044ae80170a0e0c240124001801600440098001092e03e42838025057e012a012c0230d8d004e00080030092004c0088c6701ba0094010843f0219004e00180490d8e004c0b283d280272ffc00180488023000401780130052004419f808c8027021c01d8165081a004a017c087011a01640b28a4316fe34bc2454015802a00ba004c7570ed61dfc2dc8008802b005401e891102722732017c02f026100d65ff80ad0002045a007c00b03ba16cc16e80470136020c01b8045006a2e74007403785ba011c0418187006d011e16e805500c200d401bc0471b8a0a443df403583ba0b745e48003061900be325899680570afc017401f803e001401b4023809e023c4af813d1429005e24b80ad002d007e0118d65000a18d408c802b006a37c42438003003e014419386cb02fe2c7200fc02b0046001401a801f01e6000c36385070d960622011c02b000a1f8c3638035004605ec022880a8047008c0158165113d008e01a802b000a1b1c5c780a70045005601e813b02862422005c003002a1dfc050800b0ead02860508724802b00543bf40a1801200043b08be70d4a179c65b400f9d4a003a020c041001d027e502800e813b1a8400740398072003a04dce7f001d025e60a800e812b02fc007409384be003a048c993001d0236305800e8117025400740898172003a039c073001d021e0f5800e810b0fe400740839b96003a040cc17001d))) (q (ReplayFast.packedGroup 3 0xc2d986c71bd237c400781651c3a002c000862101a6308401889b5064e0174011400d801a03e4090800300221b1c11c800f02ca002c000817504e21efc610829b058606440318665013a1574011401181f2000c002814700721c3c138816505362e7402d400d81fe308c521809f0e1e059402d81bf1959002611c8cac8007000c0038487000e03e40038121003e05d40b2801100a606040a4815f02c210bc678862d005a02043a080271a5a0d6c0c6807f0111001e0018165000e029c00480490a0a0a44020848b00ae017c0368077002600340a8803b00de0e44217838900e5004e00281530056064c054400d8012) (q (ReplayFast.packedGroup 1 0x40a482bf0012044c0054001800212240064001829a01c4001809901f20004002803f028e09c43df802905360b0c5ce8244800301e403e80f90242) (ReplayFast.packedGroup 0 0x70006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20729 : (runProg 6 (evenMask 217) (s20729,get4 s20729 0) p20729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h60 h64 h77 h78 h91 h96 h106 h111 h112 h115 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4457 u32 32) u60 60) u96 96) u124 124)
  have u66 := (R (R (R (R Z4458 u32 32) u60 60) u96 96) u124 124)
  have u3 := (R (R (R (R Z4459 u32 32) u60 60) u96 96) u124 124)
  have u67 := (R (R (R (R Z4460 u32 32) u60 60) u96 96) u124 124)
  have u14 := (R (R (R (R (R Z4835 u32 32) u60 60) u78 78) u96 96) u124 124)
  have u27 := (R (R (R (R (R Z5440 u32 32) u60 60) u91 91) u96 96) u124 124)
  have u42 := (R (R (R (R (R Z5614 u32 32) u60 60) u96 96) u106 106) u124 124)
  have u51 := (R (R (R (R (R Z5644 u32 32) u60 60) u96 96) u115 115) u124 124)
  have u49 := (R u57 (R u53 (R u51 Z2518 51) 53) 57)
  have u59 := (R u57 (R u51 (R u27 Z3014 27) 51) 57)
  have good : Claims4 f s20729 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6302,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1115,Z7252,Z1115,Z1115⟩,(R u57 (R u42 Z2086 42) 57),Z3384⟩,⟨⟨(R u4 Z346 4),(R Z6702 u111 111),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,(R Z7476 u111 111),Z1300,Z1300⟩,(R u128 (R u112 Z2496 112) 128),Z3827⟩,⟨⟨(R u68 Z590 68),Z6894,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1595,Z7703,Z1595,Z1595⟩,(R u53 Z2756 53),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨Z895,Z7077,Z895,Z895⟩,(R u117 Z1911 117),(R u121 Z2940 121),(R (R Z5652 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6370,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,Z7405,Z1135,Z1135⟩,Z2219,Z3491⟩,⟨⟨Z387,(R Z6745 u111 111),Z387,Z387⟩,⟨(R u27 Z1346 27),Z7567,(R u27 Z1346 27),(R u27 Z1346 27)⟩,Z2601,Z3880⟩,⟨⟨(R u14 Z663 14),Z6936,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1741,(R Z7738 u111 111),Z1741,Z1741⟩,Z2805,(R (R Z5344 u32 32) u96 96)⟩,⟨⟨(R (R (R Z968 u67 67) u91 91) u115 115),(R Z7124 u46 46),(R (R (R Z968 u67 67) u91 91) u115 115),(R (R (R Z968 u67 67) u91 91) u115 115)⟩,Z1962,(R u121 Z3037 121),(R (R Z5860 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),Z6486,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1179,Z7434,Z1179,Z1179⟩,Z2295,Z3594⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R Z6814 u46 46),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R u77 Z1479 77),(R Z7602 u111 111),(R u77 Z1479 77),(R u77 Z1479 77)⟩,(R u51 Z2672 51),(R (R Z4979 u32 32) u96 96)⟩,⟨⟨Z724,(R Z6988 u46 46),Z724,Z724⟩,⟨(R (R Z1816 u67 67) u115 115),(R Z7787 u46 46),(R (R Z1816 u67 67) u115 115),(R (R Z1816 u67 67) u115 115)⟩,Z2859,(R (R Z5520 u32 32) u96 96)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7167 u46 46) u111 111),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1995,(R u128 Z3197 128),Z6030⟩⟩,⟨⟨⟨(R Z306 u3 3),(R Z6614 u46 46),(R Z306 u3 3),(R Z306 u3 3)⟩,⟨(R Z1229 u96 96),Z7454,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2414,Z3735⟩,⟨⟨(R u4 Z554 4),Z6850,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1535,(R Z7657 u111 111),Z1535,Z1535⟩,(R u117 Z2737 117),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R u112 Z793 112),(R Z7032 u46 46),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u68 Z1854 68),(R Z7828 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u128 Z2903 128),(R (R (R (R Z5622 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨(R u117 Z1062 117),Z7228,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2054 u48 48),(R u128 (R u112 Z3298 112) 128),Z6146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6316,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,(R Z7261 u46 46),Z1119,Z1119⟩,(R u121 Z2123 121),Z3422⟩,⟨⟨(R u4 Z353 4),Z6720,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1319,(R (R Z7483 u46 46) u111 111),Z1319,Z1319⟩,(R u128 (R u112 Z2500 112) 128),Z3835⟩,⟨⟨(R u77 Z638 77),Z6902,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7714 u46 46),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2761 53),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨Z903,Z7089,Z903,Z903⟩,Z1919,(R u121 Z2944 121),Z5719⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6406,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,Z7414,Z1153,Z1153⟩,Z2230,Z3531⟩,⟨⟨(R u65 Z421 65),Z6758,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,Z7576,Z1394,Z1394⟩,Z2606,Z3884⟩,⟨⟨(R (R u14 (R Z675 u13 13) 14) u46 46),Z6941,(R (R u14 (R Z675 u13 13) 14) u46 46),(R (R u14 (R Z675 u13 13) 14) u46 46)⟩,⟨(R Z1761 u66 66),(R Z7750 u46 46),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2810 53),(R (R Z5351 u32 32) u96 96)⟩,⟨⟨(R u4 Z976 4),Z7132,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1968,(R u57 (R u53 Z3122 53) 57),Z5970⟩⟩,⟨⟨⟨(R Z251 u2 2),(R Z6518 u46 46),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1186,Z7439,Z1186,Z1186⟩,(R (R Z2320 u13 13) u46 46),Z3645⟩,⟨⟨(R Z515 u3 3),(R Z6825 u46 46),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1495,Z7633,Z1495,Z1495⟩,(R (R Z2713 u115 115) u124 124),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨(R u77 Z734 77),(R Z6998 u111 111),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u4 Z1825 4),Z7803,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2881 u64 64),(R (R Z5590 u32 32) u96 96)⟩,⟨⟨(R u68 Z1013 68),Z7191,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2010,Z3209,Z6070⟩⟩,⟨⟨⟨Z327,Z6634,Z327,Z327⟩,⟨(R Z1234 u96 96),(R Z7458 u111 111),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2418,Z3754⟩,⟨⟨(R u4 Z561 4),Z6863,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1550 u78 78) u96 96),Z7667,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u117 Z2742 117),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),Z7043,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R (R Z7837 u46 46) u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2917 57),(R (R Z5628 u32 32) u96 96)⟩,⟨⟨Z1076,(R Z7234 u46 46),Z1076,Z1076⟩,Z2059,Z3337,Z6162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6330,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,(R Z7280 u111 111),Z1123,Z1123⟩,(R Z2131 u106 106),Z3430⟩,⟨⟨(R u68 Z367 68),(R Z6727 u46 46),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1329,Z7501,Z1329,Z1329⟩,(R u121 (R u117 Z2551 117) 121),Z3866⟩,⟨⟨(R u77 Z644 77),Z6908,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u65 Z1689 65),(R Z7723 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2782 117),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R Z913 u66 66),Z7109,(R Z913 u66 66),(R Z913 u66 66)⟩,(R Z1948 u46 46),(R u57 (R u42 Z2952 42) 57),Z5724⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6434 u46 46),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,Z7423,Z1161,Z1161⟩,(R Z2238 u111 111),Z3547⟩,⟨⟨(R u65 Z428 65),Z6782,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z7584 u46 46),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z2610,Z4921⟩,⟨⟨Z710,(R Z6967 u46 46),Z710,Z710⟩,⟨Z1765,(R Z7760 u111 111),Z1765,Z1765⟩,(R u53 Z2821 53),(R (R Z5405 u60 60) u124 124)⟩,⟨⟨(R u4 Z984 4),Z7139,(R u4 Z984 4),(R u4 Z984 4)⟩,Z1972,(R u121 (R u117 Z3148 117) 121),Z5990⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z6550,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R Z1208 u32 32),Z7444,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R Z2342 u111 111),Z3691⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z6835 u46 46),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u14 Z1508 14),Z7644,(R u14 Z1508 14),(R u14 Z1508 14)⟩,(R (R Z2717 u115 115) u124 124),(R (R Z5009 u60 60) u124 124)⟩,⟨⟨(R u77 Z742 77),(R Z7012 u46 46),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u4 Z1833 4),Z7810,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u128 Z2894 128),(R (R Z5599 u32 32) u96 96)⟩,⟨⟨Z1023,Z7196,Z1023,Z1023⟩,(R Z2028 u111 111),(R (R Z3234 u59 59) u64 64),Z6102⟩⟩,⟨⟨⟨(R Z332 u67 67),(R Z6658 u46 46),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨(R u121 Z1268 121),Z7466,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2423 u48 48),Z3780⟩,⟨⟨(R u68 Z574 68),(R Z6870 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u27 Z1565 27),(R (R Z7682 u46 46) u111 111),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u117 Z2747 117),(R (R (R (R Z5124 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨(R u65 Z851 65),(R Z7049 u46 46),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1874 53),(R Z7846 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2932 121),(R (R Z5639 u32 32) u96 96)⟩,⟨⟨Z1100,Z7242,Z1100,Z1100⟩,(R u112 Z2065 112),Z3353,Z6206⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z6350,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1127,Z7399,Z1127,Z1127⟩,Z2196,Z3471⟩,⟨⟨(R u68 Z377 68),Z6738,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,Z7520,Z1337,Z1337⟩,(R Z2585 u49 49),Z3875⟩,⟨⟨(R (R u77 Z648 77) u78 78),Z6915,(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R u65 Z1700 65),Z7733,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2786 117),(R (R Z5300 u60 60) u124 124)⟩,⟨⟨(R u51 (R u27 Z935 27) 51),Z7116,(R u51 (R u27 Z935 27) 51),(R u51 (R u27 Z935 27) 51)⟩,Z1954,(R u121 Z2977 121),(R (R Z5751 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6456,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1172,Z7428,Z1172,Z1172⟩,(R (R Z2267 u48 48) u60 60),Z3585⟩,⟨⟨(R u42 (R u14 Z453 14) 42),(R Z6789 u46 46),(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,⟨(R Z1470 u13 13),(R Z7593 u46 46),(R Z1470 u13 13),(R Z1470 u13 13)⟩,(R (R u51 (R Z2635 u49 49) 51) u59 59),(R (R Z4934 u60 60) u124 124)⟩,⟨⟨Z714,(R Z6978 u46 46),Z714,Z714⟩,⟨Z1802,(R Z7772 u46 46),Z1802,Z1802⟩,(R u117 Z2846 117),(R (R Z5515 u32 32) u96 96)⟩,⟨⟨(R u4 Z990 4),(R Z7159 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,Z1977,(R (R Z3181 u46 46) u64 64),Z6010⟩⟩,⟨⟨⟨Z281,(R Z6586 u46 46),Z281,Z281⟩,⟨Z1215,(R Z7449 u46 46),Z1215,Z1215⟩,(R u112 Z2388 112),Z3727⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z6843,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R u14 Z1519 14),(R Z7648 u46 46),(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R u53 Z2725 53),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨(R Z756 u111 111),Z7025,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u4 Z1838 4),Z7821,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u128 Z2899 128),(R (R Z5606 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),Z7200,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2036,(R u128 Z3244 128),Z6126⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z6678 u111 111),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z7471 u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u128 (R u112 Z2492 112) 128),Z3789⟩,⟨⟨(R u68 Z583 68),(R Z6879 u46 46),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u27 Z1571 27),(R Z7693 u46 46),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u117 Z2752 117),(R (R Z5135 u60 60) u124 124)⟩,⟨⟨(R Z887 u2 2),Z7071,(R Z887 u2 2),(R Z887 u2 2)⟩,(R u117 Z1903 117),(R u121 Z2936 121),(R (R Z5648 u32 32) u96 96)⟩,⟨⟨Z1108,Z7248,Z1108,Z1108⟩,(R u112 Z2073 112),Z3373,(R Z6222 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6306,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1116,(R Z7253 u46 46),Z1116,Z1116⟩,(R u57 (R u42 Z2089 42) 57),Z3385⟩,⟨⟨(R u4 Z347 4),Z6713,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,Z7477,Z1302,Z1302⟩,(R u128 (R u112 Z2497 112) 128),Z3829⟩,⟨⟨(R u68 Z592 68),Z6895,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1599,(R Z7708 u46 46),Z1599,Z1599⟩,(R u53 Z2757 53),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z897,(R Z7078 u46 46),Z897,Z897⟩,(R u117 Z1913 117),(R u121 Z2941 121),Z5694⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6378,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R Z7408 u111 111),Z1137,Z1137⟩,Z2223,Z3493⟩,⟨⟨(R u1 Z389 1),Z6746,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1347 27),Z7568,(R u27 Z1347 27),(R u27 Z1347 27)⟩,Z2602,Z3881⟩,⟨⟨(R u14 Z664 14),Z6937,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1744,Z7739,Z1744,Z1744⟩,Z2806,(R (R Z5348 u32 32) u96 96)⟩,⟨⟨(R (R (R Z969 u67 67) u91 91) u115 115),Z7128,(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,Z1963,(R (R (R Z3050 u91 91) u115 115) u124 124),Z5954⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),Z6494,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1180,Z7435,Z1180,Z1180⟩,(R Z2316 u46 46),Z3596⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z6819,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨(R u77 Z1481 77),(R Z7615 u111 111),(R u77 Z1481 77),(R u77 Z1481 77)⟩,(R u51 Z2673 51),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z725,(R Z6989 u111 111),Z725,Z725⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7791 u46 46) u111 111),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2869,(R (R Z5529 u60 60) u124 124)⟩,⟨⟨(R u68 Z1008 68),(R Z7168 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2004,(R u128 Z3198 128),Z6042⟩⟩,⟨⟨⟨Z316,(R Z6618 u111 111),Z316,Z316⟩,⟨(R Z1230 u96 96),Z7455,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2415,Z3738⟩,⟨⟨(R u4 Z555 4),(R Z6852 u46 46),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1544,Z7661,Z1544,Z1544⟩,(R u117 Z2738 117),(R (R Z5112 u60 60) u124 124)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z7034 u111 111),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1857 68),(R Z7833 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2904,(R (R Z5623 u32 32) u96 96)⟩,⟨⟨(R u117 Z1064 117),Z7229,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2055 u48 48),(R u128 (R u112 Z3304 112) 128),Z6150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6318,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1120,(R Z7262 u111 111),Z1120,Z1120⟩,(R u121 Z2125 121),Z3424⟩,⟨⟨(R u68 Z361 68),Z6723,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,(R Z7484 u46 46),Z1325,Z1325⟩,(R u112 (R Z2502 u111 111) 112),Z3837⟩,⟨⟨(R u77 Z639 77),Z6905,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R Z1603 u96 96),(R Z7715 u111 111),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2762 53),(R (R Z5239 u32 32) u96 96)⟩,⟨⟨Z905,Z7097,Z905,Z905⟩,Z1924,(R u121 Z2945 121),Z5721⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6410,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1156,Z7417,Z1156,Z1156⟩,Z2235,Z3538⟩,⟨⟨(R u65 Z422 65),(R Z6760 u46 46),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1420 u32 32) u60 60),Z7578,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,Z2607,Z3885⟩,⟨⟨(R (R u14 (R Z676 u13 13) 14) u46 46),(R Z6942 u46 46),(R (R u14 (R Z676 u13 13) 14) u46 46),(R (R u14 (R Z676 u13 13) 14) u46 46)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z7755 u46 46),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u53 (R u51 Z2817 51) 53),(R (R Z5370 u60 60) u124 124)⟩,⟨⟨(R u4 Z978 4),(R Z7133 u46 46),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1969,(R u57 (R u53 Z3123 53) 57),Z5978⟩⟩,⟨⟨⟨Z264,Z6526,Z264,Z264⟩,⟨(R Z1203 u32 32),(R Z7440 u46 46),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u77 Z2328 77),Z3647⟩,⟨⟨Z523,(R Z6826 u111 111),Z523,Z523⟩,⟨Z1500,(R Z7639 u46 46),Z1500,Z1500⟩,(R (R Z2714 u115 115) u124 124),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨Z736,Z7003,Z736,Z736⟩,⟨(R u4 Z1827 4),(R Z7804 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2883 u64 64),(R (R Z5594 u32 32) u96 96)⟩,⟨⟨(R u68 Z1015 68),Z7192,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2024 u111 111),Z3211,Z6078⟩⟩,⟨⟨⟨(R Z328 u67 67),(R Z6638 u46 46),(R Z328 u67 67),(R Z328 u67 67)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z7459,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2419,Z3756⟩,⟨⟨(R u4 Z563 4),Z6864,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7674 u46 46),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u117 Z2743 117),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),Z7044,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),(R Z7838 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R u57 (R Z2929 u49 49) 57) u59 59),(R (R (R (R Z5629 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨Z1082,(R Z7235 u111 111),Z1082,Z1082⟩,Z2060,Z3341,Z6174⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z6334 u46 46),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1124,(R Z7284 u111 111),Z1124,Z1124⟩,(R u42 Z2151 42),Z3451⟩,⟨⟨(R u68 Z371 68),Z6733,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,Z7502,Z1331,Z1331⟩,Z2560,Z3868⟩,⟨⟨(R u77 Z645 77),Z6912,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u65 Z1692 65),(R Z7724 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2783 117),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨(R Z914 u66 66),Z7112,(R Z914 u66 66),(R Z914 u66 66)⟩,(R Z1949 u46 46),(R u57 Z2953 57),(R (R Z5729 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6442,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1163,Z7424,Z1163,Z1163⟩,Z2239,Z3548⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z6783,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z7586,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,Z2611,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z711,(R Z6968 u111 111),Z711,Z711⟩,⟨(R Z1787 u3 3),(R (R Z7763 u46 46) u111 111),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u117 Z2834 117),(R (R Z5412 u60 60) u124 124)⟩,⟨⟨(R u4 Z986 4),(R Z7141 u46 46),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1973,(R u121 (R u117 Z3149 117) 121),Z5998⟩⟩,⟨⟨⟨(R Z277 u66 66),Z6562,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1209,Z7445,Z1209,Z1209⟩,(R u112 Z2376 112),Z3692⟩,⟨⟨(R Z541 u67 67),Z6839,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1509,Z7645,Z1509,Z1509⟩,(R Z2718 u124 124),Z5011⟩,⟨⟨(R u77 Z743 77),Z7017,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u4 Z1834 4),(R (R Z7812 u46 46) u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2895,(R (R Z5600 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),Z7197,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2029 u111 111),(R Z3235 u64 64),Z6110⟩⟩,⟨⟨⟨(R Z333 u67 67),(R Z6662 u111 111),(R Z333 u67 67),(R Z333 u67 67)⟩,⟨(R u121 Z1270 121),Z7468,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2424 u48 48),Z3784⟩,⟨⟨(R u68 Z577 68),(R Z6871 u111 111),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u27 Z1566 27),(R Z7683 u46 46),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u117 Z2748 117),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨Z859,Z7051,Z859,Z859⟩,(R u53 Z1879 53),(R u121 Z2933 121),(R (R (R (R Z5640 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨Z1104,Z7243,Z1104,Z1104⟩,(R u112 Z2067 112),Z3355,Z6210⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z6354,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1128,Z7400,Z1128,Z1128⟩,Z2198,Z3472⟩,⟨⟨(R u68 Z378 68),Z6739,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,(R Z7535 u46 46),Z1338,Z1338⟩,Z2597,Z3877⟩,⟨⟨(R (R u77 Z649 77) u78 78),Z6933,(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1706,Z7735,Z1706,Z1706⟩,(R u117 Z2787 117),(R (R Z5327 u32 32) u96 96)⟩,⟨⟨Z944,Z7118,Z944,Z944⟩,Z1957,(R u121 Z2979 121),Z5795⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z6462,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1176,(R Z7430 u46 46),Z1176,Z1176⟩,(R u112 Z2273 112),Z3589⟩,⟨⟨(R u42 (R u14 Z459 14) 42),(R Z6790 u111 111),(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,⟨(R Z1471 u13 13),Z7595,(R Z1471 u13 13),(R Z1471 u13 13)⟩,Z2666,Z4935⟩,⟨⟨Z715,(R Z6979 u111 111),Z715,Z715⟩,⟨(R Z1813 u67 67),(R Z7778 u46 46),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u117 Z2847 117),(R (R Z5517 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),(R Z7160 u111 111),(R u68 Z999 68),(R u68 Z999 68)⟩,Z1982,(R (R Z3182 u46 46) u64 64),(R Z6014 u46 46)⟩⟩,⟨⟨⟨(R Z302 u3 3),Z6602,(R Z302 u3 3),(R Z302 u3 3)⟩,⟨Z1218,(R Z7450 u111 111),Z1218,Z1218⟩,(R (R Z2399 u78 78) u106 106),Z3729⟩,⟨⟨Z546,(R Z6844 u46 46),Z546,Z546⟩,⟨(R u14 Z1520 14),(R Z7649 u111 111),(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R u53 Z2728 53),(R (R Z5070 u60 60) u124 124)⟩,⟨⟨Z758,(R Z7027 u46 46),Z758,Z758⟩,⟨(R u68 Z1848 68),(R Z7824 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u128 Z2900 128),(R (R Z5607 u32 32) u96 96)⟩,⟨⟨(R u117 Z1056 117),Z7217,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2051 u48 48),(R u128 Z3246 128),Z6130⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6682,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),Z7472,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u112 Z2493 112),Z3801⟩,⟨⟨(R u68 Z586 68),Z6886,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1572 27),Z7695,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2753,Z5159⟩,⟨⟨(R Z888 u2 2),Z7072,(R Z888 u2 2),(R Z888 u2 2)⟩,(R u117 Z1905 117),(R u121 Z2937 121),(R (R Z5649 u32 32) u96 96)⟩,⟨⟨Z1110,Z7249,Z1110,Z1110⟩,(R u112 Z2076 112),Z3375,Z6226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6310,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1117,(R Z7254 u111 111),Z1117,Z1117⟩,(R u57 Z2095 57),Z3386⟩,⟨⟨(R u4 Z351 4),Z6716,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,(R Z7480 u111 111),Z1305,Z1305⟩,(R u112 Z2498 112),Z3830⟩,⟨⟨Z595,Z6896,Z595,Z595⟩,⟨(R (R Z1600 u91 91) u96 96),Z7712,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2758 53),(R (R Z5235 u32 32) u96 96)⟩,⟨⟨Z899,(R Z7079 u111 111),Z899,Z899⟩,(R u117 Z1914 117),(R u121 Z2942 121),(R (R Z5695 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6394,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,Z7412,Z1146,Z1146⟩,Z2224,Z3495⟩,⟨⟨(R u65 Z415 65),Z6752,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1349 27),(R Z7574 u46 46),(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2603,Z3882⟩,⟨⟨(R u14 Z666 14),Z6939,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1750,(R Z7744 u46 46),Z1750,Z1750⟩,(R u53 (R u51 Z2807 51) 53),(R (R (R (R Z5349 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨Z970,Z7129,Z970,Z970⟩,Z1965,(R u57 (R u53 Z3110 53) 57),Z5958⟩⟩,⟨⟨⟨Z228,Z6502,Z228,Z228⟩,⟨Z1181,Z7437,Z1181,Z1181⟩,(R (R Z2318 u13 13) u46 46),Z3613⟩,⟨⟨Z493,Z6820,Z493,Z493⟩,⟨(R u77 Z1485 77),(R Z7619 u46 46),(R u77 Z1485 77),(R u77 Z1485 77)⟩,Z2704,(R (R Z4987 u32 32) u96 96)⟩,⟨⟨(R u77 Z732 77),Z6992,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1818,(R Z7792 u46 46),Z1818,Z1818⟩,Z2871,Z5533⟩,⟨⟨(R u68 Z1010 68),(R Z7170 u111 111),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2007,(R u128 Z3199 128),Z6054⟩⟩,⟨⟨⟨Z317,Z6622,Z317,Z317⟩,⟨(R Z1232 u96 96),Z7456,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2416,Z3739⟩,⟨⟨(R u4 Z557 4),Z6854,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7663 u46 46),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u117 Z2740 117),(R (R Z5115 u32 32) u96 96)⟩,⟨⟨Z811,Z7038,Z811,Z811⟩,⟨(R u68 Z1859 68),(R Z7834 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u128 Z2905 128),(R (R Z5624 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),Z7230,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2056 u48 48),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R Z6154 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,Z7263,Z1121,Z1121⟩,(R u121 Z2126 121),Z3425⟩,⟨⟨(R u68 Z365 68),Z6725,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,(R Z7486 u111 111),Z1326,Z1326⟩,(R u121 (R u117 Z2538 117) 121),Z3854⟩,⟨⟨(R u77 Z640 77),Z6906,(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7719 u46 46),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u53 Z2763 53),(R (R Z5243 u32 32) u96 96)⟩,⟨⟨Z908,(R Z7103 u46 46),Z908,Z908⟩,Z1937,Z2946,(R (R Z5722 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z6418,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1158,(R Z7419 u46 46),Z1158,Z1158⟩,(R Z2236 u111 111),Z3540⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z6762,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z7579,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,Z2608,Z3886⟩,⟨⟨(R (R u14 (R Z677 u13 13) 14) u46 46),(R Z6943 u111 111),(R (R u14 (R Z677 u13 13) 14) u46 46),(R (R u14 (R Z677 u13 13) 14) u46 46)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z7756 u111 111),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u53 (R u51 Z2819 51) 53),Z5388⟩,⟨⟨(R u4 Z980 4),(R Z7134 u111 111),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1970,(R u121 (R u117 Z3136 117) 121),Z5982⟩⟩,⟨⟨⟨Z270,Z6538,Z270,Z270⟩,⟨Z1205,(R Z7441 u111 111),Z1205,Z1205⟩,(R u77 Z2330 77),Z3675⟩,⟨⟨Z526,Z6827,Z526,Z526⟩,⟨(R u14 Z1506 14),Z7641,(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R Z2715 u115 115),(R (R Z4999 u60 60) u124 124)⟩,⟨⟨Z737,(R Z7005 u46 46),Z737,Z737⟩,⟨(R u4 Z1828 4),Z7806,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u128 Z2890 128),(R (R (R (R Z5595 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨(R u68 Z1016 68),Z7193,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2025 u111 111),(R (R Z3232 u59 59) u64 64),(R Z6086 u46 46)⟩⟩,⟨⟨⟨(R Z329 u67 67),(R Z6642 u111 111),(R Z329 u67 67),(R Z329 u67 67)⟩,⟨(R u57 Z1242 57),Z7461,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2420,Z3757⟩,⟨⟨(R u4 Z564 4),(R Z6865 u46 46),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,(R Z7675 u111 111),Z1553,Z1553⟩,(R u117 Z2744 117),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R u65 Z845 65),Z7047,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1865,(R (R Z7843 u46 46) u111 111),Z1865,Z1865⟩,(R u121 Z2930 121),(R (R Z5630 u32 32) u96 96)⟩,⟨⟨Z1087,Z7238,Z1087,Z1087⟩,(R u112 Z2061 112),Z3351,Z6194⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R Z6338 u111 111),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1125,(R (R Z7287 u46 46) u111 111),Z1125,Z1125⟩,Z2189,Z3456⟩,⟨⟨(R u68 Z372 68),Z6736,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,Z7510,Z1335,Z1335⟩,Z2576,Z3873⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z6913 u46 46),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u65 Z1694 65),(R (R Z7727 u46 46) u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2784 117),Z5259⟩,⟨⟨(R Z915 u66 66),(R Z7114 u46 46),(R Z915 u66 66),(R Z915 u66 66)⟩,(R Z1950 u46 46),(R u57 (R u42 Z2954 42) 57),Z5731⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z6450,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1165,Z7425,Z1165,Z1165⟩,(R Z2240 u111 111),Z3550⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z6784,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R (R Z1446 u96 96) u124 124),Z7588,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u51 Z2623 51),Z4925⟩,⟨⟨Z712,Z6972,Z712,Z712⟩,⟨Z1792,(R Z7764 u46 46),Z1792,Z1792⟩,(R u117 Z2835 117),(R (R Z5509 u32 32) u96 96)⟩,⟨⟨(R u4 Z987 4),Z7143,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1974,(R (R Z3179 u46 46) u64 64),Z6002⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z6570,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1211,Z7447,Z1211,Z1211⟩,(R u112 Z2377 112),Z3696⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z6840,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R u14 Z1510 14),Z7646,(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u53 Z2721 53),Z5028⟩,⟨⟨(R u77 Z745 77),(R Z7018 u46 46),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u4 Z1836 4),(R Z7813 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2897,(R (R Z5604 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),(R Z7198 u46 46),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2030,(R Z3237 u59 59),Z6114⟩⟩,⟨⟨⟨Z334,Z6666,Z334,Z334⟩,⟨(R u121 Z1271 121),Z7469,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2425 u48 48),Z3786⟩,⟨⟨(R u68 Z580 68),Z6876,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1568,Z7688,Z1568,Z1568⟩,(R u117 Z2750 117),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨Z864,Z7068,Z864,Z864⟩,(R u53 Z1885 53),(R u121 Z2934 121),(R (R Z5642 u32 32) u96 96)⟩,⟨⟨Z1105,(R Z7244 u46 46),Z1105,Z1105⟩,(R u112 Z2070 112),Z3357,Z6214⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z6358,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1129,Z7401,Z1129,Z1129⟩,Z2207,Z3488⟩,⟨⟨(R u68 Z379 68),Z6742,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,Z7537,Z1339,Z1339⟩,Z2599,Z3878⟩,⟨⟨(R (R u77 Z650 77) u78 78),Z6934,(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1712,Z7736,Z1712,Z1712⟩,(R u117 Z2788 117),(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R (R Z966 u67 67) u115 115),Z7122,(R (R Z966 u67 67) u115 115),(R (R Z966 u67 67) u115 115)⟩,Z1959,(R u121 Z2981 121),(R (R Z5804 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6470,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,(R Z7431 u111 111),Z1177,Z1177⟩,(R u112 Z2275 112),Z3591⟩,⟨⟨Z469,Z6791,Z469,Z469⟩,⟨(R Z1473 u13 13),Z7599,(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R u51 Z2667 51),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z722,Z6985,Z722,Z722⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7783 u46 46),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u117 Z2848 117),(R (R (R (R Z5518 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨(R u68 Z1002 68),(R Z7163 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1984,(R Z3183 u46 46),(R Z6018 u111 111)⟩⟩,⟨⟨⟨(R Z303 u3 3),Z6606,(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1221,Z7451,Z1221,Z1221⟩,Z2412,Z3732⟩,⟨⟨(R u4 Z548 4),(R Z6845 u111 111),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1531,Z7650,Z1531,Z1531⟩,(R u53 Z2735 53),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z7028 u111 111),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u68 Z1851 68),Z7825,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2901,(R (R Z5617 u32 32) u96 96)⟩,⟨⟨(R u117 Z1058 117),Z7221,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2052 u48 48),(R Z3263 u111 111),Z6138⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z6690 u46 46) u111 111),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,Z7474,Z1288,Z1288⟩,(R u128 (R u112 Z2494 112) 128),Z3806⟩,⟨⟨(R u68 Z587 68),Z6890,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1593,Z7699,Z1593,Z1593⟩,(R u53 Z2754 53),Z5163⟩,⟨⟨(R Z890 u2 2),Z7073,(R Z890 u2 2),(R Z890 u2 2)⟩,(R u117 Z1907 117),(R u121 Z2938 121),(R (R (R (R Z5650 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨Z1113,Z7250,Z1113,Z1113⟩,Z2079,Z3380,Z6294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6314,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,Z7259,Z1118,Z1118⟩,(R u121 Z2121 121),Z3388⟩,⟨⟨(R u4 Z352 4),Z6719,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1316,Z7481,Z1316,Z1316⟩,(R u128 (R u112 Z2499 112) 128),Z3833⟩,⟨⟨(R u77 Z637 77),(R Z6897 u46 46),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R (R Z1601 u91 91) u96 96),Z7713,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2759 53),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨Z901,Z7080,Z901,Z901⟩,(R u117 Z1917 117),(R u121 Z2943 121),Z5696⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6402,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,Z7413,Z1151,Z1151⟩,Z2225,Z3527⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z6754,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u27 Z1358 27),(R Z7575 u111 111),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2605,Z3883⟩,⟨⟨(R u14 Z669 14),Z6940,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z7745 u111 111),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u53 Z2808 53),(R (R Z5350 u32 32) u96 96)⟩,⟨⟨(R u4 Z973 4),Z7131,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1966,(R u57 (R u53 Z3116 53) 57),Z5962⟩⟩,⟨⟨⟨(R u14 Z248 14),Z6514,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1182,Z7438,Z1182,Z1182⟩,(R (R Z2319 u13 13) u46 46),Z3620⟩,⟨⟨(R u27 Z512 27),Z6823,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u77 Z1487 77),(R Z7620 u111 111),(R u77 Z1487 77),(R u77 Z1487 77)⟩,Z2705,(R (R (R (R Z4988 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨(R u77 Z733 77),(R Z6997 u46 46),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u4 Z1822 4),Z7801,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2878,(R (R Z5539 u60 60) u124 124)⟩,⟨⟨(R u68 Z1012 68),Z7190,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2009,(R u128 Z3200 128),Z6062⟩⟩,⟨⟨⟨Z323,Z6630,Z323,Z323⟩,⟨(R Z1233 u96 96),(R Z7457 u46 46),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2417,Z3750⟩,⟨⟨(R u4 Z560 4),Z6858,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z7665,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u117 Z2741 117),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),Z7042,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),Z7835,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2908,(R (R Z5626 u32 32) u96 96)⟩,⟨⟨(R u117 Z1069 117),Z7232,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u112 Z2058 112),Z3331,(R Z6158 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6326,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1122,(R Z7279 u46 46),Z1122,Z1122⟩,(R u121 Z2128 121),Z3427⟩,⟨⟨(R u68 Z366 68),Z6726,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,Z7499,Z1328,Z1328⟩,(R u121 (R u117 Z2550 117) 121),Z3861⟩,⟨⟨(R u77 Z641 77),Z6907,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u1 Z1663 1),(R Z7720 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2780 117),(R (R (R (R Z5244 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨(R Z911 u66 66),Z7108,(R Z911 u66 66),(R Z911 u66 66)⟩,(R Z1945 u46 46),(R u57 Z2951 57),Z5723⟩⟩,⟨⟨⟨Z175,Z6426,Z175,Z175⟩,⟨Z1160,(R Z7420 u111 111),Z1160,Z1160⟩,(R Z2237 u111 111),Z3546⟩,⟨⟨(R u65 Z427 65),Z6781,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z7582,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,Z2609,(R (R Z4908 u32 32) u96 96)⟩,⟨⟨Z705,Z6944,Z705,Z705⟩,⟨(R (R Z1764 u66 66) u106 106),(R Z7759 u46 46),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u53 Z2820 53),(R (R Z5394 u60 60) u124 124)⟩,⟨⟨(R u4 Z982 4),Z7135,(R u4 Z982 4),(R u4 Z982 4)⟩,Z1971,(R u121 (R u117 Z3142 117) 121),Z5986⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z6546,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R Z1207 u32 32),Z7442,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u77 Z2339 77),Z3689⟩,⟨⟨Z532,Z6829,Z532,Z532⟩,⟨Z1507,Z7643,Z1507,Z1507⟩,(R (R Z2716 u115 115) u124 124),Z5003⟩,⟨⟨Z739,(R Z7006 u111 111),Z739,Z739⟩,⟨(R u4 Z1831 4),(R Z7808 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u128 Z2893 128),(R (R Z5597 u32 32) u96 96)⟩,⟨⟨Z1018,Z7195,Z1018,Z1018⟩,(R Z2027 u111 111),(R (R Z3233 u59 59) u64 64),Z6094⟩⟩,⟨⟨⟨(R Z330 u67 67),Z6654,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z7462,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2421,Z3763⟩,⟨⟨(R u4 Z566 4),Z6869,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u27 Z1564 27),Z7676,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u117 Z2745 117),(R (R Z5123 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),Z7048,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z7844 u46 46),Z1871,Z1871⟩,(R u121 Z2931 121),(R (R Z5631 u32 32) u96 96)⟩,⟨⟨Z1088,Z7241,Z1088,Z1088⟩,(R u112 Z2064 112),Z3352,Z6202⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6342,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1126,(R Z7290 u111 111),Z1126,Z1126⟩,Z2194,Z3469⟩,⟨⟨(R u68 Z373 68),Z6737,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R Z7518 u46 46),Z1336,Z1336⟩,(R Z2581 u49 49),Z3874⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z6914 u111 111),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u65 Z1698 65),(R Z7728 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2785 117),Z5264⟩,⟨⟨(R Z916 u66 66),(R Z7115 u111 111),(R Z916 u66 66),(R Z916 u66 66)⟩,Z1951,(R u57 (R u42 Z2956 42) 57),(R (R Z5740 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6454,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,Z7427,Z1169,Z1169⟩,(R Z2241 u111 111),Z3583⟩,⟨⟨Z440,Z6787,Z440,Z440⟩,⟨Z1469,Z7591,Z1469,Z1469⟩,(R (R u51 (R Z2634 u49 49) 51) u59 59),Z4929⟩,⟨⟨Z713,Z6976,Z713,Z713⟩,⟨Z1796,(R Z7766 u111 111),Z1796,Z1796⟩,(R u117 Z2836 117),(R (R Z5510 u32 32) u96 96)⟩,⟨⟨(R u4 Z989 4),(R Z7154 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,Z1976,(R Z3180 u64 64),Z6006⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z6578,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1212,Z7448,Z1212,Z1212⟩,Z2382,Z3725⟩,⟨⟨(R (R Z544 u67 67) u91 91),Z6842,(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨(R u14 Z1517 14),Z7647,(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R u53 Z2724 53),Z5035⟩,⟨⟨Z748,(R Z7023 u46 46),Z748,Z748⟩,⟨(R u4 Z1837 4),(R Z7819 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2898,(R (R (R (R Z5605 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨(R u53 Z1038 53),(R Z7199 u111 111),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2033,(R u128 Z3242 128),Z6118⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z6674 u46 46),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z7470 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u112 Z2491 112),Z3787⟩,⟨⟨(R u68 Z581 68),(R (R Z6878 u46 46) u111 111),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u27 Z1570 27),Z7691,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u117 Z2751 117),Z5134⟩,⟨⟨(R Z885 u2 2),Z7070,(R Z885 u2 2),(R Z885 u2 2)⟩,(R u117 Z1900 117),(R u121 Z2935 121),(R (R (R (R Z5647 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨Z1107,(R Z7245 u111 111),Z1107,Z1107⟩,(R u112 Z2071 112),Z3359,(R Z6218 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6362,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1134,Z7402,Z1134,Z1134⟩,Z2217,Z3489⟩,⟨⟨Z384,(R Z6744 u46 46),Z384,Z384⟩,⟨Z1340,(R Z7562 u46 46),Z1340,Z1340⟩,Z2600,Z3879⟩,⟨⟨(R u77 Z651 77),Z6935,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u42 Z1729 42),(R Z7737 u46 46),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u117 Z2789 117),(R (R Z5343 u32 32) u96 96)⟩,⟨⟨(R (R (R Z967 u67 67) u91 91) u115 115),Z7123,(R (R (R Z967 u67 67) u91 91) u115 115),(R (R (R Z967 u67 67) u91 91) u115 115)⟩,Z1961,(R (R Z2998 u106 106) u124 124),(R (R Z5825 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z6478 u46 46),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,Z7432,Z1178,Z1178⟩,(R (R Z2292 u106 106) u124 124),Z3593⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z6808,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R u77 Z1476 77),(R Z7601 u46 46),(R u77 Z1476 77),(R u77 Z1476 77)⟩,(R u51 Z2670 51),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z723,Z6986,Z723,Z723⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7784 u111 111),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R Z2857 u115 115),(R (R Z5519 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),Z7165,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1986,(R u128 Z3196 128),Z6022⟩⟩,⟨⟨⟨(R Z304 u3 3),Z6610,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1224,Z7453,Z1224,Z1224⟩,Z2413,Z3733⟩,⟨⟨(R u4 Z551 4),Z6846,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1533,(R Z7656 u46 46),Z1533,Z1533⟩,(R u53 (R Z2736 u49 49) 53),Z5079⟩,⟨⟨(R u112 Z791 112),(R (R Z7031 u46 46) u111 111),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u68 Z1853 68),(R (R Z7827 u46 46) u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u128 Z2902 128),(R (R Z5621 u32 32) u96 96)⟩,⟨⟨(R u117 Z1059 117),(R Z7223 u46 46),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2053,(R u128 (R u112 Z3293 112) 128),Z6142⟩⟩,⟨⟨⟨(R u4 Z345 4),(R Z6694 u46 46),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,(R Z7475 u46 46),Z1299,Z1299⟩,(R u112 Z2495 112),Z3823⟩,⟨⟨(R u68 Z589 68),Z6891,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1594,(R Z7701 u46 46),Z1594,Z1594⟩,(R u53 Z2755 53),Z5179⟩,⟨⟨Z891,Z7076,Z891,Z891⟩,(R u117 Z1909 117),(R u121 Z2939 121),(R (R (R (R Z5651 u32 32) u60 60) u96 96) u124 124)⟩,⟨⟨Z1114,Z7251,Z1114,Z1114⟩,Z2083,Z3382,Z6298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20729 ok20729)
