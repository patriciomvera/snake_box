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
private def s27967 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8925921308) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 11543642156) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 137998776385558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1663147) (lf 990896381558767636) (lf 1663147) (lf 1663147))) (node (node (lf 1253521) (lf 835591) (lf 1253521) (lf 1253521)) (node (lf 33538393350157) (lf 13825065014) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 124807858077766) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852564533) (lf 7010501426313609642016) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715087) (lf 125351036895260) (lf 10805715087) (lf 10805715087)) (node (lf 97318524526761) (lf 15301640276) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972254741) (lf 7674692288364302270476) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 7969930278730879074340) (lf 3293455) (lf 3293455))) (node (node (lf 14563942553) (lf 8043564129339985739806) (lf 14563942553) (lf 14563942553)) (node (lf 1531963) (lf 117656066588758) (lf 1531963) (lf 1531963)) (node (lf 1777873) (lf 7305739393590442262542) (lf 1777873) (lf 1777873)) (node (lf 3244369) (lf 7674728343549600366652) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138823) (lf 86869874556935) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 113261375242286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963883583311200390) (lf 1022418281489170468) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 6125039690877872898070) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 113258758275150) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 1026938369496236086) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 6493893502061884063756) (lf 1695823) (lf 1695823)) (node (lf 16577798361) (lf 6936804522011184791584) (lf 16577798361) (lf 16577798361))) (node (node (lf 1237139) (lf 14362001436) (lf 1237139) (lf 1237139)) (node (lf 12148170915) (lf 15301656676) (lf 12148170915) (lf 12148170915)) (node (lf 972895731106496662) (lf 7969930265536739541004) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178785) (lf 7969840207837843128358) (lf 3178785) (lf 3178785))) (node (node (lf 33537319477269) (lf 117658348077086) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860085) (lf 1022407284762116108) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307766132901) (lf 882783598598979598) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473755) (lf 882809986878046270) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1351813) (lf 98964972421172) (lf 1351813) (lf 1351813)) (node (lf 3825541159) (lf 837768490630168628) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 1022420481317765168) (lf 14027399365) (lf 14027399365)) (node (lf 13577312605488510795824) (lf 6789194535126662774806) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 918828891447050372) (lf 9060728944) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 12483264570) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416656582) (lf 7674512144379207122956) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056379) (lf 7969849211738563002400) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 981897974504865820) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 1026932872743518284) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777865) (lf 6936651389728249266190) (lf 1777865) (lf 1777865)) (node (lf 3211569) (lf 846773493277622320) (lf 3211569) (lf 3211569))) (node (node (lf 52231030431759) (lf 927828393113272350) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823216705591) (lf 1022408384407977998) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498697) (lf 7010483405318030360596) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359083) (lf 990906280384790596) (lf 3359083) (lf 3359083)))) (node (node (node (lf 598021) (lf 13691297868) (lf 598021) (lf 598021)) (node (lf 15637815465) (lf 7896134304032744914996) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 124809335242812) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 990896381692985366) (lf 2007219) (lf 2007219))) (node (node (lf 7600770206283894702214) (lf 94566456066076) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105872015) (lf 119860458373196) (lf 105015105872015) (lf 105015105872015)) (node (lf 941365585509941392) (lf 8560009903114404757516) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3383707) (lf 1044956070567280672) (lf 3383707) (lf 3383707))) (node (node (lf 3825410071) (lf 119855089664028) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930775) (lf 1026933973194670158) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909938719) (lf 720654012013346830) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244349) (lf 846777891324133432) (lf 3244349) (lf 3244349))) (node (node (lf 18144022470673) (lf 86869740929054) (lf 18144022470673) (lf 18144022470673)) (node (lf 14161584323) (lf 1022425976996937748) (lf 14161584323) (lf 14161584323)) (node (lf 909355) (lf 792714904586289172) (lf 909355) (lf 909355)) (node (lf 3219847) (lf 120960775340120) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286727) (lf 117656804573212) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 94566456541228) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1022418281220735008) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 882786897133862932) (lf 8389533805) (lf 8389533805))) (node (node (lf 1646745) (lf 1106032) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 15301640246) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 124808529166416) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547829) (lf 6789149504627947126816) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879456909) (lf 12482723868) (lf 11879456909) (lf 11879456909)) (node (lf 797232803100295312) (lf 1032276) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308434414017740820) (lf 8560136003903971360780) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3277077) (lf 6789194543922755797030) (lf 3277077) (lf 3277077))) (node (node (lf 14698143891) (lf 810734801861902366) (lf 14698143891) (lf 14698143891)) (node (lf 11585104751533025091626) (lf 119855224062042) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 120960776274080) (lf 7674692289463813898254) (lf 120960776274080) (lf 120960776274080)) (node (lf 3424597) (lf 7969885255928744820796) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 918828887084204039) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 125356003328046) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 124809335046180) (lf 5973286983) (lf 5973286983)) (node (lf 7584210991) (lf 7010483406417541988374) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 125353251864660) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884133) (lf 125351842578486) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784527) (lf 7231763265011608305676) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007225) (lf 990893083829141536) (lf 2007225) (lf 2007225))) (node (node (lf 1728659) (lf 917532) (lf 1728659) (lf 1728659)) (node (lf 837768498751226002) (lf 917606) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108003719927611542) (lf 1044956069225103372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178789) (lf 990896382766727206) (lf 3178789) (lf 3178789))) (node (node (lf 1279055281669775372) (lf 10604118046) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 33538661785629) (lf 1022420478901846028) (lf 33538661785629) (lf 33538661785629)) (node (lf 134705543946405) (lf 990906276760911886) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244383) (lf 7969930293024530235454) (lf 3244383) (lf 3244383)))) (node (node (node (lf 188423) (lf 98964972666932) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 837768494254080052) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 1022431476434206768) (lf 15638077641) (lf 15638077641)) (node (lf 958515) (lf 792716004097916950) (lf 958515) (lf 958515))) (node (node (lf 43432789811215) (lf 927828389891653660) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957943850287122169894) (lf 1026922976333430842) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071970524325265550) (lf 6936651388628737638412) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1711436586065690684) (lf 990899680899006496) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 84023517546404981246148614) (lf 117653516222492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 112158642765900) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547588464722) (lf 7969669057857863204878) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3424565) (lf 855780692532379696) (lf 3424565) (lf 3424565))) (node (node (lf 10805829775) (lf 86869740781598) (lf 10805829775) (lf 10805829775)) (node (lf 34638307647519) (lf 1022431474152505358) (lf 34638307647519) (lf 34638307647519)) (node (lf 62129454227529) (lf 720657310548230164) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375473) (lf 8560262135479863541828) (lf 3375473) (lf 3375473)))) (node (node (node (lf 335897) (lf 688133) (lf 335897) (lf 335897)) (node (lf 3959808043) (lf 98963563380788) (lf 3959808043) (lf 3959808043)) (node (lf 14698537163) (lf 1022435875420307518) (lf 14698537163) (lf 14698537163)) (node (lf 2023603) (lf 990900779739562006) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 12080021532) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 13691224140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704933443) (lf 6936768482219049484300) (lf 5704933443) (lf 5704933443)) (node (lf 3260681) (lf 6789194542823244169252) (lf 3260681) (lf 3260681))) (node (node (lf 5972893717) (lf 7517028380) (lf 5972893717) (lf 5972893717)) (node (lf 34638307680279) (lf 981902372551442516) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825364418639) (lf 7305649321597894688782) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178821) (lf 990899682509619256) (lf 3178821) (lf 3178821))) (node (node (lf 1297054836503805968) (lf 98967589650476) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8338874188302428700867) (lf 124804502634516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 990893083023835156) (lf 1958125) (lf 1958125)) (lf 3441021)))) (node (node (node (node (lf 286739) (lf 10604306462) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 11677384750) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821735768226848774) (lf 1022425977802244128) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693645) (lf 990906277163565076) (lf 7315693645) (lf 7315693645))) (node (node (lf 1006739467) (lf 1032197) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 1032246) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1044959922616074328) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800631) (lf 747685505382268960) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 963872580610506780) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 14362214486) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 990896381021896716) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 990888686185218086) (lf 3211543) (lf 3211543))) (node (node (lf 14698373267) (lf 86867056181278) (lf 14698373267) (lf 14698373267)) (node (lf 12685107379) (lf 125352782299236) (lf 12685107379) (lf 12685107379)) (node (lf 1859779) (lf 8560136005003482988558) (lf 1859779) (lf 1859779)) (node (lf 3211609) (lf 990906279847919676) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597603) (lf 94566456066055) (lf 1597603) (lf 1597603)) (node (lf 783718705347707014) (lf 11677974574) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 1022421580158320678) (lf 7047028805) (lf 7047028805)) (node (lf 8523735119) (lf 990879889018322966) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000833945388945089052676) (lf 117656804884566) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 112162668904506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 990869992742436876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1777849) (lf 7674692299359418548256) (lf 1777849) (lf 1777849))) (node (node (lf 83417800140907063963435012) (lf 112155823800348) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 1032304) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549287205854937112) (lf 7305577264003856629774) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3309861) (lf 828759094768107568) (lf 3309861) (lf 3309861))) (node (node (lf 34636831121431) (lf 918821191039942686) (lf 34636831121431) (lf 34636831121431)) (node (lf 11658617006051033448476) (lf 1022431474018287628) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 9003056068993060733092) (lf 6936651393026784149524) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391845) (lf 972881979425620030) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1237127) (lf 1089590) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 117659824472116) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 1022420481854636088) (lf 5302231115) (lf 5302231115)) (node (lf 1007667) (lf 828744801116946454) (lf 1007667) (lf 1007667))) (node (node (lf 81605370723237347941498886) (lf 1026907583170199580) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 981886980865081402) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226540187664) (lf 675616916227932172) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 14093884496544902529086) (lf 891800693458386976) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 711652314142883974) (lf 8322187292) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 6936804533563976614036) (lf 963883576800755790) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832853203) (lf 6789122473134578204686) (lf 14832853203) (lf 14832853203)) (node (lf 3277113) (lf 990910677089189936) (lf 3277113) (lf 3277113))) (node (node (lf 105014166282383) (lf 963857189192777758) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911243935) (lf 1022405086275698708) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638241449) (lf 7231862348601457147924) (lf 15638241449) (lf 15638241449)) (node (lf 3482023) (lf 8560226107782356140102) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1187975) (lf 14630469637) (lf 1187975) (lf 1187975)) (node (lf 11611234443) (lf 981883682330198068) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1022431477776384068) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 8560226081394077073430) (lf 1859763) (lf 1859763))) (node (node (lf 5435957263) (lf 98963563118620) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 119860592590926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 990888684440387596) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 7010591500505180471332) (lf 3244301) (lf 3244301))) (node (node (lf 10268893333) (lf 8456732700) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 119854284357716) (lf 1515577) (lf 1515577)) (node (lf 12913148743045081579550) (lf 6936723447322287325198) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162439) (lf 120958627856440) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 94566456148012) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 1022420479572934678) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941675) (lf 7674692292762348781588) (lf 1941675) (lf 1941675)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 86868263944199) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 95665833558062) (lf 125905692598437) (lf 125905692598437)) (node (lf 7896134315035445444742) (lf 124805307940896) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315497005) (lf 972858889681436692) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476770955) (lf 112157702848519) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 113258154016822) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 5460875833932270125068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023639) (lf 7674638256163890004000) (lf 2023639) (lf 2023639))) (node (node (lf 10134659219) (lf 102263037575196) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 14630568026) (lf 3691405331) (lf 3691405331)) (node (lf 119311441649815) (lf 8560172032700990390284) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490077) (lf 990893084231794726) (lf 3490077) (lf 3490077))) (node (node (lf 119859250970770) (lf 102265185058846) (lf 119859250970770) (lf 119859250970770)) (node (lf 12550824107) (lf 1022395190134030348) (lf 12550824107) (lf 12550824107)) (node (lf 107598678076773038304280644) (lf 990896381156114446) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342681) (lf 8560262131081817030716) (lf 3342681) (lf 3342681)))) (node (node (node (lf 303109) (lf 11677319175) (lf 303109) (lf 303109)) (node (lf 95668720124038) (lf 981880384600621102) (lf 95668720124038) (lf 95668720124038)) (node (lf 13490512069) (lf 124809335062566) (lf 13490512069) (lf 13490512069)) (node (lf 62129856913489) (lf 6936723451720333836310) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552868493) (lf 125353386279012) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 119859250413626) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858267791) (lf 6789068428839538032652) (lf 114912858267791) (lf 114912858267791)) (node (lf 1040507) (lf 8560136014899087638560) (lf 1040507) (lf 1040507))) (node (node (lf 83572884127876) (lf 112158508154908) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025196665124454420) (lf 112158508220492) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384969) (lf 5903633721598635327502) (lf 14564384969) (lf 14564384969)) (node (lf 3260711) (lf 7305757426680649449520) (lf 3260711) (lf 3260711))) (node (node (lf 52231030448159) (lf 927828390294700062) (lf 52231030448159) (lf 52231030448159)) (node (lf 12685050028) (lf 124803965763596) (lf 12685050028) (lf 12685050028)) (node (lf 108203214782563847118798886) (lf 675621314274443284) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 7674737355146901635140) (lf 3408231) (lf 3408231)))) (node (node (node (lf 139271) (lf 12482723845) (lf 139271) (lf 139271)) (node (lf 11879653541) (lf 12080513076) (lf 11879653541) (lf 11879653541)) (node (lf 5302214667) (lf 1022424880169648188) (lf 5302214667) (lf 5302214667)) (node (lf 111830139851395718072385586) (lf 7969840199041750106134) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113811198713999) (lf 86869874556956) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015240155279) (lf 102263038017594) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448521) (lf 7010483400919983849484) (lf 14027448521) (lf 14027448521)) (node (lf 3162371) (lf 990910676015448096) (lf 3162371) (lf 3162371))) (node (node (lf 963857191810515078) (lf 117655261069340) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857884217955877012) (lf 981897975981359182) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853197) (lf 7305631307199385174030) (lf 14832853197) (lf 14832853197)) (node (lf 3440955) (lf 7010609525898806263864) (lf 3440955) (lf 3440955))) (node (node (lf 105014031999119) (lf 981871588507598878) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 1022418280415428628) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 990883187419037716) (lf 893003) (lf 893003)) (node (lf 3473779) (lf 990910679236673616) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1187973) (lf 15301910628) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 98964503232564) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386380) (lf 1044959921273897028) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389566565) (lf 1044956069896192022) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288604689) (lf 112155286749212) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 13825441870) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 981902380672499858) (lf 990893082486964236) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3162383) (lf 990895283120865316) (lf 3162383) (lf 3162383))) (node (node (lf 10805780629) (lf 783713200205316126) (lf 10805780629) (lf 10805780629)) (node (lf 1405154423310975000) (lf 981902374967394390) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14832836769) (lf 7674638246268285353998) (lf 14832836769) (lf 14832836769)) (node (lf 3457357) (lf 7969849227131725791292) (lf 3457357) (lf 3457357))) (node (node (lf 11476967587) (lf 113261241024556) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342723) (lf 1022435872735952918) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859787) (lf 8560136008302017871892) (lf 1859787) (lf 1859787)) (lf 3473791))))) (node (node (node (node (node (lf 286725) (lf 229381) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 11543740460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 1022407286104293408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023323630321834) (lf 855765299369590804) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1384593) (lf 917509) (lf 1384593) (lf 1384593)) (node (lf 33538124849165) (lf 688182) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 1044959921408114758) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852433461) (lf 7674584212968361459744) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879456911) (lf 6845546524) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526737) (lf 835668) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327403610133) (lf 7969840193544191967244) (lf 64327403610133) (lf 64327403610133)) (node (lf 3178773) (lf 972867685774458916) (lf 3178773) (lf 3178773))) (node (node (lf 14564139161) (lf 783713204902936606) (lf 14564139161) (lf 14564139161)) (node (lf 34638576115755) (lf 117656200806486) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564335777) (lf 828740403070435342) (lf 14564335777) (lf 14564335777)) (node (lf 3260753) (lf 7969876248729490063420) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1204359) (lf 86870479323166) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 11677630510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 1022420480512458788) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 6493974572352735019030) (lf 7584211047) (lf 7584211047))) (node (node (lf 1663115) (lf 113258758373454) (lf 1663115) (lf 1663115)) (node (lf 130304812916909) (lf 117654589980726) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784583) (lf 6789041407241773760524) (lf 52232238784583) (lf 52232238784583)) (node (lf 16577798329) (lf 7010591498306157215776) (lf 16577798329) (lf 16577798329))) (node (node (lf 12013723795) (lf 14630469660) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 15301738596) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 990906276626694156) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211553) (lf 990895283255083046) (lf 3211553) (lf 3211553))) (node (node (lf 33537319477261) (lf 119857371365406) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 1022408384273760268) (lf 33539064438813) (lf 33539064438813)) (node (lf 134705812644037) (lf 7969885230639977381902) (lf 134705812644037) (lf 134705812644037)) (node (lf 3490139) (lf 7674737351848366751806) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1613957) (lf 12080021509) (lf 1613957) (lf 1613957)) (node (lf 7046766631) (lf 12080037940) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 846773495223779376) (lf 14564270277) (lf 14564270277)) (node (lf 974965) (lf 6936768487716607623190) (lf 974965) (lf 974965))) (node (node (lf 918828891648401540) (lf 86865042718748) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026184060967) (lf 12483280954) (lf 61026184060967) (lf 61026184060967)) (node (lf 936862535504150670) (lf 990873291277369356) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1711436586065756268) (lf 990896382364074016) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 47832447049751) (lf 113257214492700) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 1026932873548824652) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777817) (lf 7010438366023221690382) (lf 1777817) (lf 1777817)) (node (lf 3244337) (lf 8560136023695180660784) (lf 3244337) (lf 3244337))) (node (node (lf 10551960982613844549654) (lf 963857187447930910) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 34638576082975) (lf 1022413881966198798) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273498665) (lf 7674566191972782178324) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457387) (lf 936856480941473860) (lf 3457387) (lf 3457387)))) (node (node (node (lf 204817) (lf 13690830855) (lf 204817) (lf 204817)) (node (lf 15637881001) (lf 8043708256622689763380) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 1044959920737026108) (lf 14698520779) (lf 14698520779)) (node (lf 2056439) (lf 855766398881218582) (lf 2056439) (lf 2056439))) (node (node (lf 7600842263877932630150) (lf 11677319196) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458746023) (lf 125358016593996) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 7969732107153134878732) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 1044923081460269088) (lf 3178761) (lf 3178761))) (node (node (lf 5972893719) (lf 119855223881756) (lf 5972893719) (lf 5972893719)) (node (lf 31339772698647) (lf 113257214689358) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364451407) (lf 8560009904213916385294) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309885) (lf 7674701319752812838968) (lf 3309885) (lf 3309885))) (node (node (lf 10625473221738958618640) (lf 86869741010974) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624729795) (lf 1022431474555158548) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 6936804515414115024916) (lf 811051) (lf 811051)) (node (lf 3375485) (lf 1044956074325377112) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 7516422151) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 94566456721452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 1022420480244023328) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 990900779605344276) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646761) (lf 1015813) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 835638) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 1044959922079203408) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023543) (lf 6936723457217891975200) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 918836583665713180) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 119861129461846) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308436063486509076) (lf 7231979437793722482700) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293461) (lf 6936768496512700645414) (lf 3293461) (lf 3293461))) (node (node (lf 12550660235) (lf 810734802667208734) (lf 12550660235) (lf 12550660235)) (node (lf 11585104750433446281258) (lf 119855224160346) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 827491) (lf 7969840194643703595022) (lf 827491) (lf 827491)) (node (lf 3490133) (lf 990900782289698876) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 1026915279751708679) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 11677777966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 1044959919126413348) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 7231844335302459260950) (lf 8523735143) (lf 8523735143))) (node (node (lf 42333143965709) (lf 981902375571374166) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 8322416694) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104534087) (lf 7305550241306580729868) (lf 52232104534087) (lf 52232104534087)) (node (lf 16443580633) (lf 828750298675085344) (lf 16443580633) (lf 16443580633))) (node (node (lf 1220629) (lf 1015836) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1015910) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 5534689832924518449166) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 7969930279830390702118) (lf 3195173) (lf 3195173))) (node (node (lf 1279055281468375052) (lf 10604216350) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 68723570810925) (lf 1022421578413490188) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229124) (lf 972855591146553358) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3318163) (lf 990906279982137406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 98964502642693) (lf 319495) (lf 319495)) (node (lf 3825606697) (lf 112162266251316) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 1022435874480783408) (lf 15638143177) (lf 15638143177)) (node (lf 974947) (lf 6936804516513626652694) (lf 974947) (lf 974947))) (node (node (lf 43433863667727) (lf 86867055984668) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957880799342247591950) (lf 102263037788218) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1712209) (lf 7010438364923710062604) (lf 1712209) (lf 1712209)) (node (lf 14020088513050675347516) (lf 7674737335355692335136) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118207768879251) (lf 125351037141020) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025317) (lf 963883575726997582) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558312547588464714) (lf 990874390923231246) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3424567) (lf 990899681972748336) (lf 3424567) (lf 3424567))) (node (node (lf 12819112095) (lf 86869874999326) (lf 12819112095) (lf 12819112095)) (node (lf 69823216672815) (lf 124809334865934) (lf 69823216672815) (lf 69823216672815)) (node (lf 13282128667113555558440) (lf 8560009907512451268628) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408241) (lf 120959433162820) (lf 3408241) (lf 3408241)))) (node (node (node (lf 598041) (lf 1089620) (lf 598041) (lf 598041)) (node (lf 11745468587) (lf 98964502904884) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 124809335259198) (lf 13893197963) (lf 13893197963)) (node (lf 2056419) (lf 891795195900248086) (lf 2056419) (lf 2056419))) (node (node (lf 1140973581) (lf 98961684070428) (lf 1140973581) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 13691240524) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704933395) (lf 7010555458514021908492) (lf 5704933395) (lf 5704933395)) (node (lf 3293449) (lf 6936768495413189017636) (lf 3293449) (lf 3293449))) (node (node (lf 3825475609) (lf 8322334748) (lf 3825475609) (lf 3825475609)) (node (lf 34638307581975) (lf 1026938369496236116) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641437727) (lf 7969732108252646506510) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195205) (lf 7969930289725995352120) (lf 3195205) (lf 3195205))) (node (node (lf 10805829785) (lf 810742499382820908) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 1044959918052671508) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 8560117993903508357140) (lf 1941731) (lf 1941731)) (lf 3473789)))) (node (node (node (node (lf 548883) (lf 927828393717252126) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 918829986595913774) (lf 99517413499043) (lf 99517413499043)) (node (lf 118210990497987) (lf 1022431475360464928) (lf 118210990497987) (lf 118210990497987)) (node (lf 7315693613) (lf 936830092662407188) (lf 7315693613) (lf 7315693613))) (node (node (lf 5033271307) (lf 1089662) (lf 5033271307) (lf 5033271307)) (node (lf 103915728511147) (lf 963882476215304246) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960629901) (lf 15235514462) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986798679) (lf 6789194540624220913696) (lf 7986798679) (lf 7986798679))) (node (node (lf 7674638256168252850316) (lf 1026922976333217820) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3691421747) (lf 14362312790) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 855760901323079692) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 8560081975002093977638) (lf 3227927) (lf 3227927))) (node (node (lf 14698373259) (lf 963857187447685150) (lf 14698373259) (lf 14698373259)) (node (lf 12685107371) (lf 8456732774) (lf 12685107371) (lf 12685107371)) (node (lf 1859747) (lf 7305766415188206534670) (lf 1859747) (lf 1859747)) (node (lf 3227993) (lf 936852082894962748) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7158066364012550996100) (lf 95666437537838) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 918829989817319470) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352521) (lf 1022424878693253158) (lf 5973352521) (lf 5973352521)) (node (lf 8523735087) (lf 720658410059857942) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 117656804900950) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 113262180548666) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300615) (lf 639588119208902668) (lf 114912858300615) (lf 114912858300615)) (node (lf 15638143161) (lf 7969840204539308245024) (lf 15638143161) (lf 15638143161))) (node (node (lf 83418980732527781374738436) (lf 963882476215304220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 1032316) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691760790363645214744) (lf 7969660050658608447502) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162407) (lf 8560118009296671146032) (lf 3162407) (lf 3162407))) (node (node (lf 52229017165847) (lf 7896125284738862252062) (lf 52229017165847) (lf 52229017165847)) (node (lf 103916399665325) (lf 1022435872064864268) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074083391570215076) (lf 7010438369321756573716) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424613) (lf 120959030509630) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1368199) (lf 442375) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 119858847760436) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 1022424879901212728) (lf 6107537483) (lf 6107537483)) (node (lf 811091) (lf 7010609507207108591638) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590043142) (lf 86868263944220) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155303) (lf 1026922977138868282) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716465226405969936) (lf 6493974566855176880140) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 14093884496544902398014) (lf 7969930276531855818784) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7895918115861830975622) (lf 981902372551442460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 963883577471844430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853195) (lf 6936696425724523053070) (lf 14832853195) (lf 14832853195)) (node (lf 3309881) (lf 8560262124484747264048) (lf 3309881) (lf 3309881))) (node (node (lf 10671546511) (lf 963857189998084126) (lf 10671546511) (lf 10671546511)) (node (lf 12819316910) (lf 1022407285298987028) (lf 12819316910) (lf 12819316910)) (node (lf 128108407095464) (lf 990882087907393556) (lf 128108407095464) (lf 128108407095464)) (node (lf 3359091) (lf 990910678565584966) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1253511) (lf 14630821978) (lf 1253511) (lf 1253511)) (node (lf 11745452195) (lf 1026919679543509044) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 1022435875822960708) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 990910675344359446) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 98964368424988) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 125358150811726) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 792710506539778060) (lf 14430134419) (lf 14430134419)) (node (lf 3260685) (lf 990893084097576996) (lf 3260685) (lf 3260685))) (node (node (lf 10805780631) (lf 94568603549726) (lf 10805780631) (lf 10805780631)) (node (lf 11511025036863824265240) (lf 8456732756) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12913288357382577635358) (lf 990883187016384526) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3211591) (lf 1044936275599802424) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 102266124582956) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 1022424877619511318) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958115) (lf 7969840197942238478356) (lf 1958115) (lf 1958115)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 86868935032839) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 95665967775790) (lf 125906229469349) (lf 125906229469349)) (node (lf 927851487757353094) (lf 1044959918857977888) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906676941) (lf 120956211937300) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 113258758045774) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 117653516222518) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 5903597691702104670220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023657) (lf 7969786161343779700768) (lf 2023657) (lf 2023657))) (node (node (lf 1220755) (lf 13690830876) (lf 1220755) (lf 1220755)) (node (lf 3959840803) (lf 14630649946) (lf 3959840803) (lf 3959840803)) (node (lf 118211661586583) (lf 7674737324360576057356) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522845) (lf 8560118003799113007142) (lf 3522845) (lf 3522845))) (node (node (lf 119859250970762) (lf 112160789856286) (lf 119859250970762) (lf 119859250970762)) (node (lf 9224227824150620029098) (lf 1022398488668962828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 855762000834707470) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359067) (lf 120958896291900) (lf 3359067) (lf 3359067)))) (node (node (node (lf 565253) (lf 918829990421299246) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 95665028644910) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1044959919260631078) (lf 14027399367) (lf 14027399367)) (node (lf 62129454063665) (lf 7674593214670058078230) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 774698310208405636) (lf 7517028359) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 6936642381429482881036) (lf 131405666967695) (lf 131405666967695)) (node (lf 1007707) (lf 7231979448788838760480) (lf 1007707) (lf 1007707))) (node (node (lf 810731505810817156) (lf 112158642372636) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447603) (lf 963882477289128012) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777879) (lf 6124994650483552600078) (lf 1777879) (lf 1777879)) (node (lf 3457325) (lf 7674692308155511570480) (lf 3457325) (lf 3457325))) (node (node (lf 34636696838159) (lf 7896134291938117009438) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 1044959917515800588) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 6493974571253223391252) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424615) (lf 891820484667686980) (lf 3424615) (lf 3424615)))) (node (node (node (lf 204807) (lf 12483338298) (lf 204807) (lf 204807)) (node (lf 12416524453) (lf 12080611380) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 1022425979681292348) (lf 6107521091) (lf 6107521091)) (node (lf 2023669) (lf 990895282181341206) (lf 2023669) (lf 2023669))) (node (node (lf 113811198697611) (lf 11543085084) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458762415) (lf 102263038115898) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027448465) (lf 7674566187574735667212) (lf 14027448465) (lf 14027448465)) (node (lf 3195139) (lf 972865486751203360) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 117656066375708) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 981897976786665550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832845004) (lf 7674566188674247294990) (lf 14832845004) (lf 14832845004)) (node (lf 3473723) (lf 7674692312553558081592) (lf 3473723) (lf 3473723))) (node (node (lf 855771900802154638) (lf 981871588641816606) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4765294659) (lf 1022420479438716948) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 6936768486617095995412) (lf 892971) (lf 892971)) (node (lf 3252619) (lf 972891875030270032) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1253509) (lf 15301640199) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 12482723894) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 1022431477910601798) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389566549) (lf 1044917583902130198) (lf 8389566549) (lf 8389566549))) (node (node (lf 5436088337) (lf 113254932594716) (lf 5436088337) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 13825458254) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972369429) (lf 828739303558807564) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211535) (lf 990896382632509476) (lf 3211535) (lf 3211535))) (node (node (lf 12416393365) (lf 95668115193886) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 1026938369630568534) (lf 12416622761) (lf 12416622761)) (node (lf 1810641) (lf 990888684574605326) (lf 1810641) (lf 1810641)) (node (lf 3440975) (lf 990896384243122236) (lf 3440975) (lf 3440975))) (node (node (lf 12013838499) (lf 11543412780) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 124809334931478) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859755) (lf 7231979442191768993812) (lf 1859755) (lf 1859755)) (lf 3506559))))) (node (node (node (node (node (lf 90119) (lf 1105948) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 11543756844) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 1022408385615937568) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941613) (lf 8560145015501272629268) (lf 1941613) (lf 1941613))) (node (node (lf 1646737) (lf 1089648) (lf 1646737) (lf 1646737)) (node (lf 59926403915789) (lf 14362001462) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 1022435876628267088) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007269) (lf 7969732118148251156512) (lf 2007269) (lf 2007269))) (node (node (lf 14026940559) (lf 8321941532) (lf 14026940559) (lf 14026940559)) (node (lf 797232803100295312) (lf 917588) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623812) (lf 990895281510252556) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195157) (lf 120957285679140) (lf 3195157) (lf 3195157))) (node (node (lf 7969822190145161576596) (lf 810734797969588254) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550665770) (lf 117656200904790) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777825) (lf 8560117990604973473806) (lf 1777825) (lf 1777825)) (node (lf 3342673) (lf 990899682778054716) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 11543085061) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 117659421818926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 1022424878559035428) (lf 4899528773) (lf 4899528773)) (node (lf 8523751535) (lf 6789122477532624715798) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155085) (lf 113258758389838) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 119853613269046) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 6936615359831718608908) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007273) (lf 7674674284960909033504) (lf 2007273) (lf 2007273))) (node (node (lf 14161207443) (lf 15301640220) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 15301836900) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 990910674673270796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244321) (lf 846767995719483430) (lf 3244321) (lf 3244321))) (node (node (lf 33537050976269) (lf 125354929586206) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 1022413881831981068) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108474179749) (lf 990900779202691086) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539291) (lf 990900782423916606) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 12080685108) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 963869282075590708) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 1130506872374657072) (lf 15638012101) (lf 15638012101)) (node (lf 958563) (lf 7010555464011580047382) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 10603446300) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 7896134307331279798330) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416656526) (lf 666609716973174796) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 14020088513050675347516) (lf 855771896439357472) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 84022336846697872777953286) (lf 113258019799068) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 112157703061580) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 7231799294908138962958) (lf 1794139) (lf 1794139)) (node (lf 3260721) (lf 7969849220534656024624) (lf 3260721) (lf 3260721))) (node (node (lf 10551960982613844549646) (lf 981871586225848350) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 69823216705583) (lf 1022420479036063758) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243913) (lf 7969714097152671875092) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539307) (lf 8560226106682844512324) (lf 3539307) (lf 3539307)))) (node (node (node (lf 335889) (lf 13825515598) (lf 335889) (lf 335889)) (node (lf 3154485291) (lf 963869282075836468) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1022424880303865918) (lf 13758980235) (lf 13758980235)) (node (lf 2023651) (lf 990899680227917846) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581174406) (lf 95664357097500) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403384938639) (lf 13691043916) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 6936723446222775697420) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 6789149506826970382372) (lf 3211529) (lf 3211529))) (node (node (lf 2214797333) (lf 125351171489820) (lf 2214797333) (lf 2214797333)) (node (lf 65424767508503) (lf 113258154213454) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232909873183) (lf 6789140487533087719438) (lf 52232909873183) (lf 52232909873183)) (node (lf 3350935) (lf 990896383974686776) (lf 3350935) (lf 3350935))) (node (node (lf 10625473221738958618640) (lf 86869875228702) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 1022435872601735188) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 7010591491709087449108) (lf 614443) (lf 614443)) (node (lf 3391869) (lf 1044953867785846872) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 10604290078) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 810743594062610478) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 1022421579755667488) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194605) (lf 891794096388620308) (lf 7584194605) (lf 7584194605))) (node (node (lf 7379454317793767374980) (lf 1089660) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 917558) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 124809335472216) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800679) (lf 7010510433512864399392) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 927843783054671900) (lf 11879587985) (lf 11879587985)) (node (lf 97318457376912) (lf 125358687682646) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761367) (lf 7674701295563557027852) (lf 1761367) (lf 1761367)) (node (lf 3326229) (lf 7674638259462424887334) (lf 3326229) (lf 3326229))) (node (node (lf 14698143883) (lf 10603642910) (lf 14698143883) (lf 14698143883)) (node (lf 11585104751532957909034) (lf 125352647901284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843875) (lf 990895281644470286) (lf 843875) (lf 843875)) (node (lf 3539285) (lf 891816086621175868) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 94564845453319) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 11677859886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 1022413883576811558) (lf 5436416069) (lf 5436416069)) (node (lf 7449927759) (lf 7305631311597431685142) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 117656804704342) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884109) (lf 8456634422) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232104501263) (lf 7674485122781442850828) (lf 52232104501263) (lf 52232104501263)) (node (lf 1908953) (lf 7010609512704666730528) (lf 1908953) (lf 1908953))) (node (node (lf 46731190542357) (lf 1032220) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 1032294) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549287205854937160) (lf 5903624714399380570126) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3227941) (lf 8560262118987189125158) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 10604232734) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 1022424876948422668) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074085041039229092) (lf 120955809284110) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3514795) (lf 936853182406590526) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 98964502642695) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 113261777895476) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 124809335144496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974931) (lf 7674674279463350894614) (lf 974931) (lf 974931))) (node (node (lf 81604190059559036492267526) (lf 963857187447488540) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943849737030778894) (lf 8043744288718243676218) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434573) (lf 7969669056758351577100) (lf 62127843434573) (lf 62127843434573)) (node (lf 1711436585663037500) (lf 7969885240535582031904) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118208171548823) (lf 6845792284) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025301) (lf 113258019848270) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558312547387064394) (lf 675618015739559950) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3178809) (lf 7969930285327948841008) (lf 3178809) (lf 3178809))) (node (node (lf 88521357582479) (lf 8043744273325080887326) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216672799) (lf 124804099981326) (lf 69823216672799) (lf 69823216672799)) (node (lf 13282160193960214593576) (lf 6789140490831622602772) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3441009) (lf 1044956072983199812) (lf 3441009) (lf 3441009)))) (node (node (node (lf 598057) (lf 1106004) (lf 598057) (lf 598057)) (node (lf 11611234467) (lf 963869283820683316) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 1044959920871243838) (lf 14698504387) (lf 14698504387)) (node (lf 2056403) (lf 990906277297782806) (lf 2056403) (lf 2056403))) (node (node (lf 2214731791) (lf 1026919677798285340) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651726) (lf 13825114190) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 7231916387398939181068) (lf 6107619411) (lf 6107619411)) (node (lf 3326217) (lf 990888686051000356) (lf 3326217) (lf 3326217))) (node (node (lf 5972959257) (lf 8322416668) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 117654589980756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364418591) (lf 8560027918612425900046) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260741) (lf 990906279579484216) (lf 3260741) (lf 3260741))) (node (node (lf 10805829777) (lf 11543167020) (lf 10805829777) (lf 10805829777)) (node (lf 46734412161093) (lf 1022405086409916438) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056429) (lf 7010609506107596963860) (lf 2056429) (lf 2056429)) (lf 3506557)))) (node (node (node (node (lf 548899) (lf 86870478979102) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 963865983540707374) (lf 125905692565667) (lf 125905692565667)) (node (lf 118211393167559) (lf 1022435873407041568) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501005) (lf 8560226080294565445652) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 1032199) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 963883575726948406) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 127558584336488) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798647) (lf 6936768493214165762080) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 102262098051100) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 14362329174) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 8560145011103226118156) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 6936804525309719674918) (lf 3277079) (lf 3277079))) (node (node (lf 102265185779850) (lf 981871586225602590) (lf 102265185779850) (lf 102265185779850)) (node (lf 12819325107) (lf 8456732784) (lf 12819325107) (lf 12819325107)) (node (lf 1876069) (lf 7674701296663068655630) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 990910677894496316) (lf 3277145) (lf 3277145)))) (node (node (node (lf 106501) (lf 837765197128482862) (lf 106501) (lf 106501)) (node (lf 92370185240710) (lf 963865983540953134) (lf 92370185240710) (lf 92370185240710)) (node (lf 7047094345) (lf 1022425978204897318) (lf 7047094345) (lf 7047094345)) (node (lf 16040714415) (lf 990882088041611286) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000834017453136398098436) (lf 125353251881060) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486540) (lf 12482936890) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300559) (lf 6051198665889813790732) (lf 114912858300559) (lf 114912858300559)) (node (lf 1108019664322756792) (lf 990895282852429856) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 83418980840614172431630340) (lf 112157031759900) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 927853681746493516) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549287205854838808) (lf 990873291411587086) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3211559) (lf 7010609521500759752752) (lf 3211559) (lf 3211559))) (node (node (lf 34636831121423) (lf 918821192918990878) (lf 34636831121423) (lf 34636831121423)) (node (lf 12685099188) (lf 120955675107340) (lf 12685099188) (lf 12685099188)) (node (lf 57731273252903) (lf 7969669061156398088212) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457381) (lf 1044956072580546622) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1630343) (lf 117653515976711) (lf 1630343) (lf 1630343)) (node (lf 12416524455) (lf 125356405981236) (lf 12416524455) (lf 12416524455)) (node (lf 5302214723) (lf 1022431476971077688) (lf 5302214723) (lf 5302214723)) (node (lf 811059) (lf 7305757412386998288406) (lf 811059) (lf 811059))) (node (node (lf 96217938927759) (lf 86868935032860) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 1026922978078392378) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 6789122472035066576908) (lf 14027448525) (lf 14027448525)) (node (lf 14093884496544365527102) (lf 936836689732173856) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 963853893275631750) (lf 1026938369496236060) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424759956) (lf 963883578277150798) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569931) (lf 7010483402019495477262) (lf 14698569931) (lf 14698569931)) (node (lf 3359035) (lf 120958090985520) (lf 3359035) (lf 3359035))) (node (node (lf 12819095703) (lf 963857190132301854) (lf 12819095703) (lf 12819095703)) (node (lf 12819316894) (lf 1022408384810631188) (lf 12819316894) (lf 12819316894)) (node (lf 909421) (lf 8560027921910960783380) (lf 909421) (lf 909421)) (node (lf 3391859) (lf 972886377472131142) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1384583) (lf 14630469639) (lf 1384583) (lf 1384583)) (node (lf 12550791339) (lf 98964503052340) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 124809335308356) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 972859989193064470) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 98964502642716) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688749) (lf 13825261646) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 6936804511016068513804) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 8560118002699601379364) (lf 3293453) (lf 3293453))) (node (node (lf 12416393367) (lf 774706005648179230) (lf 12416393367) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 981902374027870294) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832836817) (lf 6936768483318561112078) (lf 14832836817) (lf 14832836817)) (node (lf 3260743) (lf 7231979464182001549372) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 837764097147093036) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 1022425977131155478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958091) (lf 990895282047123476) (lf 1958091) (lf 1958091)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 86870479306782) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 102266258800686) (lf 125906229502117) (lf 125906229502117)) (node (lf 963880284776317062) (lf 1022408385884373028) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676909) (lf 1044956069761974292) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171595) (lf 963883579015348302) (lf 1171595) (lf 1171595)) (node (lf 97318390243469) (lf 8322187318) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 6051171644292049518604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023641) (lf 990888685782564896) (lf 2023641) (lf 2023641))) (node (node (lf 12013707411) (lf 13825064988) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 14630748250) (lf 3959840787) (lf 3959840787)) (node (lf 135804116066455) (lf 7969885229540465754124) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490079) (lf 7010609516003201613862) (lf 3490079) (lf 3490079))) (node (node (lf 119859250872458) (lf 113260301500446) (lf 119859250872458) (lf 119859250872458)) (node (lf 1548349) (lf 1022399588180606988) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 7305793436785970806798) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391835) (lf 1044938474623057980) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155205) (lf 95666437783598) (lf 1155205) (lf 1155205)) (node (lf 2751782949) (lf 95665833951278) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1022418282294476848) (lf 14564270279) (lf 14564270279)) (node (lf 13577312605488510992464) (lf 990883187553255446) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918813498284261508) (lf 9060614246) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189349415) (lf 12483084346) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 7010429357724455305228) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007675) (lf 7305766425083811184672) (lf 1007675) (lf 1007675))) (node (node (lf 98966046916740) (lf 113255335444508) (lf 98966046916740) (lf 98966046916740)) (node (lf 101716973740197) (lf 963882477960216652) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384921) (lf 6493929531958414721038) (lf 14564384921) (lf 14564384921)) (node (lf 3522861) (lf 7969840213335401267248) (lf 3522861) (lf 3522861))) (node (node (lf 52228882882575) (lf 927828392173748254) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638576148527) (lf 1022398488803180558) (lf 34638576148527) (lf 34638576148527)) (node (lf 1908841) (lf 6789122476433113088020) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 8560181070686570725444) (lf 3457383) (lf 3457383)))) (node (node (node (lf 335879) (lf 102263507550266) (lf 335879) (lf 335879)) (node (lf 15637749925) (lf 12080627764) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 1022431477239513148) (lf 6107521035) (lf 6107521035)) (node (lf 2007267) (lf 846759199626461206) (lf 2007267) (lf 2007267))) (node (node (lf 113811198828687) (lf 918828887084204060) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221903) (lf 13690896460) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 990879888347234316) (lf 14027432137) (lf 14027432137)) (node (lf 3416479) (lf 8560262115688654241824) (lf 3416479) (lf 3416479))) (node (node (lf 1677910037) (lf 117656200593436) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796951) (lf 981897976920883278) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232909938767) (lf 7969714093854136991758) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506491) (lf 7969840217733447778360) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 1026907583976079390) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1022421578950361108) (lf 13356277955) (lf 13356277955)) (node (lf 909411) (lf 7010555462912068419604) (lf 909411) (lf 909411)) (node (lf 3449251) (lf 8560262142076933308496) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384581) (lf 835589) (lf 1384581) (lf 1384581)) (node (lf 24741897609229) (lf 981886979388424246) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1022435875957178438) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566517) (lf 6493992592248802672672) (lf 8389566517) (lf 8389566517))) (node (node (lf 5436219409) (lf 5637586972) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 14362001492) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 7010609501709550452748) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 8560145024297365651492) (lf 3244303) (lf 3244303))) (node (node (lf 14563877013) (lf 7527055295275178770462) (lf 14563877013) (lf 14563877013)) (node (lf 12416622745) (lf 1026938371241181270) (lf 12416622745) (lf 12416622745)) (node (lf 14832771233) (lf 792711606051405838) (lf 14832771233) (lf 14832771233)) (node (lf 3457359) (lf 855787289602146364) (lf 3457359) (lf 3457359))) (node (node (lf 11476983971) (lf 117659287601196) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 138003474464790) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056395) (lf 7674701299961603538964) (lf 2056395) (lf 2056395)) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 8926167068) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 927836089694666796) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878649892996) (lf 1022413883174158368) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584194661) (lf 7969876226739257507860) (lf 7584194661) (lf 7584194661))) (node (node (lf 1384601) (lf 917511) (lf 1384601) (lf 1384601)) (node (lf 90671650296583557193433100) (lf 14630469686) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323589) (lf 124809335406672) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007221) (lf 990882088712699936) (lf 2007221) (lf 2007221))) (node (node (lf 10805715085) (lf 8456159260) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409704) (lf 1015892) (lf 97318457409704) (lf 97318457409704)) (node (lf 12544308436063486623764) (lf 846753702068322316) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227925) (lf 1044925280483524644) (lf 3227925) (lf 3227925))) (node (node (lf 12550660243) (lf 98966650126366) (lf 12550660243) (lf 12550660243)) (node (lf 11585104751533025091634) (lf 1026940568653824090) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1712289) (lf 7010609502809062080526) (lf 1712289) (lf 1712289)) (node (lf 3375445) (lf 882808887366418492) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 11543814188) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 119858445107246) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1022431475628900388) (lf 5436416071) (lf 5436416071)) (node (lf 7584211023) (lf 6936696430122569564182) (lf 7584211023) (lf 7584211023))) (node (node (lf 42333143932939) (lf 117656804573268) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460010125) (lf 125351171489846) (lf 103915460010125) (lf 103915460010125)) (node (lf 61029271347279) (lf 7010402336126691033100) (lf 61029271347279) (lf 61029271347279)) (node (lf 2007257) (lf 7969822190140798730272) (lf 2007257) (lf 2007257))) (node (node (lf 1466515) (lf 835612) (lf 1466515) (lf 1466515)) (node (lf 12550824083) (lf 15301853284) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270018969750) (lf 120955675066380) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3277089) (lf 7674701309857208188966) (lf 3277089) (lf 3277089))) (node (node (lf 1279055281669775380) (lf 10604036126) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 68723570860061) (lf 1022418279878557708) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307497435301) (lf 7969930266636251168782) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162463) (lf 891817186132803646) (lf 3162463) (lf 3162463)))) (node (node (node (lf 122887) (lf 927840488345157684) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 102266661453876) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1022424879364341808) (lf 14564335817) (lf 14564335817)) (node (lf 958547) (lf 990888685111476246) (lf 958547) (lf 958547))) (node (node (lf 25840603766799) (lf 918821190502694940) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 927843786276061242) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416623758) (lf 8559955859918876213260) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1711436586065756220) (lf 8560145022098342395936) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 84023517438318590189256710) (lf 113258154016796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 112158508367948) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696389844703002698) (lf 7305586271203111387150) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309873) (lf 990896383437815856) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 86868935475230) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705567) (lf 1022424877082640398) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454243881) (lf 990879888884105236) (lf 62129454243881) (lf 62129454243881)) (node (lf 3285391) (lf 972885277960503364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 598033) (lf 13825064967) (lf 598033) (lf 598033)) (node (lf 3959791659) (lf 1026919677798547508) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 1022431477373730878) (lf 13893198019) (lf 13893198019)) (node (lf 2023635) (lf 882787996645490710) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574514024582) (lf 95665028186140) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7010555477762724118670) (lf 13691125836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107603027) (lf 990883186882166796) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 7674593222366639472676) (lf 3227913) (lf 3227913))) (node (node (lf 3825410069) (lf 125352647884828) (lf 3825410069) (lf 3825410069)) (node (lf 34638307680295) (lf 113258154393678) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825364451359) (lf 7010501416418004992014) (lf 69825364451359) (lf 69825364451359)) (node (lf 3547567) (lf 8560145035292481929272) (lf 3547567) (lf 3547567))) (node (node (lf 1297054836638023696) (lf 95669054717996) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14161633475) (lf 124809334915092) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133264657432618) (lf 7969822183543728963604) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3416479) (lf 127558113624158) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 10603446279) (lf 548875) (lf 548875)) (node (lf 88255274414891845003001860) (lf 98967723868206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 1022424878290599968) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 7969930269934786052116) (lf 8389501029) (lf 8389501029))) (node (node (lf 1138699) (lf 1015815) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 1015862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 124809066037336) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800663) (lf 990883188224344096) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027071633) (lf 102260219002908) (lf 14027071633) (lf 14027071633)) (node (lf 97318323159184) (lf 14362132566) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232775721031) (lf 7969849200743446724620) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 7969786164642314584102) (lf 3162391) (lf 3162391))) (node (node (lf 14698373279) (lf 918821190502891550) (lf 14698373279) (lf 14698373279)) (node (lf 12819341499) (lf 125352782119012) (lf 12819341499) (lf 12819341499)) (node (lf 1876195) (lf 846754801579950094) (lf 1876195) (lf 1876195)) (node (lf 3178841) (lf 7969930291925018607676) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597587) (lf 94565516541959) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 11677958190) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286981) (lf 1022420480646676518) (lf 5973286981) (lf 5973286981)) (node (lf 7449927727) (lf 7969714098252183502870) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 117656804786262) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 8456732726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465414) (lf 7969633027961332547596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1908921) (lf 7231970441589584003104) (lf 1908921) (lf 1908921))) (node (node (lf 46732801187861) (lf 927853678659469340) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286629) (lf 1015920) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691760790363645214744) (lf 7010429358823966933006) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260709) (lf 6936804530807277813808) (lf 3260709) (lf 3260709))) (node (node (lf 18144022421519) (lf 7600977379558972555294) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570745373) (lf 1022425976460066828) (lf 68723570745373) (lf 68723570745373)) (node (lf 8707908163813707907236) (lf 5903633724897170210836) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375461) (lf 990910678028714046) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1171591) (lf 102263507337270) (lf 1171591) (lf 1171591)) (node (lf 7046897705) (lf 12080283700) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 1044959919931719728) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 990893083158052886) (lf 974899) (lf 974899))) (node (node (lf 81605370651179753903570950) (lf 981871586225405980) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155307) (lf 963872582355566650) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396576851988690042896) (lf 990874390789013516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902529118) (lf 990900780410650656) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118208171532435) (lf 7516880924) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996881045) (lf 8412679181188222074958) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844703002698) (lf 6493974567954688507918) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227961) (lf 990906279042613296) (lf 3227961) (lf 3227961))) (node (node (lf 105014166282391) (lf 963857188521689118) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216607263) (lf 1022399588717477908) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638241481) (lf 7010501419716539875348) (lf 15638241481) (lf 15638241481)) (node (lf 3457393) (lf 990906280519008326) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760605869320014184452) (lf 14362001413) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 963869284625989684) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 1022425980218163268) (lf 14698504331) (lf 14698504331)) (node (lf 1859795) (lf 936831192174034966) (lf 1859795) (lf 1859795))) (node (node (lf 3288473615) (lf 98962892029980) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 117661569302606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 7674638245168773726220) (lf 14698602707) (lf 14698602707)) (node (lf 3195149) (lf 8560081973902582349860) (lf 3195149) (lf 3195149))) (node (node (lf 5973155865) (lf 8456634396) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 117655261069396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825364353055) (lf 6789149494732342476814) (lf 69825364353055) (lf 69825364353055)) (node (lf 3342661) (lf 990910677626060856) (lf 3342661) (lf 3342661))) (node (node (lf 88521290481808) (lf 963864884029079596) (lf 88521290481808) (lf 88521290481808)) (node (lf 55531042054213) (lf 1022408384944848918) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941707) (lf 7231970434992514236436) (lf 1941707) (lf 1941707)) (lf 3539325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963857190736281630) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 981880382318624814) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393151171) (lf 124809335013408) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389500973) (lf 990910675210141716) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155211) (lf 1106046) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 113257214492726) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 127558583386206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986667575) (lf 7010555469509138186272) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 102262903357468) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 125358956118106) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 7674728317161321299980) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326231) (lf 7674674288259443916838) (lf 3326231) (lf 3326231))) (node (node (lf 119857371824266) (lf 86869740535838) (lf 119857371824266) (lf 119857371824266)) (node (lf 12819325099) (lf 124807724097604) (lf 12819325099) (lf 12819325099)) (node (lf 57731139018789) (lf 7969849201842958352398) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293529) (lf 972880879913992252) (lf 3293529) (lf 3293529)))) (node (node (node (lf 172037) (lf 11678031918) (lf 172037) (lf 172037)) (node (lf 95668787273862) (lf 963865986091106350) (lf 95668787273862) (lf 95668787273862)) (node (lf 7047159881) (lf 1022431475763118118) (lf 7047159881) (lf 7047159881)) (node (lf 16040706222) (lf 738672808569372694) (lf 16040706222) (lf 16040706222))) (node (node (lf 112711552835723) (lf 125351842578439) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 117660227125306) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967751) (lf 6493920523659648335884) (lf 131405666967751) (lf 131405666967751)) (node (lf 1024123) (lf 846764697184600096) (lf 1024123) (lf 1024123))) (node (node (lf 810731505810817156) (lf 112157702848540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 981896874993287244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549287205720621080) (lf 666610816484802574) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3227943) (lf 7231970450385677025328) (lf 3227943) (lf 3227943))) (node (node (lf 52229017165839) (lf 918821193724297246) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685099180) (lf 124809334849548) (lf 12685099180) (lf 12685099180)) (node (lf 108203214782563847118798918) (lf 990874391325884436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359079) (lf 1044939574134685758) (lf 3359079) (lf 3359079)))) (node (node (node (lf 57349) (lf 8926314550) (lf 57349) (lf 57349)) (node (lf 15637749927) (lf 12080431156) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1022421581634715708) (lf 6107553867) (lf 6107553867)) (node (lf 679987) (lf 7674692293861860409366) (lf 679987) (lf 679987))) (node (node (lf 113810124972175) (lf 86869740339228) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403519221927) (lf 102262903799866) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858316945) (lf 6936696424625011425292) (lf 114912858316945) (lf 114912858316945)) (node (lf 115457101795695841518534718) (lf 8560226086891635212320) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 963857191877664902) (lf 117654589980700) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002839869819446395028) (lf 963883578411368526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020867820241098) (lf 7231844330904412749838) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3391803) (lf 1044931877553291312) (lf 3391803) (lf 3391803))) (node (node (lf 12819095695) (lf 981871587702292510) (lf 12819095695) (lf 12819095695)) (node (lf 12819218590) (lf 1022413882368851988) (lf 12819218590) (lf 12819218590)) (node (lf 893027) (lf 6936723450620822208532) (lf 893027) (lf 893027)) (node (lf 3424627) (lf 120959567380550) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1646727) (lf 15301640197) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 98964368916532) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386436) (lf 124807723860036) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007157) (lf 120956346155030) (lf 2007157) (lf 2007157))) (node (node (lf 5435957261) (lf 442396) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672361) (lf 13825343566) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 7969822179145682452492) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 7010609514903689986084) (lf 3326221) (lf 3326221))) (node (node (lf 14563877015) (lf 6641611579735509680158) (lf 14563877015) (lf 14563877015)) (node (lf 1405154423445192728) (lf 981902374833176662) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1810649) (lf 7305703364793423233038) (lf 1810649) (lf 1810649)) (node (lf 3342663) (lf 7674701321951836094524) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 112161729380396) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 1022431474689376278) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1958059) (lf 846758100114833428) (lf 1958059) (lf 1958059)) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 86870345105438) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 837765193840148526) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963883583378350214) (lf 1022413883442593828) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15906480301) (lf 1044916484390502420) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624270987) (lf 113257214492679) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 981902372551442486) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 6124958620587021942796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023609) (lf 792721501656055840) (lf 2023609) (lf 2023609))) (node (node (lf 14161191059) (lf 688156) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 14630764634) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068102) (lf 990900779068473356) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3522847) (lf 7674692302657953431590) (lf 3522847) (lf 3522847))) (node (node (lf 18143888187405) (lf 10603888670) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504349) (lf 1022405085738827788) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307766132933) (lf 7674728318260832927758) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440987) (lf 990899682912272446) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1220741) (lf 963865986829303854) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 95665968349230) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 846773493613166640) (lf 15638012103) (lf 15638012103)) (node (lf 13577312605488510992432) (lf 747680007824130070) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7527046280383705464964) (lf 8456634375) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 12483166266) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 7231790286609372577804) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056411) (lf 7674701306558673305632) (lf 2056411) (lf 2056411))) (node (node (lf 98966248267908) (lf 963883575726948380) (lf 98966248267908) (lf 98966248267908)) (node (lf 103915996995749) (lf 981896876469731404) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 6789077437138304417806) (lf 14564384969) (lf 14564384969)) (node (lf 3457327) (lf 990895283926171696) (lf 3457327) (lf 3457327))) (node (node (lf 52231030431767) (lf 927828392979054622) (lf 52231030431767) (lf 52231030431767)) (node (lf 34638576148511) (lf 1022405085873045518) (lf 34638576148511) (lf 34638576148511)) (node (lf 62129454243941) (lf 6936696429023057936404) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309929) (lf 7969930296323065118788) (lf 3309929) (lf 3309929)))) (node (node (node (lf 598023) (lf 13690830853) (lf 598023) (lf 598023)) (node (lf 12416589993) (lf 918833288486420532) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 1022435875286089788) (lf 13893214411) (lf 13893214411)) (node (lf 2007251) (lf 7674701301061115166742) (lf 2007251) (lf 2007251))) (node (node (lf 6420178585566483398790) (lf 94564845453340) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 117661435084876) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 720652912501719052) (lf 14027432081) (lf 14027432081)) (node (lf 3514795) (lf 120957017243680) (lf 3514795) (lf 3514795))) (node (node (lf 2214797335) (lf 119853613269020) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930791) (lf 1026933971584057422) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364451415) (lf 990879888481452046) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522875) (lf 990895284463042616) (lf 3522875) (lf 3522875))) (node (node (lf 18144022470681) (lf 1026907584915603486) (lf 18144022470681) (lf 18144022470681)) (node (lf 13624713411) (lf 1022424877485293588) (lf 13624713411) (lf 13624713411)) (node (lf 909387) (lf 990888684977258516) (lf 909387) (lf 909387)) (node (lf 3187075) (lf 120960238469200) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646725) (lf 1089638) (lf 1646725) (lf 1646725)) (node (lf 26941055082509) (lf 13690830902) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 124809335324742) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852564565) (lf 6789140497428692369440) (lf 7852564565) (lf 7852564565))) (node (node (lf 9731956877) (lf 117653515976732) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914660876304) (lf 14630469716) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 64327403610181) (lf 7231970430594467725324) (lf 64327403610181) (lf 64327403610181)) (node (lf 3260687) (lf 891802892481642532) (lf 3260687) (lf 3260687))) (node (node (lf 12416458905) (lf 783713202218582046) (lf 12416458905) (lf 12416458905)) (node (lf 101716906541208) (lf 117656066506838) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810593) (lf 6936804512115580141582) (lf 1810593) (lf 1810593)) (node (lf 3178833) (lf 8560145037491505184828) (lf 3178833) (lf 3178833))) (node (node (lf 12013854883) (lf 119858310889516) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 124804636852246) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056363) (lf 7969849205141493235732) (lf 2056363) (lf 2056363)) (lf 98959536390151))))))
set_option maxRecDepth 524288 in
private def p27967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x445e22b8feea22b00fc02091138d0e4022363c6b70d8d3fee1348ffa85270a4c301511189da157c2a450698d8a1fc683487f08efb1f443be4dfb8abe1b3a68ace051a2a067c7634d0b807e00f402187559bf63aec0cf8d0a8d971b2c3aa51018a02440287fc3290ce91eee11e8c3a816b01bc87f80b48ef71eec3ee877a8f6b1f443da510f933244361e68a7aa21718ac2db46e78fb61b9c03750df89a2437c03750e580de439410551098f661f743f450d783ce435c29a51078f1e1c3e3ef870ea1df05fc87747d58fce1f5432c510580de1b9c3ed874305f92dde5bb8712a203440409991038f221c163f08704a20310bc29b50ff8dde1b9287ec72503d11c063a387ab0e0143ee08b8146a1e705dc0a850eb883a132251fd0eb21e628fa87cd0ed166543de3468695155d1d2e3ee874aa1eb1a043ebc7dd0fae19623c9c7db0f251be63ef86f8a1af1e4c5bbc7db0e492d6e5ad90d716ed2d6e2af856916b543b68768ac0a1e70ef455746ef8fc21bba878c36306ed43be086808ca1db0f0454750eb87820f1450c50e9821e0232873c06f041a439639586e48dd314dc03786e90f29437e86f86e6a1c710cc0b6853709a643863c990df8fb61e0286ec04f05e1436e37e872d8fb61cb286cc1830119066e336866321b106660cd80270331436629d8522a1af158c5aa475f9fde19ec2ec86c28a9f0e243af854ea1ab13bc1f28418a1a70914105475f8ebe1d9c3d2501f8d7a407a868c7670ebd1ef63e887bca0df1af41e0906e8fe31fc43aa86d18d721b443278384a19f403c3f150cda126180a839c58d20e5432e346862b0d9d432608180e0a18f102c2db50c59c02068476150c388be1252860c445011942fe39390bd8dd201ba3a7c7db0e9d1d4e3d587528f3718943cd50bb8dc21b3a85cc6250d9d1f0e3e185e68fcb13d401946dd8dba1f92810c4cd0c811b8635d87f10fea1b8436e87e30f3a408284ac0dd09891e6e35d8527212a1e6c36786e10c861f8c36150b78fe61e6a84ac6bb0a9615242ef90948dab1ae436a50b58c621b52859c1431cc5191e34886d28a4f1adc3f887f50dc21b743f1879d0a9615242ec86470d850c2e0908158860f0c2c04183068a43149c3338520a16318cc35c869107961b42857c46b08ce00ca856c6b90d8641dc855c6b90d1a18ac36845bb8b1a16ea854c45f21091b3633d86cca14f164c11947c18bce1f8c3f987c08f47163c3308ff1205a095c2d646df8dbe1e8a852c6152147158c35c90a10d861f8c370879b0fe2401a850c56308ae18c435c86430c8e1b3c8068546a13f1f9c3ce509d81460644236803288cb11942308032a01b40343ce509b805e065a1f3c0a307ce04a401942d385a60c3284cc5bf0b71425e83a87f6a12b193436750938b22164c01950918d1e15a4367508f8fd61de63e88778a11b18342668451015a11e2845c63f21131f943f387caa10f3fac3e450858c3e412a841c62521031ae4368507f83fe08e283ec0dd04ea0f44176507b84ea0bb283cc58f0c3a412a83bd0690fe141d63ee87ba8593099417a82c8a0e7102c2dd507182120c32837c317070941b6134831707191b3e35c86cea0d71e6c834c7f30fc51cfe3e8873e86ef0ddc03787510dd31f1c374506787ba106a1adc04104a207dc111435186a219841ad423180a6094c1698230817700f415080ba823f03cc0f1411d823e047433a5065863e0e6a831c03f0d0e04fa830c43b096e138276ec6690ce6147a766d0611d9a109c7694ed79dae3b7421a8ed29daf10dc2198ed6a0c310a42198ecaa0bf00fc0bd808ca0bb10fc822505b8d120d5282cc1f70441415e3438354a0ab014c135826d0465414e75e842b1d8d414612982510561413e60884271825413621c843b0929412e360826f0c05412622f8602817f00f4155848d017d41160299044a08f014c12a808c826f046c0bd8136a08b08d4018841ca08705fc0f7504180aa10fc046503f85420c3a81ec37f20771a1c1ac503982360d2409b5037a06202f430f82b0a06b0e3c0ca5033820e07ba818c03d017540be21f84491d951cae3f0872aa053014c814502d84a2014c0fb8234a0570b4c8135029846a0074046502780a6094c11b4001801e0014000806f081a1b8c3b8c7df0ee1409626e808c8d971b843f186caa0471adc3aa875d0dc21b7c3f187a3204315242a586470bb21b2a80fc38b0cae153280ec6b90d220f3436b501b8892023280cd0190d961f8c37087550fa60e142f18658a033175c2ed8659070a1f5c3ee8758a02f046409e4ffd8d7e3ff2146c28d0bca11ea80ac6350991404e34c853f0a3d40460c4818d0065403e3f98754a01b1b743fa500b882e00ca146c61905193fe62c586810c263fe2804c31f06b116ae2c785aaa00f1ae431884570d9e19342a341c38286070a802c6c90bb60e121fdc3fb0065400e35f84ef1ffb11a42ab4ff78cfa185c1d586c48eaf1ae47fe86e10fc63fdc3ab86dd0fea1b4c36a86430baa1b127fbc3870c923fda800c7f51fff1f9c3ab4ffd8d721d543f883870c9e1b4a146c0ad05193fee18a83849ff308242ce4ff78712176c3624ff58d721e6c3ce86e10dba1f8c3fa86c30baa1b3a7f9c6f90fbe1dfa7f8c32504693fbe35d84e70a8d3fb61ee84390d0a100a7f5c7f30fe12d7e311862716bd3fa60408087061d) (q (ReplayFast.packedGroup 6 0x4562811c3a7204644ea8d3c617075e0a228d2c17102a1468e10e85aca343425c88d519f8b1a1a543eb519d877e2b628cdc5270da546661d6867d0d8d1d862eb86c28e0f1d843838130a17f1bac3f141e3a17e078a56bc601056929de18b83869493292453b839f15ad29261d683a71491465e12a8236a19b064c0c88397219946562898fd6a3270c7c1aa51918b02464473ace75035e36aa8c8c5870b023b6a8c7c17302a1463610e918b8c3a16ca8c4c6350c05461e2728504a30b0e3c1ea518384de0e6a8c0c31f0ce945fe3fa86dd0d8545f6307917b8cf21b0a8bcc26f20c945de04c9030a2eb139c8b650c788c6431a8b9c3e107fd3fd67fa85470bb2177c36190770d9d45c634187d6a2db19ec3af8ff50a8e1fd48b6516f9fd6151c8b6c5df0d9d45ae83b86c4a2d307ec10f5167825e0eb428491658d8a1e2e3c587eca2c70f7420c51618d8a433c1c3515f8c1e428a8aec17b06fd456e20484c0a2b30eb436251578c360ff42d5515584ea0bc281cc3f12071454e04e80dea2a304848a7c17502a1453612f837ea2970bb41778273046945263a386e4a28f05ec09d514584ea0e6a073c09d01cd401e3089006a07340e47f75143843a0d4a8a0d06b0d8944fe30b86c48ebf427c36e875ea27b052438786daa2230274864510b813a038287dc4d508be1302877c6150d85438e13483a70d8a434e8678388a18f15642ab506d84c2174a81fc4570a8d40e628287890f3d40de090815085ff1b943a382fea06b148428f84f302a1407e2778556a033183c856500787e21662261c5f5098540161ee841c8db31b6436d4fef88a63fba05ac0350169153e35e854e9ff71adc80c47f38d6e4012235c02108d51f9e229901e8ebf1adc3af47e1807a40da3efc0fb21c51f7634990c68fb7158c80345b98b1a16e23ecc6bd1ff51f4e02490fa8fa3163488547cf84be43ba3e3c6b922211f1601c90d28f47014c3d142c98c520b223e1c3bd20d9191e35c86468f7f05ec81c47b7812e40d23d8c109207d0e2635e83888b33162c2cc4131806e04c22dbc58d0b6d083601c820c841f00e4107420b8072082a1f9c03b07e50fd601d83f4816700d405940af806a02ba058c035016105260248148828f01240a341458092051209ac0370269033602380cc81a3011c06840cf808e033a069c04701a508b6025822c8457012c11543f780760fda117c04b045d04ce01b8132881f0134207440d809a1032208c04d08211b4e35c86d28f5b1f9c3d846eb8fe61baa3c1c7f30f6d1db63e3876c8e731f1c39c472f8f8e1cba379c7c70de51d163e387448dff1f1c37f47758f8e1e0a3b3c7c70ee91cde3ed87368e271f6c38947078fb61c1a39ec7670e791c7e3b3871e8e371d9c38d478b8f5a1e2a38ec7ad0e391c663d687188f671f443e147ab8fa21f3a3a4c7dd0e911e263ee87888edf1f743d947658eca1dba3ccc7650f311e163b287848eef1d943bb47a78f561efa3b1c7ab0ec51d1e3d587468e631eac39840178fc2005a3b5c7e10ed51b663ef86d88e671f7c3d346ed8fbe1cca32cc7d90cb11bae3e986588bcf1f142f3406f8dda01ba372c6eb00dd1b8e372806e8db71b8c03740178db6005a84cc6230b1a426289dc567078e0e1c32b86b90712179432785e10dae1e763fa87e70f3a151a85ac6b921690e1635e8384871b1af41c643878d7a0e1a1c5c6bd07151b0e35b86c28d931adc36446d78d721b5a2a5c6bb0a95151e35d85468a931aec2a4454d8d7615322cdc58b0b3516762c5859ca25b0154896512f80aa44ba879c05121e5432602790c8a1ab015486a507f80a641fa05dc1090175419e02a9066a0fb18d483e430b80a20c2a848c631212141963609064a0b3094482c4137807e04da82ec25720b902fe08580be8467014c119423580a608d211cc0530471107602a841c88430154210441b80aa106a20cc0550831107e02a841e846f014c11b4221808208827f8c0531fe1155e35f8556818300f406040bd807a02f2101c59304050fa62c883e8827b00fc09e4139807e04e2071c04f01c5039e02780e6a02f00fc80b415380a2054a0aac05102a90566028815882af01440ab40e5809e039206fc04f01bd038602780e0818700f4061413b807e04ea0a8c05102a104fe01f813e8b5b163c2d645b18b1e16c210fc041043d088e0208222844b01041124401808610021ffc04307fd101602184048807010c20144078086101a1cdc6c107353fde35b8ff68b5f163c2d745b38b1e16ca04fc04f013d2e2e35b8b8aa14f014c8534fed80863fb236cc6d9002d44e603781310e0a1b9289bcb2f145e0bd45015135883a16441f2867484f317ec13c82770cea44ce27884f3006544060b4803b220144c67858f2f06c6390a2dcc62b0b71027e08284b5013d44be259912d87c6106a04fc09f01c144ae027805305d544a689485690ade274a894c9bf224f15b45aa51258c2608241444b8b8d761ae45c55123a24643ae02a8520971b162c2c68b8c96ff1a343478b7e947b18cc3158a3c88d700ac23590eaa2471a64290852307ca106a890cd111c02067c761511f9c36067c6934e0d9c2634dc2528e0c9f4f366c7d684a51f4d44760108023032d1b2e35b86caa05340a4174511b8b1a18bc34a82290b7141a635b9068a23319e430786c58d6e1b1239dc7d10e75) (ReplayFast.packedGroup 6 0x40c2943c2c71e154a16192827707354a0e2d9825d0b554a060c78150a4ff187c15b527d8d3e1aa433a527b9ac238cc0dd8ec4a4f304048a9516d89ce158c8b652778d22420293ac02d044549ce8b586ce8fbb16343ee5271a0d615322e4c2490b9149be0ba8156a4db1e0c3f1526b89de147a934c213145137ee3478dfaa1fb1b9c87e52678c3a0ad2932c26f07ae0e6a931c0f505f202bc3778740a46b42042f083848cb31ecc32c517ba2e60ffc1ee851ea1871ed43d05009881642442b487f90efa12ba50fc4d521850876304917b0439070e1e681c2843b182410e86c90d860e9c33d8a1e843b182410e839d0d9128a618f900906a605ec09c421d8c121b243619199075e19dc3218a0f13ce1824312826f20ca0eec84087f90f5648d42de863f05e628a410e861d056148d691a821d145148d691a8a28a4c33fac840525f8b7e166292ec6670d69496e1d388e2a4b319f41d086c4a34718748d151b98d8246e2355c67b0d851a8635586a10ce9052e01680270296481292bc11d246d494e199820a824b0554091c125024619d2928c09501fe40c405e875b01be436e22f863521b5493e080924d839207ba924d2330db5491e28081170269490e2f485f50931127e24f85ef092d120e24984830c054906190837ea46f05e409c422d8b6a08b291ac61d0b59412620183ff0c364122919c70f0dda051411581ad0576037a918c03501ee1b6a28bc517083948b60cf8132a4570d2409d521b8d1216ca829c7770e2d1d9628083db07e5131e04080bc8987130c2634747809a012473542fb8dca1d1c17d45c9809600e40f99053045a1bb439486db0b92083237bc3f30eca1bda8f1c08723c548660a280110455470621f841ea1cf17a42fa849aa1b7187c8e05053807217142df90e69d8f04848794ebd8c12486a75dc42b0dcd3a06045830c89af05a408b85130291007e762801f1d2e3a040888ebf085a3aec0848cd90206355491584271d7a135c7609237245a4012740d251003e3a5c91b804324823afc21384351d7a3b1c13090409a171ef432c401f803e336492384231d8e414c21a84311d7e3aec2449230803f135c760801f1d8e10d4919401f803e3a040209237084609749278ebb243248fc01283dd24920232068c1fb0445023e1288232803f007c6e092372495007e926925304fe48dc21192431d86007c74681f3249e3aec685808f1aaa024416080d12082023475e8025084e48d2068c4d71d82019c03682630aea3a8c75f83332456082c86d80d0811f135c76092370846013c86085751d7e109c75e83dd0ba2100a00fc4d71d8248dc211805304ae023400f8d0b084a10b475e8ebf1d8a107420d850d0a32128425c8e29011e3552921d24d24a648dc92181f31d1a014c12b90c124a1490e926925304fe48dc92b83331d46098c9278ebb2486430292bc06b00ce01b410587310e161bd492ac131001602ba921c06700da108c02780251aaa100c04885952485493676384352499494e21192471d8e414c21a84311d7e3aec1ee84df07fd494675d924f885a49369208ebea497046c09c52499d7a109c26f8ebea48f135c3568ec0a48b14ec0aa5243815e083439886f4a483135c76085751d8548fe2d28402a47b12e420d52359d7e12141ff44d788523af402a842f1d7610cc75f84371d8e48dc033842320ce128425c8d55247a11c424484d719b24304048825704ba09847468e811d2e0b0413f922f246a02ca91ec4291d7a10bc75d8423246148ee04b80bca47302840cb5237a46e3b042178ebb08523af41ee842307fe48dc760842f1d7610cc75f84851d8548de29e85811d7e109c2168ebd200a3aea91ac6ef0df548ce2c08ebea3db04c48f68146a4630f741ff522f81220342047c06b00ce06f43e987150dfe033c047809119b202f4245848f1d7e10b475d522d812201ac033850d0a3238a40de80cf0dfa1c4c0a387d3022a04e46e0522b8846128421390671d7948a62d184028eb7025407f80e08da31af491487b30eb61fe436852298c961954913d081244b40041c252238132488608580bca43f44cc902851f029e402a90ec2590445486e84586c2a183010c86052198b4a101a90bc4ef0a4548562ea9080a42744242cc521181de03b474c520f81f603c46a7520d806e00ec01c8dd0a41710cc64552098dca1e9c2e6520797ee14446445205a266148a8b3c67d22cd480e34690ab212e1f42900c6690ce6148a802c439200947fe0f9820aa3fb0a7411051fb82060c128fcc3ad11b547de8d883cd151947d61d791f38c2e1b228f8c17d027d47be33d91b0a3db1c1438851eb812e065a8f4c09d032d479e31986d6866f04bc19b519f8626467a8f2c3af227f19ec89f51bd8c2246f28f1c08106194786229847aa3bf04bc28451dda17a477227cc12909f200ac0cb51dd8f2a14ca8edc2790735476630a86c8a3af177c2a351d58a4e47428e9c081027147463238a8ca39f0824340859a8c8f0f3432351cd8bca0e328e5c3a10fb1472633d86c6a38f09ac15a51c584d60bb28e1c6890ce947061358602a37f139c2a451bd87e216728ddc21d06b146e618f827920c946de1c88674a36b1d0c8d9c74f06f1450e3449142a3631b0c83b86d2a35f0adc24785b2a35b186c8d5c6890b5546a604a803294d319f433d8a68947718cc51d51598cfa))) (q (q (ReplayFast.packedGroup 6 0x108c0428115004e144c98d87710e1e4d2c14784a1094a4dfa05fc0bf26a912de79e83f78af23cfa1f6c02d00964d5a0c1c5011e7a15d479f40bf9bb600bc3b48f39087e4dec79b83f7085a3cec9bc815d085e3cf400d8115005e10b479d8f41087e416c74a87232082060c3888517004e00b46208c4507da33a405f853d096612dc30182970252049c10f91c3044114f600d9041087e00bc29e43ed81220fb2391c1b3085a3cec033815d020a042c6ba8ce9033e02441f6872303c90fb60cf80670dde1c1405883ed2459416e0c0810f26650fde3b48f3926f63cdc21f8ddb02ba012401b936d004600b41fb9371010203a436d86e70e1e1bc4359905d1d2a12ec087810119d23cec6ba931f04f6087c110832320b54dc60ae8049006e4db400d802f2082060c38a93712179060e0c08e950306417608a8f41028206cc99381450a1a4174898537183023a5421f80fb01da3cec6ba84b90a7b14f420c43f78ed23ce49bd8f371bb63cf49b8937d0b2a140421f815d005e4e041fb876b0f2210742868532a703009c23880bd19d211d479f857b1e754df6280815d009200dc9b680e90dd14de691e8d74a6e31da479c937b1e6e376c0ae8049006e4db4016822306560c8c9238709217a415c00d80e9208200b41be82228ed3376c017937d26e23cf49bc83f58a260574024803726da0454013802d07b614049c192470656088c2ca83f50ed21dac3b8870f27021b8a9c1c51300924db408a80270e061c243b8870f217a4e06206828f01d21284064937f835a4d629bec42526f63cda829d053081d4dee017923ea6f348fc79b531b82ba01249b680270892111479d8f3724624c6c674536da6da3cbc1208f0b04764dde0168234a6eb049c0948674a6e7060425d53718aee3cfa9b7c1c924a11db63b6852ea6db1abc11d802d1e86090c9ab536b8a223d029b4c2331e154d9e0f481e7033e4cf46744b77a58a2ddc0f35365888a100a9b1c43f08394d8610f929704454d7e24780bca1d3008c00d844121d14d7608380bca6b7041c818535981c235d29abc2351e154d560908e42a6a714049a8c3ff1e6d4d3e1ee843907fd4d3607b847501614d2e213840ca69309541bf53478bde13229a2c1c702ad4d0e04880eb019d4d060918152a67f1c8c0f4533d988231140d681af24a235d299dc12102a94ce604a80ff01794cde3ad83d1256d208e12e9040903f208c40f808ca66b025c3f0531582364c5275dc04d1d754cce00d802301194cc60fd832880330064010808ca0c7418c09c434b823a04e219ec34b067a19d2997c4270946133a92ac6ef24a91ee63ea87b90b75418e831811ca65b123c1ff532b8d321072994c33d04454c9e0d992c4a64b0d1c09b40998132026c301528b895206dc067523f888a48fa128c25125154bfe01b92fea64700dc0b4843325fd244e48988ed0742259a990c1d722a54c7e048847501654c7607f9030897700f4083808c896b12d425d8602897f0f8420242dd897a12fc30142d185a20b74301531b884602143b4876508e202f2147c513028d0a1e14385db051d4c6621f912ca62f00c4111531582fa04e2989c2330052037a988c23d03e6083a947c0f9251d406e088901aa61f0ac415b810901791eb62cd87ad0f714c3609e8139069205f435a530b813a424a984cbd911d14a8696f92a0a21f013c03882f1061930866108ac315220efc4d64c21a21e0f041e3898c97b32f4c6108c51066a2f62983c0ed17914c1631d8c12a5df14044a552eb97a205a460a4c2ba5d631e42168c8a8f774bbc3dd8c2aa6070cd48ff530182da05945f252ffa17a1c2409952fd81fe025406f52f78bf619c42c785930cba0ad415892a325ed4bee85e875106f14be62c7859324394bde1aa8222a5eb163c2c892e4a5e705c408c813897a74bcc5ed832f17a54bce198833318454b5e28092d6a5e3122c05e52ef8492090c60e52ed807600e461252eb886a10c463850e583e64392974c17b24954b9e07980fb176149563829254a5cb123c20252e3806e00ec5ef52e182060b641864c4f989e2ea40cf8bda989f068462752df804201c405e4bd78be617e42608bd717d14af6332866f0a3e17cc2fc84c117a2304c6088c15257a4b5c60c52dd86924a925e0c04b008e2f0295bc09501c541468288234989f068c5cd4c3b8c764ada616cc2d189e08fc61d4c2d849a090c61652db8e2a051a5ebcbeb17c62f5c5ea863b17c2128c2da8b62a5b3321c31d8c4ca5af128c2878b4aa5ab05cc0e781eea5a72f742808c64a5a305e409f52cf823604f2966c91b123e0fc449252cb949e29541f88a4aa593109c37152c788824ae2952c58f0b264a92962c15f028d4b0e026804917e94b06332866f0a454afe2c7859304ba088a95ecc0f0a02305295dc097098d4ae62c7859108054ade16082faa56b12142208400a54700fc951494b8b1e253c4a685bf12954ace2c7807700ea174a958cbb7033e2f9a957d29f0d694a3e373928ea55b452417c52ab86b60ba2954c25b05654a9e0c6818921254a9612d8222991f3204647851317fd4a8e08d92a1812e424a94fc58f253b022404385d2a3471a248d1529b8bd217c4176529983fe0ca294bc61d0b554a561ee84028edb1db43ca529388d21312948c51b0a3a19d2947c72503cd4a3612a8234a51707dc10f52898212) (ReplayFast.packedGroup 6 0x4d679f8437006e4db4017813519d203cc142d0bd0f2a14d205fc027017e33a40838716817f02fc79c84390036390c02480931e860ae479e84370152376c01b936d022a00bc1ae8f2f02fe4ccc07481010dc64bfc6ba86ef05090d7679c8439086e00dc9b68115005e310c61f81d10a0613ec9a984030b2a0d7479d84851e7d0d7602480f724621b9438787a70292172c2e6835d06c60d9431187b883a304cc8818532817f006c721804901263d0c15c8f3d086e02a46ed936d022a009c01783f5017e135c388870f0e0a04cc79f935f19d248c479d8441090a4d4a05fcddb01263d0c05482b91e7a390c024801b07ea10dc01b936d005a1bcc3788ce9017e35d40e88f3b094a03c4208877700dd0746013870a817f00b40498f430de6006c72182b91e7a10dc0548ddb022a4ddc7859131017e0dac79a837f03a20cac3ad813109421c0c3b884108de300b40498f430de6006c72182b91e7a02a46ed872304661bc407b80eb1e7635d487482e102fe3cd41b08f2e8de301241fa8437006e4db401386db0ee21c3c20887d3094206b437893588e47006c721804901263d0c15c8f3d086e02a46ed803726da045489880bf21d20dfc79d832b01ee44e2379c5b526ad1bc60de8f4087eb10dc01b936d022a00bc04280e9020e040475d92ff19d235d43788285a6a6024423880b08037390c02480931e860ae479e84370152376c01b936d005a006c79c8513050a3a541fa8f370de603a40838101021e3aec36d8ce91aea3cec37e8771094a48bc20882bb0b6a4da21fac2b91e7a024c7a184370152376c01b83db07ea4e0c775924706560ccc797817f06fd1bce3798f3b0afa3cfa385c48901791bce0498f4305723cf40548ddb004e1bcc3858ce90e2f4d7c79f470b81263d0c15c8f3d009210dc054936d022a00b4918870f029208d405f46f3809210dc9b680271e7e4d7c67492310e1e1f4c1fbc1ad03dd0a167a18f3d086e009c0cf865907ee33a479f844d010a4d7a00dce4301263d0c15c8f3d086e02a46ed936d003610ec21c8f3b1e6e14049b58049006e3104622852f23ba1e3c07b80f10e1e0a121fbc03726da00bc0cf8ce91e7e1c8c09a91dc8037390c37983f71e8206b415c8f3d01520454011801b0a2206cc0de81bf02923a546ba8f350202454c17080bf01191bce0498f4305723cf405487170f323d0428884370a690fde72182b91e7a02a408a936b028d0ae605480931e86376c01b936d022a00bc1fb8e9505723ce421e85811e7603ec21a86f30242067c7218ce900924cf436d870f028e143420e46f381263d0c2c08f3b086a0fdc74a80a91bb64d5401b936d1e8203ec02481b303c51a8639381e485730ae42c08f3a8cb3067c6748f3f0b47042c97843ed83663d02196c6a70d3a048a15cd36d01263d0c0548ddb006e0fdc74a80fb1d761c9409093671c850a1667487d31aea06b492840a99bb605940b484b71d29024e6ed8023012602a40b281691d2a47fc79e40bf82e605fc89840a9812602a405f8eeb1bb600bc14282b91e7a140479b8f3f088a4cb215cd36d022a1c2a142c0bf01521abc6ed8eeb1e5e0d4419988ea81271a946ed809302d2059c79e86b31e5d024e67480930152376c08a8023003600bc09982b901d2019c07980f701d63a5479d8d750892416c0468f3d02e60a14721870d0f32144c29942b999d2024c05481151bb60fb49b6802f25fe108c15c8471065a10bc9a8432d9bb602a46748093057211c41f6811526da4bfc21181330e061c3c0178f3d26a2108c0178c41188a10942168f391e76145c82d81231d2a390c359905c85730fb408a81330e121bcc6208c450162003c0488d75024204a40938e4305721a8479e42b9822a4db497f8423026600dc017932305723cec142d23d1e71024e1f680a9017e3bac6ed803726da04540178c43187e310462287531e7a05a4280850309f63cdc79f844508060ffc2d18471090a3cec07b8433217a1b8c37380b50e121bbc3c0828504fa04c4058832d012604a409386750d1619642698627099d1d4e05480bf1dd6376c9aa936d022a0574385c6b31e5e0ccc098870b0ea60de229ed3271e8102a605f8eeb1bb602a4096812f238648846748f3f0242390c3b4853d009200dc9b6802d005e14049a98f37090a100c79d859501ee10cc371872b26224d5a910c0270046041c05e91ff1e7a140479b848f1e7d47fe2259372a38704b401b936d004e00bc74a819f19d23cfc09087231c86012429e932d1e6e470c79d842d217a1c9c9b351c38216122c91187e0826b14049a9848f1e6d02a66ed80270242390c0548e95033e33a479f8129024e04d479e8723238610cc2178f3b1e6e121491051c382ba012401b936d0dd11c8e07480fb2476122c79d41359882311435040a99bb61c8c0908e43017e3bac79f80a9266604d43b4c5791e7904d60878f3b01d20574024803726da045421990bd0e1204d419986af1e5d02a66ed80bf0e460484721876919d23cfc0ae80491dd600dc9b68115005a06040bf8f3d1e5e0ccc09a87090e5e02a48ff9356857310a49c140a9a6da02a485e84330afa3cea157c2af0be20ae23b4c15d1dd64db408a8027004600b425d8107206205fc3f0827b1e5e09ac19981350e121cbc8ff93688e474d5429ec44b1e7a05a42228f37087e3ce41ed84491e76)) (q (ReplayFast.packedGroup 6 0x16f48d14189a18e06340c487e49c830c84720512589ce115c2a64e4184da44922d6c45f1c81125e24f8439092d111690d84450b594e361f08444a71713742014445888a0ffa9c4c60b0c0e2d0a8ddc68923754e1e38c81aaa70b02b430c828aa707021c04083049d6b37d4682819f1d694e0630c87b29c57097c1824d579aae06f4715537f9c5e06f46ae537d9aa6389c0de8eb6a2f3069475a4d839abe38c40de8ede9aa3354472e81b71a8135460d981af1b1d34fe69f8eab1c4a06f46a84d3f9b0639440db8d3e9a5b36bc6e481bd1a5940861d991789e63189c8104e4189aa1312248cf31036639021fdc68907f5120624084910c05430e33f83f121864dee2739370a6f31a642915377a3c64c7a663c1a10346331a9b8c4530a994db604c80bc997306840d18cb8a6d74c3c04b82b6a6d31bac3d750c3a18616729b3c45f0fcd4d6608480c2a6af17a42fa849487bf0f7c20253558c5218fa9a9cd8d1d6a06bc72d43fb8c3616ac1fd85aca6a3085c019509b8056426a9a5c06f0f0a133a99ec5ad0b6210e41ee861b07fd4cde042808903dd4cb6085835c8f071e0c3e4532985d20b9c31a910aa6473fa498fc10d03dd4c76051809709354c6e7b78de90a023da2981c4e70a994bfe028804f03b54bde088830ea1e73b748798528a5e300bc09a528385e2040c18743fb842e0fea84ac5b32506087a7a8cf511bbe14047a547e78c6a42522f3c4530bce1ecc86887a10fcd1e766fd84ed0abe1e72962c09701814ade13a906481af035c261459b8c1e19e42cd52a188de00ca94ac4f508da155a945c463210944961098202a04b137c812464d84ca44922a7c5670daa1b4c2f085df0c9a153a0e2c6330ade032c0e286d6a4ef13bc863521d8c3e49fc90e82b4a4bf00a40168196a4a700a4136930e8f5b181c2df87ad248d1cf639e87eea2d745ac84051cba4b2433c8e552478b7e446a91ec315073e0e1a8edc6c123b5433636090cca0bb182482e505b8c12416a8d7c61b235d0fce21783f283a305a40e8510f80ea443a918c5eb25ed09e63608278a26b015489a522f8102492a4e0c43313811ee621487b8a30f19ec8c341c38ada070a0a5c07b0295469608c91a4a01318c480450398cfe40e2916c62524ed0a3e0b1828ea45708f49815229807a4a823b2c4290ec908b6121822ca44f091c92951f9875647e2298c1090a61488e21f841a8b4f11042d3522181fe4cda908c25b2651483e12b8234a3ff05ec91547dd8c5a1f728fec0eb245d470e12c91fca35703c4908518d81fa483a2dcc68d0b711f4e0ae87d28fa31a343e847c38d7a1f0a3dfc03f0f7d1ec612f87b09e5f03fc7975181812a4c728b1c179249544e621c9294a26303fc95b512f88864ae2881c689231943f621c9162a1d310ec89750678872419a82cc04120b1436631a80dd05e1360e0d781b31b0541768bf92768e2f0c8c38b505ba2d649da80dc19f1bc53fce86887ef0d8d3f5680686d69e8717542ed92269e73097c86c453184b20a74187452d84b2087a1a6c17b027e0d341a5413587fe04d4201406b8a5a01ac2984f378216030a797c0950eb63c2e31a80de9dd718d48a94e4383a6442a622c04902c61b9a621c21f2356088261fc08b010a0c3a5bcc6850b592d7625481bd01a5276e2f784c493ab14ec29049c18952133a3dcc50f0a691e9e084835c8eef040c8a9476d81d60244254928b1fe6133a3b4c5f70c021322245c10b091648ea3a9c5e90bee0ac2391c7450e4d1c7e130901a8e3b028c05086028e17042c3854717864200ca2d3c4870b4e1002047c1f7011d1c360c8803287e71db41f946f38d824602378c45108ed1b9684486408cb3456418990be8b9b164433786650a3e172e21d841a8a7b14f44ea89c10aba276a29ec53d16ae15945bc453d8ad615845ae42ef82f207ba173c2ef0bee0b9a299c7f51ffe29da0e1c1c30e3e1ff480e420f841e1252242c56d0909145e10a8202892f125c24d861b2529140e8498fed07ba19d4192803287eb1fac3da859c838b0fd40e244fb8c0e497a25bc1012215121632381c307eb1c743fd43ed805600bc0ca4365820e0d7604b90308573182492c42979b563f6c2528fd4841f187c818849e80374d5400d8f3d0d3a006c79e8c41188a1a9c9ba401ba6d6006a0c1c091030502a60758ce88037006c05485871d29060e07580b0803702a474a8f3b0036058c25b41358c3616b200dc01b0236376a099c2970c05006e01b804900364db401781330e5e04d405f90bd1e6e10d47a1825704ba098c7858eeb1e5e07cc199820f0b2a4d9209ac0a91d2a310462280f701e233a49b78d7482671c543e981ad01523a5400d811f810e020c0f740a980924db408a802f02be04a4093811b1bb600dc08f8f3b01f602a485e87150a79047e08d8ddb02be045401383ed0cb24b14388870f0e0a1c8409981831e6e006c045802f07fe122408f8ce8817f00ec21690bc8037046c00d40a9884610d42138f431e723104622842d08663cdc79e92290a2e19d200dc1210035024e21d84b90831006e0498f4305723cf40548ddb022a390c00d80bf1e6e14049b581330e1a1e6421b852e817f006c72180931e860ae479e80a91bb604549b580bf1d2a04d409987030e1e0fb43e94135886e0d749b5804902690d76024803726da110479d80fb21f9) (ReplayFast.packedGroup 6 0x1d0e12282f90e861cb43738009041552060258736a88718f4a2187caa8ff17a426052138c1e484c8be547d88c6156424a5479a8f2401a871c3a7125942761e190e29bdf427481044b7839212da509c3cd142533fe6f78cfe96d30f145b4547b879a2a1a8c3c3f127121e2c8c35479a2124e225b4c3cb14f526461e590ce92ff25fc8588990938b2da44e2855f13852da62b3856d16d145be07e80f705152d3685b916e96732d3459c5477879e0f2c4615475875e0e9448754739f6606d46d65471a0ee1b52a37c56528c941be1d2906e9e473cfc6c682c11e4551b60cc923b04de0ad213ec5e504f951ae084923aa8d314046f644bd8c0212f4178546787e23992a32d141222d518e27383f10a11486e397875086df0dbc204921aa8c30e9c8b5864f22c1423e30383f1211e4e229f3c68f27cd517e31286d4a8bb16fc3ee545b82221382847d08f2759516680391090d894336348906ea13b0e5c866936b04264272a2bd37b20d64e223f8c63304d20f141d387f127f1511e026804b27f92b4e361860915a53f5631885630d9d1f1e2af8fd50f8d421e22b944688f7421c840427d84fa11eaa2ac6250ada1a3c36754538982514621e841ca89f02740ca544d8d321ad2a25c10d061d51262b790b4a88f18c43ce542188d25082a22c68f2171405606e87e7202a136420e54438dba45f2139c273273d510618986830fa91d7e36a875f0fe950fe0e684c2a87b1b743645219882a130a872c029005a067239bc23d21c91c4e3898737243150ee04880cca8730a843d354378cea4dd42a8819ca86b055c0a8869902453ce62218043009e040c79c543382120c3aa18d3a10f0d50be9bd8aeaa85b08a4596542b815a281275ec6271d79462613a9188a85313b42ae903ea84f166c884917c813703048c08f37013613123d9c4530f65153e1e3854ea7f319ec9fc5179833e45e29cfc6bf273d270607889c096bb03c45ae414b80e6052a90ac68f242946f633f91bca7fb1a349fe53898cf643ba803c67f200d473e30493888c27184c8e7521183f64842924c04b2491196633e86588a07015428152598d9629da88fd11f1dbd1e963cf87a50fae43442f1838a8baf175c92c541f8112507aa12c1fd0471508e1d088e8a843037480a541f81021382a0ec317077e0e1a8f6c11723d93cc63058f308eb31d2c3ac541b87ba10022a3cfff213e151aa0cd1a31649505e312863ca82b06846db541385620ad410991cd812e00ca2a3d1cd0a8d4f0e30a93c2a3af17d424e513b886e1b9a2a7d13b2002153a3fed0d10ffa1d7436f84ed0abe475c36b4b4d899a2d329eed3dd0fe950462b48b0aa42b18c42b486d6a0df0c5c1e08f430d8a41bc90a540f84d60baa947c3ed08350a46148829f0c05342e2c68d0b22350bde17b928ea4cf09bc9335385875e434a930c5691219032e065856f1b35434e13282f527091a261d390d327f10c161378304888b1a2422252159e8645aa2eec4e70bb941be3f185e1201e41ba2eed2150bae177493086c2a81b189482d4385862e0e129efc56727be1b3aa05c6090d85502685b930294530c7c1ac811b1451501e2c590bf22f9501620b83e8a80700b40ca5401824605627fdc3a71ff5433e312905c870b099c1d2913f219e0e129c0c6bd04ce11449c053ff84ae08da90ac6b70faa1f5c3fa87e9242940363e3900d1bf54d763128dfa89570e741c44459812e4d7222ac71d03290e0e06e81da863b17dc15a431b8c5616341e287bd07060c7418d87b308b21154255801727fa1f4439a82430455485690a86c2a5434a549508556a7fb18ac2dd53fb8fda46629fcc3a70d8d44fe1d2913e8fb30e843ec53f784a60c22760c35b05d511167608444867f0cfc33a53f5888213029f9c08507fd4fc627781d50a454fbe020803f06b14fb606e82e6a7d708a42dd53e98ac6445a9eec6bd1ffe4f729f3c55f22e94f963199080a7c71894304916aa4c349843f153e1a12e16ea3acc7590fee48d2166c0c505994f7e80691be9fe7076c04e80e28fb33fcc3ec4e81810a3a029eed3cb0fa94f6e22f8498a7b3110420353958e3a4e529a8c41b0a4140e622184069d83010c02085b2888b4d442224eaf89ce40e26ffccd71d6211d47574d0f9a1e3b040cf8dfea7af15649eac46309354f4e04c80c0a717126c9c5849c9ff70c5c33d8ffaa7a310dc14253cf89aa16229e6c7170ce94e3e272938ea797178c32a83849ff713947fd4fb78c763eda90bc53b0d32485a922c543248942563429094a4bb197c92e53c987e21bc29e3c63509894b4e9698c68a78b10bc142536789aa4d9a330c6610cd21ad29e1c4510f653fee34b8ffaa78308ac39cc7390e294efe0458232a77b10242dd53bb926e49dc4ac53b984520b222d7c61d0b5d4ede9db857f0af63b529dbcfdf0b0e3b7a9dac037007614229d9d23f0d694ec610a84028f071f743c1863ea71f16349c753af823a04f287fc02f006243fa9d6c4cd0de14eae9ba8194a75311a43f3463987e219fc2c584530c161ed43bc87b3200e18e423b53a78a023b6206ac0d502254e9609e8ddaa74713bc33a53a1a16e4dea9c8c62727214e7e31a84690c054e7604b819ca737100c24f4def9d5e067c6f75399839607ba9cbc63509814e569ba819ca7274a548085391899a18f29c7c6930fad486e0a085288fcb)))) (q (q (q (ReplayFast.packedGroup 6 0x225e44b889329791e0e548817116ae19c4a428783077a0f244d68ac3112e52f23c1ca3102e20eec2f985fb0b1e315c81682e905e20bcca5a83010606013c61885bd253e41b48608b33164e2cc4307878316c152b62cd8c3098af2d5c338865d06ae05c41dd85f30bf652b4029945918ae0bb2a56cb570ce219741ab8171077617cc2fd82f1178b013c62b417195222f140b8942d8b1e2c9c599860f05e60e7488c87eb0f562cc459694b1285951662c9925984a608d286ed4bd00a617cc2fd83d121ba52f25e2cbc5166605c41ce858f164e2b0c307867924b130c65988b5729592f165e294c318620e3c0b8502b810e07ba5c2c5fb0be640b45c24c57807e164c2c8809d023600ca620c38f076930c62f985fb05d2166c6364bd38a76055a5e2cc3114612e1617482eb03ae0f522cdc593241d05c66188b2d0b3605c462b45c194ba2e14593417196ae19c432e85c117e205c41aa8a7583aa46920b8c17114b917060b88b5718a219c42c785930cba01241b18161185e08d411c82e1205640b411d8257178a31041a98c6301de212c5398a750b8244120b8cb570b260cac0b88c2f046a40b4043813f17b105c65ab8c510656163c2c9836317e20484a2c808702e2088c5e9545983aa05422cdc59b0f99320e64183ad073e2b6a641c971074224623e6ca5d16661dbe1d6892c8b372cb45ab85fb0ce2163c2f585930cba0d4c1aa8205164e320c2de94911666183ca2c859b056a1dbc1798b310f9a50b6311863e99072d5c338865d06aa19945ab865d262a1ad2618c593057608e464183d3297630c264bc5850d69320e2c982bb0472225c449942d297a0f5c6184b578d5e52fc332866f0b1e44bc95c91390882530c6488c831916535c28f8c970a1e128c5ab54d78be617e426054d58112022c1bf54d3a95e2cc2a68c58f2271533ea678c10a417482c21b84351909482e9058c90a56b163c2c892b4a99f30142da8c1aa99b11c420254cb81124ae21fac60f0cf20fd48be54c9886210dc63954c78b264a32a62c41b18dd530ea588b30a983097c97b54bf966252c43578c7916121abc3588c9125d214045f554bd830e062c84954bba85a28c2871cac321c62ccaa21c67f288550b6a168a90a97305d4999914ea96f2b0c1de8a90a063006481854b58b1e164ca5454b3984e2e8423a8c24a8b3225c95154438c1e516283acb9f180e09fc6014ebd8582301260fc2470496307a2a5c4570a9514662c88519083929d62c78a730b7e29d25b2c6230c4e2d925c8cb9d17ee11d45f94b8fa3020baa5c2c20914091e0e2bd85bd0be617e421f84c10f052df62c78b67810a020c2e94b61965a188c2c78b270bf217ac584947915d61254265944296bf164491147838cde163c8098b67171e2e445b08b5f16fa18243c14b6796ce2e4c5b286791d792d9e30386230c7e1f343e590750dba45f45b387dd170952c62c78b270b7e2cb2a57ca3105ea2812a56c6650be617e4338866b0b1e17ac32e86b5295a15042bb8581226a4ae42608495164e2ccc57d8aeb211e2c22a56c6650cba14ec35a54ab8b1e164c14d94a984b2088296cd2d919294c1660d9305180d4fbe2df8c96985330a42cb8c74a68f17e42c785eb0b22110424d840481cb1284072530b82424c2a940c51909813be619883331df146e634393ef237149a60868e2aa4a7182485150f3a196425c9fe4ff38a7616247f9810503b540662df9202a01702940d549db8bd2276a7f9c53b0b1227540ed84b91fe540262f4934696c73f7c6d684a51fad2d1626a84c290db11448044823875a525a36cc0411045081e1038b2e89d3187410a9252840f2afc4368b3109d2081c36c4b4180a2015429442078ade2a341e68b4109de064c0c886bf0d32485c29d8051250249ac03d81750812424c35a86750b7a081c9018b6296832a341e6900b24ee2d1433b868520322d02805c677079a18548568b288db321b44d44207864a402c10344e990da13a2285c67b22d513ae275856d0ad226f2275c9d10ade2d4a274cb31162215b44d442078cd243ca055cae727122c12053c12f23761fb438c81ab014e02ac0d387e90f121fac3da867b0c2a0fc4a2c91bd22ce142c1248437040e13a4275816d0db11d2e30f8a1e86df1a3411490b107961fe43fb87bd0e960dbc9fe5061a1261afc343867509ea49a4019486d831e2afa0e2c3cf038921ae435886d011912ce21d906109c212cc30154a79ef634440d28e00a94b3e146fa85011f29528e1d28267078a528631986428ffb1a3c3fe549f89b21622a4ec617075e1b129c3d3870fd91b5e05680c11a4d151e0cf8cfc871b157c27687fd0a8e0e343fa85e10dad526e21d841ca79b1a3c2b686d6a0e71a4c839446f8d0e1afc2fc846f279945c627391708a9715942a5522582060c323e0c58b0c1e1f0488c46cb8fc61b221c5c6cb071541a69c491092379190e83486430c924892321d0810c8641a2a4cc3c12459525e30486c4a46b1a4491a54958c2219e436254938d0e023c119825506a5524612e8220a91f361c75681af1ca541ce3169072a91b11b41f4548b89da157c3478ff4a9131a0c0978338a37718548ac514387660c7c8dd92e922854e8e1d98dee8ef71afc9d144b1a7fa1dec2585487813a076aa42c687008200fc1ab54838d0e0d4c1a683589bdf1a1c18f93ef1bdd) (ReplayFast.packedGroup 6 0xf404a9093022a02ec62c8335034204c20abc037298e30cc00a872b018e0764612823d045e012c0e78c0f02ca1b9c39281f3175a067c0ab8c59045a09ec105832b076a0e3c6328c7703720792116c10304be0c3a0ecc04f04be00542c7859300824a9411091c3068a0cac13d8bad18b2069492a815d26162fca0e7c1c901c9055e141922a81cb05fc98f40c798e2163c2c980fd01e203dc6238bc7175a02ec8e18c2f18b2309413d922a802b531c388812b006e30cc025815717e6057462b82d90dc6005463880f7045a2eb200ac0151866055c5f9815d18ae00dc025871105b21b8c0748117039e0aec07487110ee6111c21d844918e631bc63c828f0a2616d40d680c7082203945e340159866055c5f9815d18ae00dc025871105b21b8c074812b03b22eb4116801518e108b6338858f0b2603f407880fb188e2f1c607825f238602ec0bf903c802b1c440ab82d917e630cc39a8773039e111c21d844918e631bc63c8513045a16d400a840e839f30cc0ab8bf302ba315c01b804b0e220b6437181170cca19c4335865d039e31cc960913518de135c147836b035a31941158c4701f20dca0e7cc3302ae2fcc0ae8c57006e012c38882d90dc6073c08b815d0fa605241b58c650456311c07c8583181d0b665f98591084608bc16c86b318f210ac637841b083a12e42868c77178e06f43e942d988461994338866b0cba0bf463941d99866055c5f9815d18ae012c01b82d903b10bf621492c117850b6637d80e90dc608bc082810f178e303c0d7943a845f1d0463841d982ae2fcc0ae81170e2207640d68c7703660dca0ecc147039f30c463b41578df605d41178c6505fa1bb46238783039e2eb40ab8bc703b20b6406f802702a1073e3768c4704be05d409586710b1e164c8e187b12079055e37d822f18ca0bf43768c47039e108c0ba8c33009600dc075943b035a055c29f8c7302d21ce20e7c78304be05d402894b9011a06b40e781d9007a303c5e38bad0e9a50ea3c1c591010a040c0888109178e31c45d691fd09421294a6246ed845e31940ba8c33009600dc2f985fb0b220bcc11f878305d607640ab8151004e2f4c376808501b20404082841b181e31c4637816525911bb60ba822f18ca17ec2f982f30f060bac0ec815702a2009c5e98c33047e012c01b8c51181e059437686e298a305d41178c650bf617cc179878305d607640a8802701c2055c5e98c33047e012c01b866518a231cc81a816909721b8c2198c7098a317cc2fc858325012f4e33280e901fa03e40708c71181e12e42c190348f0708bc632878301d203d407c80ef175a303c5e38095039e037a3c1cc33047e08bc6328175009600dc37686e302ca05a46078c73039e2f4a376c6ed18a11d062198c2b0d6631ca17ec22f18ca0aec0ea83d6845f05d4619822f0f060afc5e38c47020605c412f82bb077638ac1bf902116d108be6198741045e311c11f903318e203f417e90518c763142819cc33045e311c11f804b006e1abc63c86ed20661b8c07c8c96a067059464bc587181d08be11781708e73315c371422f84be0eec0ba8c3300961cd401b86af0e7231e41bf86b1048631cc0b486e301d2325c63894c1061a40cc8108c6f0b6a08bc1e08abca06717ec2c8843b2666106c86c8150992f03ec07b80f1181e2eb45e381cd2065315e1218c518d5e31e2618c50d0b22144428a8c7328a231ba115c22b178e2d860818a7585b24c821b9d043181d08ae0de8c7682ab012c12186e280072f7ca2c8c330ce219741b8800306aa08a46128357066623ba08cc11906e2199432e8c9682770dd490d820a8233043400182bb04c20c32001c00318f204642c78a89151616fc546411984560d8c1af8bf314ea3192001c22b0cca19bc2c782610d5a174c94f8b7d18e6112421f816f00060d8c5f981190a3e0552001cc7106e219c42c785930cba04ec195800301ee03c45d68bc7238602ec1a9422b86e20d54115836317e61ce41b9474d81da03cc5e38bad03b20b6404a80e901bd0dce1b98c0f06e20d54115835f18ca2f7c61283330ce219741ab816725c609040258a0f05b22f1c07692fa8e73163c21186ed20da31e2376c423299210ac28cc51918dd0dce1b8835504560d7c632836317e6043496a43558ce21974a55835525f108ae5ef8167048230940f9833304561bb43a683728277090497c8c2503e608ac376874d0e72303c09d8b6117be059c1b94b61a02e4be46128739181e04ec12081f304561bb43a68bf302c20dca09dc333027605e45ef473998e203ec0b58c2503e64bb4120804b0b1e08ac37686db084641b4615413b86564be4612833317be07cc08681ef202e04ec0d68bf3022a0d8c0b08b610e720512001cc710482012c1ba874d0ea21bb4115800303e642f46128c2b084e010412c904118dd30be04a92888177025405d4c23a95652d462c827b034602ba5e1d13518dd2d86120836304552d5e178945905d9225e1e08a1c8f07164c15d82c7047230ca2e0c0ed01f22f0a0b8d4ad02e20eec5b085c114622a442f985fb0ce20ba44d683bf158650b41cd45c196c21e0c0b883bb146217042f985fb205a4be417445c18f061f3454881710bf6163c2f5859316ae0d7c44b8c23185e41442e048978f06225c1da4b578f061f3444b8b57076a31425b0ca9102e20ef41e489ad1586)) (q (ReplayFast.packedGroup 6 0x306c609843517a20b645cf80f7016a05540b3816918123ce460a415582aa300c17e8c0503e6306c124803900860bf46028103009e164c2c8809d261600cc5f6811524920dac53a8c0c816b304c16c8b9f01ee2f4460d843502aa300c1248039009e010c33285fb0bd6164c32e8c07260a41d4159882f26162fb40ae82fb057602d40d28c0b225e1ad41dc832b06f61cdc1198c04816b05742c78591299a02d21accc0d18060bf460281f3022a025407f8bd10bf619c432e8bed06d650e49198c0b06b20e6c3818729066a48ac09883a314810b6699c848f182d05560aa86650cba44bc35a415598364b1c609858f0b26096c95292dd04420cac1a28bd1225e30540b48c1702aa123c99c4155806e302c13d84350bf617ac5cf82b501ee069492a815505b230121bcc26320bd0dd611f82810582498a1b9c5f30bf2131215ec10f03dd0a3e2c7906c82af0e94362414989ca1422062c0c5000617cc2fc814902ae0a3c04b870b098a419c0638665051e076433780030be617e406280970e161314833852925ea010c15e800320ce44bc11742c3992631fc28a8bfa857b17cc2fc80c5098a22745f38c93190e2fec0de87d313761c540e594bd0dfe31ac5628b5d078a05c2147c003051e4d1c95c428f818a000c2f985f9256a1314833828f018f031c64484a519010a3e001912f20ce19bc332851f044a08bc57742838cf2484a117cc8f045e143c2888bf4845f31f428a8bf8844b05cc9a241578292011c06280030cca17cc2fc866f0b1e30645e8803702ae1314609906701e212a4608904f225e305428f81690a1e2d3c5a88b550c1e19e48be87eb0f6a16642df85c321bd0766028812106e5055e95a8c168293000c08d92b90233022409c40c7895212b463d400398ea031c001857b18e1000e0018c7681bf1994337805100aa149201fc04f23510056210844c800f1644a4d400381f6000c5ef811b262a31cc0b6801503ce1c943a7803f0656001c9748c52807f000c09e8bde802b000c5ef803f036606dc5f98bc700230144985400782da164c1bc823b048208d461940038006319400381d9181e004462380f9002a314c08c8bad01be059c63b81b903ce46cc3924003800e000c0ec8c0f034231640088c4701f200546298119175a059c0a487b7022a048463b8bf3036630c45bb41498022311c0ec8c0f01f200546298167035a07540f38bf318ee1c8408b8c310e1e4c9a08cc007000631d40cf80c78afe303a008c00700060054629859300222eb40cf80c7181d004600a8c530b260044063c11924b230ca008c0070006303c0d0943918b1001e00a8c530256092c1238c4706aa3092001c22f18e20054629816700062fcc08b8011175a037c0988709000e1cbc06340df802a314c2c7859306560ccc1988c2518b20a9c112401180062fcc08b8049045e31c400a8c5302ce04ac01b8b970b1e164c07b800702620cac1998331184a0d541ad92bf044a311c6198c79185609ec1b1863b016a2aa417d8aab08e60b0c15e87c0800f045c0248c71002a314c0b380370b221c0c384870f217a108c615842718de1074286814906c6166c6194003845e31c400a8c5302ce04ac01b805105060a3c3a8870901be001c5e380470dc61cac0ab8c25066604c408a801104160dcc5d6827f188e000c1ba43738b26164401e91cc82af08bc63880df006e0a0c00a8c5302ce001c5e380470dc61bbc147870900a204ac2f985fb0b1e164c2c8804106aa311c0ab832b026204540058033012e2eb4057827b2922416463c8c3305d618ec16088e682af00540958355188e011c6298167006e163c2c9835b257e08946198c7904f630ea003c051000e3094020930a800f0a3c3848157188e08bc63880df0506014400a8c5302ce00dc1998131000e004498586e3007a1cac5d6827f0415055e028801518a6059c0958355184a0ccc098811502ae4c2a06fc01518a603a407e80f101ee03ec6238bc7175a303c08c8095039a30cc16a80de851f08bc638872f051e031e07e80f1018e311c5e38c3305fb094c16cc2d5214d0a3e01b822f18e20a0c00a8c5302ce42f40258c33002a314c2c7828f06b6309419987fe851f04ac338865d205a0d5a141c4230866109c28c8c72845f325c00a8c5302ce04ac11780f901e603b46238bad178e0d5401e9439009e4c2c5ec8c7717e630c40d991ec845f0054629816703d2005462987250e4e1d141178c25051e0cac141428f802a314c0958355188e092c0b380370b1e164c2c892bf044a0d6c1118c7904f630cc0458ebb05f231bc160841b09722f1a141c01518a604ac1178c2506aa311c12587250e9e059c1bc422f8e4a1d3c0b3824706660de20abc07b03a6054200ac0150af631d2073c17f229900560ab8c47298e30cc01b804b002a1cac063823f03b2303c0b28c71045e0a0c632828f05822f1c15d90510dce1e040eb80e709421342147cc7120a208bc8824283847e012c15f9051220908f6083822d82fe4e62115cc450df9055e0ab8c0f03b315fc63a415782ae2f1c0ec8bad0122005439594c71866031c025822f0dde00dc0b28c23033e309411e86e70e4a07940da8c65035a08ac8a88bf283b350e42c9858f23863094a638c33002a1cac62c81cfa45609ec3d34157802a1caca638c33018e1c1402781d9184a073c607816502ae) (ReplayFast.packedGroup 6 0x121c733435982064fda02dc0471a9a1d1c02d8e6f05ab04141ac405b80b639ec16e82d480b7016c161805d19a2015c07180471a9a012c71f82570b3e16847338e3708ea20a413f91fb1c910b56161805d19a220bc44c80ad1015016e161805d19a2012c71f874720b2025471b8e7b05ba22dc44c859700b6506c73342c380ba3344071804b1c7e1d1c30f861d012a39ec161843b00b639bc16e88988587038c30e861f008e35343a3941b1cce0b54737810505850b563a3804b1c7e038c30e80951cf6187c02e8cd105ba11d444c405d80ae038c0238d4d009638fc3a39131097239bc02e861f0556187471b80951cf60b741ed88b6812b095c21f85d280bb011c8c08d4c80b710ec21c8e6f08ea399a02bc0471a9a012c71f82d501c617c4816840f00ae0abc07f80950fc1016622381e680af103c07182ad19a2187430f827b009638fc8168e37008e353416a8e490576015c002805900b6017c02e8853110e1d0c931887b1102223c4318695237649b484c440f809638fc8168e37008e353416a8e49081e09fc8c08cd0881f20b4418804b009a43ca1edc5971cce0b7e21c941a81c7011c6a6804b1c7e1d1c6008bff01c602141ed82df05ca0364896860287b7038c041804b046e38fa16ec3db0c763922071c747009638fc2078c01008e35340718bff284a0b72071c0e3005600a49df841a881f011c6a6804b1c7e1d1c6008bff05be0b5417282dd1c92180c98c8e7b081e113c44f80470096013445d88bf0c5a12c2207c63b1cde15ec73b43db809638fc0238d4d05aa094c912435988760b0e25c84e083e70b0417c41cf9462060e1e38a1c828303c405f40c5a3e21a1c1a540bb810e022c09f81390d0e4bc2033c6c10769019634a8d0a80c7018c7e184a51f75018e25684a91f7100fe01f858700ce018c00083eb0bf217ac24a9339190e03c45e540638afe00fe033801100c60194074858f0b2602ec60980f101fa2efc603803f178a470c53a83588177019c008848b182d00fe01e85930b2200fa033c0bb0022019c06285830aea305a062c0f70022161460940678cca19bc29180bb002203140a08183039e019c5f6857d17f5073e60a857d1919060e00083eb0bf217ac2bd849c80cf03d4075801100c6019c000858f0b0e2efc6038c1104420bf41ed8513299e103c59d8b7b0ee20fc43c7852e8283031405d80eb01ee00442f985f918262f240e484c101d2442a062c0bb01d603dc0008591000e4d8c5fb8bc9190a322c6448511178a2f8c28084d0817700445cf857f176d004603380f301da060c05d92e71732088417e8bbb17460b0c5d785b500222e7400082c3175e0f6c5e28b9b177206cc28a90530fa5004607980bb03064b9c1108bbb01da2e6417e8ba305862ebc2da80110002163c02088b50b2e2e8205dc18301f6050406280bb009e0bf462e8c3703e6164c2c791c3184e4a8c0e78be283e703ec0a080010b26060c2c791c3184e10442cb8c8b018a0bf461b81f3009e00f404a9093022a018c03280e90e5207645fb923306c61abc62a441181f6164c0c1858f2386050461380c505fa30dc0f9804f007a025484981150822319c26b87290b3207645fb459980c60194074836b2465135e0f98065041a09ec94444118306050406280e914e9050607681410af62f2a0a0c141058712e416141418306122c02781d9007a02548498115044210445fd8c9303660502208c6650cde07642948183009e17e42ab803d012a424c17e90c9030e05c42088c39192a16d463f44118b26060c2c791c300020fac55e841118523252208c58f154e2dec5c383c1071b1a4418b838c858716442e5422188920a3a0a2d3c1028905060a0806300ce000425084b9058631fc0a383db0e2a1d9c206418381f203ec2e08411189202542d18c4c8007109c85e4001800644bc001858f0b224d9400040699762067c5f140018002170c2398068816b163c2c98c2d23861eea034c00109ae090c0c185c3016a01a4032823b0b1e164ca638bd517461eec9528221065609ec0cf859889af060c000806900ca08ec2e180b50b1e164c5f580b1254a0884195834504f6318c0d084d71776166692a933e89af170c00084738162163c2c991c303d3531c61641838002170c96e80b1a98e1eea000c5c325d200043598c7d016a000c23992b5190a03ec648858f0b224c045f280371d761c94202848f01622eca000c0030b1e1644a66800308e64ad405a86ed08e6000c95a920b0b861acc000818303d24ba45f041e9a56a4ba45f184a317d1060e2398003256a482c2e186b305b202d40b6858f0b2200dc03786e70f0a1c9405892e500064ad45d88baf265e2ee2058c0b5033e07a2000c2d9016a05b41b88003256a010c2c785912572101403b8089091e4b9c26b86e300de1bbc3c284cf18f62ec42cc819f0162060c0008bc90a264c2c5fb44d7806e00e401a84d717350b66a6382d88ddb03a406292e7012a4d7a359d4d10005170e332865d0d6916669258be288e7000c96384728a33163c2e944d797424b745d344d18b1e2db45b585bf16dd11ce05a81dd0b11113621984cf21c214ba223c72305f1104607c80f317490b66026804b1869055611d90a70f75031607d9306816b000c05a80c50202532c92640c5818a02d42bf8bca816b0314001858f0b222efc9b292c7178a))) (q (q (ReplayFast.packedGroup 6 0x209601a8039007600dc6e98cb5091e374238dc88b0e36200e443887710062094434867b22ca21fa412c6091105200e40183ad074e0ebc421885922862092438c097032921be22084e090bf507c2c4478d84b60dfa38dc88b10fa1c6c40183ad074e0ebc434884310b2209433d90210776224402e88828e37222c01a803710d221c4401867b0e36217c30a93870d891c6e43488030cf600d401d803724ee21bc0a4878d0e3606aa2cec60f0b3a446227dc67f09f522660f581ed01191f763ee9097212120ae1e5882a91271a64935488f8b7e16da446c56d2039221e01c803b07e9221633f87ac90ff139c9da459da21200e401d86790b3921ee55883a1149521e611b8239011600c420d401d803a4c2a439c01d21b921ae00e94bc90cb0074830446f803a11ba431c01d2825218600e901090bb007495043fb803a0fea0c4c01d0311216e00e939290af00748124717803a1c5a386c01d0e19140e00e85028e3f007438f4851803a4a9a427c01d243d212600e9204908b00748ed4841803a44ca13cc01d04f10f9e00e83e68f9f00743e7483d803a42ba232c01d08c920ee00e9092906f00748234835803a4102019c01d0065023600e808c8f8f1b0435f81988c6718cc3e3483399e23d3c23a8f4a905708a44154831847e092c78b482f847e092c6b7482d856a09c41378194905741cc84b92148fab162c34083130fa920a627a84ef084102ee05d8087011604e409f802f0436100a344c67b0d11000e0268002904f1aec8b84823863e46e2406c0392901202e30893c8900f19eca37427d8bb609f23e3c68f0f8d1d9e33c8766900319ec84e47ffa5de0002257c4cd095d1fbe36091888283011c0a04183879e060a28cc4490a31055e30b81568fb319f441147c18cfe518a25ec63509791ede30890c2836b06e40da44b9820a12e2326c31f0c991e1627894048f0703aca1d47718d0e464a379c6870de50d4e343835280af012402b4651839249e218dc6510635196635b86588ecf1adca0345dd8cf617723aed2b920911d4635b93c28e9f1a1c51440cb879e032a19bc683066d1d3633e87d88c731aec31c474780a6443a3a2c60b2759000e07d80028e8706f40ae81170a2a003c96d4741935626641d289728e730ebc1d588f4819f033c1d783ad13d11cde1d3941c83e708fc8a481f28a4b015402884ef0d321492252ce6b094a39ba0dac04f00a206c60da81b11a991cd602a804f1daa35842528ed0887b431c231927721fa435421d843d209a127c2c4861f06c91cbe26a90fb09863cbc87346ff876e0ee41c883578d0e0d5a213c4271a4210a468d4427884e10cc68e45c980022eac23a8c6685f708fc0248163086e172417d40cfa3f223a2007c6ff0ece033c007840c8e53165c2808a668e47096c1a4927523fd1b6e01a80eb0db512e625c80e08e433cdc05e82a501311c562f885ed0bd617a422090488e23037431a83d122a91c262b4856f13991c0e34f86a926e905f621684351f7903160be80c4895f114431384ae88d7027423546fb858a0b0479446ed9af635cc15f8d988513183413282f505111ace015802f0339193634383b306a5190e00e86690ce62d04a0280328bcf05d4a1a868706fd17660ea9150828f058c0a345c18eba434436f87ef0a9a176436445b59f56344423a8f9e8b4319ec8a093028b3f180424c42c385ea193203fc67d2815007600e889280fb06d40dd8e2280f713b42a6406380c6367c6d084a31b3901e635d85e680873774675819f1d2d0076446801d00f219dc33d8679008622a203cc2c310a22644442401d8586167c00e807b00f201f403f85a1222a0e742da867b10d516d6442862520b621422d0c5b50cfa221430490ad219e215a00ec885003a170441d883d106a4e243f18feb0b41170644285c110ba213c316c67b132117064428609078a16641d38807110a189433d905d100116d644288411092168e33d90ce8b330f142cc45a1a93220ca2cfc3cb10a1166613494a0888f0e9432143598cf6158ca3242c3803a20da13fc313088d010683b940a807b18941e6905c803b00742cc827f04d60b0c4498851110a216c446949920ee0d6401e8041292e4e241ce927f10c1166600e8893104e21441618359111a13f442d9115073a1a4403c807d110a0c3ca0683cd101a063c83e887322da219227ec69120dd0d6633d888c80870104021861b0b650ce6312863e803b0b0c449807b00f20104021807d00fe2114341801d067221e434285b3111a221418785e90be221fc02e83bb20510ce644688270412162c1618893075644643f587e90fc61ed43a48ff910a21a0c35c869106261bac27e8338803b224c01e801d008209ac442835910f21664430861f243a0acc1ce82f3111a181c312803d008644643f587ab0c82132c24c845f08c62194851887286b3010402183588b33221444682c328f216fc43f452f8a023f2a26bc23505cd1346229879c8963012489e44878412509a223c58b21e9104630a943c881f182436443db9d924e9c6e343598d0a462a16ec16b1bcd0b0e03d807900fa01fc435427f87664452071c3150d0618541d0916080bb1824856405b80b6205c2b4881280b715b42b7889c80af012c02387471c7e3534071805700ba3344161805b0c36416404a8e371cf60d64724827f105e20ac16e85971cde) (ReplayFast.packedGroup 6 0xc0f1842b08492efe75e8bbe978703e45e14cb78c3e0ad25fbc5e923ad2f2e5fb8bca996b415404782b28b5f0a742d74cb1a5320ca410082ea995b13344a246fb84b645a2376c2a126b10b1e37d86ed058e3d1a5fdd25f223a20f60cb883d17f532ae2c58658995334340cf8dfc99233cfc6488e9c993732a464d8cb70346376a654ce9519a606946dd4ca1a52a426a006c1610019326e0cf81a119d1167e2f8859e83ff40b40ff835698f738740cf8d2898cb326c74e4c3998f6319203ec07d1871318e6318d34993733c40cf8dde992f17ac2fc84949923068c6784b578bf62d5a647c8db05ea238a163c2c71e21322e38b90569913415c1a88671026500361b1800c8e9b242447188e90e9a24aa640d08f14a910ae001842b03c530a601d803518510a4e151829298ff231463ec999074e26aa63dccc71a12067c6fc4c798342068c6604c77999e067c6db46fb8df61bb263ac9a70b7e2692639c39f075a2b02638c19f1a3d0dde1b0837698df094c0ff42b78bd617ec15b4c6b841e02f256bc5ef15ad0c762f4831c98cf31ac6338dc698d73ad40d181a11985319e8bc8cdc98cb3ae46e581a519c1318e0cf8cb098b34cec0ed4c57878e44325b2c62516c9239e4738efc86d7392c7ac836b1e2904ce155813298ab18243038b2498a72af42df8aba885710c42158fb898a33b546ad84ad1d95313612c9283060d30ee01b803b006a32fa613d36101a2309a079c0f3187510967e884251f89312675282471d05311e11d8237173930a66148cec988b012c0248e2081e703e40794c3b81e603f407a8cda98733a5c74f81bf1c4530de4bd82f512e52fee04e84c497d72fec5f54c35986a3d8c72f83631e4d30d661a8e4d06be38ea61ac36106d63c5a619ce651cf2165c71a4c3186c20dac78c4c1b86c20dac74446a18b2243fa05fc0fb0092057c05f86a08e4b012460d41e5898a05f626184670839000e07d81e50e4a1c9c373800302f92fde07c8bf69847308c6e142d185a20c1a608c35f1c412f2e5e58bf697f730445fd81b71c9130be122824b1cfd2f2e07e8bca9853346431d8d16984f164c33a4c25848e093c7774c239b7618ec6e546db8db61be48fe4c1b8096011c69d405380a6094c0464c15982a37ac1248dcc982b091c1278dd49827011c6a5407d80fa30465fd8d3c981f09241218ee685bb2aac16e4c0d81d23004027808c9813090c7864c0384b2097c1a84be58d0e0dec35a40f397ca03cc07d8cee97cb334c07b8e9881d72f946a780eb19a530066008c0301ee03c464d4c0399b603ac6ad4c0181e603ec0768cac97f706bc0d98d7c81ff013c07f808c97ef46ac8c68d7897eb26641e089ac97e7096412f835697d7353c71181bd1d3d01f603e81af1c892f9607980ed194111ee312941714ea11ea5efc24b02ce2f4a5d8c16517612f561258bd3a36a0be25e5c0ef1ab52f26574942715c52f1e02a843901192f160ff902d20752eee0298bba978703bc07a8c9a97771c5c01981f720752ee60db81af1b712ece0d78cd0976305a40ae8e2e975f057c0b68db4865b0cb40a94bad83aa0c2a5d5c3bb06be0b9c5084ba78e2628c25d2c61d0b571a142d54ba38bd617e424c43438d0e0d0c33a4ba1848e092c7764b9d973a2e84126823f1e352e865ce8f0904863cca5cec241049e092c7894b9b9d5609047484a1386620cd4778497d8c6e180a3a1c743131e0f2c4be4743879e284a006c2c100191bde2148742802732a464c8cab19664b5c657400ba202140400580130ded1d0e25687429733080c4204b97863e2e1e48488f7078224b25bdc68f11fd2dde18f890896d70674a46803296d31a0c8ef47c395821f0c5474b5d88ca42122a4c4ed0ac215225a8c26b0b1e1874301444784ce111a5a7d00f1fd60c5c1e09234867f1a1c19f4b4d8c2e528a5a0d1a121611d0e07587429677096414d830e955705a40b6816f1b792aa64d089ad0abe268a0e8c513022e0742476d23d20024f3233fc67f0d0623b20ffc1ff04692a9e47c893b0782242a1dec3bd120d29d6348868d0d1e2a8a539c05304ae023216fc2df27ea101a520c1a50346372251dc4db09b20232514c5ef0bd2013c02a84c8941b19fc3418a72913f157c2b1893e8a8f151c66c8ead034a37022a3c5470342227a4f4c3cb11c527366838df7033e3ada4ddcf871bee14047cb41478a26051a4c2c0dd253501e61d1807892ef25dc50683cf130925de1e583cd12ed2646813820286db1a441b6401980324ccc0ce461982ce05bc70c407984ce186403c48e79c0a0ccc7b348bf8b2e10c490448bb8cfa0e8486648b787020f52413cef71eb20ccc6f645478a8e37b2237c8270f3d0e2613483c5071111b6236846e916b14cca4c48a981020dfa309c5bf0c2518be31793ea913f37040d18cbc913b37b46f1835f1bad225e0d28cd484c70974131835691232d343f1488b8c56189451d4887868a087a28bc26d0a2d0f861f084029107097c12d82ae90ff12241ff414782c614d48838146839b0734290471396d2225c50846f7a69a11d437b41458b1e1a1433a40cd8c3a2de2006c23f0e261bf4066800b001a051243ec3c523cd21de12c835290d344e4397485988a649c4877428d8c321cec3bc80ad0519210e17a93548f671aec3d940c3a346009c24791ac804f0304061802723a5)) (q (ReplayFast.packedGroup 6 0x1a4c27190c715261334847938113de1d12366ce93169510f61d38b6d0cf64334551418983122ccc0c4843d15851a4e35b867b217e1b3221ecb2d0b1a1a4c5848e7d062e2a421cfcf8d1f12144472a4189952e2cbc54b8ac116ca06245ad868f1d11062657c856921221fe43be87bd1656102c3ee945d20e612bc2de822703120e7c6618b252346296a0c4c43d18a63e341da91a31c822d0c45c8188887b0edc7c6843d15d1314e802843d174a2d0a54bca97157e2a5c55e8ab321221f743fa85bd0dba1f6474b83a518a6468c5234e9d951a2c141e08ffa9d2f42443fa86dd081d3a5633d90cd15093a3e3f18b4f150927bea0b8aa107d63a3c4f74e938cf6433454a4e8f8b7a2e921c6c38d16393a2636787f5213e2be4a148b1c952f2a5c1d383c1150242443fa86dd1d1219ec5414a97874e1a3c7478a969d232d3c7a186ca9d1f2d3c3f183171e861b2254bc3a70d1e3a3c54b85690ead3a3e1d386090c4a420c8b587f50c923ffc36e87f29d1b1a3c2af919a9d134fe4a4b8b049d0f19ec741c67d149d39fe1d386092106166410ec7f50dba0872564c67b0cf22b22734c5110a1e39a22aec4ed0aba39fc81f4cc5878a331273fc6df27f519662c686588f4b19f4a4547598d7a1e921b6c3170eb20db273ec6b70cf6139485f93f89cd72d9c2e988350892130a4a0c9411d9d0c1613a83049cc71a5c18b87d699bf037466f46cd874e18243664cdf8c6a34348e24a41876a0edc190821306ad273652089cc998b4f9480083889483290466f81a1198921fe13b832504051b6e02386da801b03bc006482190fe208477a82451e6517d635f85ef0bea118c9b64e2d8a22143c716437581220dd272fc78517623712728c40f2392271a726c687280120861268820974700041f58ba29c7f3aa46e383331d0d0fd659783f5164532ee01b8035197538ee13086b49c6f38447b683311f21367e6cf8b069c5f2d4413592aa9b87370c4108f569c57060c38989ac9c47130477584c29c4312e40158092988b0afc11f92ac803f311466c801f1c523a8c75f8e8d1c4200d407b90f09c433a341208ea29ab301340238d589a6f1a7c3548175268132ce5dc8d369767337c5d98cb29b37366c73181af1d89387e1e690b29c3319f401e4ce98c3a33a22cbc407080a022c98b43099f8e3f942cb8f0283f3096414894a920b20c240fc90d89c173b7c0d08e1a920f238ca3b89069bc31a3c47fc69111fd37666ec8de09c0b25c439c88e09bfb18d45a84a498d4a1a6c33a48f1949223c44b683a1122937e6085923a9bd729d43674de1951a46744f24a678cf619e433e8a66920f23641e489069bbb17c41754ddb8c4a40326eccabf078e26a26eac6dd2711367ea3a89fa93e70df46cf40cf819e24ac50183a914b50e961d28cc313e60ebc56043a59212236c1d2892a9ba719841a948bf849222fa50eca1d24b628ba586d17d16193746136803288ab046c22a4dcd8426520a6e5d1e322990e36876838d151d35866b081bb1c65357e63b8e3098c7318c6af4ce799ce37640cf8e8e9b8709341258f729b832c1459183f115cd36ee0278055098536e61e68db5879e28426d4c3c71581104620887f49b430e3c0ed4d9f86f602326cec3c115011f6e85086c70fc642dc7f587da9b0719ec8668a869afb19ec8664d7b957e0f145164d798052500a6b9c20516f131be1ab83b888c3118424d42f198de0bc2230c461273532f6304908b081d1e6e304879a859f0b3c16d86028787360c1e18e77035e36b2372c6090dca103a654c71329a52e9e38994b7174d0cfe19f9330904309241278b9d06b63ba240cc821288e2062612c31116ee2e5c1c34baf824247aa5abcd5126f9224e0c38cbc85a7094c16942dd82ca0b72421c60d108510f62ac843c8e13158c3844127824e32a2443c5f316ad21fe1258c248f0b05945d74441888221fa327c53b1125167612d8886819b1744066401d809e0072233c4670f090c6e327831a814f167405341f3809607ca17dc03905f51b5e23886d69adf0f1ca30413b848e04ea281c6c10a05073e0e78d83037206cc73043c3836606dc6a541cfa8e63b7a0c1c1cf03060f0c5614d3d83b64bfc09080328a5345cc9a7852885f30b1417c4701871e33b217cc0ef01a61c0417c4d3b8d8246da658ccb107a534d61b0835f1c7934c60778d5e9a53117c10740f9894612a469840ed81da03e46bd4c719fbe349c23a8fca985f30bc73e82471d2525066388e0a913f34a444f89410ad2254a694c95d12c615744a34d1f8b2217e42f9945282bf05ac0af8e509a3b3eb47db8f489a374ce43a591809a33348c31d8d289a2f3b8c74f863b1da9344649689230abe2482686c30306020232685cde11c3e18ec7094d099e823e7431d8f9299e305ac0af8e4e84034cc41948201056133be1ca83d495c721c463347e19bea37a41978dd284332b8c2df8ae4819b086406641fd805207f43f04601893a1804101846499ab33547e74ced876e0ed4153835699d70a9c1ab8c4099d308542d94c7b98f63b82670c6090c1624e25e1c60922cd03ae5e180ea99bb114c2d04cdba23e360c0d98c7699ab12b46d44cd3925623a447191cb1211331e266891c99870e8c1d38a0299831c5c81d4cbfa57e4c2265ec18b064a00ca654c09707220652215c083266910966548ebe8007) (ReplayFast.packedGroup 6 0x10cc29a41f381de07ca365c5212246148c21f925c8a273e5c2898e5c8d874a1c6ba4693810622a232cc1691b6119568658b288ca7385c76c819f1a4911be23791168c672ca41148a2c8bfb2b7405689fa8b830f2c54345b798e6291c1d38a5a870f0e1c39c83ad13d5166634285cf22ad13b628785151cb1110e34285cf174a110c35a426d84da08548d744d18b6e2cca25ecaf1099a2b82208c9ed0796279a1efc2f514450e8e1d185630abe2d4a1d1cb590ad22dd2145c28b0ac6157c577438d9bd23aa40cf8cf885175044578426599ea406c75040dd871e448203dc175071a01ec132828b01ba0c1c89b83a307be05d41c6807b04ca0a2c06e83a307762cbc5478b2b145e280c9dc873f0ff242c21efc18f1626149c58e855f1e910e8e1328b32851740841e88b33111629d481083bb228642043fc87bd165e2a3c5928b2b248e28ba144c5a313f5099603d826502ea0e3414583a301bb0f4406e907d05121c421d1c1750746222c1ef8b1114021a3c2af83af21750f7e30483df0fea1b7436486c3075e19ec4fd43dfa6ba17f21d1c18f150e289c58d83cb0597168c57f428ba042450c1dd83d114ea222c14590810fea403436e8b0c8517063c81083d10776450c5438a2716362c5c91687f90f7a491c58c426580f60e340ba826507a2037483e871120420a267f4825328963162132c17506560f7ca698b311462182425081ad0c5228141d78265081e1b943f5873b0e7e1ef43d590d305160a248b7863f086a133c3c0877f0e5a1be49a182cb262216541d143dfa28628c45988b27074649b48be43a395222cb49238b2680f701ec597807b162601ec52d817500f62a3c59983df0d1e1ae49ae84ed0fea2cac2c69441160d05f6272916680f705d40c7807b1662170458d407b82ea12f413a83d1071a18d483e87470d821c441298ff1228a21cc1dc8293089e0e74179818f26ce0374304807b0c4a29d41d184d10b42103c37287eb09961ef40be808908222db21d1ca750c4a18249b380dd07461fac3de87ab0c82132c0be808908222c6203dcb1f081e1f8c85b807b162912f60ba84bd166216642e0c633162116660c78b1a897b12f458a8a850b821fd436e87d914a112f60ba85990ca612f40c78a868ca73a1ca4544bd897a194c0c78a268ca70f2c2d18e83281916660ba8599152213b43048697165a196452e463394d2522a2feca850b8342c451244d18c4a1344a45867d149516de1d68a5c8abb466452c4533875e27fa293ca2f07962a3a1d4c3ad14a10e361c6855d071a05d41d4852715f62c54a1486df0fda45f4593914323ea2812293c38d02ea0ea429385b713f22bbc1d785328b6f115c3ed8631075e1e744fe4527a0420eec1e885b70ac6149c85a45b795de18cc510438d82ea0f7c0ba838d0b33063c58f438d82ea16641c685b7031e2c2a2dbd0910fea1b740c789ff23ca2bfa2ccc3a902ea063c81083bb22862c2c5788b170d1e15a43078679236114ce8f984ed0d1e157c44843a982ea14cc1d4855d96662c4c8438af88a6705d41d48533075a293452e8a512142522a299c175075214cc57d8a5d0aba2c52299c7db149a1e9457743a987520f7c25ec3ad031e294a1d4c3a907bf063c58e43a9831e0e3458f818f075246642078a7087531f8c7f5909116150e8e20791d9167d0e360c78af087131f8c7f5922d15090e1e53c83a91415062699c923b0102316203cc45300f20e8c0c4428b8c1a0bd4132828a85bf02b467942738c1a182c4fb41898c8a16da0bac175158205d40c48389070e09cc234857b252a4052139d36701ba130c9d4855b0fce09cc0be808b05bd09ce06e83732752162434e86a704e50e2e9b184c2871305d451f8b33147a2dfc840900107121f0c50e4389871214ca1c3cb33071a2c4a16fd0e5039608d425e42738c6a03743f389db0bfa4e520fcc3df05bd05d60fc8b3103f22b0c0fc8b150c122a4434b8317161219ec1c5412582ea04920fcc1f9157e3a7458841f9831209cc55b860903f216643fa86dd0ca507e634783870c6a4d9c35f846928424ea402a80070876136c2e0839d075a0e9453d8ab51562291c5a8826b0b462aec9cf83bb230e51e44c28cdf03f214ac2de837d1ba517062f193a90996508420486250c12525c9f187eb07761ef43d5864105e64fb411393fd15790e1e38990830fea1b742f1940a84e718941c383a704e63a5457e42738c121a3c2e094212752001c13983a70cf61b2c5a78a8284e717049d484cb284201541d3862527c60eec37282f3130a09cc2bd885a8b831c4c73f45998c4a17021c3c387074e3a3c30483a70d910e1e3478599201a4d9c32583868ca71b0c2f1c67b156917066fd8ab88b330e9c2cc8a2d163635ec3fe83888b330e9c30486250b324034513438b874e39f42f1838a8823037466f826b09b24364261822727790e1e1d38411163e2bac27688590b8219241c34411874e3a3458d8ae10822420a325c3c1150d16de329864b0caa1d642a6453394ee286218dc3c10a6648520c4c189162a06245898189063510f63f18feb21961fac3d587bd0d1a16dc251941686370c6c21e8acf158a494c566443d86360e9c57787db16150c6e55b843d16220e9c38d86cd06362a6c5a787e3081d0c6e304868d0c5616341d3867b27f24334939916b0fd621543bc87ab0636))))) (q (q (q (ReplayFast.packedGroup 6 0x20da002c57f001a310497f83b90c3e0ed41c883930316061c03d857b0a7601b4002936727b602cc10a913913aa074c5a240b393220aca002c07b0a7615ec00683b5030e062c1dc861f0afe310497f806d10760e441c980670d32052c28681ad0472044c0a681d305364534002820280db1a6423288410932140c28f4005904a187c13d847100da490c24c800516ba1cb40f8820d01663484707819f1da508360b3816b1b8902ce1848047180202cc98c826d07ba091c1064309995e27bc6ae426d885a10d47e4420d87ba1b8c9a5872b041a489c18484a91a6502ce600826d07ba091c026c0b3009a011c6d143dd9e063a146b5876d19c509b67668427085a067c70340b38dce4d2c3c08297265e12a46d1406d88fe180c16b9026800b2aac600861f04f611c4921849916ba07c400280b3263201b402fc0f9008e017c86b8d5a80db300403690d7189103e614293d1085e3f12059cc0100c6435c6ac8c490509018e214842f1f7100165558c0108661b3417887970f221e5439886ef0ed61dd4031931901f20a140238005016632646519227193903e660a80f9095209b46b2824f1ad909b612382491b0903e639c8247049e3c1a031cc0100c609b499784a901f236049138d6884db383439c92270eca3bfa089c57f0af6003462083b503160e4c1dc861f0472074c03d814d25fe061c41d8067073a1a640a5853b0a1a06b415982050f1a40b4173826d2486044c5ae872d042a27ac1ee842506be3caa1eec9eb110a1eb44fb8313111611bc20484a3052d09b623f897c82272aac0898c0104f611c49218c3b16ba084404684230a6a1e443778061050a012c02380050166327a030c4230a6a1e543ba8b9d00c210fc136883121ae3a62136c9c1265e20bc6bb423980f614ec5094237986a27aa030d0d71735003603d8699029615ec29d857f08e214340d6823909424d9c6dd871b04da025c247884f143a164c13b83250d824a1424181d503ae275429184150cbe003405c8ce9046e1d4c5e580610422023c04685d30e4a056c1ee85a50efe383c0d08ed28eff4d2c76b842d0342381a2d2c5a51ea608fc79645a58486093478743dd85e20f74249c42f086e3f121eec2850a6a1e3c38783dd1ce21f4c70a43dd94423022178c433099e438436642378a620b4c101406182ca1d4c108808f0ba60182006c09700f614340d6928906ba033c5e580830d26059411b877f130a133c3c087930d9a003479e426d80f608e438d857b1b764d9c34c814b0a7615fc28682f103aa075c4ea85230b5a300432f86730bee490c89c83d30316213c13680cf060e05943ce89f91936288461c85a527fe080a178cdbb00f61a64178818b250a213a178c07b0d32052c5128a0e847301ec2bd853b0afe227411c849307ba0bc42cf48a9806e00ec70447df9a16068468b40619796018479e8f991f063e3c126803b115101863ef8bcb0e4a27f40368061147927f629a878f0f2a1c3c3ba89fd1be21f4c72b49fd9382134c6ba863b1b21167e0c581870d324bfc942918310d600cc4248b5d1dba104c4fe863687bb124c247807b0d32052c29d835d019e1a4c178853b02ca0d7404180852302062c9448bcb08e2143494290950e3608d42e9835b1172311c4548a3d1f1d08e644e818b030e01ec34c814b0af614ec2bf823905e22e8c97f928523062d740198edd07ba490a11cc07b0a761a64067879d04720bc60ea8a128473062c0c384710a1a4bfc9428849108200cc0a681d30a3e0f7420992430b3e0e6c11c82f120f508e66008cbb02ca08e418388b90226023411d8a3d91520a142178f80913b01ec29d8699113a025c0ce802314392276872857b00f614ec2bf86991746227430f8a2507a607548e3819b13aa148c167805507cd289630f90e50d661a6497f8a1d0142028ca43927f243a12640a6878d0d0a4eca510c24d27a11e763ce8eb2943b4394424814f033922762bf807b0d32052c50786b30af614ec50981d503a6227428f841b20ce02140459243061e452a509c69922465354365489d8afe01ec34c814b141e16dc872853b25fe151c5098fe9229a4974132920f13d622741af8e8b033e3392509c841013a0b9c946920f24b9283e1e983070a8e32a464d49ff949a29742b18a52910b295452c8a0f1486293c4428a568f5b2c245968b3115222c9c51886830f591f7e75b89bb1f2e3e4c68487de93fb0f440a681d31a1a0d6a4fcc049008e3502447ca8f15222a3402e8a8a88df1a444478b1d160e2e342b1846e911f46643ed87eb16322c6c58b87bd111d27de57d8af715e22be45768af30d2231542738caa93df067c69949eb951e2a1c54087db1521279e57d8af715f2168c57648a991722614454816582ca36fc0b48eb2930b10cc2168f829173012c0238d7082cb05b40b28df291530a149a58f970952362a00fc01f18363044712477f9eb6395c79d877f1b11225e44b8dbc912336c40cf8cc8801b3d7472c8d8b001a3c823feca131b9e0cbc6f247d99b0e394c0068f1c8f874ab462287a3858a35c20fec1f703f910ae09b813f23e24abc9d74411882228121adc275228a0b9c7f887a306b610aa3d2c25d043d1e766f9819f1a051dfe0068f1e8eb3382c7cd47399d56067c67d472d9d4e379c0cf8cf6829704fc09e91f102951c468cb8b9924f90dfe954837e8d9b) (q (ReplayFast.packedGroup 6 0x2632226c31d055e2b5c83c82228863313c5cf8c0b034a2f42213d2b1182d105e70881a51a450fce021863b1a290b161628c6287c708e431d80ec83fb07f4119429985321b0a1eece03033e3b121ecc095174d0bee1638f471e523bec7da8e611b323ebc07782fa871b4e7493b946a870709bc8bb436b8396062c942839b0cd20332194c32906d6394c1b18f1c86ff37c4680819f1d61025694d809486672efc603432986d60d841af8e38861343147bd4301986234d472742f99c360694693414b8d32052a156c475089909961328cb9112e3a8214ecba7052d0a6615f87a2852f3d643ec8f34852b3c7479a82c11b0d093e122824b047e3b920b7c16f02ce37ca123cce51bae067c74540d58f0a091a036c5f90be9001603d800500da063c96780d5076a319c0e3921681ab001403d806d24ee37e422c829680db01ec00292770c9e4d3c34c814b052a30ec06a9217029a053c2bb852510a215ec2bf85450a1a06b40c781d303aa0ed42db8c010a8e27343ce816519fe10bc29a878f0e6615cc389806d229a0c0c180883521ae093a14ac0d5000a01ec93b8299054a1bb414a829d26d50a6603d8005242e075403d800524ee4ce406a864f269e485c0a78699029615dc29288510af615fc27786bf0a1a06b40c783b50b6e48ec349829914924a64194933105ce13a45d38f75104e4b2a14cc16517962e9410a824f21ae3e3c7c18f3d1f3218ec6e0424f82ca3acc6df8ea11d7200dc12740d580f6001493b864f269e485c34c814b0aee15ec2bf850d035a033c1dc8165031e4b143ce8cff141e074c21782bb180214d43c786f921ae335c3c18d5280db300403d84ef0d7e14340d680d505ce01b494c8265149230e4127c24f27a2435c0238d5280a70a641568602800b014c9688004819b148402a884880cf127c9ab8d1b0b59018e32d865f0a4500160318053000a01ec28682f9019e07b40f585850b0e0c2403380cd287e275217cc5850b0e3e446fa8f9502d20be43c786cc861301ec2c285870a1a0c242db80cf00ce36ec23381cb1126460a184c5850b0e52947c88df51f2a05a417c89850f1e14da17cc1ad0e1e1f4c0e38e5a85bb386c2978fe085372bb456e8b0915fe429458340cda27203345e342399fb238442808fc081db38747f185011f9902ce44590ab0d1a4f8204ac26b041a0aca031c05303d616142c3807b039607240e3852100aa018c04a89db082a105c44c86990a460ed41dc867309e60e4c0c58cdf00660844059409580a61614033c07b038e284a031c0530b0a01ec0e3852103da07ac2c3800506ca025c91d8a131a52105420b8bc7019a100a02cca8f14fe2a0ca3c8a8880a74b3c02982dd0b02001403d8c6700b201ec16e858100a600146338df909aa173423e932d210a018c1e8863680c70b74029800518ce4cb46fc84d5091a16042cf807a80a74b3c6208053076901663598df9273a135426e82f880a7019c16e858100f6001404a83b900a601641c18ff280b30e442c0869925fe062c42784d910d60e4c0d6814d03a628ec66f821104061c44129811300b20e32029c07b142601ec97f886b0726019c0d6814d03a6014c031838d29aa1a4c270406386e2018c02c81110e3e516c15184b324ba404a02cc37118c609ec8908c6501d603b412582c505520162029c07b029a0e4c97f84df09ba215c30f8053071a097c1bf40538c3e074c0a6869907220e4c0c3837101da0a6c029871f0c02497435a8fed0a3d03b689082b3205a339c1638baa812b01ec97f886b03160e441c9806705ba16040028df9265a1234085943908fa122426a827b054e284c03d869909ba135423892ff0a1a06b40a681d30472215c0368a730476044c92e851f083621e41ec82bb012a4c6c7b483f31edd025608980ed1eaa377c04a8eec81db01640768d3085f3053c9a8424384860a12172c2a10f6238eca19405980b238fc5e942dd800a01ec14bc53b0b11095e12b8cd484db505472d4257894612a46d242479762397c0b18dae842b08542498fdd08623efa11cd2ff040634f442083e90a3a4bfc17382031a7a213c1f1897c842b10cc136420da05a0b9a089c2dd155608e2031caab0419017e4488e26801b1f7c68440058ab601ec0d684710d3215fc29d857b0296003403383b5077231040c3818b07260e4413d92ff10760014247943901720a9c241882500c612849b3884f0e22080c9ff8ba524ba208429181d300be2f2c0898257048e085212bcda71f520be47a6421584da4d2a089c047112a20e442983cb1b2d018e153943925fe062c0c3883b07220e4c34c8063040621240e982e70c6d018e153806305ca44c2031c1ad1b420534036805f02260854031824785ba08e61068ea6842b3f6c7808e0f1ed6025619989fe80c72f2c13d869900c6146c43c8a49028a0aec410826d0129044e0238867112a21d42b18daa812b42f4956872703ce3a6a031cbcb0d32147c32f925d2316095c2e98423009a30bc0f387270eea133c14b84a90946368a02fcbcb0d321434555809500c6146c52481451042017a031c6990a1a147c031865f24ba14d486b918b04ae174c3ca902f18a2003c6ad409597961a6428684330d9a1e543ba84d30226146c0a2809508662084142804721ae353c31d8d62822710cc5e5811321ae30ba089c433050a435c6ac406da9aa) (ReplayFast.packedGroup 6 0x19bc3328523007e011433885912306018423880f909424884210804c80c317cc2f592df1bde156a00ec6af0022000c338903b03b205c4337800107d6001c33285f90b1e17ac030825f02121e9c838923b08e251f42918147273a066408a87e7003a227c478892727de244a0a3c1d90cde1994291803f008a19c433585930cba460c439823116c2535411b80b5226a0132030c671207617ec3499334803b001c0008c5f22022f6a001c003091a018400e8002817f001c000803b03c6305a030c003264a170c95992a2808b0004216842f1909004698092ea800700041f586650bf219c42f5865d002252ac17284990006170c1ab828f0846004c030855a800700041f586650cba004417286af1856000c009c007000232346438be700162eda001c01104be1abc00083eb0bf217ac332865d05ca1264a5580070076156c030832b06fa51643dd8013035a214403b8051008a015460680d500064af2009d4ab28b21eec32e866f0cca00041f58c2b05ca05c4003803b0be617ec8c290370e8e148c01f80d50096004c371870502a6221c04e9111032a128408a814702622e445e88be317d206cc05f41538cca19c4335865d1d021c4c3bb91350b920132030c5f30bf60ed46208747002500462c4866f00020fac00386650bf217ec2f580110932156c03085c309264a7c5be92b30566214400986d90a3e4cec5c29185045e241c969894880c3001c2f985fb0b261abc946806110a2063c89583d325fd01862f985fb230a0ba4483823a802319c40a985c319da4acc43581530b86124c153800107d6001c2f985fb0b3600440aa82e9120e076463492d300c10556338870082a705c4003800107d619942f985fb0b261abc615815317ca08d4616815502f60edc0f482e90e2608ee6348bdd0ffe31b20f4c5f307a6075ca07417b835a0ecc43988e3230205ea0aac007000200ec1f585f30bf6055417492fd120e2f2c5e08c6917ba4b4c0b486e882ab17cc2fd83d507ae0ecc5c7415380020fac3578c2b0b260b6400383b502a606b4439928d02aa238c0bd804f10d505ee000803b17960ccc5e0930103c5054e00083eb0d5e30ac2c9866f0cca17cc2fd86710cd6197462081d90a4600fc06a94d50d264a3489a923b185a0ba4025847125fa0132063c94d1296480a058c42d001501be12e835280d30e9c564917d15a50186000842f0cca19bc2c88523007e012c9b1822f00c100762fd85eb02f64b741a3801c80c3000401d91dd02da12ca008c23f002100761dc914d0565001e0039315091e001a008cc1f1879001e0038011084e16140038011084e161c00083eb0bf217ac24e866f0aae05c46468bb717ce324c64380f70a0205a423a8b370ac6157c17840118aee0042009c5930b22064c38640118afe001c00083eb0bf217ac2bd84990cca19742ad801101be485c3278851024200741b98b5f229e1ad2008c07b002249bc09085c3253e054a008c07b02e2001c218800100760fac33285930b22197401f80d5002201549b184210d6a30ac2508373013a1c341db83b504f60cac1a2928d07aa012c0a387bb2966172485e880d18ae1c9c0f38c04802301ec003843100020fac33285f30bf217ec2f585930b22197495e84c1045e01a457780c70022013c04e911122161c345be83b7076a1ad41a282b2802300041f58013033e2ef2003c591000e14eca28800107d617e4337806f0aae02c40ec80970d5a16040b8807b192e347c63593390212004496c806081631614003406f8aee001a030c3a3137a30645e681af17fd004606387091799001e003847f2545001e04b800107d617e40088007020e161c6354007802217e4337855703b200fc3328523000200ec2c780d50b1237e4003807b09ba4b0c117911d191a4f1411d88570ba611cc0c240118afe122c337800107d619940ec85230b22197406a817100f6018435a8c2b00de11c42ac8237016240b405a801101f2128421040b18cca197435a81d901aa19bc2918591016210842508373028e0bf40f480f8846f19bc33285230002012402b8bcf17f214044e241478f76012c07c40b180020fac61586650cba1ad4058801080df122c00083eb00c230ac332866f03b2148c03d80d5007e17cc2c8855b267248a4a3592c503224a4c08a8421257a4b0c117806f054e40b40a38bd703423542037c6650cba1ad4000803b0be617ec2c9928d07aa1eec17593c500dd018635792b316fa48ec1ae855900c20d54153825d246101860ec8b7d0cde1994291807b0b224d8c24585f91c46442c0cc859b247611c411792c300020fac95e835d02e2035401f86710b1e12441ce8ceb046e10b4026823b0ba6076406a866f0cca148c12784912872018462544918ce20d5c8c18bd9077629b45328a6f0b462912030c24f03b200fca1c8061183e1242259c16317d903e601f800107d630ac01d934b190a481c07c404b809601245f742d9854e1672037ce2b18d1004600083eb0cca17cc2fc866f257a147c16c84c100224c0403d875b009b000401d806f009a3212037c001007601bc3cc86e90a022fa43dc8be0892719c42c78593292231ba247d2e9091b1234925414798fa317c5f8814718b508fe122823f1839123694f85c289070484438447f804601cc09c447d833248e4832446fa34a0d5a22ac5f70bfe17c422a44658796))) (q (q (ReplayFast.packedGroup 6 0x1dc4a1a8395064a02042a3920f1c86300406381e90ade0f3454040c7987633fc3ce8247117209049e24059808600ac35785bd018e24b4026805903b20d4482b822f040a2ddc03380f9284e002c492910311b5076611b8c7f02f6076211bc231118a15b449042319a0e3e5c6fb8f8701623e4a117c03f12590166000869b0d4a156c35f81930aa24dd42a98a49064a016401940c78002010c015869b0d5e1a942ad86bf139a15449ba8553018e2bac57d814121c6065467f837f013a11d42548ca482830e043b88207099a13441bf40c780021afc52489cd09d605041ea854718ae31fc1bf80c7099a26720a0c193064a1c3402cd1c107d1010e34d86a50ab60164935843f04024a3a004cc01022630ec6878755084a010c2198535049e1e5c3ca82850e62050400487c51acd0166000839d0d361a942ad86bf00b224b40268551040229241da8b97184a4004033417b8ade15b449f40678daa420434788cd0ade24fa02cc39d0d361a942de855b04020edc1da910300b22bac59980670c2a05ec36487e3201e1cdc5484059800200ac2ad85bd0d4a1a6c10083b5076e440c1ce86bf0aa24dd45248e4d032a33bc04e805909d63764110c3dd1a25016602c82210ada15bc62b8b551696168c54a405980b2315c6cd4059934226744cc831b00b108864d085691339080600085511a7507ee4df84cd136d0766871804d11e2032c0a3cde10d9d032e3fa86dd01f202d6a05807f0cf623aa029c951122e25144ad88f3062a139434792150d064f72026c6250c62250a015c0010ab61afc99c802b0bd217bc2f8860503b2013435286af0d36014c0c7818d26ea4b14a1b8c89000a24b405a871319a502d665882ec80a700042f785e90d7e014c962404d800200ac0ec855b267216f435f89db0d4a1abc34d80b50aa248ec9ba92c51492020c04088710c3a0aac3268151072a0c9494d8235009a2d5c02c8147125a238c065891c828f13441e68d9b0ade279a026c147009a07a64d581e3875a261a0ecc2a526b107464df89d31306265c41589e082f72b54a218aca82e31fd436e86c701f302fc49c40df936226d44db85a3131d013602688c68057156c2a980010ab61afc352869b0056037c0c7926b0ef64b1491d937528d610fc04180f90402440c5b340df800200ac34d86af0d4a4ce42ad86bf00f624b42a8923b26ea4b14a35818f1492020c04080df275239ac881874d02ab238c0a9c3c51211037e91d8083010a063c962818d01be03e43a981fb083e2daa07cc2a70b66174a06fc001031e4b1435f805319120802060c0610fea1b7404c80bf271243bc33e88ea817f25440a9896c813324bc49987dd126900ae00086a50ab61afc0159217257650d2015c0010ab61a9434d80bf013217dc99c85bd0d7e03e40aa863509860e2c20483e5005600bc52480c110e2037c881839502b22d5c3e68db91b36480c2b68b0e82ab00042ad86a50d3602642fb93390d7e15449ba92c528d6037c5248871220633bc1ad863682a7182c3fc87f50f561b7431e9389195904c61e38ab481f3156c352869b017e026431086af267216f435f80f90b9e16cc29881310c6a130c1c5808f081244d4015802f018221c4881839502b2267c0a3899b135a054c4838977075a26aa0a9c06124061fd46ea89e0828f0a5c194829912f104c6000855b0d7e107c2a8809726ea4b141f484e90065049e33d93e300ba1a3c4e740f98ab61a9434d80bf013217dc06fc0010d361a9435f8551012e48ec9ba92c51492020c438930f0de60342063caeb136626c44d785691375026600086bf27a6026482593aa817f02d42ad40b98ff21fd43bc86dd23b2278c46b89bf211a25d205ac0010d7e15440938a4880cf2ccc4e5947913bd018653a9080809b232c46888d711aa423c464404b89aa019a022c31f10c900e62db8926803b0cc45ef4019807222fa009c27b0dad002e30b8446800f10a40e84003878e23b2000c0030b0e00041f580130afe000e0018581003214ec0038d1f0bf219bc2ab800a8027325c00940198aee000a00ac9590ad2250a009c0070002163c9664003800600542e18519010e492c00a85c3000615ec00386710a32098c12e82210bf617ac00982b30926033c6304015a5d2000c003857b0d5e323464a87ff17cd004e2fc866f0aae07646fc92c109aa002e44f8c928007002c2e180030026001c2de867106a608142c7892b284e2492009c0130cca19ac32e842a8027000c338800b0b86001c82b8cbe80174ba40054011a84e2692005c0450022164c357800b0bd600041f5825b18861974332866f0b1e19ac61380030bf21264009837d02e2001c2ad80150032102402a885107aa007401fcc571189007600083eb25a6031a00cc6650cde147c99d822f124100562f986710bd6460c9d185d900aa037c11788088017000c005867120760adc067400b808a001c0008c5f18ba2ea40058bda802300041f586650cde19ac2c785eb0b261974357801d04b6309c62191c306fa4a3402281d90096000401d803f002202d437187050656000c00383eb0be619c400a8c97017e4ce403081ad281e499200ac04503b2012c000803b007e02d43718705065619bc1f580070cca17ac2c88523009a0184238947d017203e400c84a1002901860b885f3267248a4a0781150e260f4c0988bdc809b) (ReplayFast.packedGroup 6 0x3040a08b3101aa2a341e681830ada2c420c1c6bf0aa20c2c021918505b20f52021c0010085035600480c11662156c0a0807b042a060c11088a901a908862b6820714da2e045b78b3d078e038a0c1c3b518820e04103818281ab273499c923b28d64b14074827b174a0c2c34980d500ae2fac6e182fe83072a3418583cd04424ce46cd414180f626a2060c00900f6156c35f824f0306154417b8aeb05fa003416c83d521c603040a042fd80022ccc575807b0616156c2a886bf073a47643f587e30fda403c38c8b09162a2a440a1873715860c7c1d9927d258a1bfc5028205015a0a34666850103550bde00082ed001a0b6411783ed07aa151c04b88710e06322a176c30b073a46141438b13151e15b470f4287854e103c117856d0711060e127800900f6156c0c18aeb050e0034268800115d61afc1858b5724a233fc1bf8dff08ea06cc664428796660e741dc8ba503f72c2444a81fb14b9060e0c1800d0ada2c4c2b686250752103c3f1822f00c33fac03041838c4a0e741dc8ba503060a1c589888d151d0a1e35c87f5160e296c5898a8f164a139434787d4849f002403d8215135a093c18580d51356156c2a8807b0d7e0a1c16c82e998fe0ada16cc001063e49f43b8428780f60c2c2ad85510d7e0e7472887eb0e761ef415b8001230a0e7418f83b324fa4b1437f8c3b040a2064816899b131a25cc00f80ad05ee0a1a15bc99f133235f44c6424f9356078c72887e31fd6093c1dd82ab0d0a16c45d285ab258a0ee412885e90be230e41bf8c4d0c76326a155c1e31336261c407899f014e2692153c40f0fc63faca2a864715090a3e14787f50dba0a76a05867b133d03e611780390ade15b407c85a316950a3e4ce90911341093e312922d051e4202006c9cd28d6003211dc0cf075a2e945258a4f190229320fdc0a7164d060e2078a670fc600f47f594551542291442a8a93014e2a6a07cc56f224d02fe4df89c91316274c0fd812f0ad2384a04cc8cb11ae2364461867b047e433a02cc3df13f50026000800925e616f42ad86bf242e0164352869b275e0d2c08e807b010224b491d818f01be02649d491e30aa20634524834306820c845bb82af16d6102444581828133013404c80be81bf00041dd8b97290e50da04cc04d0b7a1fd407c86dd22fa24948818099074a476202cc0010ab61afc00486a50d364ebc979921704760164000869b01bd08ee000855b0d7e0024352869b069602049d7823b25e6093c2a88455221629241a08cef1af2020494e920f22060e947f48b5726520a72147c68f1325093e000855b0d7e1a9434d93af01bf154437940b995d62ccc57d91d90fd61eac9c88b30805726b406f8a75005602e484184ea84770004351834c83b3098c41a4183a40625ac00588de82e342249c84159899a10920a0c547037237fa065c2070441030699c848316ad010e6cd9251044100e62b7856d152900ae05c86d2801300042ad802b00721a94357869b0012063c021926b242e1dec21f80cb02824fc41a88b970162097406041418d5e485c34d926b087e032c49686a509de063c35f86a102822e9c9d4841a828305049d4874c828310242de823a819714340c78113000a09941a881d3205a097460080c70183174c88183a48087156c01c8009031e1abc015804327522e9c9d4846900f61d341a8905706420f4c12e867310c202c41f483a5087e440c2e940bfa10242ac3478956808700042ad803900f624b42de86bf009a010c2a88a49172e2484494891d019615a4a2240438002156c0c7869b0d4a1afc2a8818d26ea2924021832123822daa021c04d0b7a0302004c0010ab600e434d86af0d4a00ac2de86bf017e1434277926b242e1dec204843f029e0e4419f818d03a607541db83b51482462c427827b0656483c8368095174e002449680432406076205fc001073a1a6c35786a50ab616f435f807b125a063c1db83b51482440c0ac868f00864ea42a8818d26ea29245b58b77081233144728b972405010e00083b5073a16f42ad86bf00862e5c2a88a488087013484087f501f205c47ff86dd0c921fcc5644039800200ac2de855b0d7e1a94357869b007211a4021850d24d6485c3bd8409024602fc0a0819507aa027460084c50c6a41fc0c1892d007e480c49341838226151c132818318fe031a0a0c46903260c9432140bf80021afc1c883b7076a440c94e94348087156c01c869b0d4a02fc4968043028201620acc9331292256ca3c89548283000423486af0b7a1afc0c987710aa22924192823f0e1a0fa4204920311a6240c47789691c3225aa021c55b00721a6c35280590086156a05fc0010ab600e4015869b0d5e1a9435f80bf139a15449ba805914921bcc1ca832502b2151c9078141037e06e411784d11c4d08be2b683cd150905060f48329131902fe2ad869b0d4a010c02cc0010d7e4dd41f68195013a0e2a021c69b0d4a080201cc02b0d361abc2de855b008601649358409028224b412783d5045e01342de9203016231fc1d2803906a2440c1028925284e24e44a280bf289102c667e8ded1eea3de40588f76849f10243b8823b047f23141e688f6847701349018237019625a211bd0812156076634889028283000434d86a5242e1dec93586af139a07645758afb028208da0ecc1d9046f0fb491141d98002099428681130d7e)) (q (ReplayFast.packedGroup 6 0x18240c68e87007a2a0c542817d1485063636081ad05da0b620a4c64f15d62c240a49389025e1fac52e87b50ef21cec3a28afb08d2130431a8a31165a13ec5939143270a281200fd34f0c9e06b41f5812b0292007c00ec01d1519007e0c68a7f003e2b720f1c0010cce4e341a686b4831b06342b6822f15fa168c542418d8c4a06b46f587f90fea1de436e855324961d149c480811c462bb20a4caeb16122c5433d93890f1605220c4c3cd245901a603488cd0abe233a0b2c6170c2a23720acc4370455054e1c78d8e82a351ec85541418ade2bba091c973075e26aa079c0531551037e145853c81ab497c41e40cb8c4a51c420740c7a0d61522061c03d153d03062b3879a816b517c85c864b0d2229f2058ccb31a5902ae034895d0ac2258a034c5670ada254a029c5670ada2c2a006c40f054e1f8c7f590b9288a1a444c94009801224a4004892d001a156c0048069031e24ac029812280d3156c9799217047e026406087f50dba048c49c895b120a03542b6814307aa39bc73384752496064c2638cd0804f009c9bf81b703663522013ce751db500260048b31001200342ad92f3242e01ec5468b2f003b26a405587e31fd6403c3238737040d0026004800d0ab64bcc90b801d259e01ec5758b33135a1a1c0958b09162a2a4433d938902861fa43c4814907e22c9c06191030b6228141a783af015a332200ec009001a156c9799217259e00740138b130ada2ba454781431cde399c73d863b08ea3924a358cd0804f156c979921700f626aa00ec07b0ab6007401387e31fd60ba462b8287245a0e9c53d4027881e0e945d28068803b00744d08afd150a007e1e685a2803b0074a2a856d0fea0a9c36e83af281645f433d8b01220627ea00ec68f25e608541478469053a1fac3f187bd1fd6420c1dd9021004e492c9748089010e02040ad8fe91c4630a40798819208a2e7485e8727131a079c00f401988d24f1a006c00d12520004004800d125a156c35f8625003213bc3278699242e102400e818f016a1a1ca269291067a2e5c2d8823701621fd436e917d124902d649580b500a71f8c7f588f72932242200ec0010d3208fc0638625125602d43f18feb046d0066004800d125a156c00c8bad0616063c0c4801d2676074c040837d0cc20d5c82b8b3b073a0edc0a080950e2500660008009001a24b42ad86bf0196014c0c781db0aa24ce400e8019073a0e948d189251256054c5cb927d20ad006600086870ab615443128ce10d7e24ac20780610fc62e5c48f8aa70e26037c7f5927d0cf64ea4345835720ae49cc10283b7003241a48d194991201007600e83a5123e2e94495891310f6054c8478713275236744864053925a0eec0298151031e0e948d189251256054e33c90cf11ed05461dd892d028324ac030c40f0fc63fac841922d16f5014e0c783bb07a64ea402983a5123e2e9433f892b1226433c43d908f11f5014e3128053016a01843f140cb813208fc06087f501721b7406580d50247502c089c67b123d03564ad89050ada42ca065c6bf07aa15448c282d88183189484193cd11fd02e63fa86dd016a24aa058c96b2032259a00ec3b5016208c40a988e3275224842b4891c80334984488400d8002002410a855b0d7e0304277864f0d32485c0068b31024200743438be50de6513494885d90bce0cf419d8321031a074c660928d082627cc0748019165e029e1d38abe8033483428681651172006438982e7071a30e412382430f3900667ba8f7f00323bda00ec1210d32156c27786bf000a2a348a781510cc202040a2923b003a0f3405389cd0a8e22dc10340a7876a31041c080ca803b001440d89e3138e26d40f18989014e2772006c0010ab6030490b86990c9e13bc2868009042a1afc2a2801d15d62ccc30580d50d0e11b45f286f3289a4a4409190e30bb2179c19e833b064247640d6818d03a648340068165251a190c3f581411172088405c87790f5613342288f31211a11e460780f50f850356004801d16662bac2ad80c1242e1a6427786bf000a1344090914f0cc205140fd401d8002156c06092170d32002435f80d5035a0074063c687289a048c8a7401d81aa06b42ad80c10c9e102490b869909de143400486bf0242453c81b81130cc251340438081028a19dc91d8159001a09942b7801d0a8e315c1e683cf228a284200ec00118720f541eb83970576031c067823b04f64e7c4ed92e101e6326c31d801d18f2308a063c37f0c76326c5b082d3018d05661ce83b518820ee40c9826f02b2119c386824f0406089c1558a8f14b62c9459583cd0b7e239a127c00105522cec9cf824f079a0bde1f98424849f36d44474159849e2a3c57c8ae9079a0562127c40f007a1fac5408a7f0efa093a11dc23b15f10aae20787eb0f7a4ff45908a5716062b9444080a6849f15bc25740d58002156c06092170d32193c277850d0012085435f854501aa1a1c5f286f3289a4a442ec85e7067a0c4419d8321031a074c2d88bc5109e093c15590ed0a8e51ac1738a8f16560dbc51742ab874e2acc55a8abb211e2ac2127d1cf001a0504110871305ce0bcc876840f0fd61eac19c8f31043108867bb84a91b0d050600681650ae21ea43c985351f1e1e747cc946b0c763cf206ac0050d32156c27786bf0242453c33081451356001415540c79802031a060c55b00f6) (ReplayFast.packedGroup 6 0x178a00ac29d18fa26643f18b4f1319003634c80150002268c57f8b1b150e001433d86090c4a168c379800d281613cc9b38af103162c6421e85bd0b7e0fec58b40158ac600544d48b0516522bdc33d862b26ce2a345168633079642c405990ad0ff210242ed873f059a2d1200ac0010d821a6400b839d075e0054002831f1046520c1dd81d503160334109828913d900560f48123002a267200bc8030d322e2c2078061000a005c57a8067a6ce2a2c581862d1455005e00086f309e6138c20787e31fd642dc3f587ab0f7a1fa42868b8b0b1a1a34a2390ab077640840c5854d1082116c22e81f100ce4d9c576801713d5019e855841100ce284442185bd0b7e0fec5444067a88e1a342c683cb1446005e33d87d706320d9c00b93fd0b721dcc2e2840c80c31f8c7f587e90d32267c4ce867b09ce269c2c6868d21561f5c4c6800106260f2c4c3897b0de618d427980d4807f000c2ac801d00c200fc0558b1b081e1f8c7f580b4807f1e6c053803e80c3000c2ac801d00ce2c6c03083ad0a66294c04c8afe80cf000436080030ab2007c00e802b0d321e6c01f839d075e0eb45008a5913520c7c3798dcd0316210201fc6e10ca900ae01f802b0ace019c5688b71078e1a2433d85db0bc235ba033c6250c122ae457f867b1add00ae0338b1b015600ac065867b026102ae1d38ab880cf408c0608abe807f00fc2b38067075a14cc5298aff16360266810867b0776017458c40679636103c3f18feb03120544552403f80ce00fc1d68a5301822962033c001035a1a643798067007e0e7492f8841012e273497992e90d95019e00086990de613cc278831f0d0e1b040d6803f073a497ca41884101aa025c2f493db139a48fc986403f807e2c6c030c40f0fc63fac8658b18807f1b8406091d0805718243128d6f15710076599801f0006156458f8b310c1200743f587e30f7a42dc01589ad000a2c24548803f224a2bea01fc68726ce2cb451886230d2a08a4923911b0b762c9c2de84090b32513406b89f280572cc4304801d0fda1c643f190b70fd21e243f587ab0a1a11c42a58afb0e362c24273867b2606225459685df0056134452e812f16d2069c283842f03be078414282f10b8e18f2015c609003a1f8c3f58b09035a1fb438c802b21c60ebc00a8a04805742dc98185df165a225438d854b0f561ed4304847100562c9c2df942709f618fc31e83ef01fa09149a581df025a069a015d0b72606177c2f2845f035a186c0cc80010f561cec30487ef2286534c502863f234e16f46b9401f800615640158b33163a007c597402b80f600ac01f8b1b134601844e2856d0cf6030a030c60916162bfca22867b22fd00fe01f89a90ace475201fc0c1053a1f8c7f5935d134100ae03d89ad1662182458a8b1f018e007200fcddb162500763558b08802b0004360902121b60f5a004c3bf1ff5000e004855b269e193c00480030ab6007c49683eb003a24ac48f80610fd61f8c3bc8feb005601340a3801512361d1448e402ba752249c0aa90aa803b156c49683eb007e007402680670ff21fd43bc86dd0056018449c89450e8a25b2030c0890d5500ae498894f0e8a24f200fc00312560024001892d269e156c327818f0ab6154400f83810ab61afc11f8de10056081c0309083073a0b6405c402b811208fc0158de123dd02263048615126d00ae11f893111fa18543488088803f00041c0855b0d7e007c3438b770056078c33a81650d1608fc04482070132420c2b687f5129237544994089822646c2034c8d30ace257a02fc0ab00d2236200ed34f08d20fb49f98e22801b17045134003800600242ad800d269e193c03d89ad18fa0adc4d5400d80124d3c2ad864f00f6000c0068123005607a2006c55b0006002400685510002156c015801f04de4d3c327807b0d7e0fac2a9805f07220e3c52489ad003a022426084c30bd218d499c877713360acc17b860b040a25dc4d58e510fd21f8c3a48feb12fe522432b916680bf0644327807b135a017c044c01d051e02fa02fc4c1098617a431a93390eee20b2015c6bf22860ecc2a88191080e046416c400d8ab615440018009269e156c327807b135a0fac006802b07724b143ce89cd0616017c28889a08057000435f831f05b249f41ab8205003a154c1c9802a803b00744f1402b933e26ac147947f00020a3c7288127273e1fac3a1828d12e50036000934f0ab6193c03d86bf003e0c7c52480bb070226b49a7855b0aa6064c925808901023fa41ff8e2301c200c4015823507760b9c0e8828f040e003400e402f835a03cc58f85611629007e09e813f005e0522001c01f035a00242ad934f01f22cbc5998ac10c4a36a40be864f162615b4001818314b503e60008009003e156c35f934f07d62cbc5838ae9166618943278b130d1e15b427286cf0ff21fdc3da87790f121d145b48af914b611a426184c1267217a431a8b2b09f62c948a18a03226e0b4416f4043971215845c1401f803e00242ad934f0c9e010c5988abf014e2c441e3856d0ead010e2ad934f0c9e05f41f5818d0ab61afc9a781ad0aa60fb41ff80851c4606b41ea8c57061603e4021418d8c122bac58490e31586476440087eb14621de43a28afb08d24e5a0bec1ad07da492c0a4c08907fd007e004855b035a007c0a4801d166105262ad934f0c9e0fac0a483eb0aa2)))) (q (q (q (ReplayFast.packedGroup 6 0x1de48de847723c2092407b8435041607d439586e3286209f2105ca6b07e218443bc91e108a611dc07b820b0b2a2834425884d0b161ecc31c84a721be09f4a04878684fb139c1f887c102d21412105ca6b1fde1b7c3f6917d14f107d60fa827d04150d3e9c1931e83f709bc9b5925f03f6088a096c45f02590be617c8f9a869b0874a2a434b832601ca1a1c0dd18c6070488f4341800a26b219fc0c310e10cf607682390c763d42199c53b0509086e2e8821b16f10c6e033892a82ef15e40f141518a7605dc0a840ab8af615fc2bb8284809721a402540218156451a00fc021003d0a16010828484ab008412a4229804208a2121c0210485000e010800283c700840f142c980422262146c02113e509e60108d0c848f0084660420f804228ea0dac02126e506be0108378808b008402241a1804211b20cfc02110b5054e010886281c3008422240bd80422182046c02110b901de010885680eb008438b407380421c32038c0210975016e010882280ab0084422405180422102027c02104f100ce01083e6804f00843e74025804200ca011c08d0043013c02a802309860094010880500e601c403a8077111201ec40b8813103a207c84887f50dba502c33d8814804b014402a89d48047008c402828d00f5008e4088021804a008c6dd8055035a01c40108247017a11fc2c3819e804b00840388055035a008c1238a291b76013c3b4805102a61484012807700b622bc459856711560384456883f07fe229c1e78587004e0c6c27f805d1161016e02a80231b76054c028805b0afa39a47e985151ce5016e0a98055009e01440138e2d0a1e14440db8d46804701cc03880230042068405e805b035e0cf202dc05500a2054c290805a834306b40108023032e06b42ac8051009e0ccc1e14153835a01c402a80210342091c0d081b524ee054c02dc1ad00b5054e0d681a1036a156493b807700e60b2440280230042065486384e308c601c40128075067e083c1f584030c36126c81881532286228c44d8bc3108d054e03981ad08fe01c402a804f1c1a07bc0a9433f8a56013c02891908593015446088af09d6228445e840b1fad06d60d6911c834306840d7c07300e20fda0d0c073004604e4402802100a2013c03880bd0aee336a02dc05b114a15ac45940c5818a415a0a9c805004600840d6819500aa013c02882c90e6a06d40d781a102a50cf609c819f900a008c01081ad032a013c0288bb3016227340cf838f24f50cee0d98d54851b1604146424182c209020dac04f00a2366c0da87348673186c9ea433380e601c40f7432d8d2a18ba0a2c69902890ca612b8b628637355c0db81b31a89007e3438717003d0c6613b820286234cdc20e42ff8d064e3a167c5b7125616dc16785b711d10bf649689230a9e242217bc09d16ad0bc630a8cdc848309041b184b085db05b489d42e9855e0c7456b8e2e85bf04840e3918e85a3030c9ce42cf87422422166c33111d10b262528d4c856f001447442ab871e4d4a0e2cb49168e26dc59a8a330d1a0712154d42312550a9e1e283bc853b14eca264293a41e4a3435a429197ea0f341df8ac2851f18d4833428d80a243aa145d34f0a5214fc29040bf828a1a142d892970cc202fc37d4289a2b61f42143c69902390a1600185888487084c11440438486010c4f24271827e447a132c00511c509561388dd0805f00bc554424fa8a2130a123cb451e1643ea122c3b30ee108ee12a9328805724b4491802b123d019e49680671245010e11d8042848708ec4e8856d0abe275a11dc5670ada2dd20f1c577000505060a081e2846f2bac3db8b26846b3ec47d085011c0508c63258ab88457159c7f786df0ff6517a114c6991082032a110c6250ebd085655984cd157d07ee041825928d9000e2bd800283cf0e7c2768512828315b40a040e381c624520f1cb150ad62bea0f0d42b15d50496082910a8003000409241df800234da0e8c001149106360008dcc8307000493e417d80020b3a0b2c0011a750556000829282670004099415180020cb20a4c0010e05051e0008480827b0004390413180024dba096c0010fdd049e0008290818b0004062411d80021dea08cc001286903f600090a881f3000438e40f38002436a070c001273d035e000928a81ab00041a640cb80021bca063c0010969030e0009374818300041a540bf80020cf205dc00120c502e60009290816b000492840b38002495a055c001023902660009084807f0004301401f800219d2006c3c91521000e001800d003e1564491401f801a24ac001800d003e247c01f80679252494c48e403f8cf600fc2b38929124e231402e936700c327a447b403fa2ea1a44346890280574f9c490401f801a24b200ec8e11fee23d2006c00d0006156458e800d003a000c00f802b0ff21fd484f803f160e4fa457c403f8f7a1cfc5478b2b165e26ac00293670a4e28bc88d82290592491c2de9419140500ae00f800d003a000c0158af9151e1a447ea402b965642ac4d593670a4d007e006801d0ace007c3fa909f237e2c1a00fc56721962caa00bd1430245005680593da801b007400f80030ab200ac01f800d002a02ac55c8d8315fd0056015800d0ac6005455f89a9160a2bdc3f89367145900562b18015002e019c0304017802e4d9c030cab315020e9c6ce88b4802f1a345d3805d1cfe) (ReplayFast.packedGroup 6 0x1a4ca6a84e1226a13240eb8091118a01240a1892083fb1b04908818309c609bc1cd85d9040a275490b840905aa2e2c3918c67125a0f0c462818b07a2024412188e30d2242c447487f90fee1ef413f832d12c907e6157926704ba11242e941f392423444495892d124623dc34b919a834b083c18d41a39c360cc47b84043840e010a039c19300e6154494a41099ec2392c0de8d7e81e337041fa40ef817e246a058cd2d177234ac0d980b0802300444d540919202241447e906911f102369428d788093396c0468049012102be38383b08123075c46283bb125a23dc49186910ace466c495408d83ae2ff40d180b5199d0126024808d16c207e2024c049011b064c0c8806da50a4a540124049831e396c024808d1b6e01b43d38ccf034a231416080e5078501b6024808d031e396c5fe80911c624c7c086817f0582068c0368cce812309b4046c0491cb62ff404681a3199e1e9c084806d854a01b40be810901e20c32046d163031e07f2024c0af0092391c1288090809303bc6db808d1c8e0e5c6a5818f1cb609b47188049199e0abc933831d034a3b040f9426d831e077413681fc811b03bc0c98191008a199c8898213011903be0c7916303fa02be72d818f0346333c1408e31015e09b46a580ef245e48ea077ce47072e063c30f82b107ae09b43df8e4f19e209ec07782bb06460cac5ea4323a59e09b2140d16306ca01246db41f9831e396c5fe80b5199e07e40d1c1a5034636dc8b18e3083f3396c723818f17fa02d46678281072e236c65b9267063a246c4928929017e07e4a33891e859b08fc49642c19c9e396c6db87710599094672d828104a2333a0f9c8e3011e07ca128c365031e23148c083c2815f391c72d80910502333c1ae808106ca38c4925826c8123396c6a58e470702064c0488e310582236c974826c812303bc8b1935b1b6e333c0d2809106ea02bc71e86f50ec60ec4195833504a238d2160c1931cb6393c160916326b636dc3b88ccf0662069447442c19c62236c72d826d0346333c917835c83fb0f0c46241f3858238f20a9c12b06e20cc4474877120ae0fb419181528093391c6a580ef009200dc13d8107047a11647278167049640ac1c492ad03e60aec0fe8e3c8713108c0da8e73086610bc73684891cc90a46148898c870f3dec72d81bb1b190dfe61f8026800f37d47ca8e5b1f16529400340498092304a1bccb27163e2c247578aea86e700742ab436f85c24c4a04cc92d125224944938921013240621b6c3c1062e1a447484367927202fc4b640a986ce03bc05443679aea03d465242c581ba0b1463243618d7a398a145c69905150b6636082d886b70f0445a40dd81ba319a1abc69106ad01161d9804484ab0e9ca1141e9800a07a20a9c25502a50d5e1e0836c86ab4a74735413d822204f21a9cfa51f5e39847008f9f0a02001a180cde31bda0d846d840fb860203ea197c7fd104d0b0e13e82c3034a344c65381bd19950a860df81c11a810986a07917705d5014603a801f031a0142129c6630cda148a07dcf29060239841b18f6481e3096471a827b04a638f412f8e4f0542396c19782611cf2021c04b924b1b6e300c0b380f11cda097c72782591c6a0a8472d832f04c21c2c2d78c3314a903c621a880d01e203ec6a58e3103924bf21a4c69303dd0d061a4915c8587380c6d981bd1a5d09f67be8e53037a361a124cbf3061d088e1118249036606dc66580b51a8509266cd80b51a25088e7628e2919b206f405a8d54841351a47ba41f5991e24a205fc92d063602fc48f891d198e182c495908f02e24e2484885bd0fd624843bc86f107d61afc34c84ef0a7607d205fc91f123a331c3fc87f50ef21ef484f86dd2712088c10484ef0d321afc305880b0de2259c1f5853b24d602fc20485bd0fa225aa111d3e912c108263fa86dd123e247466393890412256a105c56f0ad62572104c86d12d507d605f892482e3182c0b89388834f507c15e401d8aea0072052c4f70049026648e840b124d00762be80028037497c111401583ea2c2452e80151662181c273892d1666001409783ad22b2459c4d687ed07d6201c38c81a715f607740f1874a802b281400a8a5d161200740978387060e534c1dc801b27490076471896f12e2381400e873d0585005652e820b1612139c0fa809915b22b6c30380a50c3e2464641812f22b2459c2d087ed07d6115c38c8ac709aa0052052cadb13ea121c2df8abc813329745848595141a07d413e8b330c1e08242738249128e04bc8ac83ad22ce1fa43f685a107d61e2438c844f0a0e06ac0d380990a5602940ee800317ed092622b876f0b410826599860f04fa297458482090492281a104c60f04120eac7fb85a10fd2115c3a48a99062652244a34249a24a1b7c3f6824884fb1b0452e8b0909ce165450681f50b161aec079827d172a282c55783131726184c87b936884fb1aec2ca8b09141a139c52e81f504fa3fdc3f487eb0f6a2cb4309919f155909f609686050d8203cc2738595141a1aec4f882490fd2467c5044249a2b20072105c20b068224b2105c3810a8a06b40cc41f596122bac1f884e703ea1a04a1787a10f3e1b7c3da87890fda46f41058509066a52544b8420b89ce2da20faca5f14d607d480393a10f5d07d652f8a6b03ea1e849bd41f58b2a29ac506861107e2114c425884d0f6a)) (q (ReplayFast.packedGroup 6 0x1044cc897b0136005c4d1899f135619ec35b805b2206468c4d3934f0b7a193c4c689a1062e1394032409b935225ec0208999133e26ac33d805b133625cc3a081570fd61cec86988c48083032c3439143063e231402d899f135619ec4b9949d0fd61cec09180171346266c143809b12f601044c6409ba1a626a2020c9a10d2e267c27288c500b626ac33d8973293a1fb438c87e3133602b409186b7135a01042b4899d0c6a026c4d490cf061606ac0d4812b03ba078c63b8bb506d21baa065c987135a23140f4898d0626263402d899b135646ec3f487490fd61ef44cf8017134619ec35b83371352433c1af89a727fa0bfc204864f1341005e46280fd0196005c0f440fd98fe032e4cf89ab00b60bc44cd405d82fe032a02dc9ad133e26ac33d813f1346016c30d80fd02a6267409689a712f626a4232805c82a7494c4d440fd935619ec4d389a90522017202dc9ab027e268c4cf867b134a183c8be915f0fd626743de845f09aa269c856805b1c5618d41448c751351016e4cf89ab027e268c4d2860f0cf6457c4ce89a7215a0eec31584d508be45f43f587bd01fa016c810839d135231d465e82890c6a30da097c97313560ebc462405b81fa04fc4d1899f135619ec4d493e713421a6402d89a70776017207ec99f027e268c07e8987118a4b3c0f4812f015637d207ec6c113562694307839d22320d643f587e3133a1ef47f583b901fa03cc310897b1352269c63a90ab0b720afc65e410fa4ee043a09fd2771342267c09f81530ad2043c4ce4153935619ec020413f9356267c33d9277134204fc4ce8569008104fe2ac92770d7e1cbc26a9295227251f44ed849f026251442c4410f8ab2186c50f872f252a0ff420e4041935a26ac4d48041288903c625484a31b25023e2b2856715f501c60e081bf1a9501a6250841b0651015e09f8585000a07bc0878101266e047c03880cb263e015c2bf800500d20f5c15d80fb1ebe0be479f816f04963e546c68d051f2210cc25486da80d3001408f80fb05f20b7c0348f7b011e4a1410f8387000a26344c3805f0601023e0028199242e03c41484069800e0abc0348ba7011e0b0c14b40fb819e001c2db40578b0a00140f780e901964c7c0ee80fb0afe3d547b88c4105be092c30c80571f663f849db8e1b1cee10cc01b83768287187c23040fb8afe0e7400281ef021e040499b811f00e2032c98f83b507720e046508c4105be02540a19217040e03ec65a89db08320ca457d9129081e1f8c7f5899d031200e207dc095000a03ec1638a1b142a25e41a68a188287497c11980fb058e286c50b856712f103c6161822f038206fc2688d4081db17a46ee40cb800a0d2204ccfb3037a3662039c083047501a613582b50bda0ba202fcef91de60cd47af4049975e0f0a00dc17f0f19004602481cb000e15fc6508587266e041c13793350d8204c422c83d700be4d5c00d93b10021006e0248007020e4b540e581ef03020f5c22c86c1026209bc99a823d22c61dc42bf805f0b0e4d5c14785210c42187c0968097032e006c06f85a901861a2c7cd8f711c360cc40a984d1130e294c9ef8a4e80bf041c81682608093001c3608131020e09bc99a820d2042025c22c91830ce60c9c024800511c640b42bf82c68093431c0cb401180e6431a003c2af24ce0c7456b80070022064413780ab0d4e1ab434e85850b0214ec2a08557252a4c343398c67073610741dd84c10131004600380110a7601ec68880070a5609bc65b92670a7640e40244011a4ce09bc65b8007207214ec008852b009302ac2c08c7106f22b7c56e8ae127ce2ba2008c0070a7600ba003c01104de499c1579211073601240e583bb000e081465b8ad7063a1b043df822d266e040426286af030602ac2718ca10802017c03480cb18e2386c7f08fcb0a022b72065c0cb01da2bfc2b389b881db03b411c8f510c762bda065c56f0ac626544eb82cb13b101a65938b1f046e2dcc575867910b1017e024826f24ce0abc00892110736072c0558cb7266e328420086c10306052434f800715ae0c741168101098a07741dd82b50c0a064c039901f21aa01140fb940f00be095c57d912914ce42b457a405f98e22bac56e8adf038a1a3c8f74049800e0a12008c007009200441424049855e4a148108049230500460e580108093113412e8660802300448b18770802309bc1578205196e499c0088a4f14aa296c8348a4a8037047c00d4011a4ce0abc1378cb70156165c1dd8007040a2b5c008855700e6497410893370ba50046055804900224b4471b80f10c7620cc10c401180222f24a138c71164e159c58b404996662cbc58e8b0715d208ac4d540078b0e07e413782b50c0a32dc56b831d055e012492e866107360eec81680070d32513428f80cb0a4619dc16a81d5202e503c001855718ce23a449688c511c63c8c0d180690ace42b44b04007855e40b418e81f9028609bc024866109b211ac56b925d0006155c157839b034a0ad45d683d7281e388465081970b4e046c3b88c6711d2017c0d18006834b0eec0c7807b03e5050e13781f9009219841cd83bb063a499c157814300f602620a1c12507ae40b4a074049855e499c00192110d82060c441834118ce0124109837d00e60692024c003055e499c1378cb72422220c1a08c67063a0e6c2ec81fd0d521b0434f820515ae) (ReplayFast.packedGroup 6 0x6c00c837b005a4bdc142402d8d62006c00c837b005a0c340888284805b1ac4354869f00360064001837b06fa1afc13c802d033e527c01884630c3e01dc05d93d7092a0b9429880b707f2091a018c01b06fa1abc8d186b10d521a7c00c800300620b6c8108c21006900c618186b10032000c2c48031002d00d635f80bb07da00d4202805d017d00d618482e5224100c634f801b0d7e01d4358801900060df443780bb027a050488f82dd017d00b600d869f0d7e00c40148e41003e0b5c2aa81550319006600c869f003615540d04019803200d42bf86a90d3e006c1be837b2482047401886bf00b6046435886af20860af499b80b30202041c0468345026a005c24f802d00722bac0388c708073127c11783cd18e229fa016c49f00d9006601a857f0d521a7c00d837d06f6490408e802d005200c402d81dd0d7e0f5402282772086039415e933726b602cc08083d700320e3c3a78bc5040a085c07682eb08064e2c310807300d2005c03e803905f101a60348afa80fb121456f814118e101ce462892d1242070c04840358afe01cc35f801b06fa1aa402d811906f61a7c35886af00ea512c94a85570166493c1b2834b0ce60f5461083b7074a135c0c49493058600d2039c05b00361afc34f86a90d621abc8d18587252a155c0599043266e0d2c1f0810702860f54610806d80ba16d456e405b80360dec1be869f0d5215fc94a819f005200b4920811d0396063c0e4916300b60edc1d28bbb06fe0b9c0ab817511c5016e039861f0afe067c34f806d0d7e006c1be837b248206341ce81c9031e072c354811d06f6161c164807b209a016c49684c301e224344a1835b11f501ce2bf819f0d3e1afc00d837d06f649040c6839d1c82089c35791a322c6063c0e586a9023a4a54014801f0d620dc425f807b00b624b402e88fd06ae243a036c01b0d3e15fc94a86bf033e00a42aa801e806b055c7298d8719fa3de47bf80351e69006e00d818f00d9006e036801b071e01b400b801b0d7e1a7c35486b107724c9410081650aaa4a5427781df0d26410c0399153221603cc6fe8405050a024c07a82cd06a501ce00d806d0d3e1aa435f816509de077c1008017073a1a4c82181aa80db0ed400d405d9f5e3e7c2808e00804b0c9c0124041867e319a010c2f70329006e055801b00820b3c35f869f0d521ac43578021252a01cc02e806c80e71a7c35f86a9018602ac02092950042006c1678073000a2b8a039c0ab0d521ac4357806d925a535409a94a5121e253c1ad88fc803702ac34f86bf0d52030c02082cf0d6204dc94a93310306047400d8001050a01b4039819510e2308404e9121291e2312039c00503b6248404981e680db155416783d507a6001480a89211052079a020c0ab0d521a7c35f80c3032601b40c791510082006ca6a86a90d621efc34f86bf072a060c08e84f50aaa1074039828500fa4cb463380cf03ce248203ec285000e02d422083c3118a07a40f394a5138501ce349825b1b960c3c14f817c80831afc34f86a90d2602ac061804100e60e541698163030501ce0c9806c808302ac09b818f0d26410c8a8807d04ea4cd41578c67118a033c07c9145008201cc7f840f98d7e0e540c1816305c22d5a03ec18f208645448a9807d072e4cd400380f880fb063c8a9904322a21a7c35f86a90186064c942802509ea060c1cc9335055e319c03e88c482c719cc27b84f503260c64012415d82c639640ae8df282c7058c32c417b82f6082c4a341c580ea2bfa0d7c3150d6e1fdc3fa87d70dba175a02fc05f0fc106ae15581ce835313c432f8521244651320d2c539082a073490c40cda4be065c09080cc8323062c1144051806200a4028418d864206320c4c92103ea3d1472285111e9103c67d380f11b2a12b47d1417184622c7a05fc94f017e2b720b7c0ef1251005658f8015164d038e233802480eb06242bd85810b0e400c94a817102de06242c38581013601d4277850d031e064434c81a1000a0adc9dd894f01c625b20c8c1890b02161c0c784ef01362e1c00286990341062690b82df066503d61e180b501ea44840bfc1bf1abd01d603a921682e314842e5828480eb01d4055816e80eb49dc27780ab203e400c0c78075017e23e449d890b0d320d6c0d082a880eb02ac80f80a3252a00143438075050d05be93b900305be3b1c42f903682b314ec9bc415785320a520a9c125078504fe0e78016825b0d148cb820282570c2c0c241238896112414240fd863e11ba03ec1f500f903e663388c5060e07d45f540f5a59e447a065c497269d00361e7800c818b1a7435880c4806b093401a80f502b21e0a056c63501f1022e51890ab145501be045808304c6008c0d7806e8137000c80f406580ca0c12033c09d09721482032c25f10ed016e5c3805b077640845cb8061256e0d1c032810d0491019602d83bb204201841b2892d0156161c11f818f20fa072483d90e700ce0d9a02dc06100b62e1a030c0611259016e0bf83490776063c9a4914d27da0c6a020c2752651005e00b89a5133e26ac02d899b135231d4a3c4017933e26ac33d801713461afc06580411332019404d899d08d226b46fe897309fa263204dc9a91356016c4cd899f0136468c2de8170813726a4313805b133626644d5899f0cf625cc3a0826702ae1fac3f18751201e0a449e540658196))) (q (q (ReplayFast.packedGroup 6 0x16f43338469050a026c26a84db09964a5400480890d7e063c022801704e64a7410b80e126c603f443f900906de029c05780b1045e0f3453f80131ee204ec78240b1805a2c52057c273002e11ec0f08222814f24b411f847a80e700d40018ffd000249741428469252a527c0448021259e0d2c0c7812b09b6083c539807280f3514471140358b0e01e40108075006a01441f68d7908d2029c080809d1c46007c99b932a814f01e403a803500a20fb418884c280f3063c053853b02ee4a5403c40a788d2161c2bf8001252a3ff4801925d071604049b18e2280f3160c0c0924f049d006600c807880fb05442c44019814e00646a181b71c5101363338673010e013203cc0791b3501662b3856d124201d44914011802e0e0413d80df002202c43ac805900fa02bc5ab40b78766006c008809181ca4c7c0bc877080b301640af8eaa80f306c46b0405982d605840b38e33234a3722010c02100b20f52038cf951a0a3e2c6fa8d8d0dee396a036c06d00e236b40dd8e76809709f41508e5d0376363a010c02125a201e402c83ed03320ed42db933700ae16140ad8173016e012c22c83ff0b0e12846108f7d1ef23ddc7298cfd1eea14441048090816f0ed403c802100b216dc02b8173002e12dc610827c80430ed402c87c700f2005c2db8021090602d45ab402180f200841da80ab18cd008603c85b7076a016400b90170236008204fc199289e027c04d40a7803206e40e08d3880f302cc4848059002e24ac12a82fc80b300144958909056e24b445d88f68017005c03c800b07a60c1c02c80b7123e27ec1d780a6816f016404586290cf618241dd940b0fd61eac32084cb017624b405b807a817719ec30490cf215a2a2a02cc08b077652bc17a89ed0b460162005c01707a201e400580bb00f6242205dc3d1077602ec05b80bf26ce136426d8ab1157a188c3048687051a0a742de863d0f961f2436e8feb271242ac56540bf80ea0f443048ac31572428c55940bb899602de0e5833280f3002c00b807907a22b0203cc01700f201ec49540798a7602ac89b8307125601e4053839d03960a149968c90814f02ac1c78f3e80f30e941db8f3e8017002c59980a704ce183400583810776005c31280b7163a01e457c8457074a1b4203cc0b7163a189405d8ae900f224aa05dc38126ce0f4a05bc38100a202ce03a8034814f280c005c3bb014e189400589ed0b4627b41c08d9f06d9029e1dd8a0516120e14548408b91c601ec04580b3014d022e00483bb1462238c517821d011502ce942826504ee0c9405993ff10fe085c12e8b67253a174c41a8123038e2752059c687025a0a72053c19104c900f600480a7146202cc01e8075147100f605981c50cf602cc01e8075130100f601e8075142d02ce2b38016814f28c400480170ada28dc51a867b0ada00f450a4025864a0092052c4d90349026e27b837281330e7407d4019837e0062049c6bf0185024607b82ac805700ac495403b80764f12021c6990d95002658280931622024c04881ad00120e040218b31165e19ec347892923ee024c04881ad0702010c5988b2f0baa185c30786cf14022c8c3fa91430dba1572004ca8d012600d455f809301222cbc0048b1080971564087804a81272cbc03a8091151a19ec58d8b3109ce159c3488ff481232cc44948017000a2cbc33d807b00a22c6c0488af727d21b7c3f6949d140200c405387da8123005c494807b12522a34597800500a22c6c29d80ab01224f3ca2b8ae6812314ec34c8b2f03d607b42c381a500462f942e88b290b7a2c8c5a08283145a4d9c6e0408d81b2136c4ed407d80fa2d5a044c53b013501f669f8331016101de197835111d101ce12e887e80df036c071406d81323982034c1bf03663b0a02dc1270266001a028c07500f501360378be48063064434c8030808301ec01ac921121224ac496803511c601045a688da8083242401a88e3054e09a4496868f125614340208d110ad2247448f867b09ca4f943fa81af1ffe1b7447493891236156494a84ab009901064958113125624b4347803511c6242443e87f50dba01043228760808300d44718909125a1a3c43e87f7123e1394020404d8c3e1afc86384d50cce4c740c6801e806b24ac2868035005501061b088f6806b1afc496868f1256242449480350c6a11a448f84e500822d444928767062e23da020c92b123e19ec49683a5170e4f8a01ac929125a24ac484891d21221fd436e82b911d200d446d913f123d00d684887f90f7a249c3ee945d0fca2492018c6c107660142016c02d1ce639a473b402d805a3f8428a8fd2805b39a48ca401b8396408200cc1bd0675000600c801b06f60df435880750006000403d858900ee083c0b74001805a1ac4354869f00360064001807506f60df435f86af0002468c01a839d00b601dc10793d9017600c402080bf07aa308463f817b0469007e35f80a5003d00d600d8001005a1ac4354869f0032000c1bd837d050a1afc03b820f018201d401a803107aa30846fc912080630ecc6fc800680031ac4354869f0036006400186bf00ea00041bd837d00b601dc107806900da013479b803118ce0e3c092813e809b01d401ac2cd125a013401a406d8d7e0302034c153025d016e3588019050900d6496891f1bc20d9c044850a8063000c1ea8c21076e0e947bd402d8d62) (ReplayFast.packedGroup 6 0xae7a78f51167100a6007801d000e007c05580190b0e1614290800503d6008434c920100460b240528063106a0a741a2933d05164de4271839d031602841db82b305e600a40158b3321f20d6c02e8a9c80572d94000840f0dca32f43f190b704324dc425e40298002161c55885b502e243e456488588047098c5f24021893e125c89c8bc70bde086a00fc699000216140558017019a461404e806c800f007400780010b0a161c00c80ab05f2007c360802102ba000c00380230a1a018c34c85212402013c061836b032e410c92f80a3013a0a7482b8f5f019627e40548f851f2a1e945d0803a804302ac17c80010042008e03d802e8043007c360800f01560be400e80010b0a161c00c80630d324de4900804f09e601541b5819707ae410c00b80a320ae026406784d105b6159c2b78bfb00b6017c531401f803a003c2c28587003202ac010800d02ea07ac2908159009a0b245e380a5093e072ca53802921f2105c1d382151561007616f800f803202ac00780170f8e00040cc8ca124be008c63380dd003e0e4c00e910b22a60c2c03e8121018e1c540374023801e000405587c7002e02d4024400f801e01ec002801903a60ccc011802a801f0004007802d00f600640028333004600ac0a7939c805b01ec002833300624cb2007c07b0a1a001434381ad003202ac633911f18c600b436081871b420c7c1d9924501720924329894101d610a4256800f0f2a14d40b4816d1b8d00b60558c67073a01ec0028019076e0ccc01184cb005607540a69121174e43e404a82f304f21b9426c8b6480571a1c290920108760a3414e818503b1006600c810b0156161c0828001003e160403d808509b600ac0ea91228057006408580ab0b0e319c01583b7022204141ec9120805702ac00c8587020a042c000801f000a1a1c2c0807b0a1a06b463180470222319488f865318ce137c0748083010a1b041628da1063e0e3c04580b90d320b9c4a0871b22f607fc21484ad001e1abc069879518f61bf4035824d05da0f6a00fc017003e066200cc08101560064016858503da043408080570002003400b87c7206e497c01b82f90ee20b640a486af0066065c23e83d70056037c4ea808f01960cf457f4037802e02ac8c2806c805b00b400c8081015640dc00b8c67230a00748904019820e0064016c33300f500660428083010203fc0838017206e0062015c08d0159008e29d807a803f0d0c633401d82fe447a009c0090026007c015401380ea004c4918909125a24ac5c388f70d220c5c2ee891e802724b400e801300ea06b449586090d0e0c7c34c8031009e002c48f839b0cf60e7436287e31fd6248c47b831b28ae48b448d936713d10076496823f00ea005c495891f1246159c1104013802624ac03a892d0d7223a433e8923123e01fc27387e9124e467c47b4013800200aa001c01301ce000c0098021003a0b7c1938023002e012c013c00123d1008e009802100060074334928525a204340f5802704b214b406884430045009e15b857f00bd0076010928525a245148c19269069e14b4002806100ed004e001810d00260c7c0329064802700749748013003a16140e380410a42009c21c843b014a480481d8531005300042bf849f294a0a6a00ec0130082161400981c72402458c82b40138122003600081988007043411681cb05de000c67790568007072c08f944b039600841cb8395263e060408682ef266e4b545b09377001a0b6c001400d8396000484d810d045a2d8496a801702124c7c0c082ef266e0b4c02180df0832363c7c68f251f2e37dc72e81e7085200dc08b824106c6032454a40038002497c01087c7002e03cc91d800d007e07ec0018033028900364ed801d1b1a396c0de8f9a80071f1c01f81e521d200740388f9a800300240068013000201d400180ab044a12dc1ea80348003004c00693370052000c0d3801f032601d411284b7015600042c29295004a1064016838f006900b68b18459044a12dc82b8329005a0be45aa8a61075a01c201ac06d002d00a6006819300264cdc08f8075044a000c25b8017218e118c2ac865f0ce6199c27a8587069600d40008365020e06d463580d70d6a4d9428b863705c601b200fc00d00264cdc08f8075002e077400180ef218e197c3338587006a00040da86b5125a16f4490891d0fba1214481401380ea0024006800300520494142809d002635e41f680210d3a007a009c003005200343ad81252216021401a801301dd00d6863855906720f8424f4013801a02ac0018029024a0a143ad801700264c5488f80dd037e06e47184029801a005c009801981560f0a009c30b001b01440c780b2800700242348035011200a400b80190d0e004c00193150a861afc99d85770b021a7494a8ffd0126093c33980b5289e01e406280d902060e3c022803d00d200347304045a23e241c68e4029831e010200cc00302ee11a401a80890032000c94a824f0042063c03c810301b21afc05a8009002e004c98a854307ae00a4496890700b23472014c017004209c406e800d007900662c0800280271ab4001c03500060a147fe80010ce6497403980132496098c1074013806a000c1428469252a022400980bd0696005c04f830b07aa0062009c03508d2022400980411af1004e0f8802902b6021c039832b006a000c7fe800124ba)) (q (ReplayFast.packedGroup 4 0xc2c1e1400380024bcc000811b0156052c34c853b13aa066c3439237027203541428087053a00140d68003283e0b5414581db06aa440c0054005802e019c1e140038002066c34c80d50a764de408d9237050a13540d44001801e161400080070006001403d86870d32003416f825305a1003600d83648007003c00380010b0a161c00c80ab001a4cdc8218ca1175e1f1c1b28459012e04c41c182450c3e065c012811502524de40e8841d0986037c00a918507ae004429882db00062de40a38fe703463f8470d8f050e523f2a00ac00f000e00045d787c7026202ac01a4007803a001c00f807b006e007c03d800f0f8e001c0068391000213e40e88393230a02ac650801920864cdc08f80170b0e194425b86350eba00841dc8ba5002a014c01c8fb2804302dc0ff93232651007e003801d001e007c0e5800f003a001c00f80050b0a018c00c81eb0a421a649008023106a0a741a2800101560b2405284b726f213cc010827b006243940ce829300520a8c0768ba705f5008600c800f003a001c00f81eb0b0a148434c9201000a008c41a80ab0b0e0084145800126f2138c1ce944b0056103c3f190b7067a2bfc9b88adc8057003c2c28699003a4804003801f000a008ca2582c9014a00640f58521106a02ac2c38021051600ac68c83e30bf9) (ReplayFast.packedGroup 0 0x2600240009163000601ec000811b004e02ac001807b002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27967 : (runProg 6 (evenMask 217) (s27967,get4 s27967 0) p27967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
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
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h77 h78 h91 h96 h106 h111 h112 h115 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s27967 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3990 u78 78) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R Z6224 u111 111),Z1761,Z1761⟩,⟨(R u117 Z2751 117),(R Z7141 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z168 68),(R (R (R Z4451 u32 32) u96 96) u115 115),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1090,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1090,Z1090⟩,⟨Z1957,(R Z6642 u111 111),Z1957,Z1957⟩,⟨(R u57 Z2955 57),Z7402,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4807 u78 78) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1209,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1209,Z1209⟩,⟨Z2151,Z6842,Z2151,Z2151⟩,⟨Z3388,Z7552,Z3388,Z3388⟩⟩,⟨⟨(R u68 Z590 68),Z4929,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1447,(R (R Z5812 u120 120) u126 126),Z1447,Z1447⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6985,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3691,Z7742,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4119 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z913,(R (R Z5236 u32 32) u96 96),Z913,Z913⟩,⟨(R Z1817 u115 115),Z6358,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2806,Z7189,Z2806,Z2806⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4540 u120 120),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1116,(R Z5475 u91 91),Z1116,Z1116⟩,⟨Z1977,Z6719,Z1977,Z1977⟩,⟨(R u124 Z3086 124),Z7434,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u121 Z1270 121),(R (R (R Z5638 u32 32) u96 96) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2237 u111 111),Z6869,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3469,Z7592,Z3469,Z3469⟩⟩,⟨⟨Z664,(R (R Z4982 u32 32) u96 96),Z664,Z664⟩,⟨Z1507,Z5974,Z1507,Z1507⟩,⟨Z2599,(R Z7013 u111 111),Z2599,Z2599⟩,⟨Z3738,(R Z7773 u111 111),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4254 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R Z5313 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z6454,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2883 u64 64),Z7227,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4720 u120 120) u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1135,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1135,Z1135⟩,⟨(R Z2024 u111 111),Z6742,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7456,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z493,(R Z4851 u78 78),Z493,Z493⟩,⟨Z1320,(R Z5694 u120 120),Z1320,Z1320⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6907,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3546,(R Z7649 u111 111),Z3546,Z3546⟩⟩,⟨⟨Z725,(R Z5011 u127 127),Z725,Z725⟩,⟨Z1566,Z6050,Z1566,Z1566⟩,⟨Z2669,Z7073,Z2669,Z2669⟩,⟨Z3801,(R Z7804 u46 46),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4422 u32 32) u96 96),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1015 68),Z5364,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z6554 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2934 121),(R Z7261 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z329,(R (R Z4767 u78 78) u127 127),Z329,Z329⟩,⟨Z1172,(R (R Z5590 u32 32) u96 96),Z1172,Z1172⟩,⟨(R Z2079 u120 120),Z6791,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3341,(R Z7484 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4881 u78 78) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1347,(R Z5742 u127 127),Z1347,Z1347⟩,⟨Z2414,(R Z6943 u111 111),Z2414,Z2414⟩,⟨Z3601,(R Z7694 u111 111),Z3601,Z3601⟩⟩,⟨⟨Z760,(R (R Z5049 u115 115) u126 126),Z760,Z760⟩,⟨(R u65 Z1694 65),Z6142,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2729 53),(R Z7115 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3868,(R (R Z7843 u46 46) u111 111),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4016 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,(R (R Z5186 u115 115) u127 127),Z882,Z882⟩,⟨Z1765,Z6306,Z1765,Z1765⟩,⟨(R u53 Z2755 53),(R Z7149 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1098,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1098,Z1098⟩,⟨Z1963,(R Z6662 u111 111),Z1963,Z1963⟩,⟨(R u121 Z2981 121),Z7412,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1231 u120 120),(R (R (R (R Z5616 u32 32) u96 96) u106 106) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2161 u46 46),Z6846,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3417,Z7567,Z3417,Z3417⟩⟩,⟨⟨(R u77 Z638 77),(R Z4948 u120 120),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R Z1471 u13 13),(R (R Z5834 u120 120) u127 127),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6995,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3710,Z7749,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4143,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5241 u32 32) u96 96),Z935,Z935⟩,⟨(R u4 Z1827 4),(R Z6386 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2810 53),Z7193,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z242,(R Z4566 u106 106),Z242,Z242⟩,⟨Z1120,(R (R Z5495 u91 91) u120 120),Z1120,Z1120⟩,⟨Z1986,Z6723,Z1986,Z1986⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7440 u46 46),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R Z1282 u91 91),(R (R (R (R Z5643 u32 32) u96 96) u115 115) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2241 u111 111),(R Z6879 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3488,(R Z7601 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R (R Z4987 u32 32) u96 96) u120 120),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1517,Z5990,Z1517,Z1517⟩,⟨Z2606,(R Z7023 u46 46),Z2606,Z2606⟩,⟨Z3753,Z7782,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4274 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R Z5336 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z6470,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2918 57),(R Z7235 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z290,(R Z4740 u78 78),Z290,Z290⟩,⟨Z1151,(R Z5545 u106 106),Z1151,Z1151⟩,⟨(R Z2029 u111 111),Z6754,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7464 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z517,(R (R Z4859 u78 78) u106 106),Z517,Z517⟩,⟨Z1328,(R (R Z5707 u126 126) u127 127),Z1328,Z1328⟩,⟨(R (R Z2318 u13 13) u46 46),Z6912,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3566,(R Z7657 u111 111),Z3566,Z3566⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z5019 u106 106) u126 126),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1570,Z6078,Z1570,Z1570⟩,⟨Z2678,(R Z7079 u111 111),Z2678,Z2678⟩,⟨Z3826,Z7810,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R (R Z5378 u106 106) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1911 117),Z6582,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2938 121),(R Z7274 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z334,(R (R (R Z4786 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨Z1177,(R (R (R Z5596 u32 32) u96 96) u126 126),Z1177,Z1177⟩,⟨(R u57 Z2091 57),Z6819,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3355,Z7501,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4894 u78 78) u115 115) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1353,(R Z5753 u106 106),Z1353,Z1353⟩,⟨Z2418,Z6952,Z2418,Z2418⟩,⟨Z3632,(R Z7708 u46 46),Z3632,Z3632⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z5075 u32 32) u96 96),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1706,(R Z6158 u111 111),Z1706,Z1706⟩,⟨(R u117 Z2737 117),(R Z7124 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4072 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z891,(R (R (R Z5209 u32 32) u91 91) u96 96),Z891,Z891⟩,⟨Z1790,Z6322,Z1790,Z1790⟩,⟨(R u53 Z2759 53),(R Z7159 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4465 u32 32) u96 96) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1103,(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127),Z1103,Z1103⟩,⟨Z1969,Z6682,Z1969,Z1969⟩,⟨(R u57 Z3012 57),(R Z7420 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4817 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1235,Z1235⟩,⟨Z2196,(R Z6852 u46 46),Z2196,Z2196⟩,⟨Z3424,(R Z7574 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4956 u91 91) u106 106),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u77 Z1479 77),(R (R Z5862 u126 126) u127 127),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6999,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3726,(R Z7755 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4187 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u91 91),(R (R (R Z5246 u32 32) u96 96) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),Z6414,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2820 53),(R Z7198 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z250,(R Z4616 u126 126),Z250,Z250⟩,⟨Z1124,(R (R Z5509 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2003,(R Z6727 u46 46),Z2003,Z2003⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7447,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z461,(R (R Z4839 u78 78) u106 106),Z461,Z461⟩,⟨Z1300,(R (R (R (R Z5649 u32 32) u96 96) u120 120) u127 127),Z1300,Z1300⟩,⟨(R (R Z2265 u48 48) u60 60),Z6894,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨Z3495,(R Z7640 u111 111),Z3495,Z3495⟩⟩,⟨⟨Z711,(R Z4992 u106 106),Z711,Z711⟩,⟨(R Z1521 u32 32),Z6006,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2610,Z7043,Z2610,Z2610⟩,⟨Z3776,(R Z7788 u111 111),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5343 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),Z6494,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2925 57),(R Z7245 u111 111),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z304,(R Z4745 u78 78),Z304,Z304⟩,⟨Z1158,(R Z5562 u120 120),Z1158,Z1158⟩,⟨(R Z2055 u48 48),(R Z6761 u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z3233 u64 64),(R Z7471 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4866 u78 78) u106 106) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1335,(R Z5720 u115 115),Z1335,Z1335⟩,⟨(R u77 Z2328 77),Z6935,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3585,(R Z7678 u46 46),Z3585,Z3585⟩⟩,⟨⟨Z739,(R Z5025 u120 120),Z739,Z739⟩,⟨Z1593,Z6110,Z1593,Z1593⟩,⟨(R u124 Z2707 124),Z7087,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3830,Z7821,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4437 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R Z5393 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,Z6606,Z1924,Z1924⟩,⟨(R u121 Z2943 121),Z7281,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4795 u78 78) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1181,(R (R Z5600 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2123 121),(R Z6825 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,Z7513,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,(R (R Z5764 u106 106) u120 120),Z1394,Z1394⟩,⟨(R Z2423 u48 48),Z6961,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3642,(R (R Z7727 u46 46) u111 111),Z3642,Z3642⟩⟩,⟨⟨Z811,(R (R Z5101 u91 91) u127 127),Z811,Z811⟩,⟨Z1729,Z6194,Z1729,Z1729⟩,⟨(R u117 Z2741 117),Z7131,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4103 u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z903,(R (R Z5220 u91 91) u126 126),Z903,Z903⟩,⟨Z1813,(R Z6338 u111 111),Z1813,Z1813⟩,⟨(R u53 Z2763 53),(R Z7164 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4499 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1110,(R (R Z5463 u91 91) u127 127),Z1110,Z1110⟩,⟨Z1973,Z6713,Z1973,Z1973⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7428,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4825 u78 78) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),(R (R (R Z5627 u32 32) u96 96) u115 115),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2224,Z6861,Z2224,Z2224⟩,⟨Z3456,(R Z7584 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R Z4966 u32 32) u96 96),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R u77 Z1490 77),Z5954,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2581,(R Z7005 u46 46),Z2581,Z2581⟩,⟨Z3732,Z7761,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4203 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z5290 u126 126),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u68 Z1848 68),(R Z6434 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2865,Z7217,Z2865,Z2865⟩⟩,⟨⟨Z270,(R Z4688 u126 126),Z270,Z270⟩,⟨Z1128,(R (R Z5513 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2010,Z6737,Z2010,Z2010⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7451,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4847 u78 78) u126 126),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1313,(R (R Z5670 u106 106) u126 126),Z1313,Z1313⟩,⟨(R u112 Z2273 112),Z6902,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3503,Z7645,Z3503,Z3503⟩⟩,⟨⟨Z715,(R Z5002 u106 106),Z715,Z715⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z6018 u111 111),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨Z2635,(R Z7050 u111 111),Z2635,Z2635⟩,⟨Z3786,Z7797,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4369 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1887 53),Z6538,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 Z2929 57),Z7252,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z317,(R (R Z4750 u78 78) u127 127),Z317,Z317⟩,⟨Z1163,(R (R Z5583 u120 120) u127 127),Z1163,Z1163⟩,⟨(R u112 Z2061 112),Z6784,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3317,(R Z7479 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4872 u78 78) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1339,(R Z5728 u120 120),Z1339,Z1339⟩,⟨(R u112 Z2376 112),Z6939,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3593,Z7688,Z3593,Z3593⟩⟩,⟨⟨Z748,(R Z5034 u126 126),Z748,Z748⟩,⟨Z1659,Z6126,Z1659,Z1659⟩,⟨(R u53 Z2724 53),(R Z7103 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3839,(R Z7833 u46 46),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4446 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R Z5417 u126 126) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1948 u46 46),Z6622,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2951 57),(R Z7288 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4801 u78 78) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5606 u32 32) u96 96) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2131 u106 106),(R Z6835 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3382,(R Z7527 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z583 68),(R Z4922 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5795 u127 127),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u112 Z2493 112),Z6976,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3675,Z7736,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5116 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1739,Z6214,Z1739,Z1739⟩,⟨(R u117 Z2747 117),Z7135,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R (R (R Z5125 u32 32) u96 96) u126 126),Z859,Z859⟩,⟨(R Z1762 u106 106),Z6294,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2752 117),(R Z7142 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z169 68),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1093,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1093,Z1093⟩,⟨Z1959,Z6646,Z1959,Z1959⟩,⟨(R u57 Z2956 57),Z7405,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4808 u78 78) u91 91) u115 115),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1211,(R (R (R (R Z5612 u32 32) u96 96) u106 106) u115 115),Z1211,Z1211⟩,⟨Z2152,Z6843,Z2152,Z2152⟩,⟨Z3412,(R Z7558 u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z592 68),(R Z4935 u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1458,(R (R Z5813 u120 120) u127 127),Z1458,Z1458⟩,⟨(R u112 Z2498 112),(R Z6989 u111 111),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3692,Z7743,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4120 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z914,(R (R (R Z5237 u32 32) u96 96) u106 106),Z914,Z914⟩,⟨Z1818,Z6362,Z1818,Z1818⟩,⟨(R u53 Z2807 53),Z7190,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4548 u126 126),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1117,(R (R Z5476 u91 91) u115 115),Z1117,Z1117⟩,⟨Z1982,Z6720,Z1982,Z1982⟩,⟨(R u124 Z3087 124),Z7435,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u111 111),(R Z6870 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3470,(R Z7593 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z666,(R (R Z4983 u32 32) u96 96),Z666,Z666⟩,⟨Z1508,Z5978,Z1508,Z1508⟩,⟨Z2600,Z7017,Z2600,Z2600⟩,⟨Z3739,Z7776,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4261 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z6455,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2914 57),Z7228,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4736 u78 78) u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1136,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1136,Z1136⟩,⟨(R Z2025 u111 111),(R Z6744 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7457 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4855 u78 78) u120 120),Z512,Z512⟩,⟨Z1322,(R Z5696 u126 126),Z1322,Z1322⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6908,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3547,Z7650,Z3547,Z3547⟩⟩,⟨⟨(R Z728 u13 13),(R Z5012 u106 106),(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1567,Z6054,Z1567,Z1567⟩,⟨Z2670,Z7076,Z2670,Z2670⟩,⟨Z3806,(R Z7805 u111 111),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4423 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),Z5365,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),Z6562,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2935 121),(R Z7262 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z330,(R (R (R Z4771 u32 32) u78 78) u96 96),Z330,Z330⟩,⟨Z1173,(R (R Z5592 u32 32) u96 96),Z1173,Z1173⟩,⟨Z2083,Z6801,Z2083,Z2083⟩,⟨Z3351,(R Z7486 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4882 u78 78) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1349,(R (R Z5743 u115 115) u120 120),Z1349,Z1349⟩,⟨Z2415,Z6944,Z2415,Z2415⟩,⟨Z3603,Z7699,Z3603,Z3603⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5052 u120 120) u126 126),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1698 65),Z6146,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),Z7118,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3873,(R Z7844 u46 46),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4035 u78 78) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,(R (R Z5192 u126 126) u127 127),Z885,Z885⟩,⟨Z1782,Z6310,Z1782,Z1782⟩,⟨(R u53 Z2756 53),(R Z7154 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R Z4461 u32 32) u96 96) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1100,(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),Z1100,Z1100⟩,⟨Z1965,Z6666,Z1965,Z1965⟩,⟨Z2999,Z7413,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z373 68),(R Z4814 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5617 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2162 u46 46),Z6848,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3418,Z7568,Z3418,Z3418⟩⟩,⟨⟨(R u77 Z639 77),(R Z4950 u126 126),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R Z1472 u13 13),(R (R Z5837 u126 126) u127 127),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6996,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3713,(R Z7750 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4167,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R (R (R Z5242 u32 32) u96 96) u115 115),Z938,Z938⟩,⟨(R u4 Z1828 4),Z6394,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2817 53),Z7194,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z243,Z4592,Z243,Z243⟩,⟨Z1121,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1121,Z1121⟩,⟨Z1988,Z6724,Z1988,Z1988⟩,⟨(R u124 Z3092 124),(R Z7441 u111 111),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z440,(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126),Z440,Z440⟩,⟨Z1288,(R (R (R (R Z5645 u32 32) u96 96) u115 115) u126 126),Z1288,Z1288⟩,⟨Z2242,Z6884,Z2242,Z2242⟩,⟨Z3489,Z7618,Z3489,Z3489⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R (R Z4989 u32 32) u96 96) u126 126),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨Z1518,Z5994,Z1518,Z1518⟩,⟨Z2607,(R Z7028 u111 111),Z2607,Z2607⟩,⟨Z3756,(R Z7783 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4309 u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5340 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z6474,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2920 57),Z7238,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z301,(R (R Z4741 u78 78) u106 106),Z301,Z301⟩,⟨Z1152,(R (R Z5550 u106 106) u127 127),Z1152,Z1152⟩,⟨Z2030,Z6755,Z2030,Z2030⟩,⟨(R Z3183 u46 46),Z7468,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z523,(R (R Z4862 u78 78) u106 106),Z523,Z523⟩,⟨Z1329,(R Z5708 u106 106),Z1329,Z1329⟩,⟨(R (R Z2319 u13 13) u46 46),(R Z6913 u46 46),(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3575,(R Z7663 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u77 Z734 77),(R (R Z5020 u106 106) u127 127),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1571,(R Z6086 u46 46),Z1571,Z1571⟩,⟨(R Z2690 u60 60),Z7080,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3827,(R (R Z7812 u46 46) u111 111),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),(R (R Z5381 u106 106) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1913 117),(R Z6586 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2939 121),(R Z7275 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4789 u78 78) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1178,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1178,Z1178⟩,⟨(R u57 Z2093 57),Z6820,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3357,Z7502,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4896 u78 78) u115 115) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1358,(R Z5755 u106 106),Z1358,Z1358⟩,⟨Z2419,Z6954,Z2419,Z2419⟩,⟨Z3633,Z7718,Z3633,Z3633⟩⟩,⟨⟨(R u112 Z791 112),(R Z5087 u127 127),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R u117 Z2738 117),Z7126,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4080,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,(R Z5210 u91 91),Z895,Z895⟩,⟨Z1793,Z6326,Z1793,Z1793⟩,⟨(R u53 Z2760 53),(R Z7160 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1104,(R Z5445 u91 91),Z1104,Z1104⟩,⟨Z1970,(R (R Z6690 u46 46) u111 111),Z1970,Z1970⟩,⟨(R u57 Z3013 57),Z7423,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z384,(R Z4820 u78 78),Z384,Z384⟩,⟨(R u57 Z1239 57),(R (R (R Z5623 u32 32) u96 96) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z6853 u111 111),Z2198,Z2198⟩,⟨Z3425,Z7576,Z3425,Z3425⟩⟩,⟨⟨(R u77 Z645 77),(R Z4957 u91 91),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u77 Z1481 77),(R (R (R Z5868 u115 115) u126 126) u127 127),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7002,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3727,(R Z7756 u111 111),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4194 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u115 115),(R Z5256 u126 126),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u4 Z1836 4),Z6418,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2821 53),(R Z7199 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z251,(R Z4620 u127 127),Z251,Z251⟩,⟨Z1125,(R (R Z5510 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2004,(R Z6728 u111 111),Z2004,Z2004⟩,⟨(R u124 Z3098 124),Z7448,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z462,(R Z4840 u78 78),Z462,Z462⟩,⟨Z1302,(R (R (R (R Z5652 u32 32) u96 96) u126 126) u127 127),Z1302,Z1302⟩,⟨(R Z2266 u60 60),Z6896,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3498,Z7641,Z3498,Z3498⟩⟩,⟨⟨Z712,Z4993,Z712,Z712⟩,⟨Z1531,Z6010,Z1531,Z1531⟩,⟨Z2611,Z7044,Z2611,Z2611⟩,⟨Z3778,(R (R Z7791 u46 46) u111 111),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5344 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z6502,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2926 57),Z7248,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z306,(R (R Z4746 u78 78) u115 115),Z306,Z306⟩,⟨Z1160,(R Z5573 u120 120),Z1160,Z1160⟩,⟨(R Z2056 u48 48),Z6781,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z3234 u64 64),Z7474,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z541,(R Z4868 u78 78),Z541,Z541⟩,⟨Z1336,(R Z5721 u120 120),Z1336,Z1336⟩,⟨(R u77 Z2330 77),Z6936,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3586,Z7680,Z3586,Z3586⟩⟩,⟨⟨(R u77 Z742 77),(R Z5027 u126 126),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z6114,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R (R Z2715 u115 115) u120 120),(R Z7091 u46 46),(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩,⟨Z3833,(R Z7823 u46 46),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4438 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R Z5407 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,Z6610,Z1928,Z1928⟩,⟨(R u121 Z2944 121),(R Z7283 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4797 u78 78) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1182,(R (R Z5602 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z6826 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3376,(R Z7518 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4908 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1415 u32 32),(R (R (R Z5788 u106 106) u126 126) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2424 u48 48),(R Z6967 u46 46),(R Z2424 u48 48),(R Z2424 u48 48)⟩,⟨Z3644,(R Z7730 u111 111),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5102 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,Z6202,Z1734,Z1734⟩,⟨(R u117 Z2742 117),Z7132,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4107 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,(R (R Z5221 u91 91) u127 127),Z905,Z905⟩,⟨(R Z1814 u115 115),Z6342,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u117 Z2785 117),(R (R Z7167 u46 46) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4516 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1113,(R (R Z5464 u91 91) u106 106),Z1113,Z1113⟩,⟨Z1974,Z6716,Z1974,Z1974⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7429,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u57 Z1253 57),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2230,Z6863,Z2230,Z2230⟩,⟨Z3458,Z7586,Z3458,Z3458⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R Z4979 u32 32) u96 96),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1495,Z5958,Z1495,Z1495⟩,⟨Z2582,(R Z7006 u111 111),Z2582,Z2582⟩,⟨Z3733,(R (R Z7763 u46 46) u111 111),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4206,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R Z5303 u115 115) u120 120),Z970,Z970⟩,⟨(R u68 Z1851 68),Z6442,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2878,Z7221,Z2878,Z2878⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4695 u115 115) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1129,(R (R Z5515 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2013,Z6738,Z2013,Z2013⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7453,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4848 u78 78) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1315,(R Z5675 u115 115),Z1315,Z1315⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6904,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3531,Z7646,Z3531,Z3531⟩⟩,⟨⟨Z722,Z5003,Z722,Z722⟩,⟨Z1553,Z6022,Z1553,Z1553⟩,⟨Z2639,Z7070,Z2639,Z2639⟩,⟨Z3787,(R Z7800 u111 111),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4370 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5350 u32 32) u96 96) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),Z6542,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2930 121),(R Z7253 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z323,(R (R (R Z4755 u32 32) u78 78) u96 96),Z323,Z323⟩,⟨Z1164,(R (R Z5586 u126 126) u127 127),Z1164,Z1164⟩,⟨(R u112 Z2065 112),Z6787,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3319,(R Z7480 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z546,(R (R Z4874 u78 78) u126 126),Z546,Z546⟩,⟨Z1340,(R Z5730 u126 126),Z1340,Z1340⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6940,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3594,Z7691,Z3594,Z3594⟩⟩,⟨⟨(R Z756 u111 111),(R Z5035 u127 127),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u1 Z1663 1),Z6130,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),Z7108,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3854,(R Z7834 u111 111),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4447 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1076,Z1076⟩,⟨(R Z1949 u46 46),Z6630,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2952 57),(R Z7290 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4802 u78 78) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1205,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1205,Z1205⟩,⟨Z2140,(R Z6836 u111 111),Z2140,Z2140⟩,⟨Z3384,(R Z7535 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4924 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 Z1435 124),(R Z5802 u115 115),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z6978 u46 46),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3683,(R Z7737 u46 46),Z3683,Z3683⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z6218 u46 46),Z1744,Z1744⟩,⟨(R u117 Z2748 117),Z7137,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z864,(R (R (R Z5126 u32 32) u96 96) u127 127),Z864,Z864⟩,⟨(R Z1763 u106 106),Z6298,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2753,Z7143,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z170 68),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1095,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1095,Z1095⟩,⟨Z1961,Z6654,Z1961,Z1961⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7406,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1229 u96 96),(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2157 u46 46),(R Z6844 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3413,(R (R Z7561 u46 46) u111 111),Z3413,Z3413⟩⟩,⟨⟨Z595,(R Z4937 u91 91),Z595,Z595⟩,⟨Z1469,(R (R Z5816 u126 126) u127 127),Z1469,Z1469⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6990,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3696,(R Z7744 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4137 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R (R Z5238 u32 32) u96 96),Z915,Z915⟩,⟨(R u4 Z1822 4),Z6370,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2808 53),Z7191,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z228,(R Z4552 u127 127),Z228,Z228⟩,⟨Z1118,(R (R Z5483 u91 91) u115 115),Z1118,Z1118⟩,⟨Z1984,Z6721,Z1984,Z1984⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7438,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5641 u32 32) u96 96) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,(R Z6874 u46 46),Z2239,Z2239⟩,⟨Z3471,(R Z7594 u111 111),Z3471,Z3471⟩⟩,⟨⟨Z669,(R (R Z4985 u32 32) u96 96),Z669,Z669⟩,⟨Z1509,Z5982,Z1509,Z1509⟩,⟨Z2602,(R Z7018 u46 46),Z2602,Z2602⟩,⟨Z3741,(R Z7778 u46 46),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4262 u32 32) u96 96),Z88,Z88⟩,⟨(R u4 Z982 4),(R Z5318 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z6456,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2916 57),Z7229,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z281,(R (R (R Z4738 u32 32) u78 78) u96 96),Z281,Z281⟩,⟨Z1137,Z5533,Z1137,Z1137⟩,⟨(R Z2027 u111 111),(R Z6745 u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z3180 u64 64),(R Z7458 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z514,(R (R Z4857 u78 78) u126 126),Z514,Z514⟩,⟨Z1325,(R (R Z5698 u115 115) u120 120),Z1325,Z1325⟩,⟨Z2295,Z6909,Z2295,Z2295⟩,⟨Z3548,Z7655,Z3548,Z3548⟩⟩,⟨⟨(R Z729 u13 13),(R Z5013 u106 106),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1568,Z6062,Z1568,Z1568⟩,⟨Z2672,Z7077,Z2672,Z2672⟩,⟨Z3809,Z7806,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4426 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R Z5373 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z6570,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2936 121),(R Z7268 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z332,(R (R Z4779 u78 78) u115 115),Z332,Z332⟩,⟨Z1174,(R (R (R Z5593 u32 32) u96 96) u115 115),Z1174,Z1174⟩,⟨(R u57 Z2086 57),Z6808,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,Z7490,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4889 u78 78) u115 115),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1351,(R (R Z5746 u115 115) u127 127),Z1351,Z1351⟩,⟨Z2416,Z6948,Z2416,Z2416⟩,⟨Z3613,(R Z7701 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z5053 u120 120) u127 127),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u65 Z1700 65),Z6150,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),Z7119,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3874,(R Z7846 u111 111),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4070 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R Z5193 u91 91),Z887,Z887⟩,⟨Z1787,Z6314,Z1787,Z1787⟩,⟨(R u53 Z2757 53),(R Z7155 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4462 u32 32) u96 96) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1101,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1101,Z1101⟩,⟨Z1966,(R Z6674 u46 46),Z1966,Z1966⟩,⟨(R u57 Z3010 57),Z7414,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4815 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5619 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2189,Z6850,Z2189,Z2189⟩,⟨Z3420,Z7572,Z3420,Z3420⟩⟩,⟨⟨(R u77 Z640 77),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R Z1473 u13 13),(R (R Z5855 u115 115) u126 126),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6997 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3715,(R Z7751 u111 111),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4171 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R (R Z5243 u32 32) u96 96) u120 120),Z940,Z940⟩,⟨(R u4 Z1831 4),Z6402,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2818 53),Z7195,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z248,(R Z4604 u115 115),Z248,Z248⟩,⟨Z1122,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1122,Z1122⟩,⟨Z1995,Z6725,Z1995,Z1995⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7444,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z453,(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127),Z453,Z453⟩,⟨Z1296,(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),Z1296,Z1296⟩,⟨(R (R Z2263 u48 48) u60 60),Z6886,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3491,Z7625,Z3491,Z3491⟩⟩,⟨⟨Z705,(R (R (R Z4990 u32 32) u96 96) u127 127),Z705,Z705⟩,⟨Z1519,Z5998,Z1519,Z1519⟩,⟨Z2608,(R (R Z7031 u46 46) u111 111),Z2608,Z2608⟩,⟨Z3763,(R Z7784 u111 111),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4311 u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5341 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1865,(R Z6478 u46 46),Z1865,Z1865⟩,⟨(R u57 Z2921 57),Z7242,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z302,(R Z4742 u78 78),Z302,Z302⟩,⟨Z1155,Z5551,Z1155,Z1155⟩,⟨Z2033,Z6759,Z2033,Z2033⟩,⟨(R (R Z3184 u46 46) u64 64),Z7469,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z526,(R (R (R Z4863 u78 78) u106 106) u115 115),Z526,Z526⟩,⟨Z1330,(R (R Z5715 u106 106) u126 126),Z1330,Z1330⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6914 u111 111),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3581,Z7673,Z3581,Z3581⟩⟩,⟨⟨Z736,Z5021,Z736,Z736⟩,⟨Z1572,(R Z6090 u111 111),Z1572,Z1572⟩,⟨(R Z2692 u60 60),Z7084,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3828,(R Z7813 u46 46),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),(R Z5386 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z6594,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2940 121),(R Z7279 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4793 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1179,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1179,Z1179⟩,⟨(R u57 Z2095 57),Z6821,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3359,(R Z7508 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1363,(R (R Z5756 u106 106) u115 115),Z1363,Z1363⟩,⟨Z2420,Z6957,Z2420,Z2420⟩,⟨Z3637,(R Z7719 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R u112 Z793 112),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1723,Z6174,Z1723,Z1723⟩,⟨(R u117 Z2739 117),Z7128,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4084 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R Z5213 u91 91),Z897,Z897⟩,⟨Z1796,Z6330,Z1796,Z1796⟩,⟨(R u53 Z2761 53),Z7161,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1105,(R Z5455 u91 91),Z1105,Z1105⟩,⟨Z1971,(R Z6694 u46 46),Z1971,Z1971⟩,⟨(R u57 Z3014 57),Z7424,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z387,(R (R Z4822 u78 78) u120 120),Z387,Z387⟩,⟨(R u57 Z1242 57),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6854,Z2207,Z2207⟩,⟨Z3427,Z7578,Z3427,Z3427⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4958 u91 91),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u77 Z1485 77),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2560,Z7003,Z2560,Z2560⟩,⟨Z3729,(R Z7759 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4198,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z967 u91 91) u115 115),(R Z5268 u106 106),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R u4 Z1837 4),Z6422,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2848 117),(R Z7211 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z254,(R Z4674 u115 115),Z254,Z254⟩,⟨Z1126,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1126,Z1126⟩,⟨Z2007,Z6734,Z2007,Z2007⟩,⟨(R u124 Z3102 124),(R Z7449 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z464,(R (R Z4844 u78 78) u115 115),Z464,Z464⟩,⟨Z1305,(R Z5661 u126 126),Z1305,Z1305⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6897 u46 46),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3500,Z7643,Z3500,Z3500⟩⟩,⟨⟨Z713,(R Z4998 u120 120),Z713,Z713⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z6013 u46 46),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2623,Z7048,Z2623,Z2623⟩,⟨Z3780,(R Z7792 u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4335 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5346 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1883 53),Z6510,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2927 57),Z7250,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z315,(R (R Z4747 u78 78) u120 120),Z315,Z315⟩,⟨Z1161,(R Z5576 u127 127),Z1161,Z1161⟩,⟨(R u112 Z2058 112),Z6782,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3235 u64 64),(R Z7476 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4870 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1337,(R Z5723 u126 126),Z1337,Z1337⟩,⟨(R u77 Z2339 77),Z6937,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3589,(R (R Z7682 u46 46) u111 111),Z3589,Z3589⟩⟩,⟨⟨(R u77 Z743 77),(R Z5028 u127 127),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z6118,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u53 Z2721 53),Z7093,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3835,(R Z7824 u111 111),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4439 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R (R Z5411 u115 115) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R Z6614 u46 46),Z1937,Z1937⟩,⟨(R u121 Z2945 121),(R Z7284 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4798 u78 78) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1186,(R (R (R Z5603 u32 32) u96 96) u115 115),Z1186,Z1186⟩,⟨(R u121 Z2126 121),Z6829,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,Z7520,Z3378,Z3378⟩⟩,⟨⟨(R u68 Z580 68),(R Z4919 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1418 u60 60),(R Z5792 u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u112 Z2491 112),Z6972,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3647,Z7733,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),(R Z5114 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,Z6206,Z1736,Z1736⟩,⟨(R u117 Z2744 117),(R Z7133 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4116 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R (R Z5222 u32 32) u96 96),Z908,Z908⟩,⟨(R Z1815 u115 115),Z6350,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u117 Z2786 117),(R Z7168 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4520,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1114,(R (R (R Z5471 u91 91) u106 106) u126 126),Z1114,Z1114⟩,⟨Z1975,Z6717,Z1975,Z1975⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7430 u46 46),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z5630 u32 32) u96 96) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2235,Z6864,Z2235,Z2235⟩,⟨Z3465,Z7588,Z3465,Z3465⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z4980 u32 32) u96 96),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1500,Z5962,Z1500,Z1500⟩,⟨Z2585,Z7009,Z2585,Z2585⟩,⟨Z3735,(R Z7766 u111 111),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4214 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z5305 u115 115) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z6450,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2880 u64 64),(R Z7223 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4696 u115 115) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1130,(R (R (R Z5516 u32 32) u96 96) u115 115),Z1130,Z1130⟩,⟨Z2016,Z6739,Z2016,Z2016⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7454,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4849 u78 78) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1316,(R Z5676 u120 120),Z1316,Z1316⟩,⟨(R u112 Z2275 112),Z6905,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3534,Z7647,Z3534,Z3534⟩⟩,⟨⟨Z723,(R Z5008 u120 120),Z723,Z723⟩,⟨Z1564,Z6030,Z1564,Z1564⟩,⟨Z2666,Z7071,Z2666,Z2666⟩,⟨Z3789,Z7801,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4382 u106 106),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),Z6546,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2932 121),(R Z7254 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z327,(R Z4756 u78 78),Z327,Z327⟩,⟨Z1165,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1165,Z1165⟩,⟨(R u112 Z2067 112),(R Z6789 u46 46),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3331,Z7481,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4875 u78 78) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1344,(R Z5731 u127 127),Z1344,Z1344⟩,⟨Z2412,Z6941,Z2412,Z2412⟩,⟨Z3595,Z7692,Z3595,Z3595⟩⟩,⟨⟨Z758,(R Z5043 u120 120),Z758,Z758⟩,⟨(R u65 Z1689 65),Z6134,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2726 53),Z7109,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3861,Z7835,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4449 u32 32) u96 96) u115 115),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1082,(R Z5423 u91 91),Z1082,Z1082⟩,⟨Z1954,Z6634,Z1954,Z1954⟩,⟨(R u57 Z2953 57),Z7399,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2145,Z6839,Z2145,Z2145⟩,⟨Z3385,Z7537,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z587 68),Z4925,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1436 124),(R Z5806 u127 127),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 Z2495 112),(R Z6979 u111 111),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3684,(R Z7738 u111 111),Z3684,Z3684⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5118 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,(R Z6220 u46 46),Z1750,Z1750⟩,⟨(R u117 Z2749 117),Z7139,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4010 u78 78) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,(R Z5147 u127 127),Z873,Z873⟩,⟨(R Z1764 u106 106),Z6302,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2754 53),Z7147,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1097,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1097,Z1097⟩,⟨Z1962,(R Z6658 u46 46),Z1962,Z1962⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7407 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2159 u46 46),(R Z6845 u111 111),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3415,(R Z7564 u111 111),Z3415,Z3415⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4939 u32 32) u96 96),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1470 u13 13),(R Z5823 u115 115),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6992,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3707,(R Z7745 u111 111),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4138 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5239 u32 32) u96 96),Z917,Z917⟩,⟨(R u4 Z1825 4),Z6378,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2809 53),Z7192,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z237,(R Z4556 u106 106),Z237,Z237⟩,⟨Z1119,(R (R Z5494 u91 91) u115 115),Z1119,Z1119⟩,⟨Z1985,Z6722,Z1985,Z1985⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7439,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u121 Z1280 121),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u111 111),(R (R Z6878 u46 46) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3472,Z7599,Z3472,Z3472⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R (R Z4986 u32 32) u96 96) u115 115),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1510,Z5986,Z1510,Z1510⟩,⟨Z2605,Z7022,Z2605,Z2605⟩,⟨Z3750,(R Z7779 u111 111),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4272,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5327 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z6462,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2917 57),(R Z7234 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z289,(R Z4739 u78 78),Z289,Z289⟩,⟨Z1146,(R Z5541 u127 127),Z1146,Z1146⟩,⟨(R Z2028 u111 111),Z6746,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7459,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4858 u78 78) u127 127),Z515,Z515⟩,⟨Z1326,(R (R Z5700 u115 115) u126 126),Z1326,Z1326⟩,⟨(R Z2316 u46 46),Z6910,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3550,(R Z7656 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z5017 u106 106) u120 120),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1569,Z6070,Z1569,Z1569⟩,⟨Z2673,(R Z7078 u46 46),Z2673,Z2673⟩,⟨Z3823,(R Z7809 u111 111),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4427 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R Z5376 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),Z6578,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2937 121),(R Z7269 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z333,(R (R Z4780 u78 78) u120 120),Z333,Z333⟩,⟨Z1176,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1176,Z1176⟩,⟨(R u57 Z2089 57),(R Z6814 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,Z7495,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4892 u78 78) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1352,(R (R Z5752 u126 126) u127 127),Z1352,Z1352⟩,⟨Z2417,Z6950,Z2417,Z2417⟩,⟨Z3620,Z7703,Z3620,Z3620⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5060 u32 32) u96 96),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u65 Z1703 65),(R Z6154 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2736 53),Z7123,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3875,(R (R Z7849 u46 46) u111 111),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4071 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z888,(R (R Z5195 u32 32) u96 96),Z888,Z888⟩,⟨Z1789,Z6318,Z1789,Z1789⟩,⟨(R u53 Z2758 53),Z7158,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z175,(R (R (R Z4463 u32 32) u96 96) u126 126),Z175,Z175⟩,⟨Z1102,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),Z1102,Z1102⟩,⟨Z1968,(R Z6678 u111 111),Z1968,Z1968⟩,⟨(R u57 Z3011 57),(R Z7419 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4816 u78 78) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5620 u32 32) u96 96) u115 115),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2194,Z6851,Z2194,Z2194⟩,⟨Z3422,Z7573,Z3422,Z3422⟩⟩,⟨⟨(R u77 Z641 77),(R Z4954 u91 91),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u77 Z1476 77),(R (R Z5856 u115 115) u127 127),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6998 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3725,Z7754,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4175 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R (R (R Z5245 u32 32) u96 96) u126 126),Z942,Z942⟩,⟨(R u4 Z1833 4),Z6410,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2819 53),Z7197,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z249,(R Z4608 u120 120),Z249,Z249⟩,⟨Z1123,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1123,Z1123⟩,⟨Z1998,Z6726,Z1998,Z1998⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7445,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z459,(R Z4838 u78 78),Z459,Z459⟩,⟨Z1299,(R (R (R (R Z5648 u32 32) u96 96) u120 120) u126 126),Z1299,Z1299⟩,⟨(R Z2264 u48 48),Z6892,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3493,Z7633,Z3493,Z3493⟩⟩,⟨⟨Z710,Z4991,Z710,Z710⟩,⟨Z1520,Z6002,Z1520,Z1520⟩,⟨Z2609,Z7038,Z2609,Z2609⟩,⟨Z3775,(R Z7787 u46 46),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4314 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z6486,Z1871,Z1871⟩,⟨(R u57 Z2922 57),(R Z7244 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z303,(R Z4743 u78 78),Z303,Z303⟩,⟨Z1157,(R Z5555 u120 120),Z1157,Z1157⟩,⟨(R Z2052 u48 48),(R Z6760 u46 46),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3232 u64 64),(R Z7470 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z532,(R (R (R Z4864 u78 78) u106 106) u120 120),Z532,Z532⟩,⟨Z1331,Z5719,Z1331,Z1331⟩,⟨(R Z2321 u13 13),Z6934,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3583,(R Z7674 u46 46),Z3583,Z3583⟩⟩,⟨⟨Z737,(R Z5024 u115 115),Z737,Z737⟩,⟨Z1573,Z6102,Z1573,Z1573⟩,⟨(R u124 Z2706 124),Z7086,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3829,(R Z7819 u46 46),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4433 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R Z5388 u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),Z6602,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2942 121),(R Z7280 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4794 u78 78) u115 115),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1180,(R (R Z5599 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2121 121),Z6823,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3373,Z7510,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,(R (R Z5757 u106 106) u120 120),Z1367,Z1367⟩,⟨Z2421,Z6960,Z2421,Z2421⟩,⟨Z3641,(R Z7723 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5093 u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1726,Z6182,Z1726,Z1726⟩,⟨(R u117 Z2740 117),Z7129,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4088,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,(R Z5214 u91 91),Z899,Z899⟩,⟨Z1802,(R Z6334 u46 46),Z1802,Z1802⟩,⟨(R u53 Z2762 53),(R Z7163 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R (R Z4468 u32 32) u96 96) u127 127),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1108,(R (R Z5460 u91 91) u120 120),Z1108,Z1108⟩,⟨Z1972,(R Z6702 u111 111),Z1972,Z1972⟩,⟨(R u57 Z3015 57),Z7425,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4824 u78 78) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5626 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z6857,Z2223,Z2223⟩,⟨Z3430,Z7582,Z3430,Z3430⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R Z4964 u91 91) u126 126),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u77 Z1487 77),Z5923,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2576,Z7004,Z2576,Z2576⟩,⟨Z3730,(R Z7760 u111 111),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4202 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z968 u91 91) u115 115),(R Z5283 u126 126),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R u4 Z1838 4),Z6426,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R (R Z2857 u115 115) u120 120) u127 127),(R Z7212 u111 111),(R (R (R Z2857 u115 115) u120 120) u127 127),(R (R (R Z2857 u115 115) u120 120) u127 127)⟩⟩,⟨⟨Z264,(R Z4679 u120 120),Z264,Z264⟩,⟨Z1127,(R (R Z5512 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2009,Z6736,Z2009,Z2009⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7450 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4845 u78 78) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1311,(R Z5664 u106 106),Z1311,Z1311⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6898 u111 111),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3501,Z7644,Z3501,Z3501⟩⟩,⟨⟨Z714,(R Z5000 u126 126),Z714,Z714⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z6014 u46 46),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨Z2634,(R Z7049 u46 46),Z2634,Z2634⟩,⟨Z3784,(R Z7794 u111 111),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4350 u91 91) u115 115),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z6534,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2928 57),Z7251,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z316,(R (R Z4749 u78 78) u126 126),Z316,Z316⟩,⟨Z1162,(R (R Z5582 u120 120) u126 126),Z1162,Z1162⟩,⟨Z2060,Z6783,Z2060,Z2060⟩,⟨Z3237,Z7477,Z3237,Z3237⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4871 u78 78) u115 115),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1338,(R Z5724 u127 127),Z1338,Z1338⟩,⟨(R Z2342 u111 111),Z6938,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3591,(R Z7685 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u77 Z745 77),(R Z5032 u120 120),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z6122,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u53 Z2722 53),Z7097,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3837,(R (R Z7827 u46 46) u111 111),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4445 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R (R Z5413 u120 120) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u46 46),(R Z6618 u111 111),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2946,(R (R Z7287 u46 46) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1195,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1195,Z1195⟩,⟨(R u121 Z2128 121),Z6834,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,Z7522,Z3380,Z3380⟩⟩,⟨⟨(R u68 Z581 68),Z4921,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5794 u126 126),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6975,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3651,Z7735,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5115 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,Z6210,Z1738,Z1738⟩,⟨(R u117 Z2745 117),(R Z7134 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4118 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,(R Z5225 u106 106),Z911,Z911⟩,⟨(R Z1816 u115 115),Z6354,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u117 Z2789 117),(R Z7170 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4539 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1115,(R Z5473 u91 91),Z1115,Z1115⟩,⟨Z1976,Z6718,Z1976,Z1976⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7431 u111 111),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2236 u111 111),(R Z6865 u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3467,Z7591,Z3467,Z3467⟩⟩,⟨⟨Z663,(R (R (R Z4981 u32 32) u96 96) u106 106),Z663,Z663⟩,⟨Z1506,Z5970,Z1506,Z1506⟩,⟨Z2598,Z7010,Z2598,Z2598⟩,⟨Z3737,(R Z7772 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4220,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5312 u126 126) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z6453,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2881 u64 64),(R Z7224 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z277,(R (R Z4719 u120 120) u127 127),Z277,Z277⟩,⟨Z1134,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1134,Z1134⟩,⟨Z2022,Z6740,Z2022,Z2022⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7455,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4850 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1319,(R Z5683 u120 120),Z1319,Z1319⟩,⟨(R u124 Z2276 124),Z6906,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3540,(R Z7648 u46 46),Z3540,Z3540⟩⟩,⟨⟨Z724,(R Z5010 u126 126),Z724,Z724⟩,⟨Z1565,Z6042,Z1565,Z1565⟩,⟨Z2667,Z7072,Z2667,Z2667⟩,⟨Z3799,Z7803,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4421 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),(R Z5362 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),Z6550,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2933 121),Z7259,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z328,(R (R Z4763 u78 78) u115 115),Z328,Z328⟩,⟨Z1167,(R (R Z5589 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u112 Z2071 112),(R Z6790 u111 111),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3337,(R (R Z7483 u46 46) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4878 u78 78) u115 115),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1346,(R Z5738 u115 115),Z1346,Z1346⟩,⟨Z2413,(R Z6942 u46 46),Z2413,Z2413⟩,⟨Z3596,(R Z7693 u46 46),Z3596,Z3596⟩⟩,⟨⟨Z759,(R Z5046 u127 127),Z759,Z759⟩,⟨(R u65 Z1692 65),Z6138,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2728 53),(R Z7114 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3866,(R (R Z7837 u46 46) u111 111),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1088,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1088,Z1088⟩,⟨Z1955,(R Z6638 u46 46),Z1955,Z1955⟩,⟨(R u57 Z2954 57),Z7400,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4804 u78 78) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1208 u32 32),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2150,Z6840,Z2150,Z2150⟩,⟨Z3386,(R Z7549 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z589 68),(R Z4927 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5809 u115 115) u126 126),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6982,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3689,Z7739,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5119 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u106 106),(R Z6222 u111 111),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2750 117),Z7140,(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z3987 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27967 ok27967)
