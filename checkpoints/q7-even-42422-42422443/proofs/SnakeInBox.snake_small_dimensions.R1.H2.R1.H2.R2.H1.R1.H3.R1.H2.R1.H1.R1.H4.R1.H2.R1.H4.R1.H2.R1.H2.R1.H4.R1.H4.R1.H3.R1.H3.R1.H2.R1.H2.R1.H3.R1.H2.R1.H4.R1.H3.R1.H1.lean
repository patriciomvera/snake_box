import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s41232 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 140750106132540) (lf 90117)) (node (lf 12416524455) (lf 1035947770123173978) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 8855473100950141190230) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1153012773601722382) (lf 1908841) (lf 1908841))) (node (node (lf 1646761) (lf 3318163) (lf 1153030367398641702) (lf 1646761)) (node (lf 131403519221927) (lf 1144016568389681182) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845521) (lf 1022425977399590938) (lf 16040845521) (lf 16040845521)) (node (lf 1941709) (lf 1044925280483049492) (lf 1941709) (lf 1941709))) (node (node (lf 12013756563) (lf 112159112134686) (lf 1153025970828460092) (lf 12013756563)) (node (lf 31339772698647) (lf 1080962874132054068) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1130524465500487742) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056371) (lf 140748227002390) (lf 2056371) (lf 2056371))) (node (node (lf 34636696870935) (lf 125353251864630) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576148511) (lf 1080989262411497526) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826911) (lf 7231916387398939181068) (lf 1826911) (lf 1826911)) (node (lf 141304358953151) (lf 1153018271965249562) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1204363) (lf 3473719) (lf 999907979665588294) (lf 1204363)) (node (lf 1400995) (lf 1135033558995271782) (lf 1400995) (lf 1400995)) (node (lf 14564335817) (lf 8855473108646722584676) (lf 14564335817) (lf 14564335817)) (node (lf 15638241449) (lf 1153024868229808142) (lf 15638241449) (lf 15638241449))) (node (node (lf 7453250302387237781643) (lf 3539303) (lf 7305757426680649449520) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 1080989262411497502) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 124809335013468) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 972878680487821332) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517546404981246148614) (lf 810743599498428462) (lf 8191246185913173721150) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 9298077846437966217268) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1022438074980466758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023655) (lf 7674674279463350894614) (lf 2023655) (lf 2023655))) (node (node (lf 11476967587) (lf 981886982408585274) (lf 11476967587) (lf 11476967587)) (node (lf 4228358201) (lf 8043744288718243676218) (lf 4228358201) (lf 4228358201)) (node (lf 6376104025) (lf 1153025967607234572) (lf 6376104025) (lf 6376104025)) (node (lf 3260675) (lf 8560262112390119358490) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3473729) (lf 6789149506826970382372) (lf 188423)) (node (lf 15906250917) (lf 981880382318559262) (lf 15906250917) (lf 15906250917)) (node (lf 1679437) (lf 1022424877082640398) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 828744798566531092) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961448974183116652550) (lf 3506547) (lf 8117504237917893689392) (lf 9961448974183116652550)) (node (lf 3691405347) (lf 9371756733043346669614) (lf 3691405347) (lf 3691405347)) (node (lf 6107619411) (lf 1130506871703568422) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856721) (lf 1044949469739221012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563942553) (lf 1135002772535476270) (lf 8117504250012521594950) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 8855473082258443518004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909905947) (lf 675616911396077580) (lf 52232909905947) (lf 52232909905947)) (node (lf 140753999036600) (lf 7969885235038023893014) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 15369314469) (lf 981896878013235276) (lf 15369314469) (lf 15369314469)) (node (lf 8338874188302428700867) (lf 9298194943326812946490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 792711602964168718) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 882796797167697958) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598057) (lf 3211601) (lf 6936768496512700645414) (lf 598057)) (node (lf 34637904994343) (lf 102258474139678) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301325) (lf 127558583386132) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 90170691190804) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 3441023) (lf 8560172056890246201400) (lf 14026940559)) (node (lf 64325255864341) (lf 8043699246124900122670) (lf 64325255864341) (lf 64325255864341)) (node (lf 120960776290500) (lf 140754334122032) (lf 120960776290500) (lf 120960776290500)) (node (lf 958563) (lf 8191048005539336503318) (lf 958563) (lf 958563))) (node (node (lf 12684894363) (lf 1035926879402246196) (lf 1153043564893814872) (lf 12684894363)) (node (lf 1548469) (lf 1026932871938015286) (lf 1548469) (lf 1548469)) (node (lf 9224371956382669815962) (lf 747685508469276684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347516) (lf 828750302701617178) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1035920284480454790) (lf 1026938371845161046) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687899719) (lf 8486529206778466173004) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 8191048001141289992206) (lf 1892455) (lf 1892455)) (node (lf 3227927) (lf 846777895753318456) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 972881983854805054) (lf 155659)) (node (lf 15637749925) (lf 1135026961925505114) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 9372026971011221946454) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227529) (lf 7674638246268285353998) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812045835) (lf 3473761) (lf 8560280133385698639910) (lf 1812045835)) (node (lf 105015105904783) (lf 1135019264605519902) (lf 105015105904783) (lf 105015105904783)) (node (lf 13624729743) (lf 124805711134758) (lf 13624729743) (lf 13624729743)) (node (lf 7584210991) (lf 882802288551657492) (lf 7584210991) (lf 7584210991))) (node (node (lf 1243006692703223812) (lf 119855693643806) (lf 8117504244514963456060) (lf 1243006692703223812)) (node (lf 93696104730989123407757334) (lf 7896044232040197341236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 140752723623998) (lf 135804250415303) (lf 135804250415303)) (node (lf 1126035161941164210) (lf 8117315072439892623382) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 52231030431771) (lf 131950321729590) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216705567) (lf 1135033558256894006) (lf 69823216705567) (lf 69823216705567)) (node (lf 8523604055) (lf 8117360102938608271372) (lf 8523604055) (lf 8523604055)) (node (lf 140204310257855) (lf 7674692296060883664922) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597587) (lf 3277113) (lf 999913477223727184) (lf 1597587)) (node (lf 12550791339) (lf 1135039056419192944) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 9298240003512342544486) (lf 6107537483) (lf 6107537483)) (node (lf 909421) (lf 1153029266276384782) (lf 909421) (lf 909421))) (node (node (lf 1207006482650996740) (lf 3391851) (lf 8191201142220318539824) (lf 1207006482650996740)) (node (lf 16174686383) (lf 1135033558256893982) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 17181925536) (lf 5436448785) (lf 5436448785)) (node (lf 13577312605488510992464) (lf 855787287454646292) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117657878806662) (lf 837765197262700590) (lf 1153035866567475262) (lf 117657878806662)) (node (lf 94905178124558541550665754) (lf 8855401024664405458996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 1044959922079203408) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 7010609507207108591638) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013887651) (lf 1035930177937129530) (lf 12013887651) (lf 12013887651)) (node (lf 1441185969646010416) (lf 9298122885732774887482) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1585318752055656528) (lf 7969930265536739541004) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3449251) (lf 792723705108496420) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 3195205) (lf 6789194542823244169252) (lf 1237127)) (node (lf 12684927117) (lf 1135002771930857502) (lf 12684927117) (lf 12684927117)) (node (lf 44535388872717) (lf 140754333843470) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 936831191234035732) (lf 1941707) (lf 1941707))) (node (node (lf 11745222795) (lf 3187075) (lf 1153042462697816112) (lf 11745222795)) (node (lf 12550824099) (lf 1026916379263418414) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 1022425978204897318) (lf 1794259) (lf 1794259)) (node (lf 132507057660081) (lf 1044956066809085972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50031738740763) (lf 98964972421172) (lf 8191345269503022563398) (lf 50031738740763)) (node (lf 1548349) (lf 9372026952319524274228) (lf 1548349) (lf 1548349)) (node (lf 104576584816600607743361050) (lf 936825693675880460) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056315) (lf 8191291199919214952470) (lf 2056315) (lf 2056315))) (node (node (lf 30239724216359) (lf 1035940073541779532) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953832472922519257092) (lf 9372080998813587701818) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731139018789) (lf 5682272792713718054926) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 1044926383753330726) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253511) (lf 3424599) (lf 7010591501604692099110) (lf 1253511)) (node (lf 25841409253391) (lf 125351036895262) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 1022408384944848918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501029) (lf 103364830920724) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 9060139013) (lf 8191291218610912624696) (lf 11879587985)) (node (lf 93091568025198314593222676) (lf 9298140893534214635566) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14765719748) (lf 1044959920468590648) (lf 14765719748) (lf 14765719748)) (node (lf 974931) (lf 747685509140365334) (lf 974931) (lf 974931))) (node (node (lf 14832607387) (lf 1080962875676033076) (lf 1153049062854688862) (lf 14832607387)) (node (lf 1564735) (lf 981902372551442486) (lf 1564735) (lf 1564735)) (node (lf 68725718605901) (lf 855771899526365196) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224522429) (lf 999887088542007322) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2751782949) (lf 1080981567239487574) (lf 2751782949) (lf 2751782949)) (node (lf 12027736550504451858438) (lf 8855473095452583051340) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108203214782563297027211302) (lf 828750301896310798) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195163) (lf 936849888300892216) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 140750240350270) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 1080989263820882020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047159881) (lf 9298185953719744233562) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 8560081961807954444302) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403029131) (lf 3375461) (lf 7231952435987167510576) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 1135024762163740702) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040648847) (lf 124807187529788) (lf 16040648847) (lf 16040648847)) (node (lf 16175194343) (lf 990888681219162132) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 126452897726494) (lf 8191345264005464424508) (lf 1237015)) (node (lf 3825655849) (lf 8855274923874838855732) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631447) (lf 1022435875822960708) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 6936768487716607623190) (lf 2023543) (lf 2023543))) (node (node (lf 52231030431759) (lf 138547525812278) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823216607263) (lf 1144052852273938486) (lf 69823216607263) (lf 69823216607263)) (node (lf 52232909938719) (lf 8560117989505461846028) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445881521099197104318) (lf 8191210137324945391642) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 172037) (lf 3440955) (lf 1044953871544025176) (lf 172037)) (node (lf 11879669925) (lf 1144046255808168048) (lf 11879669925) (lf 11879669925)) (node (lf 13758980291) (lf 124807724097604) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 1153035863346249742) (lf 892971) (lf 892971))) (node (node (lf 13758472331) (lf 3375473) (lf 8117423173124600873008) (lf 13758472331)) (node (lf 16174686353) (lf 810743594062610478) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 1022420480512458788) (lf 16174948557) (lf 16174948557)) (node (lf 13577312604388730732592) (lf 1044938474622779412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972893719) (lf 981880385204600878) (lf 1153042463637340222) (lf 5972893719)) (node (lf 105016045559987) (lf 8486484157588052852788) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777879) (lf 1044959922616074328) (lf 1777879) (lf 1777879)) (node (lf 16577798361) (lf 1153024868766679062) (lf 16577798361) (lf 16577798361))) (node (node (lf 10773348921001831055364) (lf 1080966174210916410) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 175925887434800) (lf 8855419042361449857082) (lf 175925887434800) (lf 175925887434800)) (node (lf 193520355442768) (lf 8560262104693537964044) (lf 193520355442768) (lf 193520355442768)) (node (lf 3178761) (lf 882795697656070180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598023) (lf 3162439) (lf 7010609514903689986084) (lf 598023)) (node (lf 846773498378748044) (lf 918833285130780702) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 100344827939109294114947084) (lf 124806381305876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958091) (lf 140747554865172) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 3416479) (lf 7674692312553558081592) (lf 3288473615)) (node (lf 31339638579237) (lf 7527109347266800336942) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134467) (lf 140754334040102) (lf 14430134467) (lf 14430134467)) (node (lf 141303419117745) (lf 140753058463764) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10404368998033136959498) (lf 918833288956182580) (lf 8560262142076933308496) (lf 10404368998033136959498)) (node (lf 8389107765) (lf 981886979388424246) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439131) (lf 6789077436038792790028) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007675) (lf 8560262110191096102934) (lf 1007675) (lf 1007675))) (node (node (lf 56628540203047) (lf 1135019265209892940) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758931139) (lf 8855401037858544992332) (lf 13758931139) (lf 13758931139)) (node (lf 107598678076771388835266596) (lf 7010438366023221690382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178773) (lf 855780696961564720) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253509) (lf 3277145) (lf 1153022670817132582) (lf 1253509)) (node (lf 91277957880799342247591950) (lf 139646432886814) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854107422429315212) (lf 1022424877619511318) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980517101) (lf 114359947362324) (lf 16980517101) (lf 16980517101))) (node (node (lf 1204243) (lf 98964972404766) (lf 8560280143281303289912) (lf 1204243)) (node (lf 103916265447589) (lf 9298194936729743179822) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 1022424880169648188) (lf 47834326425623) (lf 47834326425623)) (node (lf 679987) (lf 855771900197453846) (lf 679987) (lf 679987))) (node (node (lf 14832607373) (lf 1144013270459334708) (lf 14832607373) (lf 14832607373)) (node (lf 8523341883) (lf 1135024762163740726) (lf 8523341883) (lf 8523341883)) (node (lf 1810651) (lf 972865489838211084) (lf 1810651) (lf 1810651)) (node (lf 1139548160517701820) (lf 8560027925209495666714) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3288670245) (lf 1135024762163740679) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 9372081008709192351820) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 891800696679612430) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440927) (lf 1044936279357980728) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 1044942876427747396) (lf 1138823)) (node (lf 3154468875) (lf 1144039658604183652) (lf 3154468875) (lf 3154468875)) (node (lf 15638012103) (lf 9371981937213971415130) (lf 15638012103) (lf 15638012103)) (node (lf 15638257865) (lf 1153022669206519822) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 3359079) (lf 8560118009296671146032) (lf 11476787339)) (node (lf 1450033) (lf 1080983764853276702) (lf 1450033) (lf 1450033)) (node (lf 1071971074081079438) (lf 124807858618438) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718439) (lf 846777889042399252) (lf 17114718439) (lf 17114718439))) (node (node (lf 47830836371475) (lf 138547525812254) (lf 1153043563014766652) (lf 47830836371475)) (node (lf 11511025036863824265240) (lf 8043699249423435006004) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804653068439) (lf 140752723673156) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 8117360108436166410262) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805772432) (lf 918836587625283642) (lf 10805772432) (lf 10805772432)) (node (lf 17047216314) (lf 8486421110491804434490) (lf 17047216314) (lf 17047216314)) (node (lf 140202699612375) (lf 8560136003903971360780) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249067249) (lf 8117504225823265783834) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1351813) (lf 3244349) (lf 140752253616220) (lf 1351813)) (node (lf 11476967565) (lf 95661135872030) (lf 11476967565) (lf 11476967565)) (node (lf 1794251) (lf 1022431474018287628) (lf 1794251) (lf 1794251)) (node (lf 909355) (lf 1153049057485979662) (lf 909355) (lf 909355))) (node (node (lf 25840603766799) (lf 3482023) (lf 1153029268558086192) (lf 25840603766799)) (node (lf 3959857203) (lf 8043591159733843034158) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579145) (lf 140752723410980) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 1044939574134423572) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805780631) (lf 1035923580733145134) (lf 1153035866970128452) (lf 10805780631)) (node (lf 105015911276715) (lf 8486529193584326639668) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777817) (lf 140754334580840) (lf 1777817) (lf 1777817)) (node (lf 17248886969) (lf 8191210135125922136086) (lf 17248886969) (lf 17248886969))) (node (node (lf 12148056227) (lf 1144016568994218042) (lf 12148056227) (lf 12148056227)) (node (lf 13356277955) (lf 8855464078357723643962) (lf 13356277955) (lf 13356277955)) (node (lf 811075) (lf 8560289126291302236172) (lf 811075) (lf 811075)) (node (lf 3293449) (lf 140748495519780) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335889) (lf 3342663) (lf 7969930278730879074340) (lf 335889)) (node (lf 1062952877562298508) (lf 1035926877187244062) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 112713566560397) (lf 124807723646996) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 855768595756695572) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 3539325) (lf 7969849224932702535736) (lf 5436219409)) (node (lf 29140480991253) (lf 8855274920576303972398) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832836819) (lf 1022424879364341808) (lf 14832836819) (lf 14832836819)) (node (lf 9445818464107209818288) (lf 6936669408524805292054) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14698111115) (lf 981883683873701940) (lf 1153042464845299792) (lf 14698111115)) (node (lf 139100906021045) (lf 1135009369000722486) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224371956933029675210) (lf 1153003977374351372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056379) (lf 1153043560464629782) (lf 2056379) (lf 2056379))) (node (node (lf 127005338443943) (lf 1144026464598868044) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369576645) (lf 8486484170782192386124) (lf 15369576645) (lf 15369576645)) (node (lf 1062977070778040516) (lf 720660612304289806) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3293461) (lf 990888685782925360) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384593) (lf 3440987) (lf 7231979452087373643814) (lf 1384593)) (node (lf 105015240155307) (lf 1026922976333217822) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027415695) (lf 140752723296278) (lf 14027415695) (lf 14027415695)) (node (lf 15906676941) (lf 127554087092244) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570256915) (lf 102258473943045) (lf 7305766440476973973564) (lf 5570256915)) (node (lf 103366241173668) (lf 918833285130797108) (lf 103366241173668) (lf 103366241173668)) (node (lf 103367511432038939215151126) (lf 1130531062436134972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 972865490509299734) (lf 2023635) (lf 2023635))) (node (node (lf 990895282853200012) (lf 112159246352438) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228243487) (lf 1080983764853276726) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 8560027917512914272268) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 7231916395095520575514) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7046832169) (lf 1144031961552699399) (lf 7046832169) (lf 7046832169)) (node (lf 15503909063) (lf 9298140915524447191126) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266394278) (lf 999887087736700942) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 972880884343177276) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 882809991307231294) (lf 90119)) (node (lf 15637749927) (lf 1080983766262743130) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 9298194958719975735382) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 6936768483318561112078) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7379454317793767374980) (lf 3375457) (lf 8117504232420335550502) (lf 7379454317793767374980)) (node (lf 105015240155279) (lf 963882476215304222) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966988943) (lf 1130531060154433562) (lf 14966988943) (lf 14966988943)) (node (lf 1957999) (lf 1044926379994693652) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 112159246352414) (lf 1153029269363392572) (lf 14161240211)) (node (lf 34638307581975) (lf 1135006070465806388) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 1130525565012131902) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 6936714444521079078934) (lf 1859795) (lf 1859795))) (node (node (lf 52228882915351) (lf 126452763508790) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216705591) (lf 1135032458745249846) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376087639) (lf 7305703363693911605260) (lf 6376087639) (lf 6376087639)) (node (lf 141304358887647) (lf 7674674281662374150170) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335435) (lf 3522871) (lf 1044943975939375174) (lf 1335435)) (node (lf 1532075) (lf 1144040758115811430) (lf 1532075) (lf 1532075)) (node (lf 15638077641) (lf 9371981942711529554020) (lf 15638077641) (lf 15638077641)) (node (lf 16175145161) (lf 8117423154432903200782) (lf 16175145161) (lf 16175145161))) (node (node (lf 1155085) (lf 3211625) (lf 7674692308155511570480) (lf 1155085)) (node (lf 11216124826914795094032) (lf 1135032458745249822) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5436448841) (lf 124809469231198) (lf 5436448841) (lf 5436448841)) (node (lf 1958063) (lf 999900278654697492) (lf 1958063) (lf 1958063))) (node (node (lf 83573018345606) (lf 95666437537838) (lf 1153030369009254462) (lf 83573018345606)) (node (lf 34638710399003) (lf 9371864822732938641460) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076770979996205891734) (lf 1044959921408114758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023639) (lf 7969822184643240591382) (lf 2023639) (lf 2023639))) (node (node (lf 12013838499) (lf 1026922978548154426) (lf 12013838499) (lf 12013838499)) (node (lf 4228358193) (lf 8412679170193105797178) (lf 4228358193) (lf 4228358193)) (node (lf 6376104017) (lf 1153029266142167052) (lf 6376104017) (lf 6376104017)) (node (lf 3293443) (lf 1153042461221421082) (lf 3293443) (lf 3293443)))) (node (node (node (lf 319495) (lf 3522881) (lf 6936723459416915230756) (lf 319495)) (node (lf 12685025421) (lf 1026916379263352862) (lf 12685025421) (lf 12685025421)) (node (lf 44535388921869) (lf 140747018625038) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958125) (lf 846759197344448532) (lf 1958125) (lf 1958125))) (node (node (lf 9961448981879765196806) (lf 3539315) (lf 8560226095687728234544) (lf 9961448981879765196806)) (node (lf 12550840499) (lf 837765192095285294) (lf 12550840499) (lf 12550840499)) (node (lf 5839151171) (lf 1022421580158320678) (lf 5839151171) (lf 5839151171)) (node (lf 132507057856689) (lf 140751447654420) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14564139161) (lf 1135002772669693998) (lf 8560226107782356140102) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 9298194940028278063156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961290) (lf 87970325626892) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140753998905528) (lf 1153030366324899862) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 15369412773) (lf 1026932874152804428) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 9371981919621785370682) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 846754799297921038) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 891803996422455334) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605869320014184452) (lf 3244369) (lf 8560081975002093977638) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 112155286749214) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 138004279394324) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 91270202834964) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715085) (lf 3473791) (lf 7674737348549831868472) (lf 10805715085)) (node (lf 33538661720085) (lf 9298077843139431333934) (lf 33538661720085) (lf 33538661720085)) (node (lf 14765719762) (lf 1022420481854636088) (lf 14765719762) (lf 14765719762)) (node (lf 958547) (lf 8559982887014198624278) (lf 958547) (lf 958547))) (node (node (lf 14832378011) (lf 1080962874132037637) (lf 1153049062452035672) (lf 14832378011)) (node (lf 16980091061) (lf 1080976068271767606) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 792721504743063564) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675216444) (lf 855771900465889306) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1035923583082487942) (lf 1035945570965700694) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 56630687883331) (lf 8855464088253328293964) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273252903) (lf 1153006176531857422) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277079) (lf 855785095008075832) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286731) (lf 3359023) (lf 990896382364319806) (lf 286731)) (node (lf 12416589993) (lf 1144034161180262490) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 9372081014206750490710) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 7969786151448175050766) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812062219) (lf 3490145) (lf 1153042462026727462) (lf 1812062219)) (node (lf 105015105872015) (lf 1144026463994478622) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966939791) (lf 124806382223408) (lf 14966939791) (lf 14966939791)) (node (lf 8523735143) (lf 891809487940616212) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182836929063844724740) (lf 119855827861534) (lf 1153035866433257532) (lf 10182836929063844724740)) (node (lf 93696104730988573316399126) (lf 8043618184630142189620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 140754334236734) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 8191102048734865047574) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696838159) (lf 131948911968263) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638307647519) (lf 1144040757645852726) (lf 34638307647519) (lf 34638307647519)) (node (lf 6376054815) (lf 8560081960708442816524) (lf 6376054815) (lf 6376054815)) (node (lf 140203773386943) (lf 1153024869035114522) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597603) (lf 3309881) (lf 1044949473497514064) (lf 1597603)) (node (lf 11745452171) (lf 1135039055815114759) (lf 11745452171) (lf 11745452171)) (node (lf 6107521091) (lf 9372026979807314968678) (lf 6107521091) (lf 6107521091)) (node (lf 893027) (lf 1153030365788028942) (lf 893027) (lf 893027))) (node (node (lf 9731940491) (lf 3457387) (lf 8560136023695180660784) (lf 9731940491)) (node (lf 132503030849705) (lf 1135039055815114782) (lf 132503030849705) (lf 132503030849705)) (node (lf 7583965257) (lf 1022408385884373028) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510992432) (lf 936852081955274772) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253401) (lf 918829990421299246) (lf 8191327250706466537534) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 9298122882434240004148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401673) (lf 1130531063778312272) (lf 5973401673) (lf 5973401673)) (node (lf 17249001705) (lf 7969840199041750106134) (lf 17249001705) (lf 17249001705))) (node (node (lf 8338730055520019054755) (lf 1080966172666970117) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926021685304) (lf 9371909862027747311674) (lf 175926021685304) (lf 175926021685304)) (node (lf 1585318752055656528) (lf 8117504218126684389388) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3514795) (lf 828752502127525924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3227973) (lf 6936768495413189017636) (lf 1368199)) (node (lf 15906349221) (lf 1144009971319816222) (lf 15906349221) (lf 15906349221)) (node (lf 51132727140365) (lf 15235022868) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 972859988789870612) (lf 1941675) (lf 1941675))) (node (node (lf 783705509597364358) (lf 3219847) (lf 1153043562209460272) (lf 783705509597364358)) (node (lf 12550824083) (lf 1080959575597170734) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 1022435873809694758) (lf 1728707) (lf 1728707)) (node (lf 141303419314385) (lf 140752253059092) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 50031738707987) (lf 98965106638900) (lf 1153042464174211142) (lf 50031738707987)) (node (lf 4094124085) (lf 9372080995515052818484) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825607806998102042) (lf 1044912086343385100) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1024123) (lf 8560226081394077073430) (lf 1024123) (lf 1024123))) (node (node (lf 56628003282983) (lf 1080976069681348684) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953940559313576148996) (lf 8043744298613848326220) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280644) (lf 720658413281001486) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211535) (lf 140748629737510) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384583) (lf 3473751) (lf 7231952430489609371686) (lf 1384583)) (node (lf 34637770711055) (lf 126450682740766) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 1022418280549646358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 104464342564884) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 139647037456389) (lf 8560226100085774745656) (lf 14027071633)) (node (lf 103916265447603) (lf 9371927869829187059758) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 1130531062167699512) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 792721505414152214) (lf 974899) (lf 974899))) (node (node (lf 12684894349) (lf 1135006071070359604) (lf 12684894349) (lf 12684894349)) (node (lf 4228341815) (lf 1026938369496236086) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 882793497290637324) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606910172) (lf 1044923084815794202) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3288670247) (lf 1080981567373705302) (lf 3288670247) (lf 3288670247)) (node (lf 127007083520195) (lf 9298194953222417596492) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777063) (lf 846764700405825550) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277083) (lf 972878685319921720) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 891820489096872004) (lf 1138821)) (node (lf 1400875) (lf 1080989263955099748) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 9371972930014716657754) (lf 13490512069) (lf 13490512069)) (node (lf 15638257893) (lf 1153018271159943182) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476770955) (lf 3391845) (lf 7674674293757002055728) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1144031961552699422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845455) (lf 124807321747518) (lf 16040845455) (lf 16040845455)) (node (lf 17114734831) (lf 999895880608120852) (lf 17114734831) (lf 17114734831))) (node (node (lf 30238650343447) (lf 131950321729566) (lf 8560280145480326545468) (lf 30238650343447)) (node (lf 3825655833) (lf 9297996781644673400884) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 1022438074846249028) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 7010555464011580047382) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613777399830) (lf 139646903238710) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551866543) (lf 7896125300132025040954) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451359) (lf 1153022669072302092) (lf 69825364451359) (lf 69825364451359)) (node (lf 9408965512754617893054) (lf 8560145018799807512602) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 303109) (lf 3473723) (lf 140751985180760) (lf 303109)) (node (lf 12685025451) (lf 1144052852743716988) (lf 12685025451) (lf 12685025451)) (node (lf 14698520779) (lf 124805308317708) (lf 14698520779) (lf 14698520779)) (node (lf 909411) (lf 1153040261392826382) (lf 909411) (lf 909411))) (node (node (lf 1187981) (lf 3408241) (lf 1153025970023153712) (lf 1187981)) (node (lf 1080961229026295952) (lf 6862999539014284247086) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027432081) (lf 1022424878559035428) (lf 14027432081) (lf 14027432081)) (node (lf 141303419363561) (lf 140750105313300) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410069) (lf 981880385338818606) (lf 1153043563148984382) (lf 3825410069)) (node (lf 105016045559963) (lf 8855419039062914973748) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384969) (lf 140752723869788) (lf 14564384969) (lf 14564384969)) (node (lf 16577798329) (lf 7674701301061115166742) (lf 16577798329) (lf 16577798329))) (node (node (lf 88255274414891845003001860) (lf 1135009369605242938) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 9298140900131284402234) (lf 1597507) (lf 1597507)) (node (lf 193520221225040) (lf 1153040261258608652) (lf 193520221225040) (lf 193520221225040)) (node (lf 3211529) (lf 891802896910827556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335877) (lf 3211591) (lf 8191201135623248773156) (lf 335877)) (node (lf 1062952877965000868) (lf 963869282075574302) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100344827939107644646129676) (lf 124806918242324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958059) (lf 792718200033984532) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 3441021) (lf 8560136028093227171896) (lf 5435957263)) (node (lf 31339638579221) (lf 7896044228741662457902) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 1022420481317765168) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014928) (lf 720660612841160726) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550627475) (lf 918833289090400308) (lf 1153040265822011472) (lf 12550627475)) (node (lf 1423205656064114740) (lf 1026922976333217846) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 121510733373595) (lf 6936651388628737638412) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072827) (lf 8191345243114743496726) (lf 2072827) (lf 2072827))) (node (node (lf 88858040197222780681601030) (lf 1135019264605519879) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840311491) (lf 9298122895628379537484) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 8117243010447808053262) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195157) (lf 882802294725836848) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384581) (lf 3342681) (lf 7010609516003201613862) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 918836583665713182) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 1022425977131155478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 118757993938964) (lf 16175177933) (lf 16175177933))) (node (node (lf 1543675923) (lf 98965106622494) (lf 1153042463234687032) (lf 1543675923)) (node (lf 846777897163571364) (lf 9298239972726016966702) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232641372183) (lf 1022425979681292348) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 882793497961725974) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103364831690892) (lf 102263507337270) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228309039) (lf 1144031961552699446) (lf 4228309039) (lf 4228309039)) (node (lf 139103053766861) (lf 999887087602483212) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089087) (lf 8560036932408750424090) (lf 2089087) (lf 2089087))) (node (node (lf 3825541157) (lf 1135024762902249558) (lf 3825541157) (lf 3825541157)) (node (lf 14430036163) (lf 8412697199984778100822) (lf 14430036163) (lf 14430036163)) (node (lf 131407143297191) (lf 936836692953399310) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490079) (lf 140749837697080) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 140750643003460) (lf 1204359)) (node (lf 3959775267) (lf 1144039658738401380) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 9298239996915272777818) (lf 14027399365) (lf 14027399365)) (node (lf 15638257833) (lf 7010609502809062080526) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624270987) (lf 3408231) (lf 1153022671488221232) (lf 13624270987)) (node (lf 3288719401) (lf 1135026961187029022) (lf 3288719401) (lf 3288719401)) (node (lf 1071978771065159822) (lf 124808529707088) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958119) (lf 855785088431357972) (lf 1958119) (lf 1958119))) (node (node (lf 47832447049751) (lf 139646903238686) (lf 1153049060572987452) (lf 47832447049751)) (node (lf 12416622761) (lf 8412634130898297126964) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 140754334285892) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 1153018271696814102) (lf 7986798647) (lf 7986798647))) (node (node (lf 1335331) (lf 963872583764852794) (lf 1335331) (lf 1335331)) (node (lf 139650796044462) (lf 8855355991966666555450) (lf 139650796044462) (lf 139650796044462)) (node (lf 17114587355) (lf 1153024868095590412) (lf 17114587355) (lf 17114587355)) (node (lf 17249050865) (lf 8560226083593100328986) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1613957) (lf 3350935) (lf 1044957170078908510) (lf 1613957)) (node (lf 12684976269) (lf 837765192095219742) (lf 12684976269) (lf 12684976269)) (node (lf 1663115) (lf 1130531059214909452) (lf 1663115) (lf 1663115)) (node (lf 811083) (lf 693636807732150292) (lf 811083) (lf 811083))) (node (node (lf 25840603750411) (lf 3359091) (lf 7674737344151785357360) (lf 25840603750411)) (node (lf 3557187619) (lf 8412526041208705155118) (lf 3557187619) (lf 3557187619)) (node (lf 132505178579089) (lf 140754334023716) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363505) (lf 140750239547412) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416393367) (lf 1035923580867362862) (lf 1153040265016705092) (lf 12416393367)) (node (lf 105015911276699) (lf 8855464075059188760628) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 720654015100207116) (lf 1794139) (lf 1794139)) (node (lf 17248755897) (lf 8560145016600784257046) (lf 17248755897) (lf 17248755897))) (node (node (lf 15369281699) (lf 963882479369502796) (lf 15369281699) (lf 15369281699)) (node (lf 13624713411) (lf 9298185936127558189114) (lf 13624713411) (lf 13624713411)) (node (lf 811043) (lf 1153043559793541132) (lf 811043) (lf 811043)) (node (lf 3326217) (lf 792724804620124198) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598033) (lf 3375437) (lf 8560226089090658467876) (lf 598033)) (node (lf 1062952877964951692) (lf 1080962874132037662) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 121510062301381) (lf 124807857881108) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 936833390257324052) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 3359103) (lf 8117423177522647384120) (lf 9731956877)) (node (lf 33538930286629) (lf 9297996778346138517550) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564352197) (lf 1022431476434206768) (lf 14564352197) (lf 14564352197)) (node (lf 9445818464106941382832) (lf 7010456384819777716246) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698373275) (lf 1026919680013271092) (lf 1153043564356943952) (lf 14698373275)) (node (lf 1548475) (lf 1144016568389681206) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029675162) (lf 6493947545257412608012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 1153049058022850582) (lf 2072701) (lf 2072701))) (node (node (lf 127005338427555) (lf 981902375437156438) (lf 127005338427555) (lf 127005338427555)) (node (lf 15369609413) (lf 8855419052257054507084) (lf 15369609413) (lf 15369609413)) (node (lf 1062977070778040484) (lf 6493947546356924235790) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326229) (lf 999895885037682736) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646737) (lf 3473755) (lf 8560145025396877279270) (lf 1646737)) (node (lf 97318524510351) (lf 1035930175722176542) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966988999) (lf 140754333909014) (lf 14966988999) (lf 14966988999)) (node (lf 1941733) (lf 17181179924) (lf 1941733) (lf 1941733))) (node (node (lf 10403111059) (lf 102263507337246) (lf 7969849227131725791292) (lf 10403111059)) (node (lf 103366442524836) (lf 981883680853508148) (lf 103366442524836) (lf 103366442524836)) (node (lf 103367511432038939215052822) (lf 140752723607612) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023603) (lf 990879889018814486) (lf 2023603) (lf 2023603))) (node (node (lf 120958896783500) (lf 117656670355510) (lf 120958896783500) (lf 120958896783500)) (node (lf 8523341871) (lf 1135026961187029046) (lf 8523341871) (lf 8523341871)) (node (lf 1810637) (lf 8560036924712169029644) (lf 1810637) (lf 1810637)) (node (lf 14093884496544365527102) (lf 7674638252865355120666) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7046897705) (lf 1144031962157006934) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 9371927891819419615318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 1044923084010487822) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227941) (lf 990895282852692028) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3227943) (lf 891817190561988670) (lf 155655)) (node (lf 11879653541) (lf 1080983766396960858) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 9371981935014948159574) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498697) (lf 7010555459613533536270) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1138699) (lf 3408225) (lf 8560226090190170095654) (lf 1138699)) (node (lf 131404458762415) (lf 981896874993221662) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730767) (lf 140754333941786) (lf 16040730767) (lf 16040730767)) (node (lf 7584211047) (lf 828759092217905172) (lf 7584211047) (lf 7584211047))) (node (node (lf 945853788618670227) (lf 117656670355486) (lf 7969885255928744820796) (lf 945853788618670227)) (node (lf 93696104730989123407855654) (lf 1144013269854765108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653084887) (lf 1044959920871243838) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 6936723451720333836310) (lf 1859763) (lf 1859763))) (node (node (lf 34636696870927) (lf 126452897726518) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576082975) (lf 1144039658134208566) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523604059) (lf 7674638245168773726220) (lf 8523604059) (lf 8523604059)) (node (lf 141304358887615) (lf 8560117997202043240474) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597579) (lf 3178809) (lf 140750777221190) (lf 1597579)) (node (lf 1400971) (lf 1144040758250029158) (lf 1400971) (lf 1400971)) (node (lf 15638143177) (lf 9372026978707803340900) (lf 15638143177) (lf 15638143177)) (node (lf 16175145129) (lf 8191210130727875624974) (lf 16175145129) (lf 16175145129))) (node (node (lf 1206973497100812292) (lf 3309929) (lf 7969840213335401267248) (lf 1206973497100812292)) (node (lf 11879702697) (lf 1144039658134208542) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418185) (lf 127558583844968) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 1044936275599491092) (lf 1974385) (lf 1974385))) (node (node (lf 963853893275631750) (lf 95666571755566) (lf 8117504245614475083838) (lf 963853893275631750)) (node (lf 33539064487979) (lf 8043744285419708792884) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002144061472918) (lf 140752723689542) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 8560117995003019984918) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476983971) (lf 1026922978682372154) (lf 11476983971) (lf 11476983971)) (node (lf 4228325425) (lf 8486466146488078221370) (lf 4228325425) (lf 4228325425)) (node (lf 6376071249) (lf 7674737324360576057356) (lf 6376071249) (lf 6376071249)) (node (lf 3326211) (lf 1153043560733065242) (lf 3326211) (lf 3326211)))) (node (node (node (lf 581639) (lf 3547567) (lf 7010510435711887654948) (lf 581639)) (node (lf 15906349233) (lf 1035923578652311582) (lf 15906349233) (lf 15906349233)) (node (lf 51132458688581) (lf 140752723230734) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941731) (lf 855766396733407252) (lf 1941731) (lf 1941731))) (node (node (lf 96216999387275) (lf 3252619) (lf 1153035865627951152) (lf 96216999387275)) (node (lf 12148170915) (lf 918829986595913774) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 1130507971215212582) (lf 6107586627) (lf 6107586627)) (node (lf 141303419347153) (lf 1044953867785797652) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 972878685320454294) (lf 1144009971790233646) (lf 1153035867104346182) (lf 972878685320454294)) (node (lf 9224218816401005428890) (lf 9371981916323250487348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357961242) (lf 792710503452540940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 135255501242552) (lf 7969930271034297679894) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 8412526037914533249156) (lf 1026932874287022156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530236715075) (lf 9298239979323086733370) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876069) (lf 936826793187508238) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 936839992696242214) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1106053) (lf 3260753) (lf 1153018272770555942) (lf 1106053)) (node (lf 61026184060967) (lf 117653515976734) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 124805308399638) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 96767761055764) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456909) (lf 3506559) (lf 7969885253729721565240) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 8855401021365870575662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14497235140) (lf 1022421581366280248) (lf 14497235140) (lf 14497235140)) (node (lf 958515) (lf 1153006177068728342) (lf 958515) (lf 958515))) (node (node (lf 12684845197) (lf 1080962875541815348) (lf 1153043565162250332) (lf 12684845197)) (node (lf 16980091061) (lf 1135019264605519926) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 828750301762093068) (lf 6241869901) (lf 6241869901)) (node (lf 14020088513050138345532) (lf 891800697484918810) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1035923583015338118) (lf 1035945571099918422) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027664485213765386246) (lf 9298185946023162839116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563847118798918) (lf 747685508603494414) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326231) (lf 882806692772347960) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548875) (lf 3440943) (lf 999903581619077182) (lf 548875)) (node (lf 15637815465) (lf 1035953267547095140) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 8486529214475047567450) (lf 5973352521) (lf 5973352521)) (node (lf 13282160193960348811304) (lf 8117360104038119899150) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2885902347) (lf 3514795) (lf 1153043561538371622) (lf 2885902347)) (node (lf 7010555477762724118670) (lf 981902372551442462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845511) (lf 138000521756720) (lf 16040845511) (lf 16040845511)) (node (lf 7449927727) (lf 936845484885409812) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243022085866012676) (lf 125353251864606) (lf 8191327249606954909756) (lf 1243022085866012676)) (node (lf 1515577) (lf 8412553066105004310580) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1022425980218163268) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 1153012774138593302) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882882575) (lf 131950455947318) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216672815) (lf 1135039055815114806) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523603999) (lf 1153018271025725452) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106334) (lf 7969849208440028119066) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 140751448309840) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 1135039056553410672) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 9372081023002843512934) (lf 6107521035) (lf 6107521035)) (node (lf 1007725) (lf 8117504219226196017166) (lf 1007725) (lf 1007725))) (node (node (lf 1155211) (lf 3506539) (lf 1153024870511509552) (lf 1155211)) (node (lf 132503030849681) (lf 1144046255204073502) (lf 132503030849681) (lf 132503030849681)) (node (lf 7583965201) (lf 1022413883442593828) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488510795824) (lf 972880879511109652) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 918829990555516974) (lf 1153040264614051902) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 9371909858729212428340) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973401625) (lf 140752723771472) (lf 5973401625) (lf 5973401625)) (node (lf 17249001689) (lf 8191201127926667378710) (lf 17249001689) (lf 17249001689))) (node (node (lf 1351717) (lf 1080966174076698682) (lf 1351717) (lf 1351717)) (node (lf 175926021685296) (lf 8412697184591615311930) (lf 175926021685296) (lf 175926021685296)) (node (lf 193520355475544) (lf 8560226075896518934540) (lf 193520355475544) (lf 193520355475544)) (node (lf 3547567) (lf 846766900637040676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3260741) (lf 8560081973902582349860) (lf 1630343)) (node (lf 15906152589) (lf 98959670804510) (lf 15906152589) (lf 15906152589)) (node (lf 51132458639373) (lf 16845635604) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 999881586956746772) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 3375485) (lf 1153049059767681072) (lf 1187857)) (node (lf 837768498751226002) (lf 1135002771930923054) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728659) (lf 1044959919260631078) (lf 1728659) (lf 1728659)) (node (lf 141303419314353) (lf 1044957166320730132) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 50031738707979) (lf 837768495663366196) (lf 1153043563685855302) (lf 50031738707979)) (node (lf 8389107771) (lf 918836583665713206) (lf 8389107771) (lf 8389107771)) (node (lf 122610379350219) (lf 720658413146783756) (lf 122610379350219) (lf 122610379350219)) (node (lf 1040507) (lf 1153035863883120662) (lf 1040507) (lf 1040507))) (node (node (lf 56628540153895) (lf 1080976069815566412) (lf 56628540153895) (lf 56628540153895)) (node (lf 11953940561512800755716) (lf 8412679180088710447180) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 107598678076773038304280612) (lf 6124994650483552600078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 828759099197292592) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646727) (lf 3490135) (lf 8191183122324250886182) (lf 1646727)) (node (lf 91276186993368266130636814) (lf 131948911968286) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707800064226900869260) (lf 1022420479572934678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 107762877497364) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 95666437472286) (lf 1153040264211398712) (lf 14027202705)) (node (lf 101716973740197) (lf 9298185929530488422446) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 140754334187576) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 828750302433181718) (lf 811091) (lf 811091))) (node (node (lf 14832377997) (lf 1135006071204577332) (lf 14832377997) (lf 14832377997)) (node (lf 4228341807) (lf 1035945568885194806) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 891800696545394700) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606910140) (lf 140748227035162) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3825541159) (lf 1135024762163740677) (lf 3825541159) (lf 3825541159)) (node (lf 14430052551) (lf 9298239989218691383372) (lf 14430052551) (lf 14430052551)) (node (lf 135805324288199) (lf 855771899660582926) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359007) (lf 990893083829436472) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 936856485370658884) (lf 1204357)) (node (lf 3154468899) (lf 1135032459349426276) (lf 3154468899) (lf 3154468899)) (node (lf 14027399367) (lf 8855473103149164445786) (lf 14027399367) (lf 14027399367)) (node (lf 16175145191) (lf 7674674275065304383502) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624254603) (lf 3424613) (lf 8117396151526836600880) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1026940568519524382) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159878) (lf 138001461280830) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1974511) (lf 1044931877552914452) (lf 1974511) (lf 1974511))) (node (node (lf 47830836387863) (lf 131950455947294) (lf 1153042463503122492) (lf 47830836387863)) (node (lf 3825639465) (lf 9371783757939645825076) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068487) (lf 1022439174357893188) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 7674638250666331865110) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551960982613777399822) (lf 139647037456438) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819316910) (lf 8043699252721969889338) (lf 12819316910) (lf 12819316910)) (node (lf 69825364418591) (lf 7010609501709550452748) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249067261) (lf 1153025968546758682) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 565253) (lf 3506491) (lf 999920074293493852) (lf 565253)) (node (lf 11879669901) (lf 1144052852877934716) (lf 11879669901) (lf 11879669901)) (node (lf 13758980235) (lf 1022424876948422668) (lf 13758980235) (lf 13758980235)) (node (lf 1007727) (lf 1153042460416114702) (lf 1007727) (lf 1007727))) (node (node (lf 1679501) (lf 3441009) (lf 7674728336952530599984) (lf 1679501)) (node (lf 1466419) (lf 7527082325669036064814) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 1022425978070679588) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 936853181466918932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972893717) (lf 1026916381478387758) (lf 1153049060707205182) (lf 5972893717)) (node (lf 103916399648923) (lf 9298140896832749518900) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384921) (lf 140754334482524) (lf 14564384921) (lf 14564384921)) (node (lf 16577667257) (lf 7969849206241004863510) (lf 16577667257) (lf 16577667257))) (node (node (lf 10773348927598900822020) (lf 1135009369739460666) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4765294659) (lf 9371927876426256826426) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 8560280119092047478796) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 936838893184614436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598021) (lf 3227975) (lf 1153024869706203172) (lf 598021)) (node (lf 1062946280492531852) (lf 981883680853491742) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912724082885) (lf 124807186710548) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859787) (lf 828746997589819412) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 3473789) (lf 1153024871048380472) (lf 3288473613)) (node (lf 33538661834789) (lf 8043618181331607306286) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698569923) (lf 1130506872374657072) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107210014896) (lf 6493947550754970746902) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14698111123) (lf 963869285229969460) (lf 8191345275000580702288) (lf 14698111123)) (node (lf 12685107381) (lf 1035930175722176566) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 7674521151578461880332) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089211) (lf 8560280124589605617686) (lf 2089211) (lf 2089211))) (node (node (lf 88859811084653856798556166) (lf 1135019265344110668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543875) (lf 9371909871923351961676) (lf 15369543875) (lf 15369543875)) (node (lf 128108474179749) (lf 8191029986742780477454) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227925) (lf 936845490254381104) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646725) (lf 3359067) (lf 8560136018197622521894) (lf 1646725)) (node (lf 91277957943850287122137102) (lf 963872580610506782) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027415751) (lf 1022431474689376278) (lf 14027415751) (lf 14027415751)) (node (lf 1974509) (lf 120957017227284) (lf 1974509) (lf 1974509))) (node (node (lf 1812111379) (lf 8925921310) (lf 8560289150480558047288) (lf 1812111379)) (node (lf 103366442524850) (lf 9372080992216517935150) (lf 103366442524850) (lf 103366442524850)) (node (lf 65426780905495) (lf 1130512370738184252) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056439) (lf 891800697216483350) (lf 2056439) (lf 2056439))) (node (node (lf 120957017735308) (lf 102263641554998) (lf 120957017735308) (lf 120957017735308)) (node (lf 4228309023) (lf 1026940568519524406) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 1044923083876270092) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529118) (lf 6936768489915630878746) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7046766629) (lf 1144031961552699397) (lf 7046766629) (lf 7046766629)) (node (lf 15503777987) (lf 8486484176279750525014) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 972865489972428814) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522847) (lf 855787294031331388) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 936857584882286662) (lf 1335431)) (node (lf 3959775243) (lf 1080990363466727526) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 9372026973210245202010) (lf 14564270277) (lf 14564270277)) (node (lf 16175145189) (lf 7674692289463813898254) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476885643) (lf 3424615) (lf 7010609521500759752752) (lf 11476885643)) (node (lf 7583703087) (lf 1144034160575987742) (lf 7583703087) (lf 7583703087)) (node (lf 1071978771065127054) (lf 138002669240400) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040911023) (lf 891813885987192852) (lf 16040911023) (lf 16040911023))) (node (node (lf 84022336846697872777953286) (lf 139647037456414) (lf 7969885257028256448574) (lf 84022336846697872777953286)) (node (lf 12416622745) (lf 8486421107193269551156) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 1022431477910601798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 6936804516513626652694) (lf 7986667575) (lf 7986667575))) (node (node (lf 2617548835) (lf 963872583899070522) (lf 2617548835) (lf 2617548835)) (node (lf 17047216302) (lf 9298077849736501100602) (lf 17047216302) (lf 17047216302)) (node (lf 17114587351) (lf 8117423153333391573004) (lf 17114587351) (lf 17114587351)) (node (lf 141304291885296) (lf 1153035864151556122) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1105927) (lf 3375425) (lf 140752387833950) (lf 1105927)) (node (lf 12685025445) (lf 918829986595848222) (lf 12685025445) (lf 12685025445)) (node (lf 14698504387) (lf 140754333827084) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 87970996731924) (lf 811051) (lf 811051))) (node (node (lf 81604190059559036492267526) (lf 3391859) (lf 1153030368069730352) (lf 81604190059559036492267526)) (node (lf 3557187603) (lf 8855247898978539700270) (lf 3557187603) (lf 3557187603)) (node (lf 1080978823225868432) (lf 1022418281623388198) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507191877809) (lf 972891874627551252) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877015) (lf 1080959577006932014) (lf 1153042464039993412) (lf 14563877015)) (node (lf 105015911211163) (lf 9298185932829023305780) (lf 105015911211163) (lf 105015911211163)) (node (lf 52233044189211) (lf 6493893502061884063756) (lf 52233044189211) (lf 52233044189211)) (node (lf 15638143161) (lf 1153025968278323222) (lf 15638143161) (lf 15638143161))) (node (node (lf 125906229436579) (lf 963882479503720524) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 9371972912422530613306) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 1153049057351761932) (lf 1876195) (lf 1876195)) (node (lf 3178765) (lf 828753601639153702) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335897) (lf 3391821) (lf 1153035864822644772) (lf 335897)) (node (lf 1433647) (lf 1135006070465789982) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 124808529051668) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 999883785980035092) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 3383707) (lf 8560145035292481929272) (lf 10805715087)) (node (lf 33538930286613) (lf 9371783754641110941742) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832787653) (lf 1044959919931719728) (lf 14832787653) (lf 14832787653)) (node (lf 9445818463007429755056) (lf 7674539171474529533974) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 981886983751221386) (lf 1026919680147488820) (lf 1153049061915164752) (lf 981886983751221386)) (node (lf 16980091067) (lf 963882476215304246) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029609626) (lf 8559982881516640485388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 747685509408800794) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 783718705347707014) (lf 981902375571374166) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8412634141899923931268) (lf 9298140910026889052236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044961022799544484) (lf 7010456380421731205134) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162391) (lf 1044931881311469616) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384601) (lf 3490139) (lf 1153025969352065062) (lf 1384601)) (node (lf 105015240155303) (lf 1080966172666970142) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730823) (lf 124805308432410) (lf 16040730823) (lf 16040730823)) (node (lf 16980484301) (lf 792723697592205332) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 102258473943047) (lf 8117423179721670639676) (lf 12013723795)) (node (lf 34638441930791) (lf 1026919677798301748) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038389123694614) (lf 140754334220348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 999887088273571862) (lf 2056419) (lf 2056419))) (node (node (lf 120958896832652) (lf 119855693643830) (lf 120958896832652) (lf 120958896832652)) (node (lf 8523341855) (lf 1144034160575987766) (lf 8523341855) (lf 8523341855)) (node (lf 2072797) (lf 6789194529629104635916) (lf 2072797) (lf 2072797)) (node (lf 115457101795695841518534718) (lf 7969786158045244817434) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11342766245) (lf 1026940570734198874) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 8486529212276024311894) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 140748226936846) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260709) (lf 999902482107449404) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548871) (lf 3309863) (lf 936853186835775550) (lf 548871)) (node (lf 12416524453) (lf 1135026961791287386) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 9298239994716249522262) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 7231916388498450808846) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1006739467) (lf 3440993) (lf 1153040263003439142) (lf 1006739467)) (node (lf 131403519221903) (lf 1080976068271767582) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966939847) (lf 124805576917028) (lf 14966939847) (lf 14966939847)) (node (lf 8523751535) (lf 846773490995822612) (lf 8523751535) (lf 8523751535))) (node (node (lf 10182836929063844724740) (lf 117656804573214) (lf 1153030368875036732) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 7527109350565335220276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 1130531062570352702) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 7010510428015306260502) (lf 1728691) (lf 1728691))) (node (node (lf 52228882915343) (lf 131948911968261) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216705583) (lf 1080990361923141686) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376087583) (lf 7969786150348663422988) (lf 6376087583) (lf 6376087583)) (node (lf 141304358756543) (lf 7010609509406131847194) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335443) (lf 3211577) (lf 972891879459455056) (lf 1335443)) (node (lf 11745452195) (lf 1135039055815114757) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 9372081021903331885156) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 1153025967741452302) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797105876965343236) (lf 3359083) (lf 8117414165925346115632) (lf 9887797105876965343236)) (node (lf 11879702673) (lf 1080990361923141662) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 17181728928) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 140749836845076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117657945956486) (lf 837765197128482862) (lf 8191291221909447508030) (lf 117657945956486)) (node (lf 94905178124558541550665770) (lf 8412679166894570913844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 140754334302278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 1153022669743390742) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013854883) (lf 1035930177802911802) (lf 12013854883) (lf 12013854883)) (node (lf 4094107697) (lf 8855401027962940342330) (lf 4094107697) (lf 4094107697)) (node (lf 6241853521) (lf 7969885229540465754124) (lf 6241853521) (lf 6241853521)) (node (lf 3416479) (lf 1153049058291286042) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171591) (lf 3178821) (lf 1153012775078117412) (lf 1171591)) (node (lf 15906250893) (lf 1080959575597105182) (lf 15906250893) (lf 15906250893)) (node (lf 51132727140421) (lf 140747018821646) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056429) (lf 891795194289242132) (lf 2056429) (lf 2056429))) (node (node (lf 11745239183) (lf 3449251) (lf 1153040263674527792) (lf 11745239183)) (node (lf 12148170899) (lf 981880382318624814) (lf 12148170899) (lf 12148170899)) (node (lf 1761491) (lf 1022424878693253158) (lf 1761491) (lf 1761491)) (node (lf 141303419347121) (lf 140751984590868) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269787) (lf 1144009971924451374) (lf 1153040265150922822) (lf 1269787)) (node (lf 9224227823600260169882) (lf 9298239976024551850036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 846753699786293260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140753059381432) (lf 8117504223624242528278) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1368103) (lf 1035940073407561804) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 9372026955618059157562) (lf 55530505183301) (lf 55530505183301)) (node (lf 64328477483045) (lf 140747017977870) (lf 64328477483045) (lf 64328477483045)) (node (lf 3326221) (lf 999890387479543846) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187975) (lf 3408215) (lf 6936804525309719674918) (lf 1187975)) (node (lf 34637904994319) (lf 119852807667742) (lf 34637904994319) (lf 34637904994319)) (node (lf 130305886822541) (lf 1022407285433204758) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 101165807632404) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 3539327) (lf 7969930289725995352120) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 9298122879135705120814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14765670596) (lf 1022424879901212728) (lf 14765670596) (lf 14765670596)) (node (lf 974947) (lf 738678309885607958) (lf 974947) (lf 974947))) (node (node (lf 14832328845) (lf 1080962874132037639) (lf 1153049062720471132) (lf 14832328845)) (node (lf 2072765) (lf 1144026463994478646) (lf 2072765) (lf 2072765)) (node (lf 8389369947) (lf 846764700271607820) (lf 8389369947) (lf 8389369947)) (node (lf 114852565098911132447113276) (lf 990879889287249946) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1384489) (lf 1080981565829988357) (lf 1384489) (lf 1384489)) (node (lf 12027736542807803314182) (lf 9371972922318135263308) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798886) (lf 792721504877281294) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162395) (lf 891813892027105336) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 1044939577892864062) (lf 286739)) (node (lf 15637881001) (lf 1035953267681312868) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 8855464095949909688410) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960214593576) (lf 8191147080333092323342) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9597722763) (lf 3539297) (lf 6936804530807277813808) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1080981565829988382) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966907023) (lf 124806919094328) (lf 14966907023) (lf 14966907023)) (node (lf 8523735087) (lf 972874282441244692) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243022086067363844) (lf 125353386082334) (lf 1153040264479834172) (lf 1243022086067363844)) (node (lf 3825655861) (lf 8486340042399976734772) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 1022431477776384068) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 6789194535126662774806) (lf 7852564533) (lf 7852564533))) (node (node (lf 52231030431767) (lf 138547391594550) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216672799) (lf 1144046255204073526) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451415) (lf 7674674273965792755724) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099734106302) (lf 8117423161029972967450) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 106501) (lf 3391803) (lf 999917875270238296) (lf 106501)) (node (lf 12550758539) (lf 1144046255673950320) (lf 12550758539) (lf 12550758539)) (node (lf 1679563) (lf 9372081028500401651824) (lf 1679563) (lf 1679563)) (node (lf 893003) (lf 8560226076996030562318) (lf 893003) (lf 893003))) (node (node (lf 13758472331) (lf 3285391) (lf 7674701315354766327856) (lf 13758472331)) (node (lf 16174686377) (lf 1144052852273938462) (lf 16174686377) (lf 16174686377)) (node (lf 12396716465226405969936) (lf 1022418281489170468) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488242360368) (lf 999902477677985812) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825410071) (lf 963865986695086126) (lf 8191345265104976052286) (lf 3825410071)) (node (lf 94905178124557991190806554) (lf 8412697181293080428596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1549287205854838808) (lf 140754334384208) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17249001657) (lf 8560136009401529499670) (lf 17249001657) (lf 17249001657))) (node (node (lf 10773132748219717271556) (lf 1080966172666970119) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 175926021652528) (lf 8486484160886587736122) (lf 175926021652528) (lf 175926021652528)) (node (lf 193520355475536) (lf 1153035863212032012) (lf 193520355475536) (lf 193520355475536)) (node (lf 3383707) (lf 855774099891798052) (lf 3383707) (lf 3383707)))) (node (node (node (lf 139271) (lf 3342661) (lf 1153018272636338212) (lf 139271)) (node (lf 15906349197) (lf 837768490630152222) (lf 15906349197) (lf 15906349197)) (node (lf 100344827939109294114947140) (lf 124805575901204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 1044917583901540372) (lf 2056431) (lf 2056431))) (node (node (lf 1140973581) (lf 3391869) (lf 7010609525898806263864) (lf 1140973581)) (node (lf 1482805) (lf 1144009971319881774) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 140752723427366) (lf 14698602707) (lf 14698602707)) (node (lf 132506789224625) (lf 140752387293204) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10404224882845061103626) (lf 837768495797583924) (lf 1153049061244076102) (lf 10404224882845061103626)) (node (lf 68723570860085) (lf 963872580610506806) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610379350171) (lf 6493929530858903093260) (lf 122610379350171) (lf 122610379350171)) (node (lf 1007707) (lf 8191327228716233981974) (lf 1007707) (lf 1007707))) (node (node (lf 56628003266595) (lf 1135019264605519877) (lf 56628003266595) (lf 56628003266595)) (node (lf 13490495683) (lf 8486466156383682871372) (lf 13490495683) (lf 13490495683)) (node (lf 107598382910851810972958756) (lf 6493929531958414721038) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260687) (lf 846773497706807344) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187973) (lf 3211609) (lf 8560118003799113007142) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 138546787041310) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 1022421579084578838) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177957) (lf 108862389141524) (lf 16175177957) (lf 16175177957))) (node (node (lf 7674638256168252850316) (lf 95666571690014) (lf 8191345261806441168952) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 9371972905825460846638) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 1022421581634715708) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 846764700942696470) (lf 811059) (lf 811059))) (node (node (lf 14832607393) (lf 1144013270325116980) (lf 14832607393) (lf 14832607393)) (node (lf 4228341791) (lf 1080981565829988406) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 936836692819181580) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606779068) (lf 6493992588950267789338) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7046766631) (lf 1135024762768031830) (lf 7046766631) (lf 7046766631)) (node (lf 15503794375) (lf 9372026965513663807564) (lf 15503794375) (lf 15503794375)) (node (lf 135805324288167) (lf 882793497424855054) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408159) (lf 999900283084193848) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 999906880153960516) (lf 1335429)) (node (lf 3959808043) (lf 1135032459483644004) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 9298194960918998990938) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404873) (lf 8560117990604973473806) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3457381) (lf 8191183127821809025072) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 1035947767908483102) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999913480043151502) (lf 124807724400708) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175194287) (lf 140749299908628) (lf 16175194287) (lf 16175194287))) (node (node (lf 30238650327059) (lf 138547391594526) (lf 8560289152679581302844) (lf 30238650327059)) (node (lf 3825639449) (lf 7896125296833490157620) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 1044959921273897028) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 7969786155846221561878) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960982613777367054) (lf 918836587491065914) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139650796044462) (lf 8412634134196832010298) (lf 139650796044462) (lf 139650796044462)) (node (lf 14967070935) (lf 7674692288364302270476) (lf 14967070935) (lf 14967070935)) (node (lf 141304359002353) (lf 7969930273233320935450) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1155205) (lf 3522875) (lf 1044956070567280732) (lf 1155205)) (node (lf 12684976293) (lf 810743593928343582) (lf 12684976293) (lf 12684976293)) (node (lf 1663171) (lf 1022425976460066828) (lf 1663171) (lf 1663171)) (node (lf 909387) (lf 1153043559927758862) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 3457393) (lf 8117450194722365145136) (lf 1171471)) (node (lf 3691421747) (lf 7896017207143898185774) (lf 3691421747) (lf 3691421747)) (node (lf 16174948497) (lf 1044959919126413348) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074417) (lf 999903577189629972) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5973155865) (lf 1026916381612605486) (lf 8560226106682844512324) (lf 5973155865)) (node (lf 103916399583387) (lf 9371927873127721943092) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777865) (lf 140753059471464) (lf 1777865) (lf 1777865)) (node (lf 17248887001) (lf 8117423158830949711894) (lf 17248887001) (lf 17248887001))) (node (node (lf 10773348927599102173188) (lf 1144016568860000314) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5570617411) (lf 8486529196882861523002) (lf 5570617411) (lf 5570617411)) (node (lf 843875) (lf 1153042460281896972) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 1044925284241702948) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204817) (lf 3260743) (lf 1153025969217847332) (lf 204817)) (node (lf 1062952877965000844) (lf 1026919677798285342) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912724082829) (lf 107758783856660) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 846761396367736852) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 3506557) (lf 7674701319752812838968) (lf 5435957261)) (node (lf 33538661834773) (lf 8412553062806469427246) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698569875) (lf 1130507971886301232) (lf 14698569875) (lf 14698569875)) (node (lf 8892402629997261095088) (lf 6789095455934860443670) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550627467) (lf 981883683739484212) (lf 8560280156475442823248) (lf 12550627467)) (node (lf 12685107381) (lf 1080966172666970166) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 8559964867118130970636) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056411) (lf 1153042460952985622) (lf 2056411) (lf 2056411))) (node (node (lf 88859811120682653817520134) (lf 1144026464464650316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758963909) (lf 8412697194487219961932) (lf 13758963909) (lf 13758963909)) (node (lf 130307497435301) (lf 1153003977508569102) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277077) (lf 972874287273410608) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253521) (lf 3391835) (lf 1153024869840420902) (lf 1253521)) (node (lf 97318524510375) (lf 981886979388424222) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966989003) (lf 1044959918186889238) (lf 14966989003) (lf 14966989003)) (node (lf 16980484325) (lf 122056528871444) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 9060139038) (lf 1153049060304551992) (lf 1812127763)) (node (lf 101167217918116) (lf 837768490630168628) (lf 101167217918116) (lf 101167217918116)) (node (lf 103367511432038939215151174) (lf 1044959920737026108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 936836693490270230) (lf 2023651) (lf 2023651))) (node (node (lf 120958896832666) (lf 112159112134710) (lf 120958896832666) (lf 120958896832666)) (node (lf 8523341879) (lf 1035947767908483126) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 140748226920460) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544902529086) (lf 7010555466210603302938) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825606697) (lf 1144031962022789206) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 8855419057754612645974) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 990879888481943566) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 936852087324147772) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 972886381901316166) (lf 1597575)) (node (lf 1433771) (lf 1135033558861054054) (lf 1433771) (lf 1433771)) (node (lf 15638012101) (lf 9372081016405773746266) (lf 15638012101) (lf 15638012101)) (node (lf 15638241481) (lf 8560136005003482988558) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624369291) (lf 3457383) (lf 7231970450385677025328) (lf 13624369291)) (node (lf 7583703081) (lf 1035953265466703902) (lf 7583703081) (lf 7583703081)) (node (lf 1071978770662473870) (lf 124809066578008) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2089199) (lf 936849882931986452) (lf 2089199) (lf 2089199))) (node (node (lf 84023517438318590189256710) (lf 810743599364210734) (lf 8117459209618201296958) (lf 84023517438318590189256710)) (node (lf 101716906541208) (lf 8855355988668131672116) (lf 101716906541208) (lf 101716906541208)) (node (lf 8191327264458147414166) (lf 1022435875957178438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089207) (lf 7010591492808599076886) (lf 2089207) (lf 2089207))) (node (node (lf 11208532131) (lf 981886982274367546) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 9371864826031473524794) (lf 139650796044462) (lf 139650796044462)) (node (lf 139652943790294) (lf 8560145011103226118156) (lf 139652943790294) (lf 139652943790294)) (node (lf 3162371) (lf 8191327230915257237530) (lf 3162371) (lf 3162371)))) (node (node (node (lf 122887) (lf 3408193) (lf 140753058922600) (lf 122887)) (node (lf 11879620749) (lf 963865983540641822) (lf 11879620749) (lf 11879620749)) (node (lf 14698504331) (lf 124805308334094) (lf 14698504331) (lf 14698504331)) (node (lf 614443) (lf 792716001010696212) (lf 614443) (lf 614443))) (node (node (lf 9961376916589078724614) (lf 3424627) (lf 7969930285327948841008) (lf 9961376916589078724614)) (node (lf 3959873587) (lf 9297969756748374245422) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1022420480646676518) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 990906273405468692) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12416458905) (lf 1080959577141149742) (lf 7969930297422576746566) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 9371972909123995729972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398278171) (lf 1152999579327774732) (lf 51133398278171) (lf 51133398278171)) (node (lf 140753999036632) (lf 1153029266813255702) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12148088997) (lf 981896877879017548) (lf 12148088997) (lf 12148088997)) (node (lf 14161600707) (lf 8855473085556978401338) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 87970459844622) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 855775199403425830) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598041) (lf 3457357) (lf 6789194543922755797030) (lf 598041)) (node (lf 26941189349415) (lf 1144013269854748702) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724033677) (lf 118753900298260) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023323630321834) (lf 1044919782924828692) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 3408255) (lf 1153025970560024632) (lf 11879456911)) (node (lf 31339638464533) (lf 7896125293534955274286) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836805) (lf 140752723509296) (lf 14832836805) (lf 14832836805)) (node (lf 974965) (lf 8117261029244364079126) (lf 974965) (lf 974965))) (node (node (lf 10805797005) (lf 1035926879268028468) (lf 1153042465382170712) (lf 10805797005)) (node (lf 16980091067) (lf 981896874993221686) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 738678309214519308) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020088513050675347548) (lf 792721505682587674) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8486285992611741450374) (lf 1026938371710943318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9371927886321861476428) (lf 1630279) (lf 1630279)) (node (lf 1062975421309026468) (lf 8117261024846317568014) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211543) (lf 140749300826160) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646745) (lf 3539291) (lf 1153029267886997542) (lf 1646745)) (node (lf 97318524477583) (lf 1135009369000722462) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027382927) (lf 1022424877887946778) (lf 14027382927) (lf 14027382927)) (node (lf 2072813) (lf 999889283538255892) (lf 2072813) (lf 2072813))) (node (node (lf 14161207443) (lf 102263641554974) (lf 8191210156016643063868) (lf 14161207443)) (node (lf 34638441930775) (lf 1035926877187260468) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110882003) (lf 990896378270679102) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 1044923084547358742) (lf 2056403) (lf 2056403))) (node (node (lf 17044242358287) (lf 119855827861558) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576148527) (lf 1035953265466703926) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 6936768482219049484300) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953183) (lf 8560081968405024210970) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11879653543) (lf 1026940570868416602) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 9371972927815693402198) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1153011674090078222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 1044938478381236284) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p41232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222e3a588db11be1ebc3d388cd10ee4a023d5c7ab11154a062a385450c5e1b8c3af527f81f604a293ec6870e2e1dd293dc4cb099a00b2292c8750f5e22c4356451f8a4a1be428f438d8d1e1d3438b838d0eed49e634a865ea4ef10ec21b802ca4eb1d343af9273a43a49c63a687130d161dda937c5b70bd149b62df869b07f21ca42ff526b885e492a934c3930f1d499e10181fd0bb5490632a820303fa4902932c5bf0b86077a453c7af114e1902931c641119a2374453487d8f5621f2930c8d110ed497e21f925d887a00b2218c435086200b28d4d1a910ed0d761ae867f04a5496e91a88e0a4b31ba43ba52578b82170c016525591aa217e45c885ea4a71aac928c8cf11a222ca927d17f116149362638522a4971a048fd524988521d34923c8df0f4e21dc46d87af119a15a43af86e30a85491634392438e9a1dda920c6490bb548fe0d381e4a47b08a4149523b8b7a19ec8fd521da43e236a3d4c74d0efa23843d4881f11be1e9c4178217057e48741939239874e0c1291bc80d246b231c44e5233842e09ba454c8a90c8121ae44f88b910d548c612c922f81ca0aca90ec77d243a09ba916c0b504b148ae15f8326a453085c15f832ea44f133c2ac47758e9a1dd2912c54308a2216e43a88dd10b5488e10b829d04dd488643a921f91ba2332407c8b9101d487640788b911c5486e0ee869d03c1486602581dd0d3a472a90bc8af0f6d0a0602585eb0502077a90ac03903fa067c0e25213809607fc13e81dc80a70164029808901494846161833ea4171bec383851c89ff13fc2828708a03f482c80f8401204d483e9078fcd03f63f72907c1f703f23fc2906d20d2062103c813520d88221034815520b8806103480e52098be2106428a45f38b7e17cc32f5207a00a10148075205a3f6197c3ab815ca40707fc0fe8252a40347f480c8407205547fe8ff902307fe40628ffc4050816404a8fec40f081640528fdc7590446197a8f3c21f23cd00060068001079147e60f581f91f9114560258514a3ef07e40fa8fa8a3eb012c1008082a3e7059473451f1801600040f981aea3df155c32f51ed843e1a048f5c4330cbd14560f0802b07f5143e28a850f0e1147a636584bca3cf1a7414851e5809a106404151e3a07e4786353902ca3bf39ec3c38e76a3bb3f6c3c38fdea3b71d641cc51d98b7e1d543928708a3af0be418f51d582c20be28e9c2f1063d47463408252a39f232c3fc51cb83fa472a8e6c13f0331472e025819f03c1472607280e71fa935f607180e91af9471e807827d1fb9471613e91c3809607fc0f14851919221428e0c82f11a21fba8dfc74b105a20d43d787ab119a21f42a285470dc618bc3b351bd8de215228ddc7530cee1db28dcc74d0e2e0e3c3be51b78846020a8dac8cd0f5e20b445d83270c7a1bca315c62b0c621bcc19388bf118e20c28d9c6a3093d46c646e882ca35f1d3415f8717065e46743bb51ad982a16a28d5c8dd110546a63d388dea2db45b42b051a78e9a0e1c34782170ef6467419551a5861e0eaa421c843154d468e16182f8a3271d4c8c951718cfe1d4c1b39192985716f42ec4b418ea619f43b84843985645c45a047ad8f5a210a8c3c41d0e7d2d065a09179185145de0a4832e982b45fc4414c018236064a5f4c75322ed2d062c6874d16822efc1c491870f5e233460088df0f4e20bc60a86e5069a466461081470ac615ac0bd80b517d130863b28631064d305660a834d0ec530562b38c15069a3082600c74d0ef21dec36f87150c5230043af85630ace30548c8c757099e165c21c8558a30f0e243a6882d11b61de43bd86eb0e2a18e4600832f028e052460a91758eae133c2cb84390ac12d062c6874d23222d0446687af11b6468a5a0d1750e9a2d048c351a18386463e2de83db0bbd461e3a6918b231e051c8c386df0dc61de446f815b0f4e305443b8544a3171d641118344a30f1d340a3918f0ebe18a4317877b11be056c3d38c1510ee151a5a0c2c306760ce45a0870d230e0d443b151878eb2158c2b3856b182a2fa42199172a2eb088c3ac874d06860cfc16191751682236c46f870d0f5e1e9c4668877231e461c3b1918b1829463e2b3918ea2e330ac1be8349185616348b887530eae1d646148c15177e05248cc517198561d348d08bbf234a1ebc466835f1852469c2b185670ad630545f4843302b645c28d3c3490ec61c341aa8b40a34b236c615858d0e9a468e3bc8717170d46861a4858d0e9a0d9c6149199029230548d088cd0f5e20b446d87790ef61bac31c8326a3430d243a68c210e1a0d845a04c218ec61d842b1856b0cc219a45f48c21016a0f6c2198470a33f1d348cf51998e9a46643d788cd231a20bc3d388df233f1de43bd86df0c521d828c6c3290dca46328cec8df2337234441751998e9a20b446d83290dd61de28cbc2b9064d46562be876aa32715f43b85191871e2e1a8c7c15b1829463619586310ec1462e3ac834902b60d0a8c4c74d10ea21dc3d787a7119a237c3af86290ee9461e3ac874d230e236c3d788cd0ebe18bc2a3814722f5461e3a69174a30b190446f88a991a222a28c1c74f02920caa8c0c83d22ff237446d517d8af21dc28bdc223068545e63a9857d22ef19fc3b85175970e1c5c3bc838f154d45ce2af8707068945c6264855ea2df157c8b6c4d509ae00b28b5c56f0ab1) (ReplayFast.packedGroup 6 0x6b41a485cd0ec24cc644a88c711a54c7e09d808299a3331465d87428fbb23243ee4cbb827e32ea45ec64f0cb2011c02684988ff3234445e86f28e93183c3fc88a30c024c6c668870b0cd216d43a486ff09ca138c1e185630b96225446388d30ebd1ede3db80628fa7232c3e9530580c60294676c7bf0f65334666880eb1951334639e86cf0c4a3344982808299a3193c023865b00960a440248ced19c231ec6248cd10602098c4924cf581e6047a3fcc8a30c2a1894300860f26361d5c3aa87490dea196c3278cf50db21fe43a19331263e12dc29c8082a66704f4091531f8b6a011c0258a09146a2884148868b0e26250c4c881d10b0a4c7c2f347f9a6621fe267cccf917920dec56d4cf986e233e2998c7550eb24c845e4932f86d62e42996c7130e362e42994c2b9057e2c0a992c30711c2349e463881e8ff3228c39e864f19ea1b6430a86250c1e4c6c99687f900d2349c99281e10056171437f84b126514cb63278cf5265712dc36c532987ba13923fcc7550cb6193c04191f5008e28d414887f8a64f1c3c45fc8c7117e1bca3e4c8c90f914c963aa865b0c9e1d64991c399051d349e3aa8759264533d645186150c4a1d543ac8d27264233d2991c3971a154c861b8837716b14c26389868b0a464c24290531fa4b61df2989c7130d16126c24c93098b020f7c3be925b0bc91fe63aa8759072e28844a1899106f61fe28edd2df1065349e15487550eb22f2457a836d185a28d49848b9090d71c6427b886b0bc933e61b68af48f7f232c3df4cf59a160aa41cb4cc5828232ee07480829147183c98d86fd0dea193c36a86d30e82476c10580ed198a32ec04191f5009a17e44518a20998b331465dc039007634e465d85c91a35331607686f50e82082c14c91db010647d432786fd0dea17e4026870b0cd21d0418687550e921d6445189a9144a0d341b883a9250e1d82451cd3919a2178c69347f983a23312307d31b0dfa1bd4327860f26261fe430e86d50da617643a085db041603b401d808323ea228c3ac8cfd19830d441a681c3129d228e32786fd0dea17e40268759144226d4451834b038625b2451ccf91982178c67a47f9a636193c3fc88a3263b082c31286d4a6371bd432786230da64c66210873e91474c4c307865b0c9e228c36c9319142a285c04180e704ad4c663ac8cfd069a26944d18ca901d6020a451d3130c1e1d6498c8cfd069a26944d188a2a6334c4c50a8a1711451fe6989860f0dea1d04312862319fa33b41d38ca919c21b3c3fc53178166095a989c60f0dea1d648ed8cfd26264c143a153138c3a0c749898bbb06962cf2989c31d0c3a0d441a68b0ca3b71bd439f81430e81183e37a860f0e86476c982c1411951476e37a860f0e82188c312930523b632a43fc931302de34d23fcc6590c9e1b643fc80e9010647940238498a62b16145f953138eae159c98784bb0ad62f5a988c5390e854c3e4ff89fd01054c260e887550eb20e5c984530d80c606c4985d1cf0f654c260f18cc48c1f183c39e8ca902de4c223dbc7b7021222bc3eb53098dfe138a431c7b5118a218a451c2b101051fe66978659007600dc2368d1b187a11244e1460f8dea193c35286d50da61cfc10580ed0842050c69c8243047a30f465d802f03ea4c2430788a311961fe40db82cf063d4c26202840b1a4e346c026803b01051fee46287faa60f286450d8082a60b1bf4327861d0daa08f42ed51db8eaa309c3ac8bbb06e2342c3aa91daa607498496a5301a3020ea297fc14301054bf6154869705254bee19592f30a954be60f881aea44f10e491352f7a596157c32f84d709aa0894110802ca2f70d6c8bd52f585960b2421852698eaa1a8493452f3906e211443f52f18eaa1c9434c878ea5df1d441c19282a35746ac43a52c98e3a4b22976c7570ade1daa10dc21b035d46563a991948ef71d3c2c2877aa5d703a40cc52e9918e21a28b5c4c922d54b9e0a1820b25cb03b404152e3908a20da970c82125bf22e444f522b8ea20e0c915477b86e21dea96ec3f90bed4b6e46d882d25b31d343bb86eb064d4b5e8d888cca37b1d441b5922aa3071d441b7814923060ca431f91bca5ab13042c18542a5a71d440a485870a8d460e1b791828f5f21d43d792d1910616ba967c8d111091e9e46787a725194b36389868b0ee94b2e32a87030abd4b2608d830aa4b3222c92c52c787a200b2962c6030d554b0e08d8f36a58312c424c52bf883e020a8b9c433099215b42af516f8eb245bc1a2917305920b2c92f517d86be1d6433e917c8fcf23243f35217a42e018a8b7c7590cba08b4117916ea57b0df4899482b910220aa95dc4c109f14ae633986d2a5271a1c94952b78d0e1dd295ac8ab0c814ace349878ca56319d4957c43924f14ab634b828ea5571c9c3c652a98e961c543bc525d8eb21c1c16482cb24ba1582953c7a7119d491e3a784290cda491a952c70b25471ebc4668760a54308a432f529f8eb208a41c986a10f261bec1a3529d87b611a2949c74f11164a4c92c529b8e0e138a94cc75904520e4c350833f0df61e4a94ac68125294a5e111835b252b02d412b529390ea1dd43d786df119a1d7a948c8dd10e949663a785470a8a18dc92c52818e9e21dc4679280a51f1d343bd528d910a16ba945c57d0edd4a261d69287919e234441f52858d2a47ea941c7170ef1)) (q (ReplayFast.packedGroup 6 0x16b29ccc3910b2a4dea920cb8d13124e649cf906519c2337c0f191cb03ca0694827802b0cbe49042178b8107ba172485c539f8c024e7c03c81e320e20e949ca939ca73f18045c38b6f0e322b2c34685b70e9629b49ca8b8f072216549bd88e31172227c2f483df273a079401180cb093210e42178b79248e2d8a9cec39d20f91e7e3cf8010a73318045658a6d171a4e649ca8b8f07224e6e1ce90b2a73318043a38529170e178c5b7871915961d2c536826304c24e545c7859526f6236c47088e511ba231c446888310d21fcc27b84bf09822de49cbd399272e1d5c06e81950b5a38ac71b81470ac6121c2af539983324e5e8128dfd091e40f29cac71f0e8131ee6eb8c7918f6026a9c9c2631471026e06580990136197a083c063020e1f4c3d9539187f617041df8708a7171c24082938aa71f195c117822d0e124e3626884d300594e2e32b86550142495a9c4c68b0bcd4e1e10f80e101ce0a448e58254a70b1bdc39f5383808e012c14853818c3a1cfa9bfc58d0b0a2a6a9bec74f0e9a307a96ec7230d2a16fc30a92dca6f71a34389877ca6570ac499551879c4e098c83e45d9a30e17629bcc7230a621d0a578c68f0d162bc29bbc22306b6057c12b53758a62147a9b9c13d02761d0a9b8c6fb26df1cfc3a08143063d4db626e8708a6d71a549b4c42f09354d9e2648708a6cb01ac00e81c4a6c73d9c77d817f1bed4d8634a84b10db14d7629b873ea6571a54995535b8d2a188c25a86d2905b1d2c41653558b6e1a3438d9354a54b085c1c392a4a59f4b3c467535583a2179a952c68f243f1d2c90f51db8e1619a43b0c74b0ec141a62df9354a08b1c7c8234777905e1dda40fc831118e207c183480d8e3e49a23bbc80d0076228c30787770e921bdc2df8395208e41149a78d08941b0d2412c495f8072315465882df19c51dde406803b1146183c83491db12be1dda4e3c30d05f51dde3b98065002e01cc9a781dd072e4d5483e8777126a249c49c86690e160d349a347778eee0d344d381d112e51dde347874b26b61c5c0e88777141a236c33492a492bf476c01d88a300ca005c03981dd26aa257c1bb837b1245257e0328073002e07744af89351272247c334870b26be0d249a3495f938e22744af49c78d1e1c4c93888e31172227c4e3935f06924d724e3c95b129207444e3535f8072468a9aed27111c622e444f87130d1e4d6c0e889c720ee0d5c4ad535b93021c2c9ae51dba6be0194039801703ba4d5401d88a326b6411283cc037069205ca822c06500e6005c0ee80390076264c4a28a1914460e5c4db83730b6a1a3438d81d120f241141a682170b9246f48ed85e6a6bf01c4037819900724d7c43a891ea6bf0194039801703ba4d5401c935f10ea257c0e88fcaa6bf00e443a8948a0d3203401d88a300ca005c03981dd26aa41a49af9360a30346041d553618ee601c41678073063e0e5c3868351269e4d7418790dea6bf01c41678073063e1c341a8935f126a248c49c866906ee4d1a9afc3510e1a0dec9ae830f06b643529aec981130619a49a3504194460dcc15b830f0b6a1a3438d81d120820c1430088230bce2114450506980ca01cc00b81dd26aa01c4167831f0c1e1d249ad8993072e2514511837320d14d6e38f8395208d4d662b18174a6af085c8de47638e961d8a8cbc217232d4d5630a872118794d4e0e3829904dd4d4630a86910da94b6e260858f0a89487e3b0921f25b54d3e1bd8371124d4d362c78774a69700dc00a801302fa05cc951c54f02b920b6951882ca69323643d683a8a68f1d2c9398760a68b140438453438e7a1392406c82f10194d0632e8470a6730b34384506983a20c3c834506ba5c24cfa3a4c03700721d2244ec03910eb0b0c1ab82f8905f00dc01c82a9043e0952406c8750c2a287c4a0868d0c0200ec4518a150b6a183c835898f0e3607442f3889b113a227c46888c7117220bc4068821267e25ac99c8941006e00e414c826f0426085c12c835513654cfe15b830f06094cf632986d8a6771c1c272506b86f641ac38f8a32901723744055339806e00e412a825b0426088c1a489b3237a263a99bc1e9199933b66768062a637018c67680a8a0ff0d6c4d9474984461d22835c36906f628cc823c6930f1d410601c803b208241bc2e4906a987b1a442fc48758076228c50a807100de0054032887514661c7c39f89170332263c0918c3d023614c44f74d2fa36220f261ec03900763bfc77985c91dcd21d634a86d3094221d437c87110e421c8c50f89ef0d1616243ba88db11ba220c01d84e509ce14a42b185a8938f16d401c803b208e179c2e4907e90eb00ec34a86d3094212c439f853113de271c29489d110ea281e50389d7899215c427348758e9a10a426085650a8621d446e88830b51216e42d844e938f163448b48a38b7a18742ec474986b60962307c65b11461d2401c80370c1e34bc01b803b0cb211b461e89d08c1f1d2401b803b1146185430786590cd21c2c98d846d006e00ec3aa89c7187a275a4e3c03700761d5c3ac8c3d138e265c4df83710ace49d298dc749006e00e4451865b1a5f1b3c12a4d1b8a62147244bc8b9112d30f66978d1b089230f245ec68b0bc91ed646287b500c5218e43180628e931bd498d88a30c4a193c3a486d9117a3344654530b80c64c2c0d753358e1619a42da82f705ea) (q (ReplayFast.packedGroup 6 0x4acc97b8083041a34e469b809b24594bde5c785b701be48b691684390b3d4ace5b781271596261c4c58a6d09264bdc7ad915d1c72045408c80d301764aca97bc989131a083404180e9159629b45c78391073a404296dcacb14da4a0e5c783912505451e05c92b2892f194424b4445931a4b2c2225087a10e178c8a352d587720fea965c67f23294ad608a811925671e7c3d25283873a44ca924c74d261148b63a69312a45300bc98d52258e964cd28f9c75725ed474e3a892faa35f1d3c91247a9870e1ea2610c74b1841026e023809aa2db0a9c9c3486b8b6e21aa316c75722d918ae316862aa31b1d2c8c645d98b7a17628cbc665249145de3a8917699eb0e0c8d74cbb8b6e4e2246ec74d26f523463ab936691971d448cb48c9808233d245ec5b71179231e1058cba918b1d3496d421b8066086a461c74f25a9230601992f8917704ec18f48b98d0248b245bc37f245122be3a69282915b1024000489982be47ca449c20723a50cae3a8832a8b9716d42e545e58b6e17920dac033036906c601981b0836700cc0d941af806606ba1e4c03507910f2e01a83ca814b00bc05240a7805e029a054c02f015104860208120823f010408f411d80820472085c031021502f601f80bc818300fc06040bf807e02fa061c03f0185075602181d483af010c0eb41d38086074a087c031021d0f3601a83cc836f00cc0db410d80620432084c03102110f9e02283e687cb01141f243e9808a0fa23bcc74d0ef1179e2db85e690bb234442e488d91a2224a3dcc8dd0f71219646e88989037237440d47ed91ba1fb23d0c8af0f412136457884c8ffb22bc3fe47c3915e1f0a3e7c8af0f9d215e457886490ab22bc42b484b918a212a402c8c510091f8646287e08fab23143ea4845918a2152411c8451045206642288188feb21143fa486d911a21b23f9c88d0fe5229645c92b4912b22e445b4817918e205a427c8c7112920ee41d884e90e720ec439485990762162440c8811149204e4408812900f220440347ff91021ffa424c8cb10911fa646587e88f3f23243cf480191922002379c8c30de51eee46086f28f7322ec3794641915a1902031c7bb00c51ece3dc80628f631ecc03147a58f62018a008c7a500211e863d080108f471e8c0084837906e2114473877c90ef164c1c4814906521bc43a6832b0c7e1bac31c877d11be234443b854a864f1d44193432f8ea20cba194c75106510cb63a8832c8ebf1d2c3af47678e961d9a3b2c74b0ec91df63a6877c8a8f1d3c2a3454b8e9e152a2a1c74f0a8515163a785448a931d3c2a445cd8b6a17322e7c5b50b9d17462da85d0a55719d4995529780924cca822c7552089411e3aa9046987b16fc61e528b89624daa940c67326c149fe34092968c1f1d4c307517b8eb245ea913c757244d499e10f92fca4cb1d5495952418eaa4aaa91fc04b247d0a060ff8280a43307f490c521b8096486a908c753251548262de926686bb088c1ae51c9809249fa8b9c759242145ae101920898f7038c8e441dd809607720efc04b03bd078602581e083cb012c0f243fb809a0fea3c7c7550f1d1e463aa87908f1b1d543c647938eaa1e4a0f1c04b03c515763ab855c8ab71d5c2ad43478eb20d1a2b0c7570ac115663ab85588abf1d5c2af4b418eae45aa2b9c57316811dbe3a9876e8357170c0d543c18b820f022ffc5bf0bfd049602481248253012409441278092049a065c0470195048e02481228bb716f42ed45dd8b7a17722fec5bf0bf917ee2df85fa8bf316fc2fc45f78b7e17da0e2c03903890f7601d83dc867f1d6419f43418eb20d021a1c75906850d163ac83448bbf16f42ef47718ea61dc23b6c7530ed91dae3a9876a98f31d2c9be48db8eae45ca455c03926c9228e33788a2905f19d4417489f8eae4b2a434c04b24c911165c6844510d2191c3218b6f0e3e1e34448c59b16f2159c330874b0cf61a045c08b630e1610a43af922125a921a65c38b6f0e962b2c5368b8f2732236c46e88cd0cc21d2c33d868117022d8c385856b0ebd17a633d8626888b2e1c5b7871915961a342db8b8d14da224434f8b8f0722165493888db11c6238447288dd1172231c4468883113e21a43f984450c021d1c29488ab0bd213dc25f84c116f231e4865848d217931e65658a6d04c64e5a455cb8716de1a7c22285e3159629b45c7839118f201e44554c798d3e2b2c5368b8f07220e740cc9010888b2b2c5368b8f07224e6c2228a6c9157078c9ce4891970e2b2c5368b8d2482233c5c78391273629b45b7844595962e3c1c885b70e3249c447188b9113e4e243468c79038e262412f844517021884041839d230e03748084445a4e2238c45c88ab11b6237444885b70e9619a438585cb24ea19041e18563088a109c2348b6298f30e7489a48cf96de2e1c53681270eaa1c7c3c693950b3631e45bc8f1b0ace4324467817f1fbe058c7c048cf8eaa1c7c3c685811c26233c06e8fde98f31d5438f878d0b022e1c38c8acb0d1a16dc3a58a6d0b362de4260856718f6098c2f3889b11a221dc940854302fe109c7868c790cbe06940f24c7b8eaa1c7c3c6859b16f2159c2c0878f0e962e1c46780790c4e16f43a18529072a16b48fd8885084e4c0a467c5670e322b2c34685b70e9626240418c7b0c422e04334870b0ebe235446788b911a2227c44285e509de) (ReplayFast.packedGroup 6 0x1a742fb53b7833e176a963c2c5258e139a9dac76127674b5c19440c58456031414953af898e1c229d6c20303b94ea646b875ea7130cbc109865e8bd31c2429180fd06b10f3642583cc87db49842a140b9817210e49d4938881732de45369283275202e45c3821507da2e3c5b7930925990fb603f87230a660fb42f44063879220ec03153a9a7524ebc5c680b900fe01ec53693ad0b362e3c2bb876f03320df4808835f07314eb603f812716de020403d89890b3e1c7c29b93aca76315ec23453af8b0202e403f8b8727522dbc0938537275e2e3c2cf92cd11be4a9c9d88b630ad619b497b8764a76313241eb856d09c14ebe29b808100fe01ec4c4871f275b4d748f28199275740cc81284ef1e014ea69d380b88bb3187c2ec53a78e4614cc263935d083e13929d2c7f911bd4e8e16a85cc8f7721f43dd53a1812e032a1aec0fb06b304ec09140b994da4a0c1ac80b9170e0d745b78215171e4b3447387ad26122de49cf843916822e32984c8df24c24c2499a8b8d25662d8a1aeca6d25060d6405c8b87042a2e3c966835d11ce2de43d6939f171a15dc9135333841e189a1acc58101720c345c38a6d06b22e3c96688e70f5a4ccc2cf939f171a15dc3b7834906fa0eaa9cfc30d06fa4bdc1d553338b020d742cb8b78a5ef0d241a8834d16022d5c0ad82c323150d765c392cd11ce1eb4186837d075e0eac14c834906ba48445c6435da48e0d345b1927f16ad0d661ac859b16f10d6638f859d16de02e497b8b8d06b201f418e933326dd0d662ce8b6f25ee2e345c3871901720d641ae52f78e3e1a7c3c783690eaa160405c8a6d0ace4bdc448839504464e7c99a88c316c6109c32f857b1a654e7e186887f25221eb444183af075616b414c834906a214a41298b010e7e081c0e18626a6674ccc313539d86ae0d129ccc6810ec61d7c1a4834d06a219a45ab8b01170202d411181c304b14476105831e9e833d040c5911ca72f0a4c14a822703c146ee9748878906f08a419f4753a6f6151a2d5c389106e21da1aec0b90e3e1cfc107862723760d9418f4359a5662d8c39a85290b0229b42cd869f16f21e3c26093350aca0da443c887f25224ba43fa888309ee0f7c2d584a106b22b2c9348b570292065405b84990c9246521acc73d0e6a09741ca835926de081c105835c86b31d4c1ac82c30ede1db426c86450e114e1e313873ea6f748843b340b9817229b49bd9386a72b10e49c4c4c90ae215629c3d28300fa2e1c10a8b8f259a237c95385390e8e189c9998b8d26124e245bc537ba6f629b405c807d270e2e3c2cf9395171a15dc3b586770c4e14e43a35395a5062e1c96688df254e4e2603e853926221d1c37d862727122d8c2b5866d25b61d94386834905ea2c029c4c4c90ada0f6c270538781721c7c988537ba6f602e29bec7dd0f494dee39185350e854a7633c929ca6d71a849b3c71f0f194d962948746a66719dc8ca40b994da02e49418b87042a2e3c96688df24c24de45b79333171a4acc5b1933516f24d8621c8b40a66b159421488c2a6674a0c9848b7908724cac5b1856b0ae24592995c56d09921562984d2830ace491c8b2857b16c54bee26091c38aca470a05cd37901724bec5c69309263715dc989c67f0ed54c265b78a6d25062de42cf84c1101a1c7c5ab8743029214a49598b630aca15148d585aca5f72dbc3518a6d25062e1c97b8b8f0b3e4b343ab843911be4a9c97d8b6325b61c2c5c093038b7a087c97ec67b0cbd4bee46d86810eae26344c4815902aa495c97cc21f0cbd4bde35192830b36203438f8b7916ae1e3c260856702920da41a68545237e48848c652db8ad64ad6336875e90d719e443540b994da02e4941c5810b1a162c5c7839f16dd49063368569245a233e910875e873f1a7c92040b9959629b405c8215250502e62228a6d017211ec23b84a115962e1c9bc812716de233c5c7859f0722237447287ab099215c42af815b073e3cf489184ef0b61233e5b780b9090226344c493950c02224446780ed041a020a959c67d0afe1daa916c4c10ad2470e21485429a730834313498b81f6048a4c3c4290a8d21ae1ed8c2a8c0b19b42b592748bd3147c28e84d3024502e69bc80b9088b4b2c5c64219842e0cba05ccb6f14da02e42c08595171e085638f84c28173111405c8215272a08342f442158172198422291c3170e2dbc38c8acb14da2e3c1c888dd11c6238446f92df25d24a9c10a86010e8e14a491685e309ee12fc37192b30ebe4b542b184e6842b2b2c5368b8f0722192432187190d1a26344c485e507be126406f8083073a083489a40b98e9611145c38b6f0e322b2c34685b7131a261c4c5898914da02e438f84c30d3e4e542cd8601041a2de404184c10ace033406f87430a5221ac1ef83e107c61264213842f11862d8c43d887910fa19b496f92e90c82179c95d8219042a072c95a44c38d3e1e3205cc44523860a645c38b6f0e322b2c5368b8f0722237447092e91a7218043a3852925b648b42f181cf039613dc27d84c325664b543008a6d171e0e4446e88e3101e2dbc34689871316167c3ab84390e821bdc246865f1856084c5c082730c0a02ec05c92b4a5672b2c5368b8f07220e74891522d87224e7269ccacb14da2e3c1c88b8711ba238c96f844516de1c6434685b7131a26242f385e5039e072c1f083e325b6)))) (q (q (ReplayFast.packedGroup 6 0x16bc206917b028e064c08d8e598326044c08b852f10de1f4c0868e5917c7058c73549e786ae50024b4c56301720dd44f381470af6167434f863b8e9650ac4b48be3119a23643d6942923160ad4161863b09822ca231dc5430c7610a43dc871d17a150ae43e88d7284f2f8c4b4c70d0e160d6c111834505860b2c164896912ca2cec93b923a97c74b6c3af8763284e19a41a482c305f2070c5f1542986a24692a13d2db0ec60d4458f5425840a0acaa11c6990bfd50860b4834693cf158c05c857b0b3a4fdc948888310fe1eb43fa85ad032606542d78529081a0104089811b01a614bc4f388710e3e20343a1921715ca0c3414d83aea83f0cd4384541d88524b4a536ca6d03254b260e892c8a83749dc32f54198a5213e2a0bc75f243a1de2a04d2472811505615f9226a8274e3c1a254118c76150aa07c34702d20cfaa06c08f0059502e2b185430a8a10a40a494098af62e6a9e0c7210bfd4e9e0e182faa6f719b49bd45e98a62131c3919379274e1cfc9e086010bd230a2a03c1c30bb517a699985b7249216f428b85e8a80b496c9aa52e18e3607449aa92e10609500e2db871b117d50061618340a7ff0e045e353fd91161de29fdc22f06854fd696d875f27ea2e6a9fcc6010bf14fde2a38545085213045e853f58c5e18c41c082bf02920cbc97992d2a7df1c343b153df8252472407e8340a7971ee446653bd8f6a1f329ccc2bf25914d861dc84e4a637197412b52bb82361c7495d5309857e0ca2913d1bf065145e609e8126a2230e2c1c08ad896c716746034a6d8fea21fa19cc20103c502e653680b916c60ce42c38b790aee489a5b1c0b906724d84536931b171e0df49848b7901720ce4888856516c619f49e5877106be0e647c8816120194446536931b171e0df498480b9067244bc1cc835f22f2444298dd3df01714c262be80b8a443131c2714b87a442151a5b7c3d109c1065e05a817c81730ce40cb80b909922b2e21c85588173065c5c68b790ace29b42c380b927a22dbc260931b0ace2b2c9de93989597159c2c388cd11ae4a443d585430b5e109c2509188832f15c40cb47ed80ee12f20cbc0b9032e1e72376c2c305e9065e5368b790b0e158c5c683390e3e4fbc2bd8b63085219b40cb86e30e1a1c2c2a18b01170221f446b9308832f19b4214871f0b0e1d2c96d924111aa23345b792df0fda4a4426385310a8e150c96985210a3a051c37486ed16ae04441ef929f032e2b2c1fc8b870d1a2294134926ea3170d6c8c553f38372088445c424b8496197a9f8c1390245489e2c5922716dd4fbe1b483790f261a8456553ed8fa61ec29f5c1c327d319ec2ef516f82b645ba9eec43323110ce69ee8b8d06724f9e2b193e58cfe0d9c3b853e18d46197a19cd3dd171a0ce42b784c927c22e3c2c08a6d06fa4f945b787150ef223943d5939f0b594f962cb8338a7c71de460a85aca7c34f745c693df8f2a02e29eec33901721d6c2cd879ca7b7088c19f53d9886615d42af53d785861c229ead2cf0b594f4e1a292bd84520e72431c863095d45e61a491788673160495e859f06724f3e2b193d086732de49e78b6314da131c2148b8f0e4614c419c8b8d06fa4f4c0a48b570afa0d7c5f453d38a8e21fc43e87f511ca064c966811110860fe429143398a621c8c2638b8f248e19b4966884307f21a6c2fb83390c022e0438592db11aa225c2e583c309c94f3e05c93cf171a15e49e8c4c70a62138a9e7c75b0f394f36334870b0ebd4f2e33e814916ae0d7c995c57f0ee14af605c92bd0f2a2e3295eca6d01722de42b387870b0216745b7932b257a2d8c99a92410cda21f438688d716021d941a4834d16ae4f261119172a57b13042b393bd273223349488545028e052495e53c7845a4f16117927aa77b1c2c5c0938990d60f6c39b84e8a6572de42b3857b26372d8c99a92410cda21f4386870b11ae2c045c093098eca0d241a681c323462d5a95ed17b16ad4a0e0dc825291230e6495e43398e424ef205cc339272a02e2222c433265502e65bc8a6d01720ce494192f7171e11145b78715261222425a0cb410c924bb297bc7250d321e328c4c681016a11ba447d1890a8618bc31b875f243a1dd219cc339111e4c6c5c6488f867202e42df872111a20ad42cd8b8f0b2e2dbc38a84c908721d5c34d858114da223c2b1856b0abe2d8c0a3815b16ae0e243bc88df0d02466c9c4488f8672166c05c85bf0e42234497b8b8f0b2e2dbc38a858114da223c5b192db119a45fc44852f781721c845c78a6d0e1a1c2c5808b810586184c5ab874107120bac1cc92f72201223e19c80b90b362e3c2cb8b6f0e2a13242c08a6d0ada223c9cfc52909c5223e39085ad111e4f143d6870b273e2e048ecc6130e810ce605c8a6d16f20ce4222859e91230df43bc4445898e02e439483f914da4f0429893790eb2148c5ab813b0292048c07d8c84867311142ce8b6f09824bc42c08567067216745b787250eaa1a6c2c085bf1122197c243842f0bee2d8c30992410e162e0219cc369131a2624109833916ae05242a2887f044a0884971927b22ee0ad48ec4339867208b4117927b23b14f164428883254e45fc3af86290ee94f0e8bf85430c6e1dd29e0c7210b7e0fe426393790a6217a29dec61327794efe43e8544a77b17dc2fe86430d3a4ede90493b703b94eee90e8760a773) (q (ReplayFast.packedGroup 6 0x10342018409201e401c80290030772528c778939301c2039c6f68d69010e52a41ee85c50baa11ec7d7900d09da063405f87cd0fc21fec08f800f036152a6206900709664e4ea5184092006100c802804d081a401c208900f291e4afc1018fbf1de2083c7f18301041a3f4423d847f08fa40346f68295031a4e4aa51c403200a103480394a3294f11fc6f654a3a946402ca538087011635a40b38f62a94f529c3e68403200a1034803847b201a523c02d80bf030e262c7b154a78822403c2049003080640141dc83fd081a401ca51900b08b60f742ea8faf0b8a01843ea87fb294e17c47df819d0361529ea51900b0812400c1fe8403200a0ee4206900708b639ac208900f07ba174c26e803b009a017c6498c9525aa11d428d847d0cbe1c2407e81a9005a02747b194a581ea0422401c05b00c2098c04381d5014e1efc40154a38806401420694a5200d523e1fe8539201210248018403200a0ee4206900700ee1044807948f2946116c80594a588f61684806549ba93639aaa47c5392012102480183fd081a401c208900f00fa523c25883db0c4d523e29c9009081a401c1fe8411201e01dca4754a3897a18441ee549b85be526aa50c18d293f23243efc7df293b1f4c084549b80be01840d9810f29331ffc3ec5489810e5222a4bc67b0cbe08e42ed54959cd6017c02d844108be35a40438109284e029aa49c10b28ba047aa48c2c70059523e25e86cb2021523604380c0a91302fca4487caa9171cdc80854898f7e029aa43c089014a05443f387bca5b345fc8d892d88dcf1b9c3779485a486520e8ce8326a903088c8c5835b05860b2412b825928ff08140e25253a4a61d7aa3ec2b7061e0b92a3dc5670b0a4ff2a3cc0e923994afe01d92bea8ef133c2905475a4f61392a39d3310b9551c63758326a8df03447ea546d811602faa35c0d31bcd34c63478217243d332e68f8ccb0bc634c2a34c5750b3d519e389927124b622f2a32c6fb0e0e148296ac41325a9518e0ce81aea8c31c345975315a62a2ffa93ac70b24e9514e2bd84e2861315c4184544ba51e305660a85aea57b0d1495e8340a883088c1a14e1d8272049a5b1c0dd1c390c262be830928a61e72184c30916c615f460d4b638612514c5b187ab0fe630741be85632882239c2d787ad289602e2a2fc10b28bb1f4c3ef544ba8522ccc161918b028e058c0b38193032a35dc73d8113022e034ca25545b8d36197aa2cc68f0ef9515e0bf8deca8a715f42b89452a7ef0dd49fb545585be3592a29c30918361674a29878717ee02e41ba811b22f6058c8e48ef0a8a72fdc05c811b28a6088c1ad834505860b2c599812906a23cc2a29c16323923c02a28c22912d1513e0fa9216a883510460e4b638ac62d8c2b88c1ca89b046c27c544b810e042ca23c0a5284f1f0c3eb541585720d2c194540b80ee0acaa04c229068d21c690b8870a803051c1a253f782361c74a10487190e214ba184c57d0611396638a877896c70df4a22463b8cda1d922f4c0fb02490c262b183090c7617a45e2814906de4b4c2a2863f0c6e1ba437884c1065e301c971859d11ce1df461745e98c762d8c617853b06fa1e742cf87590bd12d8e31d83090af62fb499a8b628c7718ec72c80b90ac650545e394092879396631d83090ac615eca0593f7098205242ce8ba693cf1ba44e3c6370a8518ee29d85630172500431d8717071e1e7445793fd11be239c0a392a70f5a271c32984930d461a6c1ce8343068e0d24161923f075a461ca148abc938f158c2bd9426861302e494888830ac621f4a238309138e16b443f87f513ce2f141b78149032616bc971879d0f0e103415f811b06520d2c72c49e7938e21f4a2383090f3a1e1c43f87f510f2349c05c83750b3a301c08d871d0326051c4f38b4728430c3c15b8306a7eb08a4a108836938f21f4a2383090f3a235c43f87ad25c621e4693944b231a02e42b1837528522c442bd836127ea167436f86e50e162e9c5dc811b0386271c183541586ea0524a0a544b8a7621f4a239400a893088c1ad833ea88f2394a20544591ca235ca21d28f0ef218a4536c6df0ebd0c2643e88d710fe4b8c1848c2f14da2f1c8c6c14906de4632536cc2f0a765002184d291110621e469385630612167434f8a6d02922f145d3857b173616b4920871f0a521b7c372878f0e860da405c830d02360c1a536c87f0ac602e497187f506ea510c15f9415065e301c31f811b14d9510e1ba8c01174d0c2643c92e91a4e21ec96f853b0b3a1a7c05c940106ea301c260811b0e3a13f427c83df0a521c7c4068af30e861cfc186860106124d540e385ff185146361a6918ca82b0d34a0a543790fe21f497188e5286d5106a1e80b8a87f1a6c39483f90bed50f61c788aea87718fc197543987221de2a1bc389251e1de431c86eb065d50ce1c89432a86b0d3c46554338d1e4a3aa18c21f04ad50be10f8292a85b1a841c9879294db29b42a3542b83860be2a00c0b90c760dd42b1859f0f3a15ec5f784292802150c2a386e3028e4b6c46c87ad28522d249e9c35705864f4c4f354018cda131c43f887d0f5a235ca1492db0eca2d2438583490e4614c416184e50e7e30942ea82f892d30d5c8b9463b817225a43c187870af60dd42b1940127ee051c2ce863aa7ef16749fb540186ea158c43f92910fea1eb444194290b5a) (ReplayFast.packedGroup 6 0x53ee16382f4a9f3096c12b81b9044a00b2a7bc4c90ae2138aa7ac6f90e8953ce386834f0ec153c60ad88daa9df178c8b354ed894e15ac2d454eb899e4f62a03c67b280d22864508823061553a625e80e1093d539e07e80ff29cb1cc438454e382fe5222a69c05f00c20c64a69810aa9c30b7c0d7545b87f610bca2d54df82761cd4a6ec12529b703fc07e8708a5f310bc35192f8a9b3533c3d254d781e6042a239d3c10c4d11ae239864908d55356164822d0689534e41587d8a9630ffc1da810929620f22a68c02b07ba06ec404c67b0bb507562f181d507d2216440454cf9002074c12e80caa99b00bc06b87a4a997192c32e846e8fcb04fc06e92be8d6b1b0435a865e893b21643f24497892e1272a64c6990f25204e3d988130545531e1bd836d06e62d6a986c0430066067498681d510021fdc3d28609036153161e494c390761f1a8b1c0ed0979421e8439162a983118425e445788ae12f2a05c07d281552fe08e800f03a552f634f865ea97708343a054b9817e52de3e587bf014952d6159820b041a1d1a9eec57527b94da634f9368a9671be427152f98d024be2a43c1830a7a521aa58c83b0fb552be09a94a4a95746c4a53c83d075552860b58254a9371a9c8b4530d8066181c301930ca633108c98c549781f64a5a929c66524a5525620287b4a91f0204159548ba8524a1c9c9c6650e1a0d443b05207912a2102802c6490cba094a22bc45708c6197a6f6c1f30066010409792169007015c02c882b063111f639087088337136c38440c5825a03cc0c6810900aa02fa028c05b00be523c9c9900900a23f4406280ed01be03948038ded1ad210042038087200a400c26f8e6b2016066c22580a70f821f5408480f101e6049477840c580a23f44a4780c52006102c1ff8407201e4014803820d23ca00dc23e84750af6175e340847088fb0314801840b201e01447e88407200e1b3c1fe84bc818b01447e8948f007603148038401081e4014807820d23c9031601d80511fa2523c1fe80c5041a1b3c0418049008e3bc46f68e6b01e6525425e40c5a40e11f422080511fa20ff401d948f009a020c1028faf04163f8c0628d6900be016c73582df021e1f5c3e180a7010e529a23ec0511fa20ff401d948f009a020c1028faf03fe3efc0ce820b1fc60ee41ee85c5293501460288d69018a4e4ca459008818b0ff46498c95201e481c207840b200e400c22f83b907ba11f423a949680ab1f543e6405180a23ebc01c8299291e0ff402a801b01e2031410480830bae37b40709007080e52d480145d780360ff401c948f0412020c0788029014602dc07785d7200a0ffc80185d5292a0f722ebc4cd1cd60ff46498c950336175a3e2c1010e11175e104802700520fec2f686130e120b1c0e240c580aa03c48079207081e401c23f94ab1bd901560288faf053201548079207081e401c06281fd294e3efc9038e6b291e017c02d80870336098c06087cd024a1f54778850181e60422062d207201e102c80183b9081e401c0268e6b0072523c1fe8c93192a020c0708ded09660f742eb819b25aa1a6c23a865f03421c8401685f9018a07720cdd3932012017c27585030a16403477880f3294101560288faf04124e4c8048c93192a015480283ff2006136c2ea87310e12068c3e281c480ab4e4c804873100a23ebc9c9900907fa324c64a819b059e52bc80180550a0252c43844501809a1c1c2808613272101560288faf0412523c01c91e5080e401c0708ded1cd64e4c80483fd1926325402a85e10be23efca58870909b2402c22694a9100552c60288faf0f8b0bbc17687c4a95f013473580392726402402f805b1926325426d83b90e12043c0d187d7005a1f0c04280a4833701447d78209272640246498c950336400c26d85d50e121ffe0d181c4833701447d78209291e00e48f28e6b080e401c0708ded010e4e4c804948f00be016c05287c10faa066c08447c59fea0e9c7f1405180a239aa1e3c05f00b601840d787ff0fb21f141e2c10b00120292028c3c500a2523ca5794a9078e40141ff9003257e01240238ef11bda03cca55c087295552a602f805b0016003ca5443c780a20f14a47804d295e4afc80193932012017c1e387d729610f1e02d80610f861ff405483c7036152be02f80610406083c7df8fe3033a0b7c08794ada93206ba1e2c05f00b601841fe900f240e102c80183b91cd60f143e080a501520024005844102120f743eb85c50ffa06c21e2d393201239aca47805f0faa0424078819b81e63bc4285812480a301448079207081e102c803900301c237b404383b907fa52bc2e284b307b90146a599003080e401c0708ded010e016ca5680792966400c203900701c237b4028800f07fe401403083fd036217141e380550bc217c44018fbe80ab01e425b862680a3021c1ff900500b6018405287c10f8a1ef43fd88130f9201440d8819b033a3efc2f881df04ba5232028c3ff200a016c02a805100c20ff42e283c50f3e066c0ce8fbf0be2077c313825d0d4a0a8aa59d4b30012021c6f680e1200e52d69c9900900be016c26f8e6b2016042422587d70f8602a2a59d3932012017c02d8e6b014a1f043ea94b1821e0b7c39e8fe2a95f016c03094ab001e06c4a56c7fb0f820292a55c05f00b639aca54c0a52947509c084539380be016c03083fd0822))) (q (ReplayFast.packedGroup 6 0x4284b0f906103d2412ca8287332bc9541639e95050389588e2f78f110e7a4294277873d214a018402e80f110df14bca4e886eac4313bc297561f8be20782b0ec41907f5586e71981c48bdf079c2f7908f0276586c18f45ef83ce009c6698cd503da07ec83090ab0bde0782b0dd61b01fe334c66a961f20c207a4b0e904aac3f587c855961b19a633542f7c5ef29b5587eb0d80ff19a633540fa81fb2096423cb0ec7212bc9586e0f380272c3a42ac0f7961aac3b334c66a94db01fa1ccc17a41cd83ce1f7442880f1004e13bc09083e90bc20734b0dc1e120c1586604380a4ac2f03cc09687d50211573606b95ccac2b035c22596138112029ab00c7270b3a570aaffc20f010552267e781412bfe3dd4b008f11291205fcacf8e02ac2315c4b07c4c90abd58360a0959f81ba0662a44cfcf2b3e033407580dd01c6428c7018d7f2912582e2258449214e137c84f559fabfa3f3a3efc12d0fbe567ab04c0cf2911581e0718198ac0b080418f5601ac023f3ab01c649093d58060a08126abff3f3c0a0815f02c635fcaff85e91e2157fe74390a702820104079812d02121f5c3e194ff2146035c22580a7010e380c02380dd2bfe123c850840129621edc84f81e70076107404155ffa146168c85455fd82820662afdc087019e02faafcc61d0cde1b52afbc7092bca4dc2afac7350e1157ce39694daa08b1e6482255f18e6e4002af7c4c90ab557b648e891b010552560229494abd7005400d8082abd3068c16655e78026006404155e585da1c221e2c7bf0789578e22680a6abc301dc03c82eb063d577e020812d0f6d57761dd83dca3d31c8c39083fa8ff7108c8f441b180c252a40d887fb0ffa1f043eb80a500120422aedc2ed0389576696a95d78d3617e2049c093012a197aae5c5072b9557562ea83dcaba7034c6f455d182fe51b23dbc0310f6d573e0188135081a1edaae6c449014d562633a9588ab9704f42f455c9806e038c04155c788f2121432f55c5884212f2424c3ff076a0f941e4884910a5570e34f8792ab830d2c1b688ca873f16741cf53018e2e0ddc1879301248556fe1b18be889231224248865eab7b09ec143865eab7703d4a5855b989de047a3d9c0f505be042a0ebc043080a178c3d9880703ad56de019813100821044a2741b383d206740d955b5898e14c427251b781da46daad9c09724ad32be32b95b298a7011c03382970565313e6278caf19c60b8c62955b384b2315412b55b18d4e326aad7c44901ae02a2ad6c16702da31f2ad5c2dd0266042aad0c12d2b3f03cc08e5337912a21ea694d59f1a2e101c6944cb7ab424cdc65b55a9801e06baa31c2e328c5569e06d95a5811e032aad1c039006e0962658c089014931562de85c328fd313e6588c5505b6313a658c2dd05be32c2ad0c1f503de32aaacfc40f0816343aacec19d261533ce2f18cf290731f5441c5599ab321ec2acdc7b50f621f041e2c7d3078956663e9810eab2f00c401a8c58ab2b1f5c08555858d4e5612ac3c4172b0d564e3f1811eaae316f42e19570ab2346c440a558f8b92325aac6c5bd0b8608240e2558b8b0613042a2558985621b62440c8810f65561e2df85c10a060feaac2c263102541ae38d837326aa0744835558388b6560620d83dcaaff32dc63082df19d155f620d80e708be12f2abdc5bd0b7e01b40358626aaf332bc2e48ce6a983039ca6055758286020c1059574aaef48541475575840e0952ab9c6230da555c610381c4aadf323c64382df189555b615486d4aad7083c18f556980fe01f4313556782b2055401654df8b122e8228ac0410a2a375a624c6430c960a4a28acc49188a01140218e2b1c0214542f885f50e7e1d0428594deaacb069c1665365a42a38ce33d8c2a8a2b010c70080451c5631246228e3303c2009c0d385130a2a0492719c0451c56020403e93651c66142c1fd802902494d960218e010402080c9b25563898e1334092451b8872126a289c5130a361c2228ac07f00fa1452ab0c20103c1557e386870b15755576164822d067d41462ff93ad0bed410e34082589e07414482183031e05556e07280ed08d955663978708aaaf038c237555581ba4e82aa9c6c90d7a197a92ec70724b918b632e822d045e18b2aa8c4c10a95553e08d8f52aa9b1c5c921554b8d22185436955498b7e1ca49d7554789ca119427155458e2a130436e537ba45a15a49bd488fa7761dd236ec567111d1b6e36e86430db5550e44f865eaa8304e4092553f87f250fca9a85270bfe4a5c101802703b94c360fa930caa7b162c08d8efcaa7704ec093553991aa2254354553780ee048a92ec561087e4972a9ac3f90e5214729a6c715269954ce9538760aa6319ec12b552f8c021aa2a96c56f0ee154ae8bf92cca92308841129490aa534b8c47392428f2f1e5c3b6481186ee490a151c1f901aa029415187bf1021549e2c385acaa4b490c31c8326aa47184434886d2aa43225c2e6551f8df2132c39f951d883e0f72a8dc3c3089d546643e88d70ec9545e0a49414aa2b1b9436f86e31a4e4ba418384f9061a14a43a155139a5e0ea2a88c4a70d51543e1ed88a2aa1b067c0ee53c58e0e53549e28344a3431a048d0550b886610f41ee5509871e3002a83c11b1e0154162ea84e4aa07070c33d8252aa03223445954ff828253f60758198a32f1a1c2c291970ee9) (q (ReplayFast.packedGroup 6 0x46ba3d4c68f0f5154a638b9528aa270d2ca89518f8cca463a07fc0d301fd42a62ca90a8a9bf1614a6f55098b2a5422373c6330dcd16ae2c985aaac971a64b25554d8d0e5532b1dc1312c75588609996208f6704cc3d9565381a602faadcc1312b71518e0f49462a63b19d498e47e5841e1f92a70c1f329c10c262c08308aca31634a1e5629841258a2995c3652655576e10395daabab107caea4caf8c8a32bab27c0fd252d548e3379522a91b033ca46546f81a651baa35c0d928d532ee3898cba919304b446448bd8e2622f245bc751116d58e606d9638aa1b07f4a864515807e1452a64c7252991593633e932a8c1f191c3075219833e4862a94c3832a5248aab25c72520a146162db918524e1027e081809f02b959261a5829d2a25591e1a8829d26924e4aaddc2c72b754bd621892f502a60d12b22d3bb2a99544e1b695132b81590e1549430ac834b8c46c8762a4cb1c7c932563fa3620c9a1b1c3630ed958f6314863129094bfe10592feac7713bc07b8120ac73023c35180caac6f1a8c9d05635808204c43da5633810201ec3518695056558c620a962f8e4217da061c18d018558b6324849aac571a8c24c56298baa0712b13c1370f69212e33a86d6800f00d442587b5000e0f22b12c0df2741588e329865d093d588616f810e8363190c329825280bf017c02d81b0ac3f007c1ee560b8faa52928dbc20d236d57c604f809d0cbd577e07584bcab770b14016559181d605f2aa4c695085e19cc32f54e7ab220b9aa71c66d085215a422752658f3249929ebc75927ad533616282c724ed53168c591fb295b055c0a99256a93b19cc217928b291356f4a3ac0df013546e692886aca31f0a7435542958df21d0a146c2950ca60a32139c68904e5229e2db8685114d42ae473928ea15354243fa88e7237142862ca90a0a14b06ec0d550a391aa225c2e850a1a87a54243f988e4a13f08940504cf5842e33d2847c7e70fa11f7e07987de8a0304b428050618a2e04927bac24d2c3d3c46a56810a90a7527442941d5819609740ea47c5abae0fea081c1030f893a1e2258cd5810e3352701c679231d01767e7805d1aff01f403c819899ab033c0534cd3833a074a3edc035080e485a281c3b507fe0f2212dc417010503fe22594e280bb0174078801b002a3a1c12d90ab0fb603fc85284110a06334c7e7813919aa428c0758083082a58948504cd58a063f3c09c8cd304b642ac07f90a508221f6c743805d01e2006c00a87b70212011401f8003000e1f5c8508e030f86213406e80830826427cae696290791334e066850300360054669808302723f3a669c07f019a06647e7450384b642ac07f90a508221f6c743805d01e23c4402087b719a613b427790a90a064282669c41110dd140e23d848f2146034c70140ff9f9e1f6c12d90ab1d0e017400d8015028221cc851840f01fe3c4402085032142334c04180cd01e2577a669c0f1083a427cb15840f00ba03c43db452f81125732281c0ff1e22010412d90ab10e6428c20781410fb63a1c018805d003600540148cd319aa105cae480831afe033406e94cd242e380c3e487d7010e52947ba81030202140c854818d017d140e20b85032a9103fe0148cd319aa03fc07e852f2142105cb11452f84b642ac43990a3081e05043ed8e8700ba03c400d8015008a14bc84f841d28ea020a297c04501f63dd4207803100ba14bc6bf808901ae33b4ae6452f81f63dd429795ba8fb73a1c096813502663c4485287db211d21ce21094888fb7334c66a873529b517b622494c52b9914be223962684b73a1c00d825b0a5e04d42f6452f84b6006c29785eda14a17bcaf8452f8bda427c20f825b20c23a1c02e80f1005214bcae790a308be55f430e83dc8a5f3a1c07881090fb621cc12d805b0a5d17b674380f102121f6c439825b081214be29785ed214e05b47e745ed99a633542d085a7215a42a4851872b29b611ec78884ef2141096e7438cd319aa096c096813529ce3c4212dcd7f1d0e03c400d80150212096c066805b01ae033c7e790a31c06108ca448083214a04e4b168f110fb621ccb10425b9afe03c474381090fae1f0c830805d0042006c00a80270052334c66a87b707fa096cae784032146428493d85ed0e1204046588f748bdb334c66a86fb0bda0fec289850f08fe3c448548e03010e031212dce871afe096c83080f100ba1edc1fe90a52c5e427cb0584df214652240be562f87fa101c85194891f9d096e83080f102121f5c3e18cd319aa029c0068089010e3dd470180fb02060404788825b29ca429212dc0f100ba0424ae7825b214658b623f90a08bdf10940e6425b880617ba128c2510c96096ab15d4b101ae58a62238d7f2c4f05b485354e7a9ce4292830c02720c1589602287b6ac3f08e432f5061808a010c850961f20c1588e285954988fa0feaa44c14101d657aaa3ac0cd0f6d412e010801b002a009ca3a45f58e661c222f7c4ef0fa221441f241cd8282572202ec05d29f6009c02e908f03e6412c0f6906103ce07140f0805d211e07ec30990aa80bb079c02e831f027e3f3a02ec1e7004e588c85581ef20c207840fa904b00360054010927b00ba03c46698cd5059e0b1caf295491d0e17d408590a10fa20734a4490a4839b17bc788806100ba0732b11c01b002a009c010927b03ce334c66a8e872c46) (ReplayFast.packedGroup 6 0x5e4634a8498af1f129c33386acaf1b1a1c354566b87b659aa9a0d3412529506e34a941aabdf15c4af7578b8b0a159ca0b543ba876152abc4c19f2c515e1e1ee84e6af0b107427351d39536046c5fc43638cfe0d8a43bc877233a474abc1c21f0d2e0aa41475781a5c6239c41a887d0982163c3be86370a955dfe32e8290aefb16148e14751857e0e0c3a8577b843e0a42bbcc2310482197a30bc6910bf50fc630b87290d220fc42fb4cf58d1e33d298ed43f14f516ee250931c858316ec16087b8886b02bc21a846eaa63088ca985777ac7a4eeabbac6952d995a462cd84392d225c72bb9c0fd02515dc633a86d4aedf0c9c96b8766ac8b1a1cb22576d844258a2b41d6830bfd5dae332875ea79716d49e593ccaed300ec01b8470a63b028c22841b1840e06c498e483183a220c46938304a823234c46688bf25225042bb3d4db0251540e10f9502a92f1ca41fc9535292e149abb2c20303c55d8e462934da3524d32a42c3870d1e085ca42576186ca1dc2bafc5810ef15d7645f88790a855d6e34f878eaeb346440b19174aeaf194c12b57558cde30aaba9c159087e1582ba8c67504ad5d3e1c39722ae9b15d4b355641869e5902ba5c2b9279653caba4c17702fa02440ae574782b6462aba2c1a30e115d0e1b891988aef15dcadf57418e4e1c22177c2ef0e115cfe2ac81690ac15cf626785990ac15cee32e855eae73056c8ba573780720be2b9ac59b2b855cce1fc87290d364142b98c37b2e4546163459184ae5f0d1cb96c6fb0f255cae46b92b4ae531844a1f572783a249bab92c69509621b5a379c74d0de51d46b1e965a8ddf1d448cd86eeae471a3c921572190625c82379c6e70de622fc971972191c25492373c63d0dcd5906b2088caa5431a5c95056578d2e595a0bcc0b502f15b36a4e928089a3148428f86ff0e06134c268804d2d995c7e1af8572a91f01eca4751ed8eaa1a848f6571d8b36130ab8dd1191c4206347985719866e197a377c6ef0ff1545e1b79516ae2f0d84b8656cdad9a197ab8ac67309625ac2b89c2c306ae20dab88c4b1085e11b2b87c6d108d95c36154970b843e4a52b84c4b1085e462208ec0f3025a04729bed37d023d206e40d883cae0f5a0c8284837872620dab82c2992df15c0e34c85f6ad130a74b4457018942125ab7fc89511115bf614e86890d595bee01d80390bbd5be61ba83aeadef0dd41d556f581ba026a292c29d0d121492b79c43308dd550e3ab815b0452550ab78c15b04524e72b77c85f089d5bb640c88d8add71a5c1ce51b585321b5a315c34d0e960dac15f871d0c5646d43b0518fa31e1954384518f858a463ab74d52f0e895b9eadd87088ddf18f43778326adcb1a0405a947d075206b414c8254adc700dc0ba56e1953a0dd45be539d85864e72b6fc40f0f695b76351849aadb71bec3a242e7861e0b9ab6cc04b009a17fab6bc65d04a95b5614e83acada7087c1ca56d188521142b67c15b2cc90476a2f811c900f03d408547a3900e1e8a979d2f328294ce6014802b26715b36115822700595b2e21f843d2b7600b4b64c1b905e5229e45388b0ad8f0d8405a94cb25295b161b59308ad87133c38456c18d4610e432f532b8cfa4caab5fc3a71ffd5af63518494a46f09bc91b85e6a7f3203c44a826f0d56071c9fc56bb8c02501ab33c2c52ccd5ae634c87250bf1599e1109666ad6f192432e8258ad6b52ac98456b3807200dc12856b1885e11bab57c02902b95ab6081815ca3d719cc8f556ab86e60eb2b54cfdb1ebe060c77556a783720962b52cdbf031a38f2b51cdef031a3bcab50cdeb1dde06347fe569f95560a74524569d9bee3bec0c69034ad373fbc776818d1bd139de71e8e77031a36fab4ccd731a7606346a6569790720d4a9e4c35527915a561c9969384520d0a316c62d24ba0d12b48c6f90ac1119e5548a6f03a2292222cc45908ce197aa04c39328115a3e3918520ad1b0d6417a568b8c86194423456898d121aaab43c6132d0b1c842fc5683809a0fdc01656818c0630b2432c865116159fe351828eacfb482c94b8526acf7292c1b98a70acf359e41b98375149159e6537837915994aa61be8595255159de1bb954caceb0df42c9877887db4d34260858f07da237ab39c6750db159c610b82bf26a70744182826f101e208261ec6910dae4d4c61e528384424a0ab37c13b024959b611491728dd71c5c8bf91b1248618e48de432ba3b623348d8917f0e1619a49da832b0dd618e4921525f8cd21c2c2e6518f8e0e0b1c92f85608abb1a248c744d789aa559c2ad855d09ae10fc01644d589aa10f42ac566b886602d42eb4b87885215a45c393ccacd300b4026964aaccf06e40d556658586462ab31d19b065d598633a965f8446094ab2ec34d042e476c96b91bcacb70d343b088cd23620dc438b91bd0c724eeab2cc697043e0aa433a828f242a094ab1fc8cd0c7258fab2bc21f0cea197a8e9c59302924a3c3bc86390c6e1ba48e952c5853a4b12a3fc68d0c06463a942c67508724a12821c681208651fc12b4753885215a43a953bba776490aa1ad4f325ae50d2b2ac60326a95416107950488af039c22b54138eb2504a924c5b7249146163a69184813f196404f56458cca5912437c13510dd075e0f781d698a701ac629447d8b7e11f2a8fc4db2a3d4e3e3ac938ea72301349c851af8852))))) (q (q (q (ReplayFast.packedGroup 6 0x525a13ac57b02f909b613a863904d92286450926ea43f1a3c90f58338ad24ad29ccc38127314fee06593a127f560c6264857116a95e0634f849e865f163c260978128760cbc46f86390ef9496e938925b19755dbe15c870d2edd60be38a85950ef95b9e3ab8655087e5b9a8c7c757099e1664393918f2e7960b6389877ca4c71be42aa878c8edf0d943b748318e3620c2416c5b50cd2498c8ed432d905a0cb2b68c5d1109e234c8ed565b8cda15a4b6854838e16596a90fd21f305a1b94a41582da4861b7c90f582b87065532c14c6650ec120d64728835057e1c5ca92582785725492c12c87d11ca21fc9719802845b0b241168346b0470f542735821a52245fc2a385450c6e1ba43be581f8e26223ac0ec3752851591e1b99646a4eb19a493a56c38eae5b0abbbc6f10dd21b8c1a6963f86e258f4bbb963f0ec1606e25386672df9481e90383acaf6b10bcbda5203a406078a8e8c22306aa4742c0cc04310095e961b097a4b02f402cc0ad0390f0e40d2c09c69120a1604634685e4ac8719d4b21580db01a16bac07d0b90b92413ac06d2cf2799602e1a6837127754f0e94893c2b013051c9e9580787e61252b9dc15b2e764e720cac149032960161bb88aeb0070dc4a3858018d1e0dec94754338b1a50cabffd21d251d51c694787790c7251c2bfec7170ef9517e079812d28bd5fee3fe882886570dc419557f58d0e4a3abf4d40b25d5494692892b4afcf164491657e58c065e9abecd28923b55ab61fa9050aa7f166c2b053f38e2e1d429f1c34d1a61158621c8560a31b235c8c6539f8d3654fa361c6c30cbd495e96f85e4a36b12848da4bc38b1a2f0a2aec8d5112a15728d6c07f00fa189c3a348818d261c7c2ec460d910218325e1c37d27c52f0625391ac976f15d48c84baf892a2e6620b83fa96ab10e42cd855894f71c8c3a249a9934e26a453d917117821c34bf44a7b94f62e648b88bc10ad62d5496d4ba5899210e42af4b5591ae1eac5aa8baf161f15c426484e30a5216b42c08aca94f75ab4bf2939f07b62edc4d48b55175e236c4d383d12ace05540ac9257088a15c426487572fb22c3ca7b92c709fe1c2453d91db06924fca53dcba514f623348bf92a90e3e2f0abecc3db176e2d545d784450b020d448ed88d70f5616c425093dca73f2d545d7857109924e7ab56cb552e9a2ebaafcd2a725b54b9e1e8974c977f120432f48cf8cda159437486df119e470a5aad2e717862d545cc856514f6161c1be947b0b5e129c5df94452fbe2f02a22c565248e51143bc887d0dd25df2a3dc885110649848bf977d0dd21de2973cb551732159453d858725ce1e543cc8bc1177e5f9c25387a6a5cf51ec5df95f916aa2e64253856514f6161c2d78885254e5f9c97355f996aa2e64a3d8bbf094e159453d85870cfe2f043d397e6a8f71c7c5aa8b99134e26a434985d9176e51ec5e0867116aa2e644d489a70e3e1a4c2ec8bb728f64b9e8ca8bc08bb319bc30e95f92702176436992e70e8151ee53d85870e164904bfa53178cea4c5a9c4d5f12d592d565aa85672fc92d56bec947b14f615ec2c38b5506ea1e545e0938911ae1eaca93852909c6131c2668ba50252046c7a987871e6d5f66a3d8a7b0af6161c5e1837d085e2d541cc943d2016237c47292a70f564e242d78bc1094219f4bec964ca8f715ec53d858722ca51ec5e1837d073244c2a3dc57b0b3a51eabfcd4270a0151ee53d8ba528f63d5c08d8b54a4a34944b7e547b9c3a40e29d4c88b24b251ec947887d0dbe18a49d457f7812e05729c4c57b279a4e245db55ff884657fabfac39f174922463b98890afe71e54bee57f18f2a4acabf7c5892fdb1c5495b57e7934e26a49c993cd2fcd5fae38f95c2afd31c2cbf3cb0f29222edabf2d17117815f8e338879b0ed55f862b393ccafbf1e6cbeec671232906a60d482ccafb7106ca7457d982d611babebc1410106105c210849690231c5c40857d5898e14c429057d386ee16142b28547235222babe8cc150ef106960ff81a504ee0772aced43f169d52fe38f8792900b07a4ace47e18fc22014a5f40bd810e02f2be7c12702461c8ca6d57cd883a00ec02380df25fd5f2e1658346af9304d407a81068a13142424b57c7896211a23ddc74f266a13043dd47eb8f421fac0a752f58d02088c1ad88b9016a0f6c0dd92f508e15f161ce9448af87164492057c186ae1bb295cc4b10d2a4ae29f0c22927c15cae43e972aaf6f1804998d25f26624f32a48c36127d65edca1583d529215efe07987b6af730d34bdc57bd885222928c9c67123255eee260862aaf73466c95391bd0c621d8243bc38910ed06c615781b0a5431d6495056c18eae5b028f5c75723d5030e06980c2aa8b1614aa257118ce65c423f2c0470fc9576e0d195daa9b3010ca6c41d583de0752bdbc67b06c24fac0e1825928560f5405695ba88a310a42b2845090630afc4189356ae071c94b8157b589621252bd9c22707295ec60d281e4af5f0e0419757ad86fe291a33bc6772df5598e1099662af5722142d457a9a5ae4d5abd3c6850d515e9605a8250a4171d5439387090a4e482c09e97a3a9b6048aa49c0f329255e869f58c12af3f085c19353b3869a4ecc3b1579d8a023acabcdcd272e415e66998875eaf2f0aa4425579584420772bc9c3b907b950ee8cd9261287555b633a86972ad9) (q (ReplayFast.packedGroup 6 0x1704036804d144a0f746928cc10f393496c458d3699e71bdc3828a1930c2107437e85bf0a624e4426f8cf322e200ec65c987f1a6e333c6998d250bc62894c348c2cb0c333ccc3f938499e7081c39d91712ae20bc40d68a19078632e4c3f864d0c8a16fc3ce831d19e661848518a35185a2e44c35841b0dae0aa457a81d106e6619e1ce8cc2a14719a438590a327996186381856309c533ce2de820722e255c41788a19197261fc2df8a1b1846309cc359867082633cc67b5319881610446884cb98b7e170cab04a198e066184c43987f0c8a286432686d5047a1b4c076820b0dee4c642de987b028632e49835887b10e61eaa62c96f069a5312c43ca1930fe1934322873b310e108436958878286621c50c987f0c9a19142df85c30b821cec36986d50eda082c07681e12bd6579c3bb802d04b62894c45cccf0bc63492c43d87f1a6e61ce39d987ab0d7191432b95a30c9a020c158884b30e6094ac2dc995144a07444a34cf399e632fa50cd17130fe28643ce8d36943316f450c91712ae20bc42df91cb007261fc37b87030e0a1bf43ce84e70af615c4ada935d272261ac6128c2f17de3074604870b30b561ae2df968119f6333c692834d0bc62894c2f89a8ad0316f42df9680943328643ce857d0e061cec2704cb99a6e34642e48cb894332864c3f9385028661aa8b6d58f19492866c3f86f70c9a195c2de86450b7e34dc68c8cb919be172450c8c2518461a9c14e93851a5a2bbc0a1931922da47d466782910bc611fc692585f8cae1c14c2f587fb10e195c32685bf0b86083c0f0988b30fe1b3c14880e1239a1ce4653587fb1161ce4653947930fd622e39c984f239a329ac44c26119bd621e1ce8739041e622418f988b310e623656783751495622e39c839d1a11622609f8ca6b10f1ce432b8969298e3422c42cc350896343ac41c34b17912c561a8834d16296206aa383dcb0ff193432286d70e721b62c3ec17109cd531632686550e0a191458a8971298961ee38184e4b0f303ac36c587785e2095ac3ac20303bd61ce01c86570c8a095c0df80e7010561c622f83dcb0df1c0c273450b8b7e170428583fa995732ac2e48cc6b0db19b42b58764b0d74bac6535869913e3062c33c5bd1436286432686550e0a19141a694c51779619623780e525fd618e3bb98618e7613929a4d34923b5617ea568344ab1f563c643585d8aca307ab40d681184d61562de85bf30a9616e2c19240b0b3159c2b58bde9833159c60c5857884a11ca44fc5c30b82227ac2acb3f0c062d12bccd7990b95614e06d8082b0a3080c434584f8b7a16fcc26c07b00f2189a44fd567113d612e2c18c12b0931c1417b58478d4e337ac22cc91191e0e9c64555b1994a56c4645583d8e0660ce20e84e2af571d0c2128d38ab6703ecad95781884a189ab80c581170d5a0e32586530da958b61bd829d2165580e321962caa5719ec30985daa6eb14c439f4bc1869a1d925a0c6230c4a020a2b6c6432c050196032804d008e15b44dc9265133b2f04033804d008e01b4b80456d8ada26d4032852926ea2674b4189992f02162402680491eb245345a084f11342470c2b29291110654aabc0c06500ce0134023806d0f365c0625e8496ad074dd44ce856d136a0194026804b008e4acc3cd872d0e6e26c443585fd0d0e5fbc4d289a911c6180c33188952e021aa29bac065009a01249ba552b809a011cb8085a88adb019402680490ada2684a9584cf0e46149aa95c56d13425a0c4dc80650a52267438a8589088a10e4a95568380ca0134023888ca5831c9c267983c911b10e4bc0456d80ca0134023856d133222342c289b917831a7c217849e911b15b44cc856700ca01340238529092e10bc250849f0b521a7c34d8883258226e22b6c065009a011c24b80650a52128421985830b0a26744dc8727098e60f2219c567138e5eaa032c5290b0245c44da84331342159c2b68999119e019434f8bc1137101962949171136a10cc4d0856d1332159c2c0804d0096006c00c8065003a011c92389c7110a16a425084a7093226c444688cd252248b44ce859d0a0a5a0c4dc93b1a59a26a2446c6490cda159c9e68765111a26924e3d261254e470c37198328adb159c2c0804d008e10bc66089b10cca15b424c84a10b522224442889524c24a9c3af86e3138e61122b6c42f0ace1604321869f0d3612044dc89a9259a237c95393cd134a0f6c9d84433a2e226d42c085290b2e10e42cd899d13721c54a95856d198226c433292b70d0e238c46f8895308a190c34d848108d226a41ed89a50c0610cac22ccc113620134025804709321284354860110d617ecc2289a4aa57019c026804b008e01b44cc856b1782126425084bd0b5241a444192c1aa5626a25e0c6830d2a1dd45e089b099831a540268047085e4b02446c61d1982176a219c6690e16223495385cb279a0f0c2b1856708d210cc4d058458c0626a2392c6990e4a5b62c21c6950c9211dc36958418d2a10e43ab86d728ea1262903c29d240e5bf2c1fc6152c5d60ee38b8377267d60e6c1c9739307560f6024804d0a4d60eec189839307616242c68a8eacfb1becb3e583b955a162cb9c8c08b07360c45e3858d14f94edeb43867b0c264edac1bc571232160d61c49439233a086212dc04d04b548e691c9232aed319743259768a92f056c8bd526f899e) (ReplayFast.packedGroup 6 0x623414b8b3f12be1db425d870506ea227c48d8a5f068e0c3cad98c6b060632f259fc64d0cae011c025829695df193432b85bf239631541474a198eda0dcc3b5495f8eda1dac1b9895f311a1daa506c5310e89257e8b8876b06d2193432b85bf15de472c14782a90f3a32da44fc37506d62a023b6c95f22e2227c3b68a19159d257e44f876d19962b3a44fc5bf171616f45c2876b0976257c5068c6d0c062e3c44f879b1721227e25d876b141a31b437b87450a5216f45c285bf0c9a0da432b876d159e0a3c8e58b3f0692476c46b87ab0c8a2e2c3018b8f0dae128444f85b298db33a41d28cdc941b1dac1b4864d0cae3064147876d159d257e3b583690b7e170c4af81e5141a2b3a4afc4bb0ed60da437b864d0cae0a3c60c87408edb1dac1bc8a708ed71914639876d194e33ec4af816f0ed5257e2de895f170a2e443b68ce318e6333c30091db11aa225c92f81ad19f6329c32b864529411db6639895f1326265432283490eda31b45c84ce392be33942de895f170a0a64bec4c738b7e257c5c585bd170a338c3008cef069245c45c8866923b6235444a8d0905321b346398b8e9a13195c32285bd12be2e148b88b9119c61804677834923b6235444b925f035a095438586690b960f0c381987c99df338c4af8cef19ca18042df8b8b0b7a2e143859331035a2cfc14c86cd171e1a149294cef92be19142b18771113e2e42671c5bf12be2e2c2de8b8519c6180c5c7879b1722342444f895f13262654c2f895f172216f45c286690e161d7c46c87ad11ae1eac37b84bb0b7e2e2c3a285290c062e3c5ad834d19dd34264af85bf171616f45c28ce30c062e3c3cd8b910dee12ec3a285290692476c46b88d90f561eb444f8cee99e711fc9c5489f9326265444f4cef8c9a19142d991b50759338e4af8ce319cb45c45c84ce392be16f45c28ce30692476c46a889724be06b42de8b8509761c14abf92251609338e4af8993132a33dc636c34d30be2d6a44fc5630ace227c5be4b3f8cae1914129495f98da2cfc4af8ccb855232de25d8c778dee16f42df97ab0e812b062df85c303fe078250cc2a90f39257e4af8b3f22e228642de879d158208f4577c4bb30912b0614c834905522bbc57a8ac1061e4d2259fcc6d167e332c63b8398967f12ec65b8ce30c9a31b48b8895f06921bdc32a85bd0c8a18046678ce50e8a14a43ce86d709420d5c59f91db11ae1eac2d985630ace550c59b4ce592be31b465b8cef0c0212ec37b864d0cae19142df985516921d1436b842119ca330a677c4bb0e0a0bdc32b864d0b7e33968e5932299c7257c8b88cb706c22d2a667c4bb0dee1d0265bcc77196d332e3268657051e30646824cc98292161c2b392269987195c2de86450b8209540b880b507ba61ba65fc83f075532de18784bb07323392636cc6d18ef0d6c4af4c6d9432257c25d839719ca0c3c1b08ac0983316fc2e18b45840607824afcc6d19de12ec6718c1907322d144af985e968b12ec5a28ce3183225bcc2f4c198092012c60c4c6d897616f46368c771156313c4b84c7798da45c463b8a3316960d2cc2f8bc898ef0d44a624c738d0a1aaa634cc6918ee178c6394c6faf6e1b5a636c4bb168b1c1417a4a2399ca330c1808c6e943316fc2e1825d03ca288c1cb8cc303a228645a28cef069a308e8b88c2c968b16fc2e1825d03ca288c1cb8cc303a212ec672830f168a308c1b28c2c984716fc2e1825d03ca288c1cb8cc30b7a0744611965d1431288e382918b0b7e170c12e81e530ce09742df985b03a2288ca564c1998da0c0465f4a199352074456e4a0d999e622468446d580fe020418f44bba2e233cc50c8cb930fe1c0c38285bf0daa28d46168a0d0976306403f8081082632d4271816f23ad32d66648c98983328642de85c107ba15ec50c987f0daa28d45069869097700ec2de85c109be107425d83dc941b30bc3ce96811a6d12ee32686550c8a12ecc3286d68dab61fc3268645141a306436a873b0da51b5650c8a0d083a137cc30803b197261fc37b87050dfa16fc36a4c198b7a170450c8a0d083a0f7426f9861007632e4c3f86f70e0a1bf42df84bb0dab1e7469985312722227c6928c188977193432284bb25fe1cec36a4a0db0fe4e1450c85bd0b82283420983dd0af661a2506c79d196a32dc14c820b0da228346798a19061a1c0c2de85c119960c7c03f98809997560c382834905f128362de8cf314320c3432b86450b82332c1ee807f063e2834ac14ccb8b7e16f46118cf3061a195432b864508de158c9e688d90f5a332cac183491171560e2df85bd18462e2c32b934906d20dac4b489a899970c345a28351076132de2de8cf3143261fc32686570c8a170465b86d6996b32e4c3f8ccb196a560cc344cb7883632dc1ee586b81aa48a2c34c70309c5560e3ce9861197261fc6798a190c9a1c143228d210dae082cac1807f23ae05bc66455838076231c6644d218b7a1704ac14cc99912178c6524cb599e61e7450c987f0c9a195c2de86450b8232d4040820b07ba1b5c65bc45f04a932d6c3f879d30c2286401d87030b7a1704a7b8cb507ba32dc22d84e2996f193432286d7118e326265accf3196a00cc65c8cc9008661fc6918411196e2864382807f08360f5c18f8d1d30b20b3c69091d718b605c40b48c371902035cbe45861943232e4c3f85bd0b7e))) (q (ReplayFast.packedGroup 6 0x326402297c8878b00c420786570c8a30cc12b80d7078a1db44348c88992f195464b4c81808e00ec32a85bd0c8a170420e84df02860f74c29846e98eb011c01d8703083634840708c75040e020c0a184e298eb323c0fd847f1932101402285bd0b82106c1ee8441186a30cc6258a19026661ac64547e581821f946534c73986a106c4228c33191603542de85c107ba110439e8c4b191e04cc05487c10faa043c167958d2add316e1ee86550c8a03acaab47e5800a1f940a094fd0c8a137c63f865508de311607195fc8fcb00149c28c5b0fca311262dc6f70e8530e638185bd0b82514c1ee4c37825a524a060c0050b7a17040608c371932104c1ee84411872348461a847b194230cc6519609031a319428585a1193d30e62de85c108260f742df92d5016e193432a8c9b0936561c28b8c9f18ca30e423285a7194130e62208c3319aa1f04b0b8c4a986f001466e8005186e05b405a8c7e986f02dc62e8c5b1872034c2de85c1186e021c63983dd18fe107468f813502c63204a2394a498db1f0c0524c5d8c9a195438185bd0b82104c24d83dd2b0e514a61cc0b70c9a195438185bd0b7e170468e841325aa126c1ee95870a2e110463a8c5d2a8e140461c87d70f863352060c00518da030466e8cc699df04e4a7e4ce7825a5efa66ecd2101d61c0c0cc8cd98282138a667d1cd26220662422c5bd0b7e211265cc0eb23991ed62019626818316f42df85c11936106c61a83dd186611040178087019e029c3e087bd0f92030412e87b530a232241318c8b108b1b3c69c47b58faa211401f8ca5080a312c2808c651972323c09981fb0f6932e665c8ca5080a0f7c65a83e909d654ea663c65507be193405b8498996716f42e0841f0af60f72639c57b18e5325e8c48c7f8e0616f42e0983307b931ce32a85bd0c8a1704237983d07b931c6352862698db19541ef864d016e128424c4c598cd21c2c9a34c419a6e611c6964c358b7a170420d987098631c2c3349798983304e42f44b8f8e0616f42e0841f31012e2e20b850a905b2f745ce8149151100160028c5884cb011ca06425f8da2458a0d7c6550c8a5f1a007c7bf196100160028cdd19ce07dc0f98cd9143232ca002cb8f1a1e33746738133000a31c407981af186a097c08587d7001e1ff4636425f99ba339c16f82dd1966092467841af800a31c40798041171e343c66e8ce7026600c4618864d0b7a191406b800f02160b3c16f82dd1966286490a958d19b2331c68b8d290dae45c418086a724522e044098b8d0886099412f882c801f03cc0208d0f19ba339c09980310b7e17043e887d70fba485c1fe8d29080234341fd84eb02420c0460c8cc6800b2e3c6878cdd19ce04cc0188b8b19de1f5c0d78005188200fc3d891cf001e32cc16f95a90215003e5c78d0f035e00c45c58cdd19ce04cc0028c41007e1ec43df8cef0fae012438285c30b8200e400782cf05ea042c07880f5005a31fc0488c3518e63352007ccdd1432336401f8ce7026600c42de92152b1a331cac28d16800b2e3c68781af19de1f5c5c5804919ba339c09980310b7a325c66c8005196600e4ad98c7f01ea042c16782dd242a56346788cc71a2e09243b68c350f7e338a002ccef0fae2e3c68781af17163374673813300620b7c0858005001e4c2a64bc04919ba339c0998a1919660b7c3d9810b18fe03c466795b2835f33746738133019a036406980d719b2310461a8c97035e023c663827f019533be5c78d0f0ffa33bc636c0d901a631b466c8c41198e33ce0ff886984fe21a2677cb8f1a1e2e2c66e8ce7026600c437b9217008a3434677841708321d12677c031171e343c5c58cdd19ce04cc90b803f18820114686850b091e34442d28d1497170ff42068401171634425c7ccdd0e0a2e3c635c36105e92e3e64b8cdd19ce04cc5c781af1582331a5c7cc6b18fe03d466e8ce702662e3c08587d70f8633646778ce3186933be66c8cdd19ce05ac1d38cf099c7022406a80a4971f31ac63f8cdd19ce338c09980310dee1c0c38286fd0b7a0b7c16e8cb319e200e450c958d115648541248cd91a2e331c61a80d5008632c43e087b5292a2e3c6798d0c98d731ac64b4ce38b7a16fc0f381fb03ee345c66c86cf0846189a66ed8731a3131ae3818c6a999f01c40914ccb85064e82661c44b015132de0b684e698e762140b48d1298db343c06c80d719b230d464b816b047e33c4a318cb298d7058c27347f781ae1ec23b6c04303de1ec20d7c0e9035e0c0459f8c70835f1db4659819d03da1fdc18c97fb035d2bbe0a087448edb1db412e81ed0086081411f8c55186a0b3c18c88291a3200bc07482b30d9a1b446878d2901ae485a402c00b01491db61868a1915de0c046388c5919660b7c099959700861db468c88050b7a16fc1fe8b8f12be345a5c7c3fd263210145c5c50b1a192cfe09c819895df316409981ed1966067416f81d31002209418c410781e6041a3fbc2cf18aa32cc16f8c588edb2bbc659819d167e33643fb8c9710021db4638813925d51fde3fb8aef19660674a708c5895df2bbc66c8b3f81aa0e9c64b8c3502d633c2577c30d14331c1411e82f518a9257e10686cd0c4d1db60f6830103a51dae1bb8ac28977257c3b58369097616fc2e18a19311a2bbc3b681e11582020403c807d0332330cc22476d8ed60da432686571432) (q (ReplayFast.packedGroup 6 0x252461f803b140e00ecada89ef24c24cd44e8857b24c24cd44e88037007613a42358529094216c24a4c5b500761c2c9e691db0ac6159c1a484e7097e1c1c26487f92e6e0adc4ab490d8a8a00ecada890d120b16242c6890492371c2c96d490db00a1512417c5890b0a276a33fc03b2b6a23348bf85450cfe25ec41797ef131119fe46691b122fe151438b890d070660ac15f952524860d24314882f0cfe520c514490d8a8a1c5c01d95b5119a45fc41783770ef24914c1c89e90b1e280a1f6c4290ad20fb2484c039007619bc2ef456f899200ec2b74579806e00ec2bc867d085e11c2480c5b5264d15162a28015807656d44fb891b002a01c4092806f033231f42cf953d132523ee4178a108adf15bc27348f58f5e4cd23ddc6610cd21994b7d8a108a8b32442c08c7d1292242401d95b5120a01c403781990a8a245c33b8795121a203495985b511ea23ec48082bf0e3a1eec387836311e115164a480390076159c2a293cd27d224322a2c567098225244669291245a151448081470af65b8a648c949007656d44828c7d1212130438f803924ca4daca1688f512261e5447d89170ace160c1a6862b0cca1c2c3b2890d119a380c948922d120132263328764990f129c21947538cda1d4a640c18702fe3bf263fcdf90306372a4ebcfab05c63f824cfc6f909cd252638f8949285a166c038806f1292066401b899f06b605f24cfc949133e1c7ca16858124d21e543cc8393007656d403780750ac64fd4184857b0e0e12f4272852900e201bc0cc89d713a2263c2538375200d275e038806f0332275c63f837512f9275e2d68887110a4ba44e392bb12ed267e01d95b50e3e252493487950f3227bc4f4971312aa4e4c46c87ad303a25ea4a4c03b2b6a01c4037819912921e643ca8c81133626cc4d6858b0cca275c01b8015002600ec0ae899f20f2159c3b288cd11ae4a443d593350b5e265c250857b08d532064a4807100de066401d95b5002a004c63e815d06de31fc0a485871ec61e1c7b44c7f802a01c409289db12fa046ca9e87871de131f601d89d698eb3d8ca2b8ef0929300ec38f86a10eaa4dac3c7836913ae01c40378199002a00ecada812518ea25244cd950712e531d6038806f0332005409289db2a0e25f24a4c03b2b6a0054009815d18fa052400a801302ba1604038806f033231fc63a887f25c650549a5836106924c244a44c7d829201c4037819918fa4be263fc03726b131d62a28547098210a44dd4c738d020952633c72728ed316e4c08677131d02f604380cf296e02f24fec9df0b1e27f261fc3670cff087c33f95a29873012c023865d0ca20a5a560c4132f251ecea7094990f651f6e90d942f03b9149e1be836f15b9099606987da83670b7c7584057800a0f0c381852700ae32dc63240578a4e00141e1870300ae059c27340578a4e015c00283c30e061c1408282651872312c61f80f301a6034464d8c8b047e21145608c8722da32245c7817119220b8c0859499036530e63818527000a0f0c65b4265806e170c2e082648a4f317462d80d70a4e326c0a080d525d6336a293c0cd2bfa149a5fec1411871278e00283c30b9232acabc830118cd149e62d80d5019e30fc645848308fe21146798cb5194a32640238c650842033400283c30dee1c0c2de85bf1946149c2798bfd13c6563c97f8a1898bb00141e1987a98b730cc62d800507861c0c0a084e498b730cc61cc0cd03310cbe38b82bf065d21162118844986b0ed41f24b8f800a0f0cc37495fa84e584a3f2c405242d183632b8645195a61dcab8446581be332a060c20f257d00269e98398800b002406080052c1a61a2002c009000a137c0608c39078b01fcacf40c18012001432686550182348462e8498818303043818cd8818303040cc41d580d20662060c5bd0b8201ec62d40098fca03040028703187e075420f83c50e7200246908c7309c50f162de85bf12bd002600287e5018230fc6258c8f0266326c01885bd0b82075420f83dd0882322c06c81f70e6e327c5c7840d18660f14643958d059e119464480430f621efc3e980a70012042a232cc8f1916614414583a519250f1632b8645035a09520eac3c5190e11943068cf3191206742df847f196a329464c840501c230d469086550e061c1427197cd2ade0bdc2418ca30ab205d459880970b060752306cc350c1921a61b889a888cb329464d840f1896119461980d710d231d40998135191e5f3464f4c75878a321c6798c89033a010c65281f5006600ec3d887d318ea529463e4c7599e6322406f8047012e56cc63294d90606332c649486988ca18361e2850b8cae191412a4465989611940998135191e1cec64f4465808e17042e1803b011e00b40788c4b193632941e28c8703ea119406c8c8b19e632240ce8f111896321c17182431921119665283c5190e07d464d840f08ca011c2e085c30076023c01680f10f6e312a232c7030b7a1704022804119323194209850b31010f1665280470caa191463a83c5191e07ec2328c4b143231fc018813308de036c4348c9f083a326c64580d92b623294207803b0b7e14c429c92d5010632640fe8045196a1832434c6f70a521d12232c3c50dee137c3a243c5994a31d464d840f0b7a17041039571059e0bc462580311902327c09a8c97078a119411f83dd1916104cad680d903f2) (ReplayFast.packedGroup 6 0x4c04192ff297501be337861d0bb5018e0098049263d00ee009857b05ea53ec38392c6807300d4224840700c50056321865304b1004e00a877709ee01bc03982b30072004a00ac5df002900e61b096b2806f15749c940178cba11b2009c0130bbe005c51784f7007601bc03982b30bbe13dc4a2887514664e4c46691b12b8226dc01b80390a35004e27b8013007621d44a088ed00ea4e4c46c87ad303a248a009c013053a01d228dc35b04a101d60098299002e00dc01c851b04a201d401d801710ea28a438684f7127a00dc01c94352c821984336856304aa5da44e5451b802e13dc3a8893c80eb0d6c4d6407183163baa009c07510ea13dc4a0891706f2004c03780cb002e01cc159803b00e200e40cc8e651fa2379c8ee8fa9031a0b7c77588bb1f9901d601d8075272623643d6835109ee01bc0398017056601c401c81991cca3ea416f83b080eb00ec1a8870d002e13dc49e851b00ea1d461bc89128a37005c01d830f131101d61d49349107e57e43a8403b8bbe25bc34f803b11e2004c27b806f0196005c4b2891f053a01cc159807100ea06647ef91dd0f0e161c2c5895712aa146c5db84bc807713dc48f88f106f201bc00b8965053a01cc159807103323f4200bc5df002e1ddc4b740178076228c2ef84f700e201bc00b807300ea077418f9069111e1ddc4c99041260d1dde43a8776911f13dc43a85df128a1dde3cc86750eed06ce0d990d305c63a9243ac4f700de01cc1b396b323260aca420c29d2135177e27b806f00e6242415988751082242427b806f007201cc2ef82b31256413a2efc5df121228a414e888e9083177c4848a29111e0a7449585df121228a444784f700de00e401d807305660dec74b889d12d60b8c16f83a9120a210450a88950cc6603c2b7489d89ee01bc03989090566223c2ef8a292c5a1dcc44e8396925f112c85a492b92121dcc3ce492785725212484c9090bbe464cb59867505321ddcad186cd0da2249c11189b2924f464c447868f0bbe13dc00b803900e60e1c493896b05f607744c7830d20d21c5cb388a1e924f223c10b83870d1e177c15c834b2b82521441987110e26203c61e8a1e9213223c34785df06920d9c48482172a52263a484c5df20fd223e27b85df22e2250243ac3672d6506ce16d81b2905f0d343b4c38713bd177e27b882f0bbe23348bf876912560e344bb47698af61da22efc82f0ed2158c2ef976b279a1c342bd803b13864fac4a8482f8bbe1a1c3b48563105e5fbc27b803b2b6a24bc1c6897a905f129c33288e311be225495386ad0eca0a641a496b28ed31da401d84e90a52177cada84e7099220bc43a97ed190e276a43ac8e50f5653b23b4c5df0cca00ec3b495b509ce26ec38384c92fde26fc46f95450ace4a9c386876512a20d24b9b4769807600dc2ebc42f0bad1d2638a89a68bbf13dc3a4893d0d1e177c01d95b513d20fb463e8a028e9300e43a488750e9200ec9f586750bbe19b427b888f0ed2249c4d1868f06f61c2c9dd871712e51da62ef866d09ee4d3c1b0803b27d613dcad187690426487c49a488f8eb600e401d83492e6e0bec38398628e93177c3368749111e24249f1867512620d24ad1822306a22532498c909111e177c3368761119a27444cd49098e161c344ad488f8e92177c33684f7123e1c34484893506a2476c9a388cd127245fc8d885bf111e609c49392852f1624c2447c4f700761c54ada892e8e930dc433a84f706f61d2449347bb8e2a162444745df89ee177c3dd867513ee24ac4a8837b1212270c33484f712561a3c01b8039286a265c111825506a20a64980897693ef00dc01d971093df1a44c1f47bb8bbe00e401d89cb12ca380c3408a110cd227bc3dd87152b6a27a24f7c4f706f624f23ddc70d09ee24f43479435277626b41a482232b45177e27b803900761eec33a85df13de24ac4e1837b0e1619a44fb834906aa34c44cb49f7a6be1da41a6899693df00e401d86750eb600dc1b096b32d6e5c3c3bb49df842e487a3ddc4f700de01cc4e582b30072380c508870b0f7613dc49e803704a247441a492a51359256e484895a934f16243ba499ba2fe13dc9a792710d1e5cc438a899b042e0d3496c499b934e4b744cd49d18cea1d224c1c1d13075260615b890092fb4adc486d21d2ed51d465088751139523ee8d8917f0b1a0e24a38476980725acc17d8299061a4d223a8c039007619e42ef46778e2e0d343a8457989425e322b7c6870d5515163b4879c89ef1514038806f007601cc03a84f72b6a25f447d86770ade277c98789fd0af2270c2608545121a470a4bec03b2b6a151401c898118b625ec2ee8e03114618044bb89890f761a1cbf788e3112a544247dc4f711f600e401d897d27d228524bec54500e201bc01d807300ea1994482967711be4a9c9c9895b113a268c5e0856309ce13244a4c567261d241601d803927d123ee01c803b27d223ea433c04119cd19fe39086150e7d13de33f8545007656d4482897b0e2a16244a484e909ce14a425f84c912fa13dc4c497ef11be49848e189770af2263c38586dc89ef15144bd85890e2a00dc01d869709ee60fc4c192cd11be49848e1971112ed13de4bd803700760f7c27b971110ce25dc93091c2929324142b193cd0afa263a486c87d11ca6012482c5450e2e00ecada874d120a243446f88e50f56)))) (q (q (ReplayFast.packedGroup 6 0x54bc39f4d198c5e150a68bc5690c7533ce3348cf29a2b1c7c3a14d138c3a501a688c207063d343e1a683712486237c8cd92a718431d8c3728c209a1b462c8fd82cb145134261bb927099f75dfcb154cf38e161742678d3bd017d339e1a8834d160d33766768ce299b7518c17187fd0fae263a009c01329592d060098b4099b3004c8c74cd380265b9a12dc01304b53346009916e9103004c44045d980261762665c0132fad331e00992f4998b004ca484cb78026506a65ac0132e0d18b6009862c89a3004c2684cad80265b2a26bc01309ad32ae0099668994b004ca664ca1802656ea64fc01325fd32660099566992f004c8db4c91802655d2643c01329f131f600993c698df004c9e24c678026497262dc0132825314e009938c987f004c9634c3d80264e3a61ac01327152bd60098cd09467004c66248c78026231a517c01323e528a600992768863004c2184a1f802649ea50ac01323e9284e00991e4805b004c01640838026020a508c0130cea53e2497ca11125e430422490b6925f11344974a119b1236142238d8083ab05840ea80e31422590c1ce4a11940e075407587992b1107560b081d514221e6438f91cd0e8128460b08399239a1bb20eac01303aa2d0418e814105ea1bb437d83990f321d0a503c6932dd5280e009985f27ad27f63aa974093ef004c38082cb0592088ca0d49e980264f1c38393c5067e051c1b493fc93bf16d438782b70ff1276e78587871e0d274638186f90dfe5d9a4e6c01306aa617c1618759039e5f04afa84e293975ffcc1449c38026108497249bf9bfa062c78049bb8cda49424a2c9452a191ed602287b4936f0d3cbb749b38e0e59f24d6c0333031269e2c2947a93471614a2248dd8e1623723e7c6630f9d266e3ac93e084cb00fc13249978cd2520a44fc377113d20d61c188349327165c93748318b224aea1bfc37f1061263e09694d6931303d4ad5496b87fe30d22efc43b0bbd256e0f48cd292431664633488d8b362232475c59925810e161c296d491bb1d2c9e548a78e9e50423e7c68525891ea634a949c8ee31ca49cf46eb86ee1baa04fc655013d1b7621196308ae7012c62943e38b0a1b721f0c7170f5100e62ba966a801b004c212820d1989001e22480070f82029c001800d00710e460c6812d01e613cc3e7959284d34a9c8cd82b929e618c419341cf802659941aa8157234606e493d41158e2a58fa05dc047009a125c2c08973017625dc2cf8439093258ac34a869b039e045449f89eb10860e4446e88e111be349c9538269145a0d9ca964269872209a41f086e5259202e21f0c75b12d64b6c94e89cc84d315ac9ee89cc822b0134023849712ee167c9ee8047009a25cc05d849712ee167c21c962b09321a0c0e7811504d2160496688e311be4a9c1f0919b112a583c0a384c902b60f8c03284e287c70e242b989d50cce0f8a2b9c7712ec20d2419491a7057224821f1c94313aa129cb7e43e18e26199496d93dd2c1e056cc05899884d302ec08a8977009a011c24b859f0872126434d89e52fde237c953826914424b6c9ee89c884d302ec0268047092e25dc2cf843909321a6c4f297ef11c62254b15893b303609a44e44115809a011c24b8581017625dc2cf81cf087258ac08a86df256e23943d586e507c21c341f1892d12a61324b07973b028e60d44cc43e3894e15ac2d743e187c24f944a143e1a7ca1b9436f960f028e056cc1a89b4822b0134023849712ee0452134c04d008e125c4bb859f087225cc23780bb039e58ac2b9804700925c7c0b2816b0736256c63a41cf920e0134023843909321a5448a97ef11c658ac477889530364f7448141cb9eae05fc71a4119829250dc96940bb92ee011c02680bb13b2125c08ad3dd0b3d02ee4c4869b144a1a5451886a3128e23ac48e8047009a25cc2538269232227ec05d856b146a242497640bb809a012c01e804700923d1c84191411c5a045408c81cf03960f841f180bb228d09a64c486951462199c253869b144a1a8c4a38683008e01340258a0b0e9e15942149083228238b42f18269114e1aa24c4c047009a125c24c843912f7167c4bbc04d00921c8c298924c92e7190c324849892df5f8c48a496b945a4f34509496583163bda4adc38f071225d24abc37b06fa23ba4aac7230a4525460348067033106be95c9281096219cc21786950b8216fc37b80052c3a0f0c24a84992e22556c0d795a50506411ca34494d80264ae4940820d09621a54217928b092a5b3406f91e50e061bdc29a93730a4111a625886730d2a10bc23483c3000a49aa4a2d1cb0c2a55b24a0c0fb2a6e4e823d9c19d0f65124e249848b0cbd141e2839178927b03748e645198276048c093851929b524e649c8da90806369249cc401081a369a0d2c67320d216fc30793512a960694217955290ab004caff47cf8f9e215405f800d07c924d607995b89263198c3328b8292570ed41ff83ca9247131c3918d1a923f163460a97f4922f1cbc081425f8842097a489c031005e350a484d1710f3924168b88af491e31c8c9ba48ed8cea095c1288653035a31ba45dd011074a3fca1e4c409079102c634082250162095244ec13b2f9d223e019944e90eb0b1c17c47778272262a3a8c131023d177e11580c90141157631787648a3708a414744f784a2095c0d081c480eb4a448d8918280e7) (q (ReplayFast.packedGroup 6 0x5bc0b18c6e8583073c59b40118576131c5b985710576131c5fd857b17aa10a44fd89f513f215f460582d518f2136426e84bf0ac60ba459683c911a623349488549028e0af45d582d105820afc0a5814d117e16d42dc87a100221f5c41d810d18ae317c20483ca85a31c2c16843c98cda131c4fd8bc1039e2eaa174c4290cda131c4fd84bf0e1a0adc1748c05280621e446985490ece051c1a4834f18de2eaa174c2b711ba2ffc16cc6131c650b5615d84c70af615f42b882d517aa2fec60588cf05aa131c15d857117f6161c54942d58e3a0aec2be8b91057615ec2b8871d16fa160c4678b6685a34fac5ff42bb898e15ec2b882bb07920b4416a8715162e10ac59242d585a20aec1e484dd098e1c1c2bd85710ac60b545928b190b1219b416c8b2f0e164f34a0b88cd06d245fc3ba868f15724fd457d899716150b662c488a316665fbc2538c1485ab12fc26384dd05760f24168858507c61c2c16c919705aa2ca44518b2685b312fc2b193c3119a13742bd89531636228c58f86650eca0d244f48ce685ab12fc2b182bb0b0a4f0c46683e30e1613741e482d10e0e19b41f69197248e1d94347877906920da416a8b3b2cb2557a16ac8a3157a4fd458892ef16010b4615d85710afa31e426c84dd098e1be425f857b05a20b54389871505b216144678bcf0f3e2f3216ccbf50f3e2fca16ac70d0ac60f8c16a858905ae0b6496d88d3119a45fc3ba8633117e0adc5bc88a316e90b665eb88a317b50b5e48697ee85ab1c341f18bcb25b623348bf916e85a30aec2b183c90ae215f463c84d909ba131c37c84bf0af60b4438b871516d24f3446692912efa2d72168c563279a23348bf85c50e1a0f8c46e82b705a21d14186916f0b124b3417487750d062ddc2fc92150b3e0b5c16a82d91d5d0b5e73f82d720a50ba62b193cd119a45fc2c492cd0cd21c34a0b88dd056e0f8c46992e9102e0d240b781690fd60ba43dd868316ee17dc1ef84fd0fbe06042cf8f688fd70b6473c85c91cd90b462b188dd279a235444b88d30cd21c3430093310fd60b64168884702de39ec39c8e66908f3acc39c8e988fd74e8c480479f9146184c8c0442d8d16343a1e4c2bb098e12fc2bd85710ac60f2436f87170e2a2d7495a88cd25225df45b4442b8b0a233a1e4c2bb0792131c2b8842b119a45fc216858922dd17ce5b48997174110b63bc980506d20dc49e48b5088571c1c1b0942b0af615c42b193cd13fe2f5c0e7866d17822eb21e4c707097e15ec2b1858507c61c2c1b0942b0856237c923888b24c2051c2a18637079110ae2c289e7300a0da41b893c916a50f26a15918b1a1e2e5a15dc57d0af615c426384bf0df2136453685f317ba2f4c2b1918f15e221f44628147118610b4215886911c2349c26e88a317ca1c549e1888313aa133438186ff234e1d1418682bb16422d941bb82bd173a0afc18281c70cea599c65b8225143d0af61ab8c6e8577051c2bd857d13aa273c4e9857117ba31e426e84c7097e158c48082bb05720af43cf8b9d0fd6211c6379527079205bc2cf9016a34f15f42bd8571098e29b42f98bdd17a6158c8c78af110fa230c213886911c64b7c38186ff0c2a2fac8d38b64a36b0ae448051a78c024d54b2b8ae2a31f15c42be84c70af61c1c53685f317ba158c5e98bed0d0e5d8c0a3918b105929b62c4858517f117ce2b8857d097e1be426384d90be6463c8e1887d11ca29b48d3927d2fde2dc28d3c3771719463e5fc8c1b0e2a199c25392b711c62254bc6860123031e7439f45f38ae215f425f84c718f21374578887d10da5df45fc88a3182219ac43488df0be615f42b884dd114630442638bf90e2a12fc5bd918113de0f7c8e984fca30315c42be8b7b06ee131c5fc8715097e277c59a8a09099a1c0c38386ff182e4614109867506c232dc8a0c1b905f117ce2b8857d097e1c1c578887d2efa109c38186ff0be6305c8a0965715d1450612e8b7b03a20f84be28bb28be7136437c86ff13de18548348745040219d48a085f295e3131c2be88e510d22394c028b7090d31c543bc8775259a0da434187070afa460457893f510d146061b486f90e0e15f4b6c932118fa503a8b7ca8d2ca22da28b6d78509c5451e1b89243233a5052852c2212149053e044814ea283087cbca50c18416081c12850b785e60b140ee508381e656aa83fc0cf196141e601780d5242d410606b96129f530ddc8c098049e230d14a6a8705059632da134c34f04d1264e4c991749e1718dc319975c9e0f36042c293be9cb305a49e849e78b0a36043bc928f10fa279a701c38728b1369e38b87230a624de426388f1061a18041838111249136062c288e51b021de26d2c72123b136062c288e52fea36946c087170171369647288d70b0a159ca214d819b4e369447285850ef222bc38a8d809b4f36942c288e51a6622bc5c44da5afc629b62be85630b0a2394bfa88d714da36946d38779251e1b7c314875f1b022e326d3c58511ca39626d2c58511ca22ba536c58511ca22bc2c288e5251e158c47288d70b0a18a46d28a6d0ef136962c288e51a662e226c0d2dd16e134de30a959c9a671a2cc164d31a516569cb8a4d2f8dca60a2696d5fb010e52da465c3ad1a5e232a4adc42309791e8e02187a312b534a61aa82c328553496332829d25121d9268fc74f2f79347630e86d29a37) (ReplayFast.packedGroup 6 0x47486e8395073209743f0816b02c236446718f848fc33a9428087d10f920bd437d90f70f0e43d43f080eb01ba43ac0618e168fc32bbc0cc41d399d60a6482f82cf025e074c28087d910560a841d387e106330c0418c47e1a0ea05ac0b08d7b1ee6022489c41d399d604bc14c905f2f823a0c180829d05420e941d38eb91d623b440b581611a96397c04480a50f821f841cc81830f0e3b3208ec5010fa220041818261023a074c0c0800b1f0a057c6c880d5227133ae6758c6118c6393c683c1392f9d33aebe082cf1a0e434c6754d0785420b3c1d28133074e043c3eb87c31a0e49bc797816b02c2355c6588ee2a4df04e438f8a0d024d341ebe08d0707323cea683c3991a0b04e46838d052f9d015602a810ca4bb04e4acf4ceb99d233ac86e8f2524a704e41cc812702461c9ca6d50d387460a84869816b02c236447c29251996203d43e087d50219489e73c88671dfd2a368e887c094232a3450848c9919251742805225976a0dac5be521f8282567c24d45ed8cb2193c24d44078eaa1d5c2cf43b5880e0ed42f6521d8c8a1954236520981ae1e948fac7c92bf547ce7f78fdb074e3ff2879c043007e3792877c04500863f0a831d0ef0f0e43ca82fd06320be07e40f5906ea0bf418c82f81ef2131418e0f681fb03ee418a8f2d07103d6426a7dec1ef03f63ef28eccfc903da3fc2289c51313a1155e32f85572711144628889d0a3a307ecb6f51cf8792048a24ec4ef2b7212741f450e9a12e43a435390f4a3870b2c4d94c8198ea06140c08dca98ff470c6408c7ea3873764769818d1ed144f604480871bb144e6bfc80a49b6f363c70a8f8302fe02f26d1c17f0fbd111e89c913d1b6e111c6d1513d8892112c89e51b780f20c7a89dc1ab143d44e689c8daf089a45626d9cdb3089244ea8dac7952595469e34f859d300d465e2b2941ca31f106c25e41198b0e1594214811891031e644405181872a4bc2218c431249545be3868604865f05241974855827e03ac42a50ff8b7a4bf287cd405071942de38a85890ef1201639a95db033506d64c787d70f861ff40db81b500b22012829c41b22c5414632a864d09313e7604b809d05253a66018959a9cff012c0d38c0503ba0a9c30c808290b31754aed93ae8f8f0f9c42c87c68503067c140804b083e1754bbc84312bb9356607d966e9a3704b4a5287d10f92103406b8cd30b4a43e487f95d1091e386a687d4db2a81334e27780f310dd317e3a5974a98af0dbc969814925e5045615c834b0e1a0452616d6ff0b5d232e1b6834b11953056a868203216d2c060118b00980b069c0f049cfa722273c1fd4bff826638f25fac29509c92db638b87130e2a2db25e7caf9057e2c1a5c8cbab0b062ed25bcc0df01052dce5b98d4901aa3a325b9c0d701b23512596cd4301ae39c240fc2bf0e2e207c9844b0180420b32578c04b0406020a549d5b51582248a546c5850b122c92508cb370b062cb24ffc7232fa927e67c08f9d0d4e3e9a4fac9f50b1a162c2c38bfa93eb27d454e8583152527d62c48585151927a60c78ee4860b1c5c18249cf805200ac166494d851211e432f475d885215942a3462f8c5e1b8c3ae8542835f25340d79774932b1c341a793f2923b1634bfa443f871216340a493a8887b10f421f802c921b051caf748dda9565052462ce1d1e7921a615c834b064d211e21e8cd2907715ac21547f9894e15ac3f6c5af259e1d923f5c1631fbd1e861e18004857b0af4271479f80ee0c7a3bac375056e1d3c260811b0ff22074a1047678d1a5c9a341c9d9094e28c2319d0510bf22b049a145b98b7207722e2c3cf0a6e13922dcc20104061d0227ed20903b910ae1bb8717069a0afc375963d081323345e043e388525f4a1e4c07f0fd90ba67a684491ab10b56104820f05ed0b0625b82ad018e0aee4b986d88023132c26687070af615f42b182bb00220b041f183c9146a2fc45e493350b0621fc94887ad11060b541a4834b16960be417a81b9061a287c0568aaf06de0ebc2d78299094e284461742d580220f8c2be82bb079215ec5f8933510f221ec44a82d50ae231e426c84dd0df212fc20482e927d62d2a174c2e91721102600883e30afa0aec1e4857b17e24cd443c82c117920b542b88c79097e309c20491b51695102600883e30afa0aec1e4857b17e24cd443f87ad05822f243838aaf06de0eac1868c6a87930f8c160801105aa0aec26e84bf0af6158c1e4858308120d341e58be7279a233403a8a8a88132e7c5de83ed8e1649021e4c58327d60f2458a83ca87932e7c6738b230e1a0ae41e443e38582004416a82bb0ae215f426e84bf0ac6307c5da83e3166e2df415f88dd2f410f8e25f870d0c562df21e4c8a70ec50b4633384a72f4d0b0600882d50576136426e84c7099a1be438384bf0af615f42b882c1146a2fc41688c1f266a21ec44a8879172231e41748b4b06ae5a34557859f2a790ba615b8901184e1e7c4518c2d185e1e7425386850cce346a160c2bb0af615c42b182e917be2df433682c10eca23643d68a0b039e2cdc18796f715390b06505835105810ba615d82e9123a0f221e5c66d2a324cd21e4c2e90022160c15d857b1516490438681cf14bd0ba6008858305761374263857b0afa15c42cf89d105d20b44a9e903d16ce1e7492088a30e162e12174c06700d226540cc953c85a3))) (q (ReplayFast.packedGroup 6 0x38ec6718d40809f117c352857b023a10540b9804f0842137c25e80cd01c21cec1ae8e7b017e07e47808d5d2035013e20a845f0d4a15ec167804f00b6077c26184e5231e033407089131cf635c46a344c38df2130c00841df882a05cc1ae811c80b7013c20a845f0d4a0b3c241805b122639ec05f8c4b1ae102fe77f8dfb1aea03446cb405b82e615ec07d91ce809f10540b9845f0d4a15ec2b8857d023a0b3c05f879d06ba077c5f1891319e2351c0fc8d7100b6013c3bf4d7183f235c46fa8dcb1b3f10444334d7183f200fc3bf84111ae23be46cbc0872271351e81d90311dfe37ec276818d186d33c64898d431cf2477c71e8e731b7e035404381f92d4a0104098841119e1326e6e180bd1a8d2f8e07080972742463c1c9904b02b9280e650802d033e0be20efc45f0d4a02fc2be97eb0f3902fe20a817308be15c408e8299059e120c240847b06ba02fc036808107fa106c272904b0df200442fb87871406008c7ce81df122643bc8fc8be30eff366408787d7242e41e40688d3a817f1a9408e845f082a05cc1ae857b08f6120424185710afa0b3c25e8067019a326c0fc879d0eaa1e1c3bf8d971406021448980bf17c72f8c1d18e68817f366408780bf0fae1f946f84d99826a04b477c40bf821e1f443eb87d30f921f9405f803f1e8210443d84a03940605726cbc0290206412c2de83dc9407557450f8a029937033403c82990f3a5c0c3c3859d272e356419c91f92062408c2019226989703446fe441588be1a9429e801129821054b81870705f201b48e58b63acce02b450f445f823a32e4352817d01ce117c21087e7816a12f222fc17d09c613a438384cb0836117ca1583dc823b0b3c352811d0d4e2d8c3f3857b1896058c0b6816f05ea1c1c1e38c9b1d3d312e5b1811d0d4e3fa41b08b631fe60bd437d86a50fce367ca7d857b16c615f43ce874505de57140708c4b0f0e5a6c14e8d65017a37a2631c5830865312e7f183a31fc11f9e5b1811d0d4e0b3c3f38e9f1896318c0b581611937363c7c18c6d81aa4942631c11d0d4e2d8c3f38c631896050417a82fb0e0e45b463680d101aa38546c78047037e5722636c7e716c6047435382f518c6312c0a08e9f03f231b46c7964f03323c8406e9139010e3852636c2f50e0e139c37d82fb29f6318c0a08e9f00620b3c0af80e31f0603d49e882ef021a3c843eb812d0fca438c12d81fd2bb1312e08e86a716c61f9c7f447e5808a1f923f3c7e701d657f46314003826a10440878e990fae000c6364b63823a1a9c16786a5189604cc08787d70f86326c5b1857b02c605b40b782f50e0e0f1c1d38d9719c63e2264ec6a7053236bc67189f896c7326c6258133059e043c3eb87c3023a1a9c64e8c6302820a841d3960706c2365c0528199010e2d8a64ecc9b06c2320a64dcc4b023a07e435386a51b3215f46da8c9b23c232743ce871f0e8a137c26c82a123fa1c2443382c705de3bda6dacd990af615f46258133059e043c3eb87c3023a1a946cf8db502d236e46bb8ce31ed936e609982cf021e1f5c3e181f90d4a1e7438f87450eaa137cae282a101c230cc89e80a498671d146198d7b2be60bba6dac6a51b32367c2bd8c4b023a0bd4a7d86fb0d4a04cc167810f0fa21f240fc874505de137cae2829d05420e9c6bd80e1291a37aa6cfc1710a7a1c1c17a4d99823a1f9c353836118991f9e35287e69af735346b58d5d8816219a683c0e1231d06de30481b698c752cc3a24c4d874e3fda625c11d0d4e1a94631857d0af6312c0b782f50e0e34141e3c0eb078d312e0fc86a70d4a39c473d8c4d18961e7438f87450a6e137c26c95c5298239b438480cd01c2350c489840b058e36fc177803f010e38f4097930498c70d84631811d0d4e320c682c3a71d55320e17a870729fe138a631c6a5023a1a9c73887e786c20bd438387e6878f12f48c783c698770e9475a4aef971e1e7438f87450a724f443aa94dc900360c40ae47e782fa55f4273411d86c204723f0c0e70979047608e8ff1023a5afa29ed4c12afa0f1e21084e485df4a5c3a241cd82ba0e5404b809d0521047616786a5023a0bbc75281cd02d605840b78d911f0a43c406a80f5011204343eb87c32c26578c220844b21c243ac075918e839b3a9402582f505f61bec383921903fa472c3f081cd0bee3c946c880d5227202141fa8ca085df20040fb811d059e1a94631836502d605840b78b8f15de341428080f30fa21f5c3f387c30ffa0a844338d0709c614f4a548ce3078e3dc46418fa70e5a0bba29ec16f09c62e3c0b0816b06ca0b3c61d8d5d1b6a36f4396879d05de1e1c6bc8db923e214f40c181509a0f012c38382f7033e54342ef8a1e9a0b1a946a58e5f1d9203547688d051d9a1e1c3ce4d0581ee521a631c801023a012c17a94fb05f61bec38382c5243207f48e5950d0bee0734631828b1a0a14043eb87c305420e9c6cc96191c3d34161d38eb098c70a646318aef9a0a14043eb87c3074a2bba0e6c16d22da0732682c3a51d71318e0b18f9d09ce0ee40164aef9b3e338c7c94801af820b3c4008aef0266043c3eb87c318c605ac0b0816f171e0e643aa8d0719d7355c6718ee298c71f841d38f2e839b07342714aef98c2318c9298e4e90030e946828f3a8fc304e40e9d4fb02450476be08299059e417c67581d31d4a41bc28087d70f86) (q (ReplayFast.packedGroup 6 0x4db2014c7330e7a138c2728cb327ae107ca2994f7063a083c14c9503266654742268029093a020a0f8c1f118d71c1c6354c6d8ace1fb20f8c36103e122ee323865908dd1ed68ed870b28e517be327847283e3000c0f8842500160a6435282f529f60bec37d82090a724de409287b5274e189c62580830bde033445d4c4b803e5b64321865304ae4a540b6978698770e54bad48bb81ba1fea428ce9f1b1e38546cb8f208ff71fec1d38eb31b363cc46cb8e208ff73a9c7938d931b2e38623dac00b0499127605981731b6a1a740708399285d113634e96d887cf0e5c45d424da00208e61d38ff283e3002c030c7430df631aa005c0030e72002a02fd5f1143d002e1b0800a80b70b4499b93348017000c39b86a500060bec17a8707001615ec2b8857d04120b14382870129f65f0402f8299059e139420f85d52baa2b04313801f004a0ecc2f0823900ee1e74b25869904ba11cc0ae97cf02e603ac06e87db0f0e018402d81f1053e093409a812d1e4507c60fb8133049901860f88061026a04cc8734239883e1a9431385e115821fec041812b0f3a592c34c825d08e604740b1813900c208e4a5f828b00b60a7c126c10f0fae1f0c06c824d074e0f9a126c0d9049a010407988672b9e1004882424d9aa6338c76c405b81b2016c12683a71d461694750424d9cae3abc0c18c9a84731e1c11c810f0fae1f0c14f80d9049a0f9e1f3804101e6219cae7840121c90f9e76b8ce31aa109361d383a521f63e1c6ca8d1b1e5108e606c805b047239547508e9d1d3603dc2068181093908e61d383a51d51016e7208d411c96391c02d81f7005e1ed43e0406184ba0184a5f828b03e2043c3eb87c3047236dc0fb824c83e3341474f40618f0e07c408787d10fae21443e1823900c20936150824c80c301840fb83e721c50936433893919c63e241d38f8284733b746718d5483e330ec74f411d82ba05ca02fc0030e72017a055c0ab1941013e39b804e80bf0d8400187370d4a000c027c2fb05ea1c1c005857b0afa1c04104870509ca175420f95dd0c4e08e4126865f0d321e72005c73709c5000e14c82cf009e002c00189f91aae017c3538ec301ea04343eb87c31939017e1678dbd18da3b42001c00b19e2013c08e82cf0d4a07c43538d5700be35e439d8003089a14043eb87c3189636a46718f96989707e42088867019a473202fcd5703e233c408e800b009e0b3c0bd82f11b8a36b439d81f90d4e000c2268d71082218246d4805f20b1113602081f905322dcc72d8d491d7a00bc208813119b9000e0fc8e491aaa035400141f199e2047400582cf0d4a113406c8d5703e21cec6bc8d4b18961f5c3e18db119d60a7c43347a189ca1e843844d4b81b2352c72f8e4f1d8a00bc6718041026210343df829f0f6135e62be879d0eaa1c7c39d813f1b72048a0f8cd57089a33c408e800b059e05ec1788dc51b5a1cec06c8e2f18961f5c3e18ceb1b62219c0f88f7119c635e26d8c40d094a36c48208fa09c5f03646a58ec91c9e3a04762844b008207c4098840d2451371639d84e29b5b04fcab14d57823a33c4695c0e323992306026841301051136005804f059e3e6c76080f5021a1f5c3e1844d19c636b2226c2a1009e0474678844d1e9605ac071816d027e1cec76084e3296613a48a884cb099a131c460886703d64214501c0ad1a8d23061fe8403142a57648a1444d81c62cfa005c11d19e204fc027816302be002c22686a703f23b0c6d780d513163d34433913907fa10143048087228a017c718804d20ba03741038082889b0b3c6de8ed101aa45748b3844b01521f043ea898f021a3d6c07881228017047439d844d00161a9c678877702be05840b1804f09c652cc27484cb099a131c15081f9059e000c28088670fae104420287c31b5244fc052804d2bb2021450140039e8a000c6aa444d801607e43538cf1023a1ddc02782990e76057c6a4802f1c922dcc75e84112c6a1f040528087127a3712005c11d0e7604740278cf100160364741877702be05840b182cf09c6312c26584cd0fae1f0c226804101e623046d8829f2b9d230606c91390152021422584a51a8e219c0f59088889b03646ab400b9d06057c0b08163027e0b3c6958dad22ae38ec06a8f4b0a0244e43eb80850016021c3e187fd118238bc054905b008e03742268207010644dc1fe916d079e219c2668a0303d64212741c1631d821cec76485a71d8938ee0b18b8f2f9d33c60278cf123c5387e60291cb05f11e063aa81250f02536a6abcd5719863d52678ccf10e7604726fac13b0f3a1d541ae817305d61c7c6dc81251b874ebc3d095b49b73412c3d094da9b6b5fdc0774cf1809e478c027811d0d4a33c435381f91b6a36e477b920d1ae239c26dcc57d0f3a1d5409d8df51b7136d667881f90d4e013c08e84e3099a131c18e81251ce23bdc906902701e6219c669886f01a240742768df3091e40a2678c04f023a1a946da857d0f3a1d54678813b1b8637d6263872709ca0f0c00297a299e333c4906829f244d370e2be8db982760494163904b0786001422f4db5809e40ac81885a7206d35c615088669a8f012c5014cf181b240aa625c10f131e04d47a8477f8636020a22fc79d0e5e1d549b6441581a2035469d412181e604820efd3d10bd1013e1b0804e817f0efc273404f809e03ac8e6811c80b7) (ReplayFast.packedGroup 6 0x5cc6aa82650e76050c29885370bd2338a12dc3611aaa1a94132873d0e76050c059823f245e096c17c88750df64ee46028531024a39ec7dc8fcb2002336c7804265803e137c9f5836100060b3c35297c105ea53ec17d86fb037e099421287370c4e14c498881251ae20c8c74b8d530fae1f0c8628d8d2b5e406a191c737084a0d840b380b30d622bc404191e700ca1c941ce90ad1f020c8c8594d71847e338e5bc8dbd10b337f46bb808710b130ce6d8918084cb30cc1b082fb037e007c26f80030a6e14e46b881670d620992619c36105f606fc17a86fb0e0253ec00f84df059e08fc619902d1aee39ec06b8dac986714dc29c82ef1b7a2de46198e711ade2bd46cb8ef698670bbc6194b79808e2de2619d20103be338c61987d70f8656bc80c8ef31b263f926dec0cd19da011c0414001a19a42e42078449000257326dbc04b010535c66828fd51fa648047e68e65241e35c46b142659faa3f4c7e68e651f9e483c7af8de70266262413287d69b631a849c44dada40240fc7f98d77203640b40fd8d718266001a6a0c1fb1ab9338e280810f17fe3bb2641c7d10f925232619cd751aca07ec6194c199aea07ec6b241df9ce248047338e3d1a8639e473680a1825e35c200fc3611b62007c65c8c82803f36c4050940706c2007c27184e90e0e132c17a813f25d65b1c1ee807b0331007e6d8814106c2000c00f8c191d2e338c0bd8d8d033203740ef8d4099c731146d84c199b6a36c200fcdb102820284a03836122e2000c16786a50f3a1cec6d693d10a6e0bd417d817b18321c1c0df84e71b6a5b1c56083dd2e06007c602808320be033406e8ce31a9136d60a092ea9b630284a03836102fa36c405680b506c2138c27484cb099a351c1ee806d16c536c61b0817d016602d40509407000636b46d88db5047e3f7a6dac2f905f61c1c0a18d8789ce45b46c34db19aaa3f7a6d6c0b3016a0d8439d85370a720bd417d8707037e139c6c3d61f0105360e6a28d871a9e334c6c14d859ede3dfc76a95b71ef9338e6c28da9005e354c3eb87c31956355c2208ac11b5a424c0998ce29b5b3a1c25288671e3132ae7048e111956373a6d4c0cf01ae38226a0cd410f821f542808f1a9b0b3a347488d851b8136562078d9383f6219a6c7c501021e04d478b4d858896355a02acd5b1a7a35146c280f501160154b294d7183f6001a6abc02f007e33543e087d51aa638fc7468e951d0a04bc8e84aef828206643528d8b1b1a1cec5778d7d03f635226aac20504160bea6a9c501021e04cc7874d51a3ea1f426a5c31b0e89352668d8d449a83384c8628e872191346e69e8d8b1b0a353c0698caa9a0b358c06b8fd499eb28a48d9444d9bce358c775844d1fa133c66f380cf1ac533b66788cec92cb25946f94cf181ae034c69d4ced9ade033c6f94ceb9eda37f40bf8f0099c7430c3f290ba99bb3f547ee8eeb1957103c4334a8d807e00c46a68eff1df63bb47438133151925964b29006993b3a1c2078041025e07ec6764c9b98960334775920f1f9a3f44079886705fe534a625d5e702b92bd60188de91be6372c6fd81330082263c0fd840f27d91cce27988488d63011c06d80828d5f3a4474685a31d2518cea37946b1c1117be7eb8de71ac639947758fdd23ee10440678866889b062cb0441f19bce3bac0c68fda839b4954a7140a180061a949e8836103e205f40bd8c1901421cf421287370a721cc49d382fb05ea08243838627039a003404180cd01ba0b5674b8f1b1b1a44e40438e12839b0d840338c4b089a0aca050c36103e205f427184e929660284383841f07b60b5417a9333039a1ce457a80e9089a52d20f8c361016a02cc050873d084a14e49d382fb05ea0824383808309ce007ca8e40a189c613a438384cb2baa0be2014c943132233d451a400b8d6218a435740038d4a0a64001800b03e2083c399873d00520d840e6857b02da058c128966505da070c0dc80a12a1a127461d8010893b13943d0841f158217ba050c16302da087c12b86430c8a191c32493830e12287c49e80a0839b0d8427184e90e0e132c266841f05f250acaea8627016a4a5434086532db2321a014c1f100061cf4a7b8733063a002c35280290e0e132c2668633093a13741b093eb05f206e40e68c9b02e630ec0ab81cf195601b49994c9b83e200a4383836105f2000c005831d0e7a53dc319849d0372073439981672cca30ea0e6c4cd098e04943998299101a1a8410f878f2706287c04280ad0bbe07348e58619142a033442ccd771cf644e4780449d80521c1c0f880030e7a002c24e463380521c1c0f880030e7a002c008849d89d20d84a15817d016a547a014c00303e21ccc39e84e309ca32cc01493d700160a6461d87330e7a138c2728cb30eaa4db417595e5063a1a84128821f01664e0c0604029800607c4399873d09c61394659841f00160a64352849d005225dc3198859198a094499981b92e6521660f8831d0006083c39e84e5083e02cc041463383e20c74001820f0e7a139420f802912ee020c005873309c632cc24e8299043e02cc12882570c8e2162014c00b03e2000c399873d09ca138c659849d083e514c18e82990d4a00a464d82510baa57940dc950d2666193c3194c9b89c6139420f94f7041e14f405980631426167c4fa914d1d9e3d648b0915b0802334a24ec2eb1952)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x376a05ec9391b05015600f86a50e3e1d54031816302da05bc02f80010af6000c02a873900b202f46288e8f1d1a35146e08e3f1d2a10340178087007e04c41e68e8909ba579473e81f5241102f6001805f003e018c0b6857d0d4a15ec000816f02c6015439c8059059e363c3e887d70f921f0c13d81ad05da183422f80bd2bf651b46ad427b8f863614a368cb11a7902f67048d3d1bb614bc703405980b236a46a440558e3e0b3c3a282f505f61c1c162820909ca107caea85d50772189c02a964b0d320974a1780bd0f0e382c70485a51c1d018e03180ab80be000c7ef4063803e15ec35280630792000413d84e52096131c092801f000209ec27280110d4a018c02f8003059e0a1c1788cf101550bc618d84e500221a7c0b894c100da1b7470f8b62850f0004635827b80c609ec352801f0afa34842bd83c90f3a1d54be7427b803e15ec35280630afa1e7416780030002017cabe918f019a02aa08ec71f0b3a5f52055cd631cca379c7758d8f010e03143e891dd0f923f4403895fa80c7000c02f8fdf0002018c27284c709961c1c825800300be0b3c0558739063a049408e82f905e20a1ca86825d1cca09ec6c742f1824a280c143c6331935047600f80ab0002018c82584e5098e0c7409287390006017c0b882f10bdd02ae0008c6b00c7000c02f8fdf00be018c07783c3000a007c26e80010ae215f4352879d0e3e1d5438493d7058e0b141b08173050e0ff439c841f168a17c460a8af1023a051405585eb1f3902ae3c380aa87fb1c7cb6d8d4b063a2304b818e1e850f0d841e18005003e1374352857d0f3a1d5438f8709058a018c02f80010af6000c143828d07fa1ce420f82fb2baa08242ea83b92c96189a1fec05f0d4a007c2be800109ba018c1b083c3000a1e743aa871f0e125b6caf28250850f1e743c282870e720bec10485d51b590a1e1e180050eaa1c7c38486332db637d4645427b9ac6320c6f340ab936604a2031c3c3000a007c26e86a50afa1e743aa871f0e12000402f8171009e0c6c18e80632bca02aa031c04d00c502ae34f90050931018e46083b90155013e027874480c326fc808405f80c251e4030820b0002007c2bd85710d4a35dc02f804701be0acc1b08cc504fe0a0cb33945100c605cc04b8a1f09ca414c352820b01be0acc143827f1b5a2b041e180052cce011c141827b093a090439f86f52ef25774514849307fa03ec3c8851f13ea3b3c8ad8f59211a45a42f489f8893b21d4bfb40639afa091c6b8405f8002007c2bd86a500c61274829916309ca0d8403696330dfe1c1c17c805f02e512760318d7700c2082c000801f0af615c43528dbd1c2232a4159948f06c250ac033984f05f205cc999824103721c842dc849d0dfe00440e78c32995338446de80631aee0184000801f0ae232a465984e50df21c0c00892691b260bc41208db102e532ce26e8cb30be938466bb80011be6007c6bb80010ae223c439f871f0e424b542cf84969be713946e2c6f90e7d36f60318d7700c2082c000801f0af61a9437d870705d60b1417684e50e7e36f415981dd002a019c6628dac9b7b1a9417682eb0e02082c18e80152d6e39fc10f90ff1b5b107c560847280c735dc030820b0002007c35280e51afa1c1c272853d1b5a107c031831d1182409480f8f012066334c73d4dad8df61cfa6bbc6a5003e35dc6be80611b5a0bc40b9857d0f3a1d5439780010f42082c2b88dc502e61c0c3ce97130d421d546de43cd8892573400387c10c160f326e2c2b300ce1a7c02f4dbd813e5de202fc703048206e402f4dad9aee364e1b082f89a83219c6a08d8b807e372a6bec171047e0be26bbc061003e15f435287390f3a082c000857b0ae21c1c16382eb058613946bb81732fee1a9400f857b00c2082c2be879d0e72000438384e51aee414c17582ed280e0054b5b8ac1093135de3828755245e501c0568235048e1a8432f83bb2bba01b46504d718e0a1c040238ca52b793506018959898d731ac2724061800235040304d558df61d0a6a0c001003e15ec2be86a50f3a1d5438f874506c20bd4a7d82fb0e0a1c1c272841f0baa0a0469c8ac12845346e43a8103035a1832645cc8b1cca3f74af291f719b9326e7328fbb1fba07bc66e49f983de219a2f4c0d71aed096e099812d1dd904367de91d880031a9400f810d0e7600042bd8421097a0384066916309b20f1c1e4853d000614c439a825b02e617a416a425b8d4a007c086873b000215ec210916309b2000c1758ce119be1c22086c6a5003e15ec0008421000613641e39163021a3f7a0a1c03508165662086d7c10af6108425e80e100f2458c26c83c7079214f42b882cf0e6e14c41b0817329f617a46b18e650842354c64d87d10f92379c050d48d04ba0e52000c0a10e7a096c00f80a10e76050c0b1816d09be000c1678e971b1a27e407a810d0fae1f0c42680012189028600f814302c605b40b784df0006096c05086b099c738fc729817f1b811ac685690c5213642e474b8d8d1f02262406b844912bd028612d801f028605bc17a86fb29f6058c0b684df00060b3c39b82ef17fa0c8c05082658646354cafe87d70f86099465895af1ef1099606e82651af90c8e74690c3216a424c6a08f1481433a546a28e851d1238fc20780a084cb362c0fd8d1a84b736d40a1c00304ca1cec7ef836104b6) (q (ReplayFast.packedGroup 6 0x1cec6b28fe91dda399c12f850108821a7c3eb87c319aa37a42328483297d01565c787950a721cb429b85310e6e017c27385dd0996018c02581ff00aa270c0668e71017b48044338ef680c75ae43e2806280bf051c1a485370a621d54352819b056a0cd44048233048a02f4738902b1f6a35bc0928ef72e06017a092cac10772516a05ec75520a61154a5e405f85be14040da87d70cc6171c30187fd168626a410d832c803f14e429b87370eaa039411f80552d7214dc29c80e500aa1cdc39d801f0e5a14c402f84e70bba1c1c9c880631fd23bb47338fe51fce097c12d80f30249018e0318eff1c7a3b9c7798ee91dea172416f85e31671018e0978063017a39847da8fb301e6097c092c441296102f605e8e791cc639bc2e483010bc62dfa05ec12f05be14043eb87d9109a20ac18c8fc91f86172449540639cda40647d88fc120260b7c18085e315fd017eaec957d203a3bdc7388fe920563ed47e284050a02219c16f830110061f62027c5390e5a1cec29b87370eaa000c02784d909be02a402f403f808600fc6e6405f8942480402f806301563fc40fa8faa80c712b42509201244e077c12d8d7b10ce02f202fc17101ca007c02a80631c7a39847348e63033a399c097830105b6017c18c808f299e2092031c25b00c5043600e82cc817b001c77940ab83e607ec7db40a998aa0814ba2961a814b01046c54055809607fc041404f8a721cb439d85370a621cdc0278b79040a07fc02a84a11c7a399c73c8e611cc604bc0198301033a029459681df03ae576473740a59cce090c0bb8e6908ca0e84735405596f207fc10281e70152029402a80ab01ae219c77682df1dcd02aea2a8d5e80ab096c018810f0fb21f4c41580ab01ae0152055cd4d1aca0c646b040a584b6090c031c0a500c502a62509201081e1004aec9022814b275c16e82df1f59018e018810f0fa612b402ac867244e1db4774404f8a721cb439d85370e6e013c03180551cea244c6df8e3d1a86399c64e8e7880c71a9411f824302ee018c0f381ff00be226473382db1cc1017e02a8e3d1cce39e47308e6321e604bc207888f10520c6202ac0d31b7d013e29c873b0a6e1cdc0278055094233b402f85010fae1f0c0528d951fda35947438de8814b40dc6fd8e871ae9017e2508ced151a372a02ac0e5047e090c02a805e80c708fc0728b8f0eaa48bc0418235048e02d440486a10ae6197c6c383930992027a02fc01f00be219c20781b31f6d017e7738eed05b63bba02ac0d32ba60b746f5404f8e7614e429b8737009e1284676825b021e1f5c3e18af500aa35042538cd518310156252840f19aa35d2027c0e5095a096c00f84ab1a81007e0f38db70219000e001805f00aa018c00f925d1fbd007e0318055003e15f4352925d0f3a1d5403180550002007c2bd86a50e3e36e402780e108fe256c24189232cde1d12027c05f00063f54031805500be000400f857d00060b3c352804f1bea02a40528e64815315c40b4841e814b3f5c09a810f0fae1f0c7af82ed1ac5013e00080630eaa1c7c6dc8055008e036c047804f063a0c6c0418125098e0512027c0010e3e007c0b886a5009d018e167800300be000400f86a500aa018c05480a502c605b474b90c51b1a3e046c780d70fae1f0c1fe40a98af603848c7848309861392052c0ab00c70154000801f0af61a9417880a501c2463c272870700c605bc49e82f480c70004352801f00aa0bc405280e10af6463c272857109061be4ae18be30eaa018c1b08172814b015402f8001003e15ec00186a50e3e074c0b7816d02c602a47478e8d1a8a2dcc729840d011224f406e804705ea0bec3a287070412139495f95d50baa55a41d983b90bc202943e38e8a8153074c02a893d059e000c02f80011b1e1f443ee805501ba007c0b1816d02de1c7c023857b0d4a0bd417d87450e0e082427292bf2baa1754ab480250772032c34c85ff017a0a2c05490bf1ef63c5485d90af030224d2054c7d70f86035c25380a883a7017c001801f000201543aa871f00c634142b881d302d2107c39c8d1b012e05748d197132a1a326a20fc0972f8253ec0ae41d3859e000c02f8001003e015403181d287fb129cb0941d39a0a39946c787d70f86358c6588f5e80c7011c0b880db011e018c18e831b0106051426584cd1a8e2d8a0a2c7a10b8a3282031c2f505f605143a28707037e4afc272405580aa007c031816302da017c0008003059e074c8638e971c263e046c68135021e3544641818504ba4e6a0e9c1d300aa007c031816302da017c0008003059e1d548638e9719be384c7c08d8d026a043c6418d5104ba0614859889d2f820e52143c2871eee062c76a41d380aa007c031816300be000c0e983cd9c263e040bf8f1a83a7015400f806302da017c0008003059e3a5c7098d8d1aa2363a02ac01f00c605bc35282f100aa04e46bc81d285e315f43ce4287830a05fc7894055803e018c2bd86a500aa030e1e494fc80ab007c031816300be000c02a8ce30006017c00f806302da058c02a82870d4a15ec000816f01861ce402c82cf1b1e1f5c3e1827a85db129c82042879a7a353c0bf8d5a81871c7c167874505ea0bec38382c50412139420f95d50baa0ee4313964b0d320974a178787017a36a413d87c10f7a1f543e48d531d1a370471f80c31d2509ee65880a5010e) (ReplayFast.packedGroup 6 0x1abe17a82fb0e0a3dd2319c1b9005918366b38d63074e3592303cfd91ff60e9c7f645ef84fa0aca2f5c6070c122a7a2f4c20d16f11756ac390508b9329ac3018a688b8f07fc60245a38046071226ec4c909aa1114bc344c3846a091c32f44a58c8a195c12b449d8c924c6a237c6432ead039e50f80e6849708dc1254265833611aa0eed50b09cd068e340846e8343227c530837114e1001e39d8531000d039ec11802c815757ac62540a1ad2a0772045c6a10521007e5148498800f001c0a0959f003d01662538b20803f001c0a0873700b21d54001801f09b2137c0b68e33195e1cb40cc92eb0e1201e43ff8250803f001c0a0873700b21d540018b8f0a6e1cb40cc92eb00f2019c07580e304a205ec081808b003e586c4b981a104ad02763539112811709440cd87ff034619ec1ea802d013a095a02cc5310142001c0a08199236a1cb439b98310d3e037407580cd00ce01e403d816f171e4bac0b0816b069212743aa800306b6171c428808b015638cc2738059097e039c26e869f0bbe50bc10f8291143e1e1c0ed806281cf0c3c1d280e7169a298c5af8b6505723322073c56b0aca2dea055c35b0692000c1e1819b01ce0ad4404867b046e197c21380ab04ca117e5908567163109962b585651669022e7168ebf1b563e647a3808b227102ae18784c3074a02ac1328b5914de2dec2b28c5684cb199c1fd856b2dde2352050c007028206648da872d0e6e60c4075807902de2e3c975816102d60d2424e875500060d6c2e382651c66066c15a80a1062b129c5838b21163229441b78cc8814305040cc91b50e5a1cdc34f80dd01d64bac05086a708be1e1ca1784a5061e0c5222fc79306d209ec18790f10b4643a213dc4a701572d345318b5f19922d92050c141033246d4396873701ba03ac06692eb15de09ec3e087bd0faa1f240508787285e02ac18ac4a70b9102863c9845f0d5e028418a8caa84cb05040cc91b50e5a1cdc34f80dd00f64bac3aa80e709ce12fc2ea865d06464d9414882648bab05040cc875500f61cb407384e7097e46d439b869f01ba03ac975849b0f0e50bc132c5d504ca137614e8abf15662ac455b955f0c5509960a0819901ba03ac06692eb15de24bc13284dc8bab05040cc80dd0baa1a9c14e85dd061e12922eec4a7158917560a0819901ba03ac06692eb15de24bc13d87c10faa1724055c30f0156140478745c9969a115456245c790d6462423583230ffe066a297cf1d219e0c0c83344dd9aae3702261ce8d1ef638246d18f14894b43c470b8f251f0a03fc6c843238c925b5a02cc0590645039e26d80e6893b001c2988e1c88bf425c2d1909488ab0a74465413dadfe1ab2003c0070a0e04f220fc0b302e90ff6332953907f504f6003813d0eaa14c439683fd297e1934a6e43fd87fa14dc2988007027a1a943c287810e0619545c584e70af653a424a43fd8e5a14c4003813d0eaa0f0c00294dc87f71c34c1443dd8402301212dc48319e106ce12d81b31c790bb60fb886681cf039c1ee421ba00e3fa41d08ff683bf341406c80d51add075e7e88fdb031e3baa0e9c0252d5d06de19d8708836b057404f8097093506a62178498828b13342649748821b15942b58a9a81cf170499c403f808200fa062c1a7005902f67ea80a9989a3fa2031c69f0936125c21b83fa80bf31d46408dd903163b4a003c05f017a02a4003401fac3600ac0cf87c4800f1a9402f80bd00c6039c00f873b0e6e483c0a28007240247fc205847f08f63bfc6ba8dfb2076021c0628e78800f1cdc39d805f017a018c35280e7003e483c0a281a9000e3bb477f86a71dee571407080a51b962ffc0864007a41e219c00381b3825e399a003c86700821a940038e712b8a03840868dbe835335d46bd8d42828b1a946b58ef320323f94020812f0d4e4054ae280e11bde021c08691ff08f6405cb5194b8821b021c017930481cf033406c80d101aa34ec6b58d4d1ade5714220848308fe35cc3998d6c80c702f402f8063015315ec2eb4063817a017c00f873b0a6e1cdc00186a501ce018c74290911e1e426412d8501081601043eb8867111e02a482440638d4a14dc00f805f01ce02f439d87370006018c7328fd31dd635747ee40e7819a12f468240638152018a05ec05f003e1cb429b87370eaa000c1e184df000a05f40ba819b066a040c05e800302fa05d419a95e902ea05f419a880907ba009440040bdabd21a040d4825481534d9482f406383e607ec826405f80be018c00f873b0a6e1cdc35280a901ce39c2054c6a50152483c35282a1017a039e07387e681533f5463d87e680bf018c00f873b0e6e12849079201021a02a406c805e821b39943538e788153128491386a719b9018e00f873b0e6e1a94abe806301523fa2055ce850d4e3a92054cfcd0d4e3fc2031c6a52afa02a40318fd504923132031c6a52afa483c124806281531a94abe80a91faa483c77b8e7120563ed416f96210fae0a843fe81b71bd902a6352957d0151018e03186a72d7d02a6907806301b21a9c255922680c7399402fc4ad19b90156580815c809f03941529695021a020a00fc04f0f2a1cb439d85310e6e1d542948003003e15c42bd84d909be097c05485dd1ce23fa48158fb5202a0b7c2e48b1b164e2cf46318b2e803f1a94001804f003e05f40ba823d00be1cdc055805480bf))) (q (ReplayFast.packedGroup 6 0x427a0e0c1c11011031602695d707ea0312122cf671df6060c81a42359eda3c040c1903c844f03849d0420381a603647094201880a41e20f1cf01207a06346fe41d3929a026a0dbc0d501ae43120d1c2e91e7d000600080070429059620a8cf081df1c7c61d40e799420be2027cac12bba1262009c789036d00060278001000e1a9400984210b361c7c34f878f0fc211843aa8b8f0fc2118c22b833d271103962b5856515d10006072873d0026108400386a50002458c076820d09660aca000c59b0d4a001c027801301ca1c7c3aa869f08f611dc0738251094a0824000880d24765434c2b400182064e240ae80010cf6168a073c013000e013c24195cb02c2096c42c40e5800e1c7c3a085390026108402786a501ca03b410582b32bce57ac2cd880d02b9039602780e5171e05a425240e5800e1c7c00987410eaa039412890c101ce136c26c86a50bae5644ae240e7abee1d02072c59b0d4a004c02780070e3e5d6c19987550f164e2400086810fbe5712009c04f0026059c3528007009e080400988250f1614e4212871f0eaa2e3c0728315048e08d4406855681cb08040278007002605940af80e480271a943aa804f040220a407380130e3e001c077854f03465fdc653810283471d54027871f040220a435280e7002603bc2a784d900021754081805529c903be2cd80e702fa1c7c100804f0eaa2e3c08186a51052004c3c58539084a5fdc0e993890c3602ac12280ee80270cec199817d09b25394abd801281cf068c29c92eb0402109400380e70e4a186c04180dd03c6000440141e38402039c30d86130e3e013c3aa882902c62e3c081878b0d4a00040f1855511a2056c27395651b59078e02781610402109429c80e70c361c9404180dd019a20a40b192eb236a1c7cae58581000e30ec0008b8f0e7a1c7c3aa833b03361fec22381e3044e080c7488f191b12365c706422788be0d445b28ae3061e21020f1c4ab1d66435479882ed05a9039e38f804f0eaa20a40b18b8f020614e4975878b000e039c406960d2bfa01e400081d3044e2342073c71f0402013c3aa882902c62e3c081878b0d4a555416681d32bfa01e403380e73099074e0e99389173225ca073c33b02ae078c85280e6859b1c7c5c788d106760e52100c781009e059c003871f0f8a013c3c080910fce1d545c781030f461e2c0b2820102ba051400088d109ce0b34bd984588f471c7c0278755171e001c3a085390f8a21ac9ae87810d4a1e3c3d186430ca61a84402831502ca094a3e2c781009e059c003871f26ba013c3c0816501221f9c3aa8b8f020620a4100815d0002051446887c509cd080638f87550e820cec19e870900024dbc0358207040244ea3e2d4d10599068e21781a28f031f9c02787c50f02153c0be47818f8a001c41487e7009e05f426c87810baa119462047818e3e1d54081870906761e023e2c0070e3e20a43f3804f0eaa0ccc0b48b8f0206166c3c0c71f0a724d743c597f7013e074c0ae849900461f145cc92130f024602414c007104b1c7cbad47fb9c6236bc04388288fcf001c38f80012bfa1f7e03c936e8fb310bcb1544b38eaa31dc97c41758d0a1a24522404f809e02d4027857b085e05d4afe84b3231111b638287031869096e20a825a83471a040d184df08d91e8eb45899f0f1d1a9e3408256883f02d40ba43c78d02088412a419d833a1e8a126c3030602437a06fcf3d1e1a0bf479340739bf63dac0bf8efe809f107c38f80070a6e1a9406f83c702e6530429c804f008e036c03987e701cb3f7c39e824c809f107c29b86a501be0f1c0b994c10a721c7c26c8001000e48443aa85d522f21c2435380e500e60c5400d804e8d4f33ac816946b0fb21f7c353824d0e7a40fa3efd0ad094e339c54447d989561c7c40694d50fb216e414e8f1b1d2e41943ef81c910cd1ac61879512878f107c26f816d0d4a13641e385390e3e000406f80072bfa58349758079019a45e49b7873d0ff61ac220fc0df02ee037c20f480193aa1594504441fabfa038c0bd436795c6159c570431581ca48bc03580728397072c7d142eb849a3f7a13dd6091c2509ce384874105d64dba121c29d04e504360868a890ace2a12101c4ab20c63d5c1768eca81bf14e429b871f000e1d54352800106b61a7cbad8203048a090c975916302ea137c40085d518ee011c06f8c9e84071c7c00396912eb60da41b3835b000214e41a48755104a080c26c8171083e120c4158709056a09ecab587e684f740b413d8315061e3fca415c6450cae3104ac6825490533d3476191391b5d107e1018171104a1c7c003975b0d3e14e429b86a522f2107c10f82910f0212f406688588f0303bc3c08828883f0d6c38f80071875080e412871f000e5d6c34f835b0a7214dc3aa8b8f083e05d4127823b09260e549c182910106080c414ca150e81209638f80072eb60d6c000853902d657f403c80eb01ba0e54401c69f0e3e087c148936f063e45acb158323242a36948e54801846608f432f93e9090e0e5488e82a504fa11cc3a047fd8c36020a3f3d1e31fbd1f662538a3c84cb099426c84df243a1c223e3c48f04fe17fa050d4d501410f2e2b383ca8f433bec0c58df68f233f440c08f5e844f0b3460282270521005e32580168f032bc414580ee8edb0e947e74265971e0992399c2f5058e0bba36ec4a7160d) (q (ReplayFast.packedGroup 6 0x366464581311c791ff6a179219051914d63fe96848a6714d429980828c27184c6154d5b86ee1c5c99288108ffb18643fe476b86e21daa6abc5a51fed354e599858316511e7e03c879e9aa304d472144f78d0213da6a7c29d2d5535362c184a711e9352e253813c9a93466c434413d827a16ba522c36b061e5ad21c3c387148a5e7a453c4c10b06229a6a2c40110c5350e27785a89a3b19bc68e4aeb8c361d1230fcbb515d62df21ecc61f07b238ca54fc047009a2a7a5c5c4c11715347e2db868d1a3d350638e898092bf1a74b1745ef8b6e257a106c5ef041a5ae269ed321265d34eea058c969a4b1c64c0843ef8d360fbc30c962e9a471be427241d983b2186cb424243842e0db41214d218efe1d0a68dc69b0f131c843c4476b86f61daa682c6011c6533c634e81db0bfd338e0e1952a95d74d5c5754cdf916a5a2266ec30f2c8d336643286a8998f0db46924cc38d365a1265ac87d11ae18ea3a9c70d0ea52dbe2658b6e9967443c79884ed223132ae15f979b0609317e3868c5e99531a1c1fe4c9f8d2e0aa4b394c059c06467460242738e820c6c13941a7834e16e264ec6eb061e529a64dd8432f2102fe5cc92d5017d306660c900c8edb1db47b1818f1da5322e6cc8e72990707b40fb9064801f00bc00787b08aaf155c51d836b147132061bc836f06ea2b0a63dc6d5079246dc25e4c778da2463a635cb27000631aa63ad0b121fa0e9c86d436786ce388c79b817f1f1d0d9e1b38ddf0302374a635caab069a29f2593cb27069a0d445274c3b987640ca62acc5518a206046ea4c63a606087cabb46c988f21b2435e948898ab0614628ce251f2205fc79c4c4da2563d3c0c08f9e98971254b1b8496988304c409a8e44987f192c32986d6987740f42d2902c821704d4085476d8306062477843a187423fd43b68fe0977f1b443ce47a18f42402a22ec45d177d30d6334870b2da10cb638682b9065930ce8af8f5709de452a60ccf6903023bf25c8d4df1721305637a8744980b0e1c10c4be3912a5e3a5d7cbaf17c52ffe351930297d31cac3844be381724ffc5564baf81720e0c5d744738c02519a0d5c1ab08e52ebe1c78a7c8547021c1514ba5aa3a560436b4091b0d202425c5c687269a152a5bfcac12fb52de62608f0696e713b44374b63b00a2d5a319c6331ff502465f4809096730dbc5ad495bb09a256a596c3a71fad2c9e53f834b14b9065e0cb90388eff0c743bf4b01adb60bca546cb410e7d156e110802c88d3132421e855a81230244230c4c909c50e8623083a307423f32230cfe3074e3f420cbd0330b4e40b20bcc75725610516a05911c812327d4048859f206902460a2809120021e740bc85670ad62c9cc2c8bcb0b122cb47fe409182f20d440cb856b0ace024458c4179828a11845fc856517a611a40bc446188c22a343ce859f20792a3658081450cea088c60f871508c21d644148a8d1e2251240a382e906d22a6c3bc88e5205e1fcc2d38193205213bc23a902096032c043ce8461028a40f4596c2e902ed05e6230879d207a0ba40bc4b018aca2c042308145032e2cb41be810c965b13046c0887d0cea088c3ac8f11151a051c213854a964f1d64aa48c7d09c529b699a887d1b0111865368461181518ce7fc85a71fed11862c184608123138c0bb8707099a132c0be82f9012218ca580c19717e12bd61bb8b50828b05142714aef919a45fcc028b50956f1ae455b4a8d8cea49e2394c69509622a3494045098e52604a26dc50909b52ade362865e95633d0c7ad85e31e191e068a691690bc642321b3c18503163b7a072c0e506cd10d633984350f012a7e34a849e8817001420583ff1a45232e2c688ca951b522424c4a45a5c642aa501c047009a125a216c713085927e61be900c93ef452ca77908a93af28a424d42ad8d2a06a2155c2ab055a020a4e5c2af0562020a2aec5670ab926fe1b8837b1475267e1bc988c8c5f1d94317876292bf1d3438993a525991576bbb83710b0a279cc1288df0a864a9c2ae49398ce65c9249ac36d2f3d24be1878fa8923f16b43d58d8091d7237c4f348cb8b0a2a623d9cebb20fa437c82b87b31f29096e2b8825a9183133cb9f48998cca4a4a13cc279050a197a447c66523723222133c283236509868c3826104ce380243ad3d50ec9168e2d18875030206146eb48759bc6062c77245a39c4e3cf40bf8f94850f0a1c2d148519be23bd40bf8f6490830d8490a482ba2623d5c0c58e3490531c144fb480386fa247a3fdc68713951f9e2bd8cc68fc3035c66142d586720b522f7c1ff0bdd0cbe1c1832e8f6b19a43da443f8ace10fa2e2c4cb0b890b0634b82c086570d341954121825a04823efc437234d1f1634a97b48f4723ac66c46218c4207023c4c68927f11e063838c3e8c871ca465a45d59e6e3e3c0c1912e8b4738146e781811bb501c67e880711bcd155e1b9836d14c1149e1bc8526835708240d544db892e4d1432a864d093512ce3ac941e88e31a04191847088c7035c4af446194da307a22cd15b2936432a22bc65d035628a221ecba50b3d03fe7ac8dbb1f4a459471b80ff22b51096026802d143e0ee42734415a62a1624c254405a48a493c2b743338b8216fc32a864d175d0c56321864b051d0bb615382a501050ba60ad859e85ab54340f282c505e50b3619d839884b710f4b0742478876) (ReplayFast.packedGroup 6 0xd561aa966503aa317c8004d2fa36a2f4c6978da9162d34be5e8829d06a24e4c46c87ad15060de41d64935a3364a9c69789349b53000c5e84c5f937a0d341a88b93162e073c59d407598be2f2c2b3807498bf23348d896c5028e23643d6871f18bd01d646680751505317e4de84c90ae2157c54188472dee0c3c58b46e796ba1b9c1a6917117a51b9e38b8383057e26f4373963d22e22f4cbbb899718be2f346628b169b4b1c8c6e14d3b837234ea6d1c2c52d912b3ea638ace8d771aec32f4d9991c250f26cac8db02aa4b9c2ad4acf8ed62b3a2adc2250ab5364609880f3293d363e6b082908db309e436c4d8b8cea21126c4c5b50e1e0c623a3d6050e8d36161a88b18959f2b3c1b58adc95eb0dc457a4d83993e35f65cc847924cd35ee20597c49af32084185432d828e0cb26bac34d06a22c426b8c0ad0bbd35be93689a89aa714643a14d4da6e6329a69dc72318a62cea320c5b70d1a1902002c0051ae90a2600282888d6b001435a42ff800a0bfa394c0050e5134b60028d709a1f0014b7a4d0d800a35ba127c005049d08ee002823a84e7001413945f5800a17d2364c0050d9133ee002976688bb001422e4be9800a2fa2261c00509852ade0028ab682f300140bc4cf7800a556213cc00504f112ce00284b299d30014a6e41d3800a074a092c0050249334e0028f74849700141254513800a144a218c00508612536002894c999b00146874805800a2012140c0050501331e0028d0c913b001444e4519800a146248bc005122d124e0028492933700144cd4cbd800a5de24fec00513f932de0029840995f0014b614ca7800a5f3a651c0052711326e002920a9927001465b4c8f800a49aa63bc005254131a600295f098c300148f64c5d800a51d262ac00525f1313e00296c0983300148f54b99800a595a5c7c00525092e2e00295488f5300143d44b3b800a4f5a049c0050125291600295bc820700140814491800a124250cc0052b8d27e600295e493c70014a6d49d7800a516a0cdc0050335026e002809a91a30014468495d800a4db24a5c0052495143e002850e89ff001427f4845800a47ea414c0052409197e002865e8e130014384481f800a1d649bc889d13fd2006161881e88130d3420447c78dbe5daa3d8c69f13ad1dd634b97968edb10e4b5e4705871e5532009c0050eaa004a381c66f0dad0c0e33a822306051bf6386870b16351bde2c98332881301d420446e99a8e599a367d6650289195e1ba8c008cab10e4b6e464d800a0b0caac86ec8c8b1db460c46358aca3532106c0790419170e2c78b8a8b830d2c522432d869e0cb21c3c68f070d16fe64d84968b7b051c62a455d8b1a27e22a2c6cf1a75142e0768c7689770afcbd744a5819e34b2236c34d2e8510861a6855c833b04bc0ce40578d12015a205c6751051076634e81d8866715a492392b70dbe10a4374972b0a850c6638e877486071d6478842f78c6a3c2a12fc34d198d031637d80c482031a6c3e34055820201520cec1ed063105c62018cd280af0db491140338066067201ac8010ace15ac4e04005971e00d4382800500ae05b40b89479000905c617a8cae80af00140b684a4806b05bc002c17104be323c62e8ca70e6e0c0c0258333009a102c0028035007a012402b85c30f621f4c026804b00921c142de85bf14320bdc627894b12ba25844f18c6919d233dc8418c6086670ccc0fd81ef19790cce67481ed19990c0e5c78303191e097c0b88a190cae22e2181d17118ba329c00283c3191e097c0b895b50a6e14e42b88a19189e1c1417b85bd13961e740008b33168e2cec5948d5307da2c7a12fcc5d194e05c439d984482e32e3c62e86f7191e0c0c0b888450e8215ec12f41718b7e170462e83030a622e64210864d0caa329c0b883330f3215eca74433382e2317429886550e065cfc4fa8ca282e305c40b48ca718ba0c0c29886f70dfa0ccc3cc84830a7215ec361812708d90cce0b884830a16193432b85bd10820a4425d835b0ed60e5c649430398ba14c41998cfb18ba1bdc64787410a8a1c14322853100021e640b4864d0cae1e1c1a385730a6e14e417683028c8b317429883330ae2167a2a2cc5d0dee323c67d87410a6219342de86450dae05a42a28d7910820ccc62e80010c9a195c3828787068e0a3c181d179060535e632281710cae09522a2c6450c9a33ec36b86f7191e15143a04cfb98ba1cdc6534c8f98ba1cec6534c6584125e02511d33114851e5e3518cfa8d8701b403384bc8ce319c43cb45c3991e04bc6324303817216fc2e181e51af2288a17fc6b70d85037e06f82ff060535c62038d709af335e488880b89af302e4bd68a7c9aef287c2714d758eae47ba641cc8323c935ce2378251093a48ec0e24d71a55e167a3c8c7911dd535be34a865f1adb11dc36c424da0fa093479e4d6ba22a443c2d3910a813b02748534d658ce65bca6b1c53100011ca6b88842f25aa1ca2624ca47154e0dfc53e4c3d84a25db412b409d813a4422144c2890925207e61e83468ffb0e0c40f452f83de1f92181c30320e10bf617e852f1e520c04839426b98921ff2130c261216641941358e129ac3192c99e4d5f8d2a580c36c42fd8a5e0bfc17e8f04941b1c8c50645f18be261d26abcff91aae3ff2127c7592e3108ee11d824f0cbd1ff610f87fd04a935762d28fd69917)))) (q (q (ReplayFast.packedGroup 6 0x166c5a585c31605110e21c874b069a19b44a78ab3145e135c2c0859b0ad62c9c1cd8b1506fa50cc67f900b0d1e238c452815f2896110c6ce47eb8aea5c2222ec439272a1d5cba693dd1b2a11723f4c57b2e111f5668f8d7887b702d42bd83db0bad09e63398799208a1d5413c80ee8fa7327c23b8b988a03199c28047cb8b1a11b22e1c2bf0e2e3012286d7e70ad232d2280c689053a352a27ac14711150ffe8df918310fa46321e6d0070f0e40b2180c4a71005024e04985de85c305dcb03817a85bf0dd41b58a7c85a74fc470e827b8e4e278a124cbd30a1a45e20dbc581103e27d20cec4290b8504866fe81211c32019c8e64121809601246eb8caf033a04840db8dc6824309ec6ff8121049208fc710812f874e021a090c2cf003a09ec6ff819d009601246578e0103da375c097804d1c56145469f802f1b8e048416e87e31c4208f404380d520f21f941ff8e392c5238a2156c06700da12f405d427b85be371a0cecdc704f601246eb804d1c5613bc27984a1033a13c427a8c43188e0b8416988bf110e16c213dc27b0fae01246eb85011b8d09ee0268e2b1c6210040258049195e23a46eb8e0103da04bc28a9217095a12a44c682ad12f1067602580491bae38040ce88270fa6263c6e342038566021a0dbd45f0241053e62a82b282170b8c4c740879fbe2cfc0858087079a3c6c7c08181216624f484d818321963a5c0a78d8d02d6123cad390ad217a0a2c84190650fa20c043ee963b2c1a431a0a7ce971fbe2cfc78d810b010e3e040c190cb079a03740a7816f2bfa432486394af0fae120c3e196152189053e74b8fdf167e042c04383cd1e3624f484d90ad21061f443eb87dd029e3f7c59f8f1b0216021c7c0818321960f34b0690c72c7636ea0a7cfdf167e042c04383cd1e363e040c090b3127a426c0c190cb0602419414584832a1a43140db904f1b7a37b2043cfdf167e3c6c0858087219606347098e9701e6063c859893d213655541459065060204bc08487d10fba162c09040879fbe2cfc78d815f1d2e36340a78e13010e033c89c414f9fbe1fac864960d0906431c2d390c482173f7c59f8f1b04f6431c0988ce11d2e26248658c4509de42f408590c9029e3e040af848f1b1a1f546e5414f9fbe2cfc78d827b218e04c46708e9702121f443e48c4509de42f44c4814f2195042e7ef8b3f1e3609ec8638c4509de42f44c490cb02c63e040a7810b0f9505460a8908f0211053e247820282173f7c0b68d8d02de42b40b18f811d2e338413d90c70fa61fa4085834b029d311674b8fdf04f6431c59f8d911e35262674b827b218e3f7c59f8dc28fab3f7c59f8db884f73f7c0a094fd04f643247ef816d1b1a058c7c08e9702de42b43ea909b13121f5c3e181b719611f567ef827b219205b40b78163167e3c6c74b812d239a03342be87d484f73f7c0a094fd188a3f7c6e690c51fbe31148e6844b1fbe037413d4c45a136373c8568fdf02822cfc78d8e9721061f5c3e18dd3218a1f846228d8c9ba753f47ef4dcf9fbe2cfc78d909b025e3f7c0a0816b29fa583474b8d8d19c2372e8628dcb1c2537366958d8c9b733c6c23d84ef2179080e709847b28da080c8624ce1967e3c6c0798e96967f04e46dc925d167e384c0718d8d19c21f0483f4ce19d2e338444e909b0266582a6dfc25108de1274631480783f61f923eacf81215a36346e687d5100e262416782e321362c9c827820729aa36fa6e6c7c11961372ea518e869b873c6c2768d909b8300acb144dbf859e35ca6dec4011b77123c85e4db993163e026dbc0f31bda0b7caca4d39841e284a4e1cced10b122e626c801281db03b44e182af2b891f9e69c96da8ca3194464743d787ae11aa328c65106b61f9caae88b91b6315ec8c448b9a4fe0a141ad82231172081407686bd056536be165815323151f9e111835b016a1f9c8214dab8e2e5e2a6d4c39d140e0a426b6d3630f420cf40554b058d6e130a57fcb0315fa2c1462c8afe84b7056c12d4d2f86f25b525a2cb452ac21d1268cc6a10f1d341e8e5819f243658ba674c68d03a248da657ce010602375a64ec69f2d22498c5aa4c5f8a9e33aa5eac6fb05e92f4e4f1929697a30aa43aa8b990f3249943498d6c979b333c074987897974dcc6744b9386b25b6a5aec4c713f92c5e24f8d0709292b7e1ce917a95071c8c6574279a50210bc13c41b5820606d24dec34b06e23272373c5a91112221444a92611a325bf2338c38f0e2e1c341a886e70ec218a4921867111cd1b9e1c788d90ce31eb4a144365861e0d443869301075218a4a99883e86ab16341c4834f11f609a446688df233d01d658b807506ca19c41aa8bd28ce32f543388bcb2de234ba338cbd515060df42c685670842279c445980917250d9603a8bd51506163458b8adf2866237c93086e717260d945e996cf2cca2f2c0a3856724b10d9658b835580ea2f543738b9306ae464c6d44075962e01d45e983650ce236a203ac35517262c5c1a689bd198a2f345ae807523b50d5658b971306a92c5e8b88bd318be2f5458b8a8286ab0d5456f4b17962e0d444de8b5d06ea0c3cb7b948b107e2f4495391db11022f32697c6e71725317e58b917117a60d44541858d125e2d721aacd2f06aa5fcc5e943559a5e1e64541904504ba0e545ae89bd11022f3438f8355162e0d44c0e928723b5) (q (ReplayFast.packedGroup 6 0x15d415d8c470aea199400194f12c1e25c419689b8807b06a42b9803d03d2080c05d8947008e01a4026804b0fb21e5c34192eb205902ee05d81a912f6280a05dc573007a06a40f480bb0406013402393dd125a10e4b1540bb8ae600f40d481e9040601340238439017658ac2b1830111dd100639085fc85774c4c51a41e9857628b4026804703d10aee518806900ce012c02380491406160415d926d0b2e287448a8199017628149668ceb0ac613d215dca0300d2019c0238049122a066405d8c5f0b3d06a601e85730576245410a859d12a20004392804d0096011c0cb8c3b0ac62444483869f0b3612643428203121606a421388ef1206230c3cb887b05322f8a15dc06900ce066415d801b0032011c0248a030b3605746754391809a012c024914f210e13bc55842bb904a0aec39283930722287449f81d100d2019c025890e8723019c035839305660aec0348049040623bc0cc8215205a3c04253811b0b3a49fc03a42bb931a20941c98203124907a64b9919480c324a410189b0807b15cc15d8d1f007a07a4822806900ce0134023804900d601b4bc884391872255c50595ed0ad201842d18163105507a601e82bb03d201340238cc12f22276461c837b125907a615d9044807b0aec8228d1f057615cc01e8047009a5e4461c89470872282c66089d90cda19742138a030b021a543a589ef1a3a28946748a1b0d1a1c2c4bb89fb0e324dec260922d069221ec43c88a5117e085c15a833f137100f615d85731d761f3416782bb0ae644a402691230802011c09080d3009641f40248f3d1a3e1a940348067007a01ac0368031072204b44c791330fa21f5c3e488570a5e485cae884af226a07ac0f48f950ad6268c043913126621adc2a78d1d261d1f3615d8573225201348918401008e0484069804b20fa012479e8d1f0d4a00f445595231d7600c409687cd095e351443081eb03d21efc043905719aa08fc6d047cd809a448c0248f3d0802011c09080d3072244cc6a587cd2ba23e542b589a32262153c500916f12b1352e02496171e7922ae02691230802011c09080d3009641f40248f3d1156415c0f488671d75347e15d85732fba011c02697911872352c023804d2f2230e44a18991009641f402681d11a3d352e4a18373132124de49b8393134933a62da85b7141d0aee15d804d008e160424b49e59442250c0e8899092cb5f7451a490f83323f2a192c9a912ea074449442bb8ae60c944b28047009a5e4421c85bf1982187415d89d91416286c4bb870b248227ea15dccc1008e01342b985bf0c3a0c944b2875b2f2210e434a82bb14061a942ce803513ca0fb66a5890712160fb448749e580d24bac2b98047009233a481c89c382ce270a4b2c047009a5e4421c869505763304501806900925f7451a859d006a4bac4f98919207233a46bc88b927550c96660804d13de1dcc1b4857300d2019c023806b00da16fcbc8861d084e197421c97dd12ee0c944f288df24c24a9c4b28035248e36369e6930e93cb4b343bc871513c90c964ea89c91382271403a87130d164b3438586690982237c9dd85ef230a49841a482b5064a5544a00899892cb36444ea4573940615cc6c6897a8ae70134023888d14061e0c3c3896500d2019c3cc81990ae628142b38d9c8ae701a403381990eb601340238049000606a424c80350cba30e42b98dbb00be36e43d04dbb91e6240c477870d094e26ea6dcc01b00320074035815d02ce05a46b941a9809a011c0d44d9d803600640238049122a017c3d0830902b935e600d8019254525968b889648aff15fc9f249659af2280c516879d0f0e1e0c6ce891900d2019c0238049033225926cec04d008e129c0d489d49b2325dc4f99335141236362b880ba9af3280c2c0804d008e1e6c3cc89ef146a288496688df24c225dc4f98cc113aa4cd450484392f21352e48a8cc112052896026804b144a1a6c9e04d3f8af6276268fc9ef144133fe936859e90a30134023804910a133a602380490f3233aa101c6a500ce01ac12e829d040509eea9d835904f60e622acc4390ab2058c2b04ce182b657ba3b3c71b0ecd2c5e96a8b1699bf5ea43b14cd987f2248a65ac9b10bca0f2c9208d750e1633145dc48a18d1a2282657cac12b691aa635483c31a09311e1098c04841b0834159499d99421c222ebc0b50bad0bce023804d13390b5616283612cce06e417982d50e7250fa453c71d114d311638d829d26aa33a491a863119bd2196b2a88650f9d229e2b388a6980b10bc340865e91431c6c0e888a08bcb60e42c18bb0888733642f24059964e2624588834b12da110c623834906de60c460280590b1a1a1c94784a1188623942b187ab0b6214a422e80c323220242221c443162101664c48b1127ba311402c8443188d01661a58058988f0d2c5a34c459622110c4c48c05164e0df43ce8bd288870d2c2214c438b1a512a602c8e916952f4e1cc9128967f04fc18f4b1193122c44c188bc8962328bc5938989028e15c48c88ba921422d62517c4392c2126261a68351129e262422e8b06931360c458a8b27069a0d442b5830108862c42474cb153105221e58a8b4a904f19d4154977b033e094a3f5c6bd08dd110e3f58443103f339c59044d792da0d344a744438ae205e411082130eae10e45cc86950cea110c5898abf12da28bc26b81470b02) (ReplayFast.packedGroup 6 0x2692030c04d00964f0201ac76b009a012c4da894313220afc38b838d290a238c470880f1a4e00a49e089e480531a3c13783a70609007600c9664803726d4032856729ee268200cc019015600742b1802903d2048200cc203015600742b1802903d200d405d877300ce006c00c806b0f3a10bc03082b3043e1a8c414406186c202d493f943100c1080e055801d0ac600a40f48681006907a6101803c805300740558029129e056c4ac85670aca25b48be895280530ab400e80ab005204866608035806a056c4da856b133100a605d87730f3a00f4033806d097a0074035802902421a8c159927f065a021a090c42f009a011c4a5849f136a26c40d489a90b021c343438665303d00a621780bb007a1284026804b0d36252c2fd89b5136206a43008ca8803b051c05d803d00ce0134025804700da0dc40f482ad06be505497188e724e20aec00e84bd085e1a6c2ff849f0e225d7a00ec773009a00741aa812100521424195811513c10d7e0a380bb12da1f2c4794355843e0aa434b9382857702ec510896106aa2442156d3e70155080e3b7932b2ec21b1436141e983d202ac05d814708da0cac2c085632b7e01a4033806b00da4e5401a91a1129107a61b080ab0ac656fc0a380bb0ee607a40018a2d272a00d4b86802883d302ac4a883610ac656fc01e806900ce01ac0be80b5006a120423b87570aaa53dc3578cd31b0e1cf440441e3a4c25542055c1e903c616040a380bb0ee601a4033804b00d601b410180ab121633fc48892cd11be222c93089190a8e0d7c214964d1205080e2c081470176153c0ad88ff06e211b448c820325c6239cbfa896e840750542bb88f283d301a4033819903c602ec3b98047009207a42a7815b07321e820f4c1e300d2019c035806d015607a4101806b00ce0124034804700da35b43ac80bb0ee600f424084772072197c55b82ad0cfa1e72101c0bb0ee600f40258cff0b0212844018c4306121a2c2d78cc11402269c4e441e986fa02ea0f1c1470176011c02481e912a25a740b482bb06fa012405d803d094201340f1851f04061c542ca97d083c702ec2c68049008e078cb4e803d01761dcc2be8bbf0e7647ca101c0bb007a12844ee859330424b420f4c0bb03d20ddc47b41e981761dcc0f4890b02b60aec1cc8202857700f42ba8553153e1b0a101c04d009244bc79b911f09e6464448341e9828e02ec5bc8977120d053e0a784bc8177080c01e82bb017607a436189d9153e159421c8a0a83d302ec15d820303d2111450541e98ace45c451a40bb8576080c05d803d09420134023962307da282c21986c313b21b443cd8a3503d219b42c184c1079646bc1a480a32ea110ce10183ed141600f415d84a1009a011c02484b1085e28c48d989470af625dc4fd858309823d4c8a484ef0dcd0fb69ca82bb840602ec01e82bb0f3628d42c084a1198227642b5928d19822764336856b254e271c5e08a0b171e26e215dc03d04062894033806d097a0aec2bf8a348577080c51885e1007a128433282bb10d6286c38597e50c0622d4459884f254e172c9e683c30ac6175a15dc06b00da0aea179c04d00961b2c30b420387da02ec3cc803d00d2019c026801b0032011c024806b00da12f41798441111a1a7c3c3815d0406066402f88ef056602d448a829d08990fb605d879900ce00f403684bd07231a7c64741a989ae06a41a589b4865b26c414e89288407012c023821f052d06a61a884d68243013402584f4817702ec10181a9007a0484bee84b1009a011c446839f0ac61d54250871f042a41142c08477065a14a439f86b504260e444f989dd039a01d21c8c047009a0e7c44686a507220fb447a89d487db1d3c1b4804d008e223439283ed301a283c4e29335085219b4920887f10fa190437292e322ee24da1c8c06900ce01ac0368a09261e27043d3891a865b01a4033806b00da0cb42d4888524c24a9c1c893351b1a28221c8c9d5279a2712196c9f313ba10cc03a42038352048410184df1145080e0d4871f270107364e3928c835312bc090c725007a019c035806d02420e7c0e684bd2566288451689f300020f6c0d48a16839b0134023888d073e048401e84a109625f744ea89f3141200d499a85830f5d06a63138603072104864bb8121039a01d42b581a8839b1c7c090872500d601b466089eb07b600049c34121807a01340238203111a01247ab804d229613cc25084ef0b52221495393cd24c201a40e68d630e4a011c0908067009601ac036832d096214bc500930f0c3a27da297c5a9110a4984219958b02fe240a196ca05122a05fcac542038eb6159c1018d63042a166c01a8cc114090aee1ed8626840700f4034804d009253f49d541cd809a012461940bb83d200f405d8a0b259628d40e682030ace01348a580491eae12842c184ef08660f6c4ec42038ace01348a580491eae128450d93cd11ae1eac4bb89fb0b06350a0e6d2cb017615ec4ec8203039a25c468984ae839b00f4033806d065a4b2c51a870d057602ec505852f007a12842bd975513b20f0c0e692da8a5f187415d44f58c22185a257c03d00ce01b4196c57b09790aee05d92cb1a7e080e51a8a0b0ace286c9e688cd25224cd40f4c97713f502ee05d8965007a02ec25889d90ad615c40d4c03d00d253f481c40bba72a00f424084390eae019c03684bd1462))) (q (ReplayFast.packedGroup 6 0xb0436d87412d06120cb02808a89eb1c7c3aa8cfb0cfe1cfc68a86232ad6273c09f93aa88af0e7c38f86a109ea1cfc68a8623063a115a27ac39f0e3e1a8429c853708af0aac16086db0e820b6625b844c85830d5425b80c7058245ac6c7428989ea01fc22b405b8d424d9c2cd839f0e3e1e3c1b485810eaa0bcc67d805b07860b64328873f1a2a174c651828919d6333c3cf8003174e19f45d842d994ea29dc53e93350aca129c214866710b5016e17982d9135238cc300868314ea29dc02d8a7c8d0738cc30082d913521c7c3aa8cfb05e61a0c5d08ba70aca129c61682d08d070bcc220868316a22ec408d84a71e02030c7a6468385e6016c33ec71f16ae4cd408d88792a2a46d49208bc48ca314a40008b57174e2ec441891bb266918be8da8ba88bfb45e44e884e28a4f159c31744738bfa0e6c56e8527147611cc56985950ca245c456d92a92266237c953879d0cfa2b442bd8d308ca328ec2fe8add08e62b4c29386510bfa2b7438a85950ef223943f988df254e1a0c8b88ada8d0717f456e867d15a2236c0a39509158519f62fe8add25b615ac48d870d06022b5c5598d1315b119462fe859f08e711cc2cb8ad50bfa2b7429384c70a6245c456e8adb1346514c56844738bfa0e6c56e8527147611cc3ab8d030b262b52239c7230bfa2b7429384c70a62369449189ff0ee20f7c4f18b9308e626a22fec5fd0c830e54b0045fdb0622b5456985830c5a2b64320879515b6199431a85fc8c831904568871f14761a7c3c7862d15b20004c188ad515a6160c3aa874317964acc56d85670ca22334948958b028e15ecc0a893d03951946c188ad515b65f841ed8ad68c8318b456c983115aa18d4569462d872a4112221c601088517f6568842f0bfa185e2508db08bfb159c636980d06a22b5c8d08ab28bdf13042c785ee8a4f149c4df45fb84425a9a0a7c69b2d5900960128021015a053a21dc2250876197a2ecc1f12d360e9cb5045c9894e161c2d791ab232d16a608181728b471a1c2c284a7289509f613e82528a2f167c28b97908aff355c2be8b2d074e3f6c2d28fd48afb3fac7f485a51fdd07a63d184cf1506326c16283f303d1074e07081d28aef4cfc40d94288aeb411433a8bd107290db61a6836d053a15d441f83ac8aeb0d3449a45738d26362a2adc6530c96038404d455585720d2c1c34553853a021a2a7cc5d26d1006600c899c88bb006422e40ed803203b22a2c0190ca1096e00c825a8a6b00646ca45338032156a297c0191a7514b600c8d7a86070064181451d80321ec2284c019100113d600c8d2089bf006442a401f8032007a26bc0191aed12be00c8534893f006429944818032151222bc0191519113600c877e8123006404842ab80320aaa21ac019086910ce00c89ca85db006417644318032115a073c01901cd10b600c8430881700642ec42bd80320af21f6c019198d030600c80c0839f00640e74365803227321afc019081500ee00c803a801b0064006435580322d02196c019108d0c9600c8cd085e7006444042bb8032332a156c01919250a2e00c862c84df006465642638032331212fc0191949080e00c8ca083d3006464c41a98032325a0c5c0191921053e00c8c868243006463e40bb803231ba055c01918cd020e00c92be80e7006462d406d8032314a035c019146501a600c88c680cf006451440618032287a016c0190059012600c8082808f562c2a3842900e900f601a91b514dd00d63ad869f0e3e018401e94bf26ce011c01a806500922992032c01924da50fc1fc828b03b61cdc28e84d319e9012601e86650d3e1d6c0308047297e0e4c5308bc1119a4a441b480490c7e230cc188a66809319944db804880c329bc2ce859b14ca299c0308a6307960d44024406194de00f4023804d8eaa3152025c52d0b5900f62b3803d0b36299a023ca390d3e012c0238a628097129c4dd870d0093000c526404784be323c530403d8ad6159c531844514cd00d634f8755297e0e4c530834d14d6199462a8a63094e15ac64488d510be225416886010b922ffc71984272a3500767ed8d5d1fa9006e0c58ee0803345c40248019007a01a451094fd0096246200cc01b017600640248047064200740d4870d132a0ae401a898480931a6c030404780d200f4a7e80bb009a01943868351008e23dc1bb964506ca245414c89ef122245bc481927f11fd011e05d80190ee600f402380490ce233ac025879d05e62612032c069007a53f400d80bb00321dcc023804911e633ac025879d05e62582025c0bb00321dcc01e804b008e012467588510f3a1b2c03985e31dd237940bf8f5c803b00742168960806b1c4cb1f401d8ace15ac4ac88db12a5006e00e8065003602ec025804706d21dac35182968037019400d803d00ce0d8401a929480cf1a5436140358c9e019c035806d0d7a053a00dc065003a02ec3b9804b008e006c1cc82968037019400e8019017600d44da8061003500d60558717057e00d44a18421107624cc46d892c806b085ca42834d006902ae4c88925084220bc4bf86650cda263460c897880cb007405d8773007a012c02382130ca60d8410f876b072e00d40328975124a0d3488090731c362efc131909c80cb02ec38b801d0426194c10f80350ed6018400d834d057e54a4a42868b1275006e05d801b064a26a493a925b2d76) (q (ReplayFast.packedGroup 6 0x4b4018804119fa1f5c90b805321aa36dc0f681f703f6415483b90ad2236067c2f8848d0482121c13b865e80a7029c79880411d6600c409681a9221e0304885840d0fae485c04784ef220e13ac6b5900100a6021c0fc81eb023d023e0d4910f018235ac800808f1c42029c7988eb301e607cc3e887dd0ea205fc33e40c1814e06a48878f31026e441c2778eb301ee400407580f3025a01043db80c12206214c4b54137811e06a40538f311d6611ec659971b119103de04781a9221e3acc0538f310a56100c88388c908f65c6a047c1a9221e079c88c85a52216023c20180f6811f06a488781e722321694885847901c2168488a9001014e32cc7988eb301e604b4018804108fe1214883851f05020fa41f2896b0bc20ecc881841b08b6030458b9581011e1e943378f8b0fba04dc3a84281814e3cc475980f3025a214a060c41b0181079e0d4910f03ce1034100c4832215079e0d48483221640046b5816301ba3e2c0b68d9b078a080475980a71e62219c060c1e7018204fc0244201814e3cc4759812d2206112423141f3814e5e7479841a9835240020e9c10302b906a60d4960d1c423acc0538f312bfa038c6cb8d9a83532ff4800405382da014a09bc0a71e6233f42419555090a44644a6818f220104d64648eb2823f446c8b5907681e3057c7c540a7a00203c467780a7221e442c2d2911881ef11fc88340f199fa0922053c5072002029c0788d9b01ae33bc88540f1a00205b46778d6a814f443c0538d9b026a3e2c75980f503a6435409b80f1220e011420187b703ee07cc856823f20a903c609a8f8b01ea400407181d321aa04dc09c848f01ee14543db81e703f6284c88d40a783a643548878137026a3e2c8008139023e441c07b906101e23acc23d910b08c6112488180a701821eda08fc1d321aa443c09b8403005e011408f92170fae04d47c594a51d65047e09a8f8b0112074c86a9001027207dc0fd80c1215a446c08f81a92215074e67e8518826b1ddc800411f876a440a060d0d503e6030482a40f7881a036e23d910a811f03ac25e808f1b3600bc23f9107090644642798485008233f407b8183023e1f8c06d90d50d92021c09a80d52202201c0e986c1223504d61d2808681b7137c034911b010e07e4100408f811e036c06580db026a19d48c781350cea036c800816d2b8a13a209ac21f19fa2862060d0d519fa07b40fb81fb20ee42b4140911a814f011428a848f220d014e8858d9b027e03a44268053223634e40608135220d014e6cd910b00d2029c426910b1b3601a48838053083a04d688184490a05014e8838eb3221e442c6cd80d7005e04d43f2841708964454029867d82c63e2a029c7c300a6366a20bc7c32216035cb098f8b02c635aa053c84d0f86035c20b8413221e440c22488ad014d0a06bc494fb050119560338bfe8ca304d4018840d0fed118e23194a48c5f1a941e445e580c21c220ffc1ff00d5172675b8e5d030239322a1cc51031b06340c381831ba106366ee818d1db513d628c9378899b262cb4d445791aa238c3e392b6862f0c5c1d5444f8aca1722082c10500590b064748886850736bc0ed802d02ae35c213cc35b2cc107a626682cb0e1106d65f9943f1819068e1178157068502a65e280a900b609e45ce40a9836a2f1438f8395208d019630e870280b711043aa80a903460b045ac828300ca2ea402d8bc5094e1c7c67d8a7f02363bf40618f4880b71e6402d4065858202a40d187270d421e4c141805b08ae01944d4844f176610e446097591ffa07a4588444f894e199c21485650b5e222442f8895089e5f9416883c31a0a2eea22bc0a9036a016a141c2c1015229fc2c39831176502f60918359079202f4141865485831e5402d427b8bca2e9a0d1c05b0152068c0dac7990f2a2f120d1d83100b61e540548bb30c6a16745d440a980b61e6435081b50b0252fc1b480a914fa00d4001948b149d02a60da85870152129cc1c8bb0815306d416085810d4252fc1b480a9174e2d3ca458003161102a60da858700b61d6c2c0871f0d4252fc2b5866d00ca26a4054875f0eca1c3422b81e9034502a62c38581297e1c7c2b5875511aa235c44a87ab0b6614a40548bb105a227fc300827b13c60bba054c581088245d4c1c843912421a143bb80fb13160d64460978f079202a20dac56b058206d42cd859d174e2e840e6c4a703990d8e253856b0cda1fb20dac6a1297e0da42b582c10cda0d8c0da863b0fda235c46c84a90946129c3d587ad135e26ac2d683ab06260c4443841b58e3e15ac16086a10eaa13d45d38d7504c62ee49e6980d119a128494887df0c462ec40da84290a8635c425f80188c47133cba9801889eb0d442b5875b094e16bc44289c70006115e5888b0a86c715ac3368b57094e1fb4c06835116a6098c57b42c180b61e642b5866d30620b045d881a314ee129c1a8858b0fd90b0631a8cb483472ec40018b0a8117138ca8f84e880b71a849b3839f0b36016c0458a6114ea29dc53c93350aca1c743a784c110f221f44c088d7149e4f341b18a7e8117016c35093670b360e7c2c0808b174618bc5d08565301a129c2ba8ba68117016c35093670b36022c5a8811b073e1c7c3508755088233ec7808ccf01c601ec06380eb009e068a045c635073e1a8438f878f06d24d9c2c0867d08ae13d429c85370556) (ReplayFast.packedGroup 6 0x6446f341879ec237a40c38fee87ff569cb12819e87d748842fe41dd881a58d2060c61900fe01ec34e895f095e0fac0ed802c81271a8c04940bd8292159c2c3834d07fd00d605e8b83006a07745c24035806a2e043cc803517021c7c33a8693017a2e0c5e6857506b6014c174835115f902f601a97df170100d622d8b85006a118c534845b170a02f434c80350b3a2dac31a8b6101822e0c49885670812323c5a940c1806a116c5c2859d16d618d4bf88b60817b116c5c286a50e3e02f406084652ad261341cf8b6b0002049c9d58d390e851196478845b170a1c7c000873e818302f435280c108b62e14b0392eb0332021cc2680dd053a2b24350977b239609446b183610e8d02f653480350b02116c5c287550f0e1e545c18931017a00040018afd27260d4446c87ad1a5e2b2423287ed094e31545b044658ac6159c2308b7488c7166c5ba40bd88b658045c2403588b62e1410a80350f2a2e0a01ac45b170a1a94332871f006a570c2318b7508ca50b45a9834d18c22d842b584a70c761fb446b858b0f562dac2d984cf22ea464429485210eee03ec0b480bc88cb118c5ba845b170a1c7cae18ce10729118e22d8b85006a1c7c33285670b0e10245a9942d159214041c88b6088b707748b88b82887f0df448e41dd83ba2d4c21f8b7508b3056c517443f8b0a10fc5b088cf248e59d4534443f8ace16140ee8b530ee629a421f837d13cd10fe445814727a615120eec45b16c211643868afd00062e0437286df14d2163421f838916ea1de40ee817911be051cb31445b94d210fc22e8b7488b34b6c466917f14d2163421f838928665fd45ba8ac917021d5c21c8b9883bb53dc26485712c2214dc0ee444ba31202d419144498b3a49921d9c6b30d7e197a018c12d00610ba602482e92ce601241748d61140e45ca174c2c305d21a4c17a80490562113433a957285d30b0c17c82e9047e05ca174c2c305f20ba4118917285d30b0c17c82f500921d6419e846506ba0ba41d984490a1e1a545c584990b7e112c21b95d51a45112e3ac82c30a1e4932224c04918760ece16183b2886b1cd438442e985860ba41d9c2f9076608fc0be43b385860bd43ac83b285d301241748c3a81a30344b0c40e18eb211e40708c77040110761d18ff888371d64156822f005901260248107863a1bb2024c04906361bb2024c4b7096a0122018c0410062041a171cebb05c6415a20cc4332ce5105e1e18c3088271c7c3cc971c88073704aea418d831a063c0c881891b91018e97b839f00c50fe61cf8b2887d355746b9428f851a58e414743e5843e095c3238dbe85170a2c1118345033e05b41f2814125350f96b03819e876b04fc688428b82be067e0cf81b782b60a2a0cfc1b7044645c4ba88137033e1274237879d076a40f20dbc22322e25d4409b879d036d0ed6a7f921e87671cd40088708833f088ca98825107ca576c1a2819f02c604fc8608365063d067e111953104a20f94aed8345076604dcba886a722e211bc3ce835d2bb627fc1f48091242a067cab0801107690fa60ad875913fe06dc048801109ca17d4560968508b21e0442143e584465d441f2813722e21e7417543e5826e088cba891710f3a35541a2829502c6138a1e0c72123950ed63908b3a8767088ca9883b3026e5d443539171093a11bc5bf879d1be50ece09b82232ea21a9c8b8849d08de54c412887590412108c313872107661e74a7483f901221d0caed80110be90ece21195de826f1c7c11182512a6211bc24e86a72ea20ecc1da8345026e4a64a86878d0e725a143ac83c10372369463d879f0daa4e4462543c581e62dca09bc46f0f1a088c128953122e21a9cba883b3076a0d1494c950d035a1d641e296850bfe1cdc1048be9026e0f94b4286010eb2158c2a881630dda36941f482270afd0fa62ec83e914b62a3c54c8aab150e0d441e543e98c1a12946f3829d14465a7a1e2c46f04460944a98849d0d4e5d441d983b5068a4a641e295550186126a1f2c7371b5a13a21e2c46f04460944a98849d0d4e5d441d983b5078a0824313895b083212521e2c17d0eb21c2426c874487831d640ab85e4876b0cec16187ff1afe05ca1d9d72d27b50e96c2c985d17e10b4e208886e850316d42db8be084ef10ccbb8424d8c06101211dc5650b45080634a809a808b0f040164043808a010c84040c1827e03020fec7570c4507ee34b882683ef0dcc62241f38eb219320f6c3211a79042638b810881ef0b1c07b402586c20092049cc69012507a63ad8988829f00ac0a741e783fa341a0bfc75505a504de37f8512826b196c2ad41258eb207a208fc5312a6904261c18caa81fb32f463140f78af610d2078c4ff09b5037e11d86ae81b71d6465340d788260492069c5370a720122067c157005903060a091ac814f037c126400d9aaa1bec0068740811f048c09384d301fa27f2029d0010352443c0538f31011e32cc277910700a6123c71040538352443c0538f31011e13bc8838cb300a6034c06d408f80a6029c798808f01823884067817f01e2366a060c0530352443c060815f02c6366c88a80d72216120c2d091188183023c0d480a71e623e2c0c19119018205b42418d6a8183014c6cd80d70401023e05381351e61014e0538f311d6603cc09681090352443c0538f31011e13bc88380c12216169488c840d1d66))))) (q (q (q (ReplayFast.packedGroup 6 0x10e43438603071a0b5e03a82d70ac6583c539814721410e3627591910ac64f3461888d51092495a18dcb9b05e22e5c1558b9f0d5e0ddc18d88df11ca4a9c3f993cd0ac65f845ca8439232258445398075028e154218dc675071a3424c0284731352087c96e8c4f29bd0bc61558b9f0d5e0c6c583870d19ce0ddcb228b9b00de06b4a3e8815102e45fc46982f0875f16142b3897c8637338c1558b9f0e2e1abc4d4831b280e344c3008b9b0cca43e492d840508e6071c14c86a3043e4c8a18dc2ab06ee2e7a178c7610c522042155c2f10556104c5ca42ab94e60c6c03a858b0e3e1abc155856717361e6482282f306d22e5c9e6980d11aa233446b88d9112e4b7c94887ab0f5a230c02595270c6e14a42958d150cfe1cfc18689a90c020eac1d787190bce497c1a880d913590c6e155844917350bc65cd82ab80061abc583939311b21eb4539981d169908be1788b3704c60bc459b831b0e8e0c745da834d18261c2c33491db11aa233444b91b1045e0f0c2e881ad16fa187c8de821306c219d41548252845f1d1c18e8bb5069a101c60991db119a46c446a885f0cd20c6c1788b37097a1cdc29b853916fa08bc30f91bd17be0e9434b82ab0c7e212c1b085bb2c85101e18e8bb50e8e0d3417884f3166d0c761788b37063a0b0cbe2431d85e22cdc1ab831b04524e74b21816706c90c6e17885be850b323c142927e85e31d1c1a8831b06b6101c60e939300a6234c1788d2716fa2a749fb831c880f5b843a382cf063615145ef866d06a21c343b088d311b2205c3d68b7d06830c3ca3e83a9035a0a6413c431b8ab60c6a18ed3d117f50c6e18d830f16f90c6e3a38351176a09a465f42e7856e0b9a117c747176a0d34b8b861e845b028cb2d40ff845a5a4c1a183410ca608bc165864280c7018c4fa80fe85bf101c2f6426b8d26106212fc32500b103de5ed85670d8502be508834b172100ee2bd867305ea00ec38080f7015e1ae40decc6902f506e61ce896882871d3c15f876e81cf1c1c8a08060813f016c5cd403f837a039a004c6230e5e1cec01f859f00120d7404f4009807e2424311859f0e5e1cec00485090342050c49e848f249a325428c414385b2167c04f85190cb2145a04fc57b097a49341318ac0807f1cbc3aa803f127a05bc0b1831d25d6581c04f89f9093a427c0dc8060813f05bc1284095824245ca01fc7870eaa188c39793c9007e027c04a825f19ed0256383836105f205cc0dc809500c100fe1b088890f0e4f2418e808f0f061e643aa831b059e188c397873b0e720c3428587070b52322c17c817312ba000c0dc8cbd2fee02e40b2826b0fb600fc66182df110201c4735900f200617dc0a1488191023122285c78727921ce4a0387830eaa188c397873b19ee27e4163825102e65fdc651868109ca2b04285897291131e0c3aa872f19a6222405980ad089a171400c48898e0e364a25ac1f51d310b6625a82d88dd3008c01386e88d1b1a3438d9352903f45c440f40a9a2e202a2160d171058101668b88058910f45c457f41eda2e207b2440d17118d521be8b88cf890c345c459340e5a2e203921d2d1710749117e8b8845e821b45c4086482da2e220b242dd17123a5215e8b8969e90ab45c4b3c4853a2e24dfa428d17118f121368b89328908f45c49904843a2e24cb2418d171144d20ae8b88c26905345c44e94827a2e22e2240dd17116b120268b88b7a900f45c45b84803a2e22ba2400d171157d1fde8b88a908fdb45c457347e5a2e227c23eed17113d91f668b88a488fa345c453747cda2e22ea23e3d17116251ec68b88a9a8f4f45c45d947a5a2e22fe23d1d171182d1e868b88b468f3b45c4557479ba2e22b323cbd17114fd1e568b88aa88f1b45c45554781a2e2300a3bfd17118151dde8b88bc88ee345c4603476fa2e22e323afd17115e51d6e8b88bf08ea345c4617474fa2e22f123a3d171183d1c968b88c1a8e2345c46144703a2e228aa376d17116051b9e8b88b4a8db345c452e46d5a2e22caa368d17116691b268b88b428d8745c45f646c1a2e22b8a35ed17115111aee8b88bdc8d6f45c45b246b5a2e22c82357d17117391a868b88bea8d3345c46084683a2e22a8a33ed17115d9197e8b88be48caf45c459e464da2e22eea313c0d52609188e39d94f68c1b234409285ff8592096a2fbc1f903d641ea2fac5f51e5604b475645f5826235422f8d53b02de4f4209cc13902fe036c1cc4467a2e2119a2f2c1fd07e6326a2f0c34b061e539c8de45d98e2e50822dfcc1d00062cda20ec41d1fad081610287fe8b7b1aec12b45b78d3e30122dac79f239916ce8aa87872249168e16f80b88aaf32042ab41a1913e06841be8b388b231bec39a82f48aff33dc17a455b95ea4892243c599090d15462c58c008a9b0afc0e8868d247102ae192974702b6153405545438e42053a126c713049914863008513861a2832062c0c50bed143e15c86ee8a070d2c0a4836f11b913fe34b86d889e70d8402944ef82de138a26fd1a9305d136e15f8375098216440a4943b0fde195a26ac6a1284a0052269c0d309c512f627284af802213a20edc1db00c112961b0817a891b016c23944878e4e13540fe4485816a09d2232c263181d118e1318aa0803716f42a1801b1bc1026694f80dd01961a7c04c972e88b71a8491e4409877600b20c8cfd11fb6) (q (ReplayFast.packedGroup 6 0x14a499d95c307aa03340e68b1a811f151438f875907260514a47940b22c6023c97580b302ce0cecb12870916ba257467684d917ea1e1c10685872d3239dc6fc8d971df902ce1c9940b011e0d24a6a918b041e02cc0b9420d94a2296c31a8a5281670e4c05995a7047e083463f852b14b2293452d8a3710ca295a0cfc34905ae0e4c1a482d71b5e0bc4a6a918b0176083c0cf95a70a7a1472107c5450e3e03343c3878b1ac61cfc3a185b92676100c107852b1b590bc61a482d70e3e1d640b381630676067c3848b5d019a1e1c45c89d10e86021c3cf82a12742216216bc2230686059c0b184f3074109263ac828b033e059c05d853d003a09246b196a914b5091694c969d07fe091213dd7e9051509d613a80170a8a36bc1a8827b0ace0b5c05c8a5b06ea161cc0b93f105e216741998b290f0e4b0a199cf5702360fe2178c40713fe2ca216bc275002e151413d856706a2358c16b8a5105e20e4c51b85010b02160c1f589ff14a50b5e00b82751b5e15146b1827b0ace0d442c381cd15f20dd4c0b93f105ae0bc694d944885af09ec2c3856706a209d40e68af906ea605c6b1871f05ae1e1c4ff840700e90b5e3a1879f199d0ace2d99158839b161c2b381cc84f709d400b81e906a2361452a8afb166615ac253837504f6605c28080c315720e4c892427b9ac60d440f48a550b160fac08e8b2484eb0d9400b42598b3a126a12bc37706fa29320f4c01706920eba066c30914b5005e1a680cd0006098c0f480170eae53dc26485710a52139c8b6950b09ba58442c0814704ae2e64239980111ca1eac2d685b10ad612849ee82aa84af29f45ab857121424f445d34017869a03341318257175a000c5d881e9002e09642c08b910fd2131c155811f0ad626a42ad927484b3095c1a680cd04c62eb438580031762096496d93cd0556158cb844259869a095c57781e884af07a40668003069a095c2bd82ab04b2268c1bb8b5684b307a412b82590b0a13ac0f4834d0af60aac9239805259a34dc4d44259869a095c2bd81e9019a098ca6f825884af07a4066826300060d3412b93d129be5c2412cc2ab248e60145a982d7169d095e5dc85852fc223348bf8b6283d30d3400b80cd04c62ef40018bc70692095c9e688d70f561fa40f482ab037a2b3a12bc5630ad6159c155822f016a359429a87eb183107a600b834d019a000c5e383490fd20aac2b581e9161e08ba0f4c003178e098c5de87e9055606f4239856b0e164ad4466929111aa217c33493351756095c0518259094207a4a71425984c62ef43858003178e1fa415592b511aa225c33a88ed053207a438586692146172c0d6860105f60be412c943f061a0ad410989a90d1a2d6a12bc42908a607a61e195b4837b15ac38592b511aa217c3348675043e590c1548c4f0146094c1178451035a12841789330813f19a414e947f1a3626a200bc017069a027c155805b0c59027e00b86750d261d540668349016a15ec0de84e304ea36d4a7f96c6802f07a4066834d14fa005c04f82b30665027e13d8ba70942027c1558257066760c45d84257a4821c2c12b409f8d0202d42fe401783d20d34066834908ae12841998bb10ace027c8d08bb9002e1a043aa869f18aa16742a7409f813e19020fec3f303f9115e53e82b317620cce2b884868567161c2b3980d04af098c5dc41bd816a17ec2bd81bd00c107a600180cd86a20d341a4874b03d217dc6ba866508ae0aac2148569066611cc344829d0dba1ab44dd88b511661b8c36f86e106161c2c91a926110ba22a433d85492cb6538c109862101460f0c12b8c2b0c260acc30089a9019a604465894c312550cce1a6835103d2115c15585f71aea016c16085850665115e22b8b150eaa02d434085f71aea19941a6835103d2159c62a8a4f08e6161c344829d027a12842fec57b2d61115e22b85f70ee60d341a881e91212159c62a857b1a69115e1a684730bee35d4332835103d2159c2c28457112a10bc30b96fc8bef0d341a881e9069217dc16085670b0a17f458380b52e1a11ccc00888b028e15ec0bd45fd8bee0b041a6835103d2268c1bb8af68bef1fa41a6835103d2293c2fb82ab00b65f0c3208b088bef0bcc18545e78006151211ac909179608d22f1c69b276d17460df80d28b7f014c79487871e5916ee1548697193e1cac425434f89d6046c462426984d2237c1a7947125ae467a295c2230cf61884918965e8a2f16142c487a48a17159c8984017816a4a54bd28017035a0f0c8514509a4c24a9c29344fb8006218226ac4d508dd13e61ae97cb06b113ce1ad93c921820fa20c2cf5f1fa206146f3449d80061b6220cc35705d1101e2c5954e875f15c419241e983d22c2a1c6c56b0a0216044ff431b8ad62ae455e858703990c2e386870b16190bc6300877485af0b5c3b987150b1206843bc42d78556237c93082d705e24cd43d342f185ae1e5c35282d701521ddc2ca881b02361c5447092e91a4e238c44b830b05e21b8ca0c94f686171a94054877710360e3c08d84eb0ae217f41cc8f3685e3132435280a90eee0e3c2ca811b0e2a0aac335856329ee139c29483c3158213ec27c85cb13de1bc44d485e306150b5e46f92a712360aae5a686af05562e7c38b82f1172e1c2c18d83af172a10e41c689a913260b5a1c6c6af05562e7c38b82f1172e1c2c18d83af172a) (ReplayFast.packedGroup 6 0xaaa018c0f3008200c41d0808501b60e8c04387391fba32348fb81ef1f7636fca864041808200c41d0808501b60e8c043800902f903ce01883a1010a010406d83a31dd63994079813110cd01061d0803101e601040968fcf03f2014c39c8ffe825b0e8401880f3008202141d18087191a3bac7328fdb03ae1ce439d8fdd083a47dc0f784ed1f7630dca8682cf1b7d03ce09683a3010e1ce439d80f31fb904b602987390e763ffc079c41108390106489808500620e8409d837502ba359c7e78eef1cd23ff406a804101e604b49be805309da1cec7fc415d8746021c7758e651fb61cec1e2841c82770214018813b1226359c7e78eef1cd23ff406a8041025a063c90b87e32b4104ee00983a303ae1f42098c1df0906059206dcd671f9e3bbc73480d500a61ce439d8fff083a07e46cf408980161e72042c17301f60d641d040518276036a018cfd120220e8439c900f03f21cec80486231ad203540178051192a43041218ef1008204c4313808501123d8c48b803107d20572018c051059e00c473542438742325444e423181d203746af41f78026014a02bc2e300a5002e18d833d10ae07dc44a878d0fb21a24bc786bd069a4b7c40787550d3e10bc1c885b70f2e015c12181c7016e5a1c3ca805d0c02002c250849904b20f7c69287f680bb19e42ed9407185608c4125886107a60174299434d86360cf442b81f7112a203c3c687d90d121a0c33187cf0d561e5430096b9038e015c3cb978f07221af20fbc821069a16041c681f719c21ec20fbc33d10aa1f442c0831b0f1a1f642c187f7075e33643ca871b10ca07dc99f86830c02501c36c43af838e49b4233438d869a20cc19e838d0f62160c32087f6871b1e5c2c0833d0fb21f4448688b686a31c7c1ca9734869b0d343cb8459069a1e5c18d878d06a2179c086435186361e3419e87d906a2140435e4351869a1e5c18d85e70f190d36419833d0fb20c6c3c680032b821b621a1c39326764fd219ec7d106361e3402686bd0cce1d5419e8727098e167408f892313fe369429884a70f2a0f7c4f18b930d0a1c6c221433d8fee013435e831b067a60c43d8433d8c6a1e32199c007098e514a18ec57b27a10c6e18d857484af12c412b431b88921fdc93287d108261ec434983910cea2114111835b06be1af423b8837067e4cd43ec878710f6610c96f860126aa552c3ca42ff94d64b7405c42f180261614284842111be4ec2174c0130a1223aa16bc69b0d910b362b88468856319b42b5887484fb0d5c029427591b2239c8cf42578eaa1e648228673085e13fa124c87f11b2149a047c013011e4fba11ac4ad0b5d086e00983ca841f508446482e6841b160422241fb82b64f4a0f4c4cf22ea2d540ddc1470ac64eca047d2873039005e33d8223059255740dd90a504fa5f12009c01703f615140fd808f03d20d440098147041e095c048820d0b0a22644d18b1e841b0d440f481fb0122083c047820c812315ac22f40138026023c48481e9002e1d641a4918b041e02442b1810d27a21bec21e8235199e03a4145420f83f6004c04781e9002e0d4418e8b2314be07345a4409183f6023c0f48351012208366c28b3306022952048c01722f60da41a4801315be36bca6a81fb0eb20d4432a809083f7005cb3280170026023c0f481fb13ea167c1b2890902c640f20fdc0170692468c0ab852e83630b0c9e482852f89023e00b808f00261d641a481b104524f4c0a9867505524a0c15641b1802e023c16180132f8902464d186fd16362be43348daa811f023c00980170692088c06680912bfa47340d8828b05521b340e7d6db2f89024633a80171b5e088c04787590692024439b81cf0eea03840fd82ac839f005c0098adf2f8a005c04780910e760d2411180cd00260b341d082af01a5024600b86751b5e088c04780130eb20d240e78091041a2b7cbe2815702ce0b2499d84090b790836b2181670605073e1a480170026023c0d881cf06060d24b21816727a1073e6d782230eb22b7cbe28157059251945c991c3005a0ef41d941b1844619d43ac8d2d06be3692047c349002e004c04781b10446033406981cf060506c615781b105d5073e0ab82231b5e1d640e782af05525f141649371005a0bfc1dd933a839f088c047975102ce067e9e88090819b0ac498b408f811e0a2c15494791b6a3554be2408f8cea088c69686950e462f32009c08f00261c7c3498799033d004e0e78017011e1d64932871f0f32411419e86930cea124c6c58349019a15140a982f30892004c094951f2556610c23b862501a6270c27441cf802e023c1a48302833f19d45e640cd85d207545e6864b2739023e00b871f011e02ce0e78b3a811f09d42b1801703d20d441a48545011e361452a8afb16660dd425380b30a02603455c8b2f2d2a0e4c1ec816305ae458c80340b386a207a40478a551666005c2a28d8504ea36bc1a485810b164a64592831b071a0a74091940b0491023e13a80170a8a36bc11183510692067c047955d068651240a3815702c600b42e291630166294452d8d63094e4cec10d83d5028a295cb8092988167005c2a2835104ea067c1a48223011e0d0caae8daf02ae00b42e29163028e158c2c380b30fbe011a059c349002e0d4413a8545033e023caae8daf04460d0c0ab802d2892158c38f887d2522235c44197e12a4e))) (q (ReplayFast.packedGroup 6 0x2e4006818111b21eb454c96f7303a0c34599853114f6138c27284650c02158c20b418b866236920c0c00d23b661b460783db17b50476808816f2261042e009800c81a3601405c407385863692006c18101a20da40c5878d02161c94039874f02921b0c8cb887f0fea064c088800d10fa360408e8750830315ec9e8800c81a30344039874f02161c940e5875112120dc47ca81490f1903463c681b700e61d3c1b7800d01a23fd4b00818081a30344006405780ae014a039c0730eb200340cd833b1b49075e2ce8cd88337066c0e5d601001906de72c800c8337066c03981470f1a062c08587250ea20df46c0887d0eba1514361419b80e6051c3c687590316042c392800d06ae0b0c0cd875106fa360443e875d098e0bd4361843528a5066e1618b5d001901ce006819b0e4e06dc3d08357058601ca0dbd17b03360e4c3af876f0316003418781b70f0e0d6c6d7918b29aa26ccb9983f30e22079401681d120da02b47e3893d048d06de0cd839f0019066e8bd83690f1a062c085872510621c0c3a88d810f561dbc1ce93d32ca21c5c12e87a111c2239c15b830f1a4e1eb418283072df207ac08982850d861594a9385af081a12a4409418f869616aa0c5c10b0e4a161c3c6410b821660e42c0800d099e062c3a88727017245d40a385c10bca1e820c5c10b0b1a1e320c0c7510f1a02e41c783991212015a085c00d0b2e042c3a8800d099e047c388878d03161d3c1c48d3311be466c0c0875f0d4645d40a384390eae02e4984872318aa063c24d876d01920fcc00c8058831f00341e4898b13fd062eb9c800c830300348ba81470302056c3a7418182161d442e1876e821700341cf8623087246448ba96010b321c9c267855902b605a41ca8ffd23e601640fe8266801b1dbc3c68771001a1d44085874f09b6062a085c00d0ea21dc408d810b0726063c1ba8180831f5dcc8e4940883033bc4a2887a1061e16d478f410b801a1d4438f810b0ee2162c08d875f0716063c38881d1033606044ed8787247e51220cdc00d0ea21d5467d418f8ebe0e2c006875102161dc408d819b0612166c39287870eaa06dc0c78f36836f1444bb9847c83371dc408d800d0ea21c7c2c5875519f6060677e814386b609ea085c00d0ea21dc40c0880d02360854184810b02863d5c38f971d0e4a063e2b283910d85050e28381291c3a009c0cb847b2c95042e00687510ee2060438f971d0e4a203410a83090d3e1d7c3aa811b0e2207440858bcb1e12323c2b286c2801b1dc40c7819b071e1dcc08d81432f820d5c9e98d59073a3ca4484800c82871dc42ca871d031e1d7ca1c88df23360e3c3b9874f02860cbc10c87250353051c166418f8336063cb78838f0ee21dcc08d839929ee45e44848f3c83371dc43d093f70b2a349c6cc418f8ee21c94197874f0452066c3d0939d028e063a0cdc71d27ee349c4709674831f1654a8490a90fde18dc0f1418bb0621c920c0c7710e3e1e343a780b92e3a136c392416b8ee6004c0444165806a02e43018013104d05767f48fb505b63fda097d6a12d360b7473b410baeca0ce43a040d182c64f4202bd011069200bc02b816301d247346da929b05e9015e75d834901a2015c16e90df076a4042068c00d00b2004c0688167016a04b489840d1801a3aec6d0901101a2437ca3c802e81a300bc68581332022058c89880d108821a0408787d70f8633543f08e272252555423c8a4481a30164009812c801b00bc1a480d1202200349ed40d1869200bc9e4955d06423aec00993db044613e479e80d120ae015cb4b810a81a31bec105936f0e0e5412017c08702ba3684097901100c644b468591cd197203748948e2701a21f043de87bf0f92059428a808701aa00bca46829b0ca2077428c8e5082cb44a4097901100c644b42d2913282bb04bc6959010825f04bc86f40cb869611ca010c021019504ee1ad817282632d1414b412d8d6a159436840f786ee23844738d270f5a0c141d481c705324ab2079d39513e903ae7d281811eb102164658c1d0b0e2ab2040c581036e27d2031d4ff00c614c439e873b02824bac36d80811afe583418f8003017202141308ae5148e0dd41a74085863e1cd4a8681a706c2475a031c73b0102018c38f8d1880c714c439d8141010a05ac0cc960d00f605840b7843d22f257bc03140858e7609740a092eb010e1cf404080852cda581cb0681a11b42389c00182a3226902160a092eb01020214b06828c810b0504b0240818102021449e81410e761cd439e83ef198606a4a1f8069142a05ac3cf889301d603cc0b0816f06ae0b7c21e80ef04e6177c0ed40f38d360c8c24d4081810a24f439d8735035214c40b580f301ee0aec0b78081017e588c2b6818a81ef01ec07595e1092e17b49c840f38e761cf404281a90a6203cc2f8816b0e6a24f40a091cd02c205bca7e82df087a578464e8d6304ca066c2238a8701ee072a079c14128f253f436d40db81d608c2042c73b010a4732059c585123d021607180e901d602141a487350e7a1b6c06d875501660e5407981630026000ca0382512e16201422386c281e7021407480e30e6a1cf406d8755069203cc4fc825081e7050426c82e081b703a40718349127a0e641ce875916764f4c16182290206055c8ea80db0522079c1df8d4681b70d2423740858f3e57f2020c81f0696) (q (ReplayFast.packedGroup 6 0x2ffc0008745008a0e840af83e4808b019c15280a1052e36b404b848f0089028613f916b2c550086006801d006251040a393c9292e1c7c34f80710f26160403e8223090631ec1e480b9052e03b4010409d80621c7c3ac944127921a7c0388793001a0dd4187809d01423f8c1e68519094e3bc408d859d00e902866bf815f02c604b4a3c8db521ae436c2d390d88137003404d88090d760dd418784a7013a435c2da9006813b030c63d8fe28137199400983fb11b21eb4c0e80998ff22d7a03ec0e500fa01e204ac0130ea501f603e8ac7011e200a03ec07d0d82129c3d7898680fb07340478ac480f3200455c81cd156901de94d93da80a3123c1fa8130806300c4028854480e355749ed82cb0859014638f805080631c7c0188051812a2cea018c16b288201c43cf8c7b104a1cec8e686331aae00c441b8071104a1e0c2c08759122e1cec39c80512aba00743b9800d0ac602240d183430bea39a47ff8085007a019c01680c507aa17ac46b80fd07ba1eac7818235261a07d44338f04806301c441286230e7231ec3cf801d001a0514072809d02ce4734018405180a201c638f8773001a570c2ce9735007a0224086858127be021417e88cd252201c403e83c90142051c0238a55150a0c3c25390d080e3003401e871f2b8616749ef82fd0d3e0004010d55d27b65b6c5a28619275a2bc417680c7285d0076038871f2b8609740d88071003a0d6c03b80210f064f240a2955d289236bca47800d0b3a019c000923b0fcd01c6006800304ba007403b962503621e1cbf4940b1b5e048c1ad800d0eb20cec3c2807100f20514b508321036604bc73b81a91072043a03cc16b1aae03c40004077803a0974a058daf03620d6ca47800d2cca462c8bd86cf29aa15143c391630a3a17a400396da80e3523c64791628043054caae8157005a1c7c0a7401d801a0a740d88071003a09743c38142803b06c403887870396097400680212d5207c4113800700390086038825d0eb201dcad389410042062c0b94077836201c43c3871f0eb2003467d8ca7024a2d7419982c907921472038c1cb013201dc0c88071030a14448e4898b06ba055c07d871f0966097438f955d019e00b417795b507aa55a203bc099036e072c12e871f001a02dcad380770f224e84b00869f2b86123c2458079000204b403d8157001a1a2419b8169066a093c3cf84e90cc2135c3a285d30c0206ac35581c71162202c1bc826c80ef5804010c127025201dc010409984ba1d6400681df2aaa037404c859d0d3e4fec04d800102de192c94d834683bf072c0d8800d000e05fc143815702a605840b1955d253613a4016833f079e0f441dc86532bbe007a0e5c00d000606c4005800d02d6072c3c381df191223643d68d4f0079077e2b381df19ba338453341df99c229520e5c00b0e3e0034b009735007a0dcc66e8a5314aa086c2b38a510af642c20d8c1b1042904eeb32879f2a76473467595a7027506de001800c83630034001825d001a154c0a2871f001a167400087428353004c1a941a7836215120cdc6630499064e1ba855083030ae42f040c58df60312096d3c907d1042e1c1819a8123024409640e786c2039a083c6fb034d03fe0098c5881b30d5c08340d18eaa16da055c35b015502e61c9845a810b004c644402986f600a201fc6730e51003607f803f135e26ac08580850302003405c85a301b100fe0d4810b032600343ac82c306ae5f0417c80530e7606b405c872f03e61ce444e8125099602ec090815712d200b401f81b701a212f461288d50786225c67941b786d2042c029808503021e1c2c385bf1d5e443488b811b022e0b4a0d4c08503520dd405c41a9821602140c0800d0352258c4b380b901b3159c2c38509107e22141d583ad0b5a16bc188831301b21034438850d10c506a600680850352023c05c41a9801a159c0c040ff83020214190810b001a02e42d182bf1991033eaae964b01fe0fdc0a980ce832702e4042838f0302164c00681398ace0ba208fc8171a4e083a068c181001a476c68b8192810b034405c81a9030214ec042960106d2131c2c0811f154e1c9c3aa89ff022214c46d289232b6a329c44e813913c62e4c15a83df07e655a42e988a107b6291c1e480930afa080c1878a5a81a300340c085670352131c08582490a12208c44d80d106d20ba455687550e4e02e42ce81d713fe2a9c08885311b4a248c38d95b5194e278c5c983df07e65084ab485d30ece296c52380930031034600681810a12237cb0080d1155906a60c0800d151e06a455695450e1a1c2c0db41a9951e06a453e800d030213040b583cb150e0f6c550870b0c5602e20d4ca8f035200343368669150e118c2a241a9817200340c0856709821d2c00983cb0eca2a1c46983db0af62a846a0836514b5064e5f783db184906060c081a9039606a40c0819303b507761ad805283b7056c16641cb8e3e18320d4c1a9306206020d4cbaf03020e6448481cb0352064c05c800d151e2ab408a8997036f118c52d41a99212064c05c800d036e30240d487ca8397064c05c8ba714fa06de1a7901081e71604079418183022a620cdc81d1a4e466c470922b0c725ff20c0c19b021606020cdc00d0026064c05c88cd22fe594460e871f0eaa33ec4698d2717ee162c08d837527ee16fc1b08b32832700340099837098e) (ReplayFast.packedGroup 6 0x1a1c92288e310be225408685450d7a199cbc784a7053254c4051845101b61ec2086c00b056604261ad80f780161f4404483770e2e0e6407b924511c64b7c084829902e6087c08686830cf60ab4a038ce3038618043ca82551976071c14742ad81121c5c1bb924502e6087c14c88e11a4e1b64c1d81c72cfd043615d810d001602243e8871706ee03dc9228797021205cc10f829911c2349c40b82bf07320d8436c830f30761c3c17281c7035a0c5415642bb801603dc08682b381f6014a086c109001602243e8871706ee03dc922879711c2349c15f839906920e9c15d830482131f4407b84fb01121a1c980849c81ef1f4400580890f2e0acc375883d06ee03dc1d4830f0db21c5c15f94850fb20e6403c8361213903de04487d10e2e1e5c15f800b056652143ec837707320a6408487950d1649c4a948213010a064407b91cb061e094c1b086d88213022438b82bf290a1f641bb80f102521c840e38109061a1d1408682852c1a325412142b38fa21e5c15f800b073202241bb834905660e9c15d83051a4e238445792710b121e5409b87f6856702141a4800b07321f4404483770566087c0c8810d00f2094c66b91cb0922072a159c7970fa202241bb87170fb21a3cba788e3101e48cc0e382b28577071c14c82af02e60ace0948466855f087c18a828f28610ab6147825485530ee48f4874485471adc18786b485371f3432687c71b12206a12fc6d1061e202206dc3490ae2097a00ec6a50039003606d800c81ef03dc006425784ae003214bc6a509a906f60de800c85230b64006426b84d60032146c5bb001900ee01d800c8517106400640cd819a0032144c57300190a1e1a0800c850b1dd4006404980920032141c449001909fe20d800c84f736a400642798d4a3192070c0e1001909de13b800c84e7104c006420184020032136c2790019099e144800c84cb15d400642618fd2003212cc7d30019093e582800c849b34c4006424b979a0032124cd830019091e956800c848b14b400642439afa0032120c303001908e664f800c807f00fc006406580ca003211acd0d001908c66b0800c845b5d4400641458d4a0512113d791001908663528c7a81871a94061420f987e00320bcc1790019082e5d2800c83fb344c00641f9886600320fac939001907ce205800c83e31a94c2641ef8d4a55a20f5c7c50019079e4a2800c834b069400641e586be0032037c06f001907560ea800c83c70fc400641df86aa00320e5c9ef001906dec21800c836732dc00641b1ac8600320d7d2b9001906ae179800c83535ca400641a3855a00320c8d7830019062e63b800c830b06bc0064175ae2e00320b9c6a510ad05ae5cc800c82d32e3c0064165acc200320aed2650019055e5c5800c82a71ea4006414f909600320a1d50f001904eeaa5800c827355cc0064137a5ba0032098d2ab001904be451800c825b4114006412ba6b60032094d0690019048e940800c821f183c006410da4ce0032080c611001903f630e800c81f71a9448440f18c2a0032076c7990019033e366800c818f1b2c00640c58d8e003205cc6c5001902b635f800c814b1acc00640a18d2e003204ec6950019026e349800c812f1a4400640858cea003203ec66f001901e6154800c80ef12dc0064071855e0032028c4b90019011e36b800c808b1b4c00640318db60032010c3f30a45007e2c28138803b116400e8031008a039400f82990ee600340108089147a29040b5821b094e223c51f81d702e9008634f8021003e00c4a058daf02460d6c022948f22c65fa400e836908b20034023962500a207dc00987872d41014640186c10b0e129c1e69028808f0d6ca47916301ca0034b3286cf29aa01e41f6824102ba1774253808f0d81007e22c8031001a011c001822306b6007c02880710f0e01dc128953100fa35fc0b187ff068901f61ad800d003a0114023805100e2007c3c38053010e1604001859d047201f40a3813a80ef36bc3ac816d02ce569c67584f5025101c61ad8daf044604dc0a18167015a569c05d834529aa31fcbb989b3005a4a5c9b0405186b6007c1b4800d000600743b980891472522c51b4047803a01140728773001a0d6c00f8047011228f4520808503ee129c46a878710be08b409b404786b6007402280e5008e16040a1824502ee0d74303404786b6007c1b48daf003a011400698150516030c9f8878705663d5c2ee811b0b3a07dc3f640458bce0032018c39300430d6c00fc01f0042003400e80312882051c9e494970eb21c7c34f80710f26160403e93db05961c1c111955d0b3a019c5ff8001239203f40238299054a130c0228745063e51e4095805100ee48341ba827f238e3ebc6b48e6b014a33b425a407780a20dd47d78ff51de239ac66d8fbe80a32bec37681cd15f1011e9e483e502ce01da00fc021001a00740189441028e4f24a4b871f0d3e01c43c787930b0201f49ed82cb2aba025c39c873b003e3e7428d80c51689007e04e93db05965574006803128824f243ac871f003a525c34f8071028e1e3c3c9858100fa008404b879f239a019c5ff80350e1e266c330859d0e760c3404d82990986007c080817d2676158c1e1804710f621fc44b87ad0b9605941d8401f8596088c14b801f0b8e0144141409780e21c7c3c993db05961c1c9e482232aba1d64006859d00ce)))) (q (q (ReplayFast.packedGroup 6 0x198c0258109053202bc086c0fb00a61cfc160860100261a1c2b787c70da222c48bf877a815f0a6433185390a6214dc07d82ed00a6036c16080af00261dacbfa87c71002066c471821705ae1e2436441098af602d43538221044a532c26b94ff02f9012e1ed80b50e3e358c084804b04a213dc1038744821304242bd8d630e3e1d542a280b50d0203a414b817b08c2328a084c57b1ac62dbc38f8755016a16a429980d081570f6c32b8545161a0db455d80ab165e03d605e800a8157087c3408c4e813f007407d405d8c8a002a02dc5870e8d01361048c7080971a0405a857b187a4d0201cc4c929ee57bcb0882cd0a0a0cb201bc15b010a2b7c055818a801700dc01c8265001600dc01c801301da077201cc0370016012c0268377003e00e402d82b7061e01740e38129013e160407989ff19c2044454b868b1ab5027e005870d06ee00dc009827510321eb4143405d86ee1c5c2bb405b8096013401c800b06ee007c02d8a552e72076a01cc3770e2e00dc005805b0072004c5278121024a1c3408f88d2809b00e4530804b006e017403e812f02860f543ac80370016004c531986d119a45fc02682c9059609fa02ec04b006e002c009803523b623348bf805d013e299c2c292cd05fd027e3ac800b0026476c466917f009a0b2c2ff405d8016016c526870d00962994aa281db14cd0136005805b149a1c346d28a650e9255143458a6714d61c84468404b94e2002c02d8a5f0e1a00e454080370026012c55291db11a6236440b87ad28fa06b4136828700f259ea025c05b14be0c3c15b800b0e1a00dc009806f028606b454582e52dda4b6a01bc037003a03ec005801300a60d6c01bc00b0cca016c01c8013149e1c3401b8a8101f61a1c3dd8a75021a14c4263800b0026014c478860109de0ff42508196806f00e401b848d0556013423940378072002c02d8a4f2726235444a8689053a5e3c1558665085e1a7cb7e84ad006e103c300871f0eaa235c3d588cd2522203c47c88fd01a2084c02e8a790f9e182c04f89a9263a0da4a6496b914ea5cd42c081c714ee09c42b3958b28da012c9de405b800600e4084805b150203d409293d114e9049609088cd22fe00e42c4980514c1048600580390026476cc368a7902860aaa02dc109007204b41ca805b04ae0aaa084c00b0026042400e80fb04f90426005801306ae014c07683570092002c009805301ea0424319873b2f81042606c835705864bac95e8357009207544b497c10e72083a07ac00b002602240848039021a190402d80f4821b158c01c800b150215c453b858503420ba2084c5710072002c009808914ea29dc1e580f58af60aaa044c35700a60d5c1618759007b000c07680110afd00e600580130072022401e836b057e04843b18cdf2766234c4668147102e46c48de8213021214ec07a8a37021a313a07ac013236246f410e97b9107e0dac18b82e701ea0542086c6492c2104260058013007a00e40908763119a46c48de82bf06d64ecc66f81092f7220fc04481252f7604340518a53146e18c400580130ec6234c3aa874b18aa075c5288a59094e500c2a08c6c824b002ca148a548243042400580890ace0434c188a54821b002c01c803d2f7220fc1b594288213002c01c803d2f7220fc00993f30112297c1b591a481ef45d40dd9190807b022401c83210016004c52682b9007a06845389777022a09a43798a650b021c4c66c8a6a807b00f4051c75506420574076825901dd02261318089014600d4c18800b0026476c46691b122fe1324538832b3006051c2c085608147002c01c82bf06d6004c9f9808909921d5c001857109ce45b4a85816b0abe051c9da866901462a92044c0f700720224005801323b623340848a712cba292c001836102ea06f45454109a36245fc00580130dd6600c2c28a668113002c009803527e62a9201cc00b0e1600e4044810904c62a942108a948213022407bc32100060992044c03900161c343858013149a295452b808914be1d540d5866506da159c51b876511aa233462a885f112a46c452891bd094e18e435494e281131084005403980161c3438580f7011204245268a57007220ec5284109801603dc04486e50dbe004c19081a12c7a1da41cc870b0992098c52180030eae090c0b5828d065903de005870d0e1603dc52b867b03560db451b821f189d03de264875700161c2c131871f065a028c001816a81470c84005839514860db4096408980161c343858aa504c6297a039c1c70251002e07b80890016151400bc75900e5002e3e880f70212022400b868300161fdc08684450f62130405186d905861d640ab8153030a04845f481f4821b53c42cf40898d7a042400b868301ee1f440058089021a0494051c0890e2e1d344ef88df010a028a092c6d903f64f4c3d8814707c5043608480f70de21b8c0058089021a1c8c39087f70f2a17bc0ed87b0821b12fc3ac81e50e11042600b868301ee1d643e8808906ee1c5c3a6924511be000c36c89df097e04243ca8721024a1c2416485450d7a022412d823b0f61042604483770e2e49144708d270db2508408888df0e9a277c25f88e325be180c45e84f10fee1c8c2989248814702241bb8717115e5c8c3ec818b0872214a00bc0a3021203dc33d82230eb2002c6d780170345028e08480f71a521f4404483770e2e) (q (ReplayFast.packedGroup 6 0x1adc1bb87170ef2237c8cd88e11a4e238c407802f26ae0f842a680a4806f163400540238d6e1ad401189bd0555008e01780850d6a1adc3b9875901561b040c5800b006e109c2c696510d76029c0118074815700bc35b83770e2e5c8c4708d27267e260c052c1c7014900be35b800b0b1a00bc1a4892f06c21ad2017c00b0d6e59dc4708d270ee603ec00186b5005e4fdc6bf8b3f26f201d2017c0ab0ee61adc1bb80fb05660a640178399000636bc14f82a1001620a417583591e02044c08b8219205a12ac3db8e7a81571adc005967711ce1eb4b7c80a980060a8a053c8e111be349c93093f72aa2602435a40a582521a82051c2030209027e3a283c1160100ae01586e8813318ac01f409399ca2024403819d0d6d016e005885300b502061be801e80ff0c3c46988d9102e1eb4a3e83a9035a0a640b240638192024c11580c5052500fec188063002600fc00e8755001601fcb0081d706d20e540408b7718aa2d7c2b58c8911aa236444a87ad05a214841d54081839a02f462a82aa80ff002c009807f039a02f42c38509055620fc6978c5508e501fe00580130cca2d445b4836d0b162b1c62a809880c700fc00e800b103601fc1ca879b06a2580422a8809100e000c031407f8eaa002c01f801d103601fcc18880880ff113c62a86b6806303c40e5847b006100fe09680ed02ba1d54042803f046a088cb69403f81da021409581ab006a04b41b4815d0b3a160401f827300f207e4077828903ca11dc0db804d0c025d9403f80810cd603641ad94812d6e051c0d68083170e201c97d86ed10f61c3ca904083813e20240418034813f002c043809f0da202449988b2e813f0adc18792e11006039404740878f463034041c56b266101fe0768085025607e403c80ef02ba04b40d5803f051247140f2808101b206dc3008273050201fc5af8ae1163241ac5ec407f807e05742ce807501b203b414481b70c02021400585810356020c35b807f06321ad2041c427098203641ad94810dfa5adc0a381ad0a9621ec44b925f006a0c6458d4081847e36bc218403f82ba16740768755034a06bc091842f049e00fa03fc00b023608542c0882506d21c7ca8a88790fe2028c0d580a925f60e4432f870f03261ad40a38b3b06ae02ea031c4db0dd9018615582b9179d017603c977a809b021409d401b8036002a021c04d0015006e00d804300b9013602e801b01ba1754afe804d1f2216847c6404d80ba006c06e95fd0baa01346268f390b9205c4890847f0b4e449a026c1830b423cd2021c06101ba0134afe819901f601fc021872b01fa03c405280ad01021bfc100808300c612ba041c51f09121342040d68f09ca018e96a849503d65772021c0dd033201fc8e695fd001653d4b6d85612d1e27d42e480810552018c02181a0810303748e695fd29ea1392031d4f52d1e15844fa8f390016313415481712241018606e804d2bfa11e48e680fb018e02e460a816b04010136005804d1f2a3cf40c19132809b03ac0c489e91f29012e2c08acb13e9010e1a386530cba08a409a84948037063400d4027813e00461ad80ed0446010c008822d02ce067c008804302b6009c076873b0a62167c8f9401180e2088c06680d30096079402180ed0eb233dc008819e809701e406780ed039d010e11180cd01da02149bb91cd2bfa01e406781ce804f0d6c07687590102008e0f28da4802b02143ac820101c208e2007c35b0481001e1ad81f6800b158c19283a4800315ec00083c30bad000600a8001053200141a485450156198c00386010f6a1f1c37383710ade101445a86df109e172a003c001000e0a9415380d3002a003c07d873e800f000400780270046001c0a28740804f00042bd80b50d021204b5840238002003c0a28744802b0014000823301a10006000800f000a0d24055866307b615ec05a8681002a087c0ec869d04aa07143ff81ad108200ac011802719e217e4060860100860f0c61a85cf109e22d40258755117615e4373404b9b4a275a021c57b0bad0056000800f000a0d2405583db0af61a0400a8841046e175c0d683c3186a200414e8087000e010c02586012d0a10043278da501ad012e33185cf2a025a22021c7ff2bb62baa00ac57b016a11c463983c7089602c41e8865b0a660184081870928a6107c003887300c6041c30d82108003003c00283490a8a0f6c2bd80b5002a11c463983c701620f4432d821f0a6601844f181030e124f44a29841f247e00040038acf072e018c0538886800f001c07d4015800a08dc068800f016a15ec1ed804b0086005407d8dc4809708240f881ef009a020c211846a8087010c104827903e207bc04184e08087138c00ac53901f634443a0400f8af652cc391871f0a8a03ec00a87210df21bd400280ab0e6a1cc40078c5507cd003e07d829907b615ec05a816109ce02fc1e8804b1082010c6418c5501f62b3c1cb8da121be3e5475d913501aa04cc304800e809702d4639844b043e14ccbd8821110e5005638f86f9000a15142bd801502c213bc0a0806322da1cb4043823d05da07fc56783970f65005638f854501f6021c00a85390a6e0bb45678397202100562bd94b2800b1514055857b0096042405794b30a8a02ac0258109015e0a6433183db016a001400a820511a20432002c681023e13249ec84450a6a001208fc5450156) (ReplayFast.packedGroup 6 0x1c54260881b06b636bc0d38005012610a40a3802f29aa2b7c15a80670d46240491d8034804f001c001800b087e23846938017003a0df43b980270daa0cbc3e381a714da0012013c00b000e10fc46f919b11c2349c1be877327ee545c01387cc803b002c1be880910b6176436840178016001c21f88e11a4e000c00b88090da260ec0e3926d0f46001c3b9800b00061b4440482b7087e2384693837d01f6369a00bc01d0016001c21f88df2336238469380030082545c018881b009660ec00b81c7130635ba025c00b000e10fc46f919b2a2e0d2447387ad11c2349c3b98399103660ec18781c72e0a0aba020c00b000e164c21f88df2336498400186ed00621f1c0a484bb0c7e000404885468063002c003837d0ee6009e0d38074803b001c00e80270016164c497800b000e21dc001877300821f1a013c00b000e21dc3b98041103500760058007087e239c3d680031012097cb7b401781962002003c0030016007401f8375004e001ca458001000a004c332803f0016129c2b5876511aa233446c871f1ac622548d887ad237a5bdc31c830d2dd1001e00e8027000e005c01f800b00020c3c0188503007e000418796490eaa31544014031807e236c0a385c0804f00740038027002e009c3aa800b30620f6c3d3829b2c0231541ca4027807e009c00280310026002c1ba870d2726337418788d311b211cc40b87ad043e5b92018c04b004f004c01f8441091a1a2414e8cdd0dba00c200ec007003a1b9c3bb801708aa241407d8027028e170467240278016236c1178149190a315200ec00701f606841cc801d004e00142b8856b2261009e22e801d800e0e640d080fb001608bc013857b0a15001e00e8007003a03ec2a2835b000a0acc25380db045e18d43bf937911e255ac10c813f205901d611d800480970004002404986e20ca2020c35b056500c62b5888e805f462ca24814706d2137caa84027839a0012011c0df02f90066a7b87770e8e002c3bf84db19c9005e00284a7002e1ddc07d800b06de2f4c06183992021005ec18801700321e9c404885b004618bc093800304be030c10c8eec80470014253880910b6002c3d280230eaa1c7c67d802f1e921e1c7a640238b16002a00cc01700321f34002844f0015006601f80050032123426d800a8033001433384a70a4a4cd200bc003002e16740028023094e0062011c023124500662ce8755003227fc0bf8fe88047002c061862f043211fc2668186803322744ff4017807e60c40058005094e0c3c3338019074e005c24687a70d12161c2b2813c802f002c00b80048033002c1ba8005094e199c903848d002f113c00186d0800b001401380a9000a002c01882ab00461d6c01f801906ea005c03a96f7107e466c9848147105a10e4b9e4027800a008c013875a8063001401180310eb5006600280230eb600641558031803a009e00b828300e900661a480050642010401386c10006008c002875b002e01d43938755010a01e40b59283004a01b421b8018804f0c8400280230eb6005c03a825d0c81005e01180050eb6005c00e82ab001600fc26d98310d75005e00280230eb609cc35d800b007e136c15581ab025a03b432f8d890d6a0d5c14580d900924bac013400580960aac1ad803100460224591870d002e012c1558013000a0acc9f7949706d201fc5b3408980960aacb6780178062008c1d2803100462d9c01880230116022403a80171646023c00540178096005c15540898062008c5ef804b05562334948958b028e022415b93d316450226018802317be012c1558013114e1c3459183572f82022415e873b00a5022e018802300264fbc8ed8b2304c62f9a025c04b001501861b0809e8097012c03a80310026008c05e8bdf059a051c5b396c52382064a025c031004602f4c1b8bde806300fc025828300ea03b40d5815d0e3e026c3aa801300162f2c08d80531e02092c0b78ccf0c92022c03b80e901ba089c01880be80970074155800b017a018438698310095018600e82ab007e0afc005836f0cca004cbdc93b5107e051c001806103d254fc03a84bf01310186c0e8b18805f0e0408d8f32804f0754118939c80470184017835b0ee6008c00a80270481005603c835b0eb205ac8028223019a092400a81e704f5008e3b9802f00c20d6c0118adf002207da053c58d0ff502961be800a80c3008c0178773000f03ec003404b80062c62017c02f0556008c025899500c22c64052982b11ca1fcc9ca8a2f0b2e002c0a3819300e90296155804b014a04dc0948075038e162497788e11a4e4e6400540a5805e0aac011804b132a018458c8383163a49c446f919b02f2084c020922a80c30aac2108022809700bc03082ab15f2008c08a807506e21c3421080f716bd00be15580230ee60d84017801308420acc0298b5f0eae188ca7d81fd04de00d40b58669105e2b12017c2ab004610ac01180130ee6158c9e8807500061c5c01193f3106a1b8c385886d005e07f42b38bd6805f4f4423084c90a52002c025944c804700bc1b08022805f00bc3b98023014a012411196650372009c11c40a5805e021401182ab03fa00dc05286c10142087c03c80cd04a600940df80e701a6139410583bb0b8a05ac226870105e9027e10f808500f2094c0df9283019a127c04f81e10732064204fc1e3025203c4226809e814b))) (q (ReplayFast.packedGroup 6 0x2b400f802b004a00041b08da329f600b400a85850156004407382f507760014380801b02d629b404a83a127e20084051402b80321ce4be0401f814a007a00cc0010c0203f40788019000e0bc401586c913520d2c43b800a80570004078860101fa006400382f10b0a024496688e325be32ec0e3802b005e000401f8190805f001c178847321f2206a015c0010c02161496688e325be32ec46f919b112e2384389868b01fa0dc40158031031e5054ae0834b057205340a5867d2c7a240438785cd098a14fc01780328063200487c86ec805700041b886010b0a4b3447192df1976071c47287f3006202dc0ca800a8033001c57a800700321a643d186d10f4e1a2c389925b24e2519c387834b0572249c8a386f32e42237c473963d076e03e4427919b0f5a1734193808d234a00ca00cc02b003249c407f863111be2cbc6a48bac80572cc44d4870d0cee2dda00cc7130d16004c9dd80ff28c1005e00b826300320144015804b004600ec03340238002008a00cc001002e06a40008017008a04040e0809700fa4edc0e5828508ea266c03b80d3003101160158017008a012e0008079014201f403780652396091c01880e1007d0116000801704c6014403380a70077012c03a830f00ae02a41bf402b8002005c03e80750446087c1108067013600ac02284fd009a01440e8803a809b005c10f85e2808b000400b823700dd00ee04180a920e500ae13180178002005c011c169000d005e00080170096015c011804d04c2001404c842918ae002a014c2610009008e0008023006a019a011c001002e15c426480a900ae01d4025830f06fe1ac4028829922da137404b81cb01e211ec0a740178022005c00ec01d00020d8404281310256099c2268bd4803b000429c801c802315ec00840178002005c02b802300ce085c03a82bf0036022c002866b005202aca7b801915820134263895503960444028808f03a21f52014c001000a005c011808306c200ac00d8015010a01d429885370a721cec2c8873700ba07e41d082f518ea0bec39980250e0e15c40b1950d013e0bf2011c001002e0d840428079043e018412980cd0ba2006200bc2c32e8e001a00ac563002a0014008c0b500020d842428109002203a4038806900d6134c01d8294802b008c00380010ac611042b2856b002a011404c93d10a2e202401480e5002e0f8403987a2805301e410f80288047158c001c0c5099245b413184e72a160d84a7b80030eae53fc04e829100450316264916d04c6139ca85961102b20d840158155084a000c3ab816b29ee021429c81b30e6e0072061d2a70a12476c05d986d000a21ac5d6837104d211b45978147016a1292051c5570fda01743ee87a50f9a201c3f2868f07c2512c05981c9094612a46208870813f155c04f80bb00ce01d402b80a9266a1c74051887b10f2150c4078d270a9a014204fc55714da200c3d388090696005c36887a30a86028a00dc847013e015a007c00f00350066007801880c3003c030405b801e016a01cc00f0071030600780f2817f003c16640bb801e08ba05cc00f0ab502c6007899e815f003c0d040ab801e12f2054c00f0581029e0078244813f003c0f6409b801e21ba04cc00f07490256007839c8127003c20a4091801e2142047c00f1085022e007882a8113003c5d54083801e0e6a03fc00f0b3d01d60078ce480cf003c482405d801e1dfa02bc00f0eed01460078c22809b003c3a3404b801e1b9a024c00f177901160078005074a0dc400a404182c2015a01fc00f073100de0008035843e05e2018c0a100b900be38b802f05ce060440a86390c7a45fc8d887b90efa1504024402f8e2e00bc464858f09820bdc37788df2ff900be18787170ffa508440e810b0a82143a014c08506c200940158253019a174426b4027801e076a00ec085013a04c409581df04ed005e0e882bf0d1e085c938952911c623844078d27005100562b585650f4d003e000800f0259004602883d6801f0004076800f101a0992007c00104e6001c1ca400d801a57f2003c001010a001c0ae8289013603b40d58c8f000a11dc09c95dd0022003c0af8163088d0046008918b028e001c000815d0136323c144822306b61d640768477010a04e413580d9008a18040d5880d025a0134901800506d21c7c6d7859d086206b404187090002109c0ae8581097e152c43d887910fe4b7c69387f5002a002c01f93f7012a1fb49aa8780802b002c00080ed007e00540c986d4802b004c800401180020792003c00103ca00048c597c500220052000c003003a009c00b80130016001c1be820d00021fea013c00b000e1634002801700260d8a00ec003002e002c003801d002600041be80a680031c34000401d800e005c009800b06fa029c003800b002e001437b801d0e1a2bea00ec0030016001c00b86710002001c00580170e0a237c953801330da001200bc0070016000c21f88e111be349c8cd80170eae007402c802f000a1a040188bb718aa009c40093570f8d00c6005843f11ce1eb446f919b06fa1bb440d838510d21e6c1098c4e805f001c3b9801d0732001c3b980fb0882002c1be84a72022030c8944027a7ee26f43e6401d802e002c003877306b6069c19280050ac60c0200bc00b000e10fc46f919b11c2349c00186870ee61d3400b8037003a009c37688072a2e) (q (ReplayFast.packedGroup 5 0x97c1d5401b80b20d2c368400f800e005c2c687a70f8e0164497881a800f003429d8019000628343cf91cd0a62131c01f80af0e46005c2ae8c950a321c249268055091e017a001c001001e005c005800300fe00742ae800702de05b40d840078002003c00e80a10006006c00b800700160df4006851700fe340c031855d003e1be439684e2803f33340e98042803b001c01f400f8002000c03f800f000a15ec126400f8036001c00b800b06fa000c00e8119002e000c00d800700160df400e808300fe145c401855d0aaa1b440078015225d003e001807f002e006c28b800b06fa340c006816302de00f4bb9800e803b1e9c53687cc800f000c003401b8006001c00f801b004200142b580130c7623348bf801f0006005c85b801d1741008600980010af600340a1801f0006006400b8af50042237c95380c323b6024a010d0b724e217cc0da401f803e005a00ec42b16d1006e05c80038006117400240038006006c06d80c129ee14a4158401b800213242b8800d000615ac3ab801729ee00e40058529003605640aa82c5084a072c5b68bc28007007400180270f99000e00186d5002e26f4403401d803a000e2b88002803b008c00b800b06fa42dc47287f311be466c02c8757001a1324a7b80bf0036051c15a83290326206a00dc72d0e11005e000801d000a005c006856b002618ec46b87ab161e02ec10d801911b21eb4336809d001602f42c38c6d0942006ca1f8a0d061a0ec41d5829906d2011c10786471b4a0f7412380b08037001c044400d803615c4012800d00360084517815b0aae020c8984025800200d400d4021800215ac014401d8002098200dc007001a004c029800b003602ec2b380af007e047200dc001002616341be808104ea1eb41d68299024600142b5863b119a45fc47d965116a10036000810f003600340c2831d00fd0036000809d021e003429480210e4607cc00e84c71aa632bc4aa4021803601fc00380170016006c02d8890803b000408787231a9a27fa006c01b00b6002c00e801706fa003403f8021206600ac01286d1279e02ca015c001013a01ec03b80e901ba038c8a980650246013c6d98004804b47348768ec705ba014c0b79220804314c403f400d80024584006903c8037005cc1b8a2f0016009c1be803f0082404200cc001003202ec07e801b002e02ec00380f50091006e00b85670e6e180461883c301550066000801b00321ce407880fd0e6e1804010801306c2001c00882fb000a06b405c986d24e6021a010c361000e1a643d187a70d161c4c1b8924311c6225c055801105f60f0c00281ad0cd6173a00dc00100321cac39c8737019e) (ReplayFast.packedGroup 3 0x1180af000660dc000800d000600140088061012a0b540fe8361002a021404e87230016001c680843b194601b40bb87091a1e0b1c9f88366800f003400c8003141a002454940058016001c00980010036003c0038017001a0df400e80c701fa03c418589a90c0a4f74002401d801a006c3118a0d0005006e00380170b1a000c006801906fa09d43d685130755003e00380170b1a000c00683890026466413a88fb028e4b8c466947130da308446f80050ac653ac00c80c2800f005c0078007003623ec41e837d0b1a21341c3801d0042007c00b4021909a0e1c01b8800803f26f401b879a803b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41232 : (runProg 6 (evenMask 217) (s41232,get4 s41232 0) p41232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6024 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h48 h64 h74 h78 h79 h86 h91 h96 h103 h106 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41232 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R (R Z7452 u16 16) u64 64),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),Z4632,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),Z5807,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,(R Z6970 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z173 68),Z3756,(R Z7617 u64 64),(R u68 Z173 68)⟩,⟨Z1162,(R Z4978 u79 79),Z1162,Z1162⟩,⟨(R u103 Z2011 103),Z6266,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7093 u74 74),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4074 u79 79),(R Z7740 u64 64),(R u65 Z430 65)⟩,⟨Z1349,(R Z5323 u91 91),Z1349,Z1349⟩,⟨Z2217,Z6588,Z2217,Z2217⟩,⟨(R u121 Z2941 121),(R (R Z7201 u16 16) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z717,(R Z4346 u91 91),Z717,Z717⟩,⟨Z1565,(R Z5495 u91 91),Z1565,Z1565⟩,⟨Z2401,Z6821,Z2401,Z2401⟩,⟨Z3244,(R Z7342 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,(R Z7471 u16 16),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4704,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1862 68),Z5853,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2707 124),(R Z7000 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z225,Z3792,Z7645,Z225⟩,⟨(R u32 Z1202 32),(R Z5043 u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2030,(R Z6334 u16 16),Z2030,Z2030⟩,⟨(R u117 Z2847 117),(R Z7123 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z517,Z4192,Z7779,Z517⟩,⟨Z1447,Z5361,Z1447,Z1447⟩,⟨Z2238,Z6638,Z2238,Z2238⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7242,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4392,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1607 32),Z5551,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u48 Z2455 48),(R Z6855 u64 64),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3323,Z7390,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3617,Z7490,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1115 86),(R Z4929 u79 79),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1924,Z6070,Z1924,Z1924⟩,⟨(R u53 Z2736 53),(R Z7042 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3840,Z7674,(R Z304 u39 39)⟩,⟨(R u57 Z1250 57),Z5207,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2095 57),Z6412,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,(R Z7161 u74 74),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z590 68),Z4246,Z7819,(R u68 Z590 68)⟩,⟨Z1496,Z5408,Z1496,Z1496⟩,⟨Z2308,(R Z6731 u74 74),Z2308,Z2308⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7273,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u86 Z903 86),Z4484,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1706,Z5579,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6889 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R Z7415 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3690,Z7568,(R u4 Z157 4)⟩,⟨Z1134,(R (R Z4952 u79 79) u91 91),Z1134,Z1134⟩,⟨Z1965,(R Z6162 u74 74),Z1965,Z1965⟩,⟨Z2753,(R (R Z7068 u16 16) u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),Z3883,Z7710,(R u68 Z367 68)⟩,⟨Z1304,Z5250,Z1304,Z1304⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6492 u64 64),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2916 57),Z7185,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4296,(R Z7847 u64 64),(R u78 Z681 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5448 u91 91),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2347,(R Z6780 u16 16),Z2347,Z2347⟩,⟨(R Z3180 u64 64),(R Z7296 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z967 u91 91),Z4600,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1773,Z5693,Z1773,Z1773⟩,⟨Z2613,Z6929,Z2613,Z2613⟩,⟨Z3425,(R Z7434 u16 16),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R Z7456 u16 16),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),Z4644,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z5813,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2678,Z6976,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z180 1),Z3761,Z7628,(R u1 Z180 1)⟩,⟨Z1169,(R Z5000 u79 79),Z1169,Z1169⟩,⟨(R u103 Z2016 103),(R Z6298 u16 16),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2810 53),(R Z7110 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4090 u79 79),Z7755,(R (R Z462 u14 14) u42 42)⟩,⟨Z1366,Z5331,Z1366,Z1366⟩,⟨Z2223,(R Z6598 u64 64),Z2223,Z2223⟩,⟨(R (R u121 Z2945 121) u122 122),Z7223,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z721,(R Z4354 u91 91),Z721,Z721⟩,⟨Z1569,(R Z5501 u91 91),Z1569,Z1569⟩,⟨(R u48 Z2407 48),Z6825,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3256,Z7356,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R Z7476 u16 16),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),Z4714,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),Z5864,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2721 53),(R Z7015 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3803,Z7649,(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1212 86),(R Z5049 u79 79),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u48 Z2045 48),(R (R Z6348 u16 16) u64 64),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2880 u64 64),(R Z7128 u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4200,(R Z7786 u64 64),(R (R Z545 u79 79) u91 91)⟩,⟨Z1470,Z5386,Z1470,Z1470⟩,⟨Z2242,Z6666,Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z7248,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4404,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5557,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6869,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3333,(R Z7399 u16 16),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,Z7501,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1119 86),(R Z4935 u79 79),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1937,(R Z6100 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2740 117),(R Z7047 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3866,(R Z7684 u64 64),(R u103 Z323 103)⟩,⟨(R u121 Z1279 121),(R Z5216 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6422,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2901,(R Z7168 u74 74),Z2901,Z2901⟩⟩,⟨⟨Z615,(R Z4254 u91 91),Z7827,Z615⟩,⟨Z1500,Z5414,Z1500,Z1500⟩,⟨Z2320,(R Z6742 u74 74),Z2320,Z2320⟩,⟨Z3105,Z7280,Z3105,Z3105⟩⟩,⟨⟨Z922,Z4496,Z922,Z922⟩,⟨(R Z1734 u42 42),Z5586,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2576,Z6901,Z2576,Z2576⟩,⟨Z3382,(R Z7421 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3719,Z7579,(R u68 Z161 68)⟩,⟨Z1141,(R (R Z4960 u79 79) u91 91),Z1141,Z1141⟩,⟨Z1971,Z6182,Z1971,Z1971⟩,⟨(R u53 Z2758 53),(R (R Z7072 u16 16) u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3914 u91 91),Z7720,(R u68 Z377 68)⟩,⟨Z1314,Z5290,Z1314,Z1314⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6526,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u57 Z2921 57),(R Z7189 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4300,(R Z7852 u64 64),(R u78 Z688 78)⟩,⟨Z1553,(R Z5473 u91 91),Z1553,Z1553⟩,⟨Z2356,(R Z6784 u16 16),Z2356,Z2356⟩,⟨Z3200,(R Z7304 u16 16),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z973 4),Z4606,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1790 u39 39),Z5698,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2639,(R Z6935 u16 16),Z2639,Z2639⟩,⟨Z3443,(R Z7438 u16 16),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R (R Z7460 u16 16) u64 64),(R u1 Z18 1)⟩,⟨Z1018,Z4678,Z1018,Z1018⟩,⟨(R u4 Z1838 4),Z5826,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,Z6980,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z206 65),Z3775,Z7635,(R u65 Z206 65)⟩,⟨Z1178,(R Z5027 u79 79),Z1178,Z1178⟩,⟨(R u103 Z2022 103),(R Z6310 u16 16),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2833 117),(R Z7114 u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z493,(R Z4104 u79 79),Z7763,Z493⟩,⟨(R u32 Z1399 32),Z5336,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2228,Z6610,Z2228,Z2228⟩,⟨Z2999,Z7228,Z2999,Z2999⟩⟩,⟨⟨Z725,(R Z4364 u91 91),Z725,Z725⟩,⟨Z1573,(R Z5508 u91 91),Z1573,Z1573⟩,⟨Z2414,Z6837,Z2414,Z2414⟩,⟨Z3261,Z7367,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,(R Z7481 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1103 86),Z4720,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1903 117),Z5923,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),(R Z7026 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u86 Z264 86),Z3826,Z7656,(R u86 Z264 86)⟩,⟨(R u86 Z1224 86),(R Z5193 u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u103 Z2059 103),Z6362,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2885 u64 64),(R Z7135 u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4222,(R Z7793 u64 64),(R u4 Z555 4)⟩,⟨Z1474,Z5392,Z1474,Z1474⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6682,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 Z3086 124),(R Z7256 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z887 u22 22),Z4408,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5562,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),Z6876,(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3351,(R Z7403 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3642,Z7522,(R u4 Z147 4)⟩,⟨(R u86 Z1123 86),(R Z4940 u79 79),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1948,(R Z6122 u74 74),Z1948,Z1948⟩,⟨(R u117 Z2744 117),(R (R Z7052 u64 64) u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,Z7691,(R u4 Z340 4)⟩,⟨Z1290,Z5223,Z1290,Z1290⟩,⟨(R u121 Z2123 121),(R Z6448 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2905,(R (R Z7172 u64 64) u74 74),Z2905,Z2905⟩⟩,⟨⟨(R Z621 u14 14),Z4266,Z7835,(R Z621 u14 14)⟩,⟨(R u32 Z1513 32),(R Z5423 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2328,Z6753,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7285,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z935,Z4506,Z935,Z935⟩,⟨(R u106 Z1743 106),Z5676,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2585,Z6908,Z2585,Z2585⟩,⟨Z3412,(R Z7425 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,(R Z7587 u64 64),(R u68 Z165 68)⟩,⟨Z1152,(R (R Z4965 u79 79) u91 91),Z1152,Z1152⟩,⟨Z1975,Z6202,Z1975,Z1975⟩,⟨(R u117 Z2781 117),(R (R Z7076 u16 16) u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z387,(R Z4058 u79 79),Z7728,Z387⟩,⟨Z1325,Z5305,Z1325,Z1325⟩,⟨Z2204,Z6538,Z2204,Z2204⟩,⟨(R u57 Z2928 57),(R Z7193 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4312,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1557 32),(R Z5479 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6788 u16 16),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R Z3209 u122 122),Z7318,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u4 Z982 4),Z4615,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1799,Z5707,Z1799,Z1799⟩,⟨Z2649,(R Z6939 u16 16),Z2649,Z2649⟩,⟨Z3463,(R Z7442 u16 16),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,(R Z7466 u16 16),(R u65 Z24 65)⟩,⟨(R u53 Z1039 53),Z4690,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1854 68),Z5831,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2700 124),(R Z6991 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3784,Z7641,(R u65 Z213 65)⟩,⟨Z1182,(R Z5032 u79 79),Z1182,Z1182⟩,⟨(R u103 Z2026 103),(R Z6322 u16 16),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2843 117),(R Z7118 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z506,(R Z4116 u79 79),(R Z7767 u64 64),Z506⟩,⟨(R Z1418 u60 60),Z5355,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2234,(R Z6626 u64 64),Z2234,Z2234⟩,⟨(R u57 Z3013 57),Z7234,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4376,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5527,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2439,Z6846,Z2439,Z2439⟩,⟨(R u124 Z3295 124),Z7384,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3601,(R (R Z7485 u16 16) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1108 86),(R (R Z4922 u79 79) u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6006,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2729 53),(R Z7036 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z289,Z3830,(R Z7666 u64 64),Z289⟩,⟨(R u57 Z1242 57),Z5200,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2068,(R Z6398 u64 64),Z2068,Z2068⟩,⟨Z2893,(R Z7143 u74 74),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z577 68),Z4234,(R Z7807 u64 64),(R u68 Z577 68)⟩,⟨Z1484,Z5403,Z1484,Z1484⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z6712 u64 64),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨(R u124 Z3096 124),Z7262,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u86 Z895 86),Z4420,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u65 Z1689 65),Z5573,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6881,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3357,(R (R Z7410 u16 16) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3651,Z7552,(R u4 Z153 4)⟩,⟨(R u86 Z1127 86),(R Z4947 u79 79),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1957,(R Z6138 u74 74),Z1957,Z1957⟩,⟨(R u117 Z2749 117),(R Z7059 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3879,Z7700,(R u4 Z353 4)⟩,⟨Z1296,Z5231,Z1296,Z1296⟩,⟨(R u106 Z2163 106),Z6462,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2909,Z7178,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z634 78),Z4284,(R Z7839 u64 64),(R u78 Z634 78)⟩,⟨Z1533,(R Z5429 u91 91),Z1533,Z1533⟩,⟨Z2342,(R Z6763 u64 64),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7291 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z950,Z4512,Z950,Z950⟩,⟨(R u106 Z1752 106),Z5682,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2607 u122 122),(R Z6917 u16 16),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3418,(R Z7430 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3737,Z7597,(R u68 Z169 68)⟩,⟨Z1157,(R Z4973 u79 79),Z1157,Z1157⟩,⟨(R u103 Z2007 103),(R Z6230 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2785 117),(R (R Z7080 u16 16) u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4065 u79 79),Z7734,(R u1 Z405 1)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5315 u91 91),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2212,Z6564,Z2212,Z2212⟩,⟨(R u121 Z2937 121),(R Z7197 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4324 u91 91),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1561 32),(R Z5484 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u106 Z2391 106),Z6804,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3234 u64 64),Z7335,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z989 4),Z4619,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1808 103),Z5794,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2661,(R Z6943 u16 16),Z2661,Z2661⟩,⟨Z3489,(R Z7448 u16 16),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R Z7453 u16 16),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),Z4634,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5809,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,Z6972,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z174 68),Z3758,Z7619,(R u68 Z174 68)⟩,⟨Z1163,(R Z4993 u79 79),Z1163,Z1163⟩,⟨(R u103 Z2012 103),Z6288,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2806,(R Z7105 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),(R Z4076 u79 79),(R Z7747 u64 64),(R u65 Z431 65)⟩,⟨Z1358,(R Z5325 u91 91),Z1358,Z1358⟩,⟨Z2220,Z6592,Z2220,Z2220⟩,⟨(R u121 Z2942 121),Z7205,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z718,(R Z4350 u91 91),Z718,Z718⟩,⟨Z1566,(R Z5497 u91 91),Z1566,Z1566⟩,⟨(R u48 Z2402 48),Z6822,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3245,Z7347,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,(R Z7472 u16 16),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4706,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1863 68),Z5856,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2709 124),Z7005,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z228,Z3794,Z7646,Z228⟩,⟨(R Z1205 u22 22),(R Z5045 u79 79),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u48 Z2041 48),(R Z6338 u16 16),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7125 u74 74),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4194 u91 91),(R Z7781 u64 64),(R (R Z540 u79 79) u91 91)⟩,⟨Z1450,Z5362,Z1450,Z1450⟩,⟨Z2239,Z6646,Z2239,Z2239⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7243,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4398,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1608 32),Z5553,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u48 Z2456 48),(R Z6862 u64 64),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3325,(R Z7394 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3619,Z7491,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1116 86),(R Z4931 u79 79),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1928,(R Z6097 u64 64),Z1928,Z1928⟩,⟨(R u117 Z2737 117),(R Z7043 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z306 u39 39),Z3841,Z7676,(R Z306 u39 39)⟩,⟨(R u121 Z1268 121),(R Z5208 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2097 57),Z6414,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2898,(R (R Z7162 u64 64) u74 74),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z592 68),Z4248,Z7821,(R u68 Z592 68)⟩,⟨Z1497,Z5410,Z1497,Z1497⟩,⟨Z2316,(R (R Z6733 u16 16) u74 74),Z2316,Z2316⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7277 u64 64),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u86 Z908 86),Z4490,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6891 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,(R Z7416 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3691,Z7576,(R u4 Z158 4)⟩,⟨Z1135,(R (R Z4954 u79 79) u91 91),Z1135,Z1135⟩,⟨Z1966,(R Z6164 u74 74),Z1966,Z1966⟩,⟨(R u53 Z2754 53),(R (R Z7069 u16 16) u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3884,Z7712,(R u68 Z371 68)⟩,⟨Z1305,Z5256,Z1305,Z1305⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6494,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u57 Z2917 57),Z7186,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4297,(R Z7848 u64 64),(R u78 Z682 78)⟩,⟨(R u86 Z1544 86),(R Z5450 u91 91),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2348,(R Z6781 u16 16),Z2348,Z2348⟩,⟨(R Z3181 u64 64),(R Z7298 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z968 u91 91),Z4602,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1779,Z5694,Z1779,Z1779⟩,⟨Z2623,(R Z6931 u64 64),Z2623,Z2623⟩,⟨Z3427,(R Z7435 u16 16),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3536,(R Z7457 u16 16),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),Z4648,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5816,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2679,Z6977,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z186 1),Z3762,(R Z7629 u64 64),(R u1 Z186 1)⟩,⟨Z1172,(R Z5001 u79 79),Z1172,Z1172⟩,⟨(R u103 Z2018 103),(R Z6302 u16 16),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2817 53),(R Z7111 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4092 u79 79),(R Z7758 u64 64),(R Z464 u42 42)⟩,⟨Z1367,Z5332,Z1367,Z1367⟩,⟨Z2224,(R Z6600 u64 64),Z2224,Z2224⟩,⟨(R u57 Z2951 57),Z7224,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z722,(R Z4355 u91 91),Z722,Z722⟩,⟨Z1570,(R Z5502 u91 91),Z1570,Z1570⟩,⟨(R u48 Z2408 48),Z6827,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3257,(R Z7361 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3586,(R Z7477 u16 16),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),Z4715,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1888 53),Z5865,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2722 53),(R Z7021 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3806,Z7650,(R u78 Z256 78)⟩,⟨Z1215,(R Z5052 u79 79),Z1215,Z1215⟩,⟨(R u48 Z2047 48),Z6350,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2881 u64 64),(R Z7131 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z546,Z4206,Z7788,Z546⟩,⟨Z1471,Z5388,Z1471,Z1471⟩,⟨(R u48 Z2247 48),Z6668,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u124 Z3083 124),Z7252,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z859,Z4405,Z859,Z859⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5558,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u48 (R Z2476 u16 16) 48),Z6870,(R u48 (R Z2476 u16 16) 48),(R u48 (R Z2476 u16 16) 48)⟩,⟨Z3337,(R Z7400 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,Z7502,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1120 86),(R Z4936 u79 79),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1939,(R (R Z6110 u16 16) u74 74),Z1939,Z1939⟩,⟨(R u117 Z2741 117),(R Z7048 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3868,(R Z7686 u64 64),(R Z328 u79 79)⟩,⟨(R u121 Z1280 121),(R Z5218 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6430,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2902,(R (R Z7169 u64 64) u74 74),Z2902,Z2902⟩⟩,⟨⟨Z618,(R Z4256 u91 91),(R Z7829 u64 64),Z618⟩,⟨(R u32 Z1501 32),Z5417,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2321,(R Z6746 u74 74),Z2321,Z2321⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7281,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z924,Z4498,Z924,Z924⟩,⟨(R Z1736 u42 42),Z5672,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2581,(R Z6902 u16 16),Z2581,Z2581⟩,⟨Z3384,(R (R Z7422 u16 16) u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3721,Z7580,(R u68 Z162 68)⟩,⟨Z1146,(R (R Z4961 u79 79) u91 91),Z1146,Z1146⟩,⟨Z1972,Z6190,Z1972,Z1972⟩,⟨(R u53 Z2759 53),(R (R Z7073 u16 16) u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3970,Z7721,(R u68 Z378 68)⟩,⟨Z1315,Z5291,Z1315,Z1315⟩,⟨Z2189,Z6528,Z2189,Z2189⟩,⟨(R u57 Z2922 57),(R Z7190 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4306,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1554 32),(R Z5475 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u48 Z2362 48),(R Z6785 u16 16),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3205 u122 122),(R Z7305 u16 16),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u4 Z976 4),Z4608,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1794,Z5700,Z1794,Z1794⟩,⟨Z2646,(R Z6936 u16 16),Z2646,Z2646⟩,⟨Z3446,(R Z7439 u16 16),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R Z7461 u16 16),(R u65 Z20 65)⟩,⟨Z1023,Z4680,Z1023,Z1023⟩,⟨(R u68 Z1848 68),Z5827,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2694 124),(R Z6981 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3776,Z7637,(R u65 Z207 65)⟩,⟨Z1179,(R Z5028 u79 79),Z1179,Z1179⟩,⟨(R u103 Z2023 103),(R Z6314 u16 16),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2834 117),(R Z7115 u74 74),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z499,(R Z4106 u79 79),Z7764,Z499⟩,⟨(R u32 Z1400 32),Z5338,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2230,Z6614,Z2230,Z2230⟩,⟨(R u57 Z3010 57),Z7229,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z728 u16 16),(R Z4366 u91 91),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1594,Z5523,Z1594,Z1594⟩,⟨Z2417,(R Z6838 u64 64),Z2417,Z2417⟩,⟨Z3263,Z7368,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,(R (R Z7482 u16 16) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1104 86),Z4730,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 Z1905 117),(R Z5970 u16 16),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2726 53),(R Z7030 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3827,(R Z7659 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨(R Z1233 u96 96),Z5194,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u103 Z2060 103),Z6370,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2890,(R (R Z7136 u64 64) u74 74),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z560 4),Z4224,(R Z7795 u64 64),(R u4 Z560 4)⟩,⟨Z1476,Z5393,Z1476,Z1476⟩,⟨(R u124 Z2276 124),(R Z6698 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3087 124),Z7259,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z888,Z4414,Z888,Z888⟩,⟨Z1659,Z5564,Z1659,Z1659⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),(R Z6877 u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,⟨Z3352,(R Z7404 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3644,Z7528,(R u4 Z150 4)⟩,⟨(R u86 Z1124 86),(R Z4943 u79 79),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1949,(R Z6126 u74 74),Z1949,Z1949⟩,⟨(R u117 Z2745 117),(R Z7056 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3876,Z7695,(R u4 Z341 4)⟩,⟨Z1291,Z5226,Z1291,Z1291⟩,⟨(R u121 Z2125 121),Z6454,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2906,(R Z7173 u16 16),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z631 78),Z4268,(R Z7836 u64 64),(R u78 Z631 78)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5425 u91 91),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2330,Z6754,Z2330,Z2330⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7287,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z938,Z4507,Z938,Z938⟩,⟨Z1744,Z5678,Z1744,Z1744⟩,⟨Z2598,Z6913,Z2598,Z2598⟩,⟨Z3413,(R Z7426 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3732,Z7588,(R u68 Z166 68)⟩,⟨Z1153,(R Z4967 u79 79),Z1153,Z1153⟩,⟨Z1976,Z6206,Z1976,Z1976⟩,⟨(R u117 Z2782 117),(R (R Z7077 u16 16) u74 74),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4060 u79 79),(R Z7729 u64 64),(R u1 Z389 1)⟩,⟨(R Z1336 u122 122),Z5308,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2207,Z6542,Z2207,Z2207⟩,⟨(R u57 Z2929 57),(R Z7194 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R Z4314 u91 91),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u32 Z1558 32),(R Z5480 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2382,(R Z6790 u16 16),Z2382,Z2382⟩,⟨Z3211,Z7330,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z984 4),Z4616,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1802 103),Z5790,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2658,(R Z6940 u16 16),Z2658,Z2658⟩,⟨Z3465,(R (R Z7443 u16 16) u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R (R Z7467 u16 16) u64 64),(R u65 Z25 65)⟩,⟨(R u53 Z1041 53),Z4692,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),Z5833,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2701 124),Z6992,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3786,(R Z7642 u64 64),(R u65 Z214 65)⟩,⟨(R u32 Z1187 32),(R Z5034 u79 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u103 Z2027 103),(R Z6326 u16 16),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7119 u74 74),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z512,(R Z4118 u79 79),(R Z7768 u64 64),Z512⟩,⟨(R u124 Z1435 124),Z5357,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2235,(R Z6628 u64 64),Z2235,Z2235⟩,⟨(R u57 Z3014 57),(R Z7237 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z811,Z4386,Z811,Z811⟩,⟨(R (R Z1603 u79 79) u96 96),Z5528,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u103 Z2441 103),(R Z6847 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u124 Z3301 124),Z7386,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,(R Z7486 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1110 86),(R Z4923 u79 79),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6024,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2731 53),(R Z7037 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z295,Z3833,Z7667,Z295⟩,⟨(R u57 Z1244 57),Z5202,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2072,(R Z6400 u64 64),Z2072,Z2072⟩,⟨Z2894,(R (R Z7144 u64 64) u74 74),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z580 68),Z4236,(R Z7811 u64 64),(R u68 Z580 68)⟩,⟨Z1485,Z5404,Z1485,Z1485⟩,⟨Z2295,(R Z6716 u16 16),Z2295,Z2295⟩,⟨(R u124 Z3097 124),Z7263,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u86 Z897 86),Z4478,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u65 Z1692 65),Z5575,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6882 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3359,(R Z7411 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3671,Z7555,(R u4 Z154 4)⟩,⟨(R u86 Z1128 86),(R Z4948 u79 79),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1961,(R Z6142 u74 74),Z1961,Z1961⟩,⟨(R u117 Z2750 117),(R Z7062 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3880,Z7701,(R u68 Z361 68)⟩,⟨Z1299,Z5233,Z1299,Z1299⟩,⟨(R u106 Z2164 106),Z6470,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2910,Z7179,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z635 78),Z4290,(R Z7841 u64 64),(R u78 Z635 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5430 u91 91),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2344,Z6767,Z2344,Z2344⟩,⟨Z3158,(R Z7292 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z956,Z4590,Z956,Z956⟩,⟨(R u106 Z1755 106),Z5683,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2608 u122 122),Z6920,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3420,(R Z7431 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3738,Z7603,(R u68 Z170 68)⟩,⟨Z1158,(R Z4974 u79 79),Z1158,Z1158⟩,⟨(R u103 Z2008 103),(R Z6232 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R (R Z7081 u16 16) u64 64) u74 74),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4066 u79 79),Z7736,(R u65 Z424 65)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z5319 u91 91),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2214,(R Z6566 u64 64),Z2214,Z2214⟩,⟨(R u121 Z2938 121),(R Z7198 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),(R Z4334 u91 91),(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R u32 Z1562 32),(R Z5486 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6816,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R Z3235 u64 64),Z7337,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z990 4),Z4620,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,Z5795,Z1815,Z1815⟩,⟨Z2662,(R Z6944 u16 16),Z2662,Z2662⟩,⟨Z3491,(R Z7449 u16 16),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R Z7454 u16 16),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),Z4636,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),Z5810,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2669,Z6973,Z2669,Z2669⟩⟩,⟨⟨Z175,Z3759,Z7621,Z175⟩,⟨Z1164,(R Z4994 u79 79),Z1164,Z1164⟩,⟨(R u103 Z2013 103),(R Z6292 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2807 53),(R Z7107 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4086 u79 79),Z7749,(R Z436 u74 74)⟩,⟨Z1363,(R Z5326 u91 91),Z1363,Z1363⟩,⟨Z2221,Z6594,Z2221,Z2221⟩,⟨(R u121 Z2943 121),Z7217,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z719,(R Z4352 u91 91),Z719,Z719⟩,⟨Z1567,(R Z5498 u91 91),Z1567,Z1567⟩,⟨(R u48 Z2404 48),Z6823,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3246,Z7351,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,(R (R Z7473 u16 16) u64 64),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4708,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1864 68),Z5859,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2710 124),Z7006,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3799,Z7647,(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1209 86),(R Z5046 u79 79),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2042,(R Z6342 u16 16),Z2042,Z2042⟩,⟨Z2859,(R Z7126 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R Z543 u91 91),(R Z4196 u91 91),Z7783,(R Z543 u91 91)⟩,⟨Z1452,Z5382,Z1452,Z1452⟩,⟨Z2240,(R Z6650 u64 64),Z2240,Z2240⟩,⟨(R u121 Z3036 121),Z7246,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4400,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1611 32),Z5554,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u48 Z2459 48),Z6863,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3327,(R Z7396 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,Z7492,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1117 86),(R Z4932 u79 79),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1929,(R Z6098 u64 64),Z1929,Z1929⟩,⟨(R u117 Z2738 117),(R Z7044 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z310,Z3854,(R Z7677 u64 64),Z310⟩,⟨(R u121 Z1270 121),(R Z5210 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z6416,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2899,(R Z7165 u74 74),Z2899,Z2899⟩⟩,⟨⟨(R Z595 u74 74),Z4250,(R Z7822 u64 64),(R Z595 u74 74)⟩,⟨Z1498,Z5411,Z1498,Z1498⟩,⟨Z2318,(R Z6736 u74 74),Z2318,Z2318⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7278,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z914,Z4492,Z914,Z914⟩,⟨Z1715,Z5582,Z1715,Z1715⟩,⟨Z2560,(R Z6895 u74 74),Z2560,Z2560⟩,⟨Z3378,(R Z7417 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3692,(R Z7577 u64 64),(R u68 Z159 68)⟩,⟨Z1136,(R (R Z4957 u79 79) u91 91),Z1136,Z1136⟩,⟨Z1968,(R Z6174 u16 16),Z1968,Z1968⟩,⟨(R u53 Z2755 53),(R (R Z7070 u16 16) u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3885,Z7713,(R u68 Z372 68)⟩,⟨Z1310,Z5281,Z1310,Z1310⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6498,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u57 Z2918 57),(R Z7187 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4298,(R Z7850 u64 64),(R u78 Z686 78)⟩,⟨(R u78 Z1545 78),(R Z5452 u91 91),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2350 48),(R Z6782 u16 16),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3182 u64 64),(R Z7300 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z969 u91 91),Z4604,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1787 u39 39),Z5696,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2634,(R Z6933 u16 16),Z2634,Z2634⟩,⟨Z3430,(R Z7436 u16 16),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3539,(R Z7458 u16 16),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),Z4674,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),Z5823,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2691 u60 60),Z6978,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u1 Z192 1),Z3763,(R Z7631 u64 64),(R u1 Z192 1)⟩,⟨Z1176,(R Z5021 u79 79),Z1176,Z1176⟩,⟨(R u103 Z2020 103),(R Z6304 u16 16),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2819 53),(R Z7112 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4098 u79 79),Z7760,(R (R Z465 u14 14) u42 42)⟩,⟨Z1394,Z5334,Z1394,Z1394⟩,⟨Z2225,Z6602,Z2225,Z2225⟩,⟨(R u57 Z2953 57),(R Z7226 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z723,(R Z4356 u91 91),Z723,Z723⟩,⟨Z1571,(R Z5504 u91 91),Z1571,Z1571⟩,⟨(R u48 Z2411 48),(R Z6828 u64 64),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3258,Z7365,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R Z7478 u16 16) u64 64),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),Z4716,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),Z5868,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2723 53),Z7023,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3808,(R Z7651 u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1218,(R Z5053 u79 79),Z1218,Z1218⟩,⟨(R u48 Z2050 48),Z6354,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2883 u64 64),(R Z7132 u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4208,(R Z7790 u64 64),(R u4 Z548 4)⟩,⟨Z1472,Z5389,Z1472,Z1472⟩,⟨(R u48 Z2249 48),(R Z6670 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u124 Z3084 124),Z7254,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z864,Z4406,Z864,Z864⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5560,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),Z6872,(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,⟨Z3339,(R Z7401 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,Z7510,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1121 86),(R (R Z4937 u79 79) u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1942,(R (R Z6112 u16 16) u74 74),Z1942,Z1942⟩,⟨(R u117 Z2742 117),(R Z7050 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,Z3873,(R Z7687 u64 64),Z334⟩,⟨(R Z1282 u91 91),(R Z5220 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6442,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2903,(R Z7170 u74 74),Z2903,Z2903⟩⟩,⟨⟨Z619,Z4258,(R Z7831 u64 64),Z619⟩,⟨(R u32 Z1504 32),(R Z5419 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2323,(R Z6749 u16 16),Z2323,Z2323⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7282 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z926,Z4500,Z926,Z926⟩,⟨(R Z1738 u42 42),Z5674,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2582,Z6904,Z2582,Z2582⟩,⟨Z3385,(R Z7423 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3722,Z7585,(R u68 Z163 68)⟩,⟨Z1150,(R (R Z4962 u79 79) u91 91),Z1150,Z1150⟩,⟨Z1973,Z6194,Z1973,Z1973⟩,⟨(R u53 Z2761 53),(R (R Z7074 u16 16) u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4054 u79 79),(R Z7726 u64 64),(R u68 Z379 68)⟩,⟨Z1316,Z5301,Z1316,Z1316⟩,⟨Z2196,(R Z6532 u64 64),Z2196,Z2196⟩,⟨(R u57 Z2926 57),(R Z7191 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4308,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1555 32),(R Z5476 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u106 Z2379 106),(R Z6786 u16 16),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3206 u122 122),(R (R Z7306 u16 16) u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u4 Z978 4),Z4613,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1796 103),Z5703,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2647,(R Z6937 u16 16),Z2647,Z2647⟩,⟨Z3460,(R Z7440 u16 16),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R Z7462 u16 16),(R u65 Z21 65)⟩,⟨(R u53 Z1036 53),Z4686,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1851 68),Z5828,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2697 124),Z6986,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3778,Z7639,(R u65 Z208 65)⟩,⟨Z1180,(R Z5030 u79 79),Z1180,Z1180⟩,⟨(R u103 Z2024 103),(R Z6316 u16 16),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7116 u74 74),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z500,(R Z4108 u79 79),(R Z7765 u64 64),Z500⟩,⟨(R u32 Z1405 32),Z5339,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2232,Z6618,Z2232,Z2232⟩,⟨(R u57 Z3011 57),Z7232,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z729 u16 16),(R Z4368 u91 91),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5524,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2420,Z6839,Z2420,Z2420⟩,⟨(R u124 Z3291 124),(R Z7369 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,(R Z7483 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1105 86),Z4732,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1907 117),Z5998,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2727 53),(R Z7033 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3828,Z7661,(R u86 (R u78 Z274 78) 86)⟩,⟨Z1235,Z5196,Z1235,Z1235⟩,⟨(R u103 Z2062 103),Z6374,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2891,(R Z7139 u74 74),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z561 4),Z4230,(R Z7796 u64 64),(R u4 Z561 4)⟩,⟨Z1479,Z5395,Z1479,Z1479⟩,⟨(R u124 Z2278 124),(R Z6700 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3088 124),Z7260,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z889 u22 22),Z4416,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u1 Z1663 1),Z5565,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6879,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,(R Z7405 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3645,(R Z7530 u64 64),(R u4 Z151 4)⟩,⟨(R u86 Z1125 86),(R Z4944 u79 79),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1951,(R Z6130 u74 74),Z1951,Z1951⟩,⟨(R u117 Z2747 117),(R Z7057 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3877,(R Z7696 u64 64),(R u4 Z346 4)⟩,⟨Z1293,Z5227,Z1293,Z1293⟩,⟨(R u121 Z2126 121),Z6456,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2907,Z7176,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z632 78),Z4278,Z7837,(R u78 Z632 78)⟩,⟨(R u86 Z1531 86),(R Z5426 u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2334,Z6758,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7288,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z940,Z4508,Z940,Z940⟩,⟨(R u106 Z1746 106),Z5679,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2602,Z6914,Z2602,Z2602⟩,⟨Z3415,(R Z7428 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3733,Z7595,(R u68 Z167 68)⟩,⟨Z1154,(R Z4970 u79 79),Z1154,Z1154⟩,⟨(R u103 Z2004 103),Z6210,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7078 u16 16) u74 74),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4062 u79 79) u91 91),Z7730,(R u1 Z392 1)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5312,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2209,Z6544,Z2209,Z2209⟩,⟨(R u121 Z2935 121),(R Z7195 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),(R Z4316 u91 91),(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u32 Z1559 32),(R Z5482 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u78 Z2383 78),(R Z6791 u16 16),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3232 u64 64),Z7333,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z986 4),Z4617,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1803 103),Z5791,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2659,(R Z6941 u16 16),Z2659,Z2659⟩,⟨Z3467,(R Z7444 u16 16),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R Z7468 u16 16),(R u65 Z26 65)⟩,⟨(R u53 Z1043 53),Z4696,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),Z5834,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2703 124),Z6995,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3787,Z7643,(R u65 Z218 65)⟩,⟨(R u32 Z1191 32),(R Z5035 u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u103 Z2028 103),(R Z6328 u16 16),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2845 117),(R Z7121 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z514,(R Z4120 u79 79),Z7777,Z514⟩,⟨(R u124 Z1436 124),Z5358,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2236,Z6630,Z2236,Z2236⟩,⟨(R u57 Z3015 57),Z7238,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4388,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5530,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u103 Z2444 103),Z6852,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7387 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R (R Z7487 u16 16) u64 64),Z88⟩,⟨(R u86 Z1113 86),(R Z4925 u79 79),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 Z1914 117),(R Z6028 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),(R (R Z7038 u16 16) u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z302,Z3835,(R Z7672 u64 64),Z302⟩,⟨(R u57 Z1245 57),Z5204,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2082 u112 112),Z6406,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2895,(R Z7158 u74 74),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z581 68),Z4238,(R Z7814 u64 64),(R u68 Z581 68)⟩,⟨Z1487,Z5406,Z1487,Z1487⟩,⟨Z2299,Z6719,Z2299,Z2299⟩,⟨(R u124 Z3098 124),(R Z7264 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z899,Z4480,Z899,Z899⟩,⟨(R u65 Z1698 65),Z5576,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6883 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3372,(R Z7412 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3672,(R Z7556 u64 64),(R u4 Z155 4)⟩,⟨Z1129,(R Z4950 u79 79),Z1129,Z1129⟩,⟨Z1962,(R Z6146 u74 74),Z1962,Z1962⟩,⟨(R u117 Z2751 117),(R Z7065 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3881,Z7703,(R u68 Z365 68)⟩,⟨Z1300,Z5234,Z1300,Z1300⟩,⟨(R u106 Z2167 106),Z6486,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2911,Z7182,Z2911,Z2911⟩⟩,⟨⟨(R Z651 u79 79),Z4292,(R Z7842 u64 64),(R Z651 u79 79)⟩,⟨(R u86 Z1535 86),(R Z5445 u91 91),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2345,Z6777,Z2345,Z2345⟩,⟨Z3175,(R Z7294 u16 16),Z3175,Z3175⟩⟩,⟨⟨(R Z964 u91 91),Z4592,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1761,Z5685,Z1761,Z1761⟩,⟨(R Z2610 u122 122),Z6923,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3422,(R Z7432 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3739,(R Z7604 u64 64),(R u68 Z171 68)⟩,⟨Z1160,(R Z4975 u79 79),Z1160,Z1160⟩,⟨(R u103 Z2009 103),(R Z6234 u16 16),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2787 117),(R Z7083 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4067 u79 79),Z7737,(R u65 Z427 65)⟩,⟨Z1346,(R Z5321 u91 91),Z1346,Z1346⟩,⟨Z2215,(R Z6568 u64 64),Z2215,Z2215⟩,⟨(R u121 Z2939 121),(R Z7199 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),(R Z4338 u91 91),(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u32 Z1563 32),(R Z5487 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6818,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3237,Z7338,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z999 68),Z4626,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,Z5802,Z1818,Z1818⟩,⟨Z2663,(R (R Z6945 u16 16) u64 64),Z2663,Z2663⟩,⟨Z3493,(R Z7450 u16 16),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R Z7455 u16 16),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),Z4642,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5812,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,Z6974,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z176 1),Z3760,(R Z7626 u64 64),(R u1 Z176 1)⟩,⟨Z1165,(R Z4998 u79 79),Z1165,Z1165⟩,⟨(R u103 Z2014 103),(R Z6294 u16 16),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2808 53),(R Z7108 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4088 u79 79),(R Z7753 u64 64),(R Z461 u14 14)⟩,⟨Z1364,Z5328,Z1364,Z1364⟩,⟨Z2222,Z6596,Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z7218,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z720,(R Z4353 u91 91),Z720,Z720⟩,⟨Z1568,(R Z5499 u91 91),Z1568,Z1568⟩,⟨(R u48 Z2405 48),Z6824,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3247,Z7353,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R Z7474 u16 16),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),Z4713,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,⟨Z2715,(R Z7008 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R Z250 u14 14),Z3801,Z7648,(R Z250 u14 14)⟩,⟨(R u86 Z1211 86),(R Z5047 u79 79),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u48 Z2044 48),(R (R Z6346 u16 16) u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2878,(R (R Z7127 u64 64) u74 74),Z2878,Z2878⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4198,Z7784,(R (R Z544 u79 79) u91 91)⟩,⟨Z1469,Z5384,Z1469,Z1469⟩,⟨Z2241,(R Z6652 u64 64),Z2241,Z2241⟩,⟨(R u121 Z3037 121),(R Z7247 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4402,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1617 32),Z5555,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u48 Z2465 48),Z6864,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3331,(R Z7397 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,(R Z7500 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1118 86),(R Z4933 u79 79),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1935,(R Z6099 u64 64),Z1935,Z1935⟩,⟨(R u117 Z2739 117),(R Z7046 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u103 Z317 103),Z3861,(R Z7681 u64 64),(R u103 Z317 103)⟩,⟨(R u121 Z1271 121),(R Z5214 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6418,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2900,(R (R Z7166 u64 64) u74 74),Z2900,Z2900⟩⟩,⟨⟨Z599,Z4252,(R Z7826 u64 64),Z599⟩,⟨Z1499,Z5413,Z1499,Z1499⟩,⟨Z2319,(R Z6738 u74 74),Z2319,Z2319⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7279,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z917,Z4494,Z917,Z917⟩,⟨Z1724,Z5583,Z1724,Z1724⟩,⟨Z2575,(R (R Z6900 u64 64) u74 74),Z2575,Z2575⟩,⟨Z3380,(R Z7420 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3718,Z7578,(R u68 Z160 68)⟩,⟨Z1137,(R (R Z4958 u79 79) u91 91),Z1137,Z1137⟩,⟨Z1969,Z6178,Z1969,Z1969⟩,⟨(R u53 Z2756 53),(R (R Z7071 u16 16) u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3886,Z7718,(R u68 Z373 68)⟩,⟨Z1311,Z5283,Z1311,Z1311⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6502,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u57 Z2920 57),(R Z7188 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4299,(R Z7851 u64 64),(R u78 Z687 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5453 u91 91),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u48 Z2351 48),(R Z6783 u16 16),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3183,(R Z7303 u16 16),Z3183,Z3183⟩⟩,⟨⟨Z970,Z4605,Z970,Z970⟩,⟨(R Z1788 u39 39),Z5697,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2635,(R Z6934 u16 16),Z2635,Z2635⟩,⟨Z3441,(R Z7437 u16 16),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R Z7459 u16 16),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),Z4676,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),Z5824,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2692 u60 60),Z6979,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z202 65),Z3764,Z7633,(R u65 Z202 65)⟩,⟨Z1177,(R Z5025 u79 79),Z1177,Z1177⟩,⟨(R u103 Z2021 103),(R Z6306 u16 16),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2821 53),(R Z7113 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4100 u79 79),(R Z7762 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1395 32),Z5335,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2226,Z6606,Z2226,Z2226⟩,⟨(R u57 Z2955 57),Z7227,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z724,(R Z4362 u91 91),Z724,Z724⟩,⟨Z1572,(R Z5505 u91 91),Z1572,Z1572⟩,⟨Z2413,Z6833,Z2413,Z2413⟩,⟨Z3259,Z7366,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,(R Z7480 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z4718,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5871,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2724 53),Z7025,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3823,Z7654,(R u78 Z263 78)⟩,⟨(R u86 Z1221 86),(R Z5056 u79 79),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2053 u39 39),Z6358,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2884 u64 64),(R Z7134 u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4218,Z7791,(R u4 Z554 4)⟩,⟨Z1473,Z5391,Z1473,Z1473⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6672 u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 Z3085 124),Z7255,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z885 u22 22),Z4407,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5561,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z6873 u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,⟨Z3341,(R Z7402 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3641,(R Z7511 u64 64),(R u4 Z144 4)⟩,⟨(R u86 Z1122 86),(R Z4938 u79 79),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1945,(R Z6114 u74 74),Z1945,Z1945⟩,⟨(R u117 Z2743 117),(R Z7051 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3874,Z7688,(R u4 Z335 4)⟩,⟨Z1288,(R Z5221 u91 91),Z1288,Z1288⟩,⟨(R u121 Z2121 121),(R Z6446 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2904,(R (R Z7171 u64 64) u74 74),Z2904,Z2904⟩⟩,⟨⟨(R Z620 u14 14),Z4260,(R Z7832 u64 64),(R Z620 u14 14)⟩,⟨Z1507,(R Z5422 u91 91),Z1507,Z1507⟩,⟨Z2325,Z6752,Z2325,Z2325⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7284,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z930,Z4505,Z930,Z930⟩,⟨(R u106 Z1740 106),Z5675,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2583,Z6905,Z2583,Z2583⟩,⟨Z3386,(R Z7424 u16 16),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3726,Z7586,(R u68 Z164 68)⟩,⟨Z1151,(R (R Z4964 u79 79) u91 91),Z1151,Z1151⟩,⟨Z1974,Z6198,Z1974,Z1974⟩,⟨(R u117 Z2780 117),(R (R Z7075 u16 16) u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z384,(R Z4056 u79 79),Z7727,Z384⟩,⟨Z1319,Z5302,Z1319,Z1319⟩,⟨Z2198,Z6534,Z2198,Z2198⟩,⟨(R u57 Z2927 57),(R Z7192 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4310,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1556 32),(R Z5477 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u106 Z2380 106),(R Z6787 u16 16),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3207 u122 122),Z7308,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u4 Z980 4),Z4614,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1797 103),Z5704,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2648,(R Z6938 u16 16),Z2648,Z2648⟩,⟨Z3462,(R Z7441 u16 16),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R Z7465 u16 16),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z4688,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z5830,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2698,Z6990,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z212 65),Z3780,Z7640,(R u65 Z212 65)⟩,⟨Z1181,(R Z5031 u79 79),Z1181,Z1181⟩,⟨(R u103 Z2025 103),(R Z6318 u16 16),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2836 117),(R (R Z7117 u64 64) u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z505,(R Z4114 u79 79),Z7766,Z505⟩,⟨(R u32 Z1406 32),Z5354,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2233,Z6622,Z2233,Z2233⟩,⟨(R u57 Z3012 57),Z7233,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z730 u16 16),Z4374,(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5526,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u103 Z2438 103),Z6842,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3292,Z7383,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,(R Z7484 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1107 86),(R Z4921 u79 79),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6002,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2728 53),(R Z7035 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,Z3829,Z7663,Z281⟩,⟨(R u57 Z1239 57),Z5199,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2066 103),Z6394,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2892,(R Z7142 u74 74),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z566 4),Z4232,Z7806,(R u4 Z566 4)⟩,⟨Z1481,Z5396,Z1481,Z1481⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6710 u64 64),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u124 Z3095 124),Z7261,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z890 u22 22),Z4418,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u1 Z1674 1),Z5572,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6880 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,(R Z7409 u16 16),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3647,(R Z7538 u64 64),(R u4 Z152 4)⟩,⟨(R u86 Z1126 86),(R Z4946 u79 79),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1954,(R Z6137 u74 74),Z1954,Z1954⟩,⟨(R u117 Z2748 117),(R Z7058 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3878,Z7699,(R u4 Z347 4)⟩,⟨Z1294,Z5229,Z1294,Z1294⟩,⟨(R u121 Z2128 121),Z6460,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2908,Z7177,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z633 78),Z4282,Z7838,(R u78 Z633 78)⟩,⟨(R u78 Z1532 78),(R Z5427 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2336,Z6762,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7289 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z941,Z4510,Z941,Z941⟩,⟨(R u106 Z1749 106),Z5681,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2605,(R Z6916 u64 64),Z2605,Z2605⟩,⟨Z3417,(R Z7429 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3735,(R Z7596 u64 64),(R u68 Z168 68)⟩,⟨Z1156,(R Z4971 u79 79),Z1156,Z1156⟩,⟨(R u103 Z2005 103),Z6226,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2784 117),(R (R Z7079 u16 16) u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4064 u79 79) u91 91),(R Z7732 u64 64),(R u1 Z398 1)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5313 u91 91),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2210,Z6562,Z2210,Z2210⟩,⟨(R u121 Z2936 121),(R Z7196 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 (R Z701 u74 74) 78),(R Z4322 u91 91),(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨(R u32 Z1560 32),(R Z5483 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u78 Z2384 78),(R (R Z6792 u16 16) u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3233 u64 64),Z7334,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z987 4),Z4618,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,Z5792,Z1805,Z1805⟩,⟨Z2660,(R Z6942 u16 16),Z2660,Z2660⟩,⟨Z3488,(R Z7447 u16 16),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7469 u16 16),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4702,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1860 68),Z5837,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2706 124),Z6999,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3789,Z7644,(R u65 Z219 65)⟩,⟨(R u32 Z1200 32),(R Z5042 u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u103 Z2029 103),(R Z6330 u16 16),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7122 u74 74),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z515,Z4190,Z7778,Z515⟩,⟨(R (R Z1441 u91 91) u96 96),Z5359,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2237,Z6634,Z2237,Z2237⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7239,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4390,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5531,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6854,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3317,Z7389,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3615,(R (R Z7488 u16 16) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1114 86),(R Z4928 u79 79),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 Z1917 117),(R Z6042 u16 16),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),(R Z7041 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z303 u39 39),Z3837,Z7673,(R Z303 u39 39)⟩,⟨(R u57 Z1248 57),Z5206,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6410,Z2083,Z2083⟩,⟨Z2896,(R Z7159 u74 74),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z589 68),Z4240,Z7818,(R u68 Z589 68)⟩,⟨Z1495,Z5407,Z1495,Z1495⟩,⟨Z2302,(R Z6730 u64 64),Z2302,Z2302⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7271 u64 64),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u86 Z901 86),Z4482,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u65 Z1700 65),Z5577,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6886 u16 16) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,(R Z7414 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3675,Z7567,(R u4 Z156 4)⟩,⟨Z1130,(R Z4951 u79 79),Z1130,Z1130⟩,⟨Z1963,(R Z6149 u74 74),Z1963,Z1963⟩,⟨(R u117 Z2752 117),(R Z7066 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3882,(R Z7704 u64 64),(R u68 Z366 68)⟩,⟨Z1302,Z5249,Z1302,Z1302⟩,⟨(R u106 Z2173 106),(R Z6490 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2914 57),Z7184,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4294,(R Z7845 u64 64),(R u78 Z680 78)⟩,⟨(R u78 Z1536 78),(R Z5446 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2346,(R Z6779 u16 16),Z2346,Z2346⟩,⟨(R Z3179 u64 64),(R Z7295 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z966,Z4598,Z966,Z966⟩,⟨Z1765,Z5686,Z1765,Z1765⟩,⟨(R Z2611 u122 122),Z6928,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3424,(R (R Z7433 u16 16) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3741,(R Z7611 u64 64),(R u68 Z172 68)⟩,⟨Z1161,(R Z4977 u79 79),Z1161,Z1161⟩,⟨(R u103 Z2010 103),Z6262,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7092 u74 74),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4068 u79 79),Z7738,(R u65 Z428 65)⟩,⟨Z1347,(R Z5322 u91 91),Z1347,Z1347⟩,⟨Z2216,Z6585,Z2216,Z2216⟩,⟨(R u121 Z2940 121),(R Z7200 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z716,(R Z4340 u91 91),Z716,Z716⟩,⟨Z1564,(R Z5494 u91 91),Z1564,Z1564⟩,⟨(R u78 Z2394 78),Z6819,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3243,Z7341,Z3243,Z3243⟩⟩,⟨⟨(R u68 Z1002 68),Z4628,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),Z5806,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,(R Z6958 u64 64),Z2665,Z2665⟩,⟨Z3495,(R Z7451 u16 16),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41232 ok41232)
