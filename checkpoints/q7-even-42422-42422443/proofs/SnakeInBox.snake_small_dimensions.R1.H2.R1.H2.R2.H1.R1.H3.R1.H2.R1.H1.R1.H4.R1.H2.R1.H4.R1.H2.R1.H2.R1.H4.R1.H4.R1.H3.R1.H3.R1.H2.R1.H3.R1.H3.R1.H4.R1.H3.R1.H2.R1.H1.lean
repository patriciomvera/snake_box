import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s28034 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 94566926106668) (lf 286725) (lf 286725)) (node (lf 15637881001) (lf 1035953265466703930) (lf 15637881001) (lf 15637881001)) (node (lf 14430134419) (lf 16845946950) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 14899773508) (lf 974899) (lf 974899))) (node (node (lf 1646737) (lf 131950455947342) (lf 1646737) (lf 1646737)) (node (lf 11879702701) (lf 9298185957018279116896) (lf 11879702701) (lf 11879702701)) (node (lf 12765696388745191374922) (lf 101164599672846) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1121530463204868280)) (node (node (lf 1812127763) (lf 1135039056419192944) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 16845488142) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108203214782563847118798886) (lf 7969849206241004863510) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375405)) (node (node (lf 4228079639) (lf 9150666019036560490540) (lf 4228079639) (lf 4228079639)) (node (lf 14027399367) (lf 1022421580024102948) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 101166076067876) (lf 1859787) (lf 1859787)) (lf 3375457))) (node (node (node (lf 1597575) (lf 1135001673158066220) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 1026940568519524430) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761367) (lf 1859806) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 15571075176) (lf 2056371) (lf 2056371))) (node (node (lf 11476885643) (lf 1144031962022789206) (lf 11476885643) (lf 11476885643)) (node (lf 1466531) (lf 9298276031209849946212) (lf 1466531) (lf 1466531)) (node (lf 140202833862875) (lf 936826793993306126) (lf 140202833862875) (lf 140202833862875)) (lf 2089087)) (node (node (lf 5838659603) (lf 8043564137036567134252) (lf 5838659603) (lf 5838659603)) (node (lf 12819308705) (lf 16845537300) (lf 12819308705) (lf 12819308705)) (node (lf 57731273498665) (lf 999887088541499418) (lf 57731273498665) (lf 57731273498665)) (lf 3277113)) (node (node (lf 2617548835) (lf 1080959575597367342) (lf 2617548835) (lf 2617548835)) (node (lf 1663115) (lf 1022435873809694758) (lf 1663115) (lf 1663115)) (node (lf 16175177901) (lf 108862791794726) (lf 16175177901) (lf 16175177901)) (lf 3309929))) (node (node (node (lf 1613957) (lf 1080959577141149742) (lf 1613957) (lf 1613957)) (node (lf 34637904994343) (lf 1135039055815114830) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609976533143) (lf 118756651761676) (lf 122609976533143) (lf 122609976533143)) (lf 2072821)) (node (node (lf 5301739535) (lf 1080987064931844192) (lf 5301739535) (lf 5301739535)) (node (lf 16577454265) (lf 1022401787203895308) (lf 16577454265) (lf 16577454265)) (node (lf 1585320401323032608) (lf 855765297222090772) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3211529)) (node (node (lf 10805780631) (lf 1135001672419328044) (lf 10805780631) (lf 10805780631)) (node (lf 11953940559313576148996) (lf 15234940950) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915977) (lf 10335518746) (lf 136904835915977) (lf 136904835915977)) (lf 3293509)) (node (node (lf 1026915284316102788) (lf 9298194936729743179822) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 43435743043599) (lf 16845766704) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 855785088431390776) (lf 7449731119) (lf 7449731119)) (lf 3473779))) (node (node (node (lf 335889) (lf 131950455947322) (lf 335889) (lf 335889)) (node (lf 131403384938639) (lf 9150593986731289870426) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564384969) (lf 84671925010446) (lf 14564384969) (lf 14564384969)) (lf 16577781975)) (node (node (lf 3288604689) (lf 1135032459483644004) (lf 3288604689) (lf 3288604689)) (node (lf 1515577) (lf 1022398488803180558) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 720658407778156566) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 10805797005) (lf 9298140892434703007788) (lf 10805797005) (lf 10805797005)) (node (lf 1035937878814244998) (lf 1022418281220735008) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 892971) (lf 8560145022098342395936) (lf 892971) (lf 892971)) (lf 3490135)) (node (node (lf 7046766631) (lf 1035945568885194810) (lf 7046766631) (lf 7046766631)) (node (lf 16174948553) (lf 15235530812) (lf 16174948553) (lf 16174948553)) (node (lf 132507191877809) (lf 127558247841852) (lf 132507191877809) (lf 132507191877809)) (lf 3506557)))) (node (node (node (node (lf 155659) (lf 981879285692973100) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 1144039658134208570) (lf 3959808043) (lf 3959808043)) (node (lf 14564352149) (lf 1044959922079203408) (lf 14564352149) (lf 14564352149)) (node (lf 111830139851395718072385586) (lf 122059078991942) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7379454317793767374980) (lf 138547525812302) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686383) (lf 9298194964217533874272) (lf 16174686383) (lf 16174686383)) (node (lf 12765696388194831515674) (lf 9529950222) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1007675)) (node (node (lf 12013723795) (lf 1144046255673950320) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 1022407285298987028) (lf 8389107757) (lf 8389107757)) (node (lf 128108608413863) (lf 104463671476246) (lf 128108608413863) (lf 128108608413863)) (lf 3408175)) (node (node (lf 1288063580436086798) (lf 9372062976718496792620) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 14564270277) (lf 1022435873675477028) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 1044925280483246116) (lf 1663147) (lf 1663147)) (lf 3514795))) (node (node (node (lf 1335443) (lf 1144008872412823596) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 1144034160575987790) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12618104419557713788998) (lf 666609714691473420) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9224480056518695862450)) (node (node (lf 9887652990688889487364) (lf 1035947770123173978) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4094107685) (lf 9298240003512342544486) (lf 4094107685) (lf 4094107685)) (node (lf 123160269373654) (lf 9530212366) (lf 123160269373654) (lf 123160269373654)) (lf 1720444884832075838)) (node (node (lf 963853893275631750) (lf 8855220876281263800364) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12752191664) (lf 1022408384944848918) (lf 12752191664) (lf 12752191664)) (node (lf 66527500738601) (lf 91269800181786) (lf 66527500738601) (lf 66527500738601)) (lf 3391803)) (node (node (lf 12013838499) (lf 8855401021365870575662) (lf 12013838499) (lf 12013838499)) (node (lf 14027415693) (lf 16845684774) (lf 14027415693) (lf 14027415693)) (node (lf 2072813) (lf 127554489745446) (lf 2072813) (lf 2072813)) (lf 3457387))) (node (node (node (lf 319495) (lf 1144009971924451374) (lf 319495) (lf 319495)) (node (lf 34637770711055) (lf 8855419057754612645974) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076798002144061571222) (lf 81373390077966) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8121147495)) (node (node (lf 783705509597364358) (lf 1144037459580928096) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12819259543) (lf 1022413881831981068) (lf 12819259543) (lf 12819259543)) (node (lf 123710025113761) (lf 104463537258516) (lf 123710025113761) (lf 123710025113761)) (lf 3326217)) (node (node (lf 12416393365) (lf 1035922479140945964) (lf 12416393365) (lf 12416393365)) (node (lf 15369543875) (lf 1022413882771505178) (lf 15369543875) (lf 15369543875)) (node (lf 136904835899593) (lf 90170691190816) (lf 136904835899593) (lf 136904835899593)) (lf 3227975)) (node (node (lf 10847144904496058220550) (lf 9298276001523035996206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12322920480632667160590) (lf 1022431476971077688) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718439) (lf 114361557975096) (lf 17114718439) (lf 17114718439)) (lf 3408249))) (node (node (node (lf 79791760605869320014184452) (lf 138546787074055) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651726) (lf 9150612001129799385178) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 136903762043081) (lf 7674566188674247294990) (lf 136903762043081) (lf 136903762043081)) (lf 66527500640313)) (node (node (lf 10805715087) (lf 1080990363332509798) (lf 10805715087) (lf 10805715087)) (node (lf 1515689) (lf 1022407284896333838) (lf 1515689) (lf 1515689)) (node (lf 107598678076771388835266596) (lf 7969714098252183502870) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162391)) (node (node (lf 87971266199692) (lf 8855446056262632734764) (lf 87971266199692) (lf 87971266199692)) (node (lf 1646665) (lf 1022425977802244128) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 7969930276531855818784) (lf 811051) (lf 811051)) (lf 3277145)) (node (node (lf 3825606697) (lf 1008926169741606970) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353737) (lf 2056252) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 108864402407486) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915282100977708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 1144040757645852730) (lf 11745452195) (lf 11745452195)) (node (lf 16443449493) (lf 124809469689944) (lf 16443449493) (lf 16443449493)) (node (lf 2007251) (lf 118761215164496) (lf 2007251) (lf 2007251))) (node (node (lf 2885787659) (lf 1008923973335646294) (lf 2885787659) (lf 2885787659)) (node (lf 16174686381) (lf 9298276029010826690656) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967331803290) (lf 855762000700489742) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 1135043454465704056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705583) (lf 124804502355988) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394278) (lf 114359276273686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244337)) (node (node (lf 1297089471455625232) (lf 981880382318657582) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638143177) (lf 15235055652) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 108862657576996) (lf 8389533805) (lf 8389533805)) (lf 3457381))) (node (node (node (lf 1089541) (lf 963865986829303854) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 1144037459110920270) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610110882003) (lf 90169349013516) (lf 122610110882003) (lf 122610110882003)) (lf 991349)) (node (node (lf 11610988683) (lf 1135026961925505114) (lf 11610988683) (lf 11610988683)) (node (lf 4093943829) (lf 9372081023002843512934) (lf 4093943829) (lf 4093943829)) (node (lf 139652943790294) (lf 87970862596116) (lf 139652943790294) (lf 139652943790294)) (lf 1148555360443678910)) (node (node (lf 5972893719) (lf 94563234955308) (lf 5972893719) (lf 5972893719)) (node (lf 12349472928) (lf 1022421579084578838) (lf 12349472928) (lf 12349472928)) (node (lf 108807751488355205487591464) (lf 101165404979226) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522875)) (node (node (lf 6778363941) (lf 8412724199592309817390) (lf 6778363941) (lf 6778363941)) (node (lf 129756332376260) (lf 1022425978875985968) (lf 129756332376260) (lf 129756332376260)) (node (lf 7584211047) (lf 104465416306736) (lf 7584211047) (lf 7584211047)) (lf 3408241))) (node (node (node (lf 1368199) (lf 123151745236997) (lf 1368199) (lf 1368199)) (node (lf 97318524510375) (lf 8855464093750886432854) (lf 97318524510375) (lf 97318524510375)) (node (lf 1777753) (lf 7010438366023221690382) (lf 1777753) (lf 1777753)) (lf 7986798679)) (node (node (lf 1187857) (lf 1035953267547095140) (lf 1187857) (lf 1187857)) (node (lf 16577454231) (lf 1022425976460066828) (lf 16577454231) (lf 16577454231)) (node (lf 123709957996704) (lf 9932865556) (lf 123709957996704) (lf 123709957996704)) (lf 3260685)) (node (node (lf 14564139161) (lf 1144008871808450604) (lf 14564139161) (lf 14564139161)) (node (lf 1876165) (lf 124804905271322) (lf 1876165) (lf 1876165)) (node (lf 9150666052579048063176) (lf 101165807632416) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457359)) (node (node (lf 11745419427) (lf 123151745400890) (lf 11745419427) (lf 11745419427)) (node (lf 53331750412305) (lf 1044959920468590648) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 12751192124) (lf 62129722499121) (lf 62129722499121)) (lf 3506553))) (node (node (node (lf 1384583) (lf 119855693643854) (lf 1384583) (lf 1384583)) (node (lf 62125695688749) (lf 9150666044325327929434) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101272217) (lf 8560009904213916385294) (lf 15101272217) (lf 15101272217)) (lf 136905775456473)) (node (node (lf 11879456909) (lf 1135033558861054054) (lf 11879456909) (lf 11879456909)) (node (lf 16711622825) (lf 124804099702798) (lf 16711622825) (lf 16711622825)) (node (lf 9003074085041039229124) (lf 90170020102166) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490079)) (node (node (lf 10738630796) (lf 8486529189186280128556) (lf 10738630796) (lf 10738630796)) (node (lf 7047028807) (lf 124809469231136) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 14899478560) (lf 1941731) (lf 1941731)) (lf 3391835)) (node (node (lf 11879653543) (lf 1135026961187029050) (lf 11879653543) (lf 11879653543)) (node (lf 6107619411) (lf 1044959920871243838) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367650955440) (lf 972881979291402302) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 1080958477495304236) (lf 1597573) (lf 1597573)) (node (lf 33538393350187) (lf 1135043453861691450) (lf 33538393350187) (lf 33538393350187)) (node (lf 134154915823764) (lf 1859676) (lf 134154915823764) (lf 134154915823764)) (node (lf 2023635) (lf 122060286951512) (lf 2023635) (lf 2023635))) (node (node (lf 10403029131) (lf 1080981567373705302) (lf 10403029131) (lf 10403029131)) (node (lf 8855234388183685070992) (lf 9298194966416557129828) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 191321466445914) (lf 107761669537806) (lf 191321466445914) (lf 191321466445914)) (lf 14020088513050138345532)) (node (node (lf 1220755) (lf 1144050653854679160) (lf 1220755) (lf 1220755)) (node (lf 2089151) (lf 124804502618132) (lf 2089151) (lf 2089151)) (node (lf 1908841) (lf 14899396630) (lf 1908841) (lf 1908841)) (lf 3424565)) (node (node (lf 15100813457) (lf 1080959575597203502) (lf 15100813457) (lf 15100813457)) (node (lf 6107553867) (lf 124805710315558) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 96768163708966) (lf 8389500973) (lf 8389500973)) (lf 3424615))) (node (node (node (lf 565253) (lf 1035923580867362862) (lf 565253) (lf 565253)) (node (lf 1062946280693907596) (lf 1080990361923141710) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110881943) (lf 9395732492) (lf 122610110881943) (lf 122610110881943)) (lf 16980582645)) (node (node (lf 1187981) (lf 1026943869403299936) (lf 1187981) (lf 1187981)) (node (lf 12819308723) (lf 9372081032898448162936) (lf 12819308723) (lf 12819308723)) (node (lf 53332555735073) (lf 91269397528596) (lf 53332555735073) (lf 53332555735073)) (lf 3416479)) (node (node (lf 3825475609) (lf 1026915279751823404) (lf 3825475609) (lf 3825475609)) (node (lf 14161600707) (lf 124804636835862) (lf 14161600707) (lf 14161600707)) (node (lf 128108608659625) (lf 7969849208440028119066) (lf 128108608659625) (lf 128108608659625)) (lf 3178821)) (node (node (lf 774711505958748292) (lf 9371954891426951331886) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129755929673868) (lf 1044959919931719728) (lf 129755929673868) (lf 129755929673868)) (node (lf 8523735143) (lf 118759067680816) (lf 8523735143) (lf 8523735143)) (lf 3539313))) (node (node (node (lf 335879) (lf 126452763508794) (lf 335879) (lf 335879)) (node (lf 131403519221927) (lf 9298276023513268551766) (lf 131403519221927) (lf 131403519221927)) (node (lf 12691792317210438467608) (lf 82472901722126) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2040055)) (node (node (lf 5435957263) (lf 1117018060839911524) (lf 5435957263) (lf 5435957263)) (node (lf 1107989974287270038) (lf 124809469067276) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1876195) (lf 7010456384819777716246) (lf 1876195) (lf 1876195)) (lf 3211535)) (node (node (lf 14698111123) (lf 9371909854331165917228) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 16845586458) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579047833768) (lf 7674701306558673305632) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260753)) (node (node (lf 1384489) (lf 136347495546938) (lf 1384489) (lf 1384489)) (node (lf 12396716465226540187664) (lf 124808529051708) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312605488510795824) (lf 13959299132) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3391869))) (node (node (node (lf 1384581) (lf 125353386082382) (lf 1384581) (lf 1384581)) (node (lf 11215841098488869093392) (lf 9372081016405773746266) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930329) (lf 90169483231246) (lf 136904298930329) (lf 136904298930329)) (lf 1121531563521933496)) (node (node (lf 14027202705) (lf 1144040758250029158) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550665770) (lf 124804099964942) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003074083391570215076) (lf 855766396733718550) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162407)) (node (node (lf 2214780943) (lf 9371972904725949218860) (lf 2214780943) (lf 2214780943)) (node (lf 5973352521) (lf 1022408385884373028) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 6789194542823244169252) (lf 1958115) (lf 1958115)) (lf 3539291)) (node (node (lf 12416524453) (lf 1080987063388209210) (lf 12416524453) (lf 12416524453)) (node (lf 1728707) (lf 124807858061382) (lf 1728707) (lf 1728707)) (node (lf 958547) (lf 127556100358206) (lf 958547) (lf 958547)) (lf 94561892663301))))) (node (node (node (node (node (lf 90119) (lf 94567060324396) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 1080989262411497530) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 1022435876628267088) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 127556503011396) (lf 811091) (lf 811091))) (node (node (lf 1384601) (lf 136348368306254) (lf 1384601) (lf 1384601)) (node (lf 132503030849709) (lf 9371972933313251541088) (lf 132503030849709) (lf 132503030849709)) (node (lf 12765696388745191374874) (lf 855761998687207438) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1024123)) (node (node (lf 10134659219) (lf 1135039055815114759) (lf 10134659219) (lf 10134659219)) (node (lf 4094124077) (lf 1022399588717477908) (lf 4094124077) (lf 4094124077)) (node (lf 108203214782563297027211302) (lf 855766398747000854) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440941)) (node (node (lf 4228079631) (lf 9298239971626505338924) (lf 4228079631) (lf 4228079631)) (node (lf 14564270279) (lf 1022424878559035428) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 855774093315112996) (lf 1859755) (lf 1859755)) (lf 3408225))) (node (node (node (lf 1204363) (lf 1144008871808172037) (lf 1204363) (lf 1204363)) (node (lf 59927477755949) (lf 1080983764853276750) (lf 59927477755949) (lf 59927477755949)) (node (lf 48934106587207) (lf 2056414) (lf 48934106587207) (lf 48934106587207)) (lf 1859795)) (node (node (lf 13624369291) (lf 1144031962157006934) (lf 13624369291) (lf 13624369291)) (node (lf 1466515) (lf 9372063007504822370404) (lf 1466515) (lf 1466515)) (node (lf 140202833862871) (lf 114358739402766) (lf 140202833862871) (lf 140202833862871)) (lf 1720444884832141422)) (node (node (lf 10256777027746147745798) (lf 8264925065921484406828) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819243169) (lf 1022401787874983958) (lf 12819243169) (lf 12819243169)) (node (lf 66528037642343) (lf 87971265249306) (lf 66528037642343) (lf 66528037642343)) (lf 3309881)) (node (node (lf 3422871587) (lf 1116988373153202222) (lf 3422871587) (lf 3422871587)) (node (lf 14698504387) (lf 124805710577702) (lf 14698504387) (lf 14698504387)) (node (lf 16980484325) (lf 114360350015526) (lf 16980484325) (lf 16980484325)) (lf 3342697))) (node (node (node (lf 1105927) (lf 1116988374160179246) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 1144046255204073550) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804116066455) (lf 14899314700) (lf 135804116066455) (lf 135804116066455)) (lf 2007269)) (node (node (lf 5301985295) (lf 1117015860944044037) (lf 5301985295) (lf 5301985295)) (node (lf 12416508055) (lf 1022405085738827788) (lf 12416508055) (lf 12416508055)) (node (lf 1585320401054597152) (lf 972858889278554132) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227913)) (node (node (lf 12416393367) (lf 1144008871808286764) (lf 12416393367) (lf 12416393367)) (node (lf 1459221259681832964) (lf 16845553686) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 136905372803301) (lf 14899429402) (lf 136905372803301) (lf 136905372803301)) (lf 3342661)) (node (node (lf 1368103) (lf 9150666020136072118318) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758551622) (lf 124806918275128) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175194343) (lf 12348522552) (lf 16175194343) (lf 16175194343)) (lf 3506547))) (node (node (node (lf 598033) (lf 136348502523962) (lf 598033) (lf 598033)) (node (lf 7010555477762724118670) (lf 9298167939321234718810) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16711885015) (lf 6051252710184853962766) (lf 16711885015) (lf 16711885015)) (lf 2023655)) (node (node (lf 5436088337) (lf 1144039658604183652) (lf 5436088337) (lf 5436088337)) (node (lf 8120639529) (lf 1022399588314824718) (lf 8120639529) (lf 8120639529)) (node (lf 57731139018789) (lf 7010483406417541988374) (lf 57731139018789) (lf 57731139018789)) (lf 3227925)) (node (node (lf 10403094669) (lf 9371927868729675431980) (lf 10403094669) (lf 10403094669)) (node (lf 8486466154191170060422) (lf 124805307662368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 104464342564896) (lf 909387) (lf 909387)) (lf 3178841)) (node (node (lf 3288670245) (lf 1080981565829988410) (lf 3288670245) (lf 3288670245)) (node (lf 16175079633) (lf 16846143548) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856689) (lf 1818684) (lf 132507057856689) (lf 132507057856689)) (lf 3539325)))) (node (node (node (node (lf 286731) (lf 1008900883457245228) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 1080990361923141690) (lf 11745468587) (lf 11745468587)) (node (lf 14161584277) (lf 15235416144) (lf 14161584277) (lf 14161584277)) (node (lf 2023669) (lf 13288308806) (lf 2023669) (lf 2023669))) (node (node (lf 1138699) (lf 139646903238734) (lf 1138699) (lf 1138699)) (node (lf 11879686313) (lf 9150666047623862812768) (lf 11879686313) (lf 11879686313)) (node (lf 122610245001371) (lf 7305766415188206534670) (lf 122610245001371) (lf 122610245001371)) (lf 2072827)) (node (node (lf 14161207443) (lf 1144046255204073479) (lf 14161207443) (lf 14161207443)) (node (lf 1423205656064114732) (lf 1022408384810631188) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 131407143297191) (lf 107762206408726) (lf 131407143297191) (lf 131407143297191)) (lf 3440943)) (node (node (lf 1288063580033433614) (lf 9372080991117006307372) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 15638012101) (lf 124805576359972) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 11006345252) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375461))) (node (node (node (lf 1597587) (lf 95666571788334) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 1080987063388209230) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12618104419557713788950) (lf 82472767504396) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2007157)) (node (node (lf 1206973497100812292) (lf 1080983764853276679) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4094107669) (lf 9372026979807314968678) (lf 4094107669) (lf 4094107669)) (node (lf 1144037465621479638) (lf 14899331086) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 14093884496544902529086)) (node (node (lf 1677910037) (lf 9150368781461153497132) (lf 1677910037) (lf 1677910037)) (node (lf 12752191648) (lf 1022413882503069718) (lf 12752191648) (lf 12752191648)) (node (lf 66528037642313) (lf 999895884634652698) (lf 66528037642313) (lf 66528037642313)) (lf 3440955)) (node (node (lf 8338730055520019054755) (lf 8855419035764380090414) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906513093) (lf 1022418282294476848) (lf 15906513093) (lf 15906513093)) (node (lf 16980484269) (lf 101166881374256) (lf 16980484269) (lf 16980484269)) (lf 3506539))) (node (node (node (lf 581639) (lf 9060335674) (lf 581639) (lf 581639)) (node (lf 91277957880799342247591950) (lf 8855446079352376918102) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 9076770979996205891734) (lf 5682272792713718054926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8121147479)) (node (node (lf 79174434898054) (lf 1144037459110920199) (lf 79174434898054) (lf 79174434898054)) (node (lf 12013854871) (lf 1022418279878557708) (lf 12013854871) (lf 12013854871)) (node (lf 123709622460577) (lf 107762072190996) (lf 123709622460577) (lf 123709622460577)) (lf 3178765)) (node (node (lf 14563877013) (lf 1080958476085739564) (lf 14563877013) (lf 14563877013)) (node (lf 1646789) (lf 124804905009178) (lf 1646789) (lf 1646789)) (node (lf 136904835899561) (lf 8560036935707285307424) (lf 136904835899561) (lf 136904835899561)) (lf 3359055)) (node (node (lf 10847144907794660253702) (lf 9372062977818008420398) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1712209) (lf 1022435875017654328) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 118759604551736) (lf 16040911023) (lf 16040911023)) (lf 3424633))) (node (node (node (lf 1106053) (lf 138547525812282) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715618958) (lf 9371972930014716657754) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136903762043033) (lf 7969714093854136991758) (lf 136903762043033) (lf 136903762043033)) (lf 13872496543863466164312)) (node (node (lf 11879456911) (lf 1117019159478976517) (lf 11879456911) (lf 11879456911)) (node (lf 1515673) (lf 1022408384407977998) (lf 1515673) (lf 1515673)) (node (lf 134705812644005) (lf 999887088273063958) (lf 134705812644005) (lf 134705812644005)) (lf 3211543)) (node (node (lf 10738679956) (lf 9150593961442522431532) (lf 10738679956) (lf 10738679956)) (node (lf 4899528773) (lf 1022431475360464928) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 114359947362336) (lf 614443) (lf 614443)) (lf 3293529)) (node (node (lf 7046832169) (lf 1035947767908483130) (lf 7046832169) (lf 7046832169)) (node (lf 132506252353681) (lf 1022425979815510078) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 7969930293024530235454) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 1035922479140667397) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 1117024657037197370) (lf 11745452171) (lf 11745452171)) (node (lf 16443285653) (lf 1044959922616074328) (lf 16443285653) (lf 16443285653)) (node (lf 2007219) (lf 13959397456) (lf 2007219) (lf 2007219))) (node (node (lf 5033271307) (lf 1026938371710943318) (lf 5033271307) (lf 5033271307)) (node (lf 132503030833297) (lf 9372063005305799114848) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126020317460381850) (lf 999903580410855438) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 14020088513050675347548)) (node (node (lf 1220629) (lf 1135043453861691399) (lf 1220629) (lf 1220629)) (node (lf 8523341883) (lf 1022421578950361108) (lf 8523341883) (lf 8523341883)) (node (lf 8781695141208057757862) (lf 118757322850326) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260721)) (node (node (lf 1319065) (lf 1008901980485533742) (lf 1319065) (lf 1319065)) (node (lf 8560262142083443769540) (lf 16845668388) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194605) (lf 118758262374436) (lf 7584194605) (lf 7584194605)) (lf 3506533))) (node (node (node (lf 106501) (lf 1008901983103090734) (lf 106501) (lf 106501)) (node (lf 792728653582860428) (lf 1080989262411497550) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441748119) (lf 91268860657676) (lf 119311441748119) (lf 119311441748119)) (lf 8389566565)) (node (node (lf 1155211) (lf 1144034161046044762) (lf 1155211) (lf 1155211)) (node (lf 11363716799950966112292) (lf 9298276037806919712880) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1843297) (lf 6493992585651732906004) (lf 1843297) (lf 1843297)) (lf 1148555360443547838)) (node (node (lf 2214797333) (lf 963864884029112364) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 1022425977131155478) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404901) (lf 855768595756974106) (lf 132506789404901) (lf 132506789404901)) (lf 3244349)) (node (node (lf 95119098552483) (lf 8855446057362144362542) (lf 95119098552483) (lf 95119098552483)) (node (lf 114362766885004) (lf 1022431476434206768) (lf 114362766885004) (lf 114362766885004)) (node (lf 8523751535) (lf 107763951239216) (lf 8523751535) (lf 8523751535)) (lf 3441009))) (node (node (node (lf 1630343) (lf 123154362794042) (lf 1630343) (lf 1630343)) (node (lf 97318524510351) (lf 9150666042126304673878) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526963769431) (lf 675618015605342222) (lf 66526963769431) (lf 66526963769431)) (lf 17114800375)) (node (node (lf 1140973581) (lf 1035953267681312868) (lf 1140973581) (lf 1140973581)) (node (lf 16577257623) (lf 1022431474018287628) (lf 16577257623) (lf 16577257623)) (node (lf 123709555343520) (lf 14899380244) (lf 123709555343520) (lf 123709555343520)) (lf 3293453)) (node (node (lf 7969822190145161576596) (lf 8412679162496524402732) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630279) (lf 138003608715290) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 855771894291857440) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490127)) (node (node (lf 127005338427555) (lf 125351037091898) (lf 127005338427555) (lf 127005338427555)) (node (lf 62127843434513) (lf 15235219512) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 13153894460) (lf 62129454063665) (lf 62129454063665)) (lf 3187075))) (node (node (node (lf 1646727) (lf 119855827861582) (lf 1646727) (lf 1646727)) (node (lf 62125695688745) (lf 9298239996915272777818) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711885001) (lf 87970459942926) (lf 16711885001) (lf 16711885001)) (lf 136905641238745)) (node (node (lf 14026940557) (lf 1135033558995271782) (lf 14026940557) (lf 14026940557)) (node (lf 16711622809) (lf 1022425976594284558) (lf 16711622809) (lf 16711622809)) (node (lf 9003074085041039229092) (lf 91269531746326) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211553)) (node (node (lf 2214813719) (lf 8855464070661142249516) (lf 2214813719) (lf 2214813719)) (node (lf 5436416069) (lf 1044959918857977888) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 127554087092256) (lf 2056429) (lf 2056429)) (lf 3440987)) (node (node (lf 12416524455) (lf 1144034160575987770) (lf 12416524455) (lf 12416524455)) (node (lf 5839151123) (lf 15235317828) (lf 5839151123) (lf 5839151123)) (node (lf 1085497268139327664) (lf 118760007204926) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 95666571689989)))) (node (node (node (node (lf 1138823) (lf 1080958477629521964) (lf 1138823) (lf 1138823)) (node (lf 33538124898341) (lf 1144050653250650170) (lf 33538124898341) (lf 33538124898341)) (node (lf 1098997070428668052) (lf 2056284) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023603) (lf 14496268376) (lf 2023603) (lf 2023603))) (node (node (lf 10403045515) (lf 1117010364392734806) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 9371981942711529554020) (lf 1466419) (lf 1466419)) (node (lf 1567320846489067610) (lf 999907978457432078) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 114852565098911132447113276)) (node (node (lf 1253525) (lf 1144052852743716988) (lf 1253525) (lf 1253525)) (node (lf 17114325167) (lf 124809469132820) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243941) (lf 127553416003606) (lf 62129454243941) (lf 62129454243941)) (lf 3473717)) (node (node (lf 1843361) (lf 1116988373153038382) (lf 1843361) (lf 1843361)) (node (lf 5302214667) (lf 1022421580158320678) (lf 5302214667) (lf 5302214667)) (node (lf 16175177957) (lf 101166210285606) (lf 16175177957) (lf 16175177957)) (lf 3457383))) (node (node (node (lf 1155205) (lf 1080959575597105157) (lf 1155205) (lf 1155205)) (node (lf 1062944631225090188) (lf 1117019159478976590) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 104463000387596) (lf 119311441649815) (lf 119311441649815)) (lf 16712114405)) (node (node (lf 11611021453) (lf 1035951066443415557) (lf 11611021453) (lf 11611021453)) (node (lf 12416606359) (lf 1022395190134030348) (lf 12416606359) (lf 12416606359)) (node (lf 53332287299617) (lf 96766955749396) (lf 53332287299617) (lf 53332287299617)) (lf 3514795)) (node (node (lf 5972959257) (lf 1035922479140782124) (lf 5972959257) (lf 5972959257)) (node (lf 8338874188302428700867) (lf 124809469149206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803303) (lf 999903581216161818) (lf 136905372803303) (lf 136905372803303)) (lf 3195205)) (node (node (lf 8412490009117514285188) (lf 9298185929530488422446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 129756332327052) (lf 11811971120) (lf 129756332327052) (lf 129756332327052)) (node (lf 7449927759) (lf 11811913776) (lf 7449927759) (lf 7449927759)) (lf 3359091))) (node (node (node (lf 598023) (lf 126450682773511) (lf 598023) (lf 598023)) (node (lf 105015240155279) (lf 9372081014206750490710) (lf 105015240155279) (lf 105015240155279)) (node (lf 12691900403601495359512) (lf 5903651735997144842254) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17114783975)) (node (node (lf 2214731789) (lf 1117018059967332359) (lf 2214731789) (lf 2214731789)) (node (lf 1107986675349635222) (lf 1044959917515800588) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1892579) (lf 7969687076654419230742) (lf 1892579) (lf 1892579)) (lf 3244303)) (node (node (lf 14698111115) (lf 8412697176895033917484) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821732469624815622) (lf 1022407286104293408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052578913616040) (lf 7969849211738563002400) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342673)) (node (node (lf 2751782949) (lf 138546787237946) (lf 2751782949) (lf 2751782949)) (node (lf 101553901350691461298454544) (lf 124809065988156) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488242360368) (lf 122060286918716) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3416479))) (node (node (node (lf 1646725) (lf 126450682937349) (lf 1646725) (lf 1646725)) (node (lf 11216124826914795094032) (lf 8486529217773582450784) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9150593986187843141784) (lf 747675609643401230) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1121531563521802424)) (node (node (lf 1204243) (lf 1117024657037197317) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 124809469083662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 122055857504278) (lf 1892455) (lf 1892455)) (lf 3227943)) (node (node (lf 4228128791) (lf 8855473077860397006892) (lf 4228128791) (lf 4228128791)) (node (lf 7047094345) (lf 1022413883442593828) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 792723698397610020) (lf 2056431) (lf 2056431)) (lf 3195229)) (node (node (lf 15637749925) (lf 1117015860944044090) (lf 15637749925) (lf 15637749925)) (node (lf 1728659) (lf 124809469542470) (lf 1728659) (lf 1728659)) (node (lf 958515) (lf 108864805060676) (lf 958515) (lf 958515)) (lf 94566925942828))))) (node (node (node (node (node (lf 155655) (lf 963864887183458348) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 1117018059967332410) (lf 3154485291) (lf 3154485291)) (node (lf 14698569875) (lf 124808529150032) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 114362497499206) (lf 811059) (lf 811059))) (node (node (lf 1646745) (lf 136348502523982) (lf 1646745) (lf 1646745)) (node (lf 11879702697) (lf 8855473106447699329120) (lf 11879702697) (lf 11879702697)) (node (lf 12765696388745191309338) (lf 122055320633358) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1040507)) (node (node (lf 10403094675) (lf 1135039056553410672) (lf 10403094675) (lf 10403094675)) (node (lf 8389107771) (lf 1022401787740766228) (lf 8389107771) (lf 8389107771)) (node (lf 131407277777095) (lf 999903580947726358) (lf 131407277777095) (lf 131407277777095)) (lf 3457325)) (node (node (lf 4228046863) (lf 9372026947921477763116) (lf 4228046863) (lf 4228046863)) (node (lf 15638012103) (lf 1022425978070679588) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 90166127984676) (lf 2056395) (lf 2056395)) (lf 3440993))) (node (node (node (lf 1335435) (lf 1144008872278605868) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 1117012562409111630) (lf 33538124849165) (lf 33538124849165)) (node (lf 48934106488855) (lf 15571116136) (lf 48934106488855) (lf 48934106488855)) (lf 1859763)) (node (node (lf 7453250302387237781643) (lf 1008926172358901850) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094107699) (lf 9372081021903331885156) (lf 4094107699) (lf 4094107699)) (node (lf 140202699612375) (lf 972855591012335630) (lf 140202699612375) (lf 140202699612375)) (lf 14093884496544902529086)) (node (node (lf 14429659287) (lf 8412499018511429255212) (lf 14429659287) (lf 14429659287)) (node (lf 12416589985) (lf 1022405086409916438) (lf 12416589985) (lf 12416589985)) (node (lf 66527500754985) (lf 90170288537626) (lf 66527500754985) (lf 66527500754985)) (lf 3326265)) (node (node (lf 11208532131) (lf 1135002771931119662) (lf 11208532131) (lf 11208532131)) (node (lf 14698504331) (lf 1044959919260631078) (lf 14698504331) (lf 14698504331)) (node (lf 1941733) (lf 118758396592166) (lf 1941733) (lf 1941733)) (lf 3359083))) (node (node (node (lf 122887) (lf 1135002772535476270) (lf 122887) (lf 122887)) (node (lf 34637904994319) (lf 1135043453861691470) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076798002144061571270) (lf 127552744914956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023543)) (node (node (lf 81605370723237347941498886) (lf 1135030259721961477) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16577405079) (lf 1022407284762116108) (lf 16577405079) (lf 16577405079)) (node (lf 123710025179345) (lf 122055723286548) (lf 123710025179345) (lf 123710025179345)) (lf 3260681)) (node (node (lf 14563877015) (lf 981879282807193644) (lf 14563877015) (lf 14563877015)) (node (lf 1614019) (lf 1022405086678351898) (lf 1614019) (lf 1614019)) (node (lf 132506789388489) (lf 127553684439066) (lf 132506789388489) (lf 132506789388489)) (lf 3162439)) (node (node (lf 56628003266595) (lf 9298239972726016966702) (lf 56628003266595) (lf 56628003266595)) (node (lf 12322920481182758551566) (lf 1022421581366280248) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114734831) (lf 104465953177656) (lf 17114734831) (lf 17114734831)) (lf 3252619))) (node (node (node (lf 335897) (lf 138546787074053) (lf 335897) (lf 335897)) (node (lf 8781505959783715651750) (lf 9371954915616207143002) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384921) (lf 720654009731645454) (lf 14564384921) (lf 14564384921)) (lf 2023639)) (node (node (lf 5436219409) (lf 1144039658738401380) (lf 5436219409) (lf 5436219409)) (node (lf 8120639513) (lf 1022401787338113038) (lf 8120639513) (lf 8120639513)) (node (lf 107598678076773038304280644) (lf 7305631311597431685142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277077)) (node (node (lf 10805747853) (lf 8412724198492798189612) (lf 10805747853) (lf 10805747853)) (node (lf 1035945575462789254) (lf 1022421579755667488) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909355) (lf 107762877497376) (lf 909355) (lf 909355)) (lf 3211609)) (node (node (lf 3825541157) (lf 1117010363385823290) (lf 3825541157) (lf 3825541157)) (node (lf 15101206673) (lf 127558583386172) (lf 15101206673) (lf 15101206673)) (node (lf 132507057660081) (lf 15570108476) (lf 132507057660081) (lf 132507057660081)) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 1008900883591462956) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 1117019159478976570) (lf 11611234467) (lf 11611234467)) (node (lf 16443449541) (lf 16846028880) (lf 16443449541) (lf 16443449541)) (node (lf 2056437) (lf 14899789894) (lf 2056437) (lf 2056437))) (node (node (lf 1006739467) (lf 139647037456462) (lf 1006739467) (lf 1006739467)) (node (lf 132503030833321) (lf 9298240000213807661152) (lf 132503030833321) (lf 132503030833321)) (node (lf 1126021967331868874) (lf 7674701296663068655630) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2089211)) (node (node (lf 12013756563) (lf 1144046255808168048) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 1022413882368851988) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 891795195766030358) (lf 135805189808295) (lf 135805189808295)) (lf 3457327)) (node (node (lf 1318945) (lf 95662746583086) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 124809469263908) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 104464611000356) (lf 1941613) (lf 1941613)) (lf 3391845))) (node (node (node (lf 1597603) (lf 95666437734446) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 1117015860944044110) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104419557713690646) (lf 8560009903114404757516) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 8389599349)) (node (node (lf 1206988890263601156) (lf 1117012563281772634) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7852236857) (lf 9298276032309361573990) (lf 7852236857) (lf 7852236857)) (node (lf 139653010940122) (lf 127552879132686) (lf 139653010940122) (lf 139653010940122)) (lf 140203773386943)) (node (node (lf 2214797335) (lf 9297942734051098345516) (lf 2214797335) (lf 2214797335)) (node (lf 12752126112) (lf 1022418280549646358) (lf 12752126112) (lf 12752126112)) (node (lf 66528037642281) (lf 96767358402586) (lf 66528037642281) (lf 66528037642281)) (lf 3473723)) (node (node (lf 1351717) (lf 9150566940944269787182) (lf 1351717) (lf 1351717)) (node (lf 14027366541) (lf 124806381404208) (lf 14027366541) (lf 14027366541)) (node (lf 1941677) (lf 122057602334768) (lf 1941677) (lf 1941677)) (lf 3285391))) (node (node (node (lf 1171591) (lf 117656804573242) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 9150593984532266614870) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061472918) (lf 5903633721598635327502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523800679)) (node (node (lf 95667176464518) (lf 1144037459715145824) (lf 95667176464518) (lf 95667176464518)) (node (lf 12819161239) (lf 124803965485068) (lf 12819161239) (lf 12819161239)) (node (lf 1013431976446263456) (lf 114359142055956) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195149)) (node (node (lf 12416458905) (lf 1116987273641574444) (lf 12416458905) (lf 12416458905)) (node (lf 15369576645) (lf 1022425977399590938) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803273) (lf 91270202834976) (lf 136905372803273) (lf 136905372803273)) (lf 3408207)) (node (node (lf 11745435815) (lf 9372080992216517935150) (lf 11745435815) (lf 11745435815)) (node (lf 53331750412361) (lf 124806918537272) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718383) (lf 12348784696) (lf 17114718383) (lf 17114718383)) (lf 3449251))) (node (node (node (lf 1187975) (lf 139647037456442) (lf 1187975) (lf 1187975)) (node (lf 8781505959233624260750) (lf 8855473103149164445786) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101272265) (lf 720654011879129102) (lf 15101272265) (lf 15101272265)) (lf 13872496543863466164280)) (node (node (lf 14026940559) (lf 1117019160485757030) (lf 14026940559) (lf 14026940559)) (node (lf 2039993) (lf 1022413881966198798) (lf 2039993) (lf 2039993)) (node (lf 128108474179749) (lf 8560009908611962896406) (lf 128108474179749) (lf 128108474179749)) (lf 3227927)) (node (node (lf 10738679948) (lf 9298167914032467279916) (lf 10738679948) (lf 10738679948)) (node (lf 5436416071) (lf 1022435873407041568) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 118757993938976) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342681)) (node (node (lf 7046897705) (lf 1080983764853276730) (lf 7046897705) (lf 7046897705)) (node (lf 1080987069898621072) (lf 1022431477373730878) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8892402629997261095088) (lf 936853182272372798) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 1035922481221517356) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 1135039055815114810) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 134154915823812) (lf 15235481688) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056439) (lf 14899871824) (lf 2056439) (lf 2056439))) (node (node (lf 1812062219) (lf 1026938371845161046) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 9372081019704308629600) (lf 16174686377) (lf 16174686377)) (node (lf 9224371956382669815962) (lf 8560145012202737745934) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14020088513050675347516)) (node (node (lf 1243006692703223812) (lf 1135043454599921784) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8523341871) (lf 1022425976996937748) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 122055857766422) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309873)) (node (node (lf 15100813465) (lf 1026916379263451182) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 1022413883576811558) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 14899511332) (lf 8389501029) (lf 8389501029)) (lf 3359079))) (node (node (node (lf 172037) (lf 1026916381612605486) (lf 172037) (lf 172037)) (node (lf 1062946280693907620) (lf 1117018059967332430) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881991) (lf 96766418878476) (lf 122610110881991) (lf 122610110881991)) (lf 1024117)) (node (node (lf 11610988683) (lf 1144034160575987719) (lf 11610988683) (lf 11610988683)) (node (lf 11363716799950966112276) (lf 9372063014101892137072) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 53332555800657) (lf 7010501419716539875348) (lf 53332555800657) (lf 53332555800657)) (lf 9408965512754617893054)) (node (node (lf 3825410069) (lf 981879282807029804) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 1022431474689376278) (lf 13356277955) (lf 13356277955)) (node (lf 136904835916005) (lf 122056125939738) (lf 136904835916005) (lf 136904835916005)) (lf 3350935)) (node (node (lf 125905692565667) (lf 9150593962542034059310) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062963874826322060) (lf 1022435874480783408) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7584211023) (lf 108863462883376) (lf 7584211023) (lf 7584211023)) (lf 3457393))) (node (node (node (lf 139271) (lf 125353386082362) (lf 139271) (lf 139271)) (node (lf 105015240155303) (lf 9298239994716249522262) (lf 105015240155303) (lf 105015240155303)) (node (lf 53332287348761) (lf 999881590177972238) (lf 53332287348761) (lf 53332287348761)) (lf 16712130791)) (node (node (lf 2214731791) (lf 1080989263820882020) (lf 2214731791) (lf 2214731791)) (node (lf 855785096216887446) (lf 1022435872064864268) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 827491) (lf 127553281785876) (lf 827491) (lf 827491)) (lf 3326221)) (node (node (lf 1269787) (lf 8855401020266358947884) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 1044959918455324698) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855486620552901755048) (lf 122056528592928) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211601)) (node (node (lf 15503581351) (lf 126450682937402) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192777) (lf 16845832248) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 1044943972181000252) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3219847))) (node (node (node (lf 1187973) (lf 123154228576334) (lf 1187973) (lf 1187973)) (node (lf 62125695688721) (lf 9372026973210245202010) (lf 62125695688721) (lf 62125695688721)) (node (lf 16711884953) (lf 738668408241160206) (lf 16711884953) (lf 16711884953)) (lf 136904835801273)) (node (node (lf 11879587985) (lf 1144040757645852677) (lf 11879587985) (lf 11879587985)) (node (lf 34638710399003) (lf 1022431474152505358) (lf 34638710399003) (lf 34638710399003)) (node (lf 8707908163813707907236) (lf 96767089967126) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244321)) (node (node (lf 2214813711) (lf 9150611975841031946284) (lf 2214813711) (lf 2214813711)) (node (lf 5973286981) (lf 15235022880) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 747687702123823140) (lf 1941707) (lf 1941707)) (lf 3473755)) (node (node (lf 15637749927) (lf 1026943867054456890) (lf 15637749927) (lf 15637749927)) (node (lf 1761491) (lf 1022431477910601798) (lf 1761491) (lf 1761491)) (node (lf 974965) (lf 12751437886) (lf 974965) (lf 974965)) (lf 139647037456389)))) (node (node (node (node (lf 1204359) (lf 1116987274648551468) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 1144052852273938490) (lf 33538393350181) (lf 33538393350181)) (node (lf 134154513055892) (lf 127558584352872) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056419) (lf 14899937368) (lf 2056419) (lf 2056419))) (node (node (lf 11476787339) (lf 1135024762768031830) (lf 11476787339) (lf 11476787339)) (node (lf 483379) (lf 9298240002412830916708) (lf 483379) (lf 483379)) (node (lf 1567320846489067610) (lf 108861181181966) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 139105000128748)) (node (node (lf 1237015) (lf 1144052852877934716) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 1044959918052671508) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 7010483408616565243930) (lf 66527500755045) (lf 66527500755045)) (lf 3522869)) (node (node (lf 15100813465) (lf 1135002771930955822) (lf 15100813465) (lf 15100813465)) (node (lf 1663171) (lf 1022425978204897318) (lf 1663171) (lf 1663171)) (node (lf 16980517101) (lf 11140562982) (lf 16980517101) (lf 16980517101)) (lf 3506535))) (node (node (node (lf 1220741) (lf 1080959577006932014) (lf 1220741) (lf 1220741)) (node (lf 1062946280693858444) (lf 1135033558256894030) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976631447) (lf 108861046964236) (lf 122609976631447) (lf 122609976631447)) (lf 2040053)) (node (node (lf 1417357) (lf 1035951068658057312) (lf 1417357) (lf 1417357)) (node (lf 12819308711) (lf 1022398488668962828) (lf 12819308711) (lf 12819308711)) (node (lf 1585320401323098192) (lf 7010591491709087449108) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3383707)) (node (node (lf 5973155865) (lf 1080958476085575724) (lf 5973155865) (lf 5973155865)) (node (lf 1613893) (lf 1044959918186889238) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 104463939911706) (lf 132506789404873) (lf 132506789404873)) (lf 3227973)) (node (node (lf 1026913085091496068) (lf 9371972905825460846638) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535523139599) (lf 15235153968) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735119) (lf 14899609648) (lf 8523735119) (lf 8523735119)) (lf 3391859))) (node (node (node (lf 139269) (lf 126452897726522) (lf 139269) (lf 139269)) (node (lf 131403519221903) (lf 8412724223781565628506) (lf 131403519221903) (lf 131403519221903)) (node (lf 12691900407449987383320) (lf 7010456380421731205134) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 17114783959)) (node (node (lf 3288473613) (lf 1117018060974129252) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974287171734) (lf 15234859020) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1859779) (lf 999883789738131478) (lf 1859779) (lf 1859779)) (lf 3293455)) (node (node (lf 119857170497674) (lf 8855419034664868462636) (lf 119857170497674) (lf 119857170497674)) (node (lf 127008023044291) (lf 1022408385615937568) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 855771896305139744) (lf 909421) (lf 909421)) (lf 3424599)) (node (node (lf 3288670247) (lf 139646433083450) (lf 3288670247) (lf 3288670247)) (node (lf 12396716473473078722576) (lf 15234465852) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312604388730732592) (lf 14496235580) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3441021))) (node (node (node (lf 1253521) (lf 126452763508814) (lf 1253521) (lf 1253521)) (node (lf 11216124826914660876304) (lf 8855464099248444571744) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 91268994875406) (lf 1794139) (lf 1794139)) (lf 9187586568371679461560)) (node (node (lf 1543675923) (lf 1117024657037197319) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 1044959917650018318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 57731273252903) (lf 10066821142) (lf 57731273252903) (lf 57731273252903)) (lf 3260711)) (node (node (lf 4228128783) (lf 9298194935630231552044) (lf 4228128783) (lf 4228128783)) (node (lf 7047159881) (lf 1022418281489170468) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 96768029491236) (lf 1958091) (lf 1958091)) (lf 3244381)) (node (node (lf 12416589993) (lf 1135030259721961530) (lf 12416589993) (lf 12416589993)) (node (lf 14698602707) (lf 1044959921408114758) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 118760409858116) (lf 974947) (lf 974947)) (lf 94561892663303))))) (node (node (node (node (node (lf 548871) (lf 963864887317676076) (lf 548871) (lf 548871)) (node (lf 3959791659) (lf 1135032458745249850) (lf 3959791659) (lf 3959791659)) (node (lf 14564352197) (lf 124809469624400) (lf 14564352197) (lf 14564352197)) (node (lf 679987) (lf 118760544075846) (lf 679987) (lf 679987))) (node (node (lf 1646761) (lf 138547391594574) (lf 1646761) (lf 1646761)) (node (lf 11879702673) (lf 9150621011627589025888) (lf 11879702673) (lf 11879702673)) (node (lf 104576584816600607743361050) (lf 1044913185855340558) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1007707)) (node (node (lf 10403111059) (lf 1144046255204073477) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860077) (lf 1022405086275698708) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777063) (lf 8560145016600784257046) (lf 131407277777063) (lf 131407277777063)) (lf 3522861)) (node (node (lf 1288063580436119566) (lf 9298276000423524368428) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 14027399365) (lf 1022431475628900388) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 122056797028388) (lf 2056363) (lf 2056363)) (lf 3490145))) (node (node (node (lf 1597579) (lf 1144008871808172039) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 1135026961187029070) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426780905495) (lf 78074720927756) (lf 65426780905495) (lf 65426780905495)) (lf 1728691)) (node (node (lf 1155085) (lf 1035947767908483077) (lf 1155085) (lf 1155085)) (node (lf 3825623077) (lf 9150666050922397696102) (lf 3825623077) (lf 3825623077)) (node (lf 1144037465621479638) (lf 118756785979406) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 1720444884832141374)) (node (node (lf 14429642899) (lf 8486285994806401679404) (lf 14429642899) (lf 14429642899)) (node (lf 104465954111648) (lf 1022407285433204758) (lf 104465954111648) (lf 104465954111648)) (node (lf 66528037642341) (lf 999890387076431898) (lf 66528037642341) (lf 66528037642341)) (lf 3359035)) (node (node (lf 11476967587) (lf 1144009971320078382) (lf 11476967587) (lf 11476967587)) (node (lf 14027415749) (lf 15235072038) (lf 14027415749) (lf 14027415749)) (node (lf 15906676909) (lf 14899527718) (lf 15906676909) (lf 15906676909)) (lf 3391851))) (node (node (node (lf 188423) (lf 1135002772669693998) (lf 188423) (lf 188423)) (node (lf 25841409253391) (lf 1144052852273938510) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191327264458147414166) (lf 666610816350584846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523817079)) (node (node (lf 96216999387275) (lf 1135030260460388448) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819259559) (lf 1022408384273760268) (lf 12819259559) (lf 12819259559)) (node (lf 123710025179297) (lf 9932603412) (lf 123710025179297) (lf 123710025179297)) (lf 3293449)) (node (node (lf 10805780629) (lf 1026915279751987244) (lf 10805780629) (lf 10805780629)) (node (lf 15369543875) (lf 1022407285701640218) (lf 15369543875) (lf 15369543875)) (node (lf 132506789388457) (lf 8560027928508030550048) (lf 132506789388457) (lf 132506789388457)) (lf 3211591)) (node (node (lf 10846892702916925472774) (lf 9372026949020989390894) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12322920481182758518798) (lf 1022425979412856888) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175194287) (lf 108863999754296) (lf 16175194287) (lf 16175194287)) (lf 3375481))) (node (node (node (lf 598057) (lf 138547391594554) (lf 598057) (lf 598057)) (node (lf 8781442908838841073806) (lf 8855464095949909688410) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 136904298930391) (lf 7010483402019495477262) (lf 136904298930391) (lf 136904298930391)) (lf 2039929)) (node (node (lf 9731956877) (lf 1080990361923141637) (lf 9731956877) (lf 9731956877)) (node (lf 1405189058262794264) (lf 1022405085873045518) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 107598678076773038304280612) (lf 7674566193072293806102) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326229)) (node (node (lf 87971266199692) (lf 8486511174787770613804) (lf 87971266199692) (lf 87971266199692)) (node (lf 1035945575395639430) (lf 1022424878290599968) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811083) (lf 108862389141536) (lf 811083) (lf 811083)) (lf 3227993)) (node (node (lf 7046766629) (lf 1135024762163740730) (lf 7046766629) (lf 7046766629)) (node (lf 16174948497) (lf 1859644) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 8560181067388035842110) (lf 132506789224625) (lf 132506789224625)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 1026915281966759980) (lf 548883) (lf 548883)) (node (lf 11611234443) (lf 1135033558256894010) (lf 11611234443) (lf 11611234443)) (node (lf 14564237461) (lf 124809066020952) (lf 14564237461) (lf 14564237461)) (node (lf 2007267) (lf 127556637229126) (lf 2007267) (lf 2007267))) (node (node (lf 1812045835) (lf 981902375571374166) (lf 1812045835) (lf 1812045835)) (node (lf 11879686289) (lf 9372026976508780085344) (lf 11879686289) (lf 11879686289)) (node (lf 1126021967331868826) (lf 7969849201842958352398) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2056411)) (node (node (lf 14161240211) (lf 1135043453861691397) (lf 14161240211) (lf 14161240211)) (node (lf 4228341807) (lf 1022418280415428628) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394310) (lf 108861718052886) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211569)) (node (node (lf 6509830169) (lf 963865983540740142) (lf 6509830169) (lf 6509830169)) (node (lf 15638077641) (lf 1044959919126413348) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 107763145932836) (lf 7584194661) (lf 7584194661)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 95666571952174) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 1135030259721961550) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104419007622332438) (lf 87970325725196) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8121131109)) (node (node (lf 1206988890464952324) (lf 1117012562409111559) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 3825508373) (lf 9372063008604333998182) (lf 3825508373) (lf 3825508373)) (node (lf 139653010940118) (lf 82473304375316) (lf 139653010940118) (lf 139653010940118)) (lf 1148555360443678942)) (node (node (lf 3825410071) (lf 9371729710346070769708) (lf 3825410071) (lf 3825410071)) (node (lf 104465954111648) (lf 124804636573718) (lf 104465954111648) (lf 104465954111648)) (node (lf 108807751456828358694338600) (lf 999900282681229338) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506491)) (node (node (lf 3020234789) (lf 9298140893534214635566) (lf 3020234789) (lf 3020234789)) (node (lf 15906513037) (lf 1022421580829409328) (lf 15906513037) (lf 15906513037)) (node (lf 1957999) (lf 11811651632) (lf 1957999) (lf 1957999)) (lf 3375473))) (node (node (node (lf 1237127) (lf 119855827861562) (lf 1237127) (lf 1237127)) (node (lf 91277957943849737030778894) (lf 9298167937122211463254) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798001593970114710) (lf 675618013457858574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523800663)) (node (node (lf 95667109314694) (lf 1035953265466703877) (lf 95667109314694) (lf 95667109314694)) (node (lf 16577454247) (lf 1022421578413490188) (lf 16577454247) (lf 16577454247)) (node (lf 123709958062240) (lf 118757188632596) (lf 123709958062240) (lf 123709958062240)) (lf 3244301)) (node (node (lf 14563942553) (lf 1135001672419491884) (lf 14563942553) (lf 14563942553)) (node (lf 15369576645) (lf 1022431474957811738) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803241) (lf 96767761055776) (lf 136905372803241) (lf 136905372803241)) (lf 3440975)) (node (node (lf 15503532199) (lf 119852807864378) (lf 15503532199) (lf 15503532199)) (node (lf 62128917192783) (lf 124809469427768) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 14899675192) (lf 1974385) (lf 1974385)) (lf 3473785))) (node (node (node (lf 1253511) (lf 117656804573262) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 9150621008329054142554) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 999887087736193038) (lf 16711950553) (lf 16711950553)) (lf 13872496543863466033208)) (node (node (lf 10805715085) (lf 1135033558256893957) (lf 10805715085) (lf 10805715085)) (node (lf 16711622825) (lf 1022418280012775438) (lf 16711622825) (lf 16711622825)) (node (lf 134705543946405) (lf 87970996813846) (lf 134705543946405) (lf 134705543946405)) (lf 3408159)) (node (node (lf 10335977612) (lf 9371954890327439704108) (lf 10335977612) (lf 10335977612)) (node (lf 5973286983) (lf 124805307924512) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 10738171936) (lf 1958125) (lf 1958125)) (lf 3359067)) (node (node (lf 11342766245) (lf 1117012562409111610) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 1022435875420307518) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 114361960628286) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 1035922481355735084) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1144046255204073530) (lf 1417261) (lf 1417261)) (node (lf 118761350267028) (lf 16846094424) (lf 118761350267028) (lf 118761350267028)) (node (lf 2023651) (lf 127557308317776) (lf 2023651) (lf 2023651))) (node (node (lf 9597722763) (lf 1035945570965700694) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 8855473108646722584676) (lf 16174686353) (lf 16174686353)) (node (lf 68725987057755) (lf 104463134605326) (lf 68725987057755) (lf 68725987057755)) (lf 14020088513050675216444)) (node (node (lf 10268876947) (lf 1144050653720461432) (lf 10268876947) (lf 10268876947)) (node (lf 1564847) (lf 1022431474555158548) (lf 1564847) (lf 1564847)) (node (lf 9076870067985174806694) (lf 10067083286) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375413)) (node (node (lf 1319057) (lf 1035923578652409902) (lf 1319057) (lf 1319057)) (node (lf 5302214723) (lf 1022418281623388198) (lf 5302214723) (lf 5302214723)) (node (lf 7315693613) (lf 127554355527716) (lf 7315693613) (lf 7315693613)) (lf 3408231))) (node (node (node (lf 303109) (lf 1035923578652311557) (lf 303109) (lf 303109)) (node (lf 8707655931444491223180) (lf 1135032458745249870) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135804653084887) (lf 101164465455116) (lf 135804653084887) (lf 135804653084887)) (lf 958565)) (node (node (lf 11611021453) (lf 1026943869269082208) (lf 11611021453) (lf 11611021453)) (node (lf 11363716799950563344404) (lf 9372081028500401651824) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 53332555800609) (lf 90169885884436) (lf 53332555800609) (lf 53332555800609)) (lf 3162371)) (node (node (lf 5972893717) (lf 1008900880973905964) (lf 5972893717) (lf 5972893717)) (node (lf 13624729795) (lf 1022435872735952918) (lf 13624729795) (lf 13624729795)) (node (lf 128108608659657) (lf 10335256602) (lf 128108608659657) (lf 128108608659657)) (lf 3547567)) (node (node (lf 125905692598437) (lf 9298167915131978907694) (lf 125905692598437) (lf 125905692598437)) (node (lf 129756332376204) (lf 124806381666352) (lf 129756332376204) (lf 129756332376204)) (node (lf 7584210991) (lf 114361021104176) (lf 7584210991) (lf 7584210991)) (lf 3482023))) (node (node (node (lf 204807) (lf 126450682773509) (lf 204807) (lf 204807)) (node (lf 97318524477583) (lf 9372026971011221946454) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526963769417) (lf 8559964868217642598414) (lf 66526963769417) (lf 66526963769417)) (lf 16712130775)) (node (node (lf 3288473615) (lf 1080989263955099748) (lf 3288473615) (lf 3288473615)) (node (lf 1107989974287270054) (lf 124803965747212) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 843875) (lf 5903651740395191353366) (lf 843875) (lf 843875)) (lf 3162383)) (node (node (lf 6107389979) (lf 9298122878036193493036) (lf 6107389979) (lf 6107389979)) (node (lf 56630151028807) (lf 15234973722) (lf 56630151028807) (lf 56630151028807)) (node (lf 9150634525732254580904) (lf 10737909792) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244369)) (node (node (lf 8486285992611741450374) (lf 131948912164922) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12396644407632502259728) (lf 124807857881148) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13577312605488510992432) (lf 13288128572) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3375485))) (node (node (node (lf 1253509) (lf 123154362794062) (lf 1253509) (lf 1253509)) (node (lf 62125695672337) (lf 9298276025712291807322) (lf 62125695672337) (lf 62125695672337)) (node (lf 136904298930377) (lf 738668410388643854) (lf 136904298930377) (lf 136904298930377)) (lf 1121531563521933528)) (node (node (lf 14027071633) (lf 1144040758115811430) (lf 14027071633) (lf 14027071633)) (node (lf 33539064487963) (lf 1022435872199081998) (lf 33539064487963) (lf 33539064487963)) (node (lf 9003056068993060733092) (lf 101165136543766) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277089)) (node (node (lf 4228128795) (lf 9298185928430976794668) (lf 4228128795) (lf 4228128795)) (node (lf 7047028805) (lf 16845635616) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 91270471270436) (lf 1941675) (lf 1941675)) (lf 3490139)) (node (node (lf 11879653541) (lf 1035951066443415610) (lf 11879653541) (lf 11879653541)) (node (lf 1794259) (lf 1022435875957178438) (lf 1794259) (lf 1794259)) (node (lf 958563) (lf 14899724350) (lf 958563) (lf 958563)) (lf 783720902222528556)))) (node (node (node (node (lf 1335431) (lf 1135001673023848492) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1080981565829988430) (lf 26941055082509) (lf 26941055082509)) (node (lf 134154915709076) (lf 1818723) (lf 134154915709076) (lf 134154915709076)) (node (lf 2056403) (lf 1818716) (lf 2056403) (lf 2056403))) (node (node (lf 13624270987) (lf 1135024762902249558) (lf 13624270987) (lf 13624270987)) (node (lf 3959840803) (lf 9372026978707803340900) (lf 3959840803) (lf 3959840803)) (node (lf 123710025195735) (lf 7969930266636251168782) (lf 123710025195735) (lf 123710025195735)) (lf 139105000128748)) (node (node (lf 5838675991) (lf 783720897055146028) (lf 5838675991) (lf 5838675991)) (node (lf 12819308721) (lf 15234924564) (lf 12819308721) (lf 12819308721)) (node (lf 57731273498697) (lf 7969714100451206758426) (lf 57731273498697) (lf 57731273498697)) (lf 3227961)) (node (node (lf 15100813457) (lf 1144009971319914542) (lf 15100813457) (lf 15100813457)) (node (lf 1794251) (lf 1022431475763118118) (lf 1794251) (lf 1794251)) (node (lf 1974509) (lf 104464745218086) (lf 1974509) (lf 1974509)) (lf 3211625))) (node (node (node (lf 1351813) (lf 1080959575597105159) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 1117024657037197390) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 114358605185036) (lf 118211661586583) (lf 118211661586583)) (lf 16980549861)) (node (node (lf 1171471) (lf 1080987063388209159) (lf 1171471) (lf 1171471)) (node (lf 12819308695) (lf 1022399588180606988) (lf 12819308695) (lf 12819308695)) (node (lf 1585320401323098144) (lf 101165002326036) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3178761)) (node (node (lf 10268893333) (lf 1116987273641410604) (lf 10268893333) (lf 10268893333)) (node (lf 1459205866317692932) (lf 10067140630) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 132506789404841) (lf 114359544709146) (lf 132506789404841) (lf 132506789404841)) (lf 3260741)) (node (node (lf 1026915284114751620) (lf 8855473078959908634670) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535523106831) (lf 11812167728) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 127555160834096) (lf 8523735087) (lf 8523735087)) (lf 3424627))) (node (node (node (lf 335877) (lf 131950321729594) (lf 335877) (lf 335877)) (node (lf 105015105872015) (lf 8855446081551400173658) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101272279) (lf 999883789201260558) (lf 15101272279) (lf 15101272279)) (lf 2089207)) (node (node (lf 5435957261) (lf 1135032459349426276) (lf 5435957261) (lf 5435957261)) (node (lf 1107989973884518550) (lf 16845471756) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1859747) (lf 84672461881366) (lf 1859747) (lf 1859747)) (lf 3178773)) (node (node (lf 10805797013) (lf 9150566939844758159404) (lf 10805797013) (lf 10805797013)) (node (lf 963880284776317062) (lf 1022413883174158368) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 893003) (lf 999903581618815008) (lf 893003) (lf 893003)) (lf 3473751)) (node (node (lf 3825541159) (lf 1026938369496236090) (lf 3825541159) (lf 3825541159)) (node (lf 15101206729) (lf 14898978876) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074417) (lf 753724) (lf 132507192074417) (lf 132507192074417)) (lf 3473789))) (node (node (node (lf 1384593) (lf 126452897726542) (lf 1384593) (lf 1384593)) (node (lf 97318524526761) (lf 9150612004428334268512) (lf 97318524526761) (lf 97318524526761)) (node (lf 51133398278171) (lf 96766553096206) (lf 51133398278171) (lf 51133398278171)) (lf 1121531562716496056)) (node (node (lf 1812111379) (lf 1135039055815114757) (lf 1812111379) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 15234875406) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 108203214782563847118798918) (lf 7674701301061115166742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309863)) (node (node (lf 1812127759) (lf 9371981911925203976236) (lf 1812127759) (lf 1812127759)) (node (lf 13490512069) (lf 124805576097828) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 7010591500505180471332) (lf 1958059) (lf 1958059)) (lf 3318163)) (node (node (lf 15637815465) (lf 1144037459110920250) (lf 15637815465) (lf 15637815465)) (node (lf 14430134467) (lf 15235334214) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 122058944774212) (lf 974931) (lf 974931)) (lf 94567060160556))))))
set_option maxRecDepth 524288 in
private def p28034 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f27aac305126d3d4e18289429ea33cf436047678ece1f147a7c6f503213d2e1f386750a9e3d3c3108f4a9e9f3d3c310c051009e185431082da9e9f1a3c346808908d63d362538c229d0f3a1c3664f4b88f23d261f580889e8f013c02882de9e8b18dc3dfc7cd0f7e18227a1c7c50ecd1b5e3e986d69e830bb433d475f8ca210a43af84fe9e7f1d5479ec7d50d993cee0a780f501113ce6306861505da19e279bc6150af618342a685e9071a19da79ac0f701113cce5ac8173168522de45b88b901113cc63cd871a8d8b1b1408a87ad0dc93a360348e8d0ed13cae79586c29e5f0de409d84bb08ba0f74796c7671e571f143ab4f2991c623940444f2781da0222792c15101113c8e14b829501113c86103830705f93c7e2e382689e2b0bf478a84889e3b0ff419c835e883f0b7c16b8107028604a220bc4170c22107a78dcef70926162c2028403041e3c66106802e9e2f0ce419a84149e2b1cc439b87789e271a3432d85c90d6138ae3478e2a9e231a2c715475d8f9a1d72787c3f709191d4e3c487529e1b38042718d949e1703e40444f098e6e1cc23cdc7b70f351f963f287270d4b1a14352860105f13c1e18982f89e0b39543eb4f038bae09bc1324f0187e2120277fc68902ae121277ec7db0f053bee3eb874b8fce1d2a751c4d71d453be632685b90d453bde2c0862309253bd61ac84fe9d6f1e1c75b4ef381d6032a34ec59d0d393bc622082de9ddf134c22f84b09ddb0e2c0444eeb9d1a01a238fc7c50e3d3ba60fd85589dcf030c655476b8ed61c8e3bf87229dcb0fc42154ee388be133a770c59f0bd13b7e2d986a29dbb171c2f747a98f5215b276dc5c50d5d3b662e382649daf197435746b98d721f6235ec6bd0fae1a5276ac35107613b4e2d68e3c8edf1f9c3b74eb78d0e121424185631d6d1aa634286a89da316f435447878d061f943f486bd0d721f5c3b88ed08d771aec3c34ed1890a120c2af85f90d253b3e170826f064d11361fc83fb005d111e2268619088d3b3634286931d4e3b2e342864d0b721a92281c4d70a053b260fa81ef09e53b1e26d84df03ad1e9635e87a50ad91dde35d87769d8b1a1476086931d871f5c35e876f0fca392a760c3990b7a1a142fa85f90d46394c2404ebf8fb61dc275ec3a1073a00ba729ce530ee13aee2d98685062a1aa274ec5ad1d393ae675287ea9d6f17fc3514eb589ba137c0174eb38c9e1a8a758c7d90fb61ec2757ce2d0f5d3ab62d98eab8d0a1a92754c0bd046d3a9e74b87e49d4b1f343cc47a78f4e15b2751c3590a051d7e3cd87b70ebd3a862b687750f6e1ea274fc29104693a7605e823a8d471a143514e9b8afe15bc71e4e998ede3a5e3f387d68e1b1edc38646ab8d0a0824188824f0d561c343db87ec9d2b033c066802300fa04a2749c6591d230bb433e4e8f85ce01a43908e8d8f5a1b12745c2a30c52042c16c4507866a0d8212cc0510a0e09640eb4e89807e07bc0d281bc9d0f1f543794e858cca04a2712c6631c4910c621884370c51052601e81490111142e26d850b0b153a0e0d281b89d0306940dd4e7d80a639f273fc3070e5139f619b835e9cf7388c1b2837f07020ec273cc05103e6022273bc48b0b1539d610585ad1ce70e7c2c54e718faa1c3a737c38107d939b60298385011139ae6b985d31ad539a618f8d4e9ccf136c346865b0c51399619083251b61398e1908d9e8e8b1f4c3a24e618d1a194c72d4e5f87be022272ec6830e4e1cbc35e86bb0fae1ddc24184850bf2157c34d4e5b8b9a0c6c358463f861e030c0c345a38d16168c31f869c9cb30bc417980889caf0e3c0444e558fce1c9a729c6b90fd134ce26a86370b2e34ca728c4d909e1393e33286289c9b0fdc720c68f1c81392e34285bd07321a8c2ff84809c93055c1804a979c5a1e0217bc2f7154e2aac54b8aa91c4f18e471d4a978d0a282c71386bd0fae18d454b83050d2d2a5e24b8a6d060a2a5a713c3130d0a1f947134e478c6a16641848694952f1a542c685950b322a5c4bd80bd06a20e7c1dc4e3f8d0a391a394c6851c7e1af43eb8e390e521ae43f48e478d4e1aa42fa855d0d2938e617d85fb1c7139163f48e438fb61ca271fc6850e4e1f9417d86010d4d389e71386a89c530a7417c42f79c522aa417b862f152e168c315869e85ef0bdc505469f8d161a7a717c4d51a6706c427442f79556191c34283130d4e1fa435c872905ee34cc0aa829d05f534ce55586470d0a0c4c35387e90d721ca47148aa91c5e34cc17e8209062e26fa717c68b02ae29b47218e2e85ef2aac323868506261a9c3f486b90f7a38a4554868b1c7e055417b815714da390c34f85750b46124c54b83ef09aa1822721c68b0c2239061cf84929c7f2aac323868506261a9c3f486b90e5238a4554829d06060c044bd8203041216ac4df82811c7b02f411c4e3b8d1638ba714caab0c8e1a143168e29092e29b4347839f07ee124c0aa8a0b06261a9c3f287e90d7a1ae43eb8729060a38e617e85610d2938a655586470d0a38e43eb86bd0fca38a271cc62d15561a1434b8305141538de1c585589c6b1a143b787710d7a1ae43eb87e90d2615743514e33955238c634585a91c5538be2d4869e8f4f1f6c3d34e2d8fce1f92715c6410d3d38a63518e278b7a28e2712c4db0b96075428b4e23866e0d9a2a9c65f0d6915462a880870aa5) (q (ReplayFast.packedGroup 6 0x39a217ec68905f9139626a84e489ff135c27f433f80720cfa1a0c039068102b601980ac815300cc05440ab806602aa057c033015d048e0238122818b011406241c9809207220e3c049038d0d0e01c8342839701240e54115806a04521adc04b06b51a9e34286a68a03135c28047898fb61e32364c7e70d911d663f387948e7f1eb439f46fd8f5a1bf2368c7ad0da11c4e3d687128e931eb43ac473d8f8a1cf237dc7c50df51bb63e286ec8dc71f1437147378f8a1d2238ec7370e391c1e39b87068ec31e243b046f18f121bc23d4c7b70f511e8e3db87b48f1f1f343e547198f9a1c623a1c7cd0f1d1cd639a87428f431cd43d1476d8e6a1db23adc7350eb51dfe3bf87a08e2b1dfc38a46ff8efe1bfa3bdc7d50ef51cee3ea873a80231f4c00846f98fa61be2304c7c30c111eae3e086088d931eec304456d8f5615b2034c6c900d11b1e36380688d831b0403446bf8d7e01a2398c7310e6e1fc47554fb58626055c17d86070d0a0bf42b586010aca3aac7d9c7e90ee31f6c3b884889da31a1476842f98d120be2180c68906010bee34482fa85ff1a2417f46938d061a4a34dc6830d351a663418698890b1a1c24244898d0e1222240c6870901120e3438482890f1a1c24344e789aa139a274c4d509d13e7e0268f9e9ef31a347bc4f5d8d1a3d72779c04d1de53d6626d8f589d2f167c74b4f1d80a63c7234ec68b0d393b6e3468eda9daf1a3476b4e85809e3a1212cc1f104b13b2626c8ec88a0f014c2834fb18b7a3aca740c1ef1d01396e3468e5a83af01440eb436380a60d8a1b3c05306cd0d86029836086bf014c1af436580a60d92711c0531c451ace34686b28d631a3435846af8d1a1aba35ac68d0d69154e3468552837700fc0dd44918d1e1242247c68f091d12563478494891b1a3c24644938d1e124a787c68f1e1d06ae26f81aa8677137419d40cf809a033a28bc4db0a2d04a60278128819b013406640c9809a0322065c04d019513ce26c84f289ef136427b451589b61452289c4db0a25144626d85108a1f136c28741b9807e06e20e0c03f038106f601f81bc837f00fc0df4e478d06391a27ac4d909e913e626c84f89f4701347d14f9b8d063e6a7cac6831f293e2601f8f8889e3166c2784f718b423dc277bc68f1ded3b1e0288ec68e471c8c17346b78442087461840118d6e00427d7c63d0cf13da67b4824e9f5b032404e809f813e162a694cd291a9a05d463e4fab88a6344a7d4c36309ba0ce431443ff87fe10040174fa79aae376425d8ddc814b160c2c080a51d693e962dc85009f4703b47cf4fa18c1e185c33b4f9f813e032a7cec04d00a2099a6bac4db03aa35d27cdc6870d1227c27ccc63b0a8619da7cbc5970362089a7cac6870d0a29e27c9c63d08ea19ea7c8cc970486367a7c7c6570c7a118c33d468188c6111a33fc67f0c161a02606c4d308ee30327c6c145028619ea7c5c63d07ee18a2177c6590a9e0bbc33c4f8980e2007c0de4f878c7a11cc33b46bd8d061af27c1c2ed062e0ca27c0ce2d0f153dde1048efd86223e023eccefd0fb1005e00b8f831eed3e162be83b89f0700ec01f8f75060a0c243fd4f818b7e1c9e34187269eff04d47474f07807a01047834f7785da3dda7bec6330b2a1a5634186949ef7136c6ba4f798ca63d7238dc71b0e0b1edc3824f77807a00fc7b6cd8b198e0abc6e14f0788de105a74bc03b00820f8c1dd46978d061a5a714c2091c5135d629d86551eb11f9629d87998b8617aa3a8c1ed1d1d1c9e34a8e970fc91c0e3db87508d7b1af439340179ec214ec4788519008213c446f80170b8e3dc440f82891cc2246c0d885b90c9a1a142cb84d50c6e139c3c587e70e4e1e5418b8501038609941018867053a0c0c783406b8b120ee200bc70305da1964422807900d63d8429d801703ae3db428c804109e2237c26a86371aea0b5c14d88670d1208243cc881f0b2e0c0c273878b0fce1c9c18782f89aeb211403a803b002601ac01f832310ce08f4064881f060635d46bd824318e93dd6148823c8e071c0c144831706593dce15987918f221edc38d4f71807600fc141820b046d1c0e4228f6d008213c446f8f610a320bb4198863709aa09bc148881f0b2e0814273878f0f9a1c0c113830310cd3dbe3c787cd0e053db602084f111be06c43cc881e9ed715fc2f74f698e1a1cb27b3c3791ea13d960d88b7e9ec7076c5d24f519ea201a27b0c63d1e713d7e0348f51015d3d762e286b09eb70f8c2f44f598b8614427a6c3f708393d2e2e382890bd51e6614887989e730bb432c867889e313642784799807600fc11e474f8f321f343a744f18c76150c278447988f200ec02085858b0a0ee279bc46308893cae3db87908d8716e427f46218f8a1b0c03443db87b6185679580688c1b1e3c3e687dc8af7050c04444799e723d2c310857b0bde3cdc347868d0c2a183414b8f231cb219ec23584791e99095612a81d68dd31f4c3744c0d88f20222310c04d00a6188433a8f59181a3d6a3dec7db0f7a1822606cc0d18020efc5804f5b8c3e013c0298615089621bc60b842518013d660278b429eaf125c7624f4b9e723cdc1f386150c1a3d2c33d85e71eae3962362c6c500d13d5e60b8bc10c3e18542c3857b009e0134028805316862c045d482671802112c1218425106139c63b286e18faa1b82366c6cd1ce2) (ReplayFast.packedGroup 6 0x1a4c74c8fa4a27b192c24b84530d263fb43354fbf879e0e642da8591092e1a4c3ef87d70fc21c0c3b786bb078a3efc242513b8eb21f5a89cc7df0f4617527a7c6211e9d44de293866aa26b0aa427351338a763ce2898c7eb0f1e19aa897c49f1f951c3e06e827901523cf4387512d8cd63fe427f512b9d56159417c51298cda449e3c787b2a24b198428751238a66170c2f447ab8f521eaa357c4a10d5d44860fd81c0a23f14d433e511d8e060f0a88dc20705f1446628c826f0bad445e1a884f0a22b14647ba510ba2161fb2889c7890f61444685787eaa21f0fd423d510d8a4e1392079c5a507620ee472880f30a961524044510b8f46175a884ce2d0d45441e31a83050d29441675786a2a2070a6c0aa8300a2030d4420e467387fa390217bc2f7150919c6084810b0ce619c431450ff8216042431443bb8b9609921d9c3bb0aea0eca87ec36b06660454870833ea1f7169c27950f9800602aa87bc0db0066011c07e86c4a1eb15dc2c483b6a1e7019c03280610ecf1d9c22c46b58b921ad2878c33f21df1cd436a50ed810611ea875c07d08f543a607983eca1cf0e141b250e58c16186420c50e38ade15f41db506b8b5a41aa870c7350dcd437e0a7847aa1bb174c71050db810e01fc1f650d986e2188286bc6630b960754288461b8aea162411a43af87520ebc2c542dd80a204fc0e6808885ab0b7430d82d4880f101c2068628a1ab085c0dc50d3821a18a2868c0fd0229433e27581bca19b13b42ad50cb858a0aec31450c98d9e02a2863d0950229431607f8114a18711041af50c18dc2045285fc65d0d6142f604680c4a177025c07380ca8d4b38b472a86a4a173189430b82daa16f3aac85ace4505f142ce11c823b216307dc0de5053892e414a776c0411dd90f6e1bc84bb01c60f6a857c78f0cd942b63258453085142ae30684e4a153180417c50a783b61852224cbf7174213f460943ff87fe1122852c64d1d963ae43614e6986fe39a2851c78f0fd5428611781baa13f2c741588b8ea13b010401d83b498eb06c463a509b81d2033284cc5bf1d55425e0bf8c66a12b1b4437250919dd64242849c6470d4d42463b4845aa11f075416f508d820e04a2845c20520a1422635486a70aba17d43495087836218dc27350858ad60c02841ce430f89420623e84aca0ff0c54353507d86261aa435385650c020c0283cc31520f141ee18287baa0f316fc35450778cbe396a83ac6490f7d41ce15081d6a0e30c3c10487c4a0df0bb47c7506d841608e2835c20b0b1541a606d80aea0cf055c17f4e9d832e07c414c81d7034a3a72832c0c306b20f227a0c63d1e81407e329901ea0c70e642e083c8a0c3172428b505f8c6a416282ec6530d65416e04b802ea083173482050598b321a4a82bc6550a2d4156140832c9c6b38d475b50538f0e1a9a741c5c11d05414606185c10499413e05e85ad04160a0411c4d0182e605dc680504d8fc2391a825c589047141261cc80c30b820f12823ce5d05f5411674c8484a0870d1420a504186361ad281fc5a709f140f61cf902ea077081c14e82fea0730b84337503788c612ba81ac5ad017a0eea30ac61507b140ce2ca86330d253c3e1cf8f0e9ebf14d47af50318cb61724357502f8b5a02f41db44819c6a12042af85630d263a9c351502d9c8a1a9a815c7830f021ae471686930aba1a8a814c51906a6143a813cdc7084a33da812c39f0b4a0d447ea84c50761408e228866aa0430fdc20a501f88de19da80ecea70d29406e0d481b8a03303b41345017866a0d7a80ac3f71faa3d7c1a8839108f6052c20e50139f761f82215c173085540462c483b2a01f1d84304500d8b92196c28b850f03ea156a805c19909a540261fa8414a00f05cc68440c78426031c134500586363c4a801cd6b1ace0efc63950018fc21a4a7ffc1071d093ff675f84809ff70cfc39a80689ff31d643e34ff78a3219aa7facd6d1ace10946774ff38336134a3dec68506260a7475587bd0fd13fc604d80c89fdf18f4239867a9fdb1ae43e44c9b8186326a7f5c19f1cb13fa610085549fcf18bc28e866c9fcb08042ac4fe388de18f433b4fe187320fc43cb879d1d7e1d4c3b08489079205fc2174fdf8e2a1b1a398c3130e623ed27eec09b019d3d7e2d28f5e9fb735cc6b686691aa13f66363871504f539ee73d8e209faf15f42464fd587ee0d4420a4fd382461ba435f4fd187fa3f2a7e7c35107ea117c32184149dab169476a4fcd8136032a143c287050a02227e5c39f09193f2618d85cd0aa53f1e14e83009eeb16947ba4fc58cba396a7e1c0ed01993f0638187749f7f05d42604fbd886a11ea7ddc6bb09793ee6639817b18b13ede0fb81c09f5b07fc2aa4fa5873212027c5c28f051602227bac6431ebf0d447284f2f8d8e1c5413e4f2186a2190c27c4f1b893e0ff42464f1588a619aa780c20906013bd60bc8d669d2b03ac0664e83840a1ea273dcdcf0cd23872734c33506c5048628e866a823f047c09080110d7d39260198f5e9c731a3c78d4e298d123c523f3c04d1f591d7e26b875e883f3d1c20f47db807e3a0a3eac6831c711f4e0718f2e8f9b194477a46ab8b7e1aaa3e5c0531cf51f163448e488f87135c7d247c18d1e3e2a3ddc6891c511b0e26b86c28f6f16847ba425580a209523dac6891e411eb63438f008f2b013c74a478d8642))) (q (q (ReplayFast.packedGroup 6 0x16ec3e650bd8b36448a850c38121853f5606990bc9ebf07dc8504f198c763d7a3e1c6431fa91b0e32687c28d6b1934361425583e2095202bc04500ad141e32d86b488f315cc23c437f86fe141a740c03f1d0138e605e84d9073e38e41dc858b02b2056c1a38f189db7194c76d52539caa0be2928c55d0ac242da927c6630a2d3bc671281d51de13c960fe8f24a49b07dc0dc444382620ccc21283410886116a925c37901ca1afa27bc64309ed49261c08364a48f102c2098628a48b19a417352438cc21452920c0470262188291fc63b09e548f62f18231053101860338061015e43bc1a042618426098404f523b81da3f3291cc0ff026e045291bc1ed246b04f43105233827a19a422e400780721cf43108007067d48c60758ff0a45f173c13e522d9d0e0642915d00d0aa148a60a780f71dd9395e0ff8e568143028c050858aa44f03e40ff85e7053148960d381bca4470d4489052218b3e162a79ac1411e69487e32e8f5c8fcf03ac3f3521d87020d82875c1f9046516762ce8f1084d70204875426384d615fc131521b8b6e093290cc53521ad485e309869ea42b1fc435452138922124c1fe84aea41f05049078129080a1232905d20b030d48460748fcca41f05048d1908d092548361fe84a50919482e37887eea413184c16c52078b22441a902c62d228d480e1ac851d0ebd434609590d0a4033a148d18628a3ff110409451fd81c63d3a869cf3d23bd043e08790d2a3f302348fc51fb8aa23c862d28f20a3e309248f851f981a602aa8fbc1a1038d47d601c83731dd547ce1c18088a3e313f40e551ef8d9e02aa8f0cf5123c143c687891e0847b03b40654233846615dc11e51ed805206f28f5c4ed037947a60a791b2a183116c8608764a3cf0e041af51e58372459c0de51e3870a0d7a8f0c0df0155477e04780aaa3bb080404451db87ee124a8ecc0cd063612ba8ebc0e90195150e2a1859b0bd547561b991c5a38a472a8e9d0ff025147460a88e78a39f0b241688628a39b0e0c1af51cb8de60642160c10302510ae616082b90c5147260fd8e6ca38b3cf439d91c4a38f197c35951c5867e003405550d98096436200ac015003a0222009c013003602228e1c00f001243c405551c1a1fe46a28dfc04b06663fea8dec133218946ee21c91b6a37300d40c886f30dea1b84002c621000a04523edc1ef0fb51b1601a86c4a2db16848b651b7828a42328dac3f5089d46ce01d80ef01111d1e19f873b0e8d46c6316869484a7094c12e858aa35f03fc87e51ad810602142848558a3570e2c86644eb89d63a228d4c145087204a28d3c04906e213f436386ff0391469607f8e71826e04547388458a34710f40858128a343066c18c84aea33f0fd4231863d083546761f6859f0771405e1bf90169caf03e472b519b84ae075c01280c8a33300e41ba8eeaa32f1e243cb519581363ad28c7c583231d464e027805121712c465888b7d17860ac4587519181aa2bd28c7c23b216208e28c6c4fd05ed462e2d591898c1e1a7a8c3c0df015d3d8e8c38f63171d46060739180a163136426f90b09623462458882a91611462615582af16fd461e0f381e116f12e0e01c80371705461606d80e315a5460e024804515d5460604b80c8a2ff45f45dc81dd174945f60f581e1172945ae1c1916aa2f71ea439682fea2f3090c57e517789b2137c7d44a7ba2ea29ec2938a84a2eb14742918a7c8e2f395438b4b6789c62d9a8b9c04b008e2cca797c0e11e5d2f365b084b71799303e30b862309b613741b0844a97a7309460a866917a5301660284bb0972303a602cc05096e300a8b8c4d909be07ec0de516f87e2120a8b6c2930bdd1dfe3bf86c6a2d7136c26e843506c51dae01e876aa2d30e3487583ec868701a439a8342a2cb3f7c13c51639d12099237cc6f90d7d3ea60fc81bc98232fec608842516753a3614185ea8f4307c40eb476b820a026475a472581f20fb2286c15b02b200ba21fc5b30c8e3aaa02bc04700ae3162169ce8d08b10b2e173876b08b5016e2b7857704d1015e57f8b01009231f40258c9d05a6143421f85091f52015c65382cb039e101c72884f70b4e1f6a02bcfa909c2012463e82c31902012c64e82d30a1232b427d805700b60164334852f0f421c941734fa9809231f41618c811d1231e446dc2a9191110fe0258c9d009231f41698509195a190c1618e891902459463c42d3809231f40258c9d009e2c0457f82d305960b0c64088db087610fc7c78ca70c863a247d48c7922c632b246dcc81009231f40258c9d11b618f43218e8918f23ea46569165a2c6329c20891609f5307d48b248db809632747348c81009231f45808fa9010e0e0c1c28fef194e236c74487db22cf169c72848db995a326463c84f711b545961c28556a2c7190c31e88db1932104c8b0c2af1891236e33484e311b5110e39f8768887f10fc2218628a15b0fc4856515f89f207ec728515d8b5a08ea886c62f2219456e07b80f90659456607880f90769455e0748ff08bcb17942f0858aa2ab0e7c248515387e212228a8c5f1064a19fa8a7ce590112153c33f514d852217aa884d1090f8d452e0fc81c0a293193c1f88480a28f4074351513f87e244fa240c497090117ce79185f18be615bc2f84f5b8b3e3d6a3e6c4d70f99451631c869ca28706146325141828204a289fc4971d33) (ReplayFast.packedGroup 6 0x5b2842d08509114e160d2918ea04b40947875039a0720cc29c1d10d226e0cf42288414a26f18bc89b528f871210727adc59f07c60e441c4928f1eb54e0623684d29f6b082c11a4e299f6a3914714537f8416171c14182648ac73c243f8872f0eee0fc4755856309114df629187cca6f716f475553718b7e4dc29bcc3e309a54dde33085cb0a214dd60cd832ca6e708b4118858aa6e316f44d2536f8b86144a9b6c3e309a14b7633585d508a24b72845c27121154dae05983a1076d4c4e2d89312a6d3030c8315367a4a24072892c5cb2249143e2e186610a66143a9b2c39f24254d8e2d085eaa677167c1489362a567170c99d45ab8b563c4274dc527256538e674d8e38a6c717ac14880bd1da6397c3db820d231d42762cf909ca6c3391c49b535fa512145a9adc56f26b54d762c88692a6b7438c1dc838707d94d6603e8298a6af010401d83b8a6ab14742cb8790a6a7098c109823ca233084488c524b8022492a9a8c30920394cee2cd933aa69f191c76f534d8b663aca2b6c5970ad91eee18787baa697136c2a88c249edf163c13890871ede3e5a3c8c1b1210e1e4415b4717853a081c0d882ff0e2e0ada9a4c31322353b761448edca68f0a7432390b7862216fc10490b6854f14747f382a709cd26c682789b0a68b02fc136534385fe4d0672a878aa67f055c34490710ad21cac9588488a67b0f2c824533b8a6617aa99cc2eb03260cba96ac39925a94cde32f84a90d654cd61448262a66715fc11c53318b7e4812997c59b1ca14cb60e882d6892b189c95f83a309294cae2de859924094ca68278936a64f0d1c19d5269880649a4246532582b60e9424a532383a23bca990c9d1263f16f4351531d8a3a1b0a98dc5a104714c660aa8e408f4b135c3d253178a3a421a77ec307040e166477e50998622426298ac20b0b9a0a041348265217607340e882390466169c0de53138a464b2c76785d6991f0c3c0618c8ea623082c14083baa61f163c3d4530d89523f22985c16b02e202640ae519b83e2466a984c30f24894c1e85d8166a60b081c187827120a14c0e32f930186323d7295fc2a1257d4bfe85d8266a4db082c93652fd9bba37943348dc2a5f7197431452f99c5a10fa7acc6631eb14bde34785c71ce94bd61f38e78a5e702f40b6520d873e4832978cd6d194e05e468952ef894a3b5a976c65f0d61427603d8041007601d48ce909ca5d706340b452e9a5520ee2973c5c90a1d4b96020803f09f1111632e8444a5c70f8c81e52e1873e0eda200c1270802044296fc53321ad41d626b90748e3b1c743f152dd8796133288cc1d322314b6e1bd8620a5b3195428752d78b4a48fa0e4c6fb03914b562e087a8a5a7014402985169e7f3cfc1eb52d1834a0b6a967c1a503ad14062d885230c921402966c3cb205d4b2e29186490cd94b262da85d6a55f135c95741ab854206aa87ac0bd21ea3b4a963c4d70b761ea2962c3fd0c511e962dd87a4a58700b4960c34724fd4afe151802ea57b198c28a52bb83aa0b5a93dd0d724f6389295cc2bd04d14ade04280830ab54ad62c785270ba94ace8869113a2261752958c5670f7d4abe32887bea55b172432d8510a5570b8476445698d121dcc3bc87bf1e1215a41804fe186b23f843e652a98aea162411d52a7a17605b2952c03f007608ca951c15d020a05c2950c02b02b94a7e087815c9ce7167c739529d99f605e4642529b817a05c294cc39909114a5e5598a9d0a3a2aa294ac52715594a4e0c68170a52315bc947c57d07614a362db85d6a51701a43ad83d6a513014c1ae802ea50f07cc0eb47598eb21eba942c14502510eee0ea83baa11f198c84752838a462a6a779c2651de609b2940c02701953fe60e882629d9319242d885230a023fe43364e3787660edc0208ebc8a0716ec1ac8fe10a0513ce76484f31c6e13e293fc4f922be06e27feceb307e23ff43f4527d8f4a1eba93dc201070a156a93cc29124ef16842f752759b1a089461d527383aa498416f82d70056050c094527183aa198c86b82d70a320b8433651198b96099488c8510a4df14642eb526d8b8e0a0c2d085eb046a14640d6926a835708440e881aa9e3b435c71283851e3a39f4249526b8b2a18cc2735269874a00ba201c4030746123272fc39f017a16b41dc43e587ca397a933d111087d45ee344917aa4cb08042ad510b8b66163c21f852722153c0e2e590d703aa146478152638b8e082c14185a104ca3a2411a52538fae15949294e2982ae1aa435385650ac617fc71452619c4a478c86b525f9c8e3a9c83c525d8b7e030c9058eaaa25f0ff489750b38b5a42ca92dcf111c7615bc30586b0a25344a42eb5259861208141388e471f2e495e38387e2a03b40747554f4987d23d2292ac5910c6a191c21f85270fda1fac3f48f2b0f1e1ae4273866d05521a52922d1071e0a41ea88dc29d0606446a08fc047023d46e609991b8859704f416540f38c7603ca860c137218146fe1b591bea34f07848d343db82760f6a221c36f088548f609e9244a46f0df491b51f183c247c2902c647240943de09690f685bb00f416e50158c864052919c1ff247947ae1be92329e6b013c79a50eb83fa43aa8cdc0eb233546ae09981149fcf19247f34f418cb23d028c7c1fb23d5433e0fd90ce858304fc160512383f646aa886c58f2219430e2b8918e8f9b)) (q (ReplayFast.packedGroup 6 0x409e3f69078a0033c243f88ed09fc316cc3544a11840a09c490d4a0f8a361f32506c6511fc1282e28d93949403171c73949f786363d724f5c38503f6156a4f0c6130c164aea2f1c5e30b1527569bf85a1050607342f585ef071e155a4d3c5c7051217b24cbc64722224d3a49dc5b50b6e269a42ec5230a362a8242dc46f10b318f433d477f84064202298c77f0a6119160be8ca884ff0e0c1b141b393aa09fc31e8a0d03662844323885b13d639340aa8641141e190c50085950c5616f48a383091276413c72f80bd132e104c18a929324b906ce42d89eb04fe3c3c3208a0f036627dc31e8a0d0c86280425289e108a6192c32287c90fa21ae435d8e47127640f472f80bd0796104c94984c28c8b44dc9818a0a84ff216c4f583f710b2217413f893b0c8a08342c484930a1a0d1472f464584fe24ec813885b13d606cc81e8e5f1da60d2c14783ec84ff216c4f583f70d1e216442e8e4d02b6056475a90271416164c7188a0f04fe18a4322905310b627ac1fb86351c8e1f5c9c18e2d141a3b7c800427f90b627ac726839f07ee0a6c31a8e4706121f7c3ee8f2b0e3209fc20e811302c60adc1dc81b10b4a2802829d027141638c45078593132e16dc1388e4724b21f7c50087a324de3dd2813c59d141e409c4cb93031422418c829908185223b4a831c85b13d6393442c885d20c6397c10683450a19418e2ce8a0f26062844813899720a7497c49d503985224c6a813c85b13d6216442e85c707ee39341cf859f02b2056c75a8e73042214341a283b902c61072800ce6114213ade31a8fbe9a83028494f485b836627dc23e8e31141e125c42d8d411d6e0c6499b4eb78cba275472d8997018632a485d8fdd02d935060d989f71c62283c68bc4972102387a59fc7871d6e414c35487770bea1574800485b836627dc7188a0f092e387c23e885b195212b40cb819303662cfc18d89970186275259fcdf5030606146a08d1702c2057c8dd8107211a43940ae921f0d620e849ad485b836627dc7188a0f092e387c0cb885b20ee033242dc1b32101215e04d815c8bff046c20b442b8696105a0d9c42b036627ac2508a11093e27844ea8fb10fd21ae47188a0f277a17fc3dfc6350d2917fe7188a0f0c6a10ac0d989eb0942284424f89e113aa3ec43f486b91c62283c723893b03361fb438185bd0bfe134c1e5924925360b043df8d0f1ace05e41e347bf885606cc4f5849f13c212cc4ea84a11422193c7d887eb0f1e38c4507819b0fd21ae4723893b0bfe134c9248857084a108c341885910ba046c1608b3f0f7e0a9481382e907c9215e4f0885b10ae381c1aa90391e82283281ccd6d0cde19ac17081ed055204e49d883311b260a449d045ff885606cc4f584a11422127c4f089d51f621fa435c8e31141e391c49d864f03361fac3c7885910ba1144236846f08e228347c59038884f0efc68841b3884e265c21581b302aa17fc3eb8e31141e391c9e144278336109c50890790fda1c0c83189e108be134c99e89d4a0c710ac213847d084212c2213c42b036605542ff87c71c62283c259885b10ae128c4f089d507e20e6424487750e06066c83b89971fba030c824906318e60f2c071835509a611448dd846f18b2283409684270c5a19bc33581ed1e9d06ce0cd931f0fbe1c0c79593cb1c62283c31a81b312760c240b68d5702ea38be85d8c8884ff0cf41a88e2f140106ce7188a0f277a216442e85ad017a27540b4811b02324f3450081b3067a103c27484d3035a0f2c1f29049132e082c13f41b38b5a216442e83b307720f2c1f285891d7a41240d9899704ff09fc11b53cd8c860d441d9915f07c94ef62c885990b2a282c49d8a0107c602f49de531f9c62283c0cd931ea797066c21585ff0fae38c4507931f9c8e4bcc49d45ff8ede38b49e584890bfe0fc44f084a313aa4c7c50853cb87322752215c42b1422477618c91c69dc70e3c8ee442b885627ac8aa83f7091a066c77184d1099e35c47d191b7279332ac0bc8d1888574db450585b303363b8c2678d7113c211441f8864f1d6627543f587e907321d7475f842b09114db60cd936c8fb30f3c2c884bd0fb21a4a9c1c7df0fba3cac3c79382a78f191c351454385223b4c2bf8542a78b125c81953c3a09e24ea9c1d383204628029e0c5f90d254efe1c48041009a03ac79253bd86a20eca9ddc39f213910c678784d9202a10c43e153b987e23e929dbc33d022610729dac0fd0d8938a61898e28a62f165c98b534b89b24d2a961c5a5258539ce3478e72a47b07b491e5015a02a40963219024a767193c9bd509d9d2e4272988c3172621421e2cb9086a03f18f480f53b185020cc27dac2811f693dce2cb908703623dca9d7c59f0bd54eb609986c4a75712842b785750d5e186424653a98ea61cba973c65b25cd4e9e181898aa74b14649cb53a389423f2a9d0c1f71ada3d3c06880db053208bc620539f87c63fca9cecebf0f594cee1488ed30afe4cea71cd2a50d1e38e29cdc7a3272d449e2c78527226e449c9cb53998f0612f29cbc5b5079e17529cac5b10ba94e4e10482f8a56b16d41e792b4a10b390c75f9084a2cf190c8b34e8d8b42171c7465391879e17629c7c5b30ba94e36110870e9ceb1a3c26d85cb1ce94e2e1a88e5ea7131e3c811c6431eea0d4428c9023082901ae14880bd06a201ac769538782aa) (ReplayFast.packedGroup 6 0x6ca47dcef51a1d1d7e425845f08de218c029805100e201cc228884d07e21cac43585a30b3a3c4442a855b0ade480c28981b28e570fc4395886d0faa06cc1ac85bb24061d7c88a88548fab172432d92d28e5718b432583f100a601442de8eb30fd61d743c784290cd60d6428c81b326de3dd42d5c8610df2215229dc3bf18a5124629d92d888ab00fc8e4442d809e014c22743f38cca0a84314439b862641fc7228f00872f19643e042fd884a346217dc05323e507162c4857726ad047e5098e310b5629c408f8ab515660c4c4fd87e91c861ae47268155060a1f5208fc49113860bf4395875d0e5a1c0c386830f04120bec47e88fb14a628fc2e080c320a2093c1cb81dd018617043288359038a047a1cbd26f154d0bf618782090b5629c47268e3102aa2acc18282fc823f0f1c1e483cd07a20e6c1cb811f085e10b41f984552495270e2d5920d14e126d60e193449303050c84645ab8b56190471d85ab956616ac4c089b5060a284a4daca1305f6125c14e8157208e0c3c4da45ab95660bec24b905f0fae39543b783091426081c2414491a0ee270a17dc49100d60bec5388a13150e2acc2d58981060638a2543c49100d60bec5388a61860a38a24b5c1391e9d230e7a1845c892301ac55a8319118512362df8726880716649a842fb85f62acc2018ab51e1e28fc24f8a5314260c4c2d5896b13010bee509830508062ad4787849f14a6193c51f85bd1426494c3f48e4306260fdc98c829d05f5100e201857d0cbe1aba201c4a10806123478d84910c32294c3579031147e1734553836706b2270c51f8fdd1935230e350865f11861dd43818a4d14a628fc83b86b30d623c4c4e184a10b5e2a9c538835901860e641e44a4d8946471a516c39927723f041e449fb9da228fa4dad04f1385158e1f88563210a0c043f485651d55230e55a8a1311861acc250815714e1230e55a86b3094612845298a71147e0fc494c479d9d963ae4361456d8c9e3aaa0c5c6511d4501ae0358e31152101ae0358f77136a39d40aa8a930ada1bc451680c303161e745308a2d13f63ddc4da856d0de239d40aa920d149a18fc2e080c304122a4c543872d0e1a1e6c461824e950f41ec4fd48c38b82030c4fd8209152615b43a988c320a20774070926f150e0d643e681c507920f1c1cd839706f6047a7bbd07700d539d63ce8a61073e1e748ed8a60952727ec18993a11525354e77b868f091e124c1d183a5095e4afc32f862892d7446c72293b28f3b1e7454885a912d52a2e26a930e92d71e747888a90816702cc1dc479d93f625ac82789b5061e1e724b5c96b0b3227ec1838207053a18d49e886bd8d7a0bfa53fc4db09b2155a3cec06b0632354a035c79d0b3225ac2ca8a7f0b1a3ddc0358a8a8f3b1e7418289fa8f3b2a4c3ce8e74a16b1f7c826cf2b210d39d654993d5152627ec3938209040e26d44b5904d0fae38b47658e74a09b441c4fd4f7795263ddc977896a8e4f1c9c82685fb21694bbe4fd92ef0fd21ae490352ef93f60c1c10385b30b221e74826ceab0bea1c9a7bbca930b2227ec90383050c6a1f5c7bb8e2d27a626d2746cf1303ad15b67188a910ada2a2c3f0920713f539d69888a868f3b0c4c4fd46018b221a522b6c6010f3a15b453f85a320991e4e2fd82fe8adb1e4c530860113f628b41cc8e8d0ada1e76827896a8adb135434482070ad91e4e30087931cea25ac2cf8f4b0a321e748438a7e8f3b18042cf8f4b0a3228b474682890b8e1fbc3ce89fb25662a1c3e68a4d25de2a4c32692529d1b16f42dd8a93200a2a1a73ac6010b8e49e4746838f0416168414492f71cea13642ab81fb03ea4bfc11b4601936a1fbc39789fb26062a4c2df831127ae298430093d11e014f5e4fd930315260c442df87ef27ae18063008eaaa7af27ec9818a9306221cbc780815526062a4c3f78673149a4ecc51653d58b7a28b29e9d311150e0c4c765504da09a2a4292dc5170a220cdc8f14d539aa627ec92d896b22363c243f18e46a7a3055c4fd525b93f64c0c5458591248a4c544da4d53a4b62a4267cc1fb0375320e6418d5302f233e29e7ccfd02f232229e5c34707713a8e2dd8ea2a78707d416a53bd813200ba962c68f25894ec618b8265050e049417582d4a4a70c4c7555251a4a24d9c9298694a7430c3c83b89b49d033a044f5c51713d61442554cf131eba2aa2901c5bb24054e5625086b2a707320467b81791aa13cbe3448f2e9dc31714770533d8a3a1f32241c15720ce181c241531f87964aa41da52e98b5a4ba298dcf2b24d5414e1f8815709113aa62d68ea89e0b0c1c3da8f051ef93cbe0ab839920a61cb43ba8e839e5e41c2377c30f02ae0e643778e830e5a1dd498d4f2f8c0e1222741c18f018617041cc830f04121a2426a870d0e06414c7419051049e41242c781dd079a3cba377c157073218fc3778ebf1c864c6e24486071e0144b632583590b7644b278ac64b1e294b5614885f09d07135474152bb8b3e0f8c94fc39f076145362d0914ca52736cc2718d7ca4df0c6478946b58a3a1ad2896c51d2259497611580dd044d486e0f2926aa26f38542658d709d07165c7415111863e17c2851c5bd0b7e263237cc647269e428c89b41cb8df2072a831c31320c53a9e75386a8a1530c4435450638d521a9c2b290a8a08b0554822505384124b522b4c5690911)))) (q (q (q (ReplayFast.packedGroup 6 0x15c42f54b6791ee147448b471b8cd23a3a15acaa70e360ad45b385710b06136426d84df05d206f411a8a9b06123d9254dc9890a3a25fa20dc04108350ad628c860f1e720ad220dc38707ce396215ac71b154e136c26c8a9b1546192431685190ae208ec2bc85ed05c2188c2c184df0c1e0ba40de8235141225e4182829d1c8e2dfc5d687dd043e1c643c78acd056a19bc1d6811308a2106a38dc2e1154e08ec26c84db04de2d9c148871b12f20c245f3471b97e214740d9871b12fd2fc64c48a1b0e370c2438d4b678a32183c79c4aa78c1e146426c8aa509b62ac428e8f3915712a4630b862509b6137c16c82552171270e5b38b5a8a3f05940af80a48477183c28f823b0a323ce44e1423b8476136426f8aa717a22a448c581bf171e0aa45f24a9195222874548891b04762a9c5e891930c2e189426c84df09ba2f9415582a906062c745c7898b1d12430c16d80b113ed2a9e11d9171154e2c425d2ca1d046a2ad617a898b0ed70c0c5bf423b89b6136417685510a3e270c8bb8b8f152215c43078be5213e08ec34f82f5954a06c44c5423b97ca160c2b8918b046a08ec48e8a1d063e1dac5f882f516a92a4628f858309b215c426d859115220b8417691770aa2270c31a8be5060a0c240d98a1b128616c4324823504de44a2548c58309b2137c54890b11da606fa548cb1115222a9e54984db09b2154483782c095232a44553934a956748b40554aa7807a464c08c8eb50c1e3a4c20780b38b0215c40594a91807a464c08c8eb50b0215c4548840f01652a4e30b862505b242e418b8a129523147c30785191d26270a073c0e701110ace14e830505652a1e2b8918894e32e445de821f15b9284e0fa8ec693ef040c01749c389b6270c293851b155d270e26c84db25062a8a485c5d31779241e30b862504b6095c16b47ff859a09a238dc29d0c6e081c0d88f970e360aca3d0c0092355147e26c8a9f09b62aac2c1857109be270c50b8a710f42147c1748a91037a1ffa28fc4d9153e241c48584db155627dc5e18b63175a2f940f6813901c2147428f8e8e8f4329c426c8a9f09b62aac30b860f150e1e8418f8a12950f285c26c8a9f09be0a1414081bb130a0c0c7b247a1942e136454f84db1556185c31284df150e261454887a105ad2a4617082ed023e18bc28e8303053a3dca543ca71142e136454f84db1556185c312918b05162adc76382d705da047c182851d17c929c626d84d90aa2270c17684db09b2154430b860f066219ec1c88fac94a7041c8ca4a138cf2047c28e8c24938706344e18a171426294c8b890c302ca2c42529c51909b22a7c26f898519f2165c31b8b11053a0c0c0898790942706344e18a13023e185c3078678947f0c1c7b24a13942e136454f84db1556199c28e855117ca27de4fb918b060626124fbc305156d270e26c8a9f09b62aac2c1857105da154408f91770a3a2e3c5b981b1064a1ffe11a89848fa345e45d2432f862e0cba3d6c38d07d91e161028f6e8ebf0e3c53f472b8aee15fc2f5468189461aca2d5c38d1e4d153e85787dc8a9b35bc70d84bb1c25150e25c84b71c21145695f8e4e889f15342a78088885b38c4216885308be212c4358451109a113c42785150e56218a28ac42d08de214a287ce151c1a0efc655442d8ebe10b4427844f890a3c3a216c84b092e12cc2428053009e11441cc844f097a0f3c430842d10da16f47fe8ec51d8221342ca88550a1e06cc77c864d0fd61e3c3408f751fee218a216c06f00e63b6c23d865d07ea10b2227c39900a6013c3c187811d7e38b47d287ad1c960fbc426886d0cba113a242c4851095129677c81b2890b14542d5885308a212143ff886b094a17e42fa84630a8621343e884bd0f0a1e043ae8e2d08523ec41ac89c28fff168c28a44a5890a14542d584a50fa31694429806d00e6125c427839f222e0d441f683b0894b11442d58853090a145425287e10d7612f42a1c3cf222e2182252c69320b216443ff854310c1121628a85ab10a601bc026807308a2218c23d85a310d618b47ba851913ee19ac3e487c70fa23afc71686bb13f621b4252884f0732125c2428ca902ea12fa4fbc6470c92270e43687d50365145628a875f9c6221aa28ac8550c66014c02884510a2a21b44e1875f10c6191c4fd87eb0f1e19ac28c851d248606ca4e1c5ab095d145642a806d0b5601cc28a83ed0796014c02687d50366270c3298463109a0d6464e80c313ee20aa4e1c7d5036618cc2d5885300de01cc228886308f6192428e84a50cd6213c3e884971f75145642a85ab10a61144718886b0c66145443189c30fba1f5c3c78e2d13f621b43ea81b30243192409049fb8b7a4f1a4e1c8552066125c427903d1c8e1ffa28ac8551c6221ac28a80511ef606cc3af85ab10a63b842cf851913861e5c3e684631099270e2ca86330f121ae42729033067a125c1d8839f109d1d7e2d590368a2b2154718886b0b2a1a0c26a85ab10a6014c028804d10c216d41e7875f10da23f40d986550a2a145c28c85cb272e328c7028da310561ec41e082470f4d23f62ca8ef90a364e6c3f6475f8b56214c43083cf10aa01c403987d50366155428d8e168b571144425875f109e128424f886d109a11bc43188fd10d6168c2ce85aa91fb16f4327805300a218b435187eb0f1e19ac28c902510aa1be4896886126de) (ReplayFast.packedGroup 6 0x2f1228fc40f0d3a1b6426c838723f21b2c36b8fd5047e3cf436780d30066011402084df0a3e3cd476381bd1ec61b045b0812f166d147e02280bf00e207643608b61025e2cdc081851e8dbb1b648fc86cb0dae3f5411f86cf1e7a034c0198045017e136c26f824504861b743e881d703e607bc0ec8bd1171e2d841578c13081e2c7236ec26f070e0eb402085830ae2136c26f837103d61b0436e81130db604d411c8a1316524a1c5964a1389be13640df8f3505d22c4236ec3ad0082284c557804f014a040c36e4aaf875a0104557840f023202940288ba102622ca2509ca1302be2abe26d84df16162c0c0eb81f3025e2c3a509c15f0dbb2c2c1668b128db704ac9da46d9875a2b722f3c38b0bce034c06b8ad3075a2c3456445e789b20e2c31185830ae2137c30785e70d9e1b6c8fc8ad3075a2c3456486dd018a025436c46dd847e090c5098ac68bcf136431185830ae2137c3078b4b0bce023404a8ad3075a1b66560815f083208e43af8cf91621179e5a585e7008a031436e86d90e2a3cf40558ad3075a2b2455e85cf04f62abc0ee8ac6957b13641c584db0aaa3fa40ec81fb15962b1401b82af16c22af42078ad495a72b4c2c084d909be40bc0b28cf9168d2d2e26c838b09be2c344e781651ebe2d1e5ec8b1705622e1a2f3c23f1426179c5cf824304922ecc1918bec8bcf08fc509838b075a2c342f38033158e090c5644b0d89b2136c5a345e78bce08fc5098045172a09145cd8321172e07a45b08ba1081e2c2c157917116f1179e022824304922d2c2f38baf161a0c845d54b0d89b2160c26f81df16c22ed42078b0d055e420467c8b7a96c30dbc91a4b4b89b20e2c30b84db0c1e15542a88fe91f5a07ec5d58b7b055e2c34207867a960b136426d8b6b070e0eb45618033011a034c05586cf0d961b5c062823f160a284c5ae824316be2d1e2f38fac960b1b8c0228b7306e228fc5b6840f160e43445928b0516c204d40f68620960b0b0c5ae8249057e2d9251fc3710df6011491b8b6122ee2d6c0f39241164a0afc1618b6523e22d7224ec49d16de127451f469b860e1a6a51fc3cb139e16040b28bdd163240bc26c84df037e0ac45c5449d8b020f2c5f984d909be12745ba89cf02c205945a58b05205e06fc1588b469443046428f49cf8b0215c41db449d8b020f2c3118155092612747708497205e251426c8a2109be273c0df8a3e9dc3188c2c08155092615c43078ee10d3e289a770c157150e276a5f3c43909511276311858102aa124c1e5836d01b201042b884df09ba183c1eb87550ef62f9c34f849d1dc2212c4e8936b033600bc08c816a9dc3055c183902f1289127624e815713b53b1626d837e980f301c1df8bfa9d5705048464e1b809e041c70d4ea3809e014c2254e9f8e4201aa73ac1650771393e026905a974f052c53dc38d08f528ce5d28a328e43136426d8a7a8dfb04bc5d382e70dfa1c82725c10323512dfe0268b7e9c37137c26e803b277938460f882571d8d326e04780dd01512ffe0f590d897e3096c7f84be58c46183c20e475f840219d43af4bdb80920784360400b801602a25d6c15f02062eb25e1c5810ae20ec25d6c04f01492e9e0ef81c68fff15e42c187ff14252bb606a80e115d9147e01e851e955f15e42b88aaf174e284c2f54ba7974e15c47a58edd03ea1d7a5d3c2891f052e9628e851b023d2e0e5c1817302ea2b8a5ccc5d71d6218025c1cb2502fe2b9a5bfc03d09be137404d8105005d2bc62c88595153d2ad65d693a714390f6e1ed8b688d3b0dc41b78c1287b72d7427e8b7285eb30945d384fd17fd08ee4e18b72846b08ec11a860f0d390ad68439341223508d611a82b5040208ec2e7857909b215c426d82ed0aae1d7c591917701020e141c88b83174a0bd45d68b7f17b22f6c5eb804b1dba17bc509832517322d8c0ed83db077e033457842f5846a45dc11d84d9174a2ad215ac235056a08ec26c8be522ee2e3c5d282f5175b0c247a94ba58b0615c474f4b2389b2136c100838b0aad2b967b88824959b08e40dd4aa796462b940bc8b4493ef07d40eb476ba10e1d0c3ee8e46846b08ec3b58aa7046a27dc2c184d90ae22e9255acab514392a9e30b8625155e0c8c16b42358ed627dc8c986170c4a2a9c16c8bf10ae2160c11a84d9128625e44128b11060a1654081816516fe2f0c5d693091d6a2b340f2808b0e1d2a9e3b589f70b0613642b8830d062e08d45538bf196220c240b28b7f175a087c5664bd383ca07a45bd4aaf89b6137c14a828903ad1dae4fb9193056a08ec311860f155e2a4414a8291052e1dac4c5882512862c44182813f17ca3c8c776839108291dae312861704762abc14482951d8e0b5c186829113ee1daa557c58313ee13642b88235064e0c3418b8aa70ed713645578a1d05ea1daa557c4d91c8e0c243eb8b7f1caa06c488d8a08954f25e44c5892f1286165492249f7a3260ad430b862509b2137c26e803f037e3a248b882db17a2430c5f282ab016227dc58e4aa38bce0cc215ac60f0a323ce415a4a9b97f212e45fa443b89b6137421d8362856b2fc426c8a9b1546238c15a8519154e08ea54dc2b50a3208ec26d8b6717e22a6c5578aa799362f4a54dcbf1154e147411d84d909b6137c14a829103762a6c51f8a1a99372a440a291930af215c4791838d0bd12fc628c823b0af2)) (q (ReplayFast.packedGroup 6 0x15c426c8581076e2c345bd8583046e136c16e8fe908360f8c45c81b110190b765f9838b0ae213742c083b7161a05a456181190082137c8c9802f01162aca0f1c0c702d201945f9838b0ae213742c083b7161a2b0c31191710c1e106408c811b0082137c0f182dd009e00bc04580ab0d9e1b4c79e871f0e2a1bcc20d894922e23054224821f1721106e1c584d909b63fa420d8b22889348bc26c84db0aa2199c0c6819105ce2f3216ecbf3008201941c586230c1e106408d91710ae216041db81e3018e05a45868ac31216136c6078abd1cd20b7460a41e3961a136426d81d917a6078c0ee855516fa4bd45bc42dda2e6112410f8b8b164e2e1425b82dc889345cc72480af06de3cf45fc86f3096e0642063c16900ca15c42c083b715aa2b5c25b80c685bb0dbc51040c797e60e2c5868ac922e22b140f1890b02d204ec5f9838b161a2b0c26d837f15a2012c052c36f1e9d01960b48bf30082188c3078721070e0eb420c811b147e013c063806501a2038406d808915762b240fe89071f8501965f980410e420eb4311860f0832046451f84dd09be013c017808b02d2136c05280650276252456a917705860dfc0558b891742112436781a1039102965f980410e420eb4311860f0832046c08c8a3f018e137426f804f005e022c0b4869d014a2dfc57e8af715f22aec160837d096e02ac21086fb08b102965f98041009e0e1c311860f08320eb430b85790b06189405280ed01123f0c16e82d703fa099234ec04f17e60e1c08c83ad008215e42c182bf059a1a7405282c127623f0a34ecb7f15fa2bdc55d8aef23060df401986690ea1031e5f98721070e188c30784190232137426f8041147e013c01784d902360eb40b484db218606fc1608421018e22541bf869c912b242c06a8045152647e436786210276252415f817d17dd031e027857903b23d8c44a8089059a03e40634a9392162b6c56a8ad7158a04ec25b8ad2947f2fcc39086230c1e106408c811b09b20eb42c184df147e2a4c85981be952705a406a84db17e60e1c6078e690d3a2af48b983ad12162a4c56d8ad515ae2afc5688ac5096e1094569c1e705a52a4e5f983ad121605a406a84dd070e01042bc84df23f21b3c31081d91ec62254028802f011203e4063817917a60af45964a3f89b62fcc3908387181e39a4311860f0832046408d83ad02d2136426f8a9316fe28fc86181be952705a45f983ad070e188c307841909b6303c734869d15a6010426c8a93147e3e240524a9382d2036c01984db17e60e1c6078e6922e613741d6804109be0134076802f0112022c0ec8a9295a72aec55f8b7f150d2b0e07080db15912a4e55e8a928d3b1a745fb837d17f92af609d812d166d2a4e3608f3d01562afc543c173158128fe485917315fa2bdc57c8ae915762b8c579837d027612dc0f380db14431094169472182d206342698169180a15e42b887209427012c0248b9c8e433e8403585e90e4230924e7c0710ed1252609d81391795242e01b8033158922560ec8ec71ec51ffe07191908fa300d401b8b088ed3010431185710c1e10649b581191d69127659e83711665039e02680410b0215c41c4815101ce0eda0b4c169093a2dd237dc6d10ed1179e4858c24893b066c57f80e90c2e3f340668e5b1dee12b4610416997e612742f381688dbb163c74d45e797e61b742f386230c1e1bec20c470f83ba0884121870e8df7136c1bf8c07008216042b883b702c2188c31284c70b02124c5f381110ae2137c26e936b005e185c3128f4709be01c426c81bd06422c4236ecbf30dba188c30784190df60e1c07b84cb07da1f4407b86230c1e106426583ed0ffe01c426c84df037a2c423ffc5790ae21d7c19285ea8fa3188c3078419029e010404485790ae23c8c1748a930bd51bee1c383ad00823cd40b791bb05d22c6c5e782ab17c11b765f983ad017e01045d68bf3081e136c1bf83ad0dba30443118617089602fc26c84df144201c444a90c3037a201c0d88b8c8dbb103c26d837f0c46185c22585810992057c24984a882d3136c1bf8b69077e2dac5b883ad158647e436786e30c46183c36e8b07083205a486891bb16491b767a183ad1586034c019838709b2137c2078b6d06de1b745928425248204c40ec845b037a199c5ad8a7f03ce2dca36ec6fb1586034c01980bf09b2137c86181bf147e2d6c5b98b0d0ffe2d7c5ae81e3048647da24ecbf309b6127436e837f16d11b765f986dd070e0eb47628ad101a602348fc86cb0dae031405f86230c1e2524599804f14422c5420c87d117d60c845e382ab17ad25268fc86cf0dc605fc8688b4d02be2c5236ecbf309b60dfc5f986dd0b02136426f85e7205e2c5467c8b8505622f5a36ec5e70dba160431184d909b63b145fe8b15139e058405e8a8709262f5c5578a13147a06cc1838948955f28dc4a3830713a5284e01a837b01b2011428d85210c2a04ac09b8b3317ee2fec2638be68dbb136c28fc37f17e912765f9849d0a3e2c122f3c165139d147e2f3851f18151b661578b868a3f188c30783870db247e436586d71faa1b7428f84190fa2284c557832317792abe5d78b13178a42c41578b808fa303dc2658617061a0c5411a8f5d07d9147e36c91f90d961b5c7ea86170af2147c18683150d6208d228fc6dd0a3e1f44509c32506422eba3e8cbab0646) (ReplayFast.packedGroup 6 0x186420e490b9a3a425c6714895873e2252468c63b207d08de2d68236912b46741d947ff87da0eca3d0c5a525c91e462ca8599101d1d7e316913c8eaf066c0b8471580b63b72371c28125491b6601e804108be105a369c5911d991a7e189829d060a4d9a340c051009a16242be826c8bcf47e41df8f3e84f3090c13c45838ba60dec7ec455583e20c8c16a451f88121044314411185460442165c5270b66165432382cb1dbd10ee3f682a926350b2e3f69205132e3cac89a425586321a0211dc669059505a6002833d0b0215c41d8806504aa12740b2851f02c610ec26f84d91ebe001419e816501ce08ec5b185710c1e1a7c26d8e1102d20f6c0d983051531147e12a849d00ca05945af80d715ce046417a449d800a0cf45f2443b97062d1217ac03b09be13747274255800a0cf40ebc5810ae20ee2032c0db01aa075c8c28abb00ca2afc91d8a8680cb036c0eb8065230a039c56d80d515763844563816915a213f417a804d14a6095217ac00509b2136c01f88d109c62b1212ac0db03ae2b040eb80db00ca035455d918504aa05dc567425584b63f0a0f3c005067a2f0a0ebc0d521762bfa0b4c4db09ba4872064c25b0191039e1c78b0c80cb2b0c85d8aec800b2fcc0b48255000a2b0c1d6890a800b05a403280050f22095417a80e715ba1ffc0eb81d903d6079c36942f5800a1e44032816905ea1ffc56c916b15a10bd60b480050ae216041db889502f22fcc032838905ea2fec21d8b3a85eb45ac59991bb1699039e0b48065000a039c3c88133006a012c360837115ba1ffc0ebc1d70d9e1b8c8688c21168246ec5ab41d782d21e442b88581076e2b743ff825509b2137c8fc9069042e1c5467c8a70800b30645f983ad000a05a425c8c0a81cf2fcc3c881690dc246f400280e721a2075c1d682f51c362cd425c8b3885eb00140b48b4f09722d420ebc06515822afc8dd8ad8800b05a43c88133006a09545f98005075a2b0c0eb849d05ea1bcc37a80e715922ffc56842f582d22fcc00283ad04aa2b0c4a441d782d22fcc00283ad04aa2b0c3c8813305ea075c8e5816904aa2b0c3c880e715960abc8b88ac483af05a45f98005075a095456187910266075a17ac16917e6019400283ad04aa2b0c3c881330ebe075e56d91cb01cf3cf437087a10155001612a85810ae20edc4858555000a039c6048bb903ae07a45e840e7800a095417a80e703da07ac5d542f597e6136c1bd83710a3d039e4858791237205a2002c5710aaa242c2c083b70bce039c00281d78db2012c1b682f481cf09540328bf30af2160c26d84df03b245fc07392b903ad0bd60b4879102660b7436d8b551c362cf2002c5e705ea0db4025806502a215c412a855512162fcc2c083b702d21e440998389008202e473c86fb05ba1b6c0028b491c362caa17ac5e705ea01940a885790ae209542aa85ed12162fcc2c083b702d21e4409983890082136c36c80b91cf23a7c8be800508be39a45d846d980ca2ff48b58c1c800b00d41bd85d307ba1d5c37180048bcf0bd403281510af215c412a85550bda2fcc2c083b70712010426d8bb3181207ac05c8e79173e01242f3837117ea39a422f8e9e8bcf05a448585710b020edc3c8813305ba1b6c5a78e1b16690bd660584db17e601942318e690ae211bc0a8857904aa15542f68581076e0e2402085e7150a02e473c82f48aab01945f985550cea2c8a2aac90b17e601941c484d909b6273c2a8855508c607640fd8e690db205a43c891b906da25aa36cc6d90f21273e12a85790ae217ba36cc6d9179125ae3c88b85055e2f1a4a4c79102660642485c25502d2038c0708bb2920f03840c8489580ca2fcc26d889506fe48ec5a6489595e645ac57d471596aa48ec57e449d9d8a2fca12ac5710b021c541db82552476127212acc2104aa12723ffc0db237a1f4684a91de893b2fcc032840f0e2a4bac0b442558f222fcc03283890ae2160438a83b7161a03e40b4804122d646ec12a8abb15fa2bcc571837121ee07b40f08aef23a22baa12ac79102d20354099803517e601941c485710b021c541db8b0d09b6137c0bc817d157e127459e8b3123f2095479e8bdb16511e465f98065081e2c7a38ac0f109be13647af8bf3075a01941c4816900821c543c893bf1e4a1ffc02787d1112a2c9c1588b2e912b05a409987d38e4243423e8c05300a2010c02781690ffe2a6c3e88af502f22cd23e8c16909720db45c58b391746076c36d479197e6019420784df09b23d7c588476986e23baa3a8c25b23011c8637091ca8e2b2fcc032840f09be13647af87d101e20eb41c4816900822c6458b84b901c61c54027814508763c940448b15161e0764025836d12d51c565f98065081e2c0c548816917e6019420793bf02f22b8237dc4d909be45fc7af8f628da7160c26c857109be2b345bd469d81d62fc2224d0d30d81106e50982c322e50b7607f86c483e715e42c184db09be07cc0eb8e79057a03e480c41e38c6e1e42063c37907ae3cb422c406582d22fcc020862309b2136c30780650716106408d9171018e0eb40b180b9139e1da453f85551cda013c026804300a2199c2e78abd0ffe078c6018b8917ee2bdc5d0836d006e0efc85341e38fa62d3c0b98b34818f01943118bf30c1e10641c581690b0215c41db8b0d018e078c5da8bb7027612dc8b88bf30716))) (q (q (ReplayFast.packedGroup 6 0x1c9e00b8e58813b3e8c06680cb07da02742e392208dc7005c7714449806611221a0c33306d60d0236cc6210d9e47e2361c3f50cae3cda352c359215901fe040807f0ab11a4627f874f078515ee16a907305b1153e31e84188a6b0e1c20b42dd8b260814138822685670c0c103829d036218dc2cb87df0fba1f5c79587050e323954699822724ba0acc15b82ff06ee07a409a82dc89eb0dd419f44878e5e3c243bb87e3090e157c34c43b58466489411c4235802e013c2bd407b8a7a17a203cc03906e63fea03bcc710486352a03accad008337e41248da8806315bc7c24017802e01d403d8031046900fe31a935c807716449844017a60600ec01f87b7002e209400b8e3112360c2454388e3036238c400b891b007e3a5c9dd88c91b0a125c459403d8cbe0c6435840199afa1e4461a40179c6214d403b8691003201d401f8079002e0a646be4017802e00f448885350d2224042a785bf007600fc02083b50e4e10fc46f87ed0b4e1e8c27a8519263e176a1dac0170d8500f603a8691003201e401e82990a6a00ec01f92a9076900f629a8077007a00fc6598d7b05560bb46bc4535802e1a4448085350a9d01de00b86911202153c03b853584de1b8a03bc0170a9e01dc104886680ef005c34889010ed614d440f807711be163c01e80410d4a1ebc0e284e319960ac46e946a58a9e16fc00b82ed10ce0c4435282a90db114d63b58017036214d446f476b802e00ec488876b186a4a9440f8791844a36ba3b5c0170d2224042a7876b0e4e237a3b5c0750d22006403c82990c8e005c480854f007e01042d384f909ea18ac28c886706221a8c15492668e4f005c88586c38622219a1dac0170d2224042a785bf0076010403b88df0d86163c3d785d9079616b41da46e384e24a9440f46c38a9e38b483c46918d861a4401d86e30e4e087c61c47278d221b0c371803f1b151b8e01d803f0d6d1b0e2ce86c28db300f401f8d81056232fa361c54f002e1a4418a82050b7e1aa43f6870d20a2221a351c29d216d1a4600b859d007600fc3db881e8a9f006400b8e311089123618283110919005e01880170b9e153a320c6470cdd005e00b86910d4620045438e9727761e4432046a3807600fc954909c8923170c2484691802e206401f8f2111aa165426a86908c8320247ab880a891b082424645d7860e1c9a00bc0170c6a175c74b8e470fae38b432089fb0c8e391c3eb8e2d003241fc41640178c6a005c2eb4691803220f42df8685007601042d6885f04120c4483d872d0f520e541dc45d7803220f477e885e802f1a4400b45358c761e82278ce551c5a418a132c4c50765005e2cf8016846f1fb43d1938e838b16cc2eb4077807e01044684019803201dc01e80410db2467c31e81c5113a193c35187ed0f460994278881f04163dc448085b30b1e08dc28c851b0ffd08de01d803f0bae09bc11b44f18fda3cac00c90870a323ce2132c1c500ee010400c803d233e227432786a30fda1e8c3cd863d007e237c27884f709f214d42d985190ade15dc2c688f10bae099436146a3803201dc77c86a311e216cc6ba8900838b1fec00c876b0c7a07142c88041003200f48cf876b100a1b8c3df47fb8ed60064020803d233e16544028f7d0dc71b8c18287fa900b01dc3ef87d70f4638b477c881510fa16cc9a68fe1100a0c341058f0290fb00646ba93111031205603b8815112e3dc49a688e88ed70064020803d233e01dc3b5880f1df2225c7d8887c84cb070c137831704c91dae00c80771aea486486b85190ed6203e3f486b91c8d1dae3b588d5269a224a278c04111be13c448041c5803200fc02081c509e213e42d388188eaf011c36d46d99c4e00620e2ca53101d00c601e803b0ead00660e2803d007600fc020807900f60064790888b11b100660e28895007a00ec0188019007e010403c807b1e42105c1d98e970db20f2c262855b11aa0d7c62191371c42334c7008e0d0266036c29691be912b071401e803b007e010403c807b09c2222e20b83b31d2e13142ad8f0d1c41220e0238fd290eb0c1c0d947ffa1ae23c20e2c1c50a321ffc2a748718b7a451a3ffc59f1e9519067188911007e3c8446c859500d601d401d804100f6220c7ab88951159071603b8e31007e3c8403c807b0a9e171c7b881c500d6236448888830b2a3d5c45688a114fe30920e2ce31007e3c843208791038a21d440585bd061248120e2c03f1e4238c402086410f2218b4323803d038a19ac2288416838b18b43e487c70d7238b43498497152607143078e7313f621c2320c8df103e221c4fd904d0fd9153e03d8075046b00ec02087fe80ef00f401f807900f625ac4458917046a242403b8f2111c6156c31786411c62246c66a8d9705620abc2a78f7c8c8325ac44589170c92435c47b407780ee01d401f804100f201ec28c852709ee3ca211ac96b0b8e2a6c320891b152208d44508e971166125c4644a9b91162a4e03b803d008201ec20b841d1d2e443a548c96b11162a1c4718ae520be1f7c79590870a32435c5b34a87807e0104321859b09f122860e28e72911700f4020863d1e9a25ac01f8f2111c622cc7838e31123616544648637008200f48cf88a1227e222a538c4d51e89294e7b888d4947f164434c496b92d6396a241ceff0ad6120a509c17f19d5273e313841c92d700f402089498c16) (ReplayFast.packedGroup 6 0x1ac42bc91dd0d1a0bb438581c305ae0b5430991c10cf51c2e176865f06321ac44a385af1e2625c483b892504120c3c061824f0e163a940c58f8f12a523c62518ed691df07a47a748eb8c52105419e800491d344743ba48e78a36421a211c64b1d4a1e3c83a84ff084619aa472c29d14e1238e058816e91774a3c20c42f9860a0be2345c4d90c7618a231cc1ed243516a62d3923e8b0707ac2c142f78fde1a9c3f786a90c9e1fbc8498fe111c622ec08f84b31d961a8417b85bd0caa136c5208a1f0d1618e42d483f5242e18a2471c7ef0fc2125c84448bb8fde3b44471859d0fde3b2c51e8d751175238e2ce87ef2126238c35485bd1489238e3f790930fc2125c47145418caa15047c348e39da21a9c35485f50aba1a4c52248cf940a421c49f48bba6e21aa2459c1ef259d073e0e7853f1eb1229e138928c90f702f4954902e90a30c144284837832e064c22748139b2e364427e8d768f6706d405a84148e9730ac620842518791c461f5900a8d5f1f3475c8fb089d303c414c427d87ee4e8a0e4c46f1e81017e17982f111660f94269405d8cea0cc2000c0011c6223ba000c05d00020c24409405d8002204c2cc805d0fbe1c1401980370456081c0d9405d8002391c4094001a09e20dc43d80c309d223ac357874b11ea0c542e7887b0186170410b800100ba017c4fd87ed0e1a4204101824d049e09f40e487108e97171447292788d5f239c41b8591261206ca274c83711c622ec27483cb08de3fca274c8e70b2221ec41b85c111d2233c274878b0e8638b43a587b320921764453826f1d7623d432986af275615fc71e48e991ce164443d88370b8223a428c85d50f5e38b43a59049114e23c475d88f491e3128418c905c91d318ec79c48bb91ce20dc43d80c311760f3c01988e5187e460465148e5806600e47e18c99075a309a471c8e30b2a2392471c8e30f1613a4472d117119d238e716907911ea3de41869245036513a601b80390c6613a20f9c0dd03ba3d4464d4017802e07ca2d5c0170b55113e00b844e85f7005c17d4515802e145246fc0171aa5236600b93cc8be7005c2f948d7802e4d7a46ac017257d234600b9268892b005c24a48cd802e4a221f2c01707c9232600b8f488a1b005c28648c1802e395a45bc017229d03ce00b80f287ff005c1ff4287802e0a1a459c0171fd522b600b8f8a9143005c606489d802e3cea44bc0171e45225600b8ebc889b005c2264893802e3ad2445c0171cf1221e00b8e6c805f005c0174089802e022243ec1311441087e61c821f1b1521b634692fa90cf062c75c93b290bf3a9c3004855a0ee3a32422c017071a3c2a41ecfb9030a05f467747918b321e42416c04b16c11bf60ef86fc8ac7193c2b148298c5e44b2218c6430861078e2cb81e284ab197412a469b8b321a6a412c57d24b50fce26f83f2903f16ec50646db86061b6a064c0eb019120662d9893a88030a8c20047e387ea1f8a40ac0471a31073618b8285039a098a408c30f267d0a9e2fd82a690030c6c98a47ff8b4a38e23fdc63126a91e662be935a8e2f198c93946378c6e3dca36dc6370e2d14ee32392668a1f198c778440d807246fa03cc017072207fc79d4003800e1b3c0558003001a01e21e8cd711bee05f465542f98d72390c14e91070ac20be205ac01706a20fec2268ebd016a0ee21e6d34f1f0244321d8c3f508c6153a060c0c1103e143a060c3b10a1e0e7c0608ed511c9030606083b11c6224742878051009a0e7c81e9213105205544368f05061a0c3c99a884881830ec4466888d0a1e0134027890d079e328c68880c102fe0e7c69f8ed50db620621d8c40d0f321fec287805307620f3c1cf8e31242620041e683d1096a14ec1df8d668a7705540268c6b085a0c4c9058ed087a301343ff43cd881a1e641d8850f0ff60f3c718839f2426200429d83cd07a212e40c7817902f63b443f486b91022167c9708051009a31ec021801f00e240f40dd8c77006e076c77586e502c643446234811920a40cc46b453b8a7612e4408480182aa058481e92e10b3e241446b88611002206a408c053009a013c62683bf19c914ee029804d009e14ec68647ff8ffe31b21d8c7fb0f322054412850f073e484c81e81551c620304027881f0db6167c97083b102c20cf441e882d11c2204473f8854905b3b443f68f2b105a34cc410483d82fa0614673482d8b2a18cc76887ed0fd23cac35c84e905623df236dc05300a2010c027807100e6156c70b8e051a22368c1b881e10db52096287839f2426013c40c481f87ee3f2c3f184ae90333444666817902be35aa40ac04d1945202e07e8809825643f213cc1dd1fbe09e2402c60b0c22112a3ccc7fb0a1e21e43cc8e4d02aa40f4425880310030c4c782472982aa0c4c18287288fff014c70983bf1c151e86029804f07fa1e823fdc50f073e3b52206c50f1e1e103425747e380a6013c23187a18cae112a242c13b027219ba206c3fd00a6013c206866508951036037807100da01cc1cf8ed5116e1144231840d00d61be4460440d873e3934787806f00da01c4039859f25c20ec41a8840d116e02f40aa880d090a38ec1898f05118d1e4e718891c8a1f12b4029804d0f26143c70f8873092e1e6671888888f2712b4029804d0a1e21da3c8c207060e1e4c34a476b8286468c865474f8a7e1e62397c2211935)) (q (ReplayFast.packedGroup 6 0x2bbe0f281df1aed0d7e147828b002509960998139197d01765ae835f02c60d7c02e840f04ca2d6a2c6c38d076501761af840f16ba11bc1d9815f08e6173c392805d0b9e2d741af840f076611bc23987252476194c01886b116be0ee42bb868d0822075c2048629058e099c2d690db203616942c6815f1c4e46ec57c830d003219ec493851b1589249e0d98927248a25f22add3cf1aad0d7e5bc90bb0b9e2d745b38aef07222ce45bc849d16c6196c1af80bd0ab61284985455b96c617243468b290ab62d7c2d28f21169324e42c5435f87221a34015810f0c860d7c5b84aef95de131c5ae91bb063220f2577cb790b9e2bbc5b38b2904d62de45ae91bb0b9e2d5c05e816116922db25abcb6716ba46ec5ab8389167220f25bccb670b9e2de4262916896f32d9c0b88b3907120eca562cac51ae52dc61c8922a96df33d40bd8db096db2cc45628acd0ba62af25b5c25f1fb92da606a80db184d2d9e18c8f610cea2d748dd8af39e264f0c5794abd957a35aa5b0c3210cf12d765ae84c716c24a9c1608ad296cb0b044854b63872215640fd91fa96c32d74263816a96bf0e7c2544b4f969e36fa5aece4d09512d6e5d38afa954f2e0c5534b57a52225243584b558b5a08e25a9c12d027233da5a8cd1b19ea174c6884b4f9b3213f46da4b4d8ba637e25a5c2ed06322bca5a4c31b053120461f88810968f096c74a4ac7966223dc0b98ac715ce174c68d4b45967e348c67781811ac52d0661a8c450ba630fa579d07715e52cfe59f8d3d02f6337a59fc177200d2cee039806f08f52cde59b8cba9673131c86f4b3799aa174c6664b3582ea325a37ec2430df92cce0fd901a95a72b4c5998c6102f2337a599c17502e63162598ce6b1a9d2cbe0bd817d189d2cb67908ed50fb62092595c89512ca2c4a594c08721d92c9e0ff8908964b470c87e4b238aea412a58ec56f26650e0e1c18364868b081c8bd401585aa014416c88d5068a273a009c01500252c6e32190fa9633484485d816e95f3102457c4b17930e2c56182893e962700bc226833a96230b040b54b0fa3ca190c0de4b0d915a0c9a585c305061224c2390c72123792a662c891391611217642e929515312c2631a8600960f0e447744af7897232422adc3910ab648ac0418af6960b1eb41d94b03804e4a8257fc17115f7103c1d94af9a55a0b1c7334af598e22bd46764af787063ef257ac1851ac125de8c0890b92ee242a4e7c613139d0fee1fd83f726152bce32f857a95df0e34874497581c60dec7a7490b921625d462d818519ad2bb603888d4800f001c576800d8072188436780ab001a3fea576c6cf21f1138e18e82d4868700dc271837706852bae63182a918c92b9e5738d2c95d331fc696817f19e92b9e6a7817319e920f641e8c971ac605e46844ae581be034c6514ae399b605ec69c4ae1804a00a40ae4add9a8632ac0c18df68bbb038c2ee4adb86e643c2009c01302b92426026890892ef25d44bb817d02f6312a56cc19707d92b5e56b8e1706e2381256bc37b06da383a56ac19703361eb2569cd2318e605fc6774abd994605e468843d1857e0f422eec0d51945066655e8cb0832b06540cc80888bb70e4423d455d8bba15742ed4ad1897236da567c5910c5a2e62566cc7f1a9e05e467a4acb8b22164c4104ac99efa18cc8554ac79a7e2b1c6b5409f8426027c1334ac782e63442057c221015d107607e81228673405c1af8339083921f6023887c958b346c0bc8cac95870df47034ac182f6315a55fc17902fa341a55eccaf02f231223b4c04b0ed12aee2d38ab38c76394254dcf4b0512016a549c15716a52a461b9833321e12a1e081813f084204a2538cd9b03ba36aa529c2ab056235fa510c58b0916350250fd0e10681284e0f692da941b198422549798a4e0ad24bbccd91a3a05e462e497592ea060c0bb8181189925d6485817502e6314248bc973122e05cc62a49739a42245c6374971826a1b124b5cc7f077e36d2001c3730005006600c821f8d6e087a4b2c345005d256e2cc82050d060e642e0895b0f521dd43ef8fa50bf241624adc6030bee3a624a9c3cf0b6a0e6424b83c31df64d724a3c14d01ee1b8a49dc20b09b2169c2c545d7840e175a159c7df1e560acc84345ab809a16aa49cc1a703712496309862708292476074928106bd246e87f9140922f05d4509491181064d62484c0eb011119c623a8671025107d602881f5011106fe0d481be92030204043829891ef34b469f85d31a8923d666e817918bd1ca618a891e8cf724e433d89790e520c3447b89731fc21fa435c88f5240e25da47bc67b12f21ca418688f712ea424c3f489090b3a25da47bc729061a24043f4914511ed2426394830d05f1240633d89790e520c34765907912e235d449248f58b3a1ca4186897311ea1fa471888f785f225da47ac729061a19ec7f08978916f360c6e082af19811ca649c8e310e52256c4bb867b14c225e2394c7291c6225dc33d8979225e254c327831308ee1a9a394c9391c6225dc33d897912ca22dc24b895b0e52393245bc9390cf625e41898df488ef0be43f4444f8626055c59f419f87460e94017419d833e067445b844f08ee132c2f948b7833e067445b844f07d2454233dc67b12711c2e8b08c788cf70c647898971260625cc83b867b12ea15442918925061e37e233dc65f0632) (ReplayFast.packedGroup 6 0x6fe0df81a91799314e1bc82d284f3035c13c4c5187ee10621dac5ad07692d2689081fb0b4a2d223d2c2070d121e92627c52326ba3ac44ea475f9e2a1d7c3e4855f2739269e28c835325ce06ca25ec4bd0cd60f2c28c89a686230c445d5939286cf0e0c1b346878a321a1a30ac36d0c2931367ba867a98973c845044abb912e0ca22a4c63b0a922aec1c4867c89cf163c2734363805a0d8a4dac63d0cf90d9e78b83668d0f3dd4612418b86b21c0c3cd83c9136a062a136c6870b7609b23d9c63d08de3c841a887b2988b172c13442298b2609c41028228984b217494b4a2d8c5a19aa136c35909ae0fc47d28a2d188a1dd405f82030f36309413643d39e42408c0da80b486af164431685230c92180456787df0fba1e6c3d1878f0a0213fc2ea92cb0cd607741ab83d3027a0b4a623c155073502d62d680b49883169462047598eb21752622c3991d424ee2620c3510c8649fa16fd28705bd30f629390868d030e941d18681005d1a461ac869098530a742b14c258386062a60ecf7d0d2a166433d4c158caa18ec88f4c0981b24a2a5f1c5c7050649da079c35101e52d367228c048bd315d42be85e890ab2d346d841f18cbe0c6419482d703e22152387c08d0e1d2f7e0ef81e91b312ef65b480d318e525c60f480d712e12ee61c291ad03e907e60fc82d4927700d40198c2880fb021403e46258c4a347c6ad818119d1043e26c8643021d1b3649d820b22c5151e06e81e90d9915162a3854501112e5e5cb8d70812b023c04a8c268d9b0884366872e976f324c69d817f1a092e9e2cf8ba695c737bc25a8df494630e2c0fa43af86de0df46f3423d847a009c8f34241848207748b242158036007c05e8215075d23ae6918c730306358a312cd0115c5188e6fb817b1a310fee1fd861d8c4a183c311861d0c2e23aa1fdce3107f5215e6498d0502f2357a1fdc4af10ae35541fd8d35146205aa42bc85718123062518c2c102e633ea42bd2f307f7302460a84af17e230646aa8bdf02aa2ee41fd89ff14ca2a3c4b78a31073216d42c9829d06890fee60c8d5502aa2edc31e83fb020a0b0442b929c976f30640358bb706262ef25dccc191bb604ec2cf8be31fba2ee46428a31018626e25f1cbe30512171c6d680a1120e057437980fb02321b8408a8cc497732ee47a0806a982b2fc457080bd0b5a05c4082811b112a259471b8bff06bd2ee63238c1d177113e62d384f8976f30640358c15176d307618a831313251c7615b871d0d292ede5db89fe983330641848f54983325b418189fc982b191c5dc46bd8c6a0a7435e407d80fa0fb2609c22f1f6d30460f690d8981f329465084bb18d930266048bd2981b041c9854c0b81fa4eb2604cbf1094d301e30c8414980b0c4478049658b5a2c8c76983b9041e08344b24c03852216843db823921d608340de43fb87f610625ffc38707712ff61fb854e846f08dc7f04bfb862625025cecb9d06262fd6184893c973f075416a4b99973e2e625f7cbf517de12d425b8d5897f30eb45fbc163082d0cee1c3838106752e862cc8ba097eb2fbc6f584b91ab52fce17582e901112fc62578f0e8e532fb418983090e512fbe6f88ded097635725f6c313062a26725f5c647221219b2472c62f0cd9153634488e48a87150c2a64bd397a6387a5f3c3e707c202225f2c1a724992f86106802e97bb0fdc247c4af091d2f6e6f984b71ac5150e2a18d6d096a35aa5ecc63d20852f5e1cc8fb326f52f4e6b884b71c392f4625c8c8d02f233fa5e7c5750afa17ba5c2c3132002446a1a1c005068610345c24b9f86262e7a5e6c5a524fd2f2e002833d017a075a5e4c31317892f1e69993b7056d2f1688d8e4521250276076809c976f2a545db896e976716645d94bbd93fa24dc99589d097731a9c3f48e430d722ee417c911b12d92ee69b089fc976f18b45dac599053a2ece10386bc97632ec40bd817919212ec6681817d18a52ebe62c824319e516361c4858c975b00141bb836b17f92eae78492148527004c47a428d851a0a4c0444ba3892e2e8a5d3d0e30bd92e8e7608ec30d2d2e862ca867a973f0c544cc4b9d862628525cdca15062227125ccca17061e271a129cf9f04a5097612e8e94972f05dc6fb4b959c3e385425c8d70972319743594b8f8b9e1c925c6cf910482091463e4b8b97162e340c0818318b12e36630818519bd2e2e64b8d0902fe34f24b9c33306d60d6a48bc5cf21b523d648b88f512e512569928494971309c44a14b878c8615425c1d3c91ae1000e06f800290bf16cc42f45e786da179a5c0d29d1aa9245e0aa891695931654564444f892e113a453c593114d27562c893968aab0ba42aa45038ca2140a218c68f08611076095841c8b530e74993454b8a9616a213cc04904f1235e2e389d48d2316ec348444981b611222f3c0df0bcd160e07285828d3f18d434f42cb8c620b2a330c66111ad2dfe0d9851b140d2df66a68cf302f231f25a6cb4d1bdd2b0657a8abf158116162b985848fa3037c3e84b7b9c2a43746de452f86f614ba273d11309cd2de6321910095db2bb480d4b719d5a2db675781c496371f6c80d82d6836f06dc58d419f833e476a2d4c1b70b512d9e01a8f7e96c744142ec4b5f8b1e164c33d4b5d9ae2350c0b98d1896af058c569405d80ba477227cc1b509f12ce606c80e518fd2be606e80df1b6d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c6db41f5871e07d2219c6f505c6230a1ebc1ed0ed1025e0cd8096858b057c65d4169a18e47e204dc1611869025e0488d4e81272be40554091831a025c5738acd087a33d46de923b1b6e05a404d8c95008e2dbc1628bbf177610cc6dd8ad11e9e12ec0c887c1186a1bcc37b8f3d0e9241a405583d707ba164c0498091259216d493e47c183c20af46cc44bb812e063485d8acc8867063404b8ae7087a10cc0c6809715ce2b3491d8ad11b7510f601a80331976058c61a4433812e33d46de818d159a2b9c04d8c95058a48ec6db8169008e2dbc7a78b6b14e105a61bc836d06e636e46da8db3028710d480b4097812e36f2076c5f51b65025e2198db9031a025c69680ed097636dc91d8c7f02fa36c415f833081db10cc6dc80ed084211046da80971a5a050c65d8035087a0dbc02582c502d23d3a21ec0db01aa30d485d8c7e82d310cc076842121e636e20a1c04b058a058c61a8dbb0066036c25b90f302d1025e2198db901da11046da836f009610f421082c5178205d40bb8c7f1b620afc650814319761f042098dbb1b6612dc01c82d301b6325404b8c34828736e41b781431b7532861668a70828712dc8d240ed858203b409481431b56326e65d8a87855636ba224c37506de36cc6da8335214103b60838d2d02ea31fc0c68103197603ec01184331b72032c06780ed1b6e12ec1bc8449084239c2224d07709a612ba219c2c508662a1c6de8db1237646a421c8d2d0056008c16681751b3229c463f80492176032c8e68c3501da36d46db836d0891325606880ca950f10cc15f8db0886705dc69691bb1b790b165e0813b027204b40998db91b5633d465d82c1058a0aec208843309b905a61b7816905a62a1c67a4c9383364e04456467f8cfe39ec0354c91896a387236ec33d0db93216456896498af0fac8b64c218c7a119c8044be188de4e7a5efc65326012f662e686b082a7046c0a94bcb951a114c08f4bc382aa20948ed4bad88e211b444b4b97845e059a5bacc891aae05d469b4771a0a20e643b8870896e7055c1cc8e8296c3119c02e4b49818624c259ed01513292816291851b14092c7e7c98fef112d2bf641b8b608ed73e343b54abb95760c241828934957727c41818960844f166448d9257044d2a9e1e28703204d1eae1a8900888ff16ec26b83990d12166410383450f4a1eac3eb847f0d3516a61fa864316f20d442d28f7522be046c8048391011210d405c85a90b0a0ee41d0851489e30c4c17cc30509e20be43eb87e91c7d120e24b848294ff195c31e83f509b928861448edd062e0eec0ea93529403148c40f44bf8eee1aec3b0916f097e05cc77249c388d211ac55d491b8b321a52306ce470c1a30f21d5c20f17c10e9e1d583a709bd099e62b826691d72e5c6a1487d90fa2d7246cc61305ad22e67d88a2291274be43d7487d9fe22e0a436c6510d2100160028bde8bc700142f147e7800a2d2210ac00504291f0600291ce8f670014500476b800a474a37dc0051441027e002809e8d7b001448d4671800a19c2314c0050ed518760029372813b001404e4617800a21b228fc0050a3d0e5e00283968a2b001428a460f800a4b12050c0050141098600282608beb001492345eb800a1f9a2f2c00523810ae600282b88baf001490045ab800a17922c5c00521fd1606002906a880f00142034579800a1f022b8c0051d15137e002858a89bb001431444db84123f1a26cc4851e9d12761ac936887ff049c1ff449586660d6a20dc5f526b90fe6002832d05720cc2197c289065d0f6e09d813119dd094e74a800501d6094a1a1d0d703650c46323866c85eb070c3ce427f861a23aa11ac3050d7907f62d687b283e716fc18841e78c4e12520dfc613037d075e1fc8bd8831f00cc0f9416986de21f2059c5a511b1005e2cc85d6800b005c002833d0b0215c473a849c802f005c002833d09b2136c26f80b300e201440298a7f02d20f6c5b988d313862f2c0dd41698166013c0b4801714fe014c028804300e2079c002833d09b2136c26f81fd1172075c5e586fb0372063c1a141fd802e02cc53f804f009a2cf40bc8afc8167001419e80b31126046424e41e783ce18742628c2081cf01b403983ec802f1604002833d0ae20ee400b81650939005e00b86170c1e07f433c80e703cd07f62b8861d002e07f40a88005067a16048ac8bc3071a16ac11a831f107901962628b82802f0cc430e8151000a0cf40eb801702c6118c08c82f5154d005e30e86750ae215e42f58005067a2f0c0eb838d21d2187433a8151000a0cf45e1838d002e45fc26d84dd0966119c13f841b175a2dd40328b1e954f04a45534065800a00e403281331e9d31ee1be9240917301ac45c851d117929fe039807114fd18561df8614989f18b462745e38bbe178a63bc12f027233ba638c44d08312f7e3478e7694e32f7c53848eb91d605f40bb8c6098df12b433984ae85bf0b7c16c4abf992a2afc6b04c6d9bbe377425a8dd898cb084c1dd4ae395c637ca0a9c46502a5318e33282da98bb42fc2544bbd96d22ef46174b899712267a62dc5bf04992e365c68db11b32092463f4c578aee3daa62ac36f06ea37ea4dac65708c626d25e6c50913ed1d1e199836b0e8e0d6a5dcc5451ee9112e1fa844a888f04f409a8cc287ff111c02983fe80ff2ee4284807e94a7294c65a82a91979) (ReplayFast.packedGroup 6 0x211a357c59b217a013400886af1dba030c41c46af8b361d0402680110d5e3b7406188428e8f1d043ac8edd10851abe35787470eb3013406180108e9314648884747861a166c2de8edd0fee005c41546af861a3b443f5878f0d5e146496a47239b920efc6e346af97c618b4326804d002219b43578a2d05c211440618051009e1c8c41845e9809a004418688851112424c3f687eb0fd23cac3c786b90e8e21e485e887f0bd21e743a4880317c620bc121829101211d262dc830d002e212a2f4c5190bd23b523a3c64700a601447be87470a3214749b7887e8e8f18b433682a924d51d063508be101811cfe43a88168e7b014402693348e47318c33286271d451c2e029804f11f2228c1fa8a0c8dd70d6447946d786263b42366c5a525c11b2e02980510d8f170c927468ba0261a6233cc5b5272119861fe868f0cae1a2a2ffc5a5156514263239131087d12fe25f87e08a0b1f9c79044ff942a0c0c4c144958eb213fa224c3fb02be2ff221ec5bd01862a9a200cb6502d50f7e81e8e5f070e02f486d87250ffe0ed21c9c19b017a4a6c08d811912ca32141ef8c9286c70d646f4433f88e217fa158c2d106c5089609c80e111dd06868ed818f82be105a080c6651d461452076cd63166a34f2062c46300b9025615991068073199478181d51c4a172c88c821306ba198446a8127211d00de3058c068023322401b8c730022058401c8c81009e0c845c54011806e31cc0298c9d00a231f40278c59003e01c402b8c27006603b40af8c61012a04040628c9906d60ccc19f87390e7a004436781a1015a435463c40c5809e316401b8c7301da057c6308c27007232040298c9d00a231f402b80c5081e329c0988325012208840c740ed984e00dc63980391902013c62c801f00e2312409582b118f203b40dc8f89042e089406e8325012103b62008c9880c3138450f8114806f014c64e804f18b2007c038812d006e31e40dc8f89042e13840768c2716d2089464c833300c2014c64e8c9906d6085c0278c59025a015c724422580a632740288c7d00ae13b465681e106e23922076c03718f201c400f80bd037100de01b80ed05623122076c04f18b2058c0764037844a32640288c7d03b600dc0278c59025a014c64e805716d20ac462480c5081e32a46538425096e0b4a112c05118fa076c0278c59025a014c64e805706d60e4c6138b69044a39221c9c40107263122200c04f18b2014c4058c9c8727013c0c68b56818b0dac1b78c99081e329a01cc2e1003e01c446d8c79037200e41178c89055631240b28330807300e40628c488073309c01c804f18b204bc1c98c7302be3224630810102461bac79e872f030202441918c96872701c400f88db18f206e400e8f89003606340b6938b02b903b60b98c60818b0aac644409b8cce0b9a01cc04f18b2014c64e8cab084a329c0288c7d03be04bc02b809b19460db401c84c718e617746058c49081e103464c40398136013c62c8053193a1094653842105c2007c59d86670cb23ebc01c8c99081e463c385409b809e31640298c9d19561094653842100de131404d8a7a807300e40298c9d19460db40278c5905c2014416d8c7d03be04bc00d802100ae32241548c791d1e2bb45728b39045e309a04dc04f05c2014432c82db0c2619e40298c9d009e31642128ca700de108465584c514f6199c0288c7d0136320409781df018a32641b58333067e1c8c3a040c5881e0d4462482af1f1231e204dc421084a329c33a8a7a812f077c441409386f204f43634091812e02446a780c519ea026c6968ae9030203a46d88dbd1f3e032c04986cf0dda03b2065cfc30636484c2564093813634b40488d4f0196059461a808f012503b604d8d2d012e02446a780c515d203a467a81811b620c846d5812f1b7a0404091842123b1032e65d80911a9e031404d8cf51a5a06040658db0813702446a780ed0122353c04d80911a9e484463f815f197602446a780c519ea04ac0b443638592147a162c50521cd04d61c28bcd0a120d8a076c0c519ea040407e82c51a5903160628db701ee03b465d813502c2484461a8c7f01a60e4c1b4838d070e0e046dc8db31b6a04dc59243939b5e013c5f9843c826b03146db80ed19760e4c09b81351b7236ac1c68448872703b465d8d2d01fe03146db8141009e0e4c6d589471b7e11241c68400889303146db80f7009e2fca200cdb906fa32ec0438387070236cc6da81150dbe1b943a2873f0682138494984010842430428e8494880347b4094439381da326a062c0c501da32ec065c18d0f1a2a1c6d540c581da03140a08cbb1b5e0ca46968db1032e1124200804f17e60f2c5e08dbd030646a48ff862918fe032c1588d7c81970e4c01280ca8727433c7d484ef072511266968db10252008c0c180cb18fd03160768cbb1b5e031421ec2ab1b5503169088c7f0282058461a91f90d961b5c04680df020e0b0c7328d99049203146de91ff12d50aee1198b1d16461b32076c2bb01da0b2419440ed857636ac5e08103028210f474281650a3e0b3461a8db91b3229c40248317032e03b40668c7e81db04f406984bb1b6e03b42248dbc81db04f45e0800d01d912ee06980331ece47e221ec3290577040c0a08bc102be34b415d8dbd23fe36d40b28c35011e0b0421082c31d0a013c0cb85f51b660ccc3a38adb169e)) (q (ReplayFast.packedGroup 6 0x134008801b002600040298051009e2ebc1218da71b4213142128da48037006c01088310eb221ba010c01b109a006c718889f00ea0c4c00e88990b66005c8278806803b00041f18013803a006c00980e7111d004e026804f0036007403a86a10956072c189807100de01cc0368013176e23d4190832302020084713866700a2113c0ab889f18be158c6938cdd1a5634bc14f86fc81cf01d400e80210002039c00d86a100a6129c0dd8e0c8397040400e80211c4e006c03a86a109560854427886b085a072a10ac01b1099072e24b81ca8203006c4488075003a22941f880010042039c45e85b909ae193c71388c710a618d43de40c18b1e282a010c01b00ea1a845f880750036008444d86471c62227c31688910d4200041e5888f092e40ac71a84c102aa06342538248804301d400e86a1003601bc0008a7b094e091a00ec01b00ea1a845f8401b80a6013c00d86652369006e03a86a1003a066c256802108a2006c060801d0336063403a8001079619cc0aa842d0202130c3c187811c8638b483e410190ee0c4c2de86d7002e1fbc40686f1042a18fc4194021803a014c0278805004219cc0af8c50804301d4350801d033612b200dc293003a066c03a86a1050612b400d80210d1e0ff40804283803a066c71888c70182063403a800107960a0a149c01d033638c446380c1031a01d400083cb00a6013c402828388a20a0c02088468507130c54b9078818300740cd80c0803b00040368073003a0fb400e859d0b3e0a0c0aa80750d4212b4149888910d61b5c18987e91c860bf448a8bc51f8e1dfc41042fd800201343d080110186211c7a5867515450a4e00e80750d4212b414984f108590a4e1fe868f00a6006c010804f100a040200ec283003a006c24f815c850701340278ad28493013402788f4848f014c0278e1d05fa3832073c06d00a601cc073421b80a6014482b421584160a0c2e38f9c83b71bac44441cb80a6013c68a8e09084a3862073c49107d901d603a80e700020f8c0cd806d003a006c026804f00e2072c18c81db05323f24250815d1215076e0cd80bd02da01bc03991dd09420d7a0e5c1cb1e1e066c036807100de013402780730525072e0cd84a10d1a0004037806d00e201cc19686ad0636004c10a816c81cf039c03a8001009a013c00881cb03b6131468981791ad9076e07381cb009a013c5c141cb80ea000426484cb1c39039e03a800107c601d42288001009e066c0e583db01cd072e026801100a6013c06a80d31fea30bc4518805075a4022073c0010796243403a87930c6a12cc0cd80e71232072c2c884510fea014c0288043009e076c3258ff51e9e14b4171866d0f9e1e8c2ea85af0b62493c47c41db921a01d4259819b01ce24640e584510fea010c03880730e160b4c27d852321e615646b941cb809a0044029804f06de23ea073c07508a20004259819b009a0044029804f0cce1f8c4518ff5027603540c886f30dea3cf47a191f908ba1d2c1d68c5480eb039c03a41bb91520d6443940e7800201b4039930307d903060738000812f04bc04b4075800201b403983ed111a013400880c31092010618b873c803f0d4481a8c408003007c060804d009e066c41e8317009e000400f804d03362e0c0288b7d037600440368071105e090c0488299207a3bba00fc001003e220402680110faa21fc028804f00e201cc83b8b4b063220bc2ac88850a46010200fc001003e014c02680110632072a00fc7d500a60134038807320ee01d43338559003e210441c85230022383c70b83bf105d007e03887d500e601d43338559009a076c00f80110492086a0edc30f10c101d683b87d5009e01c403a8b4b108501d618788630faa013c0388b4a803f1f5400f852310fd007e1868051009a01d2000c001048e007c0ed82678cbe3d720edc88d062a1cf4417401f800237bc0298de906da013400880d900a2367c0278d09048e173c021801f00e2099c664803502560f6430a875503ba076c79e80911b1a47e40dc822f1875099e0008def00a637a41b6804d0022013c68482470b9e03641ec87551e7a05fc8fc8d3d02c630ea123c00100a601340278011039606142138d0e839737bc1df8de88003000418c81ca84370134008805300a236841df8da283972234026801100a2030c0dd88490646171c13341bb809a014c8018011009e2af40bc83bf1a1d00062ce8741009a0044186807100e617a476887ed0fd21e6c35787230e8e000447086cb0aae1ad447940018d723cac186807100e606ec00086cb0aad000635c85bd0d0a0134008805300a22b5c9b7800111a613547be85950c72072c7028da307821e9c123883924da1cfa0e5c04d0022014c0288043009e03641df83bd1a1e36843d3812f048e072a0ddc62d0f361a14026801100a60144038807309f6155c35a87490f1a38141de821b0376307210dc04d00222f8c06188348377014c028801f00e22e840dd867b258e086c409478d877e13f46d147498e92429235ac51d0d6a1d261df8e168e8f167c3a34723861a3b443f486b90fd61e3c3f68f2b0b7a0134008805300a21c8c3a4891511ba3df43c688ed26de170c28c9279063e49ac40e821d01211e36038807309f6155c88847498c8e1e34316874917d51e36029805111c223947f3851926de23ca357c04d0022166c3578edd0186) (ReplayFast.packedGroup 6 0x14e0fb805280e307fc0384079871201e48c7922303f6069c1248b54892b18f43148f8e892344ec48d441b8fbe1fb420d8ede8903146c34844799856309c0bc8c2e88d307ec03844498a4e06c42734445861e0e640ab8f2f0c0617dc2fe86050ad10f8e1f185f087f70cf4699401b8036327c25c8c6a87cb4d241898baa84db09b40d942478a3a148c501418b8b764b1c101818a818b0f944ca80c505de264c123899f03b6263c229864b131a449c981899887cb0f944c881db018a199c80a43e583b6263c06282ef1326114c3258e31133a112428c83e51eea26521f2c497097e4f12123c0c50c62076c4c782ef1326114c1238991229226742ce89990df2168c4ca424787ca091c4cc43e585de264c0ed898f018a114c33386f91679091e2ce824713390f4e080929f25c20d341b1c0b900810bbe17780c506c60f4c250899f131a27ec3f486b91c8e0f921e9c98d03b60f4c25843e58726247a1e9ce31133a0e4c48f83d31332076c4c780c51c8e1f7c3cd937d24de06ca1e9c19b07c6167c2e29379084e17ba1b1ce31133a4db41b191dd133d0d8e4cc8591018a18c40ed898f0c964d3c16585b30fd62654902878f07a60c2448f41db83b60bbe718899c83b70bbc4c981db13321644062862d06c6264424b86930fbe1f5c3d18e2d269e267c4c684970c5a254c62789a713a90d8e1fa82ef132603140ed89990c5a48344cf898d0c8e4d3c3f687eb0f461e3c95a902313290bbe06282ef03b626647e782cb13290bbe12a899e83b7076c4c9819b08be4de20edc1db2606267a0edc0c50c5a191c123899109020fbc177899503b64e243f542ef848e26442ca8f571319091e0ed87e90d72391c99d891e83b703144fd898c818b266c0e4899b1c4e2674062899f1326076c4cc82471fc21fa435c8e47007e247c24b83df1321091e062899f05da1964186863d1c4e26742c885b3132626341e78f5713221a3c2bc8571054218d412381b30c9a23f48a3801d132a1ca413781ca848f0fdc062819f0292056c03a84af06ba0a7a0edc99b08f2076c186865905da18f47c7876b22660bbc2bd41db931a11e4713899d018a267c4c98ed10fd21ae40ed865905da445c4ca93c513220fdc31e842d07f60fe20edce27133a03144cf8993131a3b443f486b91bee12bc256865703b63e644ca903317b60ec40af8672818b26345ef80c5132626645b0824707ea128c610844520620dfa123c0c51326407c28c82471322263c40f84910365031625982470d1a03147bc8edb0c7a12a41fa82b91f1d031612380c51321091e18c8f0f0942264c4c6920d048e3de44cc805d131e0f947898bef036649241b142479e1e263425089931ef226641e7920d00ba0f94329863d1bde216433b807d01ee091a1f2c469241a0c347bc899900ba263c23483e51326194c4c683cf0b6a3c4c35881b30ade0d643288e2b0c7a267433b85910a321252234c30d1ef22664329899108d2264c5b08a4d1e2626344c781b3103e146428d86770c762652234c991131a0c347bc80c593320f3c2da8653018a18f47138677133a14642c88497227200fa1f2c6532729076e1f2846908d619d4010915b03b5132e5a684ca8b53182c90445638466186c0b084928aaf0f2c87a4545a54605b22a0c5cf07bd07e60f781f88a2b193434f40178626005a197c357065d144e0c9808880f7170c1f4807a8a1b0c4c92844038c62191c20144cb8b7e42a2260c3030d45124623786550a82017c42d444f832a4de2224c4970c5a1d7a000c00108910f7e00083de872700041c94039800200e2226c0010b5110b60008b1e884f00045d643d380020f4a1fdc00115f90fb60008c8487cb00044e143ab80020eaa1edc001128d0f660008c70878f00045dc41fd800207f2079c00101e50f060008544877b00041fd435f80022f9a1abc00117e50d560008964851b000414641e78002079a0cfc001033d0bf60008b12853f0004595429380022c320cac00103290676000819c850f000441b405f8002017a05ac00101690a0e0008844849300048f44079800201e2123c0010dc5086e0008514842b000446f40b3800202ca0edc0010be5072e00087fe8377000446a414980022342080c00107c9039e00088c881af00049144089800246ca03ac0010a1901ce00088c080e30004776406f80020a1a036c0011159019600088a080a7000444e40518002225a027c00111290136000844c808700040a4402f800200ba020c001011100860008726803712dc25a8c68802744e48d840118b6a0d5a000ce310022000400980411209004e00080110026066c03a8051009a013c010873d04c6242c430828102aa0c4c40d87b51e121fc400d4021862e004200dc0750036193c353400180ea006c32780010796010c00e826f0041010e0088e31209e2b2a010c01100a2013418b8262803b16cc5b140119c6201d4008884726e238c400e890500e6000400d888900ea0c549d987ed0e061c341e5805300a201c44358209211641240619051104222c41e3826f017a397c0ed8233163a144c10d90cc8023004c00083e3002222043ac8840802301d400d864f0026066c00083cb009a013c2d985911dbe1fb43d185d90baa07ac00880d7004220bc3f980650036004c0cd84b300a6010c0278ff500da3d3c1aa8ac280db04b409d8d128043))) (q (q (ReplayFast.packedGroup 6 0xc67e804b198e03f4095800d00a601548ab816100f332240b48c3880ab014c006800300a9014e0018cfd1a6e014c0b98d5680a734dc006800319fa05fc84d8c88801b00346ec800319fa012c66380fd0256011c03c80c71a6e05fc0c08c891ba20c8c190825f012229c407286c5022a0da402986e4818f01e40b08c39000633f40258cc701fa04ac0b4824880f300346ec80030ab6000c67e804b198e355c071823f01fa04ac02381150dca1b840bd87130de637440c8825b04be02446ce81dd275a0f5413d40559fba156a029c00319fa012c663812b006a011c6e18f6d00a6024407281e91dd647d41bd8dd300f23792006c38d001a34dc0018cfd17d2031a006c05902c230e402a838d01ee053c02081d9000633f40258cc7025600d49088c891bc6034c0c291f9086a37443678dd7064243640068de480ab0e340018cfd0096331c07e812b006a011c02c814f21be03dc0b080411872015401081d9022a12fc6eb86e50ed2110c06b4059a476016202ac38d21be18f419c404b8096032402580551bb203dc0018cfd02aa05fc0c08de3191237442648f9f01950156025800319fa03bc69b805501d205fc644405580aa0f2c025816515f501566ee8379000633f409880ef1a6e0f2c0258147008e31b402a8c390066037c8ef86cf0daa3d0c310875b03b20f74020845908ba10942968dd7070a379200ccb4704be006404840ef82be012a064c15f1a6d031e0bf84a280c7058469b405582ca012e02a8c391bbe012c6ee816d1aae12dc019800319fa04b40238be902f6156c6e8923b0d3a37640488379044a370c0318dd30826102c15c406381b64712025cddf0096355c0018be900c612e46ec838d013a156a031cc39081e374c204841102da00cc0018cfd1aae011c5f4817b0ab6374491d869d1bb202441b982250572370a025cde3000633f46ab812d09660f5c02a8c390096103c2628dd323aa3762025cd57000633f426980592476012a030d0171ba50166001855a80ab000c67e8d5702c6012e0b98d3680570f5c6ab401983ba3672006c1fb1ed9000e6f18003003200342638439235200a408481f1095d003600680030282468c025802b1872034c06f80dd191237646d78fa304ba1324191849318ba12b2015c04b005601546eb402b8006050485d91ff191200ac06c834080ab01546e980030032370c00681651a6e331c6ee813d235d015600180191b86003402581651a6e331c07f8ddd00aa36bc91c86e70eda05041d68dd918da03648f58c891bca0e2c5934055998e0154031897116323222025cddd0006016461c8165001a34dc66380ff0032370c09e80c71bae012c1b786c503d207942738daf1b16374c0308c12818f003469b80ff000603bc00c8dc3027a050485d824100ae1b140ec81ed110e379202cc0191b86377409e800d1a6e000c0a080591bae11048ff82c10056331c85081ff1bb101660068d37011e00cc00c8dc31bba016441691ee80b3003469b808f0032370c001814103d207b42738daf1bca04a40398dd8801b00646e1800302823aac8dd815f084211046ee8447198e375c025836f02c230e49088c8901a6016407b80c716ce003497e8f6d08d2374a063c1d903da01041c78de480b337746ec8c6d077e031a00cc0030642374402c8c890032060c69b40ab864a36ba00cc0591912000c5f486291d5646ec0af816108820b0c6ee8cc71bae367409b836f1872034c49d832505d20064048827903ba085c00381c109de374a02cc00300b2450401191d680b3000c02c8325012210e46ee84411bae0dbc1908421242234dc0748f9f17d218a43058141234603248d28cc702ca104c61c8dd301ba023c19980ab028b43bc27a41299522374a064c49318da3f0c5ec84ac80b3066c001cd57000601641b58ddc80b346ec02c8e4b260d01668dd8b748007355c22d85250192375c22d8d5707ae370c09c81291bba09040a29017047a42ec1608dd31bb230e42198059000505160648dd7025237741208d5708b60f5c02b82c1086504a60648dd708b605148e6802b025103266ab8be9009614a40a291bb1a6e15a466380350a42370c0ba81772352468c6448dd10052008c08482d109ba0324048822506e23db48678de48a4314a48dd8d370a42355a2b4c45b058114a622d82c11bba0dbc6ab804b08b60f5c2198525930234dc290c177057e3742219ccc708663772273cdc303ca139a219cd57006a04ec7a78dc31aae04ec219819089cf139c6c5445b887237742208dd71aae0f5c1b58ddd06de355c09d84210ecd110e0398de487af036c06a8e2f18710dae25b8dde84830de41208341a1423762034c131084a374c6f283710066011c1b58daf08b60d0422187390e6a1d144b984fb09fa14946ce83d700d1116e0238de51ba61094098836b1b5e11441b880330a421d143b1845b25fa14a435f80db064a355a290c36b1b5e0dc4019897309f613f428e85211b3a42441ebd19b01a632221b5c371006603740f586c10d7e424439d8745068214744b940d79b8630e4019809101ba07a41eb8eeb1bca0dac1b78dd31bba035c0fd840f1ed9139e6e181df03da36749c28de4897f2fa406f80d31bb2128e04e8c88877f0efc124d211191109061b783751bae0cd46e9401980920c941908091003209046e841ff8fa243120d3cf3d0f3d) (ReplayFast.packedGroup 6 0xf3c11b427983623cac382908705ba146486b80c484d306ec1cb426187e2192c26b900f0d4902b679092c30159097e28c851d068509760d887430e322f1a12dc04b1f91095e2d988930ba9092628c8523049109469bb912503a62332124c34305dd091e08d810084830e7c81280de847b055c614423b941e465c473421383ea098a0ffd24909a507c632583f12562414a0f2c30f06b2030c64541498c4e0a84086814883b3414c729856c837f02f40b6816f00060464044419d8c4635c20c0c6970d3217e42fd8561090e0bfa0bfc38f01ee01020bbc76f07e2414c2b386c882d3207c28c8f75048d05366418af502fa321a0a1d2a7080105064d089bf07320d644749152802716440094137829601b209ac22f03ee0ea42748be50b55002600490c88257030c4eb4129853a30f410383032685049e1318a9b03ea1c52090c3070031012e32d868d063a38940ea90d724f6138c02592b70ae247fa076c27f01d9045600c8e3110a22312003c375000d042e1fa861680fb173c03e409f8426027c130826882130a8499640ff939a030c52340fda176098a07ac20b047215cc15d40f381e603bc07a9303095d03d614b80ef05820a24001887c81e7052c7ad805081df1194230805081d3067426983eb07d20082071c28d26c5008e01180290cca0ffa06fcf7506a2169476a83b9071e43a200dc01b181d035e0638430815b1f6c05640d387ea190c1a88f21037e185a065c207060e055c72e848305fe1ddc2fd87e10d35032672e87d70ede120a063c39f01e611d43e140ad8a2e478c28840ab860a0062047c2ed00b1018e176865900c60cc41438fae811716941e94089817a0d52029c64300a50186043806080ab07bc02a407f8c5e048203cc2a30052041c16f405980b20ca2038c4630ce1019e23984750081018e32c82ed08590166195800380064c0c01e819b01ea01640b2879880b3018c00191dd0cbe064c34680f5064a0c8c02c8419117617942aa804080c70c8c192800320ee4c0c01e857f1e263a740254003864a000c19185a90aaa03d40c9804100b201c4191800300c603d4033406386460c94001806305a901c60af88ba80cf03345c54053869e0f04997400380fe014c03c819b0282000c718832506462ad4044872906260a14144806f173a01c40148103249a019c08581271c8212aa038c1411d0a450458d81ab01ea09bc02c84611f1e022c0388887082a38945c3408ba1ae01840d98b5f1df228145b64089828237146fb808902060b0472591ff084237cc045807315c5022e6fc83af03da08ea044cdc50556332203fc14100da0a44145828100a601e40018e31064a0c8c137808900fe01a40a0806d05160a0400183250646371415582a919923634160805508c201640258ae3070e105203fc08b00fe34f46e2830505560aa40ab8cc91b1a29e40818055033e3a1415082d68117287424b8e4d13e502266fa8089173201fc50e8591007e1f7c3d1867913b9014e0cd80031c62014c60c408980d237d2029c19b1c6201e41408291011605040368281042e0c94191805302ca0b04210836900d211846e28d3d187637cc047813d08b21d9479e80ac80a70a04192832302de08bc034805280f30504192832300f20224036408b93722a54547803b13fd02260a08fff020e05840458089041a06948ae408b85ae0a84044c5ad009e2ffc817407f861e0c144e640798282057c7ff80031c620c941918ab500fe012c16b86270542493403c88bb00dd01fe0018e310336057c60c8ab502c20c94191826f0fb601e414481d500fe49d45ce83130b2606cc326801d079e0c244ed407f98322ad40298b9d17f60c4c2c881b30c9a00741e7893080f31ca4029406986260c54062406799a6373c1578d9480c7095c5c540618c860d3c8f284f680b3184430f86270c320fd435e82d880ab22cc74481a5069e14dc587405394a622da025c60b11b100d605e823310f64ba41c3806c805702f41f64019803200ac001c019000633f401a8c8901a605fc0318c38806b484485d804b02dd006600c80030ab60064644800319fa012c66380fd025604540bf86e51a6e1b448fc80548033006425980531bba2fa401a836906f202746ec40358032014c02c8dd700c237647d380e900a637740018cfd084a012c66391d7213642ec0458c390252019c01a81d909ce05340204035806a49048f74067847e000c67e804b198e03f40958035008e0e2c6f285831b5e0c94273888280c3014c6ee800319fa12cc5f490bb013a30e41c3838f00d1016600c84b317d201641c0809c80b300640298c6c803300640018cfd0096331c07e812b022a1b7c374841c8033014c6ee800319fa012c66380fd0256011c21084251bae045437280192332018200cc00319fa012c66380fd02560454373876d00a637742128dd708422fa4033845d0cce00646ab80591b864bf40f481df070a36bc6ce8e7d026a01fc12885e280b3076402c8de503d602aa02cc14d000633f40258cc701fa04ac1c2891d011201e200cc18d000633f42ad817302f634dc6e880191fb9014e00680531aae0f5c259800319fa012c663812b006a011c2ad817302f634dc6e8869d0122031c7a780531aae000c67e81731a6e01646ec8de306da0dcc6eb81431ba5031e0ee81e91b3a0af46e1405582c230e2029c19b001b)) (q (ReplayFast.packedGroup 6 0xd0a02ac19b00aa0e3407b835680ab0c840a782ef000617c41b180210122044413382f104d6437c59482fb06d201546f78df910aa33246f480e503d61d5c68482c3257a46347314055801a437c1c48021000617c45cc82df05fa0fdc2b18949139e123c02a841e85fb12ac5bd42f185e21212133c2ed06c6437c1c492910079044683b814f00060d8c01082ef06420034176826b21be2ca417d83890222099c16fc5f1093a12bc5bd4111800603d48b38161016203f474482c303a2186c16f811105f912762d5855a890b065c033442f82c246045c5442980d2156a1b1c19708c20d5a177c201032e17da15cc41d209e04844c442a581ce134a138c307176503a633a80e884cf12bc6fb40018002123a12bc3630165092e24b8ebf0d724f047d24229890a25d2113c2670ad108162c1801883cb1a342c0825b0a0a435a0eecc6715ee3232032c23f191e1e547ee909b0c49017e237885b00ca017a03fcf7d1fda01fa05dc0bb008106be321835109f202d420a41a78b221a0c32485230b6218c421f879d0da62dc412b853b0a121fac0ee84b501ca0b94152842318a5060e03c84dd125600ec49f407980f2060c2c981a7083a4c2450d41a7834e0c5483c87ed0e1a422c26441a7862a0c2410285b704e2164c723863524b21f7c80e82270e0a1c343d1864d035e08a462d88a7034e17620c1c0c500f2272c0f2842c80f3164c18c807900d6092c216830916121f7c3eb87030ede39540628207223608d40aa8483030626b44d185b5079e0f141ca91da8497092c133c303061212fa125c2050b6e09c42c982b909f60bbc0d881af04ce2c243ef87050e1a1e8c11488a70bb2146429792ad0f3e070c79e91f90495099e13384be834f47e40d3852e85df0c6403c827100d6164c16e87050e0e1f7c3dc8e470cf2132215cc2b904e20c6403c806b0b2612fc58487df0f4619e44ec42b9863201e403585cf05720c3c88d872d0f46171445342b9840a09c42c992070c6a49643ef82270f4606b433c8f211469099e187911b0e5a1c3498284c883ff048406241e58b66005a0f0c207046905a618d80d88283279405584c682630c6406cd07700f3099c03c82b91e26293406c8553149226ac536835901864bb4098909b03c904c6098838303fd04c664e8d670f2a3f7459f40d980f20ae42a98a2280f33c4c15c847d01b228e44d089d7061e055c2508d3d017e2b840988df913ee2e340018079107904c628c8f75203e28ca06cca4d1e260ae424e839902d20bbc4df883b135220fc0ab85bb103e19441f8814106b2140c829837b03c21dd43b987790eee1c0c3ae8f090fc20f24214842f0f2202fc06c8131023a459441e8003012105a65268f130572030c25081b313c6207c28c8169203e047a250c30f02ae325c7ee8d3c893b0f541ee83d31c660ea41cc849d1f82414a0f2c56f0f9627b452489ab144607945364079a38e128432f8f13149a01e45268b108573293402e8f130572154c32f819b01da20f403cc07905824c2a2a9c4a10d66154c30c8fd688f735bc3228df4877715dc2ba857321ae178c1dd443b809e0ee21fcc43b17d506de32183f8828f064c0cb8053078206dc02040b7816e40e2097c9fb13ad026e88a82f28043065c0cd812f02ca026c02c858d0041032e24b80ca8137026c0b28b5b02ca103c5ef8b04825f05945ad409b82be059416083210006051c8d091550032024425588151b9e350c68c8c4303d204bc06e82210e5e392436783690e3e026c23d4065810e0204032838f1fc5027e2e3859b013d17e67cf8fcd23b50a0e0a58282808b011460445f78722054402045638006158a07fce3101fd13fe71884fe8be738c45e545e99c622aea2f2ce311849171671886868b5738c45ce45a39c622fb22cece3117f5162e71887288b0738c460c457f9c622e6a2bcce3116fd15c671889268adb38c442e45699c622c5a2b3ce31155d156e7188ab48aab38c4554453f9c623e6a294ce311f291496718890e8a4338c448945119c622a0227bce3111fd13d67188aa489df38c44d744e99c622702273ce3113b5138e7188aa089bb38c44c344c99c622912263ce3114b112fe7188a18894738c454644879c62298a23ace3113cd11ce718886888d338c4432445d9c6229da22dce3113e111667188a88888f38c454a44439c6227f2219ce31149d10c67188aac885b38c44e4441d9c622ae2208ce31145d102e71889b6881338c451e44059c622692200ce3113990ffe7188a5a87db38c450e43eb9c622ac21eece3114a90f5e7188a9c87ab38c452043d39c6227121dfce31148d0ebe7188ab6875b38c44c543a99c6228521c0ce31144d0dd67188a7886db38c4539436b9c62240a1aace3112590d3e7188960868738c44ab43419c62253a19bce3112d90cae7188940865338c44be43259c62260a191ce3113750c767188a3685e738c450342df91c6013216cc2a125a10b5e267828309a10aee787844d20290ae67e1909b09a502b632180ac855f387c6488e148547162c942428d866e00ba145c15526c906ee2c4857d074a0e8c99181bb0d02101426e40e38b86010429f80e280e30c6434682ed0cb201c2063c0c715e101c67a08faf00e22bca0cfc39705460a840cf40d79e423dd406b938b16650a1e17882f302010a160cd84ce84ff20f47ee8b4484f7) (ReplayFast.packedGroup 6 0x3eda003c005059204ec00182cd1a9a077c18c8033020e35b409e8019077a0aac0928cb10bae058c2098bbd185e001c6b24033800a04ec001817303ee006426980f9055632c4160813f093e01040398ae1070e2c3a007c01902760aac00480d5027604e40018019000a0b3402b800b0066003c6678e1d058204fc08182c90882175c7038413081a37f2019c00302760014166800903da077c6948cb91b4e36a4160813f088201cc0b18da11b4630cc2a185e6801f002406a8057001e04ec09c81730066064425b8cd080671bd437b871f23320b9c91e8ccb0cce335491182912245003e0048175027604e40018019000a05cc1668057001607dc18f813f001e350c0b18c4317a60b5c25d867f00e63852007c0050592040c09f817303ee000c2eb864308263edc0de822f004a397c2a2400b8d1e2ddc5d4813901aa05d40ef8b591846041c0ae91bb0132305c56f82ab00662c8416084411836300425b80a480130c5c0b98b01001204ec00282cd18fa006400782b10015003e0018c731602011c0ef813900ae07dc65382ab189204fc0248c270066025c07c9227053201040078cad0b9e0da464e84fd05a1025e6538c7300ae328c00d83791e9d01260018c731602011c02b81f701e204d4020801b09a60da408a8f4e808f2ef409a85dc801304ec002801900123274005800f85821104655400982760064004800b85563122004c173045e309c0198003177a085c09d8c7302722c0402b8005056204fc1668ca718fa0dbc0ef800b1e9e32b4039801a800b05cc0fb813b0032000c63b8049042e0a04147822f046208b40028047001e05e404b825300122ef45698479158a00cc0f680a9034a22cc16382cf0556066408280a3193a0dc474786690a3e329a051c50b01460a32054c1ed0066011c63b8b7d055606640058c9d0152329c1be871a8153052c17d400b806630448d386cf0015025e580869d1e650026002800f02f2000c024828f050221f40b9822d046208bc10b813b18ee00641298bbd15a611e40548b7d0556066406d80f3194e32740ef8033008e0dbc21280970c420022054c1a5059e13ac12c86fa801f000c024828f050200140b98231045e085c09d8c7703ee00645bb8c2f04a600cc5de8c73011a02a436787370dda0aac65880d11ae6036c6b680eb0246003c0798d6706de20b41ad81df09f622cc6a640f382361152075cb7708423fd41c282c51cfa187206dc391026d034602381ed142631ec6b582831ad900160018cef02e601241178c2b01b600cc5a18231042e04ec63b801904a6015c62c808d01521b3c79e871f0de6064400281a519e6077c07540058276000c0b9804904622d0c147828110fa094c569822f1856085c67780db18b202340548c771e7a1bcc0c884b3045a0c64068800509590346001813b18ee33bc0b98049045e30ac06d821704622d0c1298c59011a02a479e86f303221b3c38f80570066006406880eb8c420da403682e70556115c657814b1a2503460f681df1a3609646794049862e3a5409d80d101d633cc0ef8049000633bc1328c2b01b600cc63b8c5901e61b62168c6690a6103ce068831702e60b4468881f7127203ca168c37b06e6346c9118d0a81e72d0c0fb80f9244e0a6468d85e1074e0ddc68540eb8fb605ca068c1730fb604ec06881df00062df409d80d103be0c5c0f68da9175205cc0fb80eb053248cc2ef85ea81a305cc7db82d1008e0c5c1328003027631dc0b981f701e6244448082991212034407c817908f22af4019840f032212e4654440f98ee1bd437b8a1323ea2b142768c9881e7166c18b813b00320aac2078297062e05cc0fb8319063e000c92689390fb6406c631887d15a606642578ae101e6134c2f08004881f0a5c06642d1862e0994001813b18ee3a54001817302760b440ef87db1a990b460018c2f00662ef41688d6b18e60234023813b00320aac658848506f20dcc6b6840f1ac9121601991e085a3011c0b981f70276006418f800301f2489c14c8d7303da0aac65880f31ada3f6c1be8e8e84cb0c5c8c0813b003209940b1800305560662132c00315a505ce09d8019000605cc1548d4882e704ec0b982a9003105ce0b980190006099409d82cd05920b44577848518f21a743a8816c890b2e4c09c81751b2a34948dd8d93055632dc0b18c310bea001c6c7426581aa09943a88c7882e733c40bc817318f21a7469242659a92036c618413b863e099461b80031aa212146e78751190205d469891bb063e372c0018d51027612141328c370d3a02640838c8101aa373425b81910de61dec0ae847d0931099618f80031aa2029c13284851b9e123c6a891bb02ce2f54158848f9b9612dc6e6448599ee35449c181730d3a34c2132c31f0006354406d813b03221bcc79e831f0006029c0b6869d23f2320209dcbd5027609945a982b11b9511fe28d851084ff11fc3298bd904fe426c5c5815f076111fe346849520b90eae1e983a907aa0db406184a086770cec392438d87562d52151c65f05450e2627a81b107590d8e2cc82f190e2275a177c0d718390b7e41e91bb01d9099e5428a2b094625a452f86490c5a0a7423f411193e6125c1f640af81ba02ba006c00d0043015402c400d8632066c0068111004212bc0a7c2ab19a504460cd8055095e373a07bc343060a24ca072c4750606)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee18b8e2521ae009c93d89e1173e0e141608338815b09f40568a17016702ac01640ad84fa00b411f8b9905f200b492f83931279028e01680a313f202b42788a8e815b00b452583f713f20c1414e8635117e197c038811f145602b44d9880112d22ecc72382b302aa29f43218214815b00b418782090186170483d872d0e1a1c0c12781c3015a2a142e4851706a64c242af83c8815b1e6c3e685191eea45d2051c0a3015a028c18c808f023e114c016865f0166275c7268037140620a40d985c904b603147ee812b07be013c49e8e8118e902ce0518319011e047c016862d016602d614e802d1c9a00dc0aa827107be00b44948ba1261102ce0168305053a028c18c808f023e18b434185cd100239341cf803703ca055460e8ba104e208d43ef897b129615ac0c540ad805a0c64047811f0c5a278c14e80ad135200b4726904f02aa09c44aa40ad805a4c242ca803714a1028e051802d173202b450b89c7248a031c15d8af0815b00b427880c50153497c052c3df1279028e01680a314ae13c44f140a3805a18d45ee815500a2013c0518a17176a2612051c02d009e18d4278864f06c624f2013d31124c238940ea87170b96009a04bc4671fe60a1c019c033066101960338fdd00ca2e0a033cb5d00cb0afc6e7404b95b22b5429a4037806e012c02bcf21036a02d45bc404b806e015c7908f7503f60d440258949082e11bc2388b0702022cb2025cf751e4207ec01b83510096105c1c88b0700ce02e41d98ad902e1012e02b8037009615f406f404b86a2252405640379eea00dc0258391035d012e7908037036a3dd40fd83510c86012c05a8415029602ec059404b809600de02b80651e423dd40fd87db006e025c2ac8663104a037a04bc0371eea015c0329015023e0d440168391071e14dc1d98165009e3e9c13389f8806f3dd40328057006e0214236838f0166059426940379e423dd40fd83510ab2025c01b814b04ad025e7908f7503f6091c596406580ca07f4025c1191e4206d402540659e32015c7ba8519005a013c03281b313c624f44eb87cd0c6a1242032cf190226015c7ba85191e4206b401680650b32044c79081ad0c6a0a7438e4065805a25ec4a589550c6a0a7415b8f310f99013e1828bf48097013c06f402d805a012c02bc3f50c8616947908f7506a21eac0fd839108ca010405c83b90b0a0e841ce821a80970f5c1d480650946015c1b684f706d6025c1d7804b07a61bbc1ea404b8636012a04bc09707a60c5c025409780ae0db41d48157053a132a025c3a901460c4c18783af07a6012c40084fe8097015c1b6802d0752028c18983af0cca0c3c1e9904102ae025c98a829d064a081c17f872d1e5611341eb804b0bca421a051c057005a028c1d7865d17b20eaa051c05700ca1a842568df6812f00b413f83af0752015c1b6802d1c52118c31e83b1201213fc08c811b069600aa032c1c9023e00b412a83af0c8e0ea414e805706da055c1cd83d3062e066c82a84ff0e6216f41ea4057805a025c24f805700ca0f4a02bc0a300ae0ebc1ea85bd075201441f2832480a30c5c140805101e9028e0168097093e015c9b240979fa200b2032c3a9053a015c1d7828b0995015e906802c808f0a74344863103e100b603283af005a0f4c1ee864f0752015c0e180470d55019601683d306320f5406180d907ba01c42f984a307520194187800d04d61eb406681dc80af0f7402b83af0cbe0c6406c84a300e2047c318803d0aaa0f542be83a90d120a74130836d23b6107c1d486130632036425183dd07aa01c42f9868d005a0f4c03280c3061e003413587ad054603346338bd11761015e02b83dd005a0f4c1d4857f0c9e426414e839b02aa1fb438185bf047a0db48ed839520ca0f5202bce330cc60ea401683d3062a0f74327829d047a0e6c5e1836c805b0f7418b802d075e193c1d4831300ae025c7199311064a40b49a4409786263b2c3f48e4326920c94140807381fa03d202bc02d075e0ea418983dd03860754719886707a901460b0832c805b0c5c1ee865f1cc2036408f85f30c9618c41d48689053a00b41b681770f8e19bc33582e10a32042486b85e5209e3102016c31701b239842e6880100a238cc71281d524c2096c38b8027a02e009c016861324fe15dc779405187aa0f742f9811f10520aec1eb404982aa2f72023c0c307a9003e22d84ef0bd21a8a005c6470c9e0502004c003001203bc00780430016001490f8291051200642c180ed08523f0c5f7404387d2134a007c00b00060144007813f02d5003e0288295052e003c021800b000a0a24001897702cd003e004800302a5002e14482971fe20a440078205000a002490f80ef05220a24001800a8067001402c400f801203bc0019378801700642ad858b17b611ea004c00500124c0c21382910512000c007800b246212bc5c0842910ad002e0018009000a4c0c2138bdd0015003e8db8b108017129c4754009852a0014001800902364c0c15283bc8013105c872834b1eba113c1de4007980a0c041038354800b2d1c00282cd0276006400180570012002c00382b1001e46ec09d814f0031003e002817302760064007924d005246a40a7400f82e6000c5cb40078276000c0078005059a006402b8009001635c400282c90276000c0b98019000e0aac658813f0206175c0b6822f0c86) (ReplayFast.packedGroup 6 0xf3c2918ca3195a245c1c7812a826b41249d490708217042c06080a502ae14fc09a840510020d0409480a3063904d60ab85b7061e082426d872d0f46028c18e858f12f22a2c29385d505120d02085c0a50cba11840f08435041a418409a864302160b1c789420d818210243248523014a11440ab86310cd63f143e484051c860c3c26d41e1814a0c645c84169879e16d438187a3078640a49cb40c182d2030412a806a818309fc06089ef1d6e2762060c27f03c205a432e827f0b2222bc51285b5079e441c182803b15321f7c4d685190f4617347ba867914d209bc15980c112be29bc10582591d5105a613f816904da01ac14184970282164410687d70ede02a48b7428384fe16444f78283261226b2141d04f02d109b61c9816984fe0a540b4893f03c204c403541e182ae125c182828282d3050414a827f0b2201e42e681e102d201ac24b831b09522764283826c83c316440ab81e0852b257c03c930d12be05a403c42918b22125c12583cf273109fe13f82950b92117425f84c9052e23c4035904f05210a5e22e84c9073212fc0ab814107e2414c3ba8703052e03641869077085a082422287710ba2412214bc4c9052a196c22e84bf00d612a4820829084ff0a54802827e852b04c414a904f08ba10c4116806b097e13742c984c907324e5c3d287ae852b01ac22e84bf09920a46216827f0a421494377805709c5083e1218c72841b18d434940d58816030c208408f817a03540b88119011e001404440d5817a000c5aa81bf041a083c06a428d87260fdc720815904cd0a261ca92cc84b33a2412c4057817a16b402b8f2106a204640da843a81fb16c4291801281c7320c597828880f703f403d80e28513450c6704283819228fa13fc07909b9051e0048147064d09ae1ae807484cf40f472f838701122e3c004419f8a96169c2a48281064e144c83640bb8cb2067c231900900ea0cd4225404b8b9e02ea021c5cf009500b6021802c81d303a40164009801200b204fc09f005909961dd802c828f051c01640b7816e00b2042c08500590986363802c81c7038c016425b8b9e096a120c5cf048109662e789ea824f049c016406380c600b2029c053005901ee03d802c80a301440164257865e00b2129d2e30059093e62b802c848f2884016423d9db200b211ac3c7005908c62e78ad8845f12f4016422d8b9e171210ac3c1005907f68a6802c83ef2e9c01641f18f6600b20f6cbcf0059079e78f802c83cb300c01641df86be00b20eec5cf15a9076e2e787ac83b3173c27941cf8e2200b20d7c1cf005906963a7802c83333d6401641918e5600b20c5d3af005905e695d802c82ef235c0164175a10200b20b9d2630059059e9bc802c82c74cec016415d8b9e1e620a9cedd0059053e9bf802c829b4c0c016414ba56600b20a4d2df005904fe2e7926481cf039c016413ba4f200b209cc5cf224504de2e78fe4826b173c80641338f6e00b2097cf4b005904b62e78e6e8257173c2ac41238a6600b208fc53d005904562e3802c8207170c01640fd8b4200b207cc59f005903ce2cd802c81e30f9c01640ef8b9e1542076c3e1005903ae2f7802c81c317b401640df8be200b206dc4b309a62cc4238845f012203840758b370266037c09980da81d7024459882c116a204b4563816300322d040578e87120d037e5a8908d0e4223da06dc0e10fa5035631e815f076200341ec40d186aa31048438322818f2fdc1d940b595822afa059c3cf0789029618c80a4815b0c4c0ec4037842200da052c0d9266d028e32187aa808711b4021408580121f9203fc14903cd014e042805280a300241f1404f840217da01bc025264500b600c802d060a00dc50b802d00a2013c24b813113f1013e016807f209e013a03fc0c500a200b44eb839912b601fc49e9033208a06fa01bc0ad00a200b431a80a313f2125c8a489e3006e02940ed90790f0e02a60aa81be814b413c01bc051005a02b405189f9006e3d5c4eb40a3805a02b431a81c9023e191c1c98037009e0bc201bc02d006e2e8203fc0371405014603f80a3225e48340168051062e034405286350169029601680a9142d0146906802d018e02cc08f863500a22e6405a8a172146100c05240c7805a2a3c27889f8816700b41fe82ed072e18f40cf84631d26153c15089250292146408d815f00ea0cf41c5848b065a0d2419d8293009e3e9c5648a7c80a3483401680b3142e18d402880c70fd21ae41ef804f05dd014633283fd0d1e00b4176863d033e118c2a78109037601440af8075009e3e9c19d832c81a3076c01684f1138d028e05189ed14ea02b6278802c814700b44f6830501a21f5c72a88ab0f7626ac400895d056602b203fc0a301b6292401689ed060a035418c80d10fae395403f87bb135501fe06c8a5f005a18d408f830501a21f743c78f150a32114c86b8a6d00fe02b206ac02d13da0c1452480d514e9036e524802d00e229d44f6830501ab03443eb8e2d117103460168f7d015b00dc53340a3814600b40e4811f015a031c3f486b901a20e4c02740d1805a18b41c9802d006e3072063c11f21260c4c09740ad805a09f40e480ad1486271c05d8317142e0c14063803714ae2aac1ac802d142e0c1454f8551174a3752063caab06ce388c1bf90e706ca0e0c32191db0102021420b8a9f0bf242340af8ba50299)) (q (ReplayFast.packedGroup 6 0xec035860d059625ba04cc0950003006c0004095812a0ec401d84e108c61a3c53f89250cae18f4748838b073e476c0af8519067a046c03182ed054202ec1648099052601bc2c18ac9019d025600d805300760a3405088cb088e25bc2ca80948143160c01d806b0c5e191c18980a1053a4942050c411170a0cda04fcf0f00db006c25740538036110c4ff8053018a16fc036806b00d2100c146893680db00ec22180630092150449b405380a6006c01d84430c6627fc270806b04be01b42c18c1d216a24da036c06b062e00ec27082cb02e5014e221803b00c64ca4024c3091c8e1f7c795827911ce06ca01dc04900a6018c2c8803b0c6a01b42c186950fae38b404f80a1126e029490c81b30c9a4c82052c0630b2218d434a87df0f461c1406288a705ba14640d692d68143012402980630b2218d401d806d0b061a543eb8e55091a02849a489228143014c04f804900c600ec03685b32432028428a89668143014c02480630b2218d401d806d0141027e024805300c6164431a803b00da160c34a87d71caa27d49a4867a80db015c0368049007627d45308a5c80db012402980630076164403689f5091a26c2036c0530cb20bb42a4854b013e30540e5801b000a000c03682810af604941de409f8cb20bb42a48063039601b423580da8077006c0298a830cb20bb401d89b9062e04240cf8c408077006c02989ff009200ec03140538036014c4ff829d1506190c024830500d618b404f89b9062e01344b78e47040e09c43eb81551caa419c532868f07ee124c0958bdc813f006c0298a83013e015c4b7409f8036014c4ff80490b324c22029c049013e1664035862d042e160c34a87d71c5a191c02993208143160c34a87d71caa4d2204fc09f00d6028402b89370b064d1c49140a1813e0814026c3170c86169c14080f51f6a02c40da804d065a05940108418813f27d4029c29d009201ac323862d060a1432000c3f701b60002024c511003601240298443088e16cc1f2904f066d014e00d840b08860a742238053090e01c60ab84ca80a7012400d840b08860a7422381f30a82160a024c01b088e0124243806300d6110c323829d00a6102c0ab839a80a7006c2218049090e111c18b814908b216e40388053028d01c6031806b0c8e160c398404980361a3c223806300d6110c1fb86430c8e0a74038840b013e0e941d1821b00920e6a04fc01b088e311c8ed40718c861a3c0798009062e027c0388589041608448ed92c100e901c600d811507ee1a3c26f823d0746074410d807517b901760ab876f1caa122430390668037006c0a6403d81f203aa00dc01b0031007e1cf81a08037006c00f827d0a81007e00d868d072602f42d6801f00060a3c0ae81bf0142151200fc0bd00ae0ed448b90f48037006c00f82550b05007e00d805d00e2007a012c20704120d5200fc03d0036089c23e84b30cba03ec2da83cf014a007c0698024814b18c4195844901a60bca01ec01b007a017690685e8807b164400d865d007a089c5858fbf0522092c31584510f624e9433b403d8c5a3efc585401b807a03940988071044e114c05282c1003630340a1401b858212cc02e80b502d605c418c908d217601f400d8bef02fa35a2052c05d014a160c0cd80d909a60c6c7e192f0814b02940388226814b0c64072805d1f5637cc0c2817b194e35b483b909a807b065c0cd8319014a41dc01e839f241e10bc0ae40e581ee03920a1c319028504c6098858281ef0c2407b413f827e00340f0819d236e0afc475419d841a07840a8813f001a2e0c5ae819d000a06e40db420d85da07820dcd23b09a106de06d805d0bb629ec17e413f81b60174258413785b206e206dc05d17e21a3c0068f0f098a11bc0f0815107ee11b409f806f026e036a09fc46d098a003410680db036e04fa106c0051d2a0b7a09bc04b026d0786006803280cf019c47541bb8492110a0c7ceb308e9026e2738475088606cc1e786510902026c4364181a296448433e41699c9a075c0ad8268829f16449a692050281032639681131e560fec20b40b782ae125c064818080a70bac18b820b029e02dc029888a82a7172c0b44027862e009a095c6650375043e0cd8032821703e41db40fb89ce042c1c040ef922e05fa070c00901c1035699089fe81a33be40d983130dae424c51d40cf866e102c3c28510818303e40a940b5a41a0fdc1e58e41016a0584871803c816b0f2c81e814d00ba150c102409985da0c9a040c31326f62f5c3f486072105018623f8458804b17240ab85b5073214fc5af844500c2081c01284890eea2a2c0b4851080c3096c1aa40258c0e180c0ab8024803f029432e8e5b00c2029412a810b02ae16d41cc801f018613a426b829d037e0d542c9802586060d1200fc157003e00940678c60803f16d41cc80810e9a0f1405983cb081606fc00f8b5f0889020675f8e430f122dcc0df822d01a10186052810b01822c0c570806123ba035404c843506fe00bc08c841680c32b8458180a523ba035418d843508820dfc1b08081070a3f34030856d031e02d206acae11606030408580a523ba197472d865d0d1a026401780fb0232043c083810d0ada03bc22584071c1e335468d88091c0502667ee80990632035401082de81ab0c6412a85b5007a04ac06180d5079e028c19186dd006104ae250840b09d2) (ReplayFast.packedGroup 6 0x12cc0218315062606ec31886470cd60c4417282e308e611a42d1837901261bfc9a787ed0fd63cac3cd8c3d05e60b4c033807d004e06ca03ec5b30d0a140421181a3038d010e0018043087e1fac3c787ed0f46164c32385b3033612cc03e863107ca11a423980c503760c5c5b8938f0622142496e81e904ee0de417282250c4235743be849b08fa032a03ec43f00cf000c3f68f2b0b660f9461e8fcf05e501561f2845a808710fc3f6870d2116191c26084e6804311745e4834e803b036404e809902ae04a2001c021003a02ec02a8197000608c40ee812d01220e1c70e8e0d1c020ccc02180190642019c62190bb02c22b72033c145015d010e11883871c02000c048807d01de38840f58197025a38340ee8e1d1b9e04f40218c4301ba1032021c16500850156019801d01760084170806724760f445c1401d80421a3c093815902b60154787806d0106245c1e58241051a2fe40e08b5f003200cc11380fd05c218c43238997003a149c10f867a8107076c21a843701720a7c0b882a10a3d01560938021046207740af842a8043002c04183cf011a0084093903d02c2006436683b3010e159c19e83cd01420354183808e8043023404180bb00062dec00c8021017a16b411c823302724042010c0030122174c00583cf010e387c15784b500aa00846e7830d01fa0ab4284408d8016020c1e78b95017640f400c80fd161616cc27383e50681021e4a684c9060e2762041c00b0106049c04680871729023681e8193032e000c90881610122006465186cd076630fc046870f0442368c33d8a311c2e07ac293938d047e060a043c06d0016150c21c8abd21762bfa041c0bb1c2900a605e8029010e020c875803503de00ac006c0bd023205c40b7810d020e318c16d800d21c900a605e81430052045c0a38171020a05b20a3c5ad017a065c001804116460d341dc41178326045a014c143005202f41da81bd000600d408bc11702e1050e1c980bd0286000c0b8816d00ae099c08d803515c206f20a1c5ad017a2c8c1c693cb076903a67f180e910b5006e00d8d168263006c1c4412b80360ae207fc01b01fd049e00d9364824b006c637411180362e2207ec01b0ab503ee00d881881ef006c90940f38036208a06dc01b1285036600d84f481ab006c4ee40d38036272a067c01b1435032e00d84b08177006c25640b78036107205ac01b080102ce00d83fe8163006c1f640ab80360faa050c01b077d027600d83ac8133006c1ba4095803624ba047c01b12a1021600d896280e3006c4ac406b803625fa030c01b104d016e00d8a0880a7006c4de4049803629aa01bc11500120c5c99c80c1031603c4076812703ea02742c3823c806318d402d8309006213c472387d71c5a3be40d98053006e217c9a6830d0b66391c3ef87a30b320122029ce470fae38b477c81b30fbe1e8c79583090b320c5c02985b30072053a029c21721ae052428c9087119e27ec4e94049809200e490c89de806f13c477c81b301f20212018c01b00b618d4005803113ba032c14e8271051628a2018c01b00b6391c3ef87a30b3218d4005805300c2032c14e827102aa4d9400d88b50fae395488d830d042e0acc5358351188200dc7fc90bb0061018600d805b1c8e1f743c787df1e560c242cc8635001601ac088936507ee2fc406b815b02b22824843851904a206cc030931704ba18f450d406b8036002c02d8e470fbe16643f086bb0fba1e3c79583090c6a01ac34587d90796045403180f901c2286c28c822f210e19245048149036501ae00d805b1c8e1f7c795806b1a66282400d835101ae12b46ff406b8036114472387d70ede1f743c787190fbe3cac18485990c6a0cf4035841702260adc0d681b1189501ae00d86071f4a27cc5f8801b062e0a6c7e8850f0366018406b8a0880c3006c15388e700c6286a02dc317209e00ec02d80610b222e8408a80371881018600d855b0b7a002c18286351eae24d406b8bf10cf6018449f89fb04be0fe2030c46302d1016e00d800b209e00ec02d8943174616f449a80610fbe1f5c3d18e2d13f63ec477c893f126606cc03185910071018631a82ee80b7006c005904f09e2016c5d080b701ae258a02dc01b053a002c278904f0076441c3ef87d700d61e8c03080bf00a6080c02d8263188a079c3ed897f13aa0f3c28d80fd0a3219ec91f898880d7006c00587df0fae1c0c3b78e5500c2120c10185650ad6258c05981f080c3006c005876f1caa120c17f828b12c5014e1378679001100ee00d893109e22542005c01b00c2014c4ff809500d6191c01d808f0b2a18cc038800b0a5213544e880d5073216f43f691470f52160c1018174812b01c4031408f80a6110a038c01b00a627fc221803b00e2014c221803b009224da038c08f059601aa030c00b13d2014e055801b00a6102c14e800b090e01c4223405380360c5c0058487088e00ec2708e290626160c140931102e601cc22c806105e9002e00d8053053a0a3404c80630b060fdc03580950142111c219833700164d1c20580b10fd63ec420840b1862e00ec31787430f1e097498b861324e21162050c01b051a014c2c1803b0b2a1efc05088cb056625ba050c03b0b2a0a34029809900c6160c3df87d71caa38b414e809500160c4c89540998132006c14680530142111c19b80a58b660f92050c01b051a))) (q (q (ReplayFast.packedGroup 6 0x27407e86db019240ea008c00100c5001605a87011caa1eea000c0290032000407e400381fa0062000c02900223f843f486b9000a000c00085e916110046009806880070044013800308c63d040014013800200442598030800300040028029069e16cc02a400180260002013c4b3013d004e0138013000600e401782370a3226d2017c039005e000c32b8011004e3f843f48e43096600142b0855f0b1e164c021803f0a8218ec33d4043869e0e04827843d09dd00fe33991030c1d00e60178011004e3f843f48e43000a0f2c1e78381207a0072017c011004e3f843f6870d0966001422d802f018a139c8458541065500be0178593209e0caa017c003000a116c01786610022009c273827b0a3219cc96b85ff068e06a403a402f8022009c7f087ed0f460bcc2c7802f0af24e5c273402f800a116c0018011004e172c273827b0a324ddc96c867303a609aa013c013061a0162000c011000612cc000401385da000a008c0030016066c008912f027e134c143810f00150016009800509ce0c4c00280131fc21fa40148e43003b4d241a04011803a002a002c011004e002c1e78399087a0314827802700160f3c1cc843d00220314002847d0176000c32b863d08c60fd436181d707621054051811b02320d2c1bf8181062e06ac0378c65005d0046002802700160f3c23e80bb073216cc001831305ee1d4c1e183530d8500161cc85b30052001471480ad01c900160098399004e002c1e7843d005203140088004804f11f400ec0030336025c0cd813f0196133a009c003002607240054013802641e43f486b9092e00fa009c01d004e004c09f82850061009e23e80cb0027007400186570025007627880c48027000c018819b00bd0046005800309ce0cac1cc8593013619540a940058b661fb40c784970835000e00e904f0022004c32385b3000a1a7c01380050006004400e8013269e1fac3c787ed0f46164411f819b04920c5c0e28ecf0621004e013801d002216cc00285910086005c11386010fbe1f5c3d18e2d269a004c0a0830d00721292021c011000a24fc18984770025009e31a8004803b001431a8029000a1644021801d04de004418a80130fda1e8c3f486b90c02089c88581c50b66146418a802680870044002804300261fa435c8601000a0c14062404386260312013c4031899007601380290039009e0088005062a203c009401d800a004418a80130fd21ae4300801d0fde1bc43f5878f0fda1e8c2c88003033612cc98492550ffa1fe433d81a70ae2024413980270a3214e49c7853b0a120b941bc866323fa010c5a482e103122bac08e8136808702fc8c09387030d009e18a809104e609d4323819b0966009c9c7853b0a120b94154837923fa18846a386cf0fb6461c03b91811859009e1398275096614ac26c810f26ea066c15e8e6b1a9a3f0c107401d80f200140148b1480273f84008c0050b22004400980cf2612034a009c0050022164400985190a4e3dd400e40138006001400880430026066c01385a50c863f3c1a8915f019604fc19f81010999009e07e80fb004e044456740278c5a18043eb8e550fbe3cac2c8804926120252009c62d01fa18043ef8f2b0b2244bc07d813f0482393400e8527221a004c19e83cb018d0076029930900b50046002800303360c5c022862d00224c441408073064e070c17082c31d9203d40d98305004d0046022800501fa18d430087df1e56007400880db187a016a008c003000a011418b863501fa18043ef8f2b0f461f5c72a801d002204fc3b787dd008e012400286350c021f5c72a8e4d02aa40ea023c78f00e219ec32580470a4e44342a6866d010a0cf41f782e1073e124c810833f211a16a2008c0fd062e16442598421225e012404780f300c216d4008803900d50126103829d187a419c02440458256033a00ec0031f9e0072013d0bb01c5007600183170b4a009c025801d0089012e09f819b05d20bac045810101961332022c5a905aa1f6c0ec401d862e00740848c40803b0b0409f90e4800b000c00280b7008a00747e780a10166009c0558a010482026200ed04f013a02c406c801d025244bc0aa80a101663c7411d80aa808b001405a80ff01620c3c014809d14221c24721911a800b00a400284dd014a12fa002c00500870e4c0014005800a0c4c21f87e91c861fb43cd80430006066c318829d008a0d3c897834106864df4194839f0096476c0aa8006808b0c4c21f87e91c861fac3c787ed0f4616cc83887c506aa080c2b083171e064c4c19440058006010c0cd832b00ce01f40028045012214ac296832b00fa0c5c0628631269e1fbc37887eb0f1e11cc2348647096609d426c801906161ccc310808305ca1902041c4692482062406184e6808b0cac0cd806700fa0c5c06280050c624d3c3f687a30e1a11a432384b30a76142417182e5008a020c2ab938e8107157c2e8843d09cd01162d98b710aba1584022407d8c624d3c3f687a30e1a11a432385b309664dd41378281018a01f45b8853b0a1215742b082e305ca01161bc824d20a2011203ec26f269e1fac3c787ed0f461c3423984690c8e16cc0cd84b30a5a01f42b085d90452358a03ed05109cd019e18685a3050201cc9888327038606cc31892aa8087000c259859300860c4c18a81bb269e1fb43f587a3038a4e3c3c782770006) (ReplayFast.packedGroup 5 0x30c6138003000200240488197019a063406880690fde325c3788321030e00642a38c80801b03142788094801700040038029032e0454066800b000a15f40b080f7003602ec4908ee71289001e0008193000e07f409d817f03f602f409940078002065c0c98009000a001c1e580f903be062c0d28519042a19ec5d08003000a18cc0c68011001603443f687e90fde3cac35c86bb09ca3df49e284c3067a114400f85e8800f000401e40058002018c0038005001a1174323801300d213bc84987e91c86116c00780a909b5004e000800d000e001422d8317002600840268176801b0004004800501f200341868069065a016406083db025d003600380bb002a000400480050d0a024400c800d183e1fb401484e7065616f41cc821904461ea200ac00502ae00640068df70fd200a47218227003a191c04083170049004e0008265048d001e0008063000200240038013001a1fb43f48f2b1c86446c25f801503664c5c06b82f2802b000488d810302960bcc84385190315004e000800500120c3499c80690002045400481270182062c91d80f10425001e008828d000a167400687e91c860004195829d000a16740938155000e3f1c10181f0801b00148498ed109910016000800500c602da002c0050166003404c83f101620a743448631002602ac957877301420e648294013800218c400280b30c96003404c83f101620a743448103035e004c0cc82610a32047c091835301b2135430486c90ec21e2c8569087001602740ca824f00f611c40b34013800a02cc32580b10c62003404c829d03aa204405a400d814200040028013016e00340558015073e476c0aa802304c2405c0bc40238162070c0ea80b501fe08242e0830f1ed2136a00ac005013d004e000865901d20e5c036807e801b000400280b301ae036499e87970f124c5c04e8253013d001600080b101420a74002912f08be066c04c84d3039e00b41e58257026a02d2002c3f50162004c2328461001a001432180d7089a310404c8ae115260fca002c01308ca1184006809d01fa04c406c8597000a02c400a8022800b02c410380a7017242ec1158041039a001200ac29d0cca146489082b503c618dc6c3830d022602ec092843902b60b8400a40238002119403180b7001202c40fb81df035e02ac28e82b51bc23624186843903f100360008057017a00d401581e51d120032009c0010026002401380fd011202ec01140278142004c04c8399004e00a404e40278002028c06c80f901620a7403180b7004e0cf420b811302361fec0f180ab0a32040c0d781df01c1009e1038d3300ba1e2a009c0b101ae393414680d902aa)) (q (ReplayFast.packedGroup 3 0x1400180070c5a00241968019061a424c3f5878f062214640c881751615001e000800300660b8400c8009065a03f4827806502c602ea001c001006e00040018217032e064c0048091000e00640c5800b042a058489086b68017000400480910006006410e8007032603e40c5812701d602ec0bf81fb1b29001e002800303fe000408185af0afa002400880050122000c2cc8217032e064c00380c3048a090c00586a9002e1fb40d989d90f364cc498e82350acd002e09080d4800f065c0668003195602ec0038c2702c203da003c001001202441108018800700040cb8011000a001c08a8103019a00a4005800d0076) (ReplayFast.packedGroup 2 0x800300a2000c000819b000a001c0a88166800f000c0008009000a080407381ed0336134c02780010172042a002c10f0007000c00880190052089a001c0030066000400280070c5a0024170800b0b7a2fac28c80df01da03c41ab400b8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28034 : (runProg 6 (evenMask 217) (s28034,get4 s28034 0) p28034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h47 h64 h78 h91 h93 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28034 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4146 u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1016 68),(R Z5572 u93 93),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2125 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4540 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1210 96),Z5841,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2316 u47 47),(R (R Z6991 u64 64) u128 128),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u1 Z398 1),Z4714,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1473,(R (R Z6100 u64 64) u128 128),Z1473,Z1473⟩,⟨Z2635,Z7260,Z2635,Z2635⟩,Z3527⟩,⟨⟨(R u15 Z717 15),Z5187,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1851 68),Z6366,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4184,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1090,(R Z5726 u103 103),Z1090,Z1090⟩,⟨Z2189,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 Z2941 121),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4618,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5860,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2430,(R Z7023 u110 110),Z2430,Z2430⟩,Z3211⟩,⟨⟨(R u15 Z506 15),Z5065,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 Z1638 96),(R (R Z6168 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2670,(R Z7304 u47 47),Z2670,Z2670⟩,Z3585⟩,⟨⟨(R u1 Z814 1),(R Z5264 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6430,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2783 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4240,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R Z5748 u103 103),Z1134,Z1134⟩,⟨Z2233,(R (R Z6877 u64 64) u128 128),Z2233,Z2233⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u15 Z290 15),Z4660,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u91 Z1374 91),Z5966,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7128 u94 94),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3352⟩,⟨⟨(R u68 Z577 68),(R Z5113 u93 93),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1736 u42 42),(R (R Z6230 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2700,(R (R (R Z7394 u64 64) u110 110) u128 128),Z2700,Z2700⟩,Z3639⟩,⟨⟨(R Z916 u90 90),Z5305,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1990,(R (R Z6492 u64 64) u128 128),Z1990,Z1990⟩,⟨(R u53 Z2822 53),(R Z7688 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4408 u93 93),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1174,Z5820,Z1174,Z1174⟩,⟨(R u106 Z2270 106),(R (R Z6931 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z351 4),Z4688,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1394,Z6030,Z1394,Z1394⟩,⟨Z2560,(R Z7192 u94 94),Z2560,Z2560⟩,Z3413⟩,⟨⟨(R u78 Z680 78),Z5170,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1814 u103 103),Z6306,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2725 53),Z7459,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3722⟩,⟨⟨(R u4 Z980 4),(R Z5554 u93 93),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z2068 102),(R (R Z6558 u47 47) u94 94),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2895,(R (R Z7766 u47 47) u94 94),Z2895,Z2895⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4158,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R Z5576 u93 93),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2166 106),Z6666,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2929 57),(R (R Z7827 u47 47) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4548 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1217 96),Z5845,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2321 u47 47),(R (R (R Z7000 u64 64) u94 94) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z427 65),Z4718,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u26 Z1518 26),Z6114,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2649,(R (R Z7264 u64 64) u128 128),Z2649,Z2649⟩,Z3538⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z5191,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u68 Z1859 68),Z6382,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),(R Z7529 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4188,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R Z5731 u103 103),Z1100,Z1100⟩,⟨(R Z2210 u47 47),(R Z6738 u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z249 u14 14),Z4632,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u26 Z1299 26),Z5864,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R (R Z7033 u64 64) u110 110) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z541 u79 79),Z5069,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6182,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2681,(R (R Z7331 u64 64) u128 128),Z2681,Z2681⟩,Z3591⟩,⟨⟨(R u65 Z845 65),Z5281,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1954 102),(R (R Z6448 u64 64) u128 128),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z7632 u64 64) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4252,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,Z5792,Z1146,Z1146⟩,⟨Z2238,(R (R Z6900 u64 64) u128 128),Z2238,Z2238⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z328 u79 79),Z4670,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1379 91),Z5982,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2489,(R (R Z7144 u64 64) u128 128),Z2489,Z2489⟩,Z3359⟩,⟨⟨(R u68 Z586 68),(R Z5143 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u106 Z1746 106),Z6246,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2706,(R (R Z7410 u64 64) u128 128),Z2706,Z2706⟩,Z3645⟩,⟨⟨(R Z941 u27 27),Z5310,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z2003 u47 47),Z6510,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2843 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4415 u93 93),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1179,Z5825,Z1179,Z1179⟩,⟨Z2276,Z6940,Z2276,Z2276⟩,Z3072⟩,⟨⟨(R u68 Z365 68),Z4694,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6046,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2585,Z7197,Z2585,Z2585⟩,Z3422⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5174,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1818,Z6322,Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z7474,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3729⟩,⟨⟨(R u4 Z987 4),(R Z5559 u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2073,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2073,Z2073⟩,⟨(R Z2906 u128 128),(R (R Z7781 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4168,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R Z5580 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2178 106),(R Z6678 u47 47),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2933 121),(R (R Z7836 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z181 1),Z4596,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 Z1223 96),Z5850,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2345 u110 110),(R Z7005 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3158⟩,⟨⟨Z436,Z4722,Z436,Z436⟩,⟨Z1568,(R Z6130 u94 94),Z1568,Z1568⟩,⟨Z2661,(R (R Z7282 u64 64) u128 128),Z2661,Z2661⟩,Z3547⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5227 u93 93),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1864 68),(R (R Z6398 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),(R (R Z7551 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3780⟩⟩,⟨⟨⟨Z35,Z4220,Z35,Z35⟩,⟨Z1115,(R Z5737 u103 103),Z1115,Z1115⟩,⟨Z2216,(R (R Z6805 u64 64) u128 128),Z2216,Z2216⟩,(R u57 (R u26 Z2950 26) 57)⟩,⟨⟨(R u78 Z262 78),Z4644,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u26 Z1305 26),Z5868,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z7081 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u4 Z555 4),(R (R Z5104 u93 93) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6198,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2691,(R (R Z7352 u64 64) u128 128),Z2691,Z2691⟩,Z3596⟩,⟨⟨(R u26 Z882 26),Z5292,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6466,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2807 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4393 u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1156,Z5803,Z1156,Z1156⟩,⟨Z2242,Z6908,Z2242,Z2242⟩,(R u57 Z3013 57)⟩,⟨⟨Z334,Z4674,Z334,Z334⟩,⟨(R u91 Z1386 91),Z6002,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R (R Z7169 u64 64) u110 110) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3376⟩,⟨⟨(R u68 Z592 68),(R Z5147 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6278 u110 110),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2713,(R (R Z7443 u64 64) u128 128),Z2713,Z2713⟩,Z3684⟩,⟨⟨(R u91 Z954 91),(R (R Z5535 u93 93) u103 103),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2039,Z6526,Z2039,Z2039⟩,⟨Z2875,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2875,Z2875⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4522 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1186,Z5832,Z1186,Z1186⟩,⟨(R u106 Z2281 106),Z6944,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3086⟩,⟨⟨(R u68 Z372 68),Z4702,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1438 96),(R Z6062 u94 94),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2607,(R (R Z7214 u64 64) u128 128),Z2607,Z2607⟩,Z3465⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z5178,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u4 Z1828 4),(R Z6338 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3735⟩,⟨⟨(R u68 Z1002 68),(R Z5564 u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2095 57),Z6594,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2910 u128 128),(R Z7787 u110 110),(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4174,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1078,(R Z5584 u93 93),Z1078,Z1078⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R (R Z6698 u64 64) u110 110) u128 128),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2937 121),(R (R Z7843 u47 47) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4608,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1231,Z5855,Z1231,Z1231⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R Z7015 u64 64) u128 128),(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4728,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6154 u110 110),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2666,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2666,Z2666⟩,Z3566⟩,⟨⟨(R u78 Z799 78),(R Z5231 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u53 Z1885 53),(R Z6410 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4236,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1126 u94 94),(R Z5743 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2222,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2222,Z2222⟩,(R u121 Z2973 121)⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z4652,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u91 Z1368 91),Z5872,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2469,(R (R Z7106 u64 64) u128 128),Z2469,Z2469⟩,Z3331⟩,⟨⟨(R u4 Z563 4),(R Z5109 u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1700 65),(R Z6218 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2696,Z7365,Z2696,Z2696⟩,Z3632⟩,⟨⟨(R Z911 u90 90),Z5297,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6486,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u53 Z2817 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4402 u93 93),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1162,Z5814,Z1162,Z1162⟩,⟨(R Z2264 u42 42),(R (R Z6916 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u4 Z341 4),Z4682,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1390 91),(R Z6018 u47 47),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7179,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3384⟩,⟨⟨(R u78 Z632 78),Z5164,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1782,(R (R Z6292 u64 64) u128 128),Z1782,Z1782⟩,⟨Z2717,Z7455,Z2717,Z2717⟩,Z3692⟩,⟨⟨Z970,(R (R Z5539 u93 93) u103 103),Z970,Z970⟩,⟨(R Z2053 u38 38),(R Z6546 u94 94),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2883 u64 64),(R (R (R Z7758 u64 64) u94 94) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4532 u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1203 u32 32),Z5837,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2287,(R (R Z6958 u64 64) u128 128),Z2287,Z2287⟩,(R Z3100 u128 128)⟩,⟨⟨(R u68 Z379 68),Z4708,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1469,(R Z6086 u110 110),Z1469,Z1469⟩,⟨Z2611,(R Z7248 u94 94),Z2611,Z2611⟩,Z3498⟩,⟨⟨(R u15 Z710 15),Z5182,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1836 4),Z6350,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z7501,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3741⟩,⟨⟨(R u68 Z1010 68),(R Z5568 u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6638 u110 110),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2917 57),(R (R Z7796 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4133 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4148 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R Z5573 u93 93),Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6654,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),(R (R Z7817 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4542 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1212,Z5842,Z1212,Z1212⟩,⟨(R Z2318 u47 47),(R Z6992 u94 94),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z415 65),Z4715,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u26 Z1505 26),Z6102,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2639,(R Z7261 u110 110),Z2639,Z2639⟩,Z3530⟩,⟨⟨(R u15 Z719 15),Z5188,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1853 68),Z6370,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),(R Z7522 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4185,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,(R Z5728 u103 103),Z1091,Z1091⟩,⟨Z2191,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2191,Z2191⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z219 65),Z4620,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5861,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2433,(R (R Z7026 u64 64) u128 128),Z2433,Z2433⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z517 u27 27),Z5066,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1640 96),Z6170,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2671,(R (R Z7306 u64 64) u128 128),Z2671,Z2671⟩,Z3586⟩,⟨⟨(R u1 Z825 1),(R Z5265 u103 103),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1914 117),(R Z6434 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2784 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3800⟩⟩,⟨⟨⟨Z88,Z4244,Z88,Z88⟩,⟨Z1135,(R Z5749 u103 103),Z1135,Z1135⟩,⟨Z2235,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2235,Z2235⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u15 Z301 15),Z4661,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u91 Z1375 91),Z5970,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7132 u94 94),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3353⟩,⟨⟨(R u68 Z580 68),(R Z5114 u93 93),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z6232 u64 64) u128 128),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2703,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2703,Z2703⟩,Z3641⟩,⟨⟨Z917,Z5307,Z917,Z917⟩,⟨(R Z1998 u47 47),(R Z6494 u94 94),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2833 117),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4412 u93 93),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1176,Z5821,Z1176,Z1176⟩,⟨(R u106 Z2271 106),Z6932,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u4 Z352 4),Z4690,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u26 Z1409 26),Z6034,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2576,Z7193,Z2576,Z2576⟩,Z3415⟩,⟨⟨(R u78 Z683 78),Z5171,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1815,(R Z6310 u94 94),Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3725⟩,⟨⟨(R u4 Z982 4),(R Z5555 u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z2070 102),(R (R Z6560 u47 47) u94 94),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2898,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),Z2898,Z2898⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4162,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R Z5577 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u106 Z2171 106),(R (R Z6670 u64 64) u128 128),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2930 121),(R (R (R Z7829 u64 64) u110 110) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z175,(R Z4550 u103 103),Z175,Z175⟩,⟨(R u96 Z1219 96),Z5847,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2336,Z7002,Z2336,Z2336⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z428 65),Z4719,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1524 u14 14) u32 32),Z6118,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2658,(R (R Z7271 u64 64) u128 128),Z2658,Z2658⟩,Z3539⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z5192,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u68 Z1860 68),(R Z6386 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4200 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,(R Z5734 u103 103),Z1101,Z1101⟩,⟨(R Z2212 u47 47),(R (R Z6763 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z2946⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4635,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u26 Z1300 26),Z5865,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2450 u79 79),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u4 Z548 4),Z5070,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6186,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2683,(R Z7340 u47 47),Z2683,Z2683⟩,Z3593⟩,⟨⟨Z859,Z5288,Z859,Z859⟩,⟨(R u102 Z1962 102),Z6450,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2788 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4380 u93 93) u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1152,Z5798,Z1152,Z1152⟩,⟨Z2239,Z6901,Z2239,Z2239⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4671,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u91 Z1381 91),Z5986,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2498,(R (R Z7151 u64 64) u128 128),Z2498,Z2498⟩,Z3372⟩,⟨⟨(R u68 Z587 68),(R Z5144 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z6254 u94 94),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2707,Z7421,Z2707,Z2707⟩,Z3680⟩,⟨⟨(R Z942 u27 27),Z5311,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2030,Z6514,Z2030,Z2030⟩,⟨(R u117 Z2845 117),(R (R Z7726 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4416 u93 93),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1180,Z5827,Z1180,Z1180⟩,⟨Z2278,Z6941,Z2278,Z2278⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z366 68),Z4697,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6050,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2601,(R Z7199 u47 47),Z2601,Z2601⟩,Z3424⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z5175,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u4 Z1822 4),Z6326,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3730⟩,⟨⟨(R u4 Z989 4),(R Z5561 u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2076,Z6574,Z2076,Z2076⟩,⟨(R Z2907 u128 128),Z7782,(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4169,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1065 117),(R Z5581 u93 93),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2182 106),Z6682,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2934 121),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z182 1),Z4598,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1224,Z5851,Z1224,Z1224⟩,⟨(R Z2346 u110 110),(R Z7006 u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3179 u64 64)⟩,⟨⟨Z440,Z4723,Z440,Z440⟩,⟨(R u15 Z1569 15),Z6134,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2662,(R (R Z7286 u64 64) u128 128),Z2662,Z2662⟩,Z3548⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5228 u93 93),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1865,(R (R Z6400 u64 64) u128 128),Z1865,Z1865⟩,⟨(R u53 Z2757 53),(R (R Z7560 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4228,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1123 u94 94),(R Z5739 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2219,(R (R Z6817 u64 64) u128 128),Z2219,Z2219⟩,(R u57 Z2951 57)⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4646,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u26 Z1310 26),Z5869,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2454,Z7083,Z2454,Z2454⟩,(R Z3260 u128 128)⟩,⟨⟨(R u4 Z557 4),(R Z5106 u93 93),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),Z6206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2693,(R Z7353 u94 94),Z2693,Z2693⟩,Z3601⟩,⟨⟨Z891,Z5294,Z891,Z891⟩,⟨(R (R u102 Z1972 102) u110 110),Z6470,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2808 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4396 u93 93),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1158,Z5811,Z1158,Z1158⟩,⟨Z2248,(R Z6913 u110 110),Z2248,Z2248⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z335 4),Z4676,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1387 91),Z6006,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R (R Z7171 u47 47) u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3378⟩,⟨⟨Z595,Z5159,Z595,Z595⟩,⟨Z1765,(R Z6284 u47 47),Z1765,Z1765⟩,⟨Z2714,(R Z7444 u94 94),Z2714,Z2714⟩,Z3686⟩,⟨⟨Z956,(R (R Z5536 u93 93) u103 103),Z956,Z956⟩,⟨Z2040,(R (R Z6530 u64 64) u128 128),Z2040,Z2040⟩,⟨Z2878,(R (R (R Z7747 u64 64) u94 94) u128 128),Z2878,Z2878⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4524 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1189,Z5833,Z1189,Z1189⟩,⟨(R u106 Z2282 106),(R (R Z6945 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3092⟩,⟨⟨(R u68 Z373 68),Z4704,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1439 96),Z6074,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2608,(R (R Z7226 u64 64) u128 128),Z2608,Z2608⟩,Z3470⟩,⟨⟨(R u15 Z706 15),Z5179,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1831 4),Z6342,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3737⟩,⟨⟨(R u68 Z1004 68),(R Z5565 u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2099 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2911 u128 128),(R (R Z7790 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4176,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1081,(R Z5585 u93 93),Z1081,Z1081⟩,⟨(R u106 Z2186 106),(R (R (R Z6700 u64 64) u110 110) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2938 121),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4612,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,Z5856,Z1235,Z1235⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z7019 u47 47),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,Z3183⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4730,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u96 Z1588 96),(R Z6158 u47 47),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2667,(R (R Z7292 u64 64) u128 128),Z2667,Z2667⟩,Z3568⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5232 u93 93),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u53 Z1887 53),Z6414,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2780 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4237,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1127 u94 94),(R Z5744 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,(R (R Z6855 u64 64) u128 128),Z2224,Z2224⟩,(R u121 Z2974 121)⟩,⟨⟨(R u102 Z270 102),Z4653,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u91 Z1370 91),Z5954,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2472,(R (R Z7117 u64 64) u128 128),Z2472,Z2472⟩,Z3337⟩,⟨⟨(R u4 Z564 4),(R Z5110 u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1706,(R Z6222 u47 47),Z1706,Z1706⟩,⟨Z2697,(R Z7367 u47 47),Z2697,Z2697⟩,Z3633⟩,⟨⟨Z913,Z5301,Z913,Z913⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z6489 u64 64) u128 128),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2818 53),(R (R (R Z7684 u64 64) u110 110) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4403 u93 93),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1163,Z5816,Z1163,Z1163⟩,⟨(R Z2266 u42 42),Z6917,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z345 4),Z4683,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1391 91),Z6022,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7183,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3385⟩,⟨⟨(R u78 Z634 78),Z5166,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1789,Z6294,Z1789,Z1789⟩,⟨Z2718,Z7456,Z2718,Z2718⟩,Z3696⟩,⟨⟨(R u4 Z973 4),(R (R Z5540 u93 93) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2055,(R Z6550 u94 94),Z2055,Z2055⟩,⟨(R Z2884 u64 64),(R (R Z7760 u47 47) u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4533 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1207 u32 32),Z5838,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2293,(R Z6967 u110 110),Z2293,Z2293⟩,(R Z3101 u128 128)⟩,⟨⟨Z387,Z4709,Z387,Z387⟩,⟨Z1470,(R Z6090 u47 47),Z1470,Z1470⟩,⟨Z2613,(R (R Z7254 u47 47) u94 94),Z2613,Z2613⟩,Z3501⟩,⟨⟨(R u15 Z711 15),Z5183,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1837 4),Z6354,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),(R Z7502 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3743⟩,⟨⟨(R u68 Z1012 68),(R Z5569 u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6642 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2918 57),(R (R Z7802 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4134 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4154,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),(R Z5574 u93 93),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2128 121),(R Z6658 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4544 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1213 96),Z5843,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2319 u47 47),(R (R Z6998 u47 47) u94 94),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z418 65),Z4716,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u26 Z1507 26),Z6106,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2645,(R Z7262 u47 47),Z2645,Z2645⟩,Z3531⟩,⟨⟨(R u15 Z722 15),Z5189,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1854 68),Z6374,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),(R (R Z7527 u94 94) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4186,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,(R Z5729 u103 103),Z1093,Z1093⟩,⟨Z2198,(R (R Z6710 u64 64) u128 128),Z2198,Z2198⟩,(R u121 Z2943 121)⟩,⟨⟨Z225,Z4624,Z225,Z225⟩,⟨(R u26 Z1289 26),Z5862,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2439,(R Z7027 u110 110),Z2439,Z2439⟩,(R Z3233 u64 64)⟩,⟨⟨(R u91 Z529 91),Z5067,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1649 96),Z6174,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2675,(R (R Z7319 u64 64) u128 128),Z2675,Z2675⟩,Z3587⟩,⟨⟨(R u65 Z840 65),(R Z5266 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1917 117),Z6442,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7626 u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4246,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1137,(R Z5750 u103 103),Z1137,Z1137⟩,⟨Z2236,(R (R Z6883 u64 64) u128 128),Z2236,Z2236⟩,Z2999⟩,⟨⟨Z304,Z4665,Z304,Z304⟩,⟨(R u91 Z1377 91),Z5974,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2485,(R (R Z7134 u47 47) u94 94),Z2485,Z2485⟩,Z3355⟩,⟨⟨(R u68 Z581 68),(R Z5140 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6234,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2704,(R (R Z7397 u64 64) u128 128),Z2704,Z2704⟩,Z3642⟩,⟨⟨Z930,Z5308,Z930,Z930⟩,⟨(R Z2001 u47 47),Z6498,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2834 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4413 u93 93),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1177,Z5822,Z1177,Z1177⟩,⟨(R u106 Z2272 106),(R Z6936 u94 94),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u4 Z353 4),Z4692,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u26 Z1410 26),Z6038,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2581,Z7195,Z2581,Z2581⟩,Z3417⟩,⟨⟨(R u78 Z689 78),Z5172,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1816 u103 103),Z6314,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2729 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3726⟩,⟨⟨(R u4 Z984 4),(R Z5556 u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z2071 102),(R Z6562 u94 94),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2901,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2901,Z2901⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4164,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R Z5578 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2176 106),(R (R Z6672 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2931 121),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4552 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1221,Z5848,Z1221,Z1221⟩,⟨(R Z2342 u110 110),Z7003,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z430 65),Z4720,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z6122,Z1553,Z1553⟩,⟨Z2659,(R Z7274 u110 110),Z2659,Z2659⟩,Z3540⟩,⟨⟨Z758,(R (R Z5224 u93 93) u103 103),Z758,Z758⟩,⟨(R u68 Z1862 68),(R Z6390 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,(R (R Z7538 u64 64) u128 128),Z2753,Z2753⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4210 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R Z5735 u103 103),Z1103,Z1103⟩,⟨(R Z2214 u47 47),Z6791,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z4638,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R u26 Z1301 26),Z5866,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z7036 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3257⟩,⟨⟨(R u4 Z551 4),Z5071,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6190,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2684,(R (R Z7342 u64 64) u128 128),Z2684,Z2684⟩,Z3594⟩,⟨⟨Z864,Z5289,Z864,Z864⟩,⟨(R u102 Z1963 102),(R Z6454 u94 94),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7649 u47 47) u94 94),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4388 u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1153,Z5799,Z1153,Z1153⟩,⟨Z2240,Z6902,Z2240,Z2240⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4672,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u91 Z1384 91),(R Z5990 u94 94),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2502 u110 110),(R (R Z7162 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3373⟩,⟨⟨(R u68 Z589 68),(R Z5145 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u102 Z1750 102),Z6266,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2709,(R (R Z7422 u64 64) u128 128),Z2709,Z2709⟩,Z3682⟩,⟨⟨(R u91 Z948 91),Z5312,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2035,(R Z6518 u110 110),Z2035,Z2035⟩,⟨(R u117 Z2847 117),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4420 u93 93),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1181,Z5828,Z1181,Z1181⟩,⟨(R u106 Z2279 106),(R Z6942 u110 110),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z367 68),Z4700,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6054,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2602,Z7200,Z2602,Z2602⟩,Z3425⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z5176,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u4 Z1825 4),Z6330,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3732⟩,⟨⟨(R u4 Z990 4),(R Z5562 u93 93),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2081 u103 103),Z6578,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2908,(R Z7783 u110 110),Z2908,Z2908⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4170,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u93 93),(R Z5582 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6686 u64 64) u128 128),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2935 121),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4600,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),Z5852,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2347,Z7007,Z2347,Z2347⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4724,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u15 Z1573 15),Z6142,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2663,(R (R Z7287 u47 47) u110 110),Z2663,Z2663⟩,Z3550⟩,⟨⟨(R u78 Z797 78),(R Z5229 u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1871,Z6402,Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4232,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1124 u94 94),(R Z5740 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2220,(R (R Z6828 u64 64) u128 128),Z2220,Z2220⟩,(R u57 (R u26 Z2953 26) 57)⟩,⟨⟨(R u102 Z264 102),Z4647,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u26 Z1311 26),Z5870,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2465,Z7086,Z2465,Z2465⟩,Z3263⟩,⟨⟨(R u4 Z560 4),(R Z5107 u93 93),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),Z6210,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2694,(R (R Z7359 u47 47) u94 94),Z2694,Z2694⟩,Z3613⟩,⟨⟨Z897,Z5295,Z897,Z897⟩,⟨(R u102 Z1973 102),Z6474,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2809 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4400 u93 93),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1160,Z5812,Z1160,Z1160⟩,⟨Z2249,(R Z6914 u47 47),Z2249,Z2249⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z339 4),Z4678,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1388 91),Z6010,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7172 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3380⟩,⟨⟨Z599,Z5161,Z599,Z599⟩,⟨Z1770,Z6286,Z1770,Z1770⟩,⟨Z2715,(R (R Z7450 u47 47) u94 94),Z2715,Z2715⟩,Z3690⟩,⟨⟨(R u91 Z961 91),(R (R Z5537 u93 93) u103 103),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2047,(R (R Z6532 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2880 u64 64),(R Z7752 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4526 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1192,Z5834,Z1192,Z1192⟩,⟨(R u106 Z2284 106),(R Z6949 u94 94),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3098⟩,⟨⟨(R u68 Z377 68),Z4705,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1450,Z6078,Z1450,Z1450⟩,⟨Z2609,(R (R Z7237 u64 64) u128 128),Z2609,Z2609⟩,Z3471⟩,⟨⟨(R u15 Z707 15),Z5180,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1833 4),(R (R Z6346 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),(R Z7491 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3738⟩,⟨⟨(R u68 Z1006 68),(R Z5566 u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6630,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2914 57),(R (R (R Z7793 u64 64) u110 110) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4180,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1087,(R Z5586 u93 93),Z1087,Z1087⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6702 u47 47),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2939 121),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4614,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5858,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2372 u14 14) u38 38),(R (R Z7021 u64 64) u128 128),(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z493,Z4732,Z493,Z493⟩,⟨(R u91 Z1597 91),Z6162,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2668,Z7298,Z2668,Z2668⟩,Z3570⟩,⟨⟨(R u96 Z803 96),(R Z5233 u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6422,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2781 117),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4238,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1128 u94 94),(R Z5745 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2228,(R (R Z6868 u64 64) u128 128),Z2228,Z2228⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z4656,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u91 Z1372 91),Z5958,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2475 u47 47) u64 64),Z7119,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3341⟩,⟨⟨(R u4 Z566 4),(R Z5111 u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1712,Z6226,Z1712,Z1712⟩,⟨Z2698,(R (R Z7369 u64 64) u128 128),Z2698,Z2698⟩,Z3635⟩,⟨⟨(R Z914 u90 90),Z5302,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1981,(R (R Z6490 u64 64) u128 128),Z1981,Z1981⟩,⟨(R u53 Z2820 53),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4404 u93 93),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1165,Z5817,Z1165,Z1165⟩,⟨(R Z2268 u42 42),Z6923,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z346 4),Z4684,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1392 91),(R (R Z6026 u64 64) u128 128),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7185 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3388⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5168,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1805,Z6298,Z1805,Z1805⟩,⟨(R u53 Z2721 53),(R Z7457 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩,⟨⟨(R u4 Z976 4),(R (R Z5541 u93 93) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2056 u38 38),(R (R Z6554 u94 94) u110 110),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z2885 u64 64),(R (R (R Z7762 u64 64) u94 94) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4534 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1208 u32 32),Z5839,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2295,(R (R Z6970 u64 64) u128 128),Z2295,Z2295⟩,Z3102⟩,⟨⟨(R u1 Z389 1),Z4711,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1471,Z6094,Z1471,Z1471⟩,⟨Z2623,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2623,Z2623⟩,Z3503⟩,⟨⟨(R u15 Z713 15),Z5185,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1838 4),Z6358,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3745⟩,⟨⟨(R u68 Z1013 68),(R Z5570 u93 93),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2121 121),Z6646,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),(R (R Z7811 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4135 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4156,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),(R Z5575 u93 93),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2164 106),(R Z6662 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2928 57),(R (R Z7826 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4546 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1216 96),Z5844,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2320,(R Z6999 u94 94),Z2320,Z2320⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z424 65),Z4717,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1509,Z6110,Z1509,Z1509⟩,⟨Z2646,Z7263,Z2646,Z2646⟩,Z3534⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5190,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u68 Z1857 68),Z6378,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),(R (R Z7528 u47 47) u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4187,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,(R Z5730 u103 103),Z1098,Z1098⟩,⟨Z2209,(R (R Z6730 u64 64) u128 128),Z2209,Z2209⟩,(R u121 Z2944 121)⟩,⟨⟨Z228,Z4629,Z228,Z228⟩,⟨(R u26 Z1290 26),Z5863,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2448 u103 103),(R (R Z7030 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u91 Z535 91),Z5068,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6178,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2677,(R Z7329 u47 47),Z2677,Z2677⟩,Z3589⟩,⟨⟨(R u65 Z843 65),(R Z5267 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1951 102),(R (R Z6446 u64 64) u128 128),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2786 117),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4248,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1141,(R Z5752 u103 103),Z1141,Z1141⟩,⟨Z2237,(R Z6897 u110 110),Z2237,Z2237⟩,(R u57 Z3000 57)⟩,⟨⟨Z310,Z4668,Z310,Z310⟩,⟨(R u91 Z1378 91),Z5978,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2487,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2487,Z2487⟩,Z3357⟩,⟨⟨(R u68 Z583 68),(R Z5142 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u102 Z1744 102),Z6238,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2705,Z7409,Z2705,Z2705⟩,Z3644⟩,⟨⟨(R Z938 u27 27),Z5309,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2002 u47 47),Z6506,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2836 117),(R (R Z7717 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4414 u93 93),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1178,Z5824,Z1178,Z1178⟩,⟨Z2274,Z6937,Z2274,Z2274⟩,Z3052⟩,⟨⟨(R u68 Z361 68),Z4693,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6042,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2582,Z7196,Z2582,Z2582⟩,Z3420⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5173,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1817 u103 103),Z6318,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2731 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3727⟩,⟨⟨(R u4 Z986 4),(R Z5557 u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 Z2072 102),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2904,Z7780,Z2904,Z2904⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4166,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1059 117),(R Z5579 u93 93),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2177 106),(R Z6674 u110 110),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2932 121),(R (R Z7832 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4592,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1222 96),Z5849,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2344 u110 110),Z7004,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z431 65),Z4721,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u15 Z1567 15),Z6126,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2660,(R (R Z7277 u64 64) u128 128),Z2660,Z2660⟩,Z3546⟩,⟨⟨(R u15 Z765 15),(R Z5226 u93 93),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1863 68),Z6394,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),(R (R Z7545 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4212 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z5736 u103 103),Z1114,Z1114⟩,⟨(R Z2215 u47 47),(R (R Z6792 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4639,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u26 Z1302 26),Z5867,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z7052 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z554 4),Z5072,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6194 u94 94),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2690,(R Z7350 u47 47),Z2690,Z2690⟩,Z3595⟩,⟨⟨(R u26 Z875 26),Z5290,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 Z1966 102),Z6458,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2806,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2806,Z2806⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4392 u93 93),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1155,Z5800,Z1155,Z1155⟩,⟨Z2241,(R Z6907 u94 94),Z2241,Z2241⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4673,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u91 Z1385 91),Z5994,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z7166 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3375⟩,⟨⟨(R u68 Z590 68),(R Z5146 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u106 Z1752 106),Z6270,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2710,(R (R Z7433 u64 64) u128 128),Z2710,Z2710⟩,Z3683⟩,⟨⟨(R u91 Z952 91),(R (R Z5534 u93 93) u103 103),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2038,(R Z6522 u47 47),Z2038,Z2038⟩,⟨Z2859,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2859,Z2859⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4520 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,Z5829,Z1182,Z1182⟩,⟨(R u106 Z2280 106),(R Z6943 u47 47),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z371 68),Z4701,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1429 91),Z6058,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2606,(R (R Z7201 u64 64) u128 128),Z2606,Z2606⟩,Z3462⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z5177,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u4 Z1827 4),(R Z6334 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R (R (R Z7485 u64 64) u110 110) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3733⟩,⟨⟨(R u68 Z999 68),(R Z5563 u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2083,Z6582,Z2083,Z2083⟩,⟨(R Z2909 u128 128),(R (R Z7786 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R Z5583 u93 93),Z1076,Z1076⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6688 u64 64) u128 128),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2936 121),(R (R Z7842 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4602,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),Z5853,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2351,(R (R Z7008 u64 64) u128 128),Z2351,Z2351⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z467 78),Z4726,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6146,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2665,(R (R (R Z7289 u64 64) u110 110) u128 128),Z2665,Z2665⟩,Z3563⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5230 u93 93),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u53 Z1883 53),Z6406,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2760 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4233,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1125,(R Z5741 u103 103),Z1125,Z1125⟩,⟨Z2221,(R (R Z6838 u64 64) u128 128),Z2221,Z2221⟩,(R u57 (R u26 Z2955 26) 57)⟩,⟨⟨(R u78 Z268 78),Z4650,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u26 Z1313 26),Z5871,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2467,(R (R Z7094 u64 64) u128 128),Z2467,Z2467⟩,Z3317⟩,⟨⟨(R u4 Z561 4),(R Z5108 u93 93),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1698 65),Z6214,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2695,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2695,Z2695⟩,Z3620⟩,⟨⟨Z903,Z5296,Z903,Z903⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6478 u110 110),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2810 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4401 u93 93),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1161,Z5813,Z1161,Z1161⟩,⟨Z2259,Z6915,Z2259,Z2259⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z340 4),Z4680,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1389 91),(R Z6014 u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7173,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3382⟩,⟨⟨(R u15 Z615 15),Z5163,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1771,(R (R Z6290 u64 64) u128 128),Z1771,Z1771⟩,⟨Z2716,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2716,Z2716⟩,Z3691⟩,⟨⟨Z966,(R (R Z5538 u93 93) u103 103),Z966,Z966⟩,⟨(R Z2052 u38 38),(R Z6542 u94 94),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2881 u64 64),(R (R (R Z7753 u64 64) u94 94) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4528 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1198,Z5835,Z1198,Z1198⟩,⟨Z2285,(R Z6955 u110 110),Z2285,Z2285⟩,(R Z3099 u128 128)⟩,⟨⟨(R u68 Z378 68),Z4706,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1453,Z6082,Z1453,Z1453⟩,⟨Z2610,(R (R Z7247 u64 64) u128 128),Z2610,Z2610⟩,Z3472⟩,⟨⟨(R u15 Z708 15),Z5181,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1834 4),(R (R Z6348 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3739⟩,⟨⟨(R u68 Z1008 68),(R Z5567 u93 93),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6634,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2916 57),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4182,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R Z5721 u103 103),Z1088,Z1088⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R (R Z6705 u47 47) u64 64) u128 128),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4616,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1253 57),Z5859,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2428,Z7022,Z2428,Z2428⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u15 Z500 15),(R Z5059 u93 93),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1637 96),(R (R Z6166 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2669,Z7302,Z2669,Z2669⟩,Z3583⟩,⟨⟨(R u96 Z804 96),(R Z5234 u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6426,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7604 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4239,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,(R Z5747 u103 103),Z1129,Z1129⟩,⟨Z2230,(R (R Z6873 u64 64) u128 128),Z2230,Z2230⟩,(R u121 Z2977 121)⟩,⟨⟨Z281,Z4659,Z281,Z281⟩,⟨(R u91 Z1373 91),Z5962,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7127 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3351⟩,⟨⟨(R u68 Z574 68),(R Z5112 u93 93),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z6229 u64 64) u128 128),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2699,(R (R Z7387 u64 64) u128 128),Z2699,Z2699⟩,Z3637⟩,⟨⟨(R Z915 u90 90),Z5303,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1984,(R (R Z6491 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u53 Z2821 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4406 u93 93),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1172,Z5819,Z1172,Z1172⟩,⟨(R u106 Z2269 106),(R Z6929 u47 47),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u4 Z347 4),Z4686,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1393 91),(R (R Z6028 u64 64) u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7187 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3412⟩,⟨⟨(R u78 Z679 78),Z5169,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1813 u103 103),Z6302,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2724 53),(R Z7458 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3721⟩,⟨⟨(R u4 Z978 4),(R Z5553 u93 93),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z2067 102),(R (R Z6557 u47 47) u94 94),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2892,(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),Z2892,Z2892⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4536 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1209,Z5840,Z1209,Z1209⟩,⟨Z2302,(R (R Z6981 u64 64) u128 128),Z2302,Z2302⟩,(R Z3103 u128 128)⟩,⟨⟨(R u1 Z392 1),Z4713,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1472,(R (R Z6098 u64 64) u128 128),Z1472,Z1472⟩,⟨Z2634,Z7259,Z2634,Z2634⟩,Z3505⟩,⟨⟨(R u15 Z716 15),Z5186,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1848 68),(R Z6362 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z7513,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3756⟩,⟨⟨(R u68 Z1015 68),(R Z5571 u93 93),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2123 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R (R Z7812 u47 47) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4136 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28034 ok28034)
