import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s37793 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3350935) (lf 8191210134026410508308) (lf 548869)) (node (lf 56628540203047) (lf 136348368306260) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 1026920777310175286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227497) (lf 1022431476971077688) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1646761) (lf 3539315) (lf 8560226081394077073430) (lf 1646761)) (node (lf 1466419) (lf 1135043453861691397) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 1117004865827668044) (lf 5704933395) (lf 5704933395)) (node (lf 7449927727) (lf 7231799293808627335180) (lf 7449927727) (lf 7449927727))) (node (node (lf 3556941843) (lf 100064484048942) (lf 7010591498306157215776) (lf 3556941843)) (node (lf 94300641405253634983526424) (lf 1080989262411497516) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123709622509721) (lf 9298240000213807661152) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147447) (lf 5534689832924518449166) (lf 8121147447) (lf 8121147447))) (node (node (lf 1279072873855795212) (lf 1116992772206690358) (lf 8191210149419573297200) (lf 1279072873855795212)) (node (lf 1017928977795809475) (lf 9150404814656219037748) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 106389051217826615441096736) (lf 1022401787874983958) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293449) (lf 7969930266636251168782) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3244369) (lf 5903651740395191353366) (lf 1335435)) (node (lf 3288670245) (lf 1117010364392734806) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027648652) (lf 9150611981338590085174) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136904835899561) (lf 1044959921273897028) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5167521805) (lf 3408255) (lf 7010501423015074758682) (lf 5167521805)) (node (lf 12550824083) (lf 963869282075574316) (lf 12550824083) (lf 12550824083)) (node (lf 102762089264516544363790356) (lf 9150621000632472748108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057660081) (lf 6051252709085342334988) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838921751) (lf 138546786975749) (lf 8191237162221244547104) (lf 5838921751)) (node (lf 9150418326558640242840) (lf 1026920777309929518) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122060556353690) (lf 1022405085738827788) (lf 122060556353690) (lf 122060556353690)) (node (lf 8121032761) (lf 7010438366023221690382) (lf 8121032761) (lf 8121032761))) (node (node (lf 4228079631) (lf 1035930177937129530) (lf 7969849224932702535736) (lf 4228079631)) (node (lf 1026932878448541828) (lf 8855355988668131672116) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013430876934635680) (lf 1022407285701640218) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3473693) (lf 6493947549655459119124) (lf 3473693) (lf 3473693)))) (node (node (node (lf 188423) (lf 3277145) (lf 7231844335302459260950) (lf 188423)) (node (lf 1400875) (lf 1117015860944044039) (lf 1400875) (lf 1400875)) (node (lf 130855843971214) (lf 1008908577555513402) (lf 130855843971214) (lf 130855843971214)) (node (lf 811051) (lf 1044959923018727518) (lf 811051) (lf 811051))) (node (node (lf 2214731789) (lf 98965106622508) (lf 7969849208440028119066) (lf 2214731789)) (node (lf 12148056213) (lf 1008908577555300396) (lf 12148056213) (lf 12148056213)) (node (lf 119311441748167) (lf 1035953265466703956) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007267) (lf 8191093036038052151308) (lf 2007267) (lf 2007267))) (node (node (lf 3825410069) (lf 1026919680013271092) (lf 6789194542823244169252) (lf 3825410069)) (node (lf 2072763) (lf 1080976068271767598) (lf 2072763) (lf 2072763)) (node (lf 16980353229) (lf 1022401787338113038) (lf 16980353229) (lf 16980353229)) (node (lf 1121530463204868280) (lf 8117261024846317568014) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15100813457) (lf 1008918475643289676) (lf 8117504245614475083838) (lf 15100813457)) (node (lf 4899528773) (lf 8486511179185817124916) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132901) (lf 1022431475360464928) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440941) (lf 7674566191972782178324) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598057) (lf 3178857) (lf 7674638250666331865110) (lf 598057)) (node (lf 11068532857727317475340) (lf 1080990361923141637) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101206729) (lf 9298167921729048674362) (lf 15101206729) (lf 15101206729)) (node (lf 7315693613) (lf 6493920523659648335884) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252850316) (lf 125351036813317) (lf 7010501426313609642016) (lf 7674638256168252850316)) (node (lf 100617327796375) (lf 125351037141036) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 9150611998930776129622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 7969849200743446724620) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269787) (lf 100061195714565) (lf 7010591501604692099110) (lf 1269787)) (node (lf 1564857) (lf 1135030259721961518) (lf 1564857) (lf 1564857)) (node (lf 53332690018385) (lf 1022408384810631188) (lf 53332690018385) (lf 53332690018385)) (node (lf 8389599345) (lf 8191102044336818536462) (lf 8389599345) (lf 8389599345))) (node (node (lf 55528894341157) (lf 117653516222469) (lf 8560289163674697580624) (lf 55528894341157)) (node (lf 15638012101) (lf 8264979114614571089974) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777063) (lf 1022424878693253158) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359031) (lf 7010555462912068419604) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 8191237155624174780436) (lf 286739)) (node (lf 100616656707747) (lf 138546787287047) (lf 100616656707747) (lf 100616656707747)) (node (lf 100344827939109294114897932) (lf 1135007169977679926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205353373736) (lf 1022424880303865918) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5033271307) (lf 3506553) (lf 8560289131788860375062) (lf 5033271307)) (node (lf 3557187603) (lf 98959536537644) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 8486466156383682871372) (lf 14430134419) (lf 14430134419)) (node (lf 1958119) (lf 5903651734897633214476) (lf 1958119) (lf 1958119))) (node (node (lf 46732801155093) (lf 5637521413) (lf 8191183119025716002848) (lf 46732801155093)) (node (lf 136901614297269) (lf 1117024657037197356) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930329) (lf 9298194966416557129828) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798679) (lf 7010429358823966933006) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813711) (lf 918836583665713157) (lf 8191237171017337569328) (lf 2214813711)) (node (lf 55530505150531) (lf 7896044232040197341236) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025179345) (lf 1022413882503069718) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244301) (lf 8560289127390813863950) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3391829) (lf 7010456384819777716246) (lf 1597603)) (node (lf 7046832169) (lf 1026943867054456837) (lf 7046832169) (lf 7046832169)) (node (lf 14966988999) (lf 9150666024534118629430) (lf 14966988999) (lf 14966988999)) (node (lf 9150666052579048063144) (lf 1022439174492110918) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 918813498284261508) (lf 3539327) (lf 8117315074638915878938) (lf 918813498284261508)) (node (lf 31339638464533) (lf 1080962874132037676) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400518164) (lf 9298276018015710412876) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8892402629997261095088) (lf 7010483400919983849484) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118209782161559) (lf 819754097288069172) (lf 8560181050895361425440) (lf 118209782161559)) (node (lf 1414164371814563866) (lf 918836583665713198) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1810525) (lf 1022413881831981068) (lf 1810525) (lf 1810525)) (node (lf 136905775456473) (lf 7969669057857863204878) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375530511) (lf 1080966174210916410) (lf 8191291218610912624696) (lf 6375530511)) (node (lf 56630687883331) (lf 1008905279020630068) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892579) (lf 1022424877887946778) (lf 1892579) (lf 1892579)) (node (lf 3490079) (lf 7674539170375017906196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1237127) (lf 3514795) (lf 8191075027137100775446) (lf 1237127)) (node (lf 3959808043) (lf 1135030260460388448) (lf 3959808043) (lf 3959808043)) (node (lf 1712209) (lf 1116994970223018042) (lf 1712209) (lf 1712209)) (node (lf 1941731) (lf 5903597691702104670220) (lf 1941731) (lf 1941731))) (node (node (lf 5436088337) (lf 102263507337260) (lf 8117450182627737239578) (lf 5436088337)) (node (lf 34638441930791) (lf 1116994970222805036) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 1080990361923141716) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 7010555458514021908492) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 1035926879402246196) (lf 8117396144929766834212) (lf 5973155865)) (node (lf 34638576148527) (lf 123151745450030) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338135) (lf 1022413881966198798) (lf 6510338135) (lf 6510338135)) (node (lf 16980549853) (lf 6493974567954688507918) (lf 16980549853) (lf 16980549853))) (node (node (lf 87650737709102135901454371) (lf 1026932871938015239) (lf 8191327250706466537534) (lf 87650737709102135901454371)) (node (lf 5436416069) (lf 8486529193584326639668) (lf 5436416069) (lf 5436416069)) (node (lf 134705543946405) (lf 1044959918857977888) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359023) (lf 8560009907512451268628) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253511) (lf 3391851) (lf 7674674279463350894614) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 1117019159478976517) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948497) (lf 9298185936127558189114) (lf 16174948497) (lf 16174948497)) (node (lf 16175177957) (lf 7305577262904345001996) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422740499) (lf 126450682658821) (lf 8191093047033168429088) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 138546787287084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 9298194958719975735382) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852433461) (lf 7969876222341210996748) (lf 7852433461) (lf 7852433461))) (node (node (lf 102264984453258) (lf 1008906378532012037) (lf 8560118003799113007142) (lf 102264984453258)) (node (lf 12819308705) (lf 1080990361923141678) (lf 12819308705) (lf 12819308705)) (node (lf 53332689952801) (lf 1022421578950361108) (lf 53332689952801) (lf 53332689952801)) (node (lf 1729450434685173856) (lf 7674638246268285353998) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 88255274414894044227608580) (lf 123151745449991) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5167996995) (lf 9150422830154240180278) (lf 5167996995) (lf 5167996995)) (node (lf 131407143297191) (lf 1044959919260631078) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522871) (lf 8191147083631627206676) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 8117504222524730900500) (lf 1204357)) (node (lf 8486322021408760414342) (lf 1026938371710943318) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306960662733) (lf 9150548930943806783542) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789404873) (lf 990896378270679102) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3391869) (lf 7010483408616565243930) (lf 10403045515)) (node (lf 12282405043) (lf 123151745138732) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369429) (lf 8412724216084984234060) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129454063665) (lf 6789095450437302304780) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810731505810817156) (lf 123154362794030) (lf 7674701306558673305632) (lf 810731505810817156)) (node (lf 136901614297257) (lf 918833285130780718) (lf 136901614297257) (lf 136901614297257)) (node (lf 1117012018962432152) (lf 9150666050922397696102) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130775) (lf 8117234003248553295886) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228128791) (lf 963872583764852794) (lf 7969930285327948841008) (lf 4228128791)) (node (lf 55531042054213) (lf 8855274923874838855732) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961569) (lf 1022425977131155478) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244303) (lf 6124994653782087483412) (lf 3244303) (lf 3244303)))) (node (node (node (lf 172037) (lf 3539285) (lf 8117261029244364079126) (lf 172037)) (node (lf 12416524455) (lf 1035951068523839584) (lf 12416524455) (lf 12416524455)) (node (lf 14966988943) (lf 7896125300132025040954) (lf 14966988943) (lf 14966988943)) (node (lf 9150666052578913616040) (lf 1022439175163199568) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3154255887) (lf 131950321729543) (lf 8191147086930162090010) (lf 3154255887)) (node (lf 11363716796102272647188) (lf 100061195714604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106488855) (lf 1080981565829988436) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 7969714092754625363980) (lf 958547) (lf 958547))) (node (node (lf 963870386017198214) (lf 918833288956182580) (lf 8560226086891635212320) (lf 963870386017198214)) (node (lf 12819325099) (lf 1026922976333217838) (lf 12819325099) (lf 12819325099)) (node (lf 6510321741) (lf 1022425976460066828) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238713) (lf 5903651735997144842254) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613844475918) (lf 1135009369000722437) (lf 8560280143281303289912) (lf 10551960982613844475918)) (node (lf 12027736550504384708614) (lf 1116991671688134708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731139018789) (lf 1044959918455324698) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 8559982885914686996500) (lf 3195173) (lf 3195173)))) (node (node (node (lf 139269) (lf 3457381) (lf 7010501420816051503126) (lf 139269)) (node (lf 12550758563) (lf 1080989263820882020) (lf 12550758563) (lf 12550758563)) (node (lf 12396716465226405969936) (lf 8486466146488078221370) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859755) (lf 7674485122781442850828) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 112159246352428) (lf 8560226083593100328986) (lf 11879456911)) (node (lf 34638307581975) (lf 1008918473160097836) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 1135039055815114836) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 8191147079233580695564) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 1116991672560844852) (lf 8117423166527531106340) (lf 14563877015)) (node (lf 4228341807) (lf 138546787287086) (lf 4228341807) (lf 4228341807)) (node (lf 15101321431) (lf 1022431474152505358) (lf 15101321431) (lf 15101321431)) (node (lf 778303) (lf 7674566188674247294990) (lf 778303) (lf 778303))) (node (node (lf 11476983971) (lf 1080976069681348684) (lf 8191345268403510935620) (lf 11476983971)) (node (lf 7047094345) (lf 8855473082258443518004) (lf 7047094345) (lf 7047094345)) (node (lf 9003056068993060733092) (lf 1022424878559035428) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260721) (lf 7231862348601457147924) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253509) (lf 3457393) (lf 7674701301061115166742) (lf 1253509)) (node (lf 1450033) (lf 1135033558861054054) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 9150666026733141884986) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906676941) (lf 8191020978444014092300) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 131948911886343) (lf 7010555469509138186272) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1117010363385823276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 8486529217773582450784) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549861) (lf 8117504218126684389388) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111373) (lf 1026920777309929477) (lf 8191210143922015158310) (lf 1812111373)) (node (lf 1450145) (lf 6863008549512073887796) (lf 1450145) (lf 1450145)) (node (lf 53332555800609) (lf 1022431474555158548) (lf 53332555800609) (lf 53332555800609)) (node (lf 3416479) (lf 7674674275065304383502) (lf 3416479) (lf 3416479))) (node (node (lf 810740302977712260) (lf 125353386082388) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388921925) (lf 8265060179407863906358) (lf 44535388921925) (lf 44535388921925)) (node (lf 8781695141208057757862) (lf 1022431476434206768) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277113) (lf 8117396136133673811988) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 8191327227616722354196) (lf 1204359)) (node (lf 2751782949) (lf 1080981565829988357) (lf 2751782949) (lf 2751782949)) (node (lf 130305886822541) (lf 8855446061760190873654) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803301) (lf 1022431477776384068) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3506557) (lf 7969714100451206758426) (lf 1155085)) (node (lf 12550856883) (lf 819754091852234796) (lf 12550856883) (lf 12550856883)) (node (lf 51133264076821) (lf 8486529206778466173004) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192074417) (lf 7969687071156861091852) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 98966248267908) (lf 131950321729582) (lf 8560145022098342395936) (lf 98966248267908)) (node (lf 136901614280873) (lf 1116991671687872558) (lf 136901614280873) (lf 136901614280873)) (node (lf 14967087259) (lf 1022395190134030348) (lf 14967087259) (lf 14967087259)) (node (lf 16577650871) (lf 5903633721598635327502) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375858209) (lf 1026922976333217797) (lf 8560280138883256778800) (lf 6375858209)) (node (lf 97926681115941660810297348) (lf 7896125296833490157620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8302034753247350751392) (lf 999881587292880918) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326231) (lf 8117243013746342936596) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1220741) (lf 3473751) (lf 6125039690877872898070) (lf 1220741)) (node (lf 15637749925) (lf 1080987063388209159) (lf 15637749925) (lf 15637749925)) (node (lf 16040648847) (lf 8855355991966666555450) (lf 16040648847) (lf 16040648847)) (node (lf 892971) (lf 1022439175700070488) (lf 892971) (lf 892971))) (node (node (lf 1140973581) (lf 9060073516) (lf 8191183115727181119514) (lf 1140973581)) (node (lf 12148170901) (lf 1135007169977434156) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215151174) (lf 1035951066443415636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811059) (lf 6125057699778824273932) (lf 811059) (lf 811059))) (node (node (lf 2214797335) (lf 1008905279020367877) (lf 8560280130087163756576) (lf 2214797335)) (node (lf 105015911211163) (lf 1135009369000722478) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369941) (lf 1022439170599796748) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933496) (lf 7010456380421731205134) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 270353) (lf 112159112200268) (lf 8117450202418946539582) (lf 270353)) (node (lf 15503777987) (lf 8855401024664405458996) (lf 15503777987) (lf 15503777987)) (node (lf 107598678058756990325784612) (lf 1022418281220735008) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162407) (lf 6789122476433113088020) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204817) (lf 3408231) (lf 7674593214670058078230) (lf 204817)) (node (lf 26941055082509) (lf 1117018060839911524) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432137) (lf 8412724206189379584058) (lf 14027432137) (lf 14027432137)) (node (lf 7584194637) (lf 5682263784414951669772) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 9060384812) (lf 8560280126788628873242) (lf 14026940557)) (node (lf 101717107957911) (lf 1117004865827602476) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 9150593984532266614870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 8191183108030599725068) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416458905) (lf 1135006071204577332) (lf 8560289139485441769508) (lf 12416458905)) (node (lf 516151) (lf 1135024762163740718) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 1044959917650018318) (lf 1843297) (lf 1843297)) (node (lf 1024097) (lf 8560009904213916385294) (lf 1024097) (lf 1024097))) (node (node (lf 1351717) (lf 1117004866834595916) (lf 8117540284307098763344) (lf 1351717)) (node (lf 14564270279) (lf 9298239976024551850036) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 1044959919126413348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 6789149498030877360148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384593) (lf 3391859) (lf 8560145016600784257046) (lf 1384593)) (node (lf 11216124826914660876304) (lf 1135039055815114757) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609772716176) (lf 1008918473160163404) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211047) (lf 6051207673089068548108) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 138547391594540) (lf 7969786161343779700768) (lf 12013756563)) (node (lf 66524279136297) (lf 1080987063388209196) (lf 66524279136297) (lf 66524279136297)) (node (lf 103972048137830297584074776) (lf 8855473106447699329120) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023543) (lf 8191327223218675843084) (lf 2023543) (lf 2023543))) (node (node (lf 6241394709) (lf 1080963975053443126) (lf 8560118009296671146032) (lf 6241394709)) (node (lf 4765294659) (lf 8264961099116549947444) (lf 4765294659) (lf 4765294659)) (node (lf 6510288977) (lf 1022438071625023508) (lf 6510288977) (lf 6510288977)) (node (lf 3178761) (lf 8117423154432903200782) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682362613892) (lf 131948912214021) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 51132727140421) (lf 9150503894947532996662) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243941) (lf 1044959919931719728) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440955) (lf 7305766418486741418004) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155659) (lf 3547567) (lf 8560145015501272629268) (lf 155659)) (node (lf 88858040197222780681601030) (lf 136348502523988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344237589254090412032012) (lf 1035927976699134006) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500738633) (lf 1022435875017654328) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7379454317793767374980) (lf 3252619) (lf 8117540252421261557782) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 1135043454465704056) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 1135019264605585484) (lf 5839151123) (lf 5839151123)) (node (lf 909359) (lf 7674521151578461880332) (lf 909359) (lf 909359))) (node (node (lf 5704425491) (lf 102258474074117) (lf 7674674284960909033504) (lf 5704425491)) (node (lf 11511308765289750265880) (lf 1117018059967332396) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043081) (lf 9298276029010826690656) (lf 136903762043081) (lf 136903762043081)) (node (lf 974951) (lf 5682263785514463297550) (lf 974951) (lf 974951))) (node (node (lf 1279072873453092876) (lf 1135007169977434117) (lf 8560145030894435418160) (lf 1279072873453092876)) (node (lf 1613893) (lf 9297978767246163886132) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 1022405086409916438) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326217) (lf 8560226076996030562318) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3260753) (lf 6125012669280108625942) (lf 1597579)) (node (lf 3825541157) (lf 1135024762163740677) (lf 3825541157) (lf 3825541157)) (node (lf 1062970472298815628) (lf 9298185933928534933558) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 136905372803273) (lf 1022431477910601798) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5167751181) (lf 3441023) (lf 8117306067439661121562) (lf 5167751181)) (node (lf 6863008549520194945170) (lf 1008905279020367916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632852) (lf 9298194953222417596492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 6125039685380314759180) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84023517546404981246148614) (lf 138547391594542) (lf 8560172043696106668064) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 1080963973643681838) (lf 1531963) (lf 1531963)) (node (lf 14899970202) (lf 1022407284762116108) (lf 14899970202) (lf 14899970202)) (node (lf 8120901689) (lf 7231799294908138962958) (lf 8120901689) (lf 8120901689))) (node (node (lf 6375563279) (lf 1080966172666970117) (lf 8117423177522647384120) (lf 6375563279)) (node (lf 1026932878649892996) (lf 9150503893848021368884) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 1022408385213284378) (lf 827491) (lf 827491)) (node (lf 3490077) (lf 6789095454835348815892) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3293529) (lf 7674566193072293806102) (lf 319495)) (node (lf 3154485291) (lf 1117015861950873696) (lf 3154485291) (lf 3154485291)) (node (lf 130856783577230) (lf 1026922976333430842) (lf 130856783577230) (lf 130856783577230)) (node (lf 614443) (lf 5460875833932270125068) (lf 614443) (lf 614443))) (node (node (lf 3288473613) (lf 100064484048940) (lf 8117423161029972967450) (lf 3288473613)) (node (lf 134702322458773) (lf 1026922976333217836) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 1080989262411497556) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 7010510422517748121612) (lf 2007251) (lf 2007251))) (node (node (lf 5972893717) (lf 1026919680147488820) (lf 7010555471708161441828) (lf 5972893717)) (node (lf 2072757) (lf 1117004865827602478) (lf 2072757) (lf 2072757)) (node (lf 139103322218701) (lf 1022405085873045518) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 8191048001141289992206) (lf 2072701) (lf 2072701))) (node (node (lf 123156108083344) (lf 1008918475777507404) (lf 8191291221909447508030) (lf 123156108083344)) (node (lf 5436416071) (lf 8855446060660679245876) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644037) (lf 1022435873407041568) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457325) (lf 7969714097152671875092) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014184452) (lf 3309929) (lf 8191147084731138834454) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 1080990363332509798) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948553) (lf 8486529196882861523002) (lf 16174948553) (lf 16174948553)) (node (lf 8389501005) (lf 6789068428839538032652) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 125353251864620) (lf 7674584212968361459744) (lf 1204243)) (node (lf 135802505322663) (lf 126450682986540) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 9298185951520720978006) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 8117423153333391573004) (lf 8389566517) (lf 8389566517))) (node (node (lf 483355) (lf 100064484294710) (lf 7674674288259443916838) (lf 483355)) (node (lf 1564849) (lf 1080989262411497518) (lf 1564849) (lf 1564849)) (node (lf 6510338137) (lf 792714904921833492) (lf 6510338137) (lf 6510338137)) (node (lf 8389599329) (lf 7010555459613533536270) (lf 8389599329) (lf 8389599329))) (node (node (lf 88253503491431971867082756) (lf 117656804573268) (lf 8191345279398627213400) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 8412553067204515938358) (lf 14564335817) (lf 14564335817)) (node (lf 135805324288199) (lf 1022425978204897318) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408183) (lf 7231916391796985692180) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 8560172037099036901396) (lf 548899)) (node (lf 127005875314855) (lf 138547525812308) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510062301381) (lf 8265105215404137693238) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404901) (lf 1022431477373730878) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9597722763) (lf 3187075) (lf 6125039693076896153626) (lf 9597722763)) (node (lf 3959873587) (lf 100059182383148) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 8855401037858544992332) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 6051225687487578062860) (lf 1974385) (lf 1974385))) (node (node (lf 5704687637) (lf 8926167086) (lf 8560118000500578123808) (lf 5704687637)) (node (lf 12416639145) (lf 1135039055815114796) (lf 12416639145) (lf 12416639145)) (node (lf 1117015867454570696) (lf 9150666049822886068324) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986798647) (lf 7231790287708884205582) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128795) (lf 918836587491065914) (lf 8560172052492199690288) (lf 4228128795)) (node (lf 55531042021443) (lf 8264979113515059462196) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179297) (lf 1022418280549646358) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326221) (lf 5682272796012252938260) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7231817313704694988822) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 1026943869269082208) (lf 7046897705) (lf 7046897705)) (node (lf 16040730823) (lf 9298239977124063477814) (lf 16040730823) (lf 16040730823)) (node (lf 8855486620552901755048) (lf 1044959921408114758) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112159649513604) (lf 3244417) (lf 7010555466210603302938) (lf 112159649513604)) (node (lf 11363716797751741530148) (lf 1116991671687872556) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1761367) (lf 1008923970718318676) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 7231844329804901122060) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 819738705199775878) (lf 837768490630152197) (lf 7969930276531855818784) (lf 819738705199775878)) (node (lf 1414162721943142426) (lf 102260219002926) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332555767885) (lf 1022418279878557708) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905775456441) (lf 8117243010447808053262) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375858199) (lf 1116994970222804997) (lf 8117540271112959230008) (lf 6375858199)) (node (lf 12027664485213765386246) (lf 1026919677798547508) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859779) (lf 1022431474957811738) (lf 1859779) (lf 1859779)) (node (lf 3522847) (lf 7969687075554907602964) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1368199) (lf 3375461) (lf 8560009908611962896406) (lf 1368199)) (node (lf 3154468875) (lf 1035953265466703877) (lf 3154468875) (lf 3154468875)) (node (lf 62128917192781) (lf 1135009369000935482) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941675) (lf 6124958620587021942796) (lf 1941675) (lf 1941675))) (node (node (lf 5436219409) (lf 112155286667269) (lf 8117459189826991996954) (lf 5436219409)) (node (lf 34638441930775) (lf 1135009369000722476) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415303) (lf 1117019159478976596) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 7231916387398939181068) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 1080962874132037637) (lf 7231979450987862016036) (lf 10268893333)) (node (lf 4228341815) (lf 125351037141038) (lf 4228341815) (lf 4228341815)) (node (lf 6510338135) (lf 1022418280012775438) (lf 6510338135) (lf 6510338135)) (node (lf 16980484317) (lf 6789122473134578204686) (lf 16980484317) (lf 16980484317))) (node (node (lf 11208532131) (lf 1035940071326973957) (lf 8191345265104976052286) (lf 11208532131)) (node (lf 5973286981) (lf 8855464075059188760628) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229124) (lf 1022408385884373028) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440943) (lf 6125057704176870785044) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384583) (lf 3457387) (lf 8117396137233185439766) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 1117019160351539302) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085556937) (lf 8855473085556978401338) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980517101) (lf 7674512144379207122956) (lf 16980517101) (lf 16980517101))) (node (node (lf 10134659219) (lf 126452763508780) (lf 6789149504627947126816) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1008923970718318636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 9150666042126304673878) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980582645) (lf 8117450174931155845132) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214813717) (lf 1008906381015384118) (lf 7231979452087373643814) (lf 2214813717)) (node (lf 12819243169) (lf 1117024657037197358) (lf 12819243169) (lf 12819243169)) (node (lf 6510338081) (lf 1022424877485293588) (lf 6510338081) (lf 6510338081)) (node (lf 3162371) (lf 8191147080333092323342) (lf 3162371) (lf 3162371))) (node (node (lf 125905424130211) (lf 123154362794068) (lf 125905424130211) (lf 125905424130211)) (node (lf 5167996939) (lf 9297996782744185028662) (lf 5167996939) (lf 5167996939)) (node (lf 135805189808295) (lf 1022418282294476848) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178809) (lf 8560081965106489327636) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 8191291198819703324692) (lf 1335429)) (node (lf 1035927981128999046) (lf 1026938371845161046) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121510062301325) (lf 9298122883533751631926) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404841) (lf 1022439173955239998) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3416479) (lf 7231844337501482516506) (lf 11476787339)) (node (lf 12550840499) (lf 125351036829740) (lf 12550840499) (lf 12550840499)) (node (lf 51132995625029) (lf 8855446073854818779212) (lf 51132995625029) (lf 51132995625029)) (node (lf 7583965233) (lf 7010456379322219577356) (lf 7583965233) (lf 7583965233))) (node (node (lf 83572884127876) (lf 125353251864622) (lf 7969849211738563002400) (lf 83572884127876)) (node (lf 12416622761) (lf 1008905279020367918) (lf 12416622761) (lf 12416622761)) (node (lf 9150593986187843141784) (lf 9298240003512342544486) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130743) (lf 8191020979543525720078) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375612439) (lf 1008908577555300357) (lf 8117504237917893689392) (lf 6375612439)) (node (lf 55531042086981) (lf 9150422829054728552500) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 1022431474689376278) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195157) (lf 6789077440436839301140) (lf 3195157) (lf 3195157)))) (node (node (node (lf 303109) (lf 3359063) (lf 8191048005539336503318) (lf 303109)) (node (lf 15637749927) (lf 1035951068658057312) (lf 15637749927) (lf 15637749927)) (node (lf 16040730767) (lf 8265060181606887161914) (lf 16040730767) (lf 16040730767)) (node (lf 909421) (lf 1044959922079203408) (lf 909421) (lf 909421))) (node (node (lf 9961448974183116652550) (lf 138547525812229) (lf 8560081968405024210970) (lf 9961448974183116652550)) (node (lf 11363716797751741415444) (lf 1008906378532012076) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 52232641470535) (lf 1117010363385823316) (lf 52232641470535) (lf 52232641470535)) (node (lf 958515) (lf 8117288045344570212364) (lf 958515) (lf 958515))) (node (node (lf 963870385950048390) (lf 918833289090400308) (lf 8117540257918819696672) (lf 963870385950048390)) (node (lf 12819325083) (lf 1035930175722176558) (lf 12819325083) (lf 12819325083)) (node (lf 8389402717) (lf 1022431474018287628) (lf 8389402717) (lf 8389402717)) (node (lf 136905641107641) (lf 6125012664882062114830) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551960982613441822734) (lf 1135009369605242938) (lf 8560289150480558047288) (lf 10551960982613441822734)) (node (lf 14430052551) (lf 1135006070466052148) (lf 14430052551) (lf 14430052551)) (node (lf 107598678076773038304280644) (lf 1022407286104293408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 6051252713483388846100) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204805) (lf 3506533) (lf 8191093041535610290198) (lf 204805)) (node (lf 12550758539) (lf 1080989262411497479) (lf 12550758539) (lf 12550758539)) (node (lf 12396716473473078755344) (lf 8855401027962940342330) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 130857723248810) (lf 8117206980551277395980) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14026940559) (lf 5637505029) (lf 8117540254620284813338) (lf 14026940559)) (node (lf 93696104730989123407855654) (lf 1026932871938015276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1135043453861691476) (lf 118211661586583) (lf 118211661586583)) (node (lf 1108019663920054450) (lf 8560081960708442816524) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805780629) (lf 1116991672695062580) (lf 8191210142822503530532) (lf 10805780629)) (node (lf 516155) (lf 1008923970718318638) (lf 516155) (lf 516155)) (node (lf 1843423) (lf 1022435872199081998) (lf 1843423) (lf 1843423)) (node (lf 1720439936224313406) (lf 7969714093854136991758) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12013854883) (lf 1080976068271767559) (lf 8560280149878373056580) (lf 12013854883)) (node (lf 7047159881) (lf 9150620987438333214772) (lf 7047159881) (lf 7047159881)) (node (lf 9003074083391570215076) (lf 1022425978070679588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 7969732111551181389844) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3482023) (lf 7969849206241004863510) (lf 1384581)) (node (lf 62125695688749) (lf 1135033558995271782) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579089) (lf 9298239979323086733370) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980484301) (lf 8559955859918876213260) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 136347495268357) (lf 7231916398394055458848) (lf 10403111059)) (node (lf 1515577) (lf 1135024762163740716) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584173128) (lf 8855464099248444571744) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16980549813) (lf 8191291194421656813580) (lf 16980549813) (lf 16980549813))) (node (node (lf 6241345557) (lf 1026920779524898870) (lf 8560145025396877279270) (lf 6241345557)) (node (lf 12416589985) (lf 7527091336166825705524) (lf 12416589985) (lf 12416589985)) (node (lf 6510321745) (lf 972858890016981012) (lf 6510321745) (lf 6510321745)) (node (lf 3449251) (lf 8191183109130111352846) (lf 3449251) (lf 3449251))) (node (node (lf 1026913085091496068) (lf 126450682986501) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132458688581) (lf 8412634131997808754742) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076843046387410583718) (lf 1022435874480783408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309881) (lf 8191183112428646236180) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 8191345242015231868948) (lf 1335431)) (node (lf 3288670247) (lf 1080981565829988359) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629901) (lf 9150593966940080570422) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388489) (lf 1022435875822960708) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3020005387) (lf 3539325) (lf 8117288053041151606810) (lf 3020005387)) (node (lf 12282388643) (lf 837768490630152236) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 8855464088253328293964) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507191877809) (lf 8117261023746805940236) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 131948911902727) (lf 7305793446681575456800) (lf 1237015)) (node (lf 136901614280857) (lf 837769590141796398) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832787611) (lf 1022398488668962828) (lf 14832787611) (lf 14832787611)) (node (lf 2039929) (lf 6051207674188580175886) (lf 2039929) (lf 2039929))) (node (node (lf 1812127759) (lf 1026922978548154426) (lf 8560289146082511536176) (lf 1812127759)) (node (lf 918844288368394372) (lf 8265060178308352278580) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764448) (lf 1022439171270885398) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375389) (lf 8191029990041315360788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1351813) (lf 3490135) (lf 6493974572352735019030) (lf 1351813)) (node (lf 12416589993) (lf 1080987064931844192) (lf 12416589993) (lf 12416589993)) (node (lf 16040845455) (lf 9150503897146556252218) (lf 16040845455) (lf 16040845455)) (node (lf 909411) (lf 1044959922616074328) (lf 909411) (lf 909411))) (node (node (lf 2214731791) (lf 98959536521221) (lf 7231979445490303877146) (lf 2214731791)) (node (lf 12416622741) (lf 918836583665713196) (lf 12416622741) (lf 12416622741)) (node (lf 103367511432038939215151126) (lf 1080987063388209236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 679987) (lf 6493992581253686394892) (lf 679987) (lf 679987))) (node (node (lf 3825410071) (lf 1008905281503756340) (lf 8560289137286418513952) (lf 3825410071)) (node (lf 102816351084699) (lf 112155823800366) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369933) (lf 1044959917515800588) (lf 8389369933) (lf 8389369933)) (node (lf 1121531563521802424) (lf 7231817309306648477710) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 794657) (lf 963882479369502796) (lf 8191237178713918963774) (lf 794657)) (node (lf 15503909063) (lf 9150548929844295155764) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076771388835266596) (lf 1022421579755667488) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211559) (lf 7010483405318030360596) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335889) (lf 3424615) (lf 8117315072439892623382) (lf 335889)) (node (lf 59926403915789) (lf 1135032458745249797) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206733) (lf 8486511182484352008250) (lf 15101206733) (lf 15101206733)) (node (lf 7584194605) (lf 5903624713299868942348) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879587985) (lf 117656670355500) (lf 8560289133987883630618) (lf 11879587985)) (node (lf 101717107859607) (lf 1135019264605519916) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 9298167937122211463254) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131093) (lf 7231979437793722482700) (lf 8121131093) (lf 8121131093))) (node (node (lf 14563942553) (lf 837769595174993974) (lf 6789194543922755797030) (lf 14563942553)) (node (lf 516143) (lf 1026943867054456878) (lf 516143) (lf 516143)) (node (lf 53332690051153) (lf 1022401787740766228) (lf 53332690051153) (lf 53332690051153)) (node (lf 991345) (lf 6125057700878335901710) (lf 991345) (lf 991345))) (node (node (lf 29140078338083) (lf 1135019264605519877) (lf 8191327260602071187536) (lf 29140078338083)) (node (lf 15638012103) (lf 9298276004821570879540) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 1022413883576811558) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 7010510426915794632724) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646737) (lf 3424627) (lf 8191237156723686408214) (lf 1646737)) (node (lf 16174686377) (lf 1135039056419192944) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 1026932871938080844) (lf 1728595) (lf 1728595)) (node (lf 925807) (lf 6124994649384040972300) (lf 925807) (lf 925807))) (node (node (lf 14161240211) (lf 138547525812268) (lf 8117360113933724549152) (lf 14161240211)) (node (lf 66524279136281) (lf 1117015860944044076) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048137830297449857048) (lf 9150621011627589025888) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 991351) (lf 8191345237617185357836) (lf 991351) (lf 991351))) (node (node (lf 6241394701) (lf 1080963973643681799) (lf 7674701315354766327856) (lf 6241394701)) (node (lf 13356277955) (lf 8412535051706494795828) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 999880487781253140) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 8191210130727875624974) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 131950321729620) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 9298077847537477845046) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 855785090914435128) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473723) (lf 7674701299961603538964) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286731) (lf 3195205) (lf 7305793440084505690132) (lf 286731)) (node (lf 88859811084653856798556166) (lf 138546787287045) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947084) (lf 1080963973643927606) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500738601) (lf 1022438074040942648) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1006739467) (lf 3408249) (lf 8191327228716233981974) (lf 1006739467)) (node (lf 3959857203) (lf 1135043453861691399) (lf 3959857203) (lf 3959857203)) (node (lf 1761491) (lf 8265105227498765598796) (lf 1761491) (lf 1761491)) (node (lf 16175194343) (lf 8117243009348296425484) (lf 16175194343) (lf 16175194343))) (node (node (lf 3556974613) (lf 102263507337262) (lf 7969822190140798730272) (lf 3556974613)) (node (lf 11511308765289616048152) (lf 1135032458745249836) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 8855473108646722584676) (lf 136903762043033) (lf 136903762043033)) (node (lf 974935) (lf 5903624714399380570126) (lf 974935) (lf 974935))) (node (node (lf 1279072873855746060) (lf 1135007170581987382) (lf 7305793455477668479024) (lf 1279072873855746060)) (node (lf 42336097181763) (lf 7527109350565335220276) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025212113) (lf 1022407285433204758) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178765) (lf 8191327224318187470862) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3342673) (lf 6493947550754970746902) (lf 1335443)) (node (lf 7046766629) (lf 1135024762768031830) (lf 7046766629) (lf 7046766629)) (node (lf 1062970472097415308) (lf 8855473083357955145782) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136905372803241) (lf 1022435875957178438) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 6789149501329412243482) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 1026919677798285356) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 9150666036628746534988) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1085498367919587536) (lf 6493974566855176880140) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100615582834835) (lf 138547525812270) (lf 8117459193125526880288) (lf 100615582834835)) (node (lf 1414164371814629418) (lf 1116992771199516718) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14765670554) (lf 1022408384273760268) (lf 14765670554) (lf 14765670554)) (node (lf 66527500640313) (lf 7305586271203111387150) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375858203) (lf 1080966174076698682) (lf 8191210153817619808312) (lf 6375858203)) (node (lf 1630279) (lf 9298077846437966217268) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 1022413882771505178) (lf 843875) (lf 843875)) (node (lf 3522845) (lf 7010456383720266088468) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3318163) (lf 7969714098252183502870) (lf 581639)) (node (lf 3959791659) (lf 1135030259721961477) (lf 3959791659) (lf 3959791659)) (node (lf 1071978771065127054) (lf 1035930175722389562) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13355938164704931299370) (lf 5534662810227242549260) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 5435957261) (lf 100064618266668) (lf 8191210137324945391642) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1035930175722176556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1117018059967332436) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007219) (lf 7231871351402665394188) (lf 2007219) (lf 2007219))) (node (node (lf 3825475609) (lf 1035926877187244037) (lf 8117360116132747804708) (lf 3825475609)) (node (lf 16912957620) (lf 1135019264605519918) (lf 16912957620) (lf 16912957620)) (node (lf 138553499295948) (lf 1022407284896333838) (lf 138553499295948) (lf 138553499295948)) (node (lf 8389566557) (lf 8559982882616152113166) (lf 8389566557) (lf 8389566557))) (node (node (lf 1335331) (lf 1026932871938015237) (lf 8560226103384309628990) (lf 1335331)) (node (lf 5973286983) (lf 9150593965840568942644) (lf 5973286983) (lf 5973286983)) (node (lf 134705812644005) (lf 1022438072430329888) (lf 134705812644005) (lf 134705812644005)) (node (lf 3506477) (lf 8117288049742616723476) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1106053) (lf 3342697) (lf 8560081966206000955414) (lf 1106053)) (node (lf 26941189316623) (lf 1080990361923141639) (lf 26941189316623) (lf 26941189316623)) (node (lf 16175079633) (lf 8855464078357723643962) (lf 16175079633) (lf 16175079633)) (node (lf 8389500973) (lf 7010429357724455305228) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 125351036813319) (lf 7969732118148251156512) (lf 1543675923)) (node (lf 135802505322647) (lf 131948912214060) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 8855473100950141190230) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564565) (lf 8191210129628363997196) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627475) (lf 100064618512438) (lf 7969822193439333613606) (lf 12550627475)) (node (lf 1564833) (lf 1117018059967332398) (lf 1564833) (lf 1564833)) (node (lf 53332690018337) (lf 1022413882368851988) (lf 53332690018337) (lf 53332690018337)) (node (lf 8389533793) (lf 7231916388498450808846) (lf 8389533793) (lf 8389533793))) (node (node (lf 88255274378863047984037892) (lf 123151745449989) (lf 8560289168072744091736) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 8486340043499488362550) (lf 15638077641) (lf 15638077641)) (node (lf 135805324288167) (lf 1022435873809694758) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424567) (lf 7674638249566820237332) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 8117459186528457113620) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 1008923973335646294) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 130306155323589) (lf 8486466144289054965814) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835916005) (lf 972881979761164350) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403029131) (lf 3219847) (lf 6493974574551758274586) (lf 10403029131)) (node (lf 3959840803) (lf 102258474074156) (lf 3959840803) (lf 3959840803)) (node (lf 1728659) (lf 9150548943038434689100) (lf 1728659) (lf 1728659)) (node (lf 7584161873) (lf 6125012663782550487052) (lf 7584161873) (lf 7584161873))) (node (node (lf 83418980840614172431630340) (lf 117656670355502) (lf 7231979448788838760480) (lf 83418980840614172431630340)) (node (lf 12416639129) (lf 1135043453861691436) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905540248) (lf 9298240002412830916708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 7674512145478718750734) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612443) (lf 102260219002885) (lf 8191246178216592326704) (lf 6375612443)) (node (lf 46734412161093) (lf 8412553066105004310580) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025113761) (lf 1022421579084578838) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162383) (lf 5903633724897170210836) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3473749) (lf 7674539171474529533974) (lf 1089541)) (node (lf 11342766245) (lf 1026943869403299936) (lf 11342766245) (lf 11342766245)) (node (lf 14027382927) (lf 9298276005921082507318) (lf 14027382927) (lf 14027382927)) (node (lf 9150634525732254580904) (lf 1022435876628267088) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112159850864772) (lf 3277185) (lf 7674638252865355120666) (lf 112159850864772)) (node (lf 11363716797751741530132) (lf 837769590141796396) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232775721031) (lf 1026938369496236116) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367650955440) (lf 7305631306099873546252) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 963853893275631750) (lf 837768495663366196) (lf 8117504229121800667168) (lf 963853893275631750)) (node (lf 11584834533905444192282) (lf 963872580610506798) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 68725987057749) (lf 1022421578413490188) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775325369) (lf 8191029986742780477454) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375858191) (lf 1116994971095728186) (lf 8191327247407931654200) (lf 6375858191)) (node (lf 12027736542807803314182) (lf 1035926877187506228) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859747) (lf 1022435873004388378) (lf 1859747) (lf 1859747)) (node (lf 3522851) (lf 8117261028144852451348) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1630343) (lf 3391845) (lf 6125057705276382412822) (lf 1630343)) (node (lf 3959775267) (lf 1035953267547095140) (lf 3959775267) (lf 3959775267)) (node (lf 12396716473473078755400) (lf 8265105217603160948794) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1958115) (lf 6493893502061884063756) (lf 1958115) (lf 1958115))) (node (node (lf 9731956877) (lf 112159112134700) (lf 8117504225823265783834) (lf 9731956877)) (node (lf 31339772698647) (lf 112155823800364) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1135033558256894036) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 7674638245168773726220) (lf 1859795) (lf 1859795))) (node (node (lf 10805780631) (lf 1080962875541815348) (lf 7674701308757696561188) (lf 10805780631)) (node (lf 4228341815) (lf 131948912214062) (lf 4228341815) (lf 4228341815)) (node (lf 794719) (lf 1022424877082640398) (lf 794719) (lf 794719)) (node (lf 139104597410012) (lf 7010483402019495477262) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 11476967587) (lf 1035940073541779532) (lf 7674737355146901635140) (lf 11476967587)) (node (lf 7047028805) (lf 9150611980239078457396) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229092) (lf 1022418281489170468) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457327) (lf 6493992585651732906004) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646727) (lf 3539307) (lf 8191183113528157863958) (lf 1646727)) (node (lf 91277957943850287122137102) (lf 1117019160485757030) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178579145) (lf 9150620990736868098106) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177933) (lf 7969660049559096819724) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 126452897726508) (lf 7010510433512864399392) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1026938369496236076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 9298239994716249522262) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 8191237151226128269324) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214813709) (lf 1008906378532012039) (lf 7674701309857208188966) (lf 2214813709)) (node (lf 1515697) (lf 1135039055815114798) (lf 1515697) (lf 1515697)) (node (lf 53332555800657) (lf 1022425976996937748) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227907) (lf 8560081961807954444302) (lf 3227907) (lf 3227907))) (node (node (lf 125906229436579) (lf 125351037140997) (lf 125906229436579) (lf 125906229436579)) (node (lf 1486229663507824650) (lf 918834385179476022) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 9076870068535266394310) (lf 1022424879364341808) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211577) (lf 7010591491709087449108) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 8560226080294565445652) (lf 1597573)) (node (lf 1035927981061849222) (lf 1035945570965700694) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 8412724203990356328502) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835915977) (lf 1044959920871243838) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3441021) (lf 7305631313796454940698) (lf 11476885643)) (node (lf 12148170915) (lf 136347495284780) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 9150593979034708475980) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225344864161882050265136) (lf 7305604284502109274124) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 810731505810817156) (lf 126450682675205) (lf 8117423164328507850784) (lf 810731505810817156)) (node (lf 12416622745) (lf 1035926877187244078) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454455960) (lf 9298276032309361573990) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16577781975) (lf 8559955861018387841038) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128783) (lf 1008908580038639674) (lf 8191291214212866113584) (lf 4228128783)) (node (lf 97926090784102505085681668) (lf 9297996781644673400884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 1022435872735952918) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 7010438369321756573716) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3408215) (lf 8559982887014198624278) (lf 565253)) (node (lf 11879653541) (lf 1080987063388209157) (lf 11879653541) (lf 11879653541)) (node (lf 16040845511) (lf 8412634134196832010298) (lf 16040845511) (lf 16040845511)) (node (lf 893027) (lf 990910671921840216) (lf 893027) (lf 893027))) (node (node (lf 79174434898054) (lf 3087368197) (lf 7010591495007622332442) (lf 79174434898054)) (node (lf 12416622771) (lf 1026920777309929516) (lf 12416622771) (lf 12416622771)) (node (lf 52232641470487) (lf 1135024762163740756) (lf 52232641470487) (lf 52232641470487)) (node (lf 974931) (lf 8191075021639542636556) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 98961684070405) (lf 8191327234213792120864) (lf 1253401)) (node (lf 12550824091) (lf 1080966172666970158) (lf 12550824091) (lf 12550824091)) (node (lf 68725718556749) (lf 1022435872064864268) (lf 68725718556749) (lf 68725718556749)) (node (lf 136904835801273) (lf 6493947546356924235790) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1318945) (lf 1135009369739460666) (lf 7674728344649111994430) (lf 1318945)) (node (lf 15503794375) (lf 8265105214304626065460) (lf 15503794375) (lf 15503794375)) (node (lf 107598678076773038304280612) (lf 1022408385615937568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260709) (lf 6125039689778361270292) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335877) (lf 3539301) (lf 7010510428015306260502) (lf 335877)) (node (lf 102266058326154) (lf 1080989263955099748) (lf 102266058326154) (lf 102266058326154)) (node (lf 12396716473473078722576) (lf 9150548933142830039098) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941613) (lf 8190993956846249820172) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 8926167084) (lf 8191327230915257237530) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 1035940071326973996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068439) (lf 8412724221582542372950) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 7010591487311040937996) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 1135006070465789957) (lf 8560145024297365651492) (lf 12416393365)) (node (lf 4228309039) (lf 1080981565829988398) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1022438071222370318) (lf 15101321431) (lf 15101321431)) (node (lf 1024121) (lf 8117288046444081840142) (lf 1024121) (lf 1024121))) (node (node (lf 12013887651) (lf 1117004865827602437) (lf 8560289157077627813956) (lf 12013887651)) (node (lf 13490512069) (lf 9298194940028278063156) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1022438072698765348) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 8117306064141126238228) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646725) (lf 3539313) (lf 8117423158830949711894) (lf 1646725)) (node (lf 62125695672361) (lf 1117024657909678192) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353737) (lf 9298276008120105762874) (lf 132506252353737) (lf 132506252353737)) (node (lf 1135039063399366860) (lf 5682272791614206427148) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 12013723795) (lf 136348368306220) (lf 7305703374689027883040) (lf 12013723795)) (node (lf 31339772813353) (lf 1026943867054456876) (lf 31339772813353) (lf 31339772813353)) (node (lf 103971162662587912732344344) (lf 9150612004428334268512) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443547829) (lf 8560226075896518934540) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241345549) (lf 1035927978779656246) (lf 7010591507102250238000) (lf 6241345549)) (node (lf 104465954111648) (lf 819754093865517108) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555735073) (lf 1022435872601735188) (lf 53332555735073) (lf 53332555735073)) (node (lf 3514795) (lf 7674701296663068655630) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 126452763508820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336231399437) (lf 8486421108292781178934) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 1022438073504071728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 8560117993903508357140) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 8560280123490093989908) (lf 1597575)) (node (lf 3825541159) (lf 1080981567373705302) (lf 3825541159) (lf 3825541159)) (node (lf 1062970472298815684) (lf 9298167919530025418806) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132506789388457) (lf 1022438074846249028) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5167489035) (lf 3359103) (lf 8191075029336124031002) (lf 5167489035)) (node (lf 12282388627) (lf 918833285130780716) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 9150611993433217990732) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057856721) (lf 8191048000041778364428) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838675991) (lf 136348368306222) (lf 7674728328156437577760) (lf 5838675991)) (node (lf 16711622825) (lf 100061195714606) (lf 16711622825) (lf 16711622825)) (node (lf 14967005339) (lf 1022399588180606988) (lf 14967005339) (lf 14967005339)) (node (lf 8121131113) (lf 6493929531958414721038) (lf 8121131113) (lf 8121131113))) (node (node (lf 4228079639) (lf 1026922976333217799) (lf 7231979461982978293816) (lf 4228079639)) (node (lf 8412634141899923931268) (lf 8412634130898297126964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714698912) (lf 1044959918186889238) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391773) (lf 5903651739295679725588) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1613957) (lf 3178841) (lf 6789122477532624715798) (lf 1613957)) (node (lf 15637815465) (lf 1117015860944044037) (lf 15637815465) (lf 15637815465)) (node (lf 130856783577286) (lf 9298077849736501100602) (lf 130856783577286) (lf 130856783577286)) (node (lf 909387) (lf 1022439175968505948) (lf 909387) (lf 909387))) (node (node (lf 3288473615) (lf 98964972404780) (lf 7305766421785276301338) (lf 3288473615)) (node (lf 16443187381) (lf 102260219002924) (lf 16443187381) (lf 16443187381)) (node (lf 103367511432038389123694614) (lf 1117015860944044116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13651122103079349665842) (lf 7010501415318493364236) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5972893719) (lf 1008905281637974068) (lf 7010510435711887654948) (lf 5972893719)) (node (lf 855786745484361882) (lf 963882476215304238) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 1022398488803180558) (lf 15101305037) (lf 15101305037)) (node (lf 9187586568371679461560) (lf 7674539167076483022862) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6509830161) (lf 963882479503720524) (lf 8191246185913173721150) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 9298122882434240004148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134706081112293) (lf 1022424878290599968) (lf 134706081112293) (lf 134706081112293)) (node (lf 3309863) (lf 7231844334202947633172) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598033) (lf 3457383) (lf 8191102048734865047574) (lf 598033)) (node (lf 11068532859376786292772) (lf 1135032459349426276) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16174948557) (lf 8855446063959214129210) (lf 16174948557) (lf 16174948557)) (node (lf 8389501029) (lf 6051198665889813790732) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 123151745122309) (lf 6125057710773940551712) (lf 14027071633)) (node (lf 135802102669463) (lf 117653516222508) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 8486529212276024311894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131061) (lf 7305766414088694906892) (lf 8121131061) (lf 8121131061))) (node (node (lf 14564139161) (lf 918834388467810358) (lf 7010555472807673069606) (lf 14564139161)) (node (lf 12819325111) (lf 1080987063388209198) (lf 12819325111) (lf 12819325111)) (node (lf 6510338141) (lf 1022405086275698708) (lf 6510338141) (lf 6510338141)) (node (lf 991329) (lf 7010501416418004992014) (lf 991329) (lf 991329))) (node (node (lf 55528894275619) (lf 1135019265209892940) (lf 8191345275000580702288) (lf 55528894275619)) (node (lf 14027399365) (lf 7527109351664846848054) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 1022418281623388198) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3506485) (lf 7231871355800711905300) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384601) (lf 3473779) (lf 8191246163922941165590) (lf 1384601)) (node (lf 16174686353) (lf 1135039055815114759) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 1035940071327039564) (lf 5839167571) (lf 5839167571)) (node (lf 7584210991) (lf 6789077436038792790028) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 98964972404782) (lf 8191147090228696973344) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 1135030259721961516) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509769) (lf 9298194964217533874272) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147495) (lf 8560280119092047478796) (lf 8121147495) (lf 8121147495))) (node (node (lf 6241296397) (lf 1080963975187660854) (lf 7969849220534656024624) (lf 6241296397)) (node (lf 14161584323) (lf 8486322028001467220020) (lf 14161584323) (lf 14161584323)) (node (lf 6510288929) (lf 1022439171136667668) (lf 6510288929) (lf 6510288929)) (node (lf 3227913) (lf 8560172033800502018062) (lf 3227913) (lf 3227913))) (node (node (lf 56628003282983) (lf 131948912214023) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132727140365) (lf 963870381587464246) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528037642343) (lf 1022421581366280248) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506491) (lf 7969849205141493235732) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548875) (lf 3260741) (lf 8117450179329202356244) (lf 548875)) (node (lf 88859811120682653817520134) (lf 138547391594580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939107644646129676) (lf 1116992771199762486) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751488355205487591464) (lf 1044959920468590648) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1812045835) (lf 3449251) (lf 8191345243114743496726) (lf 1812045835)) (node (lf 3557187619) (lf 1135043454599921784) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 8412679180088710447180) (lf 14430134467) (lf 14430134467)) (node (lf 1974511) (lf 8191029985643268849676) (lf 1974511) (lf 1974511))) (node (node (lf 5704458261) (lf 112159112134702) (lf 8117396142730743578656) (lf 5704458261)) (node (lf 12416639157) (lf 1080990361923141676) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930377) (lf 9150621013826612281444) (lf 136904298930377) (lf 136904298930377)) (node (lf 974903) (lf 6124985643284297842702) (lf 974903) (lf 974903))) (node (node (lf 2214813719) (lf 1135007170716205110) (lf 8117450194722365145136) (lf 2214813719)) (node (lf 55530236715075) (lf 837768492375031860) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025212065) (lf 1022408384944848918) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195149) (lf 8191345238716696985614) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3375445) (lf 6789095455934860443670) (lf 1597587)) (node (lf 3825606697) (lf 1135024762902249558) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898083468) (lf 9150620988537844842550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063176) (lf 1022438074980466758) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 79174300680324) (lf 3506559) (lf 7010510430214329516058) (lf 79174300680324)) (node (lf 31339638579221) (lf 1035926877187244076) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 9298239989218691383372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587504) (lf 6789122472035066576908) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118207768879251) (lf 819754097153851444) (lf 8191246169420499304480) (lf 118207768879251)) (node (lf 1414164371814629402) (lf 1135007169977434158) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14899888282) (lf 792710506875322380) (lf 14899888282) (lf 14899888282)) (node (lf 113643491687329514818043960) (lf 7674521152677973508110) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228046863) (lf 1080966172666970119) (lf 8560145035292481929272) (lf 4228046863)) (node (lf 56630687899719) (lf 963869282075836468) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 1022418280818081818) (lf 1876195) (lf 1876195)) (node (lf 3408159) (lf 7305604288900155785236) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1171591) (lf 3490145) (lf 8117288050842128351254) (lf 1171591)) (node (lf 3154468899) (lf 1135030260326170720) (lf 3154468899) (lf 3154468899)) (node (lf 130856783495310) (lf 1080966172667183162) (lf 130856783495310) (lf 130856783495310)) (node (lf 1958125) (lf 5682236762817187397644) (lf 1958125) (lf 1958125))) (node (node (lf 3288604689) (lf 102258474057733) (lf 8560145018799807512602) (lf 3288604689)) (node (lf 1499191) (lf 1080966172666970156) (lf 1499191) (lf 1499191)) (node (lf 135804653084887) (lf 1135032458745249876) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 8191102043237306908684) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 1035926879268028468) (lf 7010591500505180471332) (lf 5972959257)) (node (lf 1564735) (lf 117653516222510) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1022408384407977998) (lf 1826911) (lf 1826911)) (node (lf 1711436585663037532) (lf 6051252710184853962766) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2617548835) (lf 1026932874152804428) (lf 8117540274411494113342) (lf 2617548835)) (node (lf 7047028807) (lf 9298167918430513791028) (lf 7047028807) (lf 7047028807)) (node (lf 128108474179749) (lf 1022439171941974048) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 8191075026037589147668) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187975) (lf 3359083) (lf 7010591492808599076886) (lf 1187975)) (node (lf 34637904994319) (lf 1080990363466727526) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206673) (lf 9150611983537613340730) (lf 15101206673) (lf 15101206673)) (node (lf 7315497005) (lf 7231790286609372577804) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 125353386082348) (lf 8117306070738196004896) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 136347495596076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 9150621006130030886998) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852564533) (lf 8560145011103226118156) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627467) (lf 963870384741597238) (lf 8117396146029278461990) (lf 12550627467)) (node (lf 12819308721) (lf 1135032458745249838) (lf 12819308721) (lf 12819308721)) (node (lf 6510338129) (lf 855765299705135124) (lf 6510338129) (lf 6510338129)) (node (lf 8121098337) (lf 7305703364793423233038) (lf 8121098337) (lf 8121098337))) (node (node (lf 88255274414891845003001860) (lf 123154228576340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638143177) (lf 8855274924974350483510) (lf 15638143177) (lf 15638143177)) (node (lf 128108608413863) (lf 1022438072832983078) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473719) (lf 8117360107336654782484) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 8191246162823429537812) (lf 1138821)) (node (lf 1035920284480454790) (lf 1026938369496236037) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 8855401025763917086774) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803303) (lf 1022435875420307518) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476770955) (lf 3375485) (lf 6789122479731647971354) (lf 11476770955)) (node (lf 3959840787) (lf 112155286683692) (lf 3959840787) (lf 3959840787)) (node (lf 48933972369477) (lf 9298122895628379537484) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584161841) (lf 6493947545257412608012) (lf 7584161841) (lf 7584161841))) (node (node (lf 99516071190675) (lf 123154228576302) (lf 7305766425083811184672) (lf 99516071190675)) (node (lf 16711622839) (lf 837768490630152238) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570648) (lf 9298276031209849946212) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130791) (lf 7969660050658608447502) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214780943) (lf 102263507550266) (lf 8560181059691454447664) (lf 2214780943)) (node (lf 55530505183301) (lf 8486340042399976734772) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890961617) (lf 1022424877619511318) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211535) (lf 6051207677487115059220) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106501) (lf 3490133) (lf 7969687076654419230742) (lf 106501)) (node (lf 11879653543) (lf 1035951066443415557) (lf 11879653543) (lf 11879653543)) (node (lf 16040845521) (lf 918836584202731578) (lf 16040845521) (lf 16040845521)) (node (lf 9150666052579047833768) (lf 1022438075651555408) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1171471) (lf 9060384773) (lf 8117360110635189665818) (lf 1171471)) (node (lf 93091568007182266614972436) (lf 918834384642424876) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775720983) (lf 1035945568885194836) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085497268139327664) (lf 7674566187574735667212) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7896026202252887867526) (lf 918833285130780677) (lf 8191291205416773091360) (lf 7896026202252887867526)) (node (lf 12819325107) (lf 1008908577555300398) (lf 12819325107) (lf 12819325107)) (node (lf 6510321749) (lf 1022424876948422668) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238745) (lf 8559964868217642598414) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10551960982613844508694) (lf 1116994971229945914) (lf 8191345261806441168952) (lf 10551960982613844508694)) (node (lf 98531217821732469624815622) (lf 1080962874132299828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1022438072027676698) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 8191048004439824875540) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598023) (lf 3424613) (lf 6493992586751244533782) (lf 598023)) (node (lf 3959775243) (lf 1035953267681312868) (lf 3959775243) (lf 3959775243)) (node (lf 12396644407632368042000) (lf 8412679170193105797178) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958059) (lf 7010402336126691033100) (lf 1958059) (lf 1958059))) (node (node (lf 10805715087) (lf 112155286667271) (lf 8191291202118238208026) (lf 10805715087)) (node (lf 34638307680279) (lf 963882476215304236) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415255) (lf 1117024657037197396) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 8117360102938608271372) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 1116991671687872517) (lf 7969849213937586257956) (lf 12416393367)) (node (lf 4228341807) (lf 136347495596078) (lf 4228341807) (lf 4228341807)) (node (lf 778327) (lf 1022425976594284558) (lf 778327) (lf 778327)) (node (lf 974959) (lf 7231844330904412749838) (lf 974959) (lf 974959))) (node (node (lf 12013838499) (lf 1080976068271767557) (lf 8191291225207982391364) (lf 12013838499)) (node (lf 5973352521) (lf 9298185932829023305780) (lf 5973352521) (lf 5973352521)) (node (lf 8707908163813707907236) (lf 1022421580024102948) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244337) (lf 7010501419716539875348) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187973) (lf 3285391) (lf 7305766419586253045782) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 1135033558256893957) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353741) (lf 9298194943326812946490) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980484325) (lf 8117234002149041668108) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 131950321729580) (lf 6789194540624220913696) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1080981565829988396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 9298276023513268551766) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712114357) (lf 8117459182130410602508) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241394715) (lf 1008906381149601846) (lf 8117423167627042734118) (lf 6241394715)) (node (lf 1515681) (lf 1135043453861691438) (lf 1515681) (lf 1515681)) (node (lf 6510321753) (lf 936830092997951508) (lf 6510321753) (lf 6510321753)) (node (lf 3293443) (lf 7010591488410552565774) (lf 3293443) (lf 3293443))) (node (node (lf 125906229469349) (lf 125353251864660) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679437) (lf 7896125297933001785398) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 1022425978875985968) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227961) (lf 7969822183543728963604) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 8117540251321749930004) (lf 1138823)) (node (lf 1384489) (lf 1035945571099918422) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 8486511180285328752694) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835915945) (lf 1022425980218163268) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 765696608578928779) (lf 3473789) (lf 7674566195271317061658) (lf 765696608578928779)) (node (lf 12148170899) (lf 138546786975788) (lf 12148170899) (lf 12148170899)) (node (lf 51133264076869) (lf 9298167931624653324364) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192074449) (lf 7674539165976971395084) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 98966046916740) (lf 126452763508782) (lf 8191210140623480274976) (lf 98966046916740)) (node (lf 16711622837) (lf 1080962874132037678) (lf 16711622837) (lf 16711622837)) (node (lf 14967087315) (lf 9298276037806919712880) (lf 14967087315) (lf 14967087315)) (node (lf 16577781943) (lf 5682272792713718054926) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375612431) (lf 1008908580172857402) (lf 8191345257408394657840) (lf 6375612431)) (node (lf 97926681079912863791333380) (lf 918833285667848244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 1022438071759241238) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277079) (lf 7674521155976508391444) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3424599) (lf 6051252714582900473878) (lf 1155205)) (node (lf 12416524453) (lf 1080987064797626464) (lf 12416524453) (lf 12416524453)) (node (lf 14966907023) (lf 8486421110491804434490) (lf 14966907023) (lf 14966907023)) (node (lf 893003) (lf 1022438076188426328) (lf 893003) (lf 893003))) (node (node (lf 1187857) (lf 8925855788) (lf 8117396139432208695322) (lf 1187857)) (node (lf 12148170917) (lf 1080963973643681836) (lf 12148170917) (lf 12148170917)) (node (lf 52232641372183) (lf 1026943867054456916) (lf 52232641372183) (lf 52232641372183)) (node (lf 974899) (lf 8560009903114404757516) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 98964972666932) (lf 8191345248612301635616) (lf 1677910037)) (node (lf 12550758555) (lf 1116994970222805038) (lf 12550758555) (lf 12550758555)) (node (lf 6241820749) (lf 1022438071088152588) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521933528) (lf 6789095451536813932558) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 270361) (lf 112155823800325) (lf 7969876249829001691198) (lf 270361)) (node (lf 14430036163) (lf 8412679166894570913844) (lf 14430036163) (lf 14430036163)) (node (lf 107598382910851810972958756) (lf 1022413883174158368) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3309861) (lf 6493974571253223391252) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598021) (lf 3359079) (lf 7231871356900223533078) (lf 598021)) (node (lf 24741897609229) (lf 1117018059967332357) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461164236816) (lf 9298122885732774887482) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584194661) (lf 8559928838321111941132) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 5637505031) (lf 8191345245313766752282) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 1080976068271767596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 8855446079352376918102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599349) (lf 8117396131735627300876) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563877013) (lf 1135006071070359604) (lf 8560280132286187012132) (lf 14563877013)) (node (lf 4228309039) (lf 1117010363385823278) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 1022439170734014478) (lf 1827031) (lf 1827031)) (node (lf 1024113) (lf 8191075022739054264334) (lf 1024113) (lf 1024113))) (node (node (lf 8338730055520019054755) (lf 1117004866700378188) (lf 8560289158177139441734) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 9150666023434607001652) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 1022439172210409508) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 8191093040436098662420) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253521) (lf 3359091) (lf 8191210135125922136086) (lf 1253521)) (node (lf 11216124826914795094032) (lf 1117024658043895920) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353681) (lf 963882476215369804) (lf 132506252353681) (lf 132506252353681)) (node (lf 1957999) (lf 5903633720499123699724) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 138546786959365) (lf 7674638256163890004000) (lf 14161207443)) (node (lf 66524279136309) (lf 1035951066443415596) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297584173080) (lf 9298185957018279116896) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 1135043461982748852) (lf 8117540246923703418892) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 2214764557) (lf 1080963973643681797) (lf 8117396151526836600880) (lf 2214764557)) (node (lf 1597507) (lf 7896026217641687826484) (lf 1597507) (lf 1597507)) (node (lf 6510321697) (lf 990873288526495764) (lf 6510321697) (lf 6510321697)) (node (lf 3383707) (lf 7969849201842958352398) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682161262724) (lf 126452897726548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132458688525) (lf 8855355989767643299894) (lf 51132458688525) (lf 51132458688525)) (node (lf 1908841) (lf 1022439173015715888) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 7231979442191768993812) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 8560289130689348747284) (lf 1204363)) (node (lf 7046766631) (lf 1117010363385823237) (lf 7046766631) (lf 7046766631)) (node (lf 990906280989720716) (lf 8855464076158700388406) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136904835899593) (lf 1022439174357893188) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3020038157) (lf 3383707) (lf 8560009910810986151962) (lf 3020038157)) (node (lf 12550824099) (lf 98961684070444) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632900) (lf 8855473095452583051340) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 8559982881516640485388) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838659603) (lf 136348502523950) (lf 8117450185926272122912) (lf 5838659603)) (node (lf 16711622809) (lf 1008906378532012078) (lf 16711622809) (lf 16711622809)) (node (lf 14899970258) (lf 1022401787203895308) (lf 14899970258) (lf 14899970258)) (node (lf 8121032793) (lf 6789077437138304417806) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375563287) (lf 1035930177802911802) (lf 7674701319752812838968) (lf 6375563287)) (node (lf 1026930679425286276) (lf 8486421107193269551156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976446263456) (lf 1022405086678351898) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440925) (lf 6125012668180596998164) (lf 3440925) (lf 3440925)))) (node (node (node (lf 122887) (lf 3227993) (lf 7010483406417541988374) (lf 122887)) (node (lf 15637881001) (lf 1117015861816655968) (lf 15637881001) (lf 15637881001)) (node (lf 122059750949006) (lf 963872580610719802) (lf 122059750949006) (lf 122059750949006)) (node (lf 909355) (lf 1044959922884509788) (lf 909355) (lf 909355))) (node (node (lf 5435957263) (lf 98959536521223) (lf 7674701303260138422298) (lf 5435957263)) (node (lf 101716973625493) (lf 963872580610506796) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 1135030259721961556) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 8117306059743079727116) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 1026919677798285317) (lf 7231871364596804927524) (lf 2214797333)) (node (lf 1532085) (lf 1026932871938015278) (lf 1532085) (lf 1532085)) (node (lf 16980386013) (lf 1022399588314824718) (lf 16980386013) (lf 16980386013)) (node (lf 1121531562716496056) (lf 7969687072256372719630) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15100813465) (lf 1008918473160097797) (lf 7969930293024530235454) (lf 15100813465)) (node (lf 1646665) (lf 8412724202890844700724) (lf 1646665) (lf 1646665)) (node (lf 130307766132933) (lf 1022425977802244128) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375405) (lf 7305631310497920057364) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598041) (lf 3539303) (lf 7010555464011580047382) (lf 598041)) (node (lf 11068532859376786292748) (lf 1135032459483644004) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027432081) (lf 9150593969139103825978) (lf 14027432081) (lf 14027432081)) (node (lf 7315693645) (lf 6124985642184786214924) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 123154228576300) (lf 6493992592248802672672) (lf 14027202705)) (node (lf 105015642841239) (lf 123151745450028) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 8855464093750886432854) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566565) (lf 7674701295563557027852) (lf 8389566565) (lf 8389566565))) (node (node (lf 7969822190145161576596) (lf 918834388602028086) (lf 8560081975002093977638) (lf 7969822190145161576596)) (node (lf 12819316918) (lf 1117015860944044078) (lf 12819316918) (lf 12819316918)) (node (lf 53332690051105) (lf 1022407285298987028) (lf 53332690051105) (lf 53332690051105)) (node (lf 925793) (lf 8191093037137563779086) (lf 925793) (lf 925793))) (node (node (lf 55528894308389) (lf 1135019265344110668) (lf 8560280156475442823248) (lf 55528894308389)) (node (lf 14564270277) (lf 837769591886659638) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777095) (lf 1022421580158320678) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522869) (lf 6789194534027151147028) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646745) (lf 3506547) (lf 8191291199919214952470) (lf 1646745)) (node (lf 131953274978448) (lf 1135039056553410672) (lf 131953274978448) (lf 131953274978448)) (node (lf 5704933443) (lf 1080976068271833164) (lf 5704933443) (lf 5704933443)) (node (lf 909415) (lf 7010438364923710062604) (lf 909415) (lf 909415))) (node (node (lf 1220629) (lf 98965106622510) (lf 8560081971703559094304) (lf 1220629)) (node (lf 11511025036863824265240) (lf 1035953265466703916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930391) (lf 9150666047623862812768) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 8560289126291302236172) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279072873855795220) (lf 1116992772072472630) (lf 8117423173124600873008) (lf 1279072873855795220)) (node (lf 14161600707) (lf 8855256909476329340980) (lf 14161600707) (lf 14161600707)) (node (lf 6510223393) (lf 1044959918052671508) (lf 6510223393) (lf 6510223393)) (node (lf 3260681) (lf 8560181040999756775438) (lf 3260681) (lf 3260681))) (node (node (lf 56628003266595) (lf 136347495596037) (lf 56628003266595) (lf 56628003266595)) (node (lf 51132458639373) (lf 1008906378532257846) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642341) (lf 1022424879901212728) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522875) (lf 8117423157731438084116) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p37793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b7c39d479591161e5297cc50901054b7e0ac92dea5ef224c43c86bc8f2722343c947cf84ee0c0c3f787cea5eb0ef422352f38a124bc623b8082a5df0b5445192ed910e1f92975c6e725d3221c43d86bc8faf224c3eb483f910620fa3c6c88b0f194b9e381867f088611042a383a50ea64a342ec52e5a56e1fea41cc709097220e42ec4787911a1e1a971c2cd24c54b860ad92df81b6020a96ec3e30e6d4b6e06e8082a5b3209c2514a2d945628b404152d7a3e61f8a96ac34d18014b4e27d877f80c61dfc42052cfa59e1df2968c83f259f220c41052cd86da1a9a965c7910f67220c3d952c981a6020a963c15d01054b1627f84daa58709f413d8082a58304ec0a484baa57b08840f152a98e1a4aa295dc887106d4ad695a84df17254ad695d92b517b62aac1228673174619ac5eb866f179a25443af8bc50a7e4af428f8523113e2ec424581610fea0e4c29b83a106521d448e852bf81be020a95ec7bf10964ad45ed866b17ae2aac122866f179a168c3398ba30caa028c5d8825f0dca0e4c34785b2a5774ad45ed866b17ae1d7c2a98bc48fff200c3ff52b5a56a2aaa95cc3e50c611f9e3f392b790e6217295ad2b3113e223c32a875717ae19b43348ba3179a1b7c29d8746a5671fd4903527d869a49f2958c3bb0bd94abe90a888ea55b4a2c32952ab8d9a1492954c12105ad4a9e0b781791f49137e1a08bdb24e2154c26f52a585320d7419e52a388ba1102944c3e101054a163bf8062a3d3094412991e88fdf220c3f747f3908a1fca93fc5e70c591dde3bb87be963319b4352486b90d6191226fcb190666137c1a08bdb24fe4a2494291caa4ff254493f8b191556059c26f853d174602ac05192851dc92c6693f92a317b64a9412985230a4e14a429e86d117622e8c58c833ca54b25444a98891254a0cf49518bdb24fe148c294853d17622e8c58cc6e10cc61d1c4478777113a2c62952c25123cd224636885268ee31dc444852a3a4fe4a7629f852297034a7441b4b1989be0d7458c8b81253f1a0c917527f868249fa94dc07b00fe070a94bc66b252b1a1c352527f97b649c63ac8bc4908f048483b47758eea211a930c06324c20c125e9c0f30265143e27284ba8a17142c03f850e89bf137c2a68bc489bf137c12982510c9e151c4a989510a9e4a5c5dd816500560edc223843d08ce02d226fc4df0d0e49c226fd29f25460cf42a78bbb0a8e254c4a8854d178a059c0b284850a3e4a2c294853f1762194c5ed86e10caa1d1c447877710ae137c21e846524fd137e4a8895325160e941dd8bd325361694381867f0da6177438c8b81252a2c6226cc4df0d921362951c6d10a9e2eec1508299053e1b2c2a3895312a24a5c2a68bc502ce00ac1db925309c2140409552a18d0e194a94fc333252d4a7644388a2a5371bdc3349271a4e22f5a94cc5a50bb94a560fd8201252a2f4a94bc5470a9e47c45dd529587761c542fa5293846608b42e652918b5216b410748678eee219c322528f8bf2176a946d28311454a2e2d585ad00552076439881ca51314e45d852878b4e1bc433785cca50b0d6c58c47cb8f964a0e443885aa503090c1398268a4ff1d5c5eb483990ba21cc41c52698ea649a4134527d85160c9293dc151025549e623e84b8a4ef121428f52758a821d32939c6930d1a466a938c3410eae2f6a937c75324d209b2936c8730f9949ae124835104de1d4c934c7cd10e62292933c0cf01a20dd2932c04b0419498e181806324c31fc43bfc86f0efd497e14e86d301ee0baa92ec03b045a072c0fa525b890a1482077c0f101de1b4a92cc12b0e3204b292bc29105d5495601c86ef0231494e36586d109ad131e2c686aa897f12fc26386d2a4a315e43498454a47f179c1ed923ea49f072c0f9524da21e0f1c88c524b8ce219b4315511ba23644a41e09122a2370f1c1e6911aa4930f541eb841ca48f1a24329523f809648fa088c0ed022149160b483390ca5490e07681550221490603d807900ce48fe1088029077948f602683db010544c63478693226148ee1998168814f00dc05347b1911a1ec291cc22d0096072c10850efa1de43ac91bc04b045e084a405c88b101548d63fb88930f4d48ce0f08772a4630c7418f8082a45f1c1c1ac8752a45b0f94041522ba4521d1c44787770fea21dc19286410d7948a631a8639244f1af4192922590f6221c3fc522381d6045a910c5530a3d487e1a99207243b47e43a947738a6e0e4c37280a30b4616ec427877324371f0440d9219a3f6190c203521780ee143290ac89f0fe9082614d830b04120ba2909c7110e75479e8f38526a4230edc01551fb8cce47ea8fac5a30dce19848fa520f8216128a906c5a30a56197c1c984a9055216ea905c5a70b95482638c86d2a40f0d4c0b19205848a0ca2901c3df0e6d480609081aea3ff12148fec5570a3d344624285570a4d1e6e3cd835323f91e6e3ae8d110f3647f663587590682344a3cdc79b0eb2344a8fcc8a123e7224c3fb479b8dd647cc3fa87770f361efc1a18b0717a209140b181bb23f21d3432a866f0ce6341464f81e123f7028c13051f98a5205fc0858cc8a3e7058c8f951f7850a0c928fac1e10b7547ce1948245160d47c62428526a3df0dec1ea86ed073d47b644f889ca3d7028c0c051e98a4a479e245848d005518a612482451529189e31380810c51) (ReplayFast.packedGroup 6 0x3b0c7ed8259055245741b6916089271c1c332806500e6004c106807100de004400781e1016a04ac1ac82830dc600ec89e8f5d20a20b34155914709260db413291428927168c3ed87df10e6200c428889b110216ec3a386bd0926242a2eec039006e00ec45b88bd11c623ac34183570e0e1b8c32e8201227a3b0c7ed85dd02fa1d1a213c03b00ca01cc009820d00de003c4b989271202230c32e81e10d06090c213825d016a0d6c89e82651eb9109e0f086df0cba168c3e087c7110e200c427889b10da16ec3a386450eb214a41f9896b084e25723f2c06500e6004c03a8071266a0834826803d2612259c01e930900ea01cc009806500e24cd4106904d068e2434489894111c62934121828304021f9448b89ee8fcb1a0c3838897112a223c4398887113e1f343f2889d04de437416b49178cca1b8c3a387590a5214d45158427138d243603a8073002601940389335007608348268707002204ac007806f016a0d1c32e86df12ea243447e89470d0608047ad8a1510e6225c48b8936942b090c2d18037007a1f3442e82690bb609642d88ec4922f1d1c98085290a6a109c498490d8e0e003c0378065016a0d1c01d828303c23d6c48689170d0628c43888a1502423c6c1b18265209d28c636f865d0b4639e499b889f10ee227435e875308f6151c2a78a309cf31b7c2d186c313ea3f7444f8877113a1af43a9847d0a8e28c62a68a15258a28c2486c2830e0e0d1c01c8037007619fc10093290e2224340908e791f1e0d940bb9036a6531b7c32e85a326664cdc44f8877113a1af43a9847b0a8e153c99453378b46212c3ea85b5055617dc1798738a6671b7c2d186c312163f7444f8877113a1af43a9847d0a8e4ca62a6890d258a243a7eec6df0cba168c42587d5111e16ec158849d0e8d25d6383800f00de019405a8347209a00ec45b88bd11d61a0c1008f5b0bba25d446a45dd8506168c44b889510e6221c42e87e50bba176c16983a50bee16c41548fdc92eb1b7c32e8747260614a429a84271199259e008807100ca04ac007806f016a25cc4938901118625d432e86df0d06090c0f087030d0e0d1c01d933312ce227c6c28d45113a43760d4875292cf0d1c999889f113a1d4c2a3854f0ca6259c19c91f0a09b16a49944f5ba09a3d6c1b2818f21b94cd6389830f05320d7498982eb2522083c30786850d4a1cfc2f684cd08ca1432999c5a310961efc2da825d0bee4cc613886a6a65f1f6c3e1c8730f85109e01b803d08de109a996c1711b3d4cae8468fb702e23a92222c68708ca11128fbc24923ed422e8458ea302e23ed2994c60f0e1e0d9a852d0a51fb205ac87553078d0e119435552ff8c1e44fe34286a69dcf400c77381772231401601c8037007a3f2e7fb910d02ee3b6a538c2490649289626086d290f300e401d93068fef35a469681771b750cee512833b0c1e29c42fb803d261229742d1803900ca004c01d80731246083c34087f7200a26143858201227e3f2c2ed8859112621e497f86ef062e0b14149836513660d2489e52ff8c1e29c44c2870b007a4c2452e85a312ae1b9c14186bd092a281a802d00512ae402e37792fea00b0c3c389892300e6019419d860f0026083c3fb85f7007a4c2452e85a30dce0d941748281053226cc12488f90cc216d4425884f10a2227c44388730fea1f043ed832b04c205c415847f78676183c53886810bee00f49848a5d0b4600e401d900b130a1c2c10085db10b2224c3fb900512ae1bbc18b82c505260a044d9932784920d24192500b807a4c2452e8713061e0d94174829120154c962ca81c2a63f0aac75cc85110e61f6a512c33b0c1e29c401c803700ca004c01d80731246083c98f93270676183c5388039006e00ec75c803d26122974373833b0bee168c187932506ea23e41a3835d0cc2090c4d985b5050a289442a53258dce168c13888f90cc2090c99285b4a64f255c37792ff1d7326141008fcb1d7205dc86e532584ba4c8e42788870f814c7e19d860f14e2248c34085f7007a4c2452e85a3007200ec99189570dde0c5c97f82c5130a0cfc140870b040223e44d985db04860d2498f5323807a4c248028a5ca643176c98fd2e506494c7632786aaa63749b43fd53199e960aa4782519d9fee0aa48ce5225a44a1af2986c5550b3d4bfe01c803b05224bfa3e4c89f0f910cee01d833b26321b042d48a7100ca004c0398923041e372c100930ca6330cec01e930914ba1b04363873911f2078418b8956a62f08646f453158d0e11943525313861e0d74174433b86761bbc4ab8a07007a4c2452e80390076042c8058fd107262774343845d0d49402e4ab900583c223e27eec039007a3f7480285d720154c461ae82ea944b1ffc19243678d0a17ba19dc6870d4e1a942328a4706761be438787110e2629c451289850cfe15241b388a510e61f3433f8271124623e41ab8201048609a21b3c75306ae248a19dc03d2612297434386a508ba1194353807100ea1cdc39c850d262227745038393007a12142ab91f10ca61b4c19d89b306a60d9c8dd5311948e151c2a48a250a8a49da987c71109fe1cda986c98526170c3c3898738a613169c37686190b954c1e18b82c4a60b21cc42853038eb2237a980c75912754bfe18782c4a5fb19fc2ec477d91061df403152cf88aa4b3c03152fb909e221c44a52dfa5c2)) (q (ReplayFast.packedGroup 6 0x1e8e42487a290c721cc435484f90e621c23ecc8870fb120ae443882a9013221c427480190022022422c80110c920964008824902b200440a4817908a218a3e9c8450fa51ef642287bc8f6f21143db4805911a20123b5c88b0ed51ee644587b88d7b220435e47ad90fe1af23c1c87d0d791e0643b86bc8c8b21b432243ed902e0fb20e4c7ad0391018e3c180628ef71e0403147798ef6018a3b7c77900c500363b7800c8edb1db400651ef91521d4a8d4c6790b4a4a3a2dac5a30b6916e62d185b88b6f168c2db45bb8b4616ea877c66724653e06024927a90f31bbc43c43678b520d9a7b8c45d1e351fd633687f497a7012492c49f5845a49924bdc0d7014d25de2d39292913b01245e9485d845a493a42dc039248520de119923e822300e408847cd811a029a107c04b041d08460258210877b01341de42138096084a0f9c03b03e502ae01b80aa83af16b40eb43818b560e0208bc039022d044e01c81128beb16a42fa45f38072488a096c049025904be024812e826701240994131809204c205ac047016902a601b80a8815b00dc056411580720452095c0490255046601c81188b9b169c2e645d18b4e17422f8c5a90be517be2d485f08bdb16a42f745d38b5217b20f8c03b03e107e601d81f883eb00ec0fa41f7807607da1cec03d07390e6e01e839a874300f41d0439f807a0e7a1d1c03d0745173e2d385ce8753169c2e943a7807627d2136c669261107f6025929081d300f48f740b1985602c407441b38a22167a058c647016104763f98302816330946078b2325ce2294439885d0d021d543ac8c29183202c438485a524dd03a661580e9042a1c6c6128c0f0e122c8c34085a502620d6c2a7875925ce306444e88a51146229c44f8873110e212444787cd10ba20dc3d480b10bb24c841d283a703fa06cc0e09341023a09ac057811f8aa610fa08ecb2312f625dc132811f023906ce1ba835f067e2adc5bf86650dc61d1c29c8c04823f12c40d880c7028e4cec9319068823b30644bd8977023e047425d81b308f60584125c5530a4d047e1d29165023e10ec7b88f8124c6162c0638f50823f46a421f9263016a030c0458ef28163309459192e71146221c41b88a510e61f343ac854f06b61c6c38485f70e7e138c99f83c70bae0ea4602847d0976047408f80b1042e08a4115821322b502c61d28c19184a1a044bd8977049609b405780b1031e10fc931858b21dd092e60c897b12ee4594125934281d330ac0748c25181e1c2459186810b4a4b042ed885b110e228c973c35b0a9e4aca960cb23184a1a042d28c0f25820d6c2a792b3114a21cc3e6934104d602bc973534184862ada960cc251646303c38486810b4a098c2a792b30eb2229460c887310ba49be2ec83a510f7154c21e42158eaa30a2074cc2b2682085459180e9184a303c384868106b6153c9378759015e3064137c553088503a62fb8b23184a08a49a282290bee1cfc271871b181e1c2434085a512f625dc1ad854f25664cfc45288a3078e0ea443988870f9a20dc43d8c050dc211f435e84bb258203a4125d263060602f43f5826f1116091c125876b8ed600329a2c73f09c630946078709164625ec4bb835b0a9e4acc99f8759114630644438837180a4d0c23e9165023a12ea9a1c55323514596065933a842b4d046128c290bf6307c390871f0a22169c8b2821503a2194a9a0c5f71646303c61285d7267a1cfc99fc35b09c61c242a792b31146221c41b927918094cf6614875518554cee1e192cea67302d4049865286ff0ef42d5837f0da54cd673b8f8d02e24082999c487091200aa994c651012e4a2a990c67f0bb54be636086c70e6d4bd633081e104b94ac638886870b52183c95852c5809a1362959c68122871c0c3a945cb8dda480c2e550dd8e22136c827c6c30e75410688f85b121cd1d0601192f48e7f1cfc35f8740a06f3b8c7ff817722293e3e28392f89ebb05ac0bb8e9a9eb705440a7873a9e9f14242cf4f1b8d0e110a73cce7902f205ec7384e79a03605dc77d4a318e2618941888738942b43a47e382a9221127d6035801b03e925d67548fbb02fa44524b5cf311c9205c4782495b9e9e41040cd9092921b14dc1c9885090d3426c823819b1ea9214680390c902e23baa3fac68708ba1aaa213c68708d21aaa19dc6870c46118c352420d867600f49848065002601cc213890d0dde0c5c43c900b05021b2c1068739209a17dc3fa886910a20d441a6890090d3230c45b834911911fd64b5866510a2091419287f50ff6227c439888f10ba21a448986df0e8e14e4485486990d225cc52687e58b4a1f92434c5a30dbe1d1c43487e50a7227d23f2c6810e161f92434c53912c521463328037007a266c482895b133e168c36f824304021a0438585db10ae216444f88931096223c43488510b6525ae47588c3116e23244b3c5a50d021c2c10082492641251e4478917913e4aca486c33b084e0d12428c7470c8a14a41f9842513151f9610085da8f97050493147778eee1fd22eec6c309861cea213c42709271bbc1498878884f0194039801300ea01c499a820d209a00f498487e5084e01940398013041a00dc01d803d0bba1c1c24988fd1282251c341824306ae168c100916b227a3b0c2d882590bb61f2c134449380ca01cc009820d007200dc01d8493122629341ab8201227a) (q (ReplayFast.packedGroup 6 0x4e0e38785a90cde4e043a685170da54dce30685f0a523154c94849778376042c0bf45f18ba617c4323897726e54e06375870f0c1a19bc94085cd06860c749bfc1cf03e14de69b28be726f22fdc1c9853526fb042c253937b8e8e20bc44c537996fe301429e852502c222740b281170a72042c7cc8747066622647ff87a3032205fa9bbc5390e8d4dd6387860d0e6e1ce4271831d09720e942e985f10c8e4dce93281cb0b994dc60c384baa6db058c984536b90761eb29a7c54326854cf628386150e6d4c4e1199264a41b03d491f41b183a64992058c0b1269e4c4c0d8920d076701fc24291f1076613f426b84d9248703cc5e941b1836230a4612933d181e1c2492141b1a62602c4230934f0a0e167c0d883db26dd06c6989934f0162118428385970a7e30ac29e8bf70b3e06d499e8c0f00f6309421f80af16464d8c05a835b25ce149c04588a5114e1b0c3649305256e1ea439b936d03614cf6989934f016212149b5932126794dbe1b7873ea6db198c38185f70c3e21ac60f84b10dbe16cc8ed83fb1df14dae03f87110a060ecc2444801872a200403153698cde1bc43a653678c3e172a9b2c353050a1d4c97b88a0a69319bc9a45363812202d29afc6eb25020f9c39d40b181624c4c9a7888d181e153c61280b118521bf4921488d98521d5444652438cfe490a058c0b126be483297ec0f3247f053c09540b1a6264d3c0588c2526be303c384867f247e25f44bc831724624d4c5bf846725fa1b8c2ce859f114614a4271882b180a4d8623e920ea6bf4c4c9a780b112fa25e427f935da4624d4c9adc4670b3d4d665fb9357983e2adc8778c04a6a707049185351847e18aa9a7c553262549de0aa8114a4d707844434f4f81de045210ac77b0fa609da058d34f24d602c410a935124192236615853f24ed08569a7926b016201f46129351181e1c247a78c290c5e46cc8d6815b180a1b6c10a8c2b26a62fdc33f888d0ea622949829345183e48ce2fd91e58cbe48ca10acf4f042946ce391871f236546b68f291aca6a7116c2a1859c9e9f02c4935934f26a201f461285090e7e18ac9a28c2b037e3d3c2cd845b0a522fdc331935311421dc460293558dc21d1a9a9d2fd181d4d469a3850118521d5461581bf0a7e166a9a7c55324d54d363328746a69708ac10e886ea5fb4b9c591526b984a4bf4607870918321534591868124d54d26378920aa5fb02c497e93478e224d1a989d31318314d1e03e85050e7e48ec39d53458de219bc29f874ca68719cc3a6534188b610f299fc4e30e7d4cee142832ca3d706ec8f553398b66127c4178852a627309433f8c250e061534935c759247d22361a9834117cd02c6058888d0a8e153460c854f181e49dc935853f0e224cf2984c249262522369848c25111a30a437e8b230b4a154c1ad92b30eaa228c615853f180a147c1a183410db611ec5bf8be7050a4ba299bcc2b264314fc28f53138e8e4abc194526b890a147c293858f24d54c2644692fda5e630628f2c72123c94bce3ae8c28a5831314289488da58230ac6128b230d021c0c44652758ce649d2960c0b1184a2c8c4be897925220d6c95988a5260a119c22d808317ee198c2a98c050dc214d49608c1f07460e4c2d991d10bee163c39f52c18dda188439c873f0d924af62c7851ea52714f428f52918eb23062947c22724c54a063758738a4f708f4315526f8a7e3062911c4850a4e1b4c27080f91f0102c605892230a8e153460c84850a3e149c29f8c2b0eaa30a438884ff24d7136c92cc0f30255488e91180b0a4a31dec3e982788913136426b84890255493e2a89276a4472c8c61287030d02488c61492438eaa48fe4468c2aa4472c8c1ad8c25256622843b887030d0222349118c2aa4771bb43155233872616ca911cc050e221d643708c1909fe1cec3768539183e224e32e8746816302c44498c2aa41b153c60740b181620852445c2490659047e11e862e8163303c2a780b1164648342fb873f06b6309495988a524da303c3408759111630641d2811ea41b2c8c058835b184a4acc45292b7181e1a0438485d9074a49b43ac8c19023f047c13880af268209aa8b2c37b0779224e612889316453d760a29262913f1dac3b740b1964630944be80b111271a04607854f184a1c24446c34117ce487c55b488b8eae4cfa443c6e7266d220e02291649103011499d487f8dce483243ec04726711d0600b87409073169441c487788ea4bca2e5c5a70b9521ce341926a90e30f3c92847738cce1dca437c5a52641177636485dc90db05e47ae486b8b4a4bf2432c2992625215e01992bc8cfb19f4940484d811a48ea2d9c5a30b6517662d285d883cb00cc0f241e78066079a0f1c03303c50e5e01a8396872b00d41ca4399806a0e62052c02f0149048e0208122821b00c408640b3807e02ca102c0430409081e02182068407010c10141e9806607a21d6c04507590ebe02283ae875701141d543b1808a0ec22edc5a50bb51e76449879c9053224c4144849912621323c0c89f0f0120ce44f88569047227c41947e1913e1f82403c86f100d1ed643787b48fa321bc3e8481190de208a407c86f10211db6441876c9007220c40741c9900607223f4c8030fd11f7e40187de8f8f200c3e347ab90061eaa3d2c8030f4920ee424883a905f2124417481f9092207a3d4c8490f51) (ReplayFast.packedGroup 6 0x43b2a10c00702ae054481f943303aa3eec0ae8077077e50f4a13845d081e50848869115093a32dc3af8cc2a87b142c39783b1081e10541d4543982a240fca19815d220201f403083bf08ca162428491170c5e12dc2ea910f0bce43b40f4c2cd038e081a003c15702a240fca1981d51f7603940ae910100ee01f41df9429221e0f04886943907360e8ca0580290b5e4384154837703d2001c25b91170b120ec6285861908f1001e4058007287617541d841e99d5201841df87af03d225d412c858f21e21a8c23c543b80be015c02787950ed6048c0e382c72875001e02f8061000a001c0f387af10161e541d881230baa0b1c166943b842243b2a1cd429221e0f048869437881625d2a1ac37b22ca18341cf5433a49a50a621494328f1f1e1c3c741d582ba01dc28081d5285150be1bd839a83ab055ca17910d03aa4444205840f12e950ce2169431222d0756a17910d0a0a054481f806900e201f41df8dbb07860f4488791190982132c262837b0776445ca09924b0c5e1b4c3438f710ca6024c0ea802b01f2067c848543183523d32a17c50500fa0efc1e683c1079244648879111285b0eec22e862ea8530efca159429284e4442a14c3bf07860f24a14910ea8570efc88c924d079a50a61db839b2219509e23c94258d460dd2a11c08501655086209841722220f24886541f899a50760d4903ea8371cd41ba5419879244441e08429221d505e2df839ea82b04547dd54138b860e7aa08c6cf0d8e0bb2a07c71305d14a2601e9288a81b0f3c2bd80c9259d502e2e383a2a813121426d54078dca1b9c36c8bb088a700c401a80331fa11136226805d08a550161e78e32902f38946f285d71c7518263bd88170c114cce99984daa6fb1b8c9be54038d961b4426d516587aa4592a00c39f0839143e1a0850ea4130a6490453ff82ae04629fec8a327e14fee0ad850d00f6070a287c5530a1d4fe623e8780a733028c0c241db850e076c158450f8a52155c9fc8d0119da1c1419f8bd9273202c4090850ea7331c1414c835d27320c3c38982eb0236143a9fcc5570a521d6466b8705067e2f0c57c93b7111e47b49f88b5ca6c313949b053f781aa02b29fac14d02614fce06680aca7e30d6c9f7c6830ea54fb60cd8f4ca7d71f6415653b582160ab2287ccd109ca11f428786e902164ed29d2c6e127494e8e23e93a2a7d31b849a653c18cbe4f029f3c5a30dca4ba29f2cbc319e6078457c53e389da139466753c58e264f129f0c0f302594f7e14c86d2a707138c9c153c58dde4f129eec1d927b70e0c1d453d98146042c0c153d38dd24f4a934c68324d14f4e9e98baea7af1a2438a83bb0ba54f560f086e70b694f4e3728bcaa7a31d6465d53cf8eb231729e6c6ed07514f2e17982eaa7930c3c375873a8dfb1bf497453c78536083a9e2c3090e754f0e31c8746a7830e4c2dd53bf866a1b4a954c201255120a641488a0a77b13fc9d553bb8e2a1b4a9c0c68927014ee637a920aa6e71bb49b953b78dc64d329dac4a3276720a441a53b1811600aa9d7c67f272a228c91753758dda4dd29d6c70f273d4eae388939ea7531b8c3a353a78dda1cea9d2c6630e8d4e8e09093a189d212ea9c2c28b270918d637186350f594e7e37783170e7518d631a8746a73b1c2c3868ce4a737052c09553998eba345a946d2b3251a1f929cbc70b04021f943f3c7e705a54e562d2870b25d14e4e3aa875919fd4e460c3818b20e51b5e36b86e1199d4e363c0888ea70f020403e8514a6d74dac25d450f88fa143a9c2c28317214de61458326a6bb0544098535781aa10829aac7df0d794ab603c807d03850ce60b3816506724ab299ec07708f14cde0b183269f0b42140c78f84a523053409552238f261de24bec671073d223623e849e85270a4c369474f811e029a2e5c159010502c62e580b1252225f43a7854f181e4bcc446474f92fa1b0c2e59291266e4a442e5897d0d8602c49498bf70d7e1d5461486ed183e301432e853507264cf427184ff2446303c33b874f27094cf63768c1f180a1b0c9498bf7072614d432e86ef16fe1b5499e8c0f08fa4df299ec6ed183e3014361929317ee0e4c3778b7f0d7e136c26b80e90be6042c80452238dda307c32e85a30dde2dfc60286d50d86172c27f8c0f0e0a11f49bc497d81624a444be854f2446303a4bec5cb12fa30ac9a78bf70a7e1d341a1866f26ae2dfa906c3930a6e47424bec5cb01624a444be89790eaa30a4387933d26ba02c4344897912fa4a442e5870f180a16a49068c0f09c64e349c78bf70a6a198c23e87050e1e4e1c60f9373074a4d529c7c45b0a7a16729c6c70f267a07049a98f8f0c2e1ce29b9c70f26e5483624284ff0da6136c906873aa6bb4d7439d5355897220d43b89354a71722649c4c7a303014e061dd843ca5e71a2436186bf0776174c39784d6a4471c5491145cb9832153405892910b521d643ae8c2b18521c3c375868924ea2fdc602852b2446303c38284e5270e172a911c5a9090a0eec91184d68b97307c337860d2702482c2e586d306fa0e6a948d29125e6154c60c52f38eb230ac37592f297032e0425d52918aa64a429c1c5f70e6d4a4660c80b1252230ac3448547180a1d74614870f24ea2fdc2958557181e1c142729383183e4e1e1c9865f270b1b9423e849f105a209c98288230b6612e42fb83a50ba5)))) (q (q (ReplayFast.packedGroup 6 0x4434a05942706f6443c1e194372221018600190e1047200ec13884d32226001c1e083c9221e444491e80d31e9a506c1e0910f09a6444c00383bf00c21442059c0f90da501862699113098a1334a0e9116809f000c87084d32226001c1df8dbb009e44341e683c12232443c03081130472009407782c3010f17140fa40618e52132c288404f800643842699113000e0efc6dd82c1022a009c1cf839b0b8e172488c924d01de0f4426591110017116c2864003800e02cc7dd878504b20184005800301663eec170823321da071c3c482a503c61edc1c385c3221a0f24888805d00ae013c04380a5070a0e3c00680e328751e2600381188f0b044c0769090870f170c886800b04b2000c0598fbb05c208cc87681c7000e015c02780610f121e143d9885703ca0a941c3811501c603b43b580872121170e0058259000602cc7dd82e1046643b40e3800700ba01841df81130232009c07682a5073642440f183ef010e1ecc3f742e18072001c1df80830032044a059c00b0006096404c8007077e03fc4ba82e121da071ca0a910d200a170c7a6808504ca02cc91e8083221e00741e1878e81670174030823f22020aa40f192cb0165170e2699113000e0efc0239289284244441e1910f06f60e7c31085c2a843163c20585150c4a11e2a0ac3c10792443c88894152841506611f8374a82b000c00582e121da071c12c805d00ae013c030808504ca50b442b81e502020e1c1c7876d0fdf1e2405242e189a6444c00383bf009608cc0418015200a0f041e49419221e444488b85e7077a13342169431207d002e9269119079a44341bd83d1222207642699113000e0efc1cf839b0ce21734376845b0a29000e0ec84d32226001c1df8003223249341e883cd222244341bd839f073619c423885cd0dda1452001c00b1f76000c88683c92222034c7a680850782443c03c825909a6444c003805d077e0b841c780a50f121e143d987ef0012039442b903f0552133488087350a210b86001910d079244440698f4d010a096402e8057009e018417081e5282a1ebc3d980e30ed61e241c280a485c3000c88683c1221e01e4170542d80ba1ebc3c69422a82b0f24888825900ba01840f287b30f1202941c2943a8017000c88683c92222034c0058f4c8fdf0f048878057009e0e1c3b582e1838a071c87685e7041d002e003811301d603b481f819b21210016255850c800701e412c800700c20efc0058003000a02140438f4d2122034c88883c3221e0dec1cf85af03ca1ebc3d887950fda0b843c5c0ed02250b8626991130132017c0308fbb12ea0b84a1c85c3877e0dec1cd84d32226001c29e851485c3134c889800700be0efc15282a922021cd41908511058e12ac2668123207d0b7616e82d90da5002e005825909a6444c003805f00ba01841df839f0746009c1bd83ef221e02941e1878922221fbc23885150e361cd48808305054a0aa4a0a400b80f2096402e80610b5e170c17083ef014a1e243c587b3104a07940e280090016071c876942d0ab211c48888693089950b62699113000e0efc6dd942d0a1a40fc261943c85c30efc1cd837b221e0b841e18f4d01a64442170c3bf0b5e0e6c1be83770052009c2e18079013209c42699113000e36ec05780e1286640fca1d81c721da50f4a1f8511099e1b4c1709264a87f13fc394812f05c21b4aa1ec50d0a2a133c30686d305c20842a1dc2590132134c889800700be015c0278061077e07943d787b10ed61fb40898fbb12ea04042c7851528731c6c39a8305220150ce2d7825900c250cc0f287af000e015c02783bf0736009c1bb81130ed603947dd543384e2026405780e100f2134c88981c50012002c0e390ed285a50a62c49428a85b134c889800700be01841df850d0a2a12ac38d87350c1a50ec88082110fd60b1c18154298352445aa13c5c7073d50862168f4c8f1f4444205839a89a70f14887804d079644341e7911107a64464003805d085a3d3426983ef081e117c7549289010a08cc11c823d21da4384878826504b2508c3c780a489a70f1488783cb221a07561df942e800f001c88983cf22220f148878429085a445c7a6941d000e444c1e2910f07a6446426983cb221a0f3c88883bf00ee0dec0ea94210816103ca1344d389a6001c88983cb221a0f14887837b079e44441e9911900fa0efc8b284290736103c205942d0e22136ca13c14b12e9134e269903f000e444c1e2910f079e50a488844d38d921b440039113079644341e2910f07a644640a784d301ee45942f382e90265508623c860b07391eee04680a883ab001c88983cb221a0f14887837b079e44441df845b0735001e03083bf02a205740ab903f22023eec0ea800722220f0c1e483d1221e443488c91650772179c2ea90ed059a0e7c2d785c721c20aa40e381e7040e1ee43d7400782ba054481f8077077e50cc00394270f76054481f9433077e116c2c4940b222e44341e0910f085a50c23ddd439000e055c0ea8fbb00ee0efca1087bb08b611942c78509222a50f424e910d0736008c054543d99661d6c6585439800e054481f943302ba01dc1df85af2872509ea13903f081e44341e09429221d50e603e84650a1218c23ddc1571f76057488090e10552054481f943300fa01841df942108ca16242849439222e18bc3dd84b70f62443c0f385e7038e) (q (ReplayFast.packedGroup 6 0x2449454d8d9b5a15ec6d54d2d9c2a34b46fe8ddf1b1a08ac01780c1028a4b8a709ce130aca383aa69c0bb1aa153462fe8cc0a9730b2417f4ca18b525344a5c8393194a17e465054d18bfe17ec64f839319913886a688e21079238ca98bd4d3262e3762a70c08b0169537e94287250fe20c12a6ec1570a29536e06580bd1aa153661ef839e85df169c2d48ceb05de3382a6bc14b01d6044aa6ac2cd16e9534e112821f1b9553461e883cd1c31533e06080c91a65533620b83a0857f193421e41f5857e07d26edcddb1bf2086c6f44ddb8452087c6ed44c587b2131271cce391b86371c2b08dc09c7338e471685651c6138e62bd85691c71532e6ba857b1ae153260ae83d90a29531e6de816b1b5153162c9874ca98735a424d8e08a983054c08c54bf864e52f60bf94bb8f461ff2a5cc5a70b52333c665ccc50bf2332aa5bcc8118fa17ec63d54b581da045a0fac5a70b5a07d2a59ce050e4a38da67cd4b319e217fc67c54b38bf617f467954b1a42a1f52700ce011bfe0fec69554af803e02a2a56c5b11b7952ae0639250a95301140208d90995f169c2d48caf0bf632b2a53c6c70d9a137421484daa943528438f87211c05528670387231c75525ea508dc5292e370aa50d4a10af615d471b54a19c5e15c4716549fa93e528299cc65f07264ce2a52c57f1c31528e2d385ab073d52866e085791b8513162d485ab098a0ef2a4fc57d0afe38b2a4ec40b29370f741ce5499859a360aa4bc56d1b81521601c9484a92b055408c54938b4e16a4036806b0c555246a488d3702ee35e2a48c17902f6346aa47cdcd0b6237faa43ce3f02de521a206c0d90819523671986931bf1522e31186a4a5bb1b1c36083e525b907d611b81f49c531b9c2d882aa850f36e46d982a91ab9091e7148e390962366a0ffc22f041d072612381ff03ba0a1c0e4548982020a2415654879b6238fc0bc817b1afe34eca42c0ed011a4a2aa41c5a70b52520603f807d0c5551fe360874ca4ff0f6c93f477f8efe13d2a3ec151099a51ee1ec8510a4ff08cc93f547986f60e7a403c807108151de1188210a8eb072c0f8547385321c5c17553138bea4c4c2e95471875208e4905546f82ae0442a36c0d701be10829abc0dd26ad51ae336845d08821fbc21154699eae41240d39116a8cf033c9b154658d421a6c32954638a7a148aa30c25104a6479aa2fc59f037e0704a2d862328bb1ab41b9873ea8b748c404186250e7d516622e9380a8af08dc0fc54558d0a183c35254538e260baaa28d4510e7e141c28486afa5861ab635786470d59514623b858908ea48c439f544f8cda11bc352544d829a04b28f4c6d10a2e14748f4833ca8971bac93a544982424122a23c14f02615116419888ea887121426b544187761c5426b543f8e264f7a923c5a9248d50f6307930aa877154492d5439841e0ba2a1bc551252550ce30586850d4950c643387bea7931c4c9e4542f8b661004a16c81f10a5480e1d183e1240550ae11c81f8a8530f841d1542185e6138c39d541f85221b4aa0ec2450649506e22d841ca4030d6490054198aa2135aa0bc3170e7d50562fc85b2a827046c175540b8e260c2492b485f8f3633e23f4c7e50402217c3f482d68363185c0d885f4a6674b2c0a8812d1f02130c16f924ca64b18941068082a59703d407b924ca5130374992524d8e5e1ca43694127804a007c0939332a21b03bc3c4507d8552078a802c12f10af03dc07a86d28fdf022c06680b48f67008406780b48f33191c210478f8836194a3c4c15302251e161f284790d2f1a7434b865285870f8433682c285c31cd417085df8cd218b22e4c58f0d55171637a83a88b8720543cc452d81fe0aa424d82c51755134e022804120f9081610287ae8983037c23c440d882611e21c3c64708450e161c284f109da2b721c2cae709ca2bc2177c5f919cd0b9e2fc839685c31cd431741d58522503a030c4150ca5002e1118033008204ec942400785de1b2c1734003877e000c878800b01be44441e183c9221e44341bd839b09a6444c00381d50b0601820eac3bf000643c400580df22220f2488683d122320f0c887837b282e035c2114007800643c400580df22220f0c88784d32226001c1df8061098a1432030d117000643c400580df22220f2488680d11e9a0f4488c83c3221e134c88984430bbe507c8b2400b800643c4005910d079a0f2488c9111009f08f4351827e8017000c8788007007a002c88883c307a2443c88c823d2479002e01e800321e2001c1df804f001608f4041804b21da0efc2699113003a504c024903f222a001c1cd840d00c2143428a87110e9a1cd41779101059a2594025804905e60b34177896f0a5a261a030c0471e9a0124a14903e8017013c2699113000e0efc92681d500161314260851e809f134c8898007077e163c20583a30a1a145423c86192855000e1df80031d52013c030910f078244341e19111081e0364138800707360074a0c928880c3000c75484d322260e1426284cd222e40fc17080031d52013c003803700c10e160018ea9009e09c42699113000e0efca0d851085c30334a1842c38b7e0e72102c7b90409018691e823f04e20dd2027c3bf223249341e883cd22224434207942e80070efc04c804f0006446492683d1079a4444886837b286e0e6a001c04f0006438404c83bf00c2) (ReplayFast.packedGroup 6 0x97a978c47525e156f61429336a83b0a14a0e55998dce1fec3fc93050fb216d439082aaa9a317fca685519847a5662a06c5a52a314c96311932487630f9c1d8439587960e52000c045000106c636581b0a747051ca0651eb8a6247aa1bfc04d06fd2236370888c8f57153c3d552018a9e4802093c071024d1fa638587e8a3671c349d151ada36646b29a3c07f268d5596145956489f70f4c27d52d780924b5a20ac41308290eb61e683ac8393168c0e4507d844641f2170c3e705c1143e2a3850ea71f154c9c743b38aa60ecaaddc757272556e61ef851090e3032c43840878472021aa92c14b2a4954162c49504aa8308fcaa0550387c2540aa9fc2332a7d075618481d4a86719a4a1954238172508aadbc53927d156d611a81f2a6971c0c9a553218aa64c82437c70310dd21ae381886a90cb1c4c43255b382a61e2aa3cc3d528f156c61ef94a293eb072c4fa485d80762172ab2c245069a0c927b9c18f03263dca14bc2972ac956be0fd82e8ab5b54c42e955ab8de249d2ad4c1cb041d569e30c86ed2615569620986aaab471c5c2fa55a187ce1452acfc6c90a494b1e11d92c6ab3b08d40f8555187ca1a8c11e8630900f4bdc3f182d289ef15b440344f3873655441cf405f89e6017c27b559b81b202b2accd2c30c5d565e020813d0ef94ee60f893b903e5565637685cc89f7052439284faab27035c3e6559181a24d8aac7c64f088d563606e81c2ab17036420987baab13056c0e1528982b64a22ac2c01d073d560e0f98029284d55fe38884e0a45b08f4916557d812a194a027c0df009d55be06e8478aacb0a5401555638d0e557e3368652aa27479c96dc16500554b5e0a692da85af0a2c16b92d70649201e1e4849707f20e564038394a86b19b47b893a781a221f2446c53511194e36375934ea6234ea4141938ca09f1b0c364873aa01f136438885dd09ad025eaaf8097197e14a4ab3900f209e147a807c557201d413e242900faade55924bec3370ca5025eaaf85290a72025c28f848519b6153caaf957d0a7214a4ab980970a46147c5248537192e122c4be8077209e1214abb8cdb253640647cd849709d212c48048d03201e50d4aae504f8a7205f424c810b178e0d9419f87cd18c20d4c77040978a52557c29c8537192e025c68185572ade3f4e3ad8d00812f151caaf85390a6e325c29481b52b0a05340ac855719b655bc680867b2a26025c24595610a4a05843d58c1d05324c4204bc1b50a52557c29c85472afa14dc64b95850aae336cab78d010cf6544c0ac80772ae64a6c956904f086210bc04b93a7073d025e29485390e0a14dc64b80971fa6029c21247ab8f5648027e9c53915fa487c630833f0a7214dc64b8afd0ce233dc5e381f9021607847e984971fa1544e3899513183a1eae3d588a9245d025e20a84250c96025c57e8167243e318220ac415011a4aaca84504fab0a155c0ac80772536413cabf9563083a107c0458647088155fe94d958500ee05642ab904f19b6151c0da839f0ce21bb421187ef08821a2467e8b6106b64acc45387a92b06544e36487130a4a30740b09200a09f544cabf904f2ac603a4a1a873ca09f02348278524ab0f183c39f558594924a6c95681c329fe033c06e957f070e1102ac1c1590e7525f694d92ad038653fc06e897caaef0534abb812d2b03123428f497d883e25f4211557f883e108c3389478aafb4fecabdc52923fd557e297955eaad30a641ae9568a82b195ca0a55798b56169c03f839eaaef0534a7693e10a49557e299955eaaeb0c1c92b557382a6044c3c5957181e21492ab0c023004e122c0b48524aabf14a42988c832abe147c2ab95612adf19b4343845d249351ac20e837b24920ef4a199478aadb03543e6555f890a4fec36486c306de1cecaaf556b9dca05f48005569861e0baaab3c53b0a7231e2ab2c7571975558e053841eaac31d7c668555f8eba334aaaec6c90d861cdaaadd285108213e2aacc43f22ca1a242215557aa6210f2aaac08100fa1432aa9c72505522eea059c0fb0165554633885ccaa5f0de4a974203838e080aaa7c3d9010555362c881c2aa970aa41825549803e02d2aa3c59102b614523cac7950245170e09185c3075d55160ad94feaa87007c0534807900e13d2aa0c15d0e6a0c82a9fc5e7042154f61f0839eaa770f6c1de55398d1a115aa9bc15d0e6a0f9c288553581aa02a2a99c0d5014d54c61bd83d5073554be1e183aaaa5b08fc041552b8c3219a4353552990ae04b2a93c2df05ca1b4aa92c0eb0259548e11c923caa4303b4a74551f801e005c0415515aa2a044aa8ec0ef0225546e03b807b0a29546697b88592531545e08a9515a4aa03baa89c7110e1e0ef2a88c23f0c59543e2338f8eaa1b088c019814501922202a85c2bb10b554260478652aa0f1324a80550587c60544264850caa07171c1ce542787c2509aa3ac22d28e90eb61bc85d7075954060a893e0a9ff00dc06a8082a9fb10cc32954fb87820de41d58395100a2032a7cc37d074153de3349314a9eb10e432954f380fa01fc2f3862ea9730874a5c54f18b0e070aa77c151099204b2103c7bd040d53b626880f7025953ae0798f80a9d3055c089521780f6485a407c219038e079a000c80f250a00041d5522d81be48b2a73c03507964a12a72c4b11b39538e4248858a5c738ec2b28e409bbf))) (q (ReplayFast.packedGroup 6 0xd0462e429d9ad20d041a1829d18ba33cc57c8bc3021656ac64986bd8a6e10160518b52853b1bec6b4834306821b6c335840518b22b045c586f126d2042c93a85291866028c14e8c4d08fa13a425188271062208c3d28183030a153c9b8429d9ad21bc493a829c880b35a41a183410d7a14a42a08749080a2bd45df8c91014635ce0858b5382c6481c440d4bb030510166b4866b0df61b6c38d88810a162d4c274840502160a14b518d73022e009c01295ea880b24e455184051735222605186db094620b4418882f0f861e9444491fb04be06140ec8271036a17341ba85f705e61c9a5a9cd690cd62ed408584b916a522066b4866b053b169c38c84850da60a7414d95eb004605a468846bd9ad219ac9b4874d15ea1b0c5df82850216091437d86db0e3614940b094b506561ffc8ff850b19aa11f42748d730d7912e614286db06a247dc3fc882b0fb20ab4158872303b24f6c25444058cce028c122847d02c6481c2a787fb0ff21ff490f881d0f8620ac95d87a30c7a10148fd825f094612e40c080cb044204fc44056a7890a4822b52d57d02d15a8e36d847d09d24b663c092d8ad431984142941d03c25662b4ec285048a1bec2d1866103c21e0c35e93050f861f7c3ff93d525ea098415583250c0a180c06182fd06a20852b4dc32b2c334854425554785220c1c1744d698eaa1bec3ad8d69068e0d746308b610492058caa38cdb0a9e4fc4b0c88a0aa8f3404aa39643a3fe56be3fa8544aa8f34448ff85572b223dc42a24d698eaa56bc630833f16c22f1c08586fb0db61c6c1ad8d690a16336c23e84e90a9e3ff49f894b52982228c86091131056590a6b4cb6106b60cfc3ad8d011492291c38d84852d36551c185830d292a35a490486f70cd25a74b4fc6870d4d5a763348a49148e186c2138082aa8f1c6c1ba809729824a6c7ff8fed2a8e1c8c7fe569b86da09ec38c833f05321c6c17582e929ae04a40fe8fed2586482439086f70c36400aad7c7550eb6340437d8323068a0d4c14883072d3609c45b08afd0d060924903921f0ff6153c9368cdb04d21c64ad7569b82c60dd40da809715fa481c3fe87a30302028c3fa8c96ad33182c35352279c1a489a3b6d68b27d10fb63b683ecad2f042c44a882b0945594e2fd93d4a53319fc94c55d9aca62252aeac1f12baa5762b4ac22f04fd5a4ea1483a307ba1aa2b48d5cb0a495a3eacd95e90d555a36335874cad174abc90241ed8b8a07b2b44c2b70da55a1eab38537192d56b635d84a68f5f0954329428f82c23442146c6850c1656b490541e3851e0a343b587af03c55a16a1483a307ba1a92b41c20125311ae68f986b8ac8705bcb2156818e2e0d9ab3fc22d041d59f604280b9014959ee1ef8514acf31b0c2705435a86a1fd2b3bc0f305d959d60b38165251559ce37883a8900f0a2c40356718de649d2b37c48d02d11ae635c92f6acdb19b422e8422acd73de483a818f222959a622e8420accf0f741d1566587be0e8ab31c4bf0a15171601e803b075107b60f685c4acc3033c43e46ff88fa1bfab2fc46f0cda14f421146fd8b4a1bf2b2ec5c70841596ea8480aaacb354c4905565781460ccc77156178846585c212564585161b84b22565587a6556ab29c6e108fa1eda35cc6410d720c92b22c47d2c89502627f8711281159462d88396ac9f04b4175564d8d861492a61c1711d65383ea618e0eac970f2caad56498e1e174ab23c19b1f0d5916386922aac8705ac2515641809601342fa563f83b2075a33ec2010cf958f60e582ecac7700c401a84a68f6f16943db563980ee52bab1bc0ef022d58d62a98522ac6702cc0b45631893644cab17c6610b65127e24f962d905e1eb2b15c4850da558a62a89442ac4f14040af562582c20caab11c01f0225588603f807d0c61587e1c184a6ac3b13a467647b78e124ba2006c7b70019586e1ef839aac2b44ec7ac81a9209517162e296150b9958668f98328a743008c01381688dff1bfc9d0561788d60e7ab0ac3e10735584e0f982c4ac2354c42e7560f89221e02b06c7a30305201e2d2880684bf028c333825eac173f8485581711d91582687e908d033e40eab03d04503523d4ab02cf55208e06a489b4f739ee6442481e81a91e953dce7b9906d032e3c7ab01d08f2212067c81e56019f1a3f1c0d48f04abff3ad472481a91ced57f60cb8f1cabf7116c22155f99a2e57de68685fb1a2557d62ff8d14abe71b2429355f19fce42bc0b88ece8833106432955ef8b4a1e02403c201100d57b638884daa16f42dc883816d1dad57a606b80acabcf191c20e5037abce57a40bc903683db07b401555ebab9e57541cd5037abd205cc8464975a06e25d40bc817b1cc957a67d0816f1f6d579e87d8fe702d642baaf2cff1216e05c476b55e38462083aaf0c0d90f99577e0a8812cabbb54c490583db28e11796a3a85e50b99494e92995db9f021382aecc62f0b9951c6a38862f24155756ae7808107c25752aebc20f000d57560f885ccaba7196c12f55d1a8c2224419e55cf875251c40f855cd8cda1a1c7b8843d0fde51e421055cb811a02aaae4c7550eae333a19cc66d0671571e64080a315cd57162fb95c384e21ab2245c48b0a3d27de2d489f725150cb68f9832c84df1a1c13755c18cd62b92adfc24325e91f9e10087e70bf61f92a1bc485286d50c613982432862) (q (ReplayFast.packedGroup 6 0x1246a1b86db069a1c041458323058e1d6c6538b0b0a6e559405187f90ffa1ffc3d188a902c62d4c0c08d112d820eccae593a11a260e6c33f93950ea6125424881931dd253ac7405389a7121ff2b5ac2c706bd5ac603c807706415a8e3ad8cecad0f1ddc12f52f78d5a54dc2cf48358eb60d3414587010db633b42a7847d0fae20d495d92f6ad0b11bc356449f8b460e4c24f5611ad82342260ac71509b50a760a5812e851b1b6c14e828d068e0ce4b08834106862f845598b79283a042c14287f90ffa1f643d182b103c2305437893690a5249d45f880a302c6060ab2cc24304e6097ab08c339053a5af29b6c53926d9420e090908283db19a437a81eca8b309240518273064a1ddcae953fdaaca091405186670ff620743e1825f23f609c40ec86ab075211241c18408a7d709249aa433986720d049f549698b5225a251cca3918b10d9e2e6874c86731d8419c85450eaa2d848ff836686730a349f5875516c20d9c3438a4714920ce468843678e02336c1b3854f25764ff29f5c28d053a0d7a9ddc68728692d6e00c8b5aa72703d40995355a55e0c9297bc8a32d6a4bda957d2af0e8d489e34293929fa71d5452443678fae336a146c29d051a0d9c3aa834118392d6e034811486cf0a341a083668fcf01dc13f47e18216406a2f7c3b707010d9e3f3876116b61c0436d8755178e2d8417b828302160d5c15687db0faa4adc3f096b905a633f40fd86850c160d9c91386bf0bdd1d863b08fd2a44f1174a1947e796b61f9a4b6c96d27511f9e380828d0eaa1d6c67b8bc71a020bdc141810b16c20d5c3f38cfd0b521a1491396870a8a3ffca4a91a2a44f2f1c67b955f15fa09440f081f7228e52547e74c1782b2070a5adc33f05192a4630586850cd24c4c54883668bdf19a430585ee952327d4b08496da7d622522f8d20b2a6217c225cc5a526a90a36146829d09721d6c60c4969890a4eea393c10b122d1736361851e89730a3439394590db60a2c3ad834315f22f0cab282f712da1fe2146c29d28b20a3433583430e4e1b6c2e68b79182e2acc142810b12d2305437893690a5212e458f49698bf6198448b45cd8df651641a187270db60a2c1a685cd15221c6c28586db176a2a8c23e84e9048a489a2e6c727069a0a2ca2c86db12d21734548c2f712da1fe4a0e91f7152125b63ec93b48b9b1bc4444866b06862e6c55182452aca1fec3e191fb03b234442e683a90c364e841cd49698e4e1bec1a6828d12d20bdc145896d19e22bd45ad941d162708043fc92ed05a525b617b828b2d422bdc3f38a9092d35164444828d06862f045df8b9b0bf648cc42588330fca2c4a444c54123fd179608594b0851b1c9c14e94590cd60d0c2f28b79050a1bec36d828d181611f427489690a5215045f8810b2d46168c3208c150e922224559496986862de44b4896d0d164da460a969d15650a361a18b790e2a2c7c1a89659051a2accb508c14acb31214b6245e5ad861a142d494590cd60d0c32982412d8e5a14378860b051a17942f7d6590bdd5a1638d850b0e4e0d3414586fb28b219ac36d96852d921fec3fc93052d62321466a839323ca1c7c8db56c9a4fa1c9ab63c5410fea59b413e874ead8b1a142d485412abe149404a96b384aa5aa60128168a367042c3c096b2a3430d645f04727853a2f841ac87272d511f8e0a895a08faf153c8d94727a8b21c9c62d8b2f053a2f841a18b8b05060bdc38086db04020b4c3f187d727693836051888582163992393c29d17c25164335834317160a0c17b87010db61c6c34296c30a16313423e84e91c1a468497b88850e4e17dc96656c3853a5b02146c66b0de20a32b60c4850aae5ab46885459a8b25a64b61829d2d815b0ea2c834b2d315b061a78b1e9633117458c56bf90ae04caa2cd699053a5164b5e871b0a161c04145875519b65ac43fc956515f9516614e94592d7b1d5460e5459ad320a2c3aa816328b233f419387fb0ff24adc9768b612d731c04b5c54598eaa1d6c68094592d7715148ff56b984021f9439082d2ad6f47cc3b893c3064951662ab9458ad331d5463053938cd25a623b0c71b0ec24e4a6fdc36d1bf55ac636d96b0ad6b18ec3a956b38faa0ab2b58c47d09d2383497456af85ee4ed2919c6db24655ab638a83bb288253ac27056ab8466084ab54c75b18b9096e12b825b10c559fe0a981c2ab9b1174ae6429d8eb60a72ae1c1cb2cfd54d632b827327aa51ae99192f4a7970234a9a4d69850a0ac248bc1e127aa20c675c82b0853b0a7448b8d6910620d0c1a08b8b14732b048778c329063245c6b488311ad2150433985af146b1a1c22e946b28f2107248bcd690db6245c51c8a3515f20d0c5e1810b2d3a43bca58847b192605842a08524922f245c6b4866b0e9a1b1436186bf0df6168c36d85250a3e05842a395c302160a14a5891ff15d611f427492f725d21e0441a87f90faa12ec19382ad02360d1c9e554b1850a09140f0832b29620ac2ae1cd690cd61d34361851f06861bec5518547243e1a0c58949179ad2150429486db2b86042c142891715a20e4c1a995bd0ff61fe4982882b0fb2479425487250559245e08582850db6078415889170fa9570e6b485410a520d0c36d8aa3173609149b895ab8ff6481a9b8c0a3072619849b853db86a650729b8d305103a1f0c8f2840904be17dc22495c29063) (ReplayFast.packedGroup 6 0x316c232868704de10f4ac880910d5a05a493f967698b71bd437986ef18a3343c3ad8d0c988b154c9494c379986333c2fd8cc897cb53446654b8f8bfa17e46874b3380fe01f4315873e958b5b0c63796cf133f5b0c6378b8f133e318cb618c6f0eaa31b44d0c61929ed267eb618c6f18d65b0c637875918b62684232899e93435b0c637865d158a14a462286e116661d1a4cfd6c318de1d6462d899f1342151c2a7945f09fe3142599cc3717ca1c1c5994c37ad8631bc3ac8c5b0cba2b142948c450dc2267c4d0830f264a51442fb96d32d8631bc3ac8c5b158a31148f2853d186d4c96b618c6f0eb2316c32e899f13424c94232945ea64b5b0c637875918b62b142948c450dc213fc62887050e8e2cce599888f23da4fc2562d6c318de2b14635c75518d92b16b618c6f158a2e3e3ac8c5a958b5b0c63796cf18d62e3c9de8c51133e2684562854f264a1674a2f81bf03823e3c28386250d5d4c96b618c6f188a14e42378475186e5b1c8e8956107352b16b6a8c6b171e0c5c4cf89a128a217dc30c8c63158a4c942c685890d460dd49e2835e958b5b0c6378c450cda30dc56291e525f656da992d6c318de311429c86e1264a5b4e40496bd912a1d1a992cc452d8631bc37085b323ca0e0c20e8c3698d75b0c4cf89a12d7a5b4c63584652dae1674a2f81bf0382141c99286aeadaf5b0c6378c450a725b549d4888f23da151c2a88c510e0a4fc459956d5ad8631bc3328ac4ada75b0c3ab8c6ead7b5b0c63796bd2d9f1d5c63556bd988a19b43348c372d7a318ab61d6d506862e3cb678c6d0dd65b0c3a656cfad9e1d6c63556cfadaa0d0c5c796d718b64da463196cf188a19ac3a686eb158a31b40f0866121de30dc842809916661bec12196d327e1095e12b8406adaf0d0c5c796d52d861d3437596d6ad875b549b48c63188a19ccb6156d58a8230dcb6a8c63188a0d0cb5e8b8eadab14fc62d96d52daf1d7463656d58a7e316cb6a875f18d55b5661b8529188a1864b63928703b20d0cad38b8f158a2f94374810b24360a0c3ec82b0ada72294b68c7c304c15b3e2a68c5b0a9e5ad462856cd887a5b2e1ec83bcad9302440b4552d87ca54b2b63c383072609b463156c5861e1c4c39d56c3958a43bc61b56bda1de2b12b5cc5f723c95ad62429320ad5f04c4095871110ad5a7633596878dd61d32b34c73309861b4ab29c1530221594605580ad2b9657a49fb801f00ee045481b56139d4e05f47dc521b8146199c90d561188ba1072ae2c01f2b3301dc08a54bbab261ab210cd28728ea17b20f3c21903cd50263309652a7fb0f34b28426f88ca09ba093c069024d4f0637293c0a5331c0c94c53d58aa25022993c66d2cd1479637291e4a63f19849ea452d85e614b2988c6e326214bde03c8630a44719849ea81e1263d47ae33686a69cf339e489b8fc702fa3ad2589c28b16261252842c46f084537ee339854106cd2c6629c8537191d2bce09090848b8b19bc2e24a098c16173a4b4c1630e0252ec8f547778eee47ea38ec551090a47fca20858f27011c06145834b266d1b6e889818f1eed1256145932689071c5436d437b86f60e7219cc68708810036019800d101d0bee9f9844285f3168c32f86830492218a16ad3dd23f5079600681e4857b048457941818eba0602102c3a510d5060610282a506720af43aa8cbf057a1d5419c8ae92aca1fec95b875b19a21a1c2a98465087a0e940c086d90e3a331c43594331999060619c8755057a1c043ad8cd115d211943438553087a0e94ab287f925da1fec95b834d05160b1c0c082d5024232d4a1b96c1190633344b495c510d506063aa8339057a1d6c6688687087a0e9457495650ffa1e8c3fd92b7260a1fe45028a090e020a2c17d82f90e4221ac66683bb286632d466395cd0b4619842d98c8325d20e3c4b480a308f6120c293851f02c214a40c08183018e488c0864205867212520f3c1c7040a079a36ec66b260d0ce63ad875d057a0d0c19c86d50db21b7437e88358a7e2ea237ed3690e9a19ac5e543398eb61d7415e86fd08f60ce49908cba86730d0c3ae82bd051619ac9908ba915be559419c8cb70de24da493a852918f21a1c9fe46fd8eb61d7415e86fd19761bf41a1875b057a14fc9b48cc313fa27e4572969d175d1bf61a1875d057a0d34380828b0cd620d45d48adf05ee559419c87f9196e4ba437e8b19244e32e241ac53f10692c661b18dfa8db70eec270433983c21984acc42bd857a1d7419c44918d0e2c6215ec755057a1b6c1a68701051614fc1a1936915224c84b1a847b02c20c9c3ad87f90fb24ba42d1849117952a4629f866b106b1d343619320857b0af441a8a91057a0c8c16384650aa61a1c137843d0d5a0f6c1af92f7037e070405a80232a3e184c1de52f7a5ee0dd2548c2bd092a0db41b8827b04fa1c6c16384650aa61a1c9c7826f0b3e10f4ac880b528f60f6429380230042055c36186d10d920ef454896129dd31194740c5530b390af615e849586460d12248c6db05165aba15ec4910db60d3414582c7057a0dc43438494857b124417082bc92d30914b43956485c31194688959104dd0af62488e810aa20dd415e82b5062625a41704e8186465ad224ad4370aa2119468893072d821ab421e81610cd217dc1d283270ff64c1495b886b19464794b0842e188ca4c1c35682e10b3d))))) (q (q (q (ReplayFast.packedGroup 6 0x4e2e9c596dc99ff340c51f8a4302ca059c94583370eae558c67f56ebadc22bec64a95cb014639fab74cc1b02c25b8466c889d0a9e048483b851920ea5ba467f867b0f5606d40bd81791cfe3e5419f959310b60dd2b74d6e120ea1a1c51f8a4302ca059c9458341066e340caaf853b19295b9e12c9050adcb08047615657adc22bec64a95cb2cad5b8eadb8cbcadc30d6c5af4fb59f6a3edc1328f04adbf1ba408582b0adbb14ec33193a8adb7023401556d9a56e4a62b6bc1e3007600e416255a58ad246fa919cf53034e4112611cc23182531ae615818118e5308e0c08c5696a31974a684ae98d0a4c4a56dc66d0d561084047c08f12f50ca60b1834f04920ca2238c53d0de6109423887cc9093073412a47e382c60caa37ac66d08de1bce29e841c8ddf193c336808f12f656922dac2431469100640888ac83c7078c3aa81e30eb61bcc200833f0dea153c2a386ef0d8631ccb6b8b6d0d8610042a3852702c2147c2948353109216d45a881e3184648cc635884b0d76485444546f59092078c5a884010a9a0a342a386f50dde1b0c12587e307662ba2424c33f16a210042a386c303c61534146854f0de6315c125818118261d6c676868708ca09bc21e809102d203cc37a86ef0d8a1afc18382ed2b2249fc35645b58802151c36181e316a2153414692930de616d43ad8ca68b6b1bcc20085470d86078c5a8854d051a4a4c377854f191e1f8c6518c230d0e119421e83a5283221648f985b5187a481c56d45b59846078c37984010a8e1b0c5a8854d051a4a4c377854f191e1f8c651868708ca10f41d2941910b221241db824b04de02442fd89df13ba1bd436a86c52a262b6c12886610b6a07640eb927f05c21ab2b6bcced0fc6344aa0cc5fb10d54f0e2a48c568fc74f5ca20871d0fc6120a635cc2303c617ec5a884010a8e1b5436186bf24664ce442584e31066081426b4b5183c61d740f187550de632fc379840103c61bd437786c30a9e32d412583b30e3a1d6c6688ae985c211949e1826e952f31040c08bfe952b1a1c21e494784c2030c12e467789e20a32200c1e30de61004635875b0cee0cfc639467798d6100419f8ae903c6251c1468c230dea1bcc3618a95187a2b2c1c9824b0aa64e84ae580a307423bb2302c3b70879180e36186bf283110060f1875506a65b5c0f1894715d20a3437d8c230de6058c54b875b0ea618fc19487fb0ff21ff4982881d10561ea420091e516a22a545a2440183c61bec3a986770c7a18cc3ad894715d20a3461186f30daa17dc30186050e3e10045a8944f168910061c98537080e10042548c6f018a05dc08381af00824b3a54bd6d7114247cc90386f3152d5b5e0f186fb2a8f1a0c934c24906a21d4c45091f324d12d460f186fb0de64fc45b64ae983c61d5419f81e30df61bcc6258ae9243e1a0c5a854bb8eb63342635c75503c5316e33d86831699251e3ae81e383c61d644a34c458376061251ac5352b6e4dc444b49478dde28d44a38c6b18b6306c62286f516be1a0ca5d85472b99316e4a38c450d821bbc51a8c6b2ac6090422e866d1846078c32e86f50daa2d7c3419547068e0d74ae68c5f0a8e1d4c62d86b7083a14a49aa55478d7e1bbc37a86c12ac6117434395472dae49fc24856d78d7e551c0e8844101260cfc12a54bb8e0e1d4c1ab8b5e98d7311454ac66d0a7a11bc3618c6b0846107437a833f29764e84a9e49479846078c32e86ef0daa2a5419f8c4915ce5b4c4a38746952b308c0f1865d0daa2a5444b9376ad9f149c2c38524a6db2c941a68b36952b20749828c2303c6197462286d52dae4db41c993c1152a095c9b84a958dde2a541ad96d918465b3c0f156d9867e2b2212bc64304ad4db661181e30dde1b5419f8c3b0cba0d4c9b68b42adaf078c37796d2946b28d445056d586a60ca251ac7711846078c32e8c450dea1bbc36a87470a525b4c3368a34ada714e429d8c80ad17028c77555c982422c9262dc45d0d0e19b437a86c128f22a1622093a70fe9078e37986ef2d161bcc3778b6f03c633bc2a787050d06487c58641e38de61bd462281e3286e155c62d41e38dde1bcc5b78cd3150a2a046228c230dea0a9436a8ca903c633bc8ff8d110a8a119413783b30e3a0b849e1d36300f20be631686ac83c71a0c2d1870508fa153c9f8921f114a228c98282f925d24f048f283eb07d208940f14c458dde1bccb69833f18ea4f0c622884b0dde1bccb699215067e31d41a9926982c60ca2622d2690dde5b4c3798d170d86308cae4875f1a0647946228ca8a4d31bbcb6986f30d7e345c19f8c7518460d4c3478b6f049217e468a85f72daa1a2467785ed0e0a153c0fd92688f6b1ed43f855db8d861afcaed84d6a44b0a2c912927cada71d5c3778b6b2da61bbc611865d0de6572436a9676adab17dc2fc93d71a295726ae48cd2ada70cfc63856cf8cba1b549b656c7acee2daa9b5c28b02421c349b5568b867e31d2b3bc34f26d9534629a96d323c94f0e1248b6ea64b47cc3b893c3065131b6adb81632d15308e3778c6d0dea3314611833f1606319c687c9472b6d332e34f8652998f0114021929898df00c401a84a898db1d546114c6b8a7a1492631c4c90a15316e8ff95cd0a89308e37a86ef0de6343c6638c230eba0a32611c6c30aa6149c37a86f30dde343c19f8c690302308c36286bf060e) (q (ReplayFast.packedGroup 6 0x11c7b88ca4a423011c706804d087e1564033806d08f238d634384469c1b154c034806d0aae1432681c687009a011c9514ca58ebe26a2584c6eb26852996034806d0a21298e1ec83e3087922163079648841300eca91417f994a05fc10483410a9e33b2104c485041234440b281670a9a151c51b8a3b1a0232ec945828d16121bac388943f24221b4a104c7512d6a344419982088e3b3c2c0cb8fbc84133444a1b8ca71616572c051833f19a252d44428bd882ff3294681817f067e08221d9c049009a1382104c71d286e55ec91a87190a8e1d5458493d509fe0124a218d1107660edc0b0816714ca298c4e8820894cb1c644a68209aa260d741878e35041248ec39f4a638e32510c1d292531992298c5308a651c1a38d43768d04a5b307ec4325253adba219444b81fb2db14846904804d242148d638e8d1102ca1d5458493d50256053c9a35211853e4844904417f8a8e153451b8a3b1a2247fc0b281670a524a2c91a8bc31976045c146810b16121c44929885f02fe4b64979c3352c554b6605882830dc628ec51b86c52bb61bb41d283b719e600ac32e82512752225c44a92b70fb24a6415881fb2c7d05fe2a68d11178628ec0b38a3702ca4a2c8ff852902c25a9c3768cf30cba4ea444c87a306ba21940bf93e528ea06647e752539a221214b5692f32d4d48d624281e305261c44add4d039a06153c2a68cd69a07153c652923502ca32c429c8d0324a6045c5dc810b06663ffc0d581991f3251347e25253867e3292681cca5246a058429e8c8b0cc632c43708539067e2bbc5dc8d030e8d48d619f854728c6153c6458cb1177214d4b6e810b11322bbc3d180a3030a06340c152098d96494a71ac48506ba4824b3a95d09ae714f422d841e994b329463993cf194a31cc6b985290a7a153c62983b31a2205842a78c53188e1b8461c86631352269c4d289a30a8e1d1c44c87a31c6a2e440858e0d02fe31940da8755161213fc38886ed0b3e1cec23392309c6b153c71a8c52a41b1f945624e35a77a1d542f24e0d82165b7444c87a303060274050817f112a20ac44b93050dc2198c1c994d127824df4254822507a6077423f8481028e227a6b9d1ff1ae532966528d738a9e314a68bc3932d15342e1c99006994b5ad46524ccf8e320a6c3694ca58a9a3172638c75d0bc930a62b0911091170d4c9f891f911152f5e075939a964b0134aa74a4386b20d6c59245e58bca290c6384b098a9a03ea2f2c0fb0a9a179253bc0a3271248122f2cc2914ee12146678d17194a150429292752ce24da40b086d517ae342c2f28b089a2f333c6148a7707de155c6888b092b96028c1a18bd7296a33ae0858e70997b089ca554a7781f629dc65e8541194a14a4667834317ae042c2028b08997b03ec2ac850b19d64f8c667852f1c6a11f438293691a160d0ca038bd7050a042c96c4c2994ee03ea3e7c2270f9d2dae91a81ae948703ec3ac8a4294ef1d6468b4a75829e4f8212ec8a123e6228c3ec88a50f864c143308245050a1b9c0f0931f24fa09741558947056216ec1e682290f95290e1a08d1681f703ec02f46d78d02290a07dc0fb0a7e345c29e8ca50cc61b5c6678a752d8e31c253ac0fb0a7a143c5b58a75185214fc68b8ccf194a14a43838b092b6e028c447889923da1e8c53b810b067e2f5a53bc183030a063465e4a75999e329453b8a7506ba0cfcae88bd7296a2c24ae58e0c9a07042c051960d11312dae1ad8b6a81f7154c07d4cbda7e22daa64ac34d2c891f86085900681f7148c6818d1701f6333c6528cbd1ae631c40b38c95161103ee6818d17197a4a4c07d8ccf0a7235cc638833f17ae045c3f04d7386a631b45844d03997a122c9b48dfb199e0e84685920d194932f62a791ff19d5325629b80a301563bea62fc1891ef52f4e9fa8374978b1d6402f4afb8216405a31bc28502162204195405f8c6e340c5e9927517a618dc681854100be317c36186d503c61bc42928bc519ea32f40b0810b29622bea5e9cc9515f6028c02f8c5f197a14dc5e98d7317892f4e31b8bd296270f5c1de463795f6017c62f96e118da32f2204c70b1625100e2048637080533fe2d485a70c5933ee982931e983749d42a0964c97a70d0c6814b5f8e0a153c3a94a4386921254100931b04d128fe11c81f280bf28fc44791ed00bd28fe1a08d032dc62bea02fc05f16be1a0c5e98c1b00be5b845218a3f0e0a1d4c2a395d099b30a7c128833c9837017c1ae8c1b245e153c5e9cd1119b12906a84897a947b3b540b6910080bf0ccc1a08d0315f6017c19f8bc5147a0584b708cbd296a56dc29c810b11323ffc7e787a30a32060c8008259032e3f84ac88f0880bf0cfc0ec8afb178a017c17983411a0632f437195b7021622543ec82b280bf51d45e28a3d036a017c14c81652dc22bec17480070df21c6438b85f317a6336467d80770a9e19fc3e6875312ea22841a085290ee24edc6814a3d8682340c19b8a3d147e290c0b281672516558cadd4a3d82c22bec64a80a306820cfc6818bc50a764e2a02fcc1b02ca5b8457d8a41147a5ba425583411a0633fcb2b8665192a572cb75853b01460cfc2f9812b29d62f147328135029a053c77096dd02163aa476a805f0eae225c0dc82f5108220749d194e70811595e0b096e115f6340c67f8c952b9614ec05196570a320cfc7728bc50326) (ReplayFast.packedGroup 6 0x1a9497c8d531aa25c5634697138e3e1792a5cc58d29715c462d385a90d4649eab83c2db28ed12b621184acadfb38dc2588d96adb711f425356238d1618aaa63c6ab0c4d03eead880faa54752849514e218b4e51e2177c6cd0d8e137471382ef1c6d387e2d385ab299938761b88df09b2319342d386490b52189cb6386aa895b169c2d583a0873b169c2d583dd0739091e1238e1d095a12bc6c84e1d9c4a12dc6ca4e1b829a4f826dec04901e65b6a057c369015e36a61ee94a29abb35746e2817d1a41363e06e9588815f0da42d39479015d35ae94d94a2815f193405784409a9b169c2d5953c81f7528c1f08dc91b863704363864d0c921b04a4f80fa9a5f03b43ca42ef9c7e365c38f84b105dd1e56a51807f02250da669787951b520da4a908d6a8f2b363c6a68d2f0f2a386c2c581891b79386e70d8d8f9c3e19246c7841d008e0da46b596fd1b5238740ba97069b1f011c1b48d6b2dfa36a469787950b2a16247108dbc9a5f387c70e83691ad6588c6c7801f01da36a40b781751b7a34bc06e80a69b1f0da46b594d71b1e1e24a638dbcac47387cb1185a10f29588e70f83692ae635aa70fc3691ad6535cb888da90f2a588c6de85871c3e067c6c75711ac4636f41b495b31ad503ee39b86a50e3e1a3407d570f8d8e1b34b85c049009a13729d8c047276137861f1850c8f2b0da46b596231b7a054c3ca970b0a3236a40e180d5019e37846a6819b1b1d5c3606a81c2ae170da46b596232ae636f2b11c3691ad6535cb11570982ae0f8c28956239b1e531e1b48d6b030e063c6d48e091a9952e60a9958c99f3169c2d48cf8a94b588c053547f8826566a994c64928fd386e70f81a31a99386636685269c13011cb7e4b138b5216ac5894dff95d6028c6424dedaa42149a3cac3691ad61e546de8ded2b6636a26f6c6cd02c2149a6f0c153007201240759329109b033c0e147959c3e1e540c68da88cef13d433b84f88f2b0da46b580390326065c6c78d4d0092377a1b4c79506d25c241ba87951b7a05e470e94c72e1a34bc426851901e652923cac7952e1237b41b48dff0d8e193432486c11c321e54b868d2f01aa1b343248e1d2e1610746e8c58d0a3d1e56b868d2f01aa3744b848ded06d237fc0a086c70d9e0d9470492ad038607f40a6815b1bc20ba46c78e1b04c60b24a5c80e5163a2c7c3f584e50f295c360bb8dbd06ca05c46d4817d1c3a38243a885191c3d38662c985911c32386c39d86ab0d261c8c2f25709ae1234bc0bb83711b795c261b89593298d37461b48dff0b4e16b415282a903ee3742b6dc5ad0b5600dcb6d5707a7e634baa52ce1f0326363a3bec5a70b5a28fa1b4c369294a36f21b4c77d01ba0da47048c170b1a1d4470f54a5a94a1df40bb81791a5e562c70e54a586de36f46d494a503123532a52cdbd1b521df42188e21831a387a3bec36d1bda5c1c6f0803100865c2410d836f1b7a04fc70c8e210d261df441094a508a95c2e0b9817d1b521eec69757099c32032c05f80c51bda3534b068d2e9c430efc7105707846207f2710c5a70b5238641e78e211c361cd4a88408b811602dc05a560d811625eaa73c0bb018e352267ac64d0c925834a7386a699e733d42f2875d19e533d63ad875f19e9314698d8c50ae0b08cc8ec57038bf617e42f256ffadfe061c0c48d3e9b170b446c552bd8d9a162495e53a38d8e169c2d486c127461ce2b80c5a90b5a08bc1085499a93236e2b7fcd830336350ab7ec0390b5a16ac04880ed00555bee145824526a95be690a8886adef08cc10856f59b0e36742eb8d90a93352646da56f3ade636faa02d40507a60f447165405a80a38eaa4ec5a70b565272b79cdb50bae3722a3bc5a90b5a51da70bc4b12ab5374e70b85b11ba55bc66978d350936346ab77c2bb29295bb624d8d7ea5bf52b46e44b518dca2d426b2cd651be5103e11f86c70b4e16a4360935125be103ab75c7c704c1586698f961928395ba6a8f80a6adc70f9cb63532da65a5b860bb816d1ab55b6611f91d8ad8f08f467f4db38c9a19241b686aa9b0334846db82591b6535066c08d41031e367a996d32d1ab95ab61f38cfeace308bc0fe565780f601e467f564986ba0dd2b22cdf51baa096469b560d8b5216b4b06563f8466083ab06c27b041d103e32686490d550e76207839cabef16a42d584cd0779372e6e585b11bc156ee36386cf04f607f41b182e8aa9f193432492cc83ff16a42d681ff282152b6a568db2aa6b03cc42655238b16147a6b2cd65093637b2a73c23303f952ee2d385a9295701ec03c862aa87f169c2d695b485570a14373824503c24bd499782aaa80f37542d88e1ca7c7108c1d053a38e760f9c93d539ba94217926efc0f31bbd4e2e1f3862aa7131a241dd95a2a6fb090ca9a51d987ca33fa3b3d37d0afe15f48ec47638ec617943b28b8f1a291d8e3b187672bed4df6899857922594d0e325864f0d4d4c6e3aa87570bc94b26a5d8cd28ec31d84951c05f0ebe17923b0c75d0ec14a2e3ae828d0eaa32fa929c3e3259148ee87390fb04b23aca91ac28d00bd46e67ff91c7093646e2908c647088538368ff854f157d32963118625010511162228ca5132e5ad45328445194a265c706804d008e1bac21f858f0e9a191c22349a988b610fa222c9b5088a1d5c4d44445994a265c7068047009a1112652ce0d2422))) (q (ReplayFast.packedGroup 6 0x1b1c36685470732562426d43998d8e1b3c2d486c125360dfa0f4cd1d03d20e641d681a91a310eb60aa94671a410e660cf8d1e83d307a405783791a3a05546908059070634e41cc8d33019634a4b388d2509ee0eb42ac85870b1634dcb788d3507f212c41ca44f79a36347405783830d9e1b040ac815b287e34ac0ff96f11a460b1415494d4875b055469080b703850e6669c8399086234621cccd3903d2346c0578d1d02aa34841c18649017e02f46998d290b1a0e7469d839909ee0eb42128d370a5a16c4a1f8d228a5b02bc24e85a7196e14c463d44f7873a34ec68d86c70d9e1b040ac815b294e50fc69582c50e7a34d4aa98d22875b055469080b729e10e6605f8d331a720554690858d095612c469a815b1bc107a668e81551a42054c0f484ab096e12c469c8d350b160e6468c80bf1bc234ca1ccc1551a4202dc3668e0905b614920f4c0af06f234741c1864903d2108469980bf1a32382468f8399033e34e21ccc0cb1a5259c469281551a42347402c80b7015e0b6c69b84f707f234d42c583731a5607fc2b982cd17e10b6e0a994f083d3055469082db03d20e943268547088d0b6e0aa8d211a3a382468f819f03d352e469c4155818202ec0aa94cf1a3207a468e8431032634e20f4c0c102aa0b6ca67839d1a7602ec68c96711a4a10b469885d70732011c6ef81e8873302bc2d385a9007629342d88d2283d303040aa80bb1a32533c68f8431031a34e20aac1550f2906f63928d0682ab02ec0458caf05b616b42d395b51a8a00dc326844702aa541401b808b0b5a0b6c2d395b50176351465781550092353c057839d1ab216c402e80b70d9e1b046a981bd03d2351c11797070106352c0a5852d1a7907a605783790b620eb440687b1100a203c1cc82a5093617cc69e41bd85b61184231836d0176022c16d839d1ab21b1c360873d037a33e20aac0bb1a9e02bc16d839d1ab216c436386cd0b4e34fc0aa83e308c2354c26e84b1037a33520aac0bb1a7e02bc1bc82db073a35642d8805d016e169c2d481e91aa6529c25883ab19ba284c40685d7100a351c1cc9701045e126c0ff808302aa34f20f4c0bb1a7e02bc2d882db00b602dc2d385a91a5e351c1d685d71026293c3de92c703d2352a697c04b2e024b1c0ff4caf8176022c2148caf01760b6c04580af073a35642d685a72b6a35142d883d70852355cafb8d530aca354c6ac80af1a5e126ca6b8d3c9a5f169c2d48cb708ca330c97c8be4995f355c0c98d3e904b02bc1c18dd30bae372a1cec3e52e210da61bc83aa85b7031ca73972b019237c416d8193086237da16dcd891b7a10c46d2818d1bed07f6363864d0c921b0434787210d4e1ce42f240af86d256c41b485a70b5654f41b4839d0b4e16aca6680ae81f7169c2d68ddb2b6a4c5a057c0fb1a5e087c16d8d4d015e209407d821703f920964128ddb1b0e061c6d1818f2b22351a412d7071ac205dc69242db81f6353405781f502aa4c5c3c5947705b637740fa931728ee0b6c1128d85030e368207dcd4d06d20e7405785a70b5603ec41294cd02aa34d43c5816d1b59209607d8369073a169c2d58d750742105c6c68d3481f70da41ce949d015e06d4a4f83690b4e16ac07d839d06d25274a028d4d1ab635b4057814705e60da4a4e85a70b56528c1d0807f082e533c6578063104a113c699816d02ee36a2657c031006600bc6578d1a9adb5c9cb8394a89a5f35b46978d3a9adb0da470f839c9a9b0da41ce85a70b5635b46a68d7f299a34ea6bfc369073a35b46a686c70d821cf40579719293a50142d385ab074251e41f784171a6234d46998d2b008a1c942bd80c91afe535c68d80311c4135fe69880451a6a1b1c36684dd1a3a12c450f955a9adb35b4114822b044a37aca1f8dcc9adb381c11382231bf250fc6ec4d4d9a9a34be057836902ee05b46bf8d2f1b6135366a680af2e320da41ce949d280a363405780c1005e0da42d3816d28f252742d385ab29460e8403f83ef1b52388402294a929ae35b2710c063104a54e26d4cd710f1636aa6c6c177015d35360578369073a52746a681772995356e71083689a9b02bc1b4839d293a528c03f878b02da36321cec3691b520e72657cd2303ea34aa1cec3690b4e16ac324839d27c51e5606480c729a658346f8439d86d20e74a51807b015e1f343ca8daf02d635e23cac16f02f2356a2ffce3702f235d22fec6c70d8232bc39b8cb2873b55e43c5839c895b169c2d485ff0bfa293a1ced57902320aec6a68369073a193432484ad0f2a1aa2256c0af06d20e746a684ad02de5c52256c6c71a9a1b0439e8369073a36c46d584ad0bca1a446d2879592f6007c3ca5579aaf20da26a6cd4d06d1245e3738916ae57031c0608d28ae5312c43bf5727808a010c6f156fdadfa389ab8cc1472e2f051470154d38192534aa72ccb90bf632da6fec28d175137766d881871b39369e71d94e51c55362e6ee8d8b1bf912b66d68db10e4a369a07dc3ef074102be0578369095a36a407d4d6b8d1e1c842f244ad86d235ac1b49719095a1b342d385ab0b0e4a4c1d044adab62169c2d584ad2a7a5c5a256c0cf29c212b2b92c68d291912b632484acae2b192432686a525f238bc71f97151c6d5c8e1b2940eae431d5c60e571f8af2017a67cccf900bd5c7626d971b829a070ab8ccda906d15c5e6ac86490c9a) (q (ReplayFast.packedGroup 6 0x1a3c97a4bf1807600f433883a894a70d34b7d4a37a76e4bec8fa4a1b94361d5c3ac8a369437291c3af8a7a93a700f452e826d14f523ae477904d11d527263839224934f19cc01b803d0a82109248dc037007a1f8445e8d1712811f8601c803d12360e4c3f0491b807200dc47180a3021639ba478ce2923e9233e46787550eba291a467c05f0eb22a0a439c669075120962d192ea90273f0c758817121311ef60d1819b20911e567ab819f1e311d8e84893ed207d1cf62a594488e4b3f14a61909a8d3b447cb188fc48bfb0e4c0518eca8bd7410489c45e9828a3fba2e2c99b06f626ca2e1c6e5267116fe3a88e6489ef51ac98f43b5850a1ba429a86630769134e38c81e3052258aa25bc037007a35ca1dad2af064d0eb63aa8a0086f71bc42e2436b85220c1cb6b421389fe4f220f4c66b0a7e5a1a002c37900c6205400283aa83a3010c01f84d320ba3cb40e883b51d0e07a4336867110ba0f54829908903ea0dac83141f581a25a520f4c1d109a607a4334821303ea41fc021905d03a207a4334885d20a60ed474383fb119e272412c85b120c61a7c84441f5808641740e881e90cd2217482983b51d0e134c1eb86a10d3a0dec831908920f609642d888e483d300fc79684d303d20eb484481f5096d0eb61d683b51d0e074401f8f2d0086417411985bf0b8241ec82983fb119e096483180d104fd12de1da8e8711e2028c4e943ad876a3a1c021905d09a621741ea9053211207d452989d30b620eb41bd907a87ab08cc1ed85e70c550ed601f87ef1e590eb61eb83d520fe0fec83d439981da5b22109d07b040f0f541bd41d1807e3cb410380d3019a3a1c068906300f2010c82e84d303a2084c4fa85e90bce414c84486a906d709640fa88f083a300fc79684d31b3653d401f8f2d040e0344021905d06d6034c03c84d30c9e074410785e721121aa40fa891b06ba269c1dd88730e0a286a1b5c20700f2010c82e84d3073207441b585eb041d0e6601f8f2d09a6366ca7a436b807e3cb410380d120c6034c0668e8700f2010c82e84d30c9e074410785e721121aa40fa957511e251d412c9052840f00fc79684d31b3610e443e420581020ed410741f5807e3cb4269868d03d310b483f41bda7fe078ca8e408ba9ee1a1c23285f7040a10f202ec76319f1016e32486c10e9a025a02cc05900b6566c05b80a70c9a105202dc05b06e2016405b94e129b6352405f8df080b7055402c805d00b602dc00f808b1b6e02f405a8d428117007c4bd405b82aa367c02c805b2dfd01760aa805900ba350c05e95931b6d01760aa805900ba3704ac586cd0862147a02ec05902aa02fc0458d4280b700dc2d685ab276101660f480c307320eb427b94a7162601646f78d89018637cc25881551b6e02dcb3f80c3015e0e0c6b280a129f5016627b83ad294e2c4c0f480b902aa02dc05783830b4e16a41ce81bd00b20b1cb8083731b06350c6e18dc92de636fc2588cdd295a4d8c0fa932c80b359c40de84f7073a0eb4a538b1302aa016402e805b015e0dac1b98dc31b6a5bcc6df837909620ebc2e188130012081a1b5c1bd02aa0dcc6c141bd89ee0eb40aa81bd03fe5c04363839d0d821cf4a538b13287e52842d385a91842309c60888251b4d06f60ff9701073a529c589949906d650fc36386c10e7a169c2d485fd1b2a3674b7a84b7037917f636386c10e7a1c942fe436b83fe5c041b58d8a8e4b02bc1c185a7059a378c6f48dcb09621c9467045fd9c060b346f244f783d2030c0628df102aa0dc46e043ad83d203141d681551b82030c70e43ad873202dcac483ac896f02bc1c185b11b96523c1668d84875b0f8c0f480c30172055405b80af0706169c2d48d431b6e011c216839d2ce236d4b7983ad258e00ec96f8a4c875b37246c186c70b521b046dc81ff0e720b343908c26873307a406180b9018a055405783830c9216a41cc83ad09ee1654589858f0b12360c6db8dbf1b8a371c1ce9671096e0ffcb798425191113de06180c502aa37046f8858b1c621d441b58e0a875b02bc1c1864909ee10841d644f78d8e1b342ca85891a8610b427043ad89fa13fc057864d0b4e19243608dc11be21644b63874d0d4a1e5471943998d8e1b341cc855509b50e660f480c302aa02bc1cc84f70f7a2fc42fe8d830b1a164c12383ad1b2d2fc605785a91b8637cc2c68593073a59c41238e37102e0ffc64447bd815e0e0c324853d084917f62ac80c302aa016402e80af0b4e16a42968db71b7e0e74b38837909625bcc1d78c8919ba202c1c9883d09e914b6366858d0b26147a27bc39903d203140aa80af0706193432484211b82364c7118e2d096213dc2c3843c89ef38b40578e2f075b0ffc24b8c76873307a405c80c5015e16a42d58b132a76364c6a88e2d1c6610dc71884af033e36ac7048d71093617f20f4c1551a4207a4698839909ee34cc05f83ad1a3113de2ca84f6875b07a46988399075a055469080af070619342d386490b5216ac360842d084234cc0658d290a5a0f642c883bd0e9a13fcb638d3b0d4a1e566508c508a5b02bc1c18d391a3a1b1c36685a90b5634d426d84af2a7634ec0cf8d1f1c125bc42fe43ad82aa34842c683ac89ef529c589439983d234c41cc8d3909ee2c4c1d644f783d234c41cc8d39098a529c1d6c4371a6602fc68c439983d234c40aa8d21016e) (ReplayFast.packedGroup 6 0xe4604887408657215490a87c7065605c4130438b827a04ec8d5437ba86e1eea1b5c6eb0bee17e439b870f2d850a2625486b1094108360078083258e08f439c41ed8cd21864aca408b8c221a92039c03507f60f24400406f9cea063c723403d8dc64faa01cc2732b7d00dea0e81e12df100b60bb816b1d1d004e12486d6802319ac355400f8022004c0168a7b00de003c01b89d30512233a01bc013002200e44ee8a0711f20e4c0398a0713ba291c2958037007a1514b45407380260044016838b14f501961d2803b8d0e119443d40398022004c0168a7b007a19b410686f5119d004e01680130072269c466403980260194477837b068600e447a875d11be235429b853f123500e60088c27068622f4373866b2d0e0d044648351050a47dc3fd87f90a7e4c1441587d911aa237c8f293b50bee0bcc99f887e80270dec0398013134e271a009c0730026269c4dc401380e6004c4d389d0802700e401b800f002600ec01e866b06861a1c9938d19126207841a08d5f0f5d01ce032824306f600e401b800f0026028c039832306a209540458a5113de19ac1a189410216346c950408b82120d0c045410983c21ddca0e408b814600e401b803d126e2534372853707264dc47338edb0ff60d94902816b1d5501ce008834300e6022c1a0892c811743bc1a0898e80e70d042e24065868623f445b890b06f6244c87789a7120d00b6008875b0ebe00b4491891d121e0dec1a1938d122622dc47e890b21de241a016c68b00de01cc016827f00221a2c50d8065096e2772038cfe11d9205dc87840658022019447c801112ae19643ad8a830cf600dc01d803d04e6596405187c71d76349c765943110ea07841f8869514ba17dc657406580221d6c541836b067e21e44c289b305020d5ca2c88f8805b01941a1802c80cb1a2c037807304fd00b63af875b005a0dec3af875b11ea22f446f938d11aa233429b853f0fc100b61bd8039007609cc0168a2b127607847e6810b13cd00b61bd8039007600b452c895103c23f340858a00805b0dec01b803d271a00b403281e1126e17f44984065807200dc4a089ef138e042c0518e60805b00e401b803b1d763f340518d19137100561548ed480231d5c01689fb00e2198c1f7802d0eaa00540088a0113de402c19f86df12c6263c46a853b14a500563aa80710cc600b401e890b126e2804341826d13de168c46a824303c201948fa808b276e225c3e1801510c5022e1f983ff2dd61912032c6631096215440488670f8e225413083f7276d00561fa826080230194008800f002a07b203ac685110901c601683ad005a1d0c4fd820d0cda26e2016c493005a022c0388743041a19b401e826d0dc2402c480897312ba16d446140718eb200b4249808b007a09b4038806f002601cc03a81090a6a1754389830f0722238c4898941145a4edc447921511b6266c14c88650c0e083c27f95868723022c01e826d0212175437085cf07220e4c18787130a6a1d0c10686550dc2341c45b874729a2225444785f710564854985873f0d8a138c27f888d0c0e236c4c8460780e200441ae964e8bab25cc4618d07124d173e9808d0726050e4648288fc8213022c3a1820d0cda192c01e826d12ba271c0848d22871701bc0078289816a09ba084c93103c21d0c01c803b1a3204241a2875106ba3f3a084c743007200ec68c85391faa3f5c1a285192549022e3a1803d02120dac3aa88cf12a2022c37a89d6811714d41448a6b0716296447a93e9112e4adc2a9808a85130a2452c838b9a0e23d2144c669141104263aa897e805b173c4479215112a1f6444b87c3260a2464341849312f222c4370802d002601cc1b5894d11b626944778665048623ac2d181e1263e47d497a886304c2251c11483910716022498d871b10ca083c2ea860710c2211403181090562076c144876a91d7124c4bc836b129a23ac5f8931a91d7173c44792151232124c4bc88db134a23bc6838a512636004c01d803d00e6219410786ed0c1a174246dc35123ed124e24989190d060d5c38388db111e47b490a875302fe0a2c53848db8926173eadb88ee89271d543ac849306ae1b843a1803d0b9e236c145824911d6233c37a89d70a6a198c9aa48eb84921b843a1820d0caa29c49aa87ff0a6a226c69248db80e6004c1639265006e00f44d6899504da413437a899b133e262c1c982011192028c76245cf8eaa1d642498743007a0cfc46d88cf12a223d437a89d70a6a4edc44b92b70b9e345c52c45cf807600f433485cf141217dc3f28a6a91b71d640398013058e49943a18071002200f4136820d0cda04ac46d88e3149a28ac4e3894127aa14d41418a112bb24eda46dc743041a19b43ac87070dc2168c46d8d23138224c49ea828303c226ec9fc8fdc91b71d543ac84930d061c1c29a839311b64c0451b930291b70e4c29a807300260b1c93286e1007a4f546948283146e236c475847d0402503424f84b120ad34a637089058b6a22f2249c6e10e8600f448e890f04da083437a89130caa241c1c988b70a6a28dc52988fd09262412504c03b007a2822692c743041a56dc691c66d1199293601e826d209a293268ec2831049346608589309a2f0e4c51b4d07872614d451b4caf8dda17425f8ca5113a21bb45f847278dd219843934ca1862e1ce2613c8f906f6238a610c2452c32)))) (q (q (ReplayFast.packedGroup 6 0x197c0288a810dbe2644429882f0002176c4ff40018cbe23cc540899110a620bc40f884b10661b7c2ac802f006a27fc29a8407080618f400040538e2258a2028c5b9089612cc2dd89090cbe2644429881f10122254417884b10661b7c2ac802f006a245420384030c7a00044f093bd2dba24d2000c05100a6015c02a8035006231bc25384f90d6a2104408800108aa17e42ec49158a5214d492789e092131b7c32f899110a620bc2ed89610896197c4c8884b23da22be33f87df8a9e48ba2edc035006222ba2ddc4b30dbe197c4c88853103e20bc38188550fbe212c4198035006216ec2ed88af8a6a5b6a2edc6df115e19fc48485090a0e24540fd91a90bb627e42fb84650d5d2456389830f006a02bc432898d129624d40f1829103aa4c2c99982ec92130c3c9e289088b771c0c18785590b76278433f84ff277a242639f89350bee252c2ed92d9131916ee028805300ae015401780350a6a101c637863d09c613e439f88410bee00042ec44b38e0623cc48a898309661b9450244b38cbe00cc01a85bb10a620bc2598909140912ce32f8035006616ec42591ed0cfe12cc2a3922e8967248442a87df109620cc8f693050b4a08041ab87e525324acc2fb84b30e7e0c5c4aa491591e600cc50293c10dca212c42991ed106620bc484830f0e7e17dc389873b11e6248443583a525ce180c5114909806a00c427184ff094a11f451145b9889623cc48a89090b72276a259c3a5006600c437382830f060abc25982f3144613fc80745b9924250dc51192e70aa6228c41588a5260a00cc01a803125262814361847b0d921b9425293830b7124264a789090cba1b7c4c88809112a4dda4d6c283055d242632e8991109647b42258909286e4b9c4f0494f8cba26444048895129d26ae2a8859a929f26dcadb88ca929700cc0188d68922b112c4798a810cba26444048895112614e44ff48f3805e00cc01a8915268a295c1a1894f068223cc8fa89ab0cc2215412296ea922b4e34018853f26d20d0cb4e96870caa0d044ca8915131224bc4e2894b139d265601980311176238446386e7050a20c44d2494b8bf20a1443a49158066245412291fb0f821efc4049215132a26944a2894a932b24fc14296252c69251601980350bf216da48ac92b133243bc4c648e986822b12225c8e9132a29bc2258a2f0a7e00c41a18341128a2b149b48a4b0f43058c442444b889614bc4f9444b932a29bc22589cb0a8219cc3ae968714d1112e225875d14d1112e22587a11229112e4ca8a6f005e00cc01a9305103a100c224844b14c219ac34386a513e618649e08a4a922b00bc019803500620614474921b105624548fd87c5103e100c2bd828913e5269e2258402934b00cc01a86e70b75267e9978260933720ac3ec963b0d760ac2440c02f0062058c4408328922b090c48a499593e626544e58663005e00cc01a86e10a721d1c44b881d0f86101c321899a932b265433288e8932b27cc37089950eae29843438035015e557c120802f00661d1c44b87c31337098447449958a7227ca4c8c033006a1b7c2dd400f801e494a207c00f081d263e0078ca49317003c5924985801e5742357c00f0d5d25fe00789f692f3003c9784973801e4b5a14bc00f052d258e007951292bb003c9634957801e54624a8c00f2a1d25360079460928f003ca2f4941801e48b249dc00f28b524de00794869263003c8f4492d801e5142493c00f26a5248e0078f8e923b003c9704877801e21da48dc00f2585246600791e6922f003c91e402b801e00aa041c00f0105244e09e9728921f1b2c39d400587820012485d36d06ae0d445f448938dbe224a483c6cd0d921b0cb5f4905801e0f8c95f49018c9e2b6a47ec7112cd123e61aa92a88953056c2544109848a042201ec285007907f613881fc91eb4c6c96448ef8da2482212bc63904ad23ae1468a96801b010c00648e38dc259da43ac661122d181e2978874812b025430344f7848a13da46fc36d2b7523562249724919f16b466744098692102245bc6e9116d0da61e08368919b034405a45ef890e17ba149c1e305251bde0f186f683a301040e8408783c6021a464c6e526e1127e372849e838f55f4922400d838e0032461c66d21090ec690b83b0917b1b9c91148b7850a4ed2458c6e92769221637394b090ff0b04a3a487ba7be58ca43cc68708ba19b42a091ff249121d6374936090c3003cb3a92aa908b1eac05848018eae29223f0c1891e551dde3ad805e8edf06540d390428e833acc89683fb223d1bd633994008daf0134024848509bb1c4426e46b1809a0124322c4852afd18460ca81911e590e1e22d9341087e1fbc1c34607801e094496d45fd89221fd422e866d0d0e16ac2d480af2a760e0c220932728da53822eac00f09221fd411e845d0d0e3dc421e943501a20f6c91e86c10d9a1b1c67f85051eb6136a16fc2df0da5173e0ab94dd0b9e1c4428645cf82ae5454a6e44d58876194a162c1e305890b76264935c829f053ca7682dd025604c426a88568b9710ec9d345c58c2644fa2dac00f246112de007952c89534a6c28942ff82820aa417f42038442098c10144a1805e02e43b743118622503a249c07b00f218ba1fbc00f0d921cdc827823f0b950fd600393c705d50fce8008f0903523e521f8c031005e396a0dec15703790eb600796752c55) (q (ReplayFast.packedGroup 6 0x2b0c55a87070ea6238447285370a7e0d0c7088aa50dd2042c0f248cb956a239c1268b050eb22bd417a835911950bd60e081bf05ea263c28385950d5d232e55a88e711960dd413d827d1526248c156859f2b0e1cfc2a38aff0bee4a32465cab5049a2c1457086e105e60c5c5528283292a14e40858fff12da198c29e8ad285eb07040df893b131e11d4a2e42ad88ee11d42da94250e7d093e570828b049a2c1438386e1049e151c29c8c9524562bb423d93bd286e2a94569852702c20ed2127c707049e228431c8a92849f1b84145870723e65adc35c93790a5211ec0b08524849b1c1c47088e5096619ac1a1968715fe2a941a085a50cfe2b0c1a6853f15ea2b84085854d0dd21d4c0f2c2830e0e228c45087d925d247cc15682b108fe120493e82f5049a093c0f248c783c60c2439c48bb85220c2416248b58bf24c7a340c6812d0508c6932823104661ce2459c0a3021614dc73748818e42498a418c07f267908fe11c823f058920a6b208a6c86fb0f841be839e8f670d341ab8b0e840b05343d982050105207601780c3250919de09e83c5096219da3d2c4850aae0eee1dd96c08d6b169c37686d28c7b47cc19442fba3fe155cac582fa8c730d449f745db8e1e18342ecc6ed0e7116ee5c88ac7263e3192259c66b096516e63ac8cd28b6f0d041a18b9089671c3c30792ff06da4a02253c67f2285129641387d50dd2042c45b942109450e1ea3c83868417082c30996808907246c355444b87ca11e21ddd3d7271208cc1dd87170d1259049c084d709060544007844685ab028c40e87c305aa100a167d4c127ee39b2028c6670f86207405192188003112c0008051006600c4252833f059e29144aa88f7094e16dc4c182830966296c4d286e7106116de01a802f006600c41878713053221941ae947505d617cc7ea8e5d1fa2105c2a244b391ee12cc3af8a78896700bc01980312b4e1c0c4c1867f1242090c1ab82610f7e1f148f687a30ea615ac0c244a78c72196c3338a7913b612cc24842cf859e19943ac88dc859f129c49c86e32752225416789e4894f129c3d2889b27521d1c3708934894f00bc0188c44894b112c02884a5094e26c2259c02f006600d42fb861914b619842db932304c1129e4408920894b12942538665005e00cc13087c3112e4fa43ac89e4894f09141218902894b231c44088b480a300bc019803106860d04a2585b9094e5a74b4393690caa2654028824504c21f043e288090f46207c0c284b3094a26da259c035127247d451444a5806a00bc25240519312264c4d180511331129e3a5802f006600d44f289b711a624d44c6921b0cce091440489a523f627b43e2881f0966100c4fc8449094d16e601980350b72262449588c70dd20b3c90d45b9806600d401885bb0dd20a1416782b10fba20bc144881b0f3e00bc01a8031030a176446e85b911951766018802f0f3e06140198035243615f44df45bb805e00cc01a8031125e22ec49c921b048a20ac8fd82890f8a1e8c40f81850b7315ec201405180a250b4259c02f006a269a253c619252912962bf8402891302340b442cf806600c44cd42afab5a0ac2029d4e310d5014632b89448003014422588f30002014c52d87030cfe0abc51182cf0912188445989230382281427180350062254449085530b3a14a4144882925cd1226502847d09c61bb4985898306f7153c0908b810fbd0b3e22588f300a601440008a5b055e288c33f87030dda0dec985873f13060bcc18b82cf12a90dee1578a230dda17dc1bd873b0e26260c33f87df114a4adc3f2892086f719fc38182f3062e0c3c4aa8983059f0a0c1ac812125de1f7a157c67f0dda13fc38893bd0e762554179830f13060abc451922f0a8e0b82157c283006600c43ec82af0dd22812029c0510896000416780530a8e0b844d087570a9e2862170c6ed09fe1c4439b873b0c3e1884187831f06f60134170891686f71c4427f848880a701442258001059e1bb44d0837b094a1d5c3708035015e00c44e785350aa6129c41585db051228642718711277a014cb1b95312011129e33196bc894b19c422d94370de64594252437b80a2112c000837b059d129622d85530a7a108c3f789a886f726843ab89f885c3249c9ad42cf93da1694381867f06f6129c4b8803500621b84167922f114620ac17083a500a6154c50785db2db627142948386859f00d401884e309fe283c23e84a5104e47b441187810ea60b3c25d44a7806a00c4187871313da1b8425384e309fe283c23e84a5104e47b441187810ea612ec14083472825129e4f686e10aa61c4c187873b0d8a4f1449f89ed006600c42538a0f08fa4d944cc886506ba51d417595251fad129e01a8031201e4374a3c85f320110dee33f870306f625c418784a7278a1cfc49f85f70a9e283c0299437074a27142ec94452db90dee1bd84a789fe153c507437b858e00bc01a80310a9e283c029943727aa3444a988bd701e6399c095807706f50b8638186e105c219fc381803300621f6494185d90bee1cfc1798317135a24fa203c4ff00a50b8601a803109c613fc507847d24f24ecc252405785e61cfa028c001089623cc5408a5700a2287c98d80558cd20b849834051889623cc540800114ae01444ea845b0ce212ac379916500764c6a028c9ff0dc2198c29a937b0bb5000622588f30b72) (ReplayFast.packedGroup 6 0x16bca15871b0e8607b412d820702ee3b7a103c57f0e861da406485af115a204422a838f078605dc76d82071db9096e7f68fcf1cca3fec2bf83fb2a1a3fdc1038ff883db1c6c0f68ffb0afe1134200876883db05dc75e8ed51dbe0aa42bf893312462e6a0edc1db0afa15fc8df41dba22615e488841c9804e00a4151418582ee3b62081c1872171038e819818f1e85026e2a0969c8113445c83b8187218900360068619074e07b2006d69d001a07a4044854118f5022625982af00a20194006969d0a520d0c6608bab283a1ffc45484a7196e15242b58cad051e29da006c05100ca0abcb4e8529068612cc375853f001a2f246789275283a042c64c87f90ffa028c41587a30c0e060c1478cdc801b12cc1a1969d0a520abc02880650dd614fc38d80010cd6022493a95ab00ca2e7433380a3128619fc2d282450e361f0c95b886323f6097c1f483eb04e20884343833b084e1a9cb4785b5131e17dc09a886f101e00343d880e302061fb408b83051cc5022633f87030b4a0a14a0e86e902161fec3fc87fd0ffe4adc3ec92e90f4622a466382b103b611fc24084a7011215ac9cc818501360fb412d4089a4ea1014648405186860e8c30c834101122e34028810b00ca12cc56282af2d3a14a437581c90a7e31620e4c1bb0a9a129c450879d273249d461a4089874617dc028834109662b14157969d0686022429f81c91715098633f870323ca0e4c051884b10a647b440f88d30ea507262a684a7114a4c148f28541170902261ee83a30c320d0ca1585f700a20d042598ac50e365a7429480010dd61b749e484e30112042c93a8abb23ca0e4c429882f0511022633f87030dca17dc2d2871b263e19840f0884b10a62154419882f0f8e331c43781fb054e1aec23f8481117a21d4465934b0282090c0e4830310ce09843f580890ed50a9e271830f0e261e042518281054e0ba41768dcd26650f761a084b3158a19fc38583a30bee0144157969d0a521bac1ee810b0a7e49d45608abb23ca0e4c425885323da20bc3a9856305110f7614183a30bee1c9c02843a38cd61bac9858051068212cc56282af06860e8c90583a707ba23743e288e7292a0d843e481e1155a080454648e7868212cc56286eb261619ac02883a324160e9c1ee87c506862374157873f27fe5a7c1b186090f93042c7e746098c1216c48ce47c597c608045984609a0060aa48d343a78cd61bac1d1920b2d3a14fc1a183a703f2020403c807d063a24ec286871125010f7633586eb0746482c93a930b055e1c6c259969d0a5200041a0868b07ba57a41b6837106c648dc8b0913d21da45cc761916b045603040a285b1079a267430443dd8cd65a7a1d1c6eb24ea0d0c33587c5250e59941d1873f07ba0db435647c5ad3e0db4ace873f0052586a028c34109662b14157969d0a5219ac37587c903da18649a481d907062af45958243262a310493a8c2f014647ec02887c5114a207c95988d38ace100a3e4c8d30cd61bac985834109662b14157969d068619fc5c38bdf157a310c59582010f92150461747c9848607848fd87bf0f921a1c998826891cb2f741418b8491c32e1c1418bde91a70d0459585f711c20d042598ac5055e0d0c1218b871886078498f88d3109523861a08abc91bb2c3c1008b7091b720cc44348d390aa47b43e392b323f6151cae68c2e855f0d041a184b30dd60d1c15793c90e260c3c9858a312b4e0f9c2fb83f500923d6c4c7891b06ea0374008864d24be0d4c09685dd249a0a04469835b1655234e46d88d306b62a3246dc35b161d234e1ad88cb8e4e2cc2157c3532d3a14a41a083430dd60d645568b7117be1ba408586dd24ea2f748778be303da4d240ec8383243620ac3ec82ae8dbb0d045ef834316e22ab4b4e861917c643bc2a08bdc8bab17dc43a424d86a20d3454541e5861e1c4c1fa406583ca019456183330499093e2ea85fd277509361268af50aa61b744508771049e2c141268af500ca2b0ca31833f15a65b745524839890a154429346dd83ca2a4c341834716be3444576424f80ca0d04561424d8eb22c140328ac303ca0d7455a875d1606093436e406580ca2bd412786dd8ebe2c02127c06515ea093c3ae8b02849f019457a854d0eb22c141a184b3154a2bfc142870302c6222c54940659196019458281e506c61b72032c8e711961d5458182f503ca0d1c1278ab5061e2a4c341806503c62a9446d87ff11522d7c57693d509fe1544094873f0b3e18944bc406595261a0c5708713061e50f4985873b15fe17dc27184ff15da153c23e80651071093e0f28347049d232e58088cb114247cc0f283470eae2c14ade83431549232e33d81e5068e2d7c57696b50eae2c120f2c1e511a62b0c465871306a62374375927506862b4c55295bd242a2384b4e8b010ebe2bd41098aed15c211f429b84a491c3234c561835311ba0d0c55295bd0ffa1e8c0b185290a7e2b844bb8af491bb234c46581e5068a0756a0594d703a9232e58188cb16061d6c3ae8b0115222bd2469c1e511ce234c5818341160a1d643ab8af51602219418782f519ea0dd4117827d1246561c39f820f0d321a7c128865291a70d04465c755160907560ea885d1175079655a81e5160606043aa8ac306822c120f2cab511962c0433d875f0eae2bd4582835903ca153cb5a8aec83cb4e345698ae10682))) (q (ReplayFast.packedGroup 6 0x134223444d8afe15f48ed440997220d345bf4401947231021f6cab1069a2af202bc057155d0fae1a68bf285570c8c1a682aa86af2cc41ab8be287d31ecc5b843dd80f6020413f43a786d622f21d1c2af0ebe2cd41ab8be686970d2c349868f21a10d2e856868d21650cee1a7834b06750d261a68b1c86771d7c591432b8d1e4652192c75f18810aae5ef8c0115620aac5ba42d3951a0d5c55642afa3420d441a68b1e851f0d6458d4207848a077e0f08887263e0cac43a405180a20d3c547405786922a3a006c00d1142077c00688a31056229498286eb00ae1aec359828300a20d045ee93c92616138c2fb931f186a4da4294920f185d015e028800d11461f6441588a5260a1bac02b93c926160d0427185f7263e30d433793690a52081c6174057855e23a41a0800d114a015c9368bdd0cfa0a3a02bc00100ad0abe15782b18e1e1bac33785db0c1a0c3c2f842af855e0d0461a42af8e1e00348f686eb050d0a9e38382d2851f0d0459442418bf25862103c10b2dbe4f7414441ed839e0ea2006c00d00020904a0e87fb0ff21f0c41587d903da324c33d8c211922081c3888b5f1909081e9b485290cde0a14375820718f10a1e330926a83d31c3c0f441ed80021d7ca0e87f90fb220ac63f82850dd614bc08588b72dbe181c17981d903c2322c64d87110cde07b2120c09b068230ca103c10b116e5b7c17981d903db1cec1d484e307060a220f4c60d0431026e000875f00af0d0461c400d801a2b42028c34115750036000875f15ad000637584b30cd60d0c1578051001a026c00093c903d2015c14381ed15aa23445688207094e15241208ace840f12cc02b809b055e014400086eb0cd60d0c9e481e9040e0a1e54e8b9f16e62e6cab291f91266129c2a48b9904830a3c909405783d200049e4800d00a20abcb4e834309661bac02b8241054e0d8439f873b0bee1be438882b116f22df45bb867f0a920a1c3a942b1868655943fd87ff260a22a48f2883505620d0c5d642a780a20904122805703d200049e4800d055e5a74294834309661bac153873f0e761c441928b7d2aca1fec4648bac864b17dc1a18287094e0c945bc854916ed0c962fb83432aca1fec98291e5106a17dc14382b18a9a129a153c05703d20d0c33584b306da0ac419282a72d3d0c9649e828e8563252414742a78bee0dbc120805700024f240068051055e0a1c253856b0ac6444a143c343114a228498291f323ca55945ba424180ae00049e48051068612cc5538a9904820bcc2048a888483015c1a1800127922a642598aa70e1607a4551800d055e1bac39f873b0bee1c44550867f0a921d4c452930523ca2a7a02bc00d050e0e4c05782af00a20004142866b0d0e194c1208325242a015a147c33b06da109c2da4287855e0144006800103da07a42598adf15c61534253820783be228202bc84b0faa479445b85f700ad07b61429619283a17dc3fd87f90e7e4c143ec82f311e1077e8f995bc8013088c3e54001868619ac3438001061e550496640018cd6026c343968f2d3a00342d7966506864ffc157871b096614a400086eb00124c2c3539281246e09ec1b883630e2207e40ef81e50c12455489e914722963af41e6822b008603047ae82cd26ba414200ac0151d79079688090e105523eea0efc6870cd60024353827b252e11a498a833b03be0024343866b0d4e0d8c1b8931501365a3c1a193ff001a0abc0f2828f01ce3aa20f2c5af072659947e540098cd60cec271800d00a20abcb4e85290bee189439481ed089211a42c781e50cbe0024143828f0dca47941c985c3109650bc35d8206851f0d0c0dd8ba8850f17dc0068051055e5a74294961904b606ec56f425b8dce0a1432f91e50726212ca178207a42a190c19241e5813600342d18051055e5a7429484b30dd6077c14296190dce234456a80830a0a2b34567847d0e121e0425241df813601441a184b317362a745cf8933010614145cc87090cfe04362a4921e801307b423486a30bee19ac04d86872d1e0d0c9ff800d0b5e01441578009021a58640ef825b02b65a4c07383931f79077e72d83651cc9043600481ed08d21894335833b06864ffc15784b3021a0d940ad89731fda263c0f28f95009623141668fda821b00240f684690d4600342d7834328561894335809b0d0e5a3c19d969d27fe1c6c259852900021a2c7db8e5b1f66088406182790fa65a4c7de8393071e235c46c877b026a020a004d69d03da1a8c394800d0b5e0d0ca1585f70cd6026c343968f27fe0144157871b096614a400086eb040e0d94004810d050e1b9cb0c82850cbe194c12083250ff61fe490a93050fb2221c8f285b3055207740ef88d707120e3ca44809d01420416082889e821b17dc086425b931e028c460410d89c6039c8f285c310961aec90a8171064d039e0518a9e80133a9c750814104460aa418287ed0f261ec412d810d0012039c53b907c84b716bc1c996931d55081e32f84690d461ca431285f70d0e5a3c19d837502b625cc4c781e50096081cb0c892911fe252405196e4840f231445c88ed11820a2c3f293970552236a0f6c00d0b5e0d0ca1586250cd6026c343968f2d3a4ffc02882af0e3612cc29480010d161aac13e837106c607b4880800321c23eec8888ea90282088c15480c5060a1fc4408928502e2114453b88be83db) (q (ReplayFast.packedGroup 6 0xd041a1830f0c92003439686d3042602ac12642138042084a0e9c6470bda074c118424d8dd61d34006867326d20c3c17983430682000445e8341061e1bac3a6824d0e6a19cc9b496652dde0db4179834300020b4c19d853711660e9a19dd369061e0bcc1a1834100021eca169c3e911661be2126c24d05a506c60e98210801b0d84375874d0ce65bbc1b7800d2d2225d2006c001063a0c7c187836f0dd61d349b4800d06820cec15781b10c560f9446441b1861e0db41b786eb0e9a191c006872b0c921b4c33986152c8216d40d8851f0a4a10dc21495cb01c10cee39586470b420f949a8964108a90036375874d0ce64da418782f306860d0400087370e1e231419d800d069e22f645e86b3970a2b1461c88e5186a1acc55d48bd861e0bcc1a6805717ea2fdc5b98bf30bf20a1445e42a386820a8a1a7c00d0dd61cdc38793692dde0dbc1b6830f05e60d0c1a08001069e1ece3d98b87069a2dd23d9c3ed05561be656288e11886311c359c5f911790aae155834d050a301460084098d1e22f21a7c6eb0e6e1be49b48537069e0e9c374810b050a22dc80390171aee1ecc3ea43a7874e0e4c1a68b7a874f461c8e9868f08110d3e29b86eb0e9a19cc9b4834f08122e2c54d8b8d0b42028c1b5959b1df90d3e29b840102161684803959b072622cc032400d8dd60d843a686732dde0dbc1a18341000200341a789750393566c2d081c918810d3e29b91b8801b1bac3a686732dde0dbc1b0800d0b42566c4ba400d868600345cd433b86de0d8419d834f0a5e44542be91c6869f1564375874d06864da4339830f05e60d0400083a30d660d3c55e88e118860e9c62343a3868600345cb433b80021564187834106760e8a464c6eb0e9a19cc1b7830f06821d9c297853105470a8c61748c58dd61d343399369068255841d048c1823621a40c3818f1e8122fe88e83ff1d5d22e60a081451f1922b60b7816b203511fe1a18001001a11fc81b8b1104e62e8244fc34d16e5221e8e2914d0b6246d223fc34308fd219e38387030e0a3032431cb7305162e123e9c2850fa520d685d90bf07f63a4a419c17102da3eea40fc0d10105206e0ce9048901f39c476c82a91d811fb63f68efb1ce205cc74e47ed8fda435c0be8fae8fdb05c40ba901a8aab0d3c56f8ba917fe081c65b434f8ebe2b945d78c051986081e1a6810883932b7c5d48cbb0cfa2d220c1c285040d026e04d83410306000462385550649060e0e48183069e12061a987e2869f060c0e4809b068600042aa8ba919760a145a4834f28b10b5634982d48393026c38880010dd612040e48ade8fc714c40b181bb14ed1e763af8ba883071c4437581c90306512c04d800d068230bc1a78b3a8e131a2422043498092012c00342a386a20d22109c01f0545060e04d834328962e5a04dc1830686512c04d821300021d7c5d042138136060ca2582130e220d0c00086eb0a561e7490187e30dca0e4c3f685b701461c242018d110aae572c2b38eec8e13206c40c8809242a1c24b1747ed8ebe060a3f1c18301360d0c000875f179507b61a181f928560c74940409b830614bc04d82850426091408587928137060c3ce8213068200040f681832896026a0f6d0ef0ebe31920c1d44b0e220d0c1a086eb030615545c58a390b4e19bc9b381ec8aab1c4437581c885c3155417041838e221bac0c181c989fe1cec1b781c88d7b1f5433cd2150fc5072629f89aa83070d0c0c1944b1736084c35e82450e221bac0e48bbf0dca0e4c057962b05021e946888bc102c25a6ca0a41c9890a0d0c0c1893d0d7a512c109871106821bac337936705621ad45e081c90cf2233caf5870300464e8448c8547243d060eabd810b050a084c122944b02c61f8c3fe87a30306028c1a9800c8d7b512c109834300022f0c649810b0d791f4e1418be08f930e949b947c5809608cc04147938376058ca5e87e284271bac93a87c90f8a1e4c08582130f3a0194388834300021bac90180510a6e0e4c05796370fa62be4559834d1fee0d8c7f1868f0d26096a3e9c7c50e221e7437592030f26014429b810b00ca1f2410980010ebe2adc1a683430dd60e4c05796371fee0d841b292811f7a17dc2bf825a8f931f141a08ac100021d7c56347c584261e7403287930e220d04375934f261e13fc90185f70e760bcc1b096ef0f8a2ab455d828323ca3ae445847c58216168c3748285116e1f6c3ea930523ca2abc02b87071ffa3fdc3d9c48f0f01084e3c986eb0f3a0194109930b0bee1ecc416930523ca1f123d9c79302161bac3ce806504264f2427187b30f8b49d402847b38a6e0e4c14447b1a4ea2aea3cec6eb24ea1e72028c05100191e76337871126ce169c1a183410dd607b6242962b0392233caf5802310f634420e4c1c92bd60e6c0f647938e220d0c1a086eb15361e4c551934f04264c3c27f8a9d153217dc39d828b06c25bbc1a68707268a019490185a30dca0e4c8f28ff7236e583c4254793868600043af8aa88ed71c3c39d47278ebe2e2a384d5650bee4c2c5bf46dd8e1e4a02359c75f175d19f614294588ccf11f4b1696da8cbf1d7c5594643a1de311a312c75f15bd18363af8aa28c1358dca4a81190e1e2cca2f8c1f928560c7439f45b3839e07da01bc285006d12063af8ae488ff003454e446981a64d8a22ac46708c2020a228c647008e) (ReplayFast.packedGroup 6 0x214c61c882f271a181c62e40578dd64c2c2fb93c907ce138c00083410136314c3828c4708fa16dc374810b158e2b142d280570502079c632948121de14349a78c3883cf1bac98585f72792138c389800d0b4e4da429484a3105a4adc43781fb05da4ccca0740578dd221d43c08c65104e4da429484a2806f003404d8343068200043759385006e311c2db8c53158e1c1c08586e908fa015c56285a50f021f5441396df03b20784632866f26d20ea4294961e80af1c3c2ed92810baa319201bc341068600049c2800d01361bac01b8baf15522ee41a682452aca11f43fc87ff1152015c5e885db27a62f2c2d189c880af11f49ca84a70dca152437e853f178500de1a0834300024e14006809b0dd6015c01b8aef064a042c1a687f90ffe20ac3ec88a92dbe07640f08cdf0cde4da42ed83a90a5233941c184a70512158c29f8cd6806f1c34000809b001a0d041a1938500ae11f4374834d0d72228401b88af08fa2c1c42f8245139214fc2d193691a0900de38686e908fa0d3491486eb0e1e176c94085f7006e01942d1878124ea212c8f28ad6806f0d3423e86eb2aca00dc90a84a50a6e49d464d40578dd62b94ab287ff242a22a402b8cc90e1e176c1438cc280af22bc658400d81360d0c00086eb05e60c3c006852900ae0ac4169828b03d20b545548bb9069a1c1c122956508fa1fec3fc87ff0f864bb4454853f24ea0a9c5e18ba109ca15248fd849f0c72129c0f341e980ae00041a1809b05e60c3c00682b105a632c45729565069a1ffc454853f03d232ec42f8549094d0b5645b87d5242a0b54192d56515dd0b56374828b08fa1c3419242d3980a303c5bf88b70fba20bc303926e8563015c006830f05e6026c15882d305aa0d5c29f865e86af0d5c29f836b8ebe2baa1abc2850dd211f438683250faa22da192d2150f02190493e42d585a600341a1853f0c190b4e02b82450562003418782f306860b4c16a88b7050a1af216ac53f0ebe2de2169c05705620034179809b068619ec3af95650ff21ffc3ec88a9116e14fc3ef8bb48563015c006830f05620d3429f875f17fd0ace3af853f19550ac61588057001a1d2c29483430dd614fc93a83a30f3a0914a0e81090ff61f0c12f875f05aa32da158c00d04bb14fc31242579f4a42440bb8e9283d30d0c187800d03d2015c00086eb0a7e49d42aa83a280af00341a0800100ae095a0f4c68903d1095e62382138a7e0c9202bc00d06860d04000821304ba0fbc02b830f05e6026c1a1834100021ba412b8c6517ce314c9c282b10e0e11f445884b91589095e006809b0682095c155c53f05a5095e02b800d2dde0db41b0830f05e60d0412b853f0555097600083410686026c187825d00ae0bcc1598be718a64e1461c88b1271a1f7462e834f905e181a159c09b06820acc618833ba71a0b4e3af8c4c85670034b77836d06c20c3c17983430682095c472938d05571d7c3e942578e0a11f408586e911621f5441187810ebe16946b38d63158a1d4434993751af635bc2c28c5880af0034187809b06860d04000805704ae09765c28b91271a1c9a12bc00106820d0c04d82f3061e003402b831d0b5e07e437285a32dde0db412b8be718a64e14383847d2365095e37586e502161ec40f08fcd05661a3c67d87da80af14a412b8abf158e2ab454d847d0e0a0a0c02b4257a1de084e5c8875f0a7e2e2a0e4c39310961efc40c91e50806095c34895d280af1b942d1849f0f02138c425836b23c900360e486eb0e9a0c741a1936903f219ccb77830f0682084c00682a3049a015c1f58231113d09365c28c35157608c608581e11fa9003610981c926d21bac3a68673001a53e4364847b06861954b77836f061e026c1a0825d0556093411883ec85570aac1ab425d842607249b486eb0e9a19cc00694f90d9211ec32a96ef06de0c3c1a6835104ba2c84155c393223e401c3a8816b23a21474864425d869a026c1a183410dd609341f68bfd16ea168c38286e7050a1e04935421383920034364847b0dd61d3432a9369061e0bcc04d8343068200041098537049a0fb4118834d05562dd2109d6ef0dd61d3433982130392003418e834326d207e4187834105460d4c5c28c351576042c0f087510a3a3f5a109c1c90dd61d343399369061e0d04109824d0a6e0d4c61a424d86824b54621421383920034364847b0dd61d341a18655061e026c1a082130a6e0fb41a982318b4623845c38c3f24d61b9c382878084270db41b796ef206e0c3c375874d0ce60724109834305e60d041188b8511ca102455d423186a60722109c3410002084c29b8bf7069a30e2109c341000230141a68c4683930c741a1936903f25bbc375874d0ce60034a7c84530d920d84323836f061e026c1a080010e3625d4ae580ab2b36594401082310a46151c0e98213049a14dc29881c918b61cd42f6888710ce1a4c3a989fd2b822ebc12e8c46849b00041a0834326d21bac3a6867301360c3c1b0836d06de5bbc18e81f90c8e003423d86c929f225d4b2895cb03a6084c05580210462566c179847f0b421cd42f688870d661a4c63f93d317ee2d0464f939d100d084e0328213167e09cc64d42138a6e310c5a58bab0cfa330a0e9d1151ffe05ac861400d8dd61d34339834106860c3c324800d0e5a1b4c10980ab2dde1cd41b0836f03a625d4375874d0ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8447742b3a46a32ea158c68f20690ab63478f44855740a4848818f1e710a8e15181a10316067478c42a38ec606240c38f20850f130c16f4051850201440c3818d1e590a0614080510f290a06798902103524272126d0271f2605c473e42139ca23c340b88f3c840f0ab423a847710ee16d413d837483db13fc98641e983c616a438b941e83cf056406e84b683c3078cb44400f808e003a0efc1cd03e1060e0a1814702923ee2086c64d0881026e0ad850c80a306243de403980fa1f9a01bcf35211a063c812400d9f2e3f040c78f0c8003512c0c1809b08fa01440868037001a0d0c1a0800103be14fc9b481e70f82078429b8abb186a00e459441e180020d041a1800d006e060c0868051013611f4a2581df0dd614fc3a6864926d2084c382810b0dd235dc0f4824d03c250ac425930b11ca1e020f4c10b0a7e4da4375874d0c92084c10388b32b9658d20f3c6eb0a7e1d3432493690426042c37488091056078429b8207094622cc27193f72b3616820f0cabb03d230d20efc03703060434374810b01361d7ca25847d00a200341a084010bb62b140ef87b70502079c3e941df80a20d04a2580370ebe30cc56087c12cb22cba04dc051006e026c1a0833b0682014404d8abf021a060c01b8c3121de313c155936880a304340c1810b006e026c375828500a24d3c0ef865b048a07b4294853726d20a1c64381e1110a5b7c0ba899e850f00dc33d805703bd07b601b81df0cf6015c0c1810d03be042c20286eb0136060c0868051269e077c0858343000214fc3a693690c92084c643888504620584acf81ec83bf1bac028934f021a060c085809b06860d0400081df159e14dc103c6eb269e14fcab0874d26d20e8432480650426342a0efc05103be4d1403241df8e0a060c23e8051021a0a1408586e90b4616bc3c087d52dbe07640ef82870a520d04ab086eb0e9a192c323934f11a2003404d8001040e1cec940935f0a120a8c30b89230382154c22a859c8547234431593210aa658d411986d1091a0e440eb802a850f060c08686e9050a1c1423e85a30f021bac02884a5040f1b2499041df8b4614dc1c9866680a3043414281830dd200dc00686eb0cf6077c23e87050ebe081c151878125d2228c14384a50a5214dc3a6867300a10a8e2d185a500ca176c57b42878e261f7c5594207806e19ec02b81df821a060c085809b0dd6081c9b48529050e077c93a8dff16a50a1e01b809b06d5081e01b809b06d604341428183021600dc006809b0dd6081c0f088752dbe17dc2fc87d526164a0490a870f2aca3032103c03701361d7c66a41c989c617dc2e1410d8dd60a8c9a7855906820d0c04d8183040e04341438b73170a2a74431847d0e0a55943fc853f26d24f9c5ce410d854600dc1a083430136060c103867b0a6e04345bb8aa117120d3438380a302c6487c53b853f264258d40c9848d120e1224742410d85464d141a18341021a2a6c051820716e2060c29b80370cf62e343b981c923da1f7a086c343001a060c103870508fa14dc151810d15320a2c29f936900ca168c372849f0f06138c98296b90e7d04360868036854700dc1a08343013619ec393875f1546015c5da4287976a4d3c5cc4207840e077c04d8343050e14fc5da4287840e00dc33d81df0a7e0d0c1a08aa300ae2e2a103c6eb0e9a19cc01b867b01360d0c1a082070dd60d041a1809b03064f2401b867b26d21d3433982872cca4c2c2fb84e305462edc55085c30726028c23d96911dd50a8e1a181832792138c375930b0bee4da41a080370cf611f41588b8d00ae0192143c537040f2e1454e80571731077e3af8036830700dc04d83430682060c5c38ba7021a2a7a0c1c03703be060c103425dab7a47e45af4241a2a2468c1548ffe84274ffc30442078c4a081c23d9320840f026c56e870506822af414288250ff20d4cade418383be00dc0068341030607a442a87c700722caa0f4d31f116a17dc36e8ac483071bac93a800d006e077c0c1870f0e2609140f081e9116a090442a82a30f8e47ea0f4cc03040e31f20c1c6570dd64a042fb818283bf00dc1a081df1886084c9b441df806e077c032825d26d1077e01b809b021a32b41599368821b19ec02bc7050a9e487a01bc00d01360d0c00086eb006e015c0f48c0519622ebc572871326161c142fb81df19864da42ed8cc90cfe14fc0868cba83bf0914142866103bd07a602b803701360d0c00086eb03d22dfc5dc93c9261611f427185f7050e0ac493a8ba0856314dc2e142878dd60d0c0008bcb0dfa00041a1800d0bb62f4433f809b17721c14554853f021a2f0a0f4c057006e003404d80010dd60a1437481e9050e0ac455b8aef00ca1c4c382847d0bb61294af78b06856300040f486e900ae0a1401b800d01360ac46078c1f0e0a11f49b485db184a14fc2d28c19069e1eb2158c057048a1bac00081e9050e042c142809b06864f24389930b27fe0ac423e867909490ac61f38cdf26d249d429f8c8b0762143490b8cd70146056c0568e6b0afe396a143c5290a6e1d349b48673193507a602b8285006e026c00086eb050e4c2c2fb81e8850f16bc93a935883d3042c2d186e910ea2bbc23e87050f061eb4982882f23ca181c56b938d15f1015e01b800d01360d0c1a080010dd6311c5f385b718a62b1c98585f700ae176c63285bb21de) (ReplayFast.packedGroup 6 0x19040d490648fcf06a447447d58fce44e43ea8fc8875303041d4817d11691ec62aa868f094b1294b0a465f8f6222c2158c2b12049195e7c1908103364342037c17700dd1766a6c94270bb1155632f8656817f155405f465f8cbe57f483148c99cf22324b028193105923264648197032605e478048c9abfe05f4b00485590aa05b40b58e629003199c349802c8ccf199c7d488c9212d199e33388c902da39aa333c8011f810036006866702ee242248ac7732c11244e1fe83f91d552426741818f1ca1240e47f865a91bb237483048ff818205dc1d448f7853e00aa469d59306e90cd6046833502d100b6016932a8d23196c1a588d302d61a42476d6ff1a8123960bb88c185523a2a436c86d0e4a05bc0bd8e588aab031c2aa45b7918223940c485b691cb3cf40c38f2691c321d48168f3d11b3069c85f487590ea236479348758342066c838486f9eb2427c0cd904a90d340dc34986eb90d221d233ec65b0696061c33e86618d26198233ec65b0dd61a3c43743e9904a4464825819d0cf90306060868f07d1237634790808a2701b4034851288a70d8c151415d8a2605741ba43a988a61a3c1d448db83c60aec39c48b591ca23823c0c95b0f0206240c38f228b7700dc47688db11ba16ea434c869116a3f02472c69311c921be437834a91e700042a2486990d221d2478d12d1f8205f475748ed8d2600da474cf690d1e3e0a473c6931ec52396346919891c3464c34791de91bb06240c386931e4d236e34988c0806f00dc46d8189030e3c7246dcf49033640ea460d0431ea2066c84b486f830e4202348c4530d220ea2392c86f0e4921d6866901102d644b2434c17902de3ea23f0c87511821f8443448d38696196c469816b0d1e405246cc19d1ee9185e30b808291ab523446a868f1be1234e8568fe502d643da468d0111de205c4866465ba262196a467d0d7030e421a15bc2b726fd232e82381a71ea9209641290c7030e41e2457d1112086067484b44a5894a22bc79748c78c961082431d17520be0b348ae41b1a47206c416247e78fce40740bb8efc8fb71f6c463817b02f23982429c85311963ec2016c863005a05b473048cb82ee3a7a464c16b02ee3a5a3eec7dd1e21231e76781771fcd2316324841c917b192421248b984a600aa45ac173212d22c6825913b033e427a14ec0eb053916be02085ae915f064c7c448878102221a14ac2950589227e03d80770a21221e03e851090eb2304818440382a2100a3b9c7730326061c858486f90da3eb40b68e6e864305741904863805a3e8242ace9102ee3e8a429c16b02da39ca425d32d1a425b8468d816b1a3d20be11e86b8905b3a140bb8f98904f411c88a819d213520960c5819120691316262810c904739ac0bd9010903f05dc0bc8eee8fb743ec3ed8fb6903346547b481a920c11af60a29260827304e435e480981665a92403cfc91d6e05c484f480182e23aba3f3c17902f639ca3eec17702f2394a070c0e12a3d1f6e0be8ea48fab05f475b47d3839a07da1e3c3cd078e47323e3c1e5142a06b498c8f468f832e3cafa8d088f7f440c15490e28f7b00c401a802f1ccd1ede0c8818f1ee916be02285ae8d7b1af47c6813b1f711ece0188033005e39723d8c7b1030e063484447b1a06a064c86d47ada5be3604032479d87b24b023cacf8d1f76069c78246fd8dfa088c11591568f1b1e348cf9071059a45b23c6c78d20d20b2482c478d85960b448b1478385960b448b342ab85960b4487542a385560a8a333c6671ea11e0679d818f20551dbe0cb8f168ec73c9c3b7907085471d8c1518f31034e40823bbc2c920711dce812818d20c51cb60c3819103264312395d06d031a409a09cc13f02711c9e393918b0782463a393c3cd078e4612250c4a10f1a508a37ed149044a46c237cc04b045e020a375d0f7215a061c83046b38d6642ac0d390248d6706840cd905e8aff15fc2be9190889b15ac22645c38d66170a1e9c22b07a517a60c185e88dcf40bc0c890c08dbb1d7c40046bd828204fc09b903c8d73011c40f46b38d6606240c38f008d673e340cd8f0485570a8c155819503223c5a330c68d20c919067b4868d1ed90306769868d1d9902fe3208f4901723a9205dc0bb017e0302064c6611ea102fe06280bf1c91030675780b91ea102ee06080c90176394233ed09f0d1a425a33cc713118d199e82181a9225d19863b791108cbf063c0c98f6a8273051409c8f92819b011c06680828cb743dc34690fe88a73fac3468fe487db114c1f68f008caf3d2481d81a921f9190606080bb1c9918961f385128c1318243ad8a868c1b219c3a946098d164c6a2fcc42508f117b67e08fa903123c322eac13b1171170e7818f9d031e3e2a2ddcf3d0b6f063c81645af807e3c922aac0bd0186392225cc041122512960cb818f2111127e0cb818f1f3511fe0c78e8688a7063c0ca8f94810b3c540428e72881316b432486cf27720b12201c0f3025d0f4e1e994de87db064478443eb84c6099c78343e98d263bd21d8c75f0eed0ea63499014874f19b4b0843a38dda482a1c8c75f18e10dee324842086d715cc2b38efa86af0d5c8bb822122910d5e11182272289087e1ab821f0452086c8b4421f86ae456c10f917886af0874115822722bd0d3e26889068677088caa543258b0a104441842df88fa0b56382837a85a7)) (q (ReplayFast.packedGroup 6 0x37e0a882a2810b5aec002836306e20db406f808524ce0ec410685030a0a1be2042c00507621c4406f836306da12143d285571a22110c21f95930c8e1e641d284cd076e121c07485d90c4256549df83f50bee0212083c3dd020d083693380470762140c3888505041a20bc35c86c526c602d4188801f0256253c3c6868d07d1084e3c582a283c358143999087031e3e1a06fc68b000a0f8c260888903c247fc688868b000a0f8c26084110426037c1d886dd0e22083428c81e3128a0d14215897c842700141f18d1101e6037c1d881510df20124267836306da083436282e90255078628283b0820f00e428a40e183463d32052cd2d1b75001600280a50d1623541f180e100021b0428a9275106103868ff8005014a23541d883e30d8e1b0428287390a8a0c7408340a58d160014ad886c10c9216a4490948307ce52eca4980830d8e1b3c0008d112a4208fc1d68344810b1d7c3ab894f18c233f4380800fa5ca21aa002d1ff014a00140ad95a1001e1464388872f12121cd40008365090a58ac05993bf2b1a4ab4042802101c20d1445d96af11de54fc4a789430f1a0d543498862819b42fc76f81711ff5003e00280a502b65684388890923e2003c264958d131a0d94066869301c71acc4b640cd842621d446c902c814b0ec405280c791e647fa052d1ff0e22001439780a508221cd42828d110a320214abe842b043e1912028c0510502038c0c9876e814b001439785050e220f9c11280a5018e00141f382250a0a078406685ba83c3089438880050e5e242428283e703c1089638880050e5e242411c8225098609d4a7593bf117649d41a24275818e089600287110e5e089413a87ef0b7509d60468084844b00148ff87110e5e24241128519010a02442aa86930019089638889091001087e143837480df05ac03740a5810a023405241e1814a2002083c45f0dba020a070d62b03c24dfa063c4c90986149a052c08501220382042c0b325e605a2002c3b10a0a0014ac68005001e0214264832b014a19041b281ad23061a348bd40a58d1e1a4c47481ad06ca4712042c66123fe00140078063010a190428c819b069502168ff8005001e018c34786930a32195a031c6610656018c40c868d1161018e34987e6801f141442640058a0a1c4428191ff09560ab426184cd00c623cc46d868b0cb610341f883ef0822102c1d1911b001e02fc04290ff1f6e43d48798379075653ec4068805072e041c3008004810b0ac4347912922463d641b4880d10061e1c3c8967d04e6508a007c65b001e021487f90f521e653f41bc8369101a20149fe90df03c21f4a042c21707e20ac4061868f1f9244a489194fb020e0012031d1ff11e61a2c28191ff0ee6103415684cd09921c4446d84ab07de104420583a30f7a021439380a5075e02fc16c873903c6087c11280632336065c7b64063818e018a112c13f028a3f7a031c0450ef2018c402881505cd087e8c481971ec9031e112822b043e49748a040a5a31a065c1d78f66810b1ef426684c90a0a140c255868f0f6220241d788dd014a031c1b48005101a09d43c38084814b3bfc0cb8e56810b02940bb808491bb4754437c1971ef9202609f814505b23fd23d8d1d7032e0ebc7bf4005808a00121d7c0d3086621f2173c37905ce0eba3b9c2ad09921c4446d832b124e065c0cc88ff0fde54d447388e8855b47fc38882ad0ee61ec432d4773855a1c448ff87730f6323cc28c87b1082210cca7e842d066e138436188088ee70ab48ff86610326146419542ad855a196c3b9868f006e10c448a47738cbe10c443742b18d1e3ada156d1ff0a061a2c49387730562061c0c782ad01a610cc23c841110f90ac63b982b103121a3c46e4773806e10c43b948dd8cbe10c479748db91b64ffa330c66111b9263606a95889313121429245f9873e17e2493c65b069619f40c684c906550a1e42b8287025521b60da886c8bd304fc2f4405182c20142169c29905a50cee0a0833a85f70bec68842ff84460bfa0fec2f303f9131606a8926866b03e419a43d1898a24ea1e3c3d1078d260e0a9970c92ef1b240de42efa5f20bba372c6e5146901ce062807292e33f5c12c8e7092db3d8c78e819d1e6925863af8757197d256e199837492ab1fbc392494f8ebe5c824a5c4d306bd23f6b738e7e851f0d6c1a9828e8e67064c0cb8f2a85b31ccc28288fd05b25aba4a4d509014d250e3af875716c124fe806894921951886388893f0e7218841be8942929305c47774487a9b251e424384e0928b1afcb3c4943a8f21382475c8eb00bd24fe38886c301d2138249dc64d088524e673b817d1f1924de724817d1e0924d6754825921c124ce16582c920b523c61328ec2865749cc19591e087fb0ff48ee8efb07f6474240fc81f11e122fe2d585a90c9a5b323a0c8bf0e810ff61fe8eed07f23bca1fec3fd07fe473a489d47526fe0ba245fc913117d230672c88c11d2122b649988ad213a05cc7e348ad915a05e47d74933a1ae406c0b59136925f1d3c19e492b926e3722478ce6902f64032392c72510da23c4744817d1f3923c60ba81731cb5208e478882302ee05e477847cb80621f2a494cf111ca605c47a048cf9252233c0c68193206124a684d9047033e44da493d4af0f1124861f394710c4d24260ab9514823f0f9c08f48b5ab0205a2458c69324e6) (q (ReplayFast.packedGroup 6 0x78c188873a93331bec60849958eaa32322e2c083123617124c8c70d26212636af182f0928b0004159485580720dd23d7c85512891066abe87ae80c302b4030878f083225b6336841c92cb207c892415d855a05723cec1570f390b9e1a882e723ed25263ab8c5c9067371c6be81771a71095e12b88331d5205ac73249459f723a9c0b8908e8697035cb7440c18696196c0b680c0853f094414f81d6926346944989076894300fc2504931859a45c2493ced102fa465a490d1c30d264602489c3410ec1244636186c90e7123fe056841b129123c61f3809a8f330facb0540898f320222477c849212206ac81048e987b653cc3e2437b815e0e0c1bd48af9262149211bc237000d20b641688e8904f209c45748e998ee13c4646436986d23de483a819b21850da61b48f41033a3caa276c4ed09e213945dd44ed974e13b45d848dd9e0a06847ce46e78dce4264889819d2089218e46e886320e6066c7bb4863833a0684794444d889a23a240dc81b11b20674796444d889a218a474c44d226a159c89548e78eba1d64586461d8c3a186c04148199032444c40c909903423d4a46ecf3f2182069c81748db8d421a6c9d3481b834223623ccc81b0f3123667bd90c5033641da465c60f2c7d22e69b1843e91631c4c3b344eb89de13ac56e48ad8e261cec36282ec817b030c05e8e4e8e671ccc9194889808600fc7b0487592ca04844f1418b90ea062c62f4875a18a06547a1481b90361cb481981992051218e2bc8563225d21260cf81a5207d20b627684e51901209e413818b030e41c2413d0bf032240b240dc18b030e41da373d3910dcd206640c90c103123dda40cc18b032a3cfa40ac68704fa4d8c221480d893e3c4a23fceb508fe3952404cf7b20ee063c88b4805a516017a159c05f0eb60aca18cc319119659aa401c75516c11f9e39f873b0dda50a23eec7132ad11f4eab38c970a6e32fa3d8cbc70eae2f0a3cdc9611975018606c959b0e9e01823ccc81b21391e463ac875d19dd1e367af9053031e43a220ac415014d1e1e299852f19a11de606c87ba8ee701ec97b476f86b202c215ec2bd15711d9e0f1941e8e6706440ca8f2887a705241e947278e4e13c42728b568e4f2d3c2768b468dc71b8436f86e317551aee187873e8d730a1444542b18cca0ac2359c6532a12212232bc30d0616020a322cc3d195206045fd464186a60d6c59c46238afa38da2aec6230ecd11ce2ae864086371d5402f431186360c42236c47308da020a320c6410ac615ac89946238ae615dc2b7912a8abb15743114641a3c615f489b46238ade15dc89a421f8c46087a310d001234a0aa48a944a38946069c24346019eae069c82445758ad215d48e545d9a18a40040b88ee48b731a1c22e8a84899339e43e688ac89833fa40bb8ed0894720b482344878fba3d52206cfff218605c477140c7ad321d5406343ff8e2a2ba21f4c3e91f8e3ad40b8909c844b0d4c11243f98d0e00421facef3202605c486743eb87d60fd413182671c950fd64788e4e87d70fac0b883f187e2098c1338f3287e33ce413290a687d70fac7ed82651e110fa61f48faf02da39c21f4c17702d63a721eecc1d05ee2f1a1e6c6712b9d03f607e8cd911720cf21d7c2ad05f10eb63ae85b8874702bc1ff83f91a650e5e32686491b221a921c6d0872c8e435a1b4c1a1034e40c21aad0271e6e063c84742b7856e209a18cc3190322063c7bc4319a0ea065479542b7856e06440c390c2856f40c40c59074855b0f9c1f186ac841b02bc1e683c11c55031e0c08c1c8027000400986cf0d82031c2ab87110d620eb48f840c78aae0d1418b80130d9e1b0438891f12a420b143be873880270004242820d018e14143888503055a004c149837106c609f448d827b0092011c3588b5b12225ba4151835b0a3225d2009c5030a0a031c10682ad04e20db41b1827d12360d2437c844512de2444826801314650ab610680051a020ab410680050e2212141498bc3064605fc65d80c706c606f429c8b5d02160ada156c20d000a340465d82ad18b909d6023804d087d083610680c70a0a140c48d85570d61083600080c7041a1c442428293037a47fc1b18005064605fc294875919a209d45b682b786b60ada106c20d018e1414281837106c6246c0248047002e00640b482a2841b00042ab8005018e1d641b18371041a15340dd911686230c64041427582162f62063c275018d0b9e8fc863885b3197447142b18cba0192144c0212d5109d63fa8274850f0e341444275818e0004388800509c60a1c19f81bd05620b6404b8759178632ec57c86e3276e042c44a882b0fb20a2425183830d7609d4b6f42d985b21d6460c8bc319762be429c93b702160a0c44a882b0fb20a24b6f838304eb076413a93e485b30c3cb2442b1867e000438880051a022f646688b0b0a5e042c158836506de4ab44c6854d056e0d646159569122613244b88fe8856f3ffc287900085630004668810b1a0214bc0dd854d1f8a143c7e34287800a0a1c9e793d10eb20ab66878af8850f00040028c731a022c2c106854d240e1ffc45484a70f4a1e6a140c001068909d633893cc844b0d6c59a421f8c3256144c7403d8cba00f2106cc7306a22db2042ca3b0eb229fa002c005010a1a2c1b693a30761041e11a82b681d35364af34085810a00143458001020d) (ReplayFast.packedGroup 6 0x5741b880f082bb03c41a2815d2b26306caf4415d949203c41a2815d0e4a1d2c42585cb06c6095c1b687af038e199c312816b18c60a8a0e3c7af0d46201c390805f0aae142c393816a82bb03c428c836d13720d8c4ba8289068a057452d838512161a64514415d81e214641a2828914920d8c1b6827b070a5a3434286bf0d8a50e2078c15d01e2292ca4a815d01e2071c18596b109da02b2186d64d0e990c2e0ae81c701e20c2c186848907f20d1447495a1141e15043a58749015602b40118021138d122606c959b08b25ba21fcc9d702b9071e0ae80f1038e5ac43e641c781e2057424480190dea03643bc84590cad057652480f106de03c4a4a834507f203c40ae884b0e4a0d143a4814f06c2295a0aec0f106de03c442d851906c225d43ed834526d2057452d830b044a1a4c347882325721f520aec0f110b614641b0834526d225d42ab966d07f229d40ae81c70862276c25144ed98360d12212c16f21a627fc8994419a5561494361963688031ab42ef86aa87830f041e58e24870b19ac9948418849b55f412a41df83be1dca0e3c9e706a61002078ca49038e03c43fa93f681e30d140e3836501e20fe20efca310c4a0332078c3450cd610940e3929b255a03c44b9958d01ba056c318854108625a7c2ab91d90f0a077c43180e310f20934391805f070a20b427680a311820674504472786b61c9a43cca310e46017c1c2882d11fa028c749881f8336393a3b9d0c11dc205c47fe4631ac9a5a32312c7232e3d1096212956d038d17e6a8d9588884b14649d081c725364ab41a29369265219ac1cf84250d561ab42bec6850c59109628c842501ba5a7c343878508975a94abe881e838f03c42ab857d0a3218c43ed89b9038e112c3b093691ad61f54b108625141d112e2be851901e218c40e3876113721f6c9d093691ad61f541f28773089619cc2fc41c78afa146434383450cd60dd499481c72afa194c40fc02504a91c264b2881f1f7e05f475646318afa14649d08489004a18c43e695e10fde572c03d807903e20d14339841d29460e7c37892872baa02cc2f187088c631a1caf089d48afb292407886310f5e155c1a2887906ea142c1a3816b0e46017c1c2882d09da15f405187e313da396a318c631085e105606c84152b3518c64eb855701e20d142858631141d275e4eb845d2b35275e34389d580220d1237ac51927421f341a295cb00f64da437a46318e9615043a480ab015a008c010807b00f257ac31888e98d2223a2278c52f13ae13c4277928e9063126ca7d40f1a96a53044ea89fb14c2045c08c8027004a007c078807f00fa0e6c0f88a69106214943a4874b2bd6588406088e98bca1d744744a6980fa01fc335969f2ce618b412a924694c3275408b85452ae10bf617e821493ab1fd44ea85410ec12976076848881b7036cb3f4a5b8ede29663af82ae94af10c41514a5381c61a4c470424d849a06740d38f3694a31f840b787230ade017a0b7c16f1d3205ec84c416f82de05d47584a4d829e0a8a525c0d5182d29261c882b2948f04b4098802501ea50e2522d31b194d28ee8008177222d27f638889fc947343e42bc90f6941f15741594803941e200c02f4a35946a0aba51bc2651e9928d63ae890a94633fb476a817121691b76a5a91f0810b1b740424a0194020fa2409ce951f4e05dc84a416b82d6204a429c44d28fe11ca403c853100d28be2f2931b18d509ae341826a945b287c12088e7154528aeb3d842094531c843ea4a2589fe4372511c01321b9287e8a8917f04b23b8a50dc64b2639286634392110d5528467e9805e941f1d743ac8b6e941339140d08e74940f3b848be8259229d281635586ad0d0a5aaa500c56b0ac6204a4ffc16d1ded27f628d84da93f7046408b893380ee550a3c1c783126641aa2b4c17b02f2390a168cf931fb20b447f64185830a3fca27cc22709f115862b48561102527e67768177201127de0bb8f948bd317a484549f3883e579c3f795fa93d31afc36184da93cb57944f2817502e6398a4f2ce9102fa3e8a474c28d19751dfe02f828d13ca27a43bf48e5a12205cc7dd4777899628922f3c8e90bce124a0b5c16b1cda05b47d5416b82ee05ac74c45e98bd2397c0b68f9e8bd305dc0b58e8c89f3086c85241838bd2060c27c461795362aac0c08a9889f344140a081451f85113e1e7844f25a213e2114c2292ca9140e28285030105185630a86168b6705ac47243cd8eee40f20e7c5b3039e0f324f7c23903e127b60858c4893cf37f402f4185830a44223bfc3cf0efd049e08c811727fe049a27cc3cf09f127860a9951693bb05c480b49db8ade15dc758817d1f85275e80b913302ee3bda4ead4b5022e123429249d38eb21d745ed49d18ebe1d6467649cf8eb22f6235ccc730d722db24e5c047009a38d24e3d5eb0ee52716ab591ca93833fcc76c817d235d249e4938fe8937f02acae280ac937726ec4df817b02de3a3a4dfd0af02da3b3a4ddd08d21f605d475249b7a16e26dc0bd816f1d2126de4db908e937326e47f8910702ee3b5a4dcd61302f205ec73149b782ea3a9a4d9c725066625d24d8ccef05ee304a4ccc705133126b63868d1c9357329c3ad8ca8934f1d6c6164635913218d2027c04f0e7d26663838998934b308c67749a385220b124cfd53b087d26763e095f89337163ca9089748623)))) (q (q (ReplayFast.packedGroup 6 0x553a063d525015e0e0c36386cf0b4e19242d682c50efa4ee442e807d05d204c2052c16f0d8e0be4078833f0686193436786492aea106c1b6943f0bfa0b14b4780a50d4a5b8ca4f80c700bd0296b80839d162610c4b84820d0b5e528452180a4883705bc17c83f98c9a19243538375070b5b6435542f981e205bc36786490c9a0d8c35386ab23b208fc1f2807d05f2535c28a94a685f305bc36786490c9a0d8c35380f10d56476411f952502de03c467a8361067e50441af424d8522495c17c800683bf1c643b384d124ad05be2ab816f06de0dc41b280f1067e0d0c1268385019e1fbc254967f08620fe43b08517019e10ec218967f255a4a6c3f780f1080207a451a81de87f312a44f2809703fa189446843998bc6189a1c2c16f01e20d0c1b28371049a0fe4abb809706d10936078833f02de12a470d851906860934148809711d60eb43c8829509ca420a126c0f1067e05bc1b783432b6603c414492ad058a07cc3b0866905121a1c12692a0858754ec309891685771a1c21893a70d5505be0b781cf81e20d0c3b0416f839e05bcab141cf81e20d0c0b782c305760ae41cc81cf06c657a407881e329ae598c3b09465070a1b9c41386250541104e34c8cca839f0e6407882c305820ae415d83430a8a073c3f7841a839f073c29289770825073ea6b80f103c6566c0e78a51136d112e1af8374873303c41a1876101e20cfc1618519073205bc1a1844b28ca0ce43ce8412889703c419f82c305820d0c28c8a5d0837201447383ad037614bc91d42e3949a0dd2161c2c302de03c41a182e32bd2558c3b042e3858605bc078834308360b8c3b0441b81e20d0c3b087f5015a566ca8d84138aba201217cc7172b520b12161c0f106861d8407882c302de0d0c171d2a10cda1512161c2c312ea03c41a1838485871c94078833f27420a240b7834306c20d8c4dc82e30ec20b0c023843101221ab414b82c5147e19a42e542e38baa541c0c142c381e2252c185803f017e1f6c39293a105c64a84334866d0586526c35642e38f7a142c17c82c7100a13c41d642958eb21d7461641cf897e5c220b7c64f0c9603c419f81e302de1d3cb2d8077052a297417181cf0a490b8e07883430dde1d8214ac16f0c96193c52080f103c60a54171814f06e90b8e078816f05c60a543f782a2852b193c3259509067e0d84359829485c705bc327864b2a1203c419f96b2852b0a5412a416f8c9e192c07882e30576104c0b793a706e905be209816f05c6535c28c82a2882703c40b7834306c60fe6ad7876087bb05142b442e381e205bc28c834305c618c213bc7f10fa209da171c0f1067e05bc28c83430ec20d8c50d8517086200b407881e306be200c3b382e32a4e17a42e1826500de25aa0b7c0f10686078c1ee872529ae193c32585250d9225dca8e807710fa20140b787e087bb193c32580f1067e112a17cc8eb075a276c0dd869c83fb3bdc4ee90d2839f1b24a8e4115815e0e0cae595e1118903c60788341039e045432886cf01e207f419e83630c9a1924955947f0d561d820fec6c70d9e16a42d68dbd0666564cab687cd06ea0fe4b5841cf839e0d0407841cf8ec217d407883dd022a15cc209841703fa1bbc3c7833d0d0a1b140e7887308364a6c956837105f1106e1ee81150ae6105c0fe80f10bea1bbc19e86c5039e4a9440289fb0fde106c1b683ad13a606ec08588dd03c917d6078835d06ca0d8c3b0841b87ba15cc08a841b08261fbc50289fb100a200c1d689d30376042c7da45738a8a0f7607881fd022a1fbc1ee87610cda1a1c52087f487bb4fdc4df80ad0156566c3758077003e094c95296b102560d543f0857307b907f607883410ec20454ae595932bc219b450d92a0822b045436781fd01e2194419e864d0c920d041b28363109617cc3b086ab086223b220cc41905960b2473d902302da40e220cc419059a3b0c876816d214d177e01080252b3202d208ac0f1068204543b0416f8ade05ba2e5c5cb084e02d22b4c13b0292411220cd03f1cfe05b481442a1947a42d208ac1fd01e210642b483710bbe054c08a958d05421bd22efc0f103fa10642b4929b255a0dc41b785df0bea1c9e68893f48beb15a41b880f1068207f420c929b255a0dbc2ef85f487bb017c3aa83dc8beb1a1c956929b03fa03c466c880324ca1c9cb308431086e192c200833d0d9617d2393c3eb01c5177e66c92a5094625cc50d456981e2177c1b6841903fa15a42f9927705460a8421886f594360cf2318c38504ad177e20c837503fa15a42f993ff05461b9c46d85cb104e1a7c312857900be1c7c412910a8ad303c41a08419100607f41ad8256883303c41a0836506c656bc20c435586aa15a47a5819b207915a60c481871e3d10660fe87250832567cb1b44198e4a1afc20c43f9931a0baa0fec3f901e20d0428c856925364ab41b8836f19fe025c71f8df503fa38122b4d4b509db52446ae44a3800e51cc10743f98946146407883f906de0dc41a080970d0e4ab4b2980f1066625f433481f90bf2155c4028a2d075a274c3938afa8947244c0784489aa0e121a1fcc0f1296a0ccc28c83f8890f0c2c4ba8195034e24e418c43f992ea03c41a0838586b6200a185c4870ad224da0e3d101059a43b20aec68f2e2503c60ae85f301e2071c08c8117003e01dc1b88363016a0a8a0e3d4b502bb) (q (ReplayFast.packedGroup 6 0x103c03980af0706218413d954f08120d120d9c40f022a193432486a7070a476411c807310c21342039c07300ce01a40d9954d048e07fc039970f0366013402485870a86184a0ffc1ff048f06cc311807283ff06cc039806d022a164c15941b380e606cc0ff811505f2013402580490d8e1b342d385a90766144c1238a21141a284c50b85fb25c65bca0ffc1ff036714fc08a8073009a012436386cd06f60ecc0d9858f048e28843aa8a26836701cc1bd86cd0d8e0ecc034806d022a06ca1bdc11500e601b42c1858505670e5c0a281150c110516b87811505f2013402485a70b52287452a8a672e06369a039c14506e204540a2836d05660f641e480730722528402f875f0bca0d8c1a088df12160dea1c8c1152942017c272836311be290c1bd42b3828a0e741e4864d022a5b1c1ed843c828b16c40a283d900e6045432686490d4e0dbc95141458baa05141ec85b105660f2403981150d8e193432486a7068617cc0938b13048e0e4402f875b19ad051603981150c9219342d886a907920f6471c8cf90c4a0d840a243d985660f2403981150d8e1b3428594dd07b2535c27045d58b6201cc36745b1822a19342d485a70c4e192435591d900fa0f2437782b385660dc415983c900e60454057864d0b4e19242d687610d3a1a9c1a1836503ee17540a285b119e51d8603986cf0d3b0acc03981150d3a1d2e95691d886f7384c6dd42b385660f241bd83c905661b34ac9852687f30454b2b42b38c9219341fc86a700e61d2c05783830b4e16b4a3f86cf068607dc3d683c900e60454419856b05651b3e324864d0d4e13921fcc1150b52169c31383f9068e01cc1e4874b23b21b3c11f8761068251fc41987730eba0a344f38c41196e5a8456f4773822a153402f4761822a16a42d3862707f201cc1e4874b23b208e4b6c86cd09a20ccc293474b822a19342d386490b521aac31388d50b5a13942d3834303ee16a442f81150bca189c679875d2e064f946ec45d7867a15ba272c1150ec11346367856e879301cc0ffc115014901ce27280730bae0e742c2858f0b261564a1f836d07925284a6b839d022a02bc01a85a900b2529c0ff8b132e021344123931719ce592c40b44e58bae01cc1ce84e50b0a1934a2785932bd20dea328c3430231175e03986510bad1bbe366878b0a4d19462c785850c9a1b34a6b94a70a4e2c4c70484468baf01cc08a864d0d9e192427284750d4e33fc11f80730b0a14fc36683450bae149a272c58f0a7e103e08a931b0b52169c31380af11ea267420740738ca201cc36685831bd901ce377865109ca01ca3a4d31b13391bd698d89aa89cb160c2c8837b86c61bd20a2ce410ea23852039c6ef0c9a19442c185910c9217243a481150b52169c31388d506ea16b43a584e5042e01cc1a181f680e7045498d85a90b4e189c1bd80af07063144522899d14fa38041c983891b9238cc69d814500e51d2e36782c510960ccc29f83448e930d8437ac8330ea21fda377c6510b061fbc49d46b3a636314447a839313551a7608a864d0b4e19242d494c68c6304542d385a917ca18c2328c4f106de0dc43124631822a169c2d48c368c4b045432685a70c9216a4355862711aa4e6a311c06900ce070a309c24707a117fe5d98ba507262f3a25cc497097117d62c895888b9737d46f382651aa911a623480ae8aef02bc01a8dc50d7a38122b7c2c50689004e27f801289cb169c2d681f289a359c4b9344bf843a086c6f5449d893a370c2b78dc4893b15dc3114469892e12746ba440fadda38ea1e8c0af0b4e26f44f1839314250f061e080ae8793172cb8b8dc2857f02bc1e483cb1c59045608a82bf097e004c36386c106de23c439c4115857e04540ab83d107c617fa08ac115081e134442583d10c9a16a42d582bf097e004cb658469088d1346268840fa8fe0f461e886c70d82103c39c83170be90f4615f84bf00260f4445f82be87a3139415f87ef07a1103e15f840f097e004c45f440f857e12fc00982bf081e055c1f384bf0a1917fe25f85fd802614322fad3ff057d103e27282bf097e004c15f84bf0c9a169c32485a92aaa4e2c35585fd2bd10afe36386c10e760afc18b9494857f1b1c360873b057e17d403d806701ba103c97c45f5897e1b1c3608c170e750afe36685f50a3e00042d386c70d821cdc2d4873b057e4b749a8839d097e56ba15fc2bf097e02bc1c18649084223ca15fc5ff0bea1b1c36685a90b5651fc6de84db057e54ec97c45ff9c3217d62fa811589da045495545f58bea51fc26845f58a320004a4f86c10d8e1cec25f80af070619443678361061e36cc19e82af1c1e1e6a2e5c149028e36e225fc5530d9a147c2a985cb097d175e2d685ab02ce258a25fc4bf09e21b1c2d386490b521b0439b873b25ba0e7498393508b9713fc2e545d59bae1d446e745cb8b1e22fa2b9c5530b3515a62ff8dc289e3154c2cf44e589da134628c884a897f1b04363836f0e7512a636696ce88f301b403384788877017c14694e4818f006406341cf8bae285a0b7ca110eb21d7454340a5839e05bc32480f1014a10ec0a983710c9a5634355443b86e21934367864906de0b143be86a68837106c6de92aa8837535c27643858c9a19241c286a685f301b40358cfe814b073c2ab80a4818f01a408940a582de106c17c80f1018e029220dcdb32db2) (ReplayFast.packedGroup 6 0x1c641ba82e905d604a437c431386260c5422a43f784924cea1eccf0b091e3c3a1e8c64b0c9e1a920a1d3f302850f2624989028783008c014891885c700d417143b586b62dba0d0ccd3195233bc5ed81a116190ece6698cef185a2f6c2a7812102163e6a1d3c0f32486510c09643a3861e1c4c3f3439d99662eec9ec8af0872b572c1ca439798ea55945864395a7e602ac0568051003e01dc096439182c61db21c2cc7519521014586410986a604221c1c29105d9050e0a182a286f72194187835d0e7e3364465437997ee060461c42f9858e048444e904885df2034b0042bf980a06046234117822e52d4246852685670accb03819703263ca2159cf85226909862a7884684bb08141f442478a9e05fc5dc8ced1962322c1a983b4842f58742f2405d81120174477872d205108568198e8702da4122106c4db09b21b2c11f8916840f20243f781fe8343042c2a780a31ce1062e0cc88ee81c303840c581a5033206b4798418b81c2062c84e81a11ead0386103820d01c24242106c18d032e3ce2103c18b222d08169f9814300a10516908814483ff28ec77241cf806a146c9df41b38d8a243a0aac6630eae1d1c44791ed242a1d4c5af86b7266e314a01ec75719362d045d0803d18710516923899e828704c4b1c8132822b00d4398814e821b116c4f940fb944a288a075c161103502be457852280e70bd4103405b819e016a02ec18d109100ce2988260801300cc004405b8096081202cc6c307ed010e1a9825c806b045401a806d00d203ac28a8035039e01cc021403580e600d4021c0eb00b603ea01ac073008638fc01a80eb01f61934324932900b21a9435383e304f6247202cc1150b4e16a402e404381d6051401ac07301d603ec05783830c9200d445e935700860164aa1878880b301cc71b80af1af2126c1c88e3f0706045432685a70b5a47acada871f280e3312021c0af070601cc46280fb022a1d2a01ac0731c6e03ec08a80af006a010c71f810d2982535c26282a500b2365c69b804103660fec71794a716260f4c7028373070a0bba086c073021a34dc71b80af1af2126c71f81150e3e571a021c07301d603ec1fc80432cfe35e2021c073021a34dc08a85a90b4e189c34580af1c6e0f2c0a1815507f638bc1ce91d92e0a37d410b82390186010a0aac0731c6e02bc24d83f901f6045436386cd18f220b4052971c81d703ac07d8073015e0e0c32486c1118a1654a62846f06f503ae07d80730d9a548c039932900e603ac07d81150d9a07fc955851f2ae64f2c2c684690746051e3aa8c8281d701cc05783830c92051c71f8155283603aa0aac0fb00e61934324859526521a9415940eb815e03ec039810d1a6e05543c495b301d636bc6cb81b307f638bc2c6819f1c7906ce03980fb2982045405783830b4e5bbc16094b3280e32720aac0731c6e03ec05786cd1af2126c1e083fb1ba238ba0a3c073015e0e0c0d98155118a051a0d9c1150b52169c31380fb0b2a0f9c1cb4147822a16a42d386270d16156403980af1c6e0f2c0868d3702aa38bc1fd80c508ae208403980af1c6e0f2c07d8035028e1e24a6080eb1b2e565cb7782c11c0a088c6ea414780e638dc07d80af1af212a424d8143028d055629680fa828f01cc36081150b52169c313968d0ab231f463d8c8119061b6432e8747112e4adc0a383a52831051e0398e3701f602bc7138379072a12ac70d96fc821b4fdc07dc115015e0e0c2d385a90b5a0434035804b009a0be407d96f31b92293c0f994ac81f70434063810d00d201b407d8073022a14540e784690ad215c44f54145822a4e1c0a2410d821a03ec039811523fe142a021c0731bce010c6fa80af006a494410a964527e6172a0a2c1152d59043603980fb022a16a42d3810d093a10ea086c10d00e624aa086c073022a02bc1c185a70b52189c1d3807301f6045408696d92652127402f87d300e638dc3918e04821b01cc07d9497021a091c3e9410d81f604540399497057e16a42d385ab1b8a38dc7178155028e0434a9d83db24fe12acb6395111bce12fc3bf410d80e602bc07d811500be0a346e28e37028e389c08684f5107a202ca97410d80e6106cb7e40fb822a1b1c36681b3021a03ec2c483b314c903ee08a82f9009a01242ac8073015e169c360970f039e03ec23783c907a2369c0a2853507265a3452f41458032005c08a85a712fe280c2fd89f081f7073c08a82f9009a012c02480af0d8e19340a280fb041a18c42568497102e20a2106c20d00b202bc01a8e3b1b3a12e471541cfae1e045417c804d0096012403985a91c7e379c71396fd039d0f260268049022a0be4b8783d11b4e012c2d489d9139a0f042748816821b06cc023804d021906ce03993290365091e03993288367091c95e81b2848f06cc03980af0706231408a92ab249e227ca908246878304542d385a9296d0e4608a85a90b4e189c03980af1c6e38fc6bc849b0c610dee08a85a90b4e189c05782b306f6125c3a48e3a86f7045447a42b3822a16a42d3862700e61d2471f42478f7613b20d9c0730b36168421483c1022a169c2d481b32dde535c02c94a9048e0acc23a92ab0f1652d403e82a5058218b4a5081ff0dfa15da159c073022a169c2d4862705de52840ff424780e6169c32485ab2c2e521495541ffada632a429b8cd2836701cc2d081b3073a))) (q (ReplayFast.packedGroup 6 0x7be0c2803d0b0607bc19184ff0a7a05fc058935d06b2081c10b8cb0840f14a41034217824208141999076840f1b840588707040e2d549f888a10ee208569a68aee840f02c4271847d040e2d0434182d4840f02c423e87070cc6081c31d86832622083619f8b16840f11f416a80b083df1d5c0c2803d0b061dbc27f935d06be0174a9082070a9e05fc6588c6d15dd07664888526830b0614307803d0b1e141c28486ae83171b1417440898e26078c2d8940a80bb02240c5805c830b00f42c185090a0e13fc2c7891b0d5e1cbc39a872906ea0614197837f1529061601e85090a0e246c2c786af0e6a112c01e858f0a0e142448d86af0e6a1ca41ba85ab06ba11a40c2829111760686ae182ec830b1d0c1a241558c0a00aa043c66929ee182c983861b12ad014e15f85e480870a1408594be807b14fc007c53d09e2010c01e800f08ce11840298155010e11940c283230eb605fa0aac4f100863444ac58465001e00f42c281550342045c3ad8a2f18560ccc32641a188ca0cfc0c2c75b18d5014e278846708c216142948053010e11942338461030a30b41ac87a51a2a1c0c2d28cd31a22058408b8bdb0dd2042c14181a124b24bf403e81d901e60fe463a8169073656f404894bf0ff2065c1ec92e883b309fc4ad41a189b210b4b008193032e3c020c2cc2d195211942f286590f4a3444242846708c20c4c19f83f9073606140d0925900fa4d8c31781d90d662674437912283b331d40f18ca90ba20e5c58681d90ff6028c12296d08343119c26c84db2c4e10b4365820d08aa0b1425281ef0f81061607f838480a713c4688958b0b0a014c0aac4f108ce1184043c4d302a9014e23285e51a2230b42048359114247cc029811717b607fcade833318e9014e19f8396808714f4029800f007a13c42c2846108ca119c0438657030a045c02191ad0342085c10a82ba842f1bec0b0875b0d722f620d0c3d712b600e44a040438bca33bc5ed867b008631d41eb958b0341061632b833f052206148d68217047e51fc31783e90a3607a210bd4d705c24d8c18a82158eb6058c63941858bca33bc63a867b00ae2c32029c53d09e21194007803d00a6021e2a796a319dd014e2788465001e00f42c28053022e097444e83b311ea1d6c6158ced042e2bca029c4f108ca1184007803d0b0a14a4043958b00a623d419f89a507f228bc23e839b0cf61d6c3538c2d070a126c16a4087840a0cfc4d28a2f0242269a029c4f10b0a535c0e88313054a119c232800f007a112437a88f526c60b847b982b3150217946778c2d09ce19ec32c840905f222940dc884f07a61af41138694801f1c6c01e84f10b0a021c38893ab024e14f4242840727aa119410a82c7061e04a40d9873f12821ad41ea837510ca10ac1a385f72a620e9423387a5085a0bec104818504b6014c5a28c3d001e328a029c053048e042c1c9871c84b72d9c6348d09001f003c19442479896333400795bc80a72ecc5e78bd500a6479210ac465048d021e01e84f1080a1194278830f0e7e0f942fb87130e761bb482781b30a7a0e8c9e282c70e361614224852908ce149c10a958b296a0fe414486a9074e021c9f081250d1205a4048844707aa1904174825b0a9e06163de888906c602fc35385ff030a060c50a880f098205dc94783cb2031096e6478cb518ae2ef412d8ce2880b13c423284f10b0a101423084670b6a413c293889d0ca60d12202d39f062e1b2c364873f067e149c44e869687f34e841e043d7929a4a92170c2b30e463dca01ec03d08ca13c2123d3d5090a51041238526807b00f498d415587f20d1201ec03d27aa13c420383d7074a12142c2852908ce5104293842b02a9091e0799259247e4d1a0aac40501e6058438882e10b6a1b8c0d9873f268e17dc3e2927b02560ba44ad83470b9619543a38897111e4adc90a886b158a4c241938285162900f629e931b09e21614294846108ce16d4827852702c21cfc2fb81b30eae1a749e28713048e1cec35a86d5042a089401e81550d06316c5a88b628d3b118423385b5209e149c0b0889d01621a743298359022e091c1af82068d530bb40af87c48d4f27e4890469d88c2119c2da86530e7e06cc34bc69702be08fc22a46978f160d7c42a46538e7e0cfca5a815f1282256a1d3c1b3209e1c4c35a873f077a52041d387c5115908561ae83370cea0dd4923927a840b081412e9525042919361ac81fe8577435439190b8806b00d415d41df806a077a324c0350d2d104e01a84128c6300d4b30462d806a25f2313c0350eed189601a89e08c4700d47a74613806a23fa030c03500c1175601a88b08b7300d42dc45cf806a1d9a2e5c0352d4916c601a95288b5b00d4802414f806a053a2d5c0351211135601a84d48b5300d443d45a7806a25da2bbc0350b9d134e01a84d2837b00d40de4571806a29022b4c0352c55150e01a96ae8a5b00d49504513806a5a9a27ac0352af913b601a93a689cb00d4aaf44e1806a558a149c0350525134601a9508898b00d4a7e44bf806a545a059c035016512e601a951c895b00d4a8a44a9806a519224ec03510ad125e01a910c891f00d49654469806a4cca22bc035249910ee01a887c81df00d4077441b806a194a207c0350da5102633d875b245e30b2202c71106210c5686a871f0e46436c85c8315096d0fe614c835d0cae) (q (ReplayFast.packedGroup 6 0xe0e3ac821886131c4c1844201924a29cc10089868613012c024830907051276026804b0d0a568a241c70b0d01120624287110d6903e607c88f702d111a63688307037a0b12081d6030e56064c081429783c60a5c207445d8d062d7a225d2b508962f6c234874d0d861174990805e88bb137c234956108962f6c5d8845d179a156429780f11bf62e8c1d083930a9a4742234c45d08962f6c2a084df12a614fc07883f907422f345d88ba30726017c0dd8b9306a615348908365237511762258bdb26d211742a08ba288bb2aac26f8b9308962f6c9b484578a7e120402f444ba4e24ad4217931a888f0a2c383888a885f09bc34384ed260d09462c38250819303243db8762885741d473f817d1f29104e85a906703363dba204c0132755101631685ca87b319ac296418980a2535c0c44315862a133c9ae43d38a7208621e3c8bb037a4e7a1d9c00105190e9e0799290864b1924192842f08350e8e1e781490ef50e76a8d8013242d0e5e4c585d2872b17f428a43858026026a1bfc3e50f890df69d0824686e7048414187e8869707040df8082866b1a8c2d0423b8a6a4e9210fc3330fc107b627f871103da4c3c361970b0e7e087c356847508ee16d210fc21f09fe07b439f823b0e224c3c361970b063e00f44bc837e843f13fc0f6873f06e613fc0f686ad0b1a087a0f6d3d5066a11940f6826f029a033c4c7433589fe1b5a171c66d0d0e15c43fa424386be0b8a10fc24305e901ae29e866d08de0cd4379965f0b42035403581bf043d0cd6b2f806b0c3211bc33686f30a7a0df4292833508ad08d61878049009622b2035c23505ea5a1429e88c300d201ac036834a846b5a14237853d118616842848507046a01ac1a54235ad0a11bc29e85a10a0e230c336841d01ae248c11a9595073e008c4bd437f8e7e0dcc2d04315893a3e02189c03d0b350a3602f828d04310be67ad85b085b300f42cc424380924b1210cc2f9043231041218341100a09a622e84e10cda515412785b91202155c8b2424396920d6c3418c7905f21a1c56f824304d232fc2a287d323fe32ac5af8755114a228402f87c30ee2097c44982712a5632da134c2190682310210cc2f904d21d0c40282191752078c16c8cb90c1e1c3c65042d98cfe0b64655835316be22848f9832916910b6616c82191752078c17dc71100261cea16cc219062e2ea2134ccbf04320d0c5d44219843232ac2a7870505ce2d2210cc35305b232e438a826919760bec65f8adf0002017c15282192d4232da17dc2d9197209a465d87432562201216cc2d905f309a465d42d995be2d24242870306a60c8ca0e82e70ffe151c44d868723fe149c29493b7197e19ac20d82bb89ea5aca134c68b128a2582118c7110ad107be1188c8b03de323c000875b191908c659e81ef191e08c41a18b9884630be40f78c8f046230c456783510cd64c542fb9619268a321a118c1ef0682323a0f7c1ef04d230c417d874305f226f45678755191a21943ee95a705ea31dc19f885d29ae321c15d8b1904622e62134c2fb03de1d5464695a7167a31dc16c8c8683df1d5c6458bef0e0e0be44de81ef04e209f413d8b3d08ca09a49f887550a8e3234491894684d31d5c6458bef159e090c3418359114a49b413481fb04020c4c64441ef8eae322c17c8465167a1d5c64586ad132a17dc17c875719162fbc1ac89bd05ea07bc307859d1912151c9464313a09a265217dc75719150be617c8c8500021d7464642f9991e1d6464242198d0a182c10c42e992f2120a170c75d18e90b7e1a996a0831b078c3888317273e1ce4282898e831306247e38f0503463e720c4c18d1e2606247d7418d832e063478142bb81760aec01e82bf89fa140448d42bb807a081c05d858f09fa160c8f886870f4a09bc200807926c5098619f93fe84bb51f454a42518b0600f2123c443087e1a24b65422b816a26a2102c7cd125d02ee103931b007a163c2c18205040e227c443853d04b6098412e835d07ae091c1ca936306da02ec16384a302723dcca39800700520944b6581cb2c36104c2d787b3094a08ac1e3888084c305449f0812d004a007c48c425d84b6221c44f825d26c63c6a12ec74300a202d43438527004210ec53186d10cd2195c0f9856e84b7055c3c585a70a4d081610382052635091e356953712b508163aa8207007a091c29e858309c6081412e8bf91686323434182de840b290c9ae825b180e32cc090854f04090976103803d048e1b8433189990b06163c27185290e8e22643d182610782058419f825d073909864cc84e304ba2d5c01d8af12d96090ca1986e519c1097644791ed112a4aec2a7847d09764fc4ae442478a7a00f42c78583040e14a41fc935d0eaa242c1af825b048e2fe461d8c951919096e60382611965091e9d28247111e31545ab92150651091e33184e3274a2254415888d0726091ca1996cb0075091e5b288e318cd081e3ab8217061e061401e850909fe160c103835d0fba21941ba93e103ea0382103c185007a13fc1038225988e32c45a687050a9e551a103c185007a142410b871309fe160c271853d037a089410385b127c21b0c293422598a6322c5aa866311c5081e1128207187231b456b420788fa14a43318207048e146c2ea8b9111c62c5a123c54f00a24fcc1f442178eae07ba103c6e12d2e5b72102c3330409) (ReplayFast.packedGroup 6 0x4463e87e50bee01d2092c04d18fe07b463b801118fa0d4c2a784a7114247cc1948b3a809b0e0c641401198fe06140268c81028e2e5c02686850cd604945668465002250cc352827118f617dc27b8341185d022e0458685061201e4174408b8d0a11d40454125824a32020c2cc7f030a0d0c6414185809a060e3aa8c80809b060c0268009185d060e2598c830c1e0e0c13a821700eb1194034c2750d5a168413e827b00cd01362598c8300ea54c41368c7b0dbe168c82681fb159a09143ac821904ea07b40c28c77009a2fb41a681831675013613a860f04160c3c35d8069009a16720c1c6830e0a12544e482d70ffe12d48f741258eba0862027c64f0c96034c21d40098fba2194187835d001204941ba822f07a6013a092c0dd029a0dfc35d83e30b2a0e12004c009030607041ce830f0012060c43280cf024a1c4c14c873f209e1ad4a5583d50bc211020c1c8650fba00240a68183010208cc35d80130a1a1644abb4183824a1f74004814d10ca0c3c389835d0532060c19e8cd90c9e083c1b383970d75060e389971b1c36019c2ee873f0e761ad41ea8602824b0c3c1ae87dd00120a6406b8e1b04ea5c6c06781250a323c6a092c5dd23f9035e19e8371143500263ee8865061e1c4c1ae8375045e049400486bb0026035c13e898b00ea291a06bc00906ba0c3c35d8013024a1f7419f886506ea08bc0fa818300ce035c0ca858327c203820cac5f327c21c920c1c35d061e002435d801310ca0dd4117921704fd002609287dd0012004c247812c80130c3c1ae837510ca04941bd822f04fe1c4c14c830f209e1ad4432835d06ea04941bd83d503ea1f7419f85f328ea000405b94ab01ae178400484f10e4a149c12b850f06b6250a004c7130532413c35a83370be6060c82787130e360b1c9f084ab09ae146420d855d0cea0fbc4dc89750616208c38483d7007e06541e190e500123f0a1ebc44f10450dee13e822a824b2194187835d06ea1f7403b8151024a1cfcb4a837b0d321a7c20243d382a2097a1c3d5df2a02123412540f9870e043200bc01701f10a5e00b829684a3005c12842d9802e0b62189c01706250d2e00b834a831b005c0c64155802e0552043c017010d0afe00b82be879b005c1fc4185802e0612007c017001d081e00b8206842f005c10b42e9802e0ba201ec01700790f0600b83d68177005c05d439b802e0f02188c0170621079e00b81e686cf005c30a4349802e140a184c0170b890bd600b861c815f005c05742f1802e11b2159c0170cad03f600b80fc8557005c22a4073802e01ca13ac01705e9016600b8058812b005c04a425f802e241212ac0172a8908d600b84b68457005c4c741e1802e26120e3c0170d5d069e00b8978818f005c4b140a9802e2572042c01729fd020e00b895080df005c4a6406d802e2502034c0171259019e00b8922809b005c43b404b802e246a024c017123100ae00b802a808f005c041401d803a0aac0e3401d879a40fa00dc01b239215ec8e1401b8aca569200cd1c10aea445200bc0190096005c0008084802f006405280168033154c00bc01704aa09d40348067008e01240e18051018e0784ac5806e802f09542288275009a011cac781a700ce006400b822b0152491c063825f02d201bc2c9834124421b0c025801b003a01b411a904f2aba0cfcaf5935084bf09d4023804900a2164c2914255802e019c0268255045602a42288275008e01240d384d90096153c50e80c704be232429f84ba84bf013402484d9009628742c98367097509560268049034e13642a7854d14190786063804d0092069c26c804703c20acc17781790932278c89384b12091069e033804d002e069c115806900da1454358850c846b012c98d860914fd069e00b80670152012c0238049034e09d423c858f018e23220d3c06700d2013402381c30b2a10fa0bbc1a72065012e11a806900ce070c02589ca80df006400b8169008e012423f82ef02ee0ccca34404b846a012c037821f8a660f4a037c06f0a32006400b8047009205a4100c21f063105be0c98f4c80df08040b7804b04aa25bc037806b0eaa2602037c16f040209544b780470092012c4af853b00de1f8212ac04700920804151834700a2151c025804d046a029403a8a33094e22848f987710e02265c68189c32dba0cfc49e4235808e09ba037c049008e01442a88067002e007403685830a7a031c1cd80a90b861e040b5806f093621d499a42018eb2012a0b7c16f254a05bc023804906620a8a0b7c16f0402011c02482a300a2151c11a8755009508d61a3849d14da129c45091f30652247a100c04b0e860c241a2416f809611143aa8235135d012e12a834104be2a1c12a89250d0623ec025804906b608041ae849d05320bc41a48a730e320c1c513895916be2294982940914be19a40b7836d260d0806492835b04be2a1c341804d0036261c10083ff144e2d7c45192bb0fae282a100c8fb00ce005c05380690096011c024820084bf23ec0338017014e011c12a8069009a012c024807510ca08061008d0313be028c7258e7b031e06a47518ec70aa6070a12ac25511f609544928017136a092400c816902c60ca43fd87c304be340c4ef425f80ce005c053804b008e028c12f8e4704ca3a3212ac017003619ac12a852c87671d741d944bb8eae289a251d04f0a49))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee0a082270186011c07f90a305fe09643f587f10f721f44101827921521a3c07d40ff845a08e485490d904c61a3c39087ce81b71c941b2840d0082036c0d587ec81b73eb43928e9b06de27940a083712be2030c07f80ed005e10c42c588d101b607f207fc0e5109a1c92072cfad1d3603b43928135029a056481889e50082039407f81230f2e044c1b881d32be1044e392815b03fa0f3c1e290cd085a24fa07fc72502b607f40a69031095e12c486b8437127d03ee3e290d881db03fc04c872506ca0d6420640db844e0e8c391811c819b170451f40cb839a28fa062c2390b8e560a04dc3e30b2a026a05bc01f1199027e005809f016e032c0628ea88197002c5eb80b7019a063c06580ed14ba05a40488e4e819b39fc062c0cb14b902e605c80c50326065c73f87ef1e41031640487ef1dc902e688b903f1d5206a43f78f4c816f027c5eb800b0e3600bc06680410172548406d91170006444c0d4813d095e3d3405b80c52a16440206dc02f037206dc0c988092392542c8d280fb01b6089cac8918081f70f3c1e291c3085a46f206dc04105ae3d7205bd55b016e4d8a05cc00b17ae027c0668041005e1c6c28c950b01b6000c880813b2a42444c05c80c52ab64a1409087f1296a0a9418040c5844605b487040b9817203140c38f4c81b700bc0bd831908624704a90950b234606e438d91c7079e52d415282c10d7a088c8a840cda07e05ec83a851901da41dc0cb8f21012205a4065c33f2969027ead9800a810b46940d48f6e80170a3438d800b010a027c81480410196260cb3f80db1d2602dc06e80cf215600bc47080fb10c604f41e780cd09561c44aad8625044e0c5c85a40cd851a0214065800b013e03ecb3f80cf01ba238443183cf205204f479c89831d26036c85580b70e36033485e81130e1e490485383f104361282089c15324aa125a07dd29b0aed03361e18e93005e010409e8677096220f4aad8229089e202c11090c707de20d41d590a106ee540a065c00b013e40a4042929b255a0a3438d8fa501961fbc5258255042e42d44318557019a42f433b84b11086302c3f982cd0676429c4fa90a0819b03543f7821725364ab412a8a4b209e10d430985248197002c04f90291f4a04dc0188041010a0a3438d8e9306de0dc485a90ab044e030c06580cf2b12430439f80cd217a03ec85382cd24c60f3c21690be81f720dc21b80fa819b04dc01880410225032e0058e93010a3e941b890ab01860dbc85a8227013e40a409b803100820a3438d82170aae032c066815b10c61cfc41b90bd02270f1470b40cd8016027c81480851f4a0dc41b790b50196085c2ab90ab044e04dc018929b051a56340668a53110642f441b850d0e7d032e3cc90a7059a2c7a04fc727010b002c146871b212206e40db808529ae3e9412b818500621fbc79c80e1007e155c16e8143288e04c40998819082e01f4012801f217625ec24d83cb24ca42ac27c92d2810b42440db81b90e36017415190290fde3a4c12b802f2dde0a8404f8085077e10c42bb8827079e1b9a04fc223043a428443f90a6810b010493186bd02420a94aad93ff0dcd002e04280cb04ae2f5c08c800b2dde4402005c0cb010a095c1178bd705460464754821100060a3438d8113013e002c420903f054602d421b801f221e53a433b86e6842303140c3c4312221027e81f813b1d5200bc151825705824ffc373816d030e027c43f84191565061e00180412ab612c421b910e82db087443f90ec8233061c0b68e7e801740fc00590e0822702140658257051a01dc5eb807902c612b408981190e1e009418b833f04220a8420c8be083371b2c15c86228197021414687270e36066c067967f0386305cac48233026a176421880cd04fe01041748e651daa3b8401883cf06e23b2411380cb05ae1f2a174c041005e05c40628ffd1fda0dc41e78fe1251e089c16bc1212ab509fe7ca81711cfd066e94d827f005e05c41b783710826038c061822703363c847ca803f2cfe15dc06e886311c2294c0a482d683370dbc209837101c6089c94d8041033604ec784967f0aee037443188e114a60b5e1e792ce84ff207c73f408582c609fc06a828d0fde4ab494d8085029a085c2ab8a4b082604d412a83710366413c071892f0a4a089c626899317c251fc309812111c2294c21a888320dd09fe3f780e10546155c0988237926604ca119c19f1f2a05c43f78e7e845f2f5c02e967f019e085e46c820b8416068c0cf8f2084173ce40d4902883f70d641ad8b1e83a7089c40e41c9851a00045b0419582ce005a03ac48d005501ae2c9803c80d301a403a806900d60d0c3aa8b3880d7154c0ca806b16710656587853f0a4637ec59594b52b962ca44598a8c80eb1d74597406b8eaa01a659b80011672065459581d3166a07b40358275165a02ec594847d0a6a11944d0807500d2072459841d380021d5c59c4195966e000459c8759165d031e0b380c6830b074c95388e48307470c2ba9116828f08b411b41258e32173a03ac0bb0b41013600887570eb6320c0008c80802300441ad8b3a802301340088c7a809b01340008c8126d21d7429f8218802301341a18b9700ea30bc0088c7d000232042fd9619159901d61a0804d9906060c63f804d1906004463e81ed04ea31dc1038125185e00245f6867f0fbe229495b8b3b18fe) (q (ReplayFast.packedGroup 6 0x3a6033851e81cf02ec2ce40df837e07041b882f50d590276339807b08d6029c011809d09a102869d09616813b0d0c9b480e900f3168414680f108e500fe1a0803f037606d41a18001051a15cc0da83ef27fe0194436924f2a02154c464809111690196ae580ad2876227a01fc341007e00041a180650a6e4da403c8c4915ce112c0848cc480f31d6c5d78ae519860b7c6234065807e14dc298866b085e086201fc079013a04049b480a300ca028404c802f07de0d0c0008371020a1a2c1b783652982050c06f95f113ca10344868851007e089c13380e715ce0e3c17e4105820a2b94000875b15cd04169b4806507de0d0c1c994c110a253e42924101868202749b48343051207dc000965300f2028c04c836f06ca04049278e1b0aa6147c36886c905d60a3c120861682034da41a183ef27420e8400080f125360a342e683ef2d1a55bc2a683fc813b0d0403c80990686027402287250be61f8204ec34300024da403c80a300ca02641f793a1051207dc87383a10e82447c2f5838f07260e24aa890fb0442028c04e80a1005e039ca5a88d703ba3f14080810480f30fbc03c813b1d66572c0b1909a82770d0c00093f702763bc40ae855327ee3bec1b287511dc50576078836b051904ee9fb834326d2037409d92ad182e59fc0fc8ed71cde063475f413b837e4fdc2ca8ef70ab24da43a183711d9e04ec77e871f02ba1a3c3b4814311560dbc3288187107e3b5c737849b09f504ee1a193692856079c75f86511dae0634737407987de0d0c9b48079031604ec9fb83711d9e000434786931dfa3bc40f38ed72c4256342ca858d1dee0d0477d87231c1a194422588b3189106360c7958d0b2a063209dceb32b365944349912c80f34da41f7969d0cd601e4759834106ca04ec771418f82b2056c76b818d9dee1c8c154844a80f3566caf480ad2d1e1ab403d80790af9062e1a0834326d22b1c5c8864318c9061e88f93f71dd505ee157800a828750a4b3386ac825f05a40f1943d081205ea039c687087500ce18b81e300960cfc01986ad26161cfc025835f06ea01cc6c74033867e183c204817b00960c5c1af837504ea00cc341833f0bee1864307840902f6012c18b835f06ea09d40008351030e050c0978c1300ae2ae20a1c351183a050c67e418785621d644718218825f183c43386830bee061c3f2812f19d212542a4921c830f1a0c42c928323e6228c24a93c30c1905ee18b81e30e260a440bd82f9034105b60b691c30ac646fa0b6c5790ace4722019c18b00660a3c02580010d0605b43ac8be1030e012c45288a1256e1dc409786ad0e7e0c5c18e831f17160bc4b6e8c3282db1a0c0c5803306be0a3c025800118c22fac0dd854d02da229445192b725da04bc356873f05e60c5c18f8b952b1a0a0c88b90f1054e10c451b418b80660d7c147800100264d740c58c6117d6315c0dd812127f640fa0c5c033051e0d7c009935d043e1d645f0800b189a153c09090750a3241da0bdc713078d00cead3804b00020d6c341803318b2318410c853902f6061e5af9643189905ee4508771112500ce3ac8269061e1c4c0258001187a00cc562860f0d0a561c35686790a8a312c0de8b951596105445940338a620004ad38c690a9a06ec1ad830f094e229445393050eea00cc224858109c61cfc2fb91e5189500ce00095a718d2012c35685f7159600cc625416d8a9a48ba0a1c28b12cd04be2fb860f2419012e134804a81eb05640a140df808a24a2043c6c5033501b64d0808680cf163c035404b86e209f413d836d00ce23cc0c3836d02f605b413d800106c6062c03683d308060544025837b025e0f7c1e8802501ea09b40f985d680db062c1b8806d06c6121c036818b04fa0dc49b1872480db0d8c0c3837106da234caf487ef01be19b413d804b00da0f7caf3948a8317061c1b6815706f62444a908524830f0dc413e827b02da0db4033873f06c61a64351869f0aba061c1578571013e25d20c3c37106da1cfc351855d0d3e1a6413e827b02da019c1b1857103f6027c4d9406780ce00f419a873e82f70db413d827d0692063439f86990d3e05ec316828082f7000413e818d068a0d8c2ab81e082db0d8cad381d502d3002414041498eb20b820a1c15b166505064a780b0827b0a5418d8c1c82770d4c1ad806880db01b412f873e82471d7c3ab8cfc823b0b4408e8fdb059a3e5208ec2cb05923e42072c78301c901863a7806082331afc0c541138e2e575a07fc04506d1036e30f873e808b1fbc022405b8eae2bf2022c0db06c258d402280ff09460292022c05b008a535c46740ff808a169c29240fb809e1312076c1572b7103968b7878320ea0b348d140db80b60114a6b82b681030f9c3e2405b808a033cb1a967e808b1c94067804506ca10340ce805b029a02041639549025502063928045019e0dc4af8836f13ca0d94206819d00b605340e1822701b607f4391814906061fc4408887111a2163404040db8e4a01140678365081a067402d814d0386162c040c1a50fd9016e7cc81711d0901160728fad1d3603b439280cf06e20dbc1b295f113ca103407d804521b20f9c1f083e503fa214420f88d109360fec02640458e4a033c74d8fad01da03941b895f106de27941b2840d01f60efc04080db20620504061802f0d1e1c843e7928f04c60114854805b127d) (ReplayFast.packedGroup 6 0x2761428353064d02660858218800300040ea407981b2227c2d0406b8d5617240354065a6ba1c4c2d8400195224d1404c8001014100fe0ac876b01e9000629f8001013a00fc032807902c201340858341016501e629f803f068650ec94e804d298207bc2c5810b09d23eac80b8175059d019629f803f013a00041a18341009a0434a1d959f03de13a40328725037a1092032c0652b3601e2086c04d02160584059c05318722b5c4428c9a8143026429f803f152200041a18053174102661a0853f0ce60c34a1b8b09268a0284af087cd2ada227c278406d815200f2024c025003e02cc024405380a60ec422d94370a7a154c245818f0b2e536408640538eb602743ab805318ea19ec1d881ed068a015c677805589a60032029c75b013a1a2c37a8757067e112c0f680a300a6153c6778d110666572ca5a88f5021616fa029c75b013a1a2c37a81ed01460cfc22587570762014c6778551001a0f0447a86dd2b9633aa029c75b013a1a2c37a81ed0eae19ec0298b5f114a1f0cb2c8b6e80a71d6c04e87570769003603685511072003c0d193d5001a50dc18991ff06ca019c02994671e35014e3b78052801f01b42a8834100aa496c0f08365001d01568ff8551034601b41a0800f09b20034191806706e24f541b7809907b6055450d8055076e031a0aac06d0aa20d0400781a309b20034191806706e24f541b7809907b650dca98848509b627a460a816502ce0e64a3886470c9601540aa40998d5a057a02ac5512806121426d84d927aa06fc0e0834b00aa02640e387c50412075a04cc39902bd01562a8805503d6057c2f381d680db20e492795210aa201b4006943700ce164419f809901620c8c0bf83332b96193204cc50109fa0afc0e3954112b501b62a883cd0a0213fc2428099030220e4990806d04de1bdc04880170ad10606a1b84ff001a02c42f2818106f24c6c0ce8c72813302641af828f09fe00342a8943700a60afc08f837480a702c402985e503020de40bf8537239614fc5174099851e5bbc1b783610996133c27f800d0aa207dc1b783610aa2026405c41f784ae25d44cd853f152a28ba0f9c19313ed018e833910103264692006c83903e64f542a89437001a191c927853f00ce018c2c895212b964844aab843d012217bc00b86270dee16f40bbd5911205018e41c8551001a493c01e864700ce05da006c83903e64f543458551286e121400681f7182a27a426d84d923fe019caee839928ce0dc403141f7801a047e2c8924e801b003403391fe801b20e4a1b95cb0aa220e4189952103e64f543458485077607dc006868d0d26129408f855483ef1a2c04881f7087213b44818493016907de34588b92b220f220f9c551090a092c0d1c3a729d60c4a023c3e501ba011a0bbd467088503ae075821702ee3d0a0cfc19f03463caa0f6c7571619077626181248287214c0a141d98a6214bc02641d5876602760ea834100020d0c3398dfb24ea150436186f10a4a03c4050956d013907561a081d503b200040ce8c3a83ab07740008343089603c402f81d90682312461d81d5079a042c87781bb2732319c3cf866f0de257ac41582890c0e344462a41dd800207641a08ac883b300040ec81dd0a5214fc02f834308962b9c142810b0c521e4a0eec001007e2b620ecc1d90002115c01f41d9848a000402681d9193a07741a1844a83bb042c3d041d980020d0c9b4844b0a5214fc142810b0f26017a0eacc490a5630ea0e9c1cb045a570c91381f2839b13fc18941b98e5206f20d3c239008d068601e924e833b14fc01f419ba86e154c0c7c53d0ce2506c22d84230fde55620c6c56d093208620c5c20b035606b40d28f16830f3d040d4903083070244b37922082bf17940bf91ac821f153c5de4105ac02127c780819305dd03ce676875919ad024e15482591551006600c81830ab6157c888402180960dc40798363021e029415f81050042055ca92821280430dc408780f3004204141b1809309121c92082c04b021e02940498104821f024c08795910a45043e0798093021e052e2d3851e821f00841b1809304fa0dc41858975035a1322010c0932b26148c13e95e9014e19b41b1959301260dc413d80f3021e061400f802100460db402580a50b1253bc20e94d92866083c00380af051d043e0ab94a481e709ec1b8804b030e029404985a1034e1a84237959b0d3603cc0c5810f029610c41b1833f0b960a8a079c3710e4a0db40af80f30809062e1b8804b030e029404985a10be610c4a5a8452830f024c02583710b3611cc14640938126012c0ae88150d421a6c25483370575024e1b8804b02ba024c1b180e08127061c13e80b501261a1c1ec84e50a89061e1b18371007a163c025815d030e5644137418784ba01720aec2510149050e0528a008277012c1ba401b8036444c6149116821356cc42d895a813b4d3c36183410ce64da429284712ac2028404e839e810b0214833409b8a5209d404d84650b410416ac8963481a31b6c839409b813609d406841018a7614e402640d18152151c232859c81370344025809a81a3142411584770152154c13a859c813702a428481ed0d5a162404d878b0a45026e23b809b0b121322054c5830b1e141c28481011e3620bc068959101520762080c1ed0b22160c2c785070d5a54dc30781ed00760ef41cd895b0799))) (q (ReplayFast.packedGroup 6 0x1524382821d067e08cc9f888a31056181c0de4175821606f20b5c8a123e6057e90381ea828f088c38682c70a9e0d6410e93f1114247cc0a3821b057229c20a3c33f028d053e1ac92010f561e9c31f832c828f053c1118233037a11f40a3821c829f088c2f2821d0a9e1c349f888a302424aec37f81bc828f0a0c2a781210e1a0b1c9f888a325da4aec4d688f9097a087c3e48212809b01340f7847d03ee0b540f7412d857604b20a0c4ff034104b613b8b5c824741541328f2082331d5c3af8228822f053c17d4111a88e2f4a083c11106a60d6c1ac82a1020e04bc0fd411186b60a841a9835906b6041c097817c820f0504004804a81ef09340a389a281e7025c1b2836f059203dc0e1967f029a04442938203209e03ec14681070fde03cc2a6815f07e90446022818681ef47c4af980cf00ee044409680f70a4d04461b2811103c2083a088c36505920dbc92b833f273e05ec083c2c3042d03ee1b281e081e71044219843a80ff149c3f7820307de12348f8807f00ba5494aef83e904ae05ac0d281991f3a03cc091854b081610b48498831102503ce36486c305f20a3203fc2030a4e03cc3f7839b0d921b44361807f0cce0fa407d8421041e0d841628567284e1ce414640fb81f6080a03fc1170fde080c03f80fb8cda149c8f883470a52004c1b08a49209e096c33383e91002159c0ba817f15f20e44102407f8582078c12d87ef0a4e1b241cd84b9084201fc03e807709e601cc21d8689273e18ba079c41101f502de00d828c813f004c1ba40658d8a0dd40d982fb030500e60f1840900ca4f12009c03900260d8c1b880a50042012c004814106b202dc005809f2b2614644d940b78042004c0528039009600240a0835906c60dc43af81bb0a1e09f488a404b85961d7c3ac821a8073004c01c80b706a6004c2a3836d06c60dc4138804b020e04ec088819f0812058c90380a10ffa1ffc0a087a9115248bc33d824b01e606ec0d74111848a0d4c9ed87fb0ffe1f0c45492f5094e04443af80010bb6099a088c1a90bb6087a083c0a50025012e05b810500960972082c1ed0ebe07aa05bc36d06c60dc405b87590eae017c09d8af8816f0d4c3ac875700be0dc41b1836d027631b410240878eaa2f1201cc71b0149004e010801306da0d8c1b88087016e2924082803927c1041638980e105f207d408c40b78026021c044c907113a149a043c08700260db41b18371149201740449453281606cc083946f033e56447b981050f8e0aa42b5878c811305040ca81bb20921cf40ba876501e5021e010823d00260d8c1b88087025a4f8405b80e0810f08f41b1837100ba2924ac98087011202e40ff81f3207e56440b74089847a0d8c5248013011205a40fd4089867e0224157408786da0d8c043811128a60cfc157809e85972524115423d8042292401cc36d06e20d8c09d803880270084524848506da0d8c1b8813b0e22004c17d84d70e7e1bb41ed823d077618aa164c1830126004c2fc42c386a6052214fc921126202c2147c621033d08161c181bc8353129c42f419582820484147418381264fea0bec7590459047e0ca889081271644040811f0b2a55842c585230306091a040c081001a02042c5859106de0d7414c871905d6130c28f408186ca07040be8299040a05f4004836506de06a419f8371064607042c585910b2a056c0578e1b000e0204a3a86ad07520b242f2892713821c848ac901f01263bfa0bec3650352162c2c8859506e20dbc9fa82c3059a27144e0829f0d5a0cac05882cb210e3a1c0be8f9a853f16442c58365015e122c14f42cd8b1616441b8859503520d9416180af09160c8c164829f853e031a164c6ad075205fa14fc1c102b60f9c3e2834b047308e414f42c386ca07042c887cd015d0ac601081bf05861ab20cfc19f05610ade0da80ba834f0034242826f085e344438c80910cd206742d440db8e7e17c406d81a6819b1ab406686aa833f1d7c15b4187871a067c0c342bf8406148a0d7c1210a9606ba0c2c1852bc226ca15ec04b2a5506a60d481c1242d0aee3af8759043906a62d395890bea162cad985208323064475a416f835205ba0f3c73b03ce1cda15cc21b0516088214bc431118d048e333856107d101d603a82968003000409140f3800203ca087c001021d0ade00089ce856b000447a405b8002016a0a4c001029105060008140856300043d842a780021912150c001100504f6000813c853700044e9429580022692147c00113a10a1600089b085030004473427f80020af213ec0010f0d09ee00087d284f300041d642778002250a136c001129d099e0008cf684c7000453c425f80022d6212ec001161909560008ca884970004680423380022f62117c001178d08b60008b268457000463042298002336a111c00119d908860008c2a843f0004686421d80022db210dc00118e5084e0008d128423000453e420f80020d12105c001170508260008bbc840700042a241fd8002329a0fbc00117f507b60008afc83d7000458541d5800230220dec00119a1068e0008cb4833b000437b418f853658f2047c08f1435060602287e082eb00042a6854f19b5025e000809682bf15e486a901902e23be20acc0cb0589055615a81b280cb0544032410d8dce0a8c2bc8431104d03d613b8304816705442d640a18e26078c26982f92815) (q (ReplayFast.packedGroup 6 0x1fc01e820f00b6167c053815126ba577c0398009004e192c0b996cb00a6022a053c35d01f501fe02d806712a901ce02e8147067900f64aa805b007a0e1c02d805d0fde224401e806701ce0d8c19f83e910020d8405482c5113e149c03986c90c8e03340c7854f052901be952835d0c96193c02e863101d5016e15f8527090a03cc053805d00fe0d8c03792a5067e0d8402d81ea814f03cc293848d090a1b24a6b95df120e0f04107939f02860a3203fc0f300a201fc291407d84061c9202dc2770232067c03e891504e6016c0dd873d04d901f6a92813301f604c4012801f031201f403b926503e2029c2f487af005a09942d982a91e8d091604f836312b508ee2a3904f0a4e386c2a7854721ba413c1228119047509162a3851e827f04fc09b903e846b00249e2820e832f0b4c19e81738c9e013c21e408982e60222068c73301a1062e1f68794811302247908197207d03ae0c580ea81bb01dc09880cf0306218c06e88e10af207ee0fd800a813306ec04c41dd83ba2022109c563051907763088600839b078c0ee831481a7034c11a41af8502021c0f641a1801a4d720bcc73f02f10666a3381790426110c34481a082f3014c0a740b180ce02c446481cd27c102c605896c8816b02440d780b482e702240cc81ad1e3100c6018817902e6220c84a423d855e0d7c00540c18182053a11dc1eb040507360e68052825b1a2c09641a78d160a3a008c1a7002108ce158801084631a2c14f41058d160412025c68b009501b603680108043008400840cd819a0042112c96d0021088e7748010811f023c008403f8d1600fa035c06b002101a603480108137026c00841d383a6004209dc13b002102a6054801080e701cc008412f825e004206fc0df002100ce0198010833f1a2c0cf40d781ae0042045c08b002108862178010843f0b8c008421d84d2004210dc3390021086654a8010806b00d400842178c92004210ac4010021084e50c80108423286c008406180c20042106c2bd0021081e1d78010840b0ab400841fd8d1655ba0fbc2750021010e0218010807700ec00841f5892200420e3c1c7002107ae127801083cf59b400841d984de00420dec4e1002106deac38010835f109c00841a98fea00420d2c4c700210686345862e8337186400841878c1e00420bfc687002105ee336801082df19a4008416b88de00420b1c4630021057e2328010829f1ab400840e9804203a2096c0e9029e04b4007c009001d053e008854f0eae097a0a3c2992725049e0ec827a82030cec3da907c81f704c409980772a9103a60298010807f056c01f40b1891a03a204ec59503cd02260d5816e81031b24234406984ea01b2021c0212685004603482b500d20814044809d00860044b1a825101f602ea008c04300d20224008809d19620cfc1ac82c702c22274a5a8081040e26cc3f78201271e0402040c069036a02040e081bf06de211439f836702bd0226058809d00220b1c0348043024e04842a98c470112153c6cc814701760c4c910908709c611ec3a2936a828f0a2c0da8163029d049e04e8069196102c6025801105160274383812719ae153c0b1888b0259027600882c7001a05aa008c17b016201a40088c470012051a008c06909a62ebc02181630eb2027410c87ff286e226cb6e801082f701a405882b500d20024112416b80d208120afc67f199101a6093816b02be01a45aa41758aa60c4a034c47d00864c6c034832302fe057c37080090a720834058870500860a0c9d7863516d220ec9ba8b630b4619744c8406982be01a402186e106a605d429c8163264a22845af863f0c664abcb6a417582d62d540afc35b02ea057c0bd845c82bf05d40b5815f0086061c2a380f911c6198c0f7418782ea0d6c0b580430dc214e44718163264a197498d84471142337c05884a7061e176c672417582d605d4629817f0d06010c0c3888f23da48bc3aa80b1001217920c3c04302d614e4370821482eb057c2a9818702be010c07c853906b61174450877102d605fc341815f008606840ba81a5187103e629e819b01f10696004931a8343058402180b1113a04843d582b7210d061e1ad845d11421dc40af80430dc2518c29c8175269a2b5a0bac23b008505ae0b5815f028e13fcb6286ed061e06cc35d8551080e0c4c1ea972282d700340afcb5d00862be433288e32b6e223c8f6817f02be4a7c60c415f80862be433288e318ba00241464147a636010a093c7590087051c1318211024e151c0bf815f04960154a1b823303fa0d4c68891ff02c214a410e81bd013a0924021863702161fec3fc81b5032e06dc051926d10561f64189826b116e138c1438cbc82bf1534093c1470aae087409381471a22058424283bb04261c0c9f888a123e6057c10d8165114a4adc058800d09060e9416995db04622922093c1471a22058424283bb04261c0c9f888a123e6057c10d835b0e32134c1ae8233024e05d4800415f86b6051c22383f70442134c1194147843a1a0c111854f0e0a0d6c3a988a123e6051c119833f02be086a0a3c187043a088c2a7870502d6092c0a3822105ce086c0cac5530781061e10e822306b605ac12581470442061c10d835d067e08cc2a781bd296a042c2a99000830f087434182230a9e1c14934417b8c7a22820b5c21d04461524382817b043605ac31c417b8446) (ReplayFast.packedGroup 6 0x70c0aa93ad14a61cfc01f82c524961fbcb2e402b8aae121400d820f024a0b2402d83a72bda014c0f5402983c60554207401d8eae041200dc36500050006000826d033e04641b9827680070064024800b001e006c0018371074e4ab41b782c9067e042439f81b32ada00740e28029039607e4240819b0476025c0158519126209b2015c0e504d900a638d802b012e00a2015c71b0a3227f411d91a520023b948a9918104b20402014cfff22a2287c08091a2803b0dbcab682c90e7e0cfc1b8810902ca059c024802b13de1ecc04b801d0a3210ac771917f0482471c1ab8a1f00820e2c061819f24a22a8c2778a9e803b55b43d9848b13fa08ec0e89077234a400477286212392454c0d39181026e089c12c80c324a213ac5514003809a002c00c804700160144007833f0092000c0378519296a26cc0c2807f0f9a001490b40038016013419f81090fde002c028801b009a0cfc38d804900e226cc28c80b903fe00bc06181f3000640fc7dd8041027e00a40318227251e207400e87f128ea07941824029863e1a4c347802901a63b9a028c00f0036013419f800b0032012409d92fd10b601443f789b30352080a028c06f0a32061403f8735029d01360078012803703a419f800b0036256c026800b00325ac49b1404d8036003c0058019014a01bc023d2fd12b5006e0058019074e003c024833f06de594ca3380f1010a0fcc09e805502160bdc13c805e8017002c057801584a20032005c0af067e0034078871b009200640058cd9009a008400d836f255a4a6c0f882c900ca1cfc0db805101ae011cb7b947f12e604d40a987990826038c0be80bd023a017400a82a902e2428200dc00d067e013401080f100920064005801b0276076caa0814e809b004c19f800d01e20124026801b06de4ab494d958d251210a40fe897302a6413c0d9840b070203f2026c0490032002c0dd833f001a03c466c804d06de4ab4032833d00a2094c52992652a662f5c3cc8276809b027c0ed95410cb5006e006947f04ae535c52b4019867e0064006804d032a006600c87dd067e0d74024800f01e2006c1b8956d2ca60dbc0039475059206bc50380550426188202ac44b053637f200dc0190fba014c007835d013e008400c87dd067e003c078835d00de1fbc02480b910b607fc03881f3035e24d4a2b816f016900660048019001e0b2419f814d06ba0124ac680f102da0a3200cc00f0032535c02495e11366080c22f84590566091200cc009067e03c400c835d0092006c53a809e803704a42898055051a080c0ce801b0ce228aa02ac7cd00f60e5405b401980120cfc1ae804901e20064146404d801203c2024c00f020d00f6344870f262500ee0108374802f03a41ba401182962322007c00f00a607640af803d0aa60044a3382d88023003c008803b02be154c00b947b02b6167200bc03d0a36003c0ec80910076057c110801102de221c0ce8021029e081c2f183b9002e103a01ec5530019003e2a9800f007a0032007c04d001e02a4111403d809200f402695210a12003c0a08553067e4e3cae580b12742240cac88246809300f402695210a12003c0a08553041e03e49f0804900aa02a4199806f2b9605da02ac049001e3a02024c03d009a019c0419221063a244201ec04d0a0e14242a98049041e0154033803d0916031a02ac00f009a1cbc3948049041e154c0e7859c8093154c026872f0e520124a90800f028201542ce851b05265b241be4055809a019c04192210da208fa026c00f02e900f623382ab0f8a08e2014d07103264442007c089001e019c230846700b24882007c553001e083c02a800d01124e841448029019e024445c80750e1e54eca0b4029801e083c02a8553001a02249d084430c9e05149b7400f801e024c0148553001a386c045806700da07dc0e08371067e002445c804d06de0ee433096f728ce00f41998095013a08c4091812c813b0d6c1ac822c812b418c0d6905e8127154c0068e1b0116019c044806d012a031c08f81f703820dc40df833f001222e4026836f01b6198441b81d68117154c04492210d861b2404e8596811313fc0c1406d8eae07da026c11b27aa083c02680890346048400481d4809b154c07c820f001a046c9ea8169062601b4271867b009a0cccae5827f014602e43a881908113083c004855301f200349e58089296a083c08d93d50116153c0d581ef04fe028c1998e64811700349e5836f012607041b881bf1fd209fc06d89708113083c08d93d5021602240908009041502260d1810b041101b6036822280ff0344100818b031a0322039c57f147101be04481dc80bb089c07a4051867a192c3278630807b3c9c3498f1c801b00f402d852300ce00341b781e100b6083c02a839b001a07040498527209e014c1198218807b0d94006c05b062600340708051004e083c02d835d0341009e0a881e3039a0c5417285b0801b016c189800d04c20034a6b802700ba1fbc02d8363062600f448a81b90cbe030434780670136233a01ec15700a60814288402780b60c4c00694d700ba083c2d3812506bd0036013800d00b60154107400d8fde016c00680670e490036013805b007a0b64266819706ba003201ec02700b601bc00640278fde00f403f8027041e017402d859f00de0d8c1b0859d0176040c1f48801021e02a42a78284804f)))) (q (q (ReplayFast.packedGroup 5 0x9452980e328fe0fac13b40258fde0a5c26a4001800e000401f820e8003004c00b8007004a2f5c006833f0092000c9ff836106621cfc2fb8039008e10dc2ef803d0001011e015803680734ffc00685170e22137425f8437064a16ea012c01700260094023801d28fe009c01640258026005c012802d00570074013c27304ed009600b800d000e004c3f7947f0d22080c08a802b0bda009408b82370a8500960f186ed033e50ac04c87be802f005c199820f081219ec3ab875f045208ac02b81ec802f004c0b080070006083c18b826d0096296420483750e02005c0da82c904762daa00cc0ef29d1005e13681210231004606a8310800f003c00b80070032083c18380510032083c006828927421c4c9e285d5007201d428d8091011a004200bc00f00120cfc16482350081002600d820e800f00241648007046a0292003c009059208d40298019041e00242a8858d04a2001c1b2836f06e2053c06f80172a4a51344d18025147d005eacf9256800f00241b782c906ca0dc400c820f05124f140ef851d014a386c0f4858d000e014cb1f814e801300641078307004e005c013800904a201342d0805302bd0136004858906c6009c00c820f060e0a442a88053040a1444443815102ae268c0e982ed0e2e05fc10a4027801200641078251025e08d42c480a106c6175428e85a710d1002600980a500120c3c389820f06ea078c148939f004e103c17680812b86176c42e4041851a014c01081a90292013409e804112d206ba028c04d06be005a026c1af051a0524052820f060e014c0068289009a005c3ac834703d61f8c3ae8254809b0034269830706ca4ab470d811324ad010604382a6805f00bc0ae802b843a00bc28b804d0baa078c0208519005611240098315008e06e433e404d808200bc28c802b0892083c9ff800300320d8c16e821d008f16ec3f78800808300bc020821d0149010601785170a3202940208047041e0124001832f00320d8439f85f7009a1ad43ab81ed039208bc9be8266809b1c443878000808f029419f85d504790106009802b08921a4c039402f8056112402d851b00820a34226850b270e546c02384d31172132ca648293005d011e107801906420912020c041041e000c107833300b5010619f805b0a3600ac2ea803f862e00be1af809e80570d9400d820f005600bc183803f00b6386cad980f6807f006c10785170baa0292017c02f014a00bc94d92ad06e211240cc805a805f00ac00d820f25364ab40c1844906de00bc02d95b306e255b40aa93ad02f20b1492580c5084100be1b7802b27ea006c10781e325364ab40c183710892146410e80dd05b6) (q (ReplayFast.packedGroup 4 0x193c3258013002e01ac0028210802b1054047401380260054009800d0002006c0ae800717ae009c01481e30056043400c872903ea080a015c027000e07ea014c0270006083a013c013001a0004013803502f6080a013c0010026003400d815d0e36001c5eb8021004e00dc1b0835528fe02fc01482a5006601740b1857707b900a6000820f27fe0cc410b873e804f001c5eb801b0b6e004c01782028037001cb3f929b0036083c013857727560d7c06e40278036010200ec3170081004eab980130002001c00e800d17ae06042a8809b004e00a400084f1067e03b411289be8053001c5eb80130fde0d7c1514027800205acacd401d800e262414e80170002060410e8126802f029400640138002079c0078127000e2f5c003818101fe006c1af40118666000a002c4150e49000600780530002005c0028045012e001400b80010fde004c01589ba800b000400b80390022001439284090011001600b8039000a1c440038bd72dde413c01480130012011a008c039000a1c4400e929b0022002200ec001002e0074009840913f6009c81b40398002005c00680070a4a0d3c0128013008d0096003929b06ca03740c180588003005c006800700024a6c956836f06ca0dc4164800900ca102408893ad0e7e0374b11967f058a06c42e085c70406) (ReplayFast.packedGroup 3 0x1fbc0558023077a086a006c0010042001400680150fde001c0f1833f0485005600081bd27ed002600a8009067e005e0078040802b004c0008007004200643f7801b002e156427880150dd640dc2ce855105ba170c151818106c20d5409c8227006210d403c806080370064000959b02d6005a00cc0130e4a00560ae800c800b00141078331001500163278001002a078c1528019000a1c6c32780130002001c010840900660c5c021820d042200b43d780cb058a1b2c0aa80b30272017402780be80330014009864f000200241b28021062e010c106806502b1001600b800500020084327864b034a0032002c0010042))) (q (ReplayFast.packedGroup 2 0x6a400080090016000c1078317081204ec01282030a49002e002801306ca01f2002c001000a087c0564005801a083c0008009000a00543f7800700f601dc06c81c700161cbc27880190156080c093801f0256080200cc001043d002e0008005037a002403b8001001a083c005836105f601ec06c81c7030e) (q (ReplayFast.packedGroup 1 0x55439f819b147e56cc1624007800a001c1af8009000a083c007801c8013000401d40058022000e00280090026000400181f700d21c92001c0010042) (ReplayFast.packedGroup 0 0xa001c00b82c906de00040018289041e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37793 : (runProg 6 (evenMask 217) (s37793,get4 s37793 0) p37793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h79 h86 h87 h94 h96 h103 h106 h109
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have good : Claims4 f s37793 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7142,(R u1 Z7 1)⟩,⟨Z935,(R Z4578 u106 106),Z935,Z935⟩,⟨Z1945,(R Z5467 u106 106),Z1945,Z1945⟩,⟨Z2679,Z6510,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z173 68),Z3841,Z7281,(R u68 Z173 68)⟩,⟨Z1235,Z4721,Z1235,Z1235⟩,⟨(R u57 Z2093 57),(R Z5669 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2819 53),Z6756,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4194 u87 87),Z7435,(R u14 Z446 14)⟩,⟨Z1418,(R Z5179 u86 86),Z1418,Z1418⟩,⟨Z2275,Z5848,Z2275,Z2275⟩,⟨(R u57 Z3003 57),Z6884,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4360,Z7657,(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1706 u101 101),Z5324,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2476,Z6170,Z2476,Z2476⟩,⟨Z3357,Z7022,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7173,(R u65 Z29 65)⟩,⟨(R u4 Z982 4),Z4612,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1973 u101 101),Z5496,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2707,Z6622,Z2707,Z2707⟩⟩,⟨⟨(R u14 Z243 14),Z3882,Z7311,(R u14 Z243 14)⟩,⟨(R u121 Z1280 121),(R Z5079 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2158,Z5699,Z2158,Z2158⟩,⟨Z2901,Z6779,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z512 15),(R Z4245 u87 87),Z7465,(R u15 Z512 15)⟩,⟨Z1444,(R Z5216 u87 87),Z1444,Z1444⟩,⟨(R (R u109 Z2344 109) u125 125),Z5970,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u64 Z3070 64),Z6908,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4404,Z7700,(R u15 Z719 15)⟩,⟨(R Z1763 u106 106),Z5359,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2506 u128 128),Z6238,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3455,Z7056,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,Z7194,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z4663,Z1023,Z1023⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z5544 u106 106),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u53 Z2732 53),Z6702,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4128 u86 86),Z7365,(R u4 Z345 4)⟩,⟨(R u94 Z1331 94),(R Z5108 u86 86),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2217,(R Z5774 u106 106),Z2217,Z2217⟩,⟨(R u121 Z2932 121),Z6803,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4290,Z7501,(R u4 Z560 4)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5254 u87 87),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u109 Z2382 109),Z6038,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3104 u128 128),Z6928,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4486,Z7783,(R u96 Z804 96)⟩,⟨(R u4 Z1822 4),Z5398,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2599,Z6326,Z2599,Z2599⟩,⟨Z3530,Z7076,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3793,Z7232,(R u4 Z157 4)⟩,⟨(R Z1101 u30 30),Z4693,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u103 Z2061 103),Z5570,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2760 53),Z6736,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z384,(R Z4165 u86 86),Z7402,Z384⟩,⟨Z1381,(R (R Z5151 u86 86) u106 106),Z1381,Z1381⟩,⟨Z2241,Z5804,Z2241,Z2241⟩,⟨(R u57 Z2952 57),Z6851,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z599,(R Z4329 u106 106),Z7579,Z599⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5296 u87 87),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2459,Z6118,Z2459,Z2459⟩,⟨(R u64 Z3275 64),Z6968,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z882,(R Z4553 u106 106),Z7840,Z882⟩,⟨(R u68 Z1860 68),Z5424,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2646,Z6418,Z2646,Z2646⟩,⟨Z3572,Z7109,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,Z7149,(R u1 Z15 1)⟩,⟨Z945,(R Z4583 u106 106),Z945,Z945⟩,⟨Z1950,(R Z5471 u106 106),Z1950,Z1950⟩,⟨Z2692,Z6570,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z182 1),Z3863,Z7290,(R u1 Z182 1)⟩,⟨(R u57 Z1245 57),(R (R Z5057 u86 86) u87 87),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),Z5675,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6764,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z456,(R (R Z4213 u87 87) u106 106),Z7441,Z456⟩,⟨Z1424,(R Z5187 u86 86),Z1424,Z1424⟩,⟨Z2287,Z5855,Z2287,Z2287⟩,⟨(R u57 Z3013 57),Z6892,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4373,Z7664,(R u15 Z707 15)⟩,⟨Z1718,Z5331,Z1718,Z1718⟩,⟨Z2485,Z6186,Z2485,Z2485⟩,⟨Z3375,Z7034,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,Z7179,(R u65 Z33 65)⟩,⟨(R u4 Z989 4),Z4649,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2008 103),Z5503,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2714,Z6642,Z2714,Z2714⟩⟩,⟨⟨(R Z277 u86 86),Z3886,Z7328,(R Z277 u86 86)⟩,⟨Z1302,(R Z5084 u86 86),Z1302,Z1302⟩,⟨Z2162,Z5705,Z2162,Z2162⟩,⟨Z2908,Z6784,Z2908,Z2908⟩⟩,⟨⟨Z529,Z4256,Z7472,Z529⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5223 u87 87),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2348,Z5982,Z2348,Z2348⟩,⟨Z3086,Z6912,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z723 15),Z4408,Z7720,(R u15 Z723 15)⟩,⟨Z1779,(R Z5375 u106 106),Z1779,Z1779⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6262,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3465,Z7062,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3763,Z7199,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),Z4668,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2030,(R Z5548 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2738 117),Z6716,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4134 u86 86),Z7373,(R u4 Z352 4)⟩,⟨Z1346,(R Z5112 u86 86),Z1346,Z1346⟩,⟨Z2222,(R Z5779 u106 106),Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z6820,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4296,Z7518,(R u4 Z566 4)⟩,⟨Z1564,(R (R Z5270 u87 87) u106 106),Z1564,Z1564⟩,⟨(R u63 Z2407 63),Z6054,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u94 Z3203 94),Z6934,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z833,Z4491,Z7788,Z833⟩,⟨(R u4 Z1831 4),Z5403,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2606,Z6342,Z2606,Z2606⟩,⟨Z3536,Z7080,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,Z7242,(R u68 Z161 68)⟩,⟨Z1151,Z4697,Z1151,Z1151⟩,⟨(R u103 Z2066 103),Z5575,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2780 117),Z6741,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4169 u86 86),Z7408,(R u1 Z401 1)⟩,⟨Z1389,(R (R Z5155 u86 86) u106 106),Z1389,Z1389⟩,⟨Z2245,Z5809,Z2245,Z2245⟩,⟨(R u57 Z2956 57),Z6858,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4341,Z7586,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),(R Z5303 u87 87),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2463,Z6134,Z2463,Z2463⟩,⟨(R u64 (R Z3290 u32 32) 64),Z6976,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨Z890,(R Z4563 u106 106),Z890,Z890⟩,⟨(R u53 Z1877 53),Z5428,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2658,Z6442,Z2658,Z2658⟩,⟨Z3579,Z7115,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,Z7159,(R u65 Z21 65)⟩,⟨Z967,Z4598,Z967,Z967⟩,⟨Z1964,Z5478,Z1964,Z1964⟩,⟨Z2698,Z6585,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z212 65),Z3874,Z7298,(R u65 Z212 65)⟩,⟨(R u121 Z1265 121),(R (R Z5066 u86 86) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2140,Z5687,Z2140,Z2140⟩,⟨Z2878,Z6768,Z2878,Z2878⟩⟩,⟨⟨(R Z487 u78 78),(R Z4228 u87 87),Z7455,(R Z487 u78 78)⟩,⟨Z1429,(R Z5196 u87 87),Z1429,Z1429⟩,⟨(R Z2292 u106 106),Z5863,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3028 121),Z6897,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4386,Z7673,(R u15 Z711 15)⟩,⟨Z1726,Z5336,Z1726,Z1726⟩,⟨Z2493,Z6206,Z2493,Z2493⟩,⟨Z3385,Z7040,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3715,Z7184,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z4654,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2012 103),Z5523,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2718,Z6662,Z2718,Z2718⟩⟩,⟨⟨(R u15 Z289 15),Z3959,Z7340,(R u15 Z289 15)⟩,⟨(R Z1313 u30 30),(R (R Z5092 u86 86) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2198,(R Z5757 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2917 57),Z6788,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4266,Z7477,(R Z544 u79 79)⟩,⟨(R u94 Z1475 94),(R Z5229 u87 87),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u14 Z2363 14),Z6002,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3093,Z6917,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z730 15),Z4413,Z7728,(R u15 Z730 15)⟩,⟨(R Z1791 u39 39),(R Z5379 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2576,Z6286,Z2576,Z2576⟩,⟨Z3489,Z7066,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3780,Z7206,(R u4 Z148 4)⟩,⟨(R u117 Z1067 117),Z4678,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2053 u39 39),Z5554,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2748 117),Z6725,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4144 u86 86),Z7386,(R u68 Z366 68)⟩,⟨Z1358,(R Z5131 u86 86),Z1358,Z1358⟩,⟨Z2228,(R Z5784 u106 106),Z2228,Z2228⟩,⟨(R u121 Z2944 121),Z6826,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4302,Z7535,(R u68 Z581 68)⟩,⟨(R u63 Z1568 63),(R (R Z5275 u87 87) u106 106),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u109 Z2428 109),Z6078,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u64 (R u63 Z3221 63) 64),Z6940,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4498,Z7812,(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),Z5408,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2610,Z6370,Z2610,Z2610⟩,⟨Z3548,Z7087,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3829,Z7259,(R u68 Z165 68)⟩,⟨Z1182,Z4702,Z1182,Z1182⟩,⟨Z2071,Z5581,Z2071,Z2071⟩,⟨(R u117 Z2785 117),Z6745,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4175 u86 86),Z7425,(R u65 Z422 65)⟩,⟨Z1393,(R Z5162 u86 86),Z1393,Z1393⟩,⟨Z2254,Z5838,Z2254,Z2254⟩,⟨(R u121 Z2977 121),Z6870,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4345,Z7602,(R u14 Z657 14)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5313,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2467,Z6146,Z2467,Z2467⟩,⟨Z3331,Z6986,Z3331,Z3331⟩⟩,⟨⟨(R Z911 u86 86),(R Z4568 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1925,Z5447,Z1925,Z1925⟩,⟨Z2662,Z6470,Z2662,Z2662⟩,⟨Z3585,Z7124,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7164,(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z4605,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1969,Z5490,Z1969,Z1969⟩,⟨Z2703,Z6606,Z2703,Z2703⟩⟩,⟨⟨Z228,Z3878,Z7302,Z228⟩,⟨(R u121 Z1274 121),(R Z5073 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2149,Z5693,Z2149,Z2149⟩,⟨Z2892,Z6774,Z2892,Z2892⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4238 u87 87),Z7459,(R (R Z492 u78 78) u106 106)⟩,⟨Z1435,(R Z5205 u87 87),Z1435,Z1435⟩,⟨(R u109 Z2325 109),Z5954,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u121 Z3041 121),Z6902,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4397,Z7683,(R u15 Z715 15)⟩,⟨Z1736,Z5354,Z1736,Z1736⟩,⟨Z2502,Z6221,Z2502,Z2502⟩,⟨Z3430,Z7049,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3721,Z7189,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z4659,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2022 103),Z5528,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2725 53),Z6678,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4124 u86 86) u87 87),Z7350,(R u4 Z335 4)⟩,⟨(R u94 Z1320 94),(R Z5100 u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2210,(R Z5769 u106 106),Z2210,Z2210⟩,⟨(R u57 Z2927 57),Z6793,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4285,Z7484,(R u4 Z551 4)⟩,⟨Z1487,(R Z5233 u87 87),Z1487,Z1487⟩,⟨(R u14 Z2367 14),Z6018,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3100 u128 128),Z6923,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4474 u106 106),Z7772,(R u15 (R u14 Z760 14) 15)⟩,⟨(R u103 Z1803 103),Z5386,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2584,Z6306,Z2584,Z2584⟩,⟨Z3498,Z7071,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3786,Z7221,(R u4 Z152 4)⟩,⟨Z1088,Z4682,Z1088,Z1088⟩,⟨(R u103 Z2057 103),Z5566,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2756 53),Z6732,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4152 u86 86) u106 106),Z7393,(R u68 Z373 68)⟩,⟨Z1370,(R Z5135 u86 86),Z1370,Z1370⟩,⟨Z2237,Z5799,Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z6836,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4308,Z7564,(R u68 Z589 68)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5283 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z6094,Z2454,Z2454⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6944,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨Z864,Z4504,Z7833,Z864⟩,⟨(R u68 Z1853 68),Z5413,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,Z6394,Z2634,Z2634⟩,⟨Z3566,Z7096,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,Z7263,(R u68 Z169 68)⟩,⟨(R Z1208 u32 32),Z4713,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2082,(R Z5665 u106 106),Z2082,Z2082⟩,⟨(R u53 Z2807 53),Z6750,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4182 u86 86),Z7429,(R u65 Z430 65)⟩,⟨Z1403,(R Z5174 u86 86),Z1403,Z1403⟩,⟨Z2267,Z5843,Z2267,Z2267⟩,⟨Z2999,Z6875,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z665 14),Z4354,Z7641,(R u14 Z665 14)⟩,⟨(R u1 Z1663 1),Z5320,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2471 64),Z6154,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3351,Z7005,Z3351,Z3351⟩⟩,⟨⟨(R Z916 u86 86),(R Z4573 u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1935,Z5451,Z1935,Z1935⟩,⟨Z2667,Z6486,Z2667,Z2667⟩,⟨Z3593,Z7138,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7143,(R u1 Z12 1)⟩,⟨Z938,(R Z4580 u106 106),Z938,Z938⟩,⟨Z1946,(R Z5468 u106 106),Z1946,Z1946⟩,⟨Z2680,Z6514,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z174 68),Z3854,Z7283,(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),Z4722,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2099 57),(R Z5670 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6758,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4197 u87 87),Z7438,(R u14 Z447 14)⟩,⟨(R Z1419 u32 32),(R Z5180 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2276,Z5850,Z2276,Z2276⟩,⟨(R u63 (R u57 Z3010 57) 63),Z6885,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4361,Z7658,(R (R u14 Z677 14) u30 30)⟩,⟨Z1712,Z5325,Z1712,Z1712⟩,⟨Z2481,Z6174,Z2481,Z2481⟩,⟨Z3359,Z7025,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,Z7175,(R u65 Z30 65)⟩,⟨(R u4 Z984 4),Z4613,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1974 u101 101),Z5497,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2709,Z6630,Z2709,Z2709⟩⟩,⟨⟨(R u14 Z248 14),Z3883,Z7316,(R u14 Z248 14)⟩,⟨Z1282,(R Z5081 u86 86),Z1282,Z1282⟩,⟨Z2159,Z5700,Z2159,Z2159⟩,⟨Z2904,Z6780,Z2904,Z2904⟩⟩,⟨⟨Z517,(R Z4246 u87 87),Z7466,Z517⟩,⟨Z1447,(R Z5218 u87 87),Z1447,Z1447⟩,⟨(R (R u109 (R Z2345 u101 101) 109) u125 125),Z5974,(R (R u109 (R Z2345 u101 101) 109) u125 125),(R (R u109 (R Z2345 u101 101) 109) u125 125)⟩,⟨(R u64 Z3071 64),Z6909,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4405,Z7701,(R u15 Z720 15)⟩,⟨(R Z1764 u106 106),Z5360,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6242,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3456,Z7057,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3730,Z7196,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),Z4664,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R Z5545 u106 106),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u53 Z2735 53),Z6713,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4130 u86 86),Z7366,(R u4 Z346 4)⟩,⟨Z1334,(R Z5109 u86 86),Z1334,Z1334⟩,⟨Z2219,(R Z5775 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2933 121),Z6809,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4292,Z7503,(R u4 Z561 4)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5255 u87 87),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2388,Z6042,Z2388,Z2388⟩,⟨Z3158,Z6929,Z3158,Z3158⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4488,Z7784,(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1825 4),Z5399,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2600,Z6330,Z2600,Z2600⟩,⟨Z3531,Z7077,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3799,Z7235,(R u4 Z158 4)⟩,⟨Z1134,Z4694,Z1134,Z1134⟩,⟨(R u103 Z2062 103),Z5572,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2761 53),Z6737,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,(R Z4166 u86 86),Z7405,Z387⟩,⟨Z1385,(R (R Z5152 u86 86) u106 106),Z1385,Z1385⟩,⟨Z2242,Z5805,Z2242,Z2242⟩,⟨(R u57 Z2953 57),Z6852,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4330 u106 106),Z7582,(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5299 u87 87),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u64 Z2460 64),Z6121,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R u64 Z3276 64),Z6973,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z885,(R Z4556 u106 106),Z7843,Z885⟩,⟨(R u68 Z1862 68),Z5425,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2647,Z6422,Z2647,Z2647⟩,⟨Z3574,Z7110,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,Z7150,(R u1 Z17 1)⟩,⟨Z952,(R Z4584 u106 106),Z952,Z952⟩,⟨Z1961,Z5474,Z1961,Z1961⟩,⟨Z2693,Z6578,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z202 65),Z3866,Z7294,(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R (R Z5058 u86 86) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5676,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2859,Z6765,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4214 u87 87) u106 106),Z7442,(R u14 Z459 14)⟩,⟨(R u96 Z1425 96),(R Z5188 u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2289 u106 106),Z5857,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3014 57),Z6893,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4374,Z7665,(R u15 Z708 15)⟩,⟨Z1720,Z5333,Z1720,Z1720⟩,⟨Z2487,Z6190,Z2487,Z2487⟩,⟨Z3380,Z7037,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z7180,(R u65 Z34 65)⟩,⟨(R u4 Z990 4),Z4650,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2009 103),Z5504,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2715,Z6646,Z2715,Z2715⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3889,Z7334,(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1310 u30 30),(R Z5085 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2189,(R Z5754 u106 106),Z2189,Z2189⟩,⟨(R Z2909 u128 128),Z6785,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z540 u79 79),Z4257,Z7474,(R Z540 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5225 u87 87) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2359,Z5986,Z2359,Z2359⟩,⟨Z3087,Z6913,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z724 15),Z4409,Z7723,(R u15 Z724 15)⟩,⟨(R Z1787 u39 39),(R Z5376 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6270,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3467,Z7063,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3775,Z7200,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1039 53),Z4673,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2044,(R Z5549 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2741 117),Z6718,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4141 u86 86),Z7379,(R u4 Z353 4)⟩,⟨Z1347,(R Z5113 u86 86),Z1347,Z1347⟩,⟨Z2223,(R Z5780 u106 106),Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z6821,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4297,Z7531,(R u68 Z574 68)⟩,⟨(R u15 Z1565 15),(R (R Z5271 u87 87) u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2408 15),Z6058,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u94 Z3204 94),Z6935,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u65 Z840 65),Z4493,Z7791,(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),Z5404,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2607,Z6350,Z2607,Z2607⟩,⟨Z3539,Z7082,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,Z7244,(R u68 Z162 68)⟩,⟨Z1153,Z4698,Z1153,Z1153⟩,⟨Z2067,Z5577,Z2067,Z2067⟩,⟨(R u117 Z2781 117),Z6742,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4170 u86 86),Z7412,(R u65 Z415 65)⟩,⟨Z1390,(R Z5158 u86 86),Z1390,Z1390⟩,⟨Z2247,Z5811,Z2247,Z2247⟩,⟨(R u121 Z2973 121),Z6859,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4342,Z7597,(R u14 Z653 14)⟩,⟨(R u96 Z1640 96),(R Z5307 u87 87),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u64 Z2464 64),Z6138,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3317,Z6979,Z3317,Z3317⟩⟩,⟨⟨Z894,(R Z4564 u106 106),Z894,Z894⟩,⟨(R u53 Z1881 53),Z5429,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2659,Z6450,Z2659,Z2659⟩,⟨Z3581,Z7116,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,Z7160,(R u65 Z22 65)⟩,⟨(R Z968 u87 87),Z4600,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1965,Z5479,Z1965,Z1965⟩,⟨Z2699,Z6590,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z213 65),Z3875,Z7299,(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),(R (R Z5067 u86 86) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2141,Z5689,Z2141,Z2141⟩,⟨(R u64 Z2879 64),Z6770,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4230 u87 87),Z7456,(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),(R Z5201 u87 87),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2293,Z5864,Z2293,Z2293⟩,⟨(R u121 Z3029 121),Z6898,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4393,Z7674,(R u15 Z712 15)⟩,⟨Z1729,Z5337,Z1729,Z1729⟩,⟨Z2495,Z6210,Z2495,Z2495⟩,⟨Z3413,Z7042,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3716,Z7185,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z4656,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2013 103),Z5525,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2721 53),Z6666,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3966,Z7341,(R Z304 u39 39)⟩,⟨(R Z1314 u30 30),(R Z5095 u86 86),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2200,(R Z5758 u106 106),Z2200,Z2200⟩,⟨(R u57 Z2918 57),Z6789,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4268,Z7479,(R Z545 u79 79)⟩,⟨(R u94 Z1476 94),(R Z5230 u87 87),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u14 Z2364 14),Z6006,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3094,Z6919,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z731 15),Z4414,Z7730,(R u15 Z731 15)⟩,⟨(R u103 Z1796 103),(R Z5380 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2581,Z6294,Z2581,Z2581⟩,⟨Z3491,Z7068,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3782,Z7212,(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),Z4679,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2054 u39 39),Z5555,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z6727,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4149 u86 86) u106 106),Z7388,(R u68 Z367 68)⟩,⟨Z1363,(R Z5132 u86 86),Z1363,Z1363⟩,⟨Z2230,(R Z5786 u106 106),Z2230,Z2230⟩,⟨(R (R u121 Z2945 121) u125 125),Z6827,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z583 68),Z4304,Z7536,(R u68 Z583 68)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5278 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u109 (R u103 Z2429 103) 109),Z6082,(R u109 (R u103 Z2429 103) 109),(R u109 (R u103 Z2429 103) 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6941,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u65 Z851 65),Z4499,Z7813,(R u65 Z851 65)⟩,⟨(R u4 Z1838 4),Z5409,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2611,Z6374,Z2611,Z2611⟩,⟨Z3550,Z7090,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,Z7260,(R u68 Z166 68)⟩,⟨Z1186,Z4704,Z1186,Z1186⟩,⟨Z2072,Z5582,Z2072,Z2072⟩,⟨(R u117 Z2787 117),Z6746,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4177 u86 86),Z7426,(R u65 Z424 65)⟩,⟨Z1394,(R Z5163 u86 86),Z1394,Z1394⟩,⟨Z2263,Z5839,Z2263,Z2263⟩,⟨(R u121 Z2979 121),Z6871,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4346,Z7603,(R u14 Z659 14)⟩,⟨(R u96 Z1649 96),Z5315,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2468 64),Z6149,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3333,Z6989,Z3333,Z3333⟩⟩,⟨⟨(R Z913 u86 86),(R Z4569 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1929,Z5448,Z1929,Z1929⟩,⟨Z2663,Z6474,Z2663,Z2663⟩,⟨Z3586,Z7125,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,Z7167,(R u65 Z26 65)⟩,⟨(R u4 Z976 4),Z4607,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1970,Z5491,Z1970,Z1970⟩,⟨Z2704,Z6610,Z2704,Z2704⟩⟩,⟨⟨(R u14 Z236 14),Z3879,Z7303,(R u14 Z236 14)⟩,⟨(R u121 Z1276 121),(R Z5074 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z5694,Z2151,Z2151⟩,⟨Z2895,Z6775,Z2895,Z2895⟩⟩,⟨⟨Z493,(R Z4239 u87 87),Z7461,Z493⟩,⟨Z1436,(R Z5208 u87 87),Z1436,Z1436⟩,⟨(R u109 Z2328 109),Z5958,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3052,Z6903,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z716 15),Z4398,Z7685,(R u15 Z716 15)⟩,⟨(R Z1760 u106 106),Z5356,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2503 u128 128),Z6222,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3451,Z7050,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3722,Z7190,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z4660,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2023 103),Z5529,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2726 53),Z6682,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4125 u86 86),Z7362,(R u4 Z339 4)⟩,⟨(R u94 Z1326 94),(R Z5103 u86 86),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2212,(R Z5770 u106 106),Z2212,Z2212⟩,⟨(R u57 Z2928 57),Z6794,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4286,Z7486,(R u4 Z554 4)⟩,⟨Z1490,(R (R Z5248 u87 87) u106 106),Z1490,Z1490⟩,⟨(R u14 Z2368 14),Z6022,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3101 u128 128),Z6924,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4478,Z7773,(R u15 (R u14 Z762 14) 15)⟩,⟨(R u103 Z1808 103),Z5387,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2585,Z6314,Z2585,Z2585⟩,⟨Z3500,Z7073,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,Z7223,(R u4 Z153 4)⟩,⟨Z1095,Z4685,Z1095,Z1095⟩,⟨(R u103 Z2058 103),Z5567,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2757 53),Z6733,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4154 u86 86),Z7395,(R u68 Z377 68)⟩,⟨Z1375,(R Z5136 u86 86),Z1375,Z1375⟩,⟨Z2238,Z5800,Z2238,Z2238⟩,⟨(R u57 Z2949 57),Z6848,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4314,Z7567,(R u68 Z590 68)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5292 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2456,Z6106,Z2456,Z2456⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6946,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z869,Z4505,Z7834,Z869⟩,⟨(R u68 Z1854 68),Z5415,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2635,Z6402,Z2635,Z2635⟩,⟨Z3568,Z7098,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,Z7269,(R u68 Z170 68)⟩,⟨(R u96 Z1226 96),Z4714,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2083,(R Z5666 u106 106),Z2083,Z2083⟩,⟨(R u63 (R u53 Z2808 53) 63),Z6751,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4184 u86 86),Z7430,(R u65 Z431 65)⟩,⟨Z1404,(R Z5175 u86 86),Z1404,Z1404⟩,⟨Z2268,Z5844,Z2268,Z2268⟩,⟨(R u63 (R u57 Z3000 57) 63),Z6878,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u14 Z667 14),Z4355,Z7654,(R u14 Z667 14)⟩,⟨(R u65 Z1689 65),Z5321,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6157,Z2472,Z2472⟩,⟨Z3352,Z7006,Z3352,Z3352⟩⟩,⟨⟨Z917,(R Z4574 u106 106),Z917,Z917⟩,⟨Z1937,Z5452,Z1937,Z1937⟩,⟨Z2668,Z6497,Z2668,Z2668⟩,⟨Z3594,Z7139,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3633,Z7145,(R u1 Z13 1)⟩,⟨Z940,(R Z4581 u106 106),Z940,Z940⟩,⟨Z1948,(R Z5469 u106 106),Z1948,Z1948⟩,⟨Z2681,Z6518,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z176 1),Z3859,Z7284,(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),Z4723,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5673,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u117 Z2833 117),Z6760,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4198 u87 87),Z7439,(R u14 Z452 14)⟩,⟨(R Z1420 u32 32),(R Z5181 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,Z5853,Z2278,Z2278⟩,⟨(R u63 (R u57 Z3011 57) 63),Z6886,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4362,Z7660,(R (R u14 Z678 14) u30 30)⟩,⟨Z1713,Z5328,Z1713,Z1713⟩,⟨Z2482,Z6178,Z2482,Z2482⟩,⟨Z3372,Z7028,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,Z7176,(R u65 Z31 65)⟩,⟨(R u4 Z986 4),Z4614,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1975 u101 101),Z5499,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2710,Z6634,Z2710,Z2710⟩⟩,⟨⟨Z251,Z3884,Z7321,Z251⟩,⟨Z1288,(R Z5082 u86 86),Z1288,Z1288⟩,⟨Z2160,Z5702,Z2160,Z2160⟩,⟨(R Z2906 u128 128),Z6781,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z522,(R Z4248 u87 87),Z7470,Z522⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5219 u87 87),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),Z5978,(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,⟨Z3072,Z6910,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z721 15),Z4406,Z7702,(R u15 Z721 15)⟩,⟨Z1765,Z5361,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6246,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3458,Z7059,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,Z7197,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),Z4665,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2028 103),(R Z5546 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6714,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4132 u86 86),Z7367,(R u4 Z347 4)⟩,⟨Z1338,(R Z5110 u86 86),Z1338,Z1338⟩,⟨Z2220,(R Z5776 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2934 121),Z6810,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4293,Z7508,(R u4 Z563 4)⟩,⟨(R u94 (R (R Z1551 u78 78) u86 86) 94),(R Z5256 u87 87),(R u94 (R (R Z1551 u78 78) u86 86) 94),(R u94 (R (R Z1551 u78 78) u86 86) 94)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6046,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 Z3170 64),Z6930,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z811,Z4489,Z7785,Z811⟩,⟨(R u4 Z1827 4),Z5400,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2601,Z6334,Z2601,Z2601⟩,⟨Z3533,Z7078,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3800,Z7236,(R u68 Z159 68)⟩,⟨Z1135,Z4695,Z1135,Z1135⟩,⟨(R u103 Z2064 103),Z5573,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2762 53),Z6739,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4167 u86 86),Z7406,(R u1 Z389 1)⟩,⟨Z1386,(R (R Z5153 u86 86) u106 106),Z1386,Z1386⟩,⟨Z2243,Z5807,Z2243,Z2243⟩,⟨(R u57 Z2954 57),Z6853,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4332 u106 106),Z7583,(R u109 Z644 109)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5300 u87 87),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2461,Z6122,Z2461,Z2461⟩,⟨(R u64 Z3278 64),Z6974,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z887,(R Z4561 u106 106),Z7846,Z887⟩,⟨(R u68 Z1863 68),Z5426,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2648,Z6430,Z2648,Z2648⟩,⟨Z3575,Z7112,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7154,(R u1 Z18 1)⟩,⟨(R Z964 u87 87),Z4596,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1962,Z5476,Z1962,Z1962⟩,⟨Z2694,Z6581,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z206 65),Z3868,Z7295,(R u65 Z206 65)⟩,⟨(R u57 Z1253 57),(R (R Z5059 u86 86) u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5677,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u64 Z2876 64),Z6766,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z464,(R Z4218 u87 87),Z7453,Z464⟩,⟨(R u96 Z1426 96),(R Z5190 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2290 u106 106),Z5858,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3015 57),Z6895,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4381 u106 106),Z7670,(R u15 Z709 15)⟩,⟨Z1723,Z5334,Z1723,Z1723⟩,⟨Z2489,Z6198,Z2489,Z2489⟩,⟨Z3382,Z7038,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z7182,Z35⟩,⟨(R u68 Z999 68),Z4652,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2010 103),Z5506,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2716,Z6654,Z2716,Z2716⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3890,Z7337,(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1311 u30 30),(R Z5088 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2194,(R Z5755 u106 106),Z2194,Z2194⟩,⟨(R Z2910 u128 128),Z6786,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4258,Z7475,(R Z541 u79 79)⟩,⟨(R Z1473 u61 61),(R Z5226 u87 87),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2360,Z5994,Z2360,Z2360⟩,⟨Z3088,Z6914,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z725 15),Z4410,Z7724,(R u15 Z725 15)⟩,⟨(R Z1788 u39 39),(R Z5377 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6274,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3486,Z7064,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3776,Z7202,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),Z4674,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2051 u39 39),Z5552,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2742 117),Z6719,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4142 u86 86),Z7384,(R u68 Z361 68)⟩,⟨Z1349,(R (R Z5128 u86 86) u106 106),Z1349,Z1349⟩,⟨Z2224,(R Z5781 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2942 121),Z6823,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4298,Z7533,(R u68 Z577 68)⟩,⟨(R u63 Z1566 63),(R (R Z5273 u87 87) u106 106),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6070,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3205 u125 125) u128 128),Z6937,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4496,Z7797,(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),Z5405,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2608,Z6358,Z2608,Z2608⟩,⟨Z3540,Z7083,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3809,Z7245,(R u68 Z163 68)⟩,⟨Z1154,Z4700,Z1154,Z1154⟩,⟨Z2068,Z5578,Z2068,Z2068⟩,⟨(R u117 Z2782 117),Z6743,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4172 u86 86),Z7414,(R u65 Z418 65)⟩,⟨Z1391,(R Z5159 u86 86),Z1391,Z1391⟩,⟨Z2248,Z5812,Z2248,Z2248⟩,⟨(R u121 Z2974 121),Z6860,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4343,Z7599,(R u14 Z654 14)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5308 u87 87),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2465,Z6142,Z2465,Z2465⟩,⟨Z3321,Z6980,Z3321,Z3321⟩⟩,⟨⟨Z899,(R Z4565 u106 106),Z899,Z899⟩,⟨(R (R Z1893 u39 39) u45 45),(R Z5444 u106 106),(R (R Z1893 u39 39) u45 45),(R (R Z1893 u39 39) u45 45)⟩,⟨Z2660,Z6462,Z2660,Z2660⟩,⟨Z3582,Z7119,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z7161,(R u65 Z23 65)⟩,⟨(R Z969 u87 87),Z4602,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1966,Z5488,Z1966,Z1966⟩,⟨Z2700,Z6594,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z218 65),Z3876,Z7300,(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R (R Z5070 u86 86) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,Z5690,Z2145,Z2145⟩,⟨Z2882,Z6772,Z2882,Z2882⟩⟩,⟨⟨(R Z490 u106 106),(R Z4233 u87 87),Z7457,(R Z490 u106 106)⟩,⟨(R u96 Z1432 96),(R Z5203 u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2294 u106 106),Z5866,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3039 121),Z6899,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4394,Z7675,(R u15 Z713 15)⟩,⟨Z1734,Z5338,Z1734,Z1734⟩,⟨Z2498,Z6214,Z2498,Z2498⟩,⟨Z3422,Z7044,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3718,Z7186,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4657,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2020 103),Z5526,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2722 53),Z6673,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4121 u86 86) u87 87),Z7344,(R (R Z328 u79 79) u87 87)⟩,⟨(R u94 Z1315 94),(R Z5096 u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2202,(R Z5759 u106 106),Z2202,Z2202⟩,⟨(R u57 Z2921 57),Z6790,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,(R Z4273 u106 106),Z7480,Z546⟩,⟨(R u94 Z1479 94),(R Z5231 u87 87),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2365,Z6010,Z2365,Z2365⟩,⟨Z3098,Z6920,Z3098,Z3098⟩⟩,⟨⟨Z758,Z4416,Z7770,Z758⟩,⟨(R u103 Z1797 103),Z5383,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2582,Z6298,Z2582,Z2582⟩,⟨Z3493,Z7069,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3783,Z7218,(R u4 Z150 4)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4680,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2055 u39 39),Z5556,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2753,Z6728,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4150 u86 86) u106 106),Z7389,(R u68 Z371 68)⟩,⟨Z1364,(R Z5133 u86 86),Z1364,Z1364⟩,⟨Z2234,Z5796,Z2234,Z2234⟩,⟨Z2946,Z6830,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z586 68),Z4305,Z7537,(R u68 Z586 68)⟩,⟨(R u15 Z1570 15),(R Z5281 u87 87),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u103 Z2432 103),Z6086,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6942,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4501,Z7815,(R u65 Z854 65)⟩,⟨(R u68 Z1848 68),Z5410,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,Z6386,Z2613,Z2613⟩,⟨Z3563,Z7091,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3832,Z7261,(R u68 Z167 68)⟩,⟨Z1195,Z4710,Z1195,Z1195⟩,⟨Z2073,Z5584,Z2073,Z2073⟩,⟨(R Z2805 u86 86),Z6748,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4178 u86 86),Z7427,(R u65 Z427 65)⟩,⟨Z1396,(R Z5172 u86 86),Z1396,Z1396⟩,⟨Z2264,Z5840,Z2264,Z2264⟩,⟨(R u121 Z2981 121),Z6872,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z661 14),Z4350,Z7634,(R u14 Z661 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5317 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2469,Z6150,Z2469,Z2469⟩,⟨Z3337,Z7003,Z3337,Z3337⟩⟩,⟨⟨Z914,(R Z4570 u106 106),Z914,Z914⟩,⟨Z1931,Z5449,Z1931,Z1931⟩,⟨Z2665,Z6478,Z2665,Z2665⟩,⟨Z3589,Z7126,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7168,(R u65 Z27 65)⟩,⟨(R u4 Z978 4),Z4608,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1971 u101 101),Z5492,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2705,Z6614,Z2705,Z2705⟩⟩,⟨⟨(R u14 Z237 14),Z3880,Z7304,(R u14 Z237 14)⟩,⟨(R u121 Z1277 121),(R Z5076 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2154,Z5695,Z2154,Z2154⟩,⟨Z2897,Z6776,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z500 15),(R Z4242 u87 87),Z7462,(R u15 Z500 15)⟩,⟨(R u96 Z1438 96),(R (R Z5212 u87 87) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u109 Z2334 109),Z5962,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u64 Z3063 64),Z6905,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4399,Z7697,(R u15 Z717 15)⟩,⟨Z1761,Z5357,Z1761,Z1761⟩,⟨(R Z2504 u128 128),Z6226,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3452,Z7053,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,Z7191,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z4661,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5530,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u53 Z2728 53),Z6690,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4126 u86 86),Z7363,(R u4 Z340 4)⟩,⟨(R u94 Z1327 94),(R (R Z5105 u86 86) u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2215,(R Z5771 u106 106),Z2215,Z2215⟩,⟨(R (R u57 Z2929 57) u61 61),Z6797,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z555 4),Z4288,Z7492,(R u4 Z555 4)⟩,⟨(R Z1499 u125 125),(R Z5249 u87 87),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2376 109),Z6030,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3102,Z6926,Z3102,Z3102⟩⟩,⟨⟨(R u14 Z773 14),Z4480,Z7779,(R u14 Z773 14)⟩,⟨Z1815,Z5388,Z1815,Z1815⟩,⟨Z2597,Z6318,Z2597,Z2597⟩,⟨Z3505,Z7074,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,Z7224,(R u4 Z154 4)⟩,⟨(R Z1098 u30 30),Z4686,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u103 Z2059 103),Z5568,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2758 53),Z6734,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4161 u86 86),Z7398,(R u68 Z378 68)⟩,⟨Z1377,(R (R Z5148 u86 86) u106 106),Z1377,Z1377⟩,⟨Z2239,Z5802,Z2239,Z2239⟩,⟨(R u57 Z2950 57),Z6849,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4322,Z7569,(R u68 Z592 68)⟩,⟨(R u96 Z1580 96),(R Z5294 u87 87),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u64 Z2457 64),Z6110,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6950,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z873,Z4506,Z7837,Z873⟩,⟨(R u68 Z1857 68),Z5419,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,Z6406,Z2639,Z2639⟩,⟨Z3569,Z7099,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3839,Z7275,(R u68 Z171 68)⟩,⟨(R u96 Z1228 96),Z4715,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2086 57),(R Z5667 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2810 53),Z6753,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z436,(R Z4190 u87 87),Z7431,Z436⟩,⟨Z1410,(R Z5176 u86 86),Z1410,Z1410⟩,⟨Z2273,Z5845,Z2273,Z2273⟩,⟨(R u57 Z3001 57),Z6879,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z670 14),Z4356,Z7655,(R u14 Z670 14)⟩,⟨(R u65 Z1694 65),Z5322,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2473 64),Z6158,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3353,Z7014,Z3353,Z3353⟩⟩,⟨⟨Z924,(R Z4575 u106 106),Z924,Z924⟩,⟨Z1939,(R Z5464 u106 106),Z1939,Z1939⟩,⟨Z2671,Z6498,Z2671,Z2671⟩,⟨Z3595,Z7140,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3637,Z7148,(R u1 Z14 1)⟩,⟨Z941,(R Z4582 u106 106),Z941,Z941⟩,⟨Z1949,(R Z5470 u106 106),Z1949,Z1949⟩,⟨Z2691,Z6526,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z180 1),Z3861,Z7287,(R u1 Z180 1)⟩,⟨(R u57 Z1244 57),Z4724,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),Z5674,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6761,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4206 u87 87),Z7440,(R u14 Z453 14)⟩,⟨(R u96 Z1421 96),(R Z5183 u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2285,Z5854,Z2285,Z2285⟩,⟨(R u63 (R u57 Z3012 57) 63),Z6888,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u15 Z706 15),Z4364,Z7663,(R u15 Z706 15)⟩,⟨Z1715,(R Z5330 u106 106),Z1715,Z1715⟩,⟨Z2484,Z6182,Z2484,Z2484⟩,⟨Z3373,Z7031,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z7177,(R u65 Z32 65)⟩,⟨(R u4 Z987 4),Z4616,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1976,Z5500,Z1976,Z1976⟩,⟨Z2713,Z6638,Z2713,Z2713⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3885,Z7323,(R (R Z275 u78 78) u86 86)⟩,⟨Z1291,(R Z5083 u86 86),Z1291,Z1291⟩,⟨Z2161,Z5703,Z2161,Z2161⟩,⟨(R Z2907 u128 128),Z6782,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z523,Z4254,Z7471,Z523⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5220 u87 87),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R u109 (R Z2347 u101 101) 109) u125 125),Z5981,(R (R u109 (R Z2347 u101 101) 109) u125 125),(R (R u109 (R Z2347 u101 101) 109) u125 125)⟩,⟨Z3076,Z6911,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z722 15),Z4407,Z7703,(R u15 Z722 15)⟩,⟨Z1773,(R Z5373 u106 106),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6250,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3462,Z7061,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3762,Z7198,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1036 53),Z4666,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z5547 u106 106),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u117 Z2737 117),Z6715,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4133 u86 86),Z7368,(R u4 Z351 4)⟩,⟨Z1341,(R Z5111 u86 86),Z1341,Z1341⟩,⟨Z2221,(R Z5777 u106 106),Z2221,Z2221⟩,⟨(R u121 Z2936 121),Z6815,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4294,Z7513,(R u4 Z564 4)⟩,⟨Z1553,(R (R Z5268 u87 87) u106 106),Z1553,Z1553⟩,⟨Z2401,Z6050,Z2401,Z2401⟩,⟨(R (R Z3183 u30 30) u61 61),Z6932,(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨(R u1 Z814 1),Z4490,Z7787,(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z5401,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2602,Z6338,Z2602,Z2602⟩,⟨Z3534,Z7079,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,Z7239,(R u68 Z160 68)⟩,⟨Z1137,Z4696,Z1137,Z1137⟩,⟨(R u103 Z2065 103),Z5574,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2763 53),Z6740,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4168 u86 86),Z7407,(R u1 Z392 1)⟩,⟨Z1388,(R (R Z5154 u86 86) u106 106),Z1388,Z1388⟩,⟨Z2244,Z5808,Z2244,Z2244⟩,⟨(R u57 Z2955 57),Z6854,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4334,Z7584,(R u109 Z645 109)⟩,⟨(R u96 Z1637 96),(R Z5301 u87 87),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u64 Z2462 64),Z6133,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R u64 Z3281 64),Z6975,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z888,(R Z4562 u106 106),Z888,Z888⟩,⟨(R u68 Z1864 68),Z5427,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2649,Z6434,Z2649,Z2649⟩,⟨Z3577,Z7114,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7155,(R u65 Z20 65)⟩,⟨(R Z966 u87 87),Z4597,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1963,Z5477,Z1963,Z1963⟩,⟨Z2697,Z6582,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z207 65),Z3873,Z7296,(R u65 Z207 65)⟩,⟨(R u57 Z1254 57),(R (R Z5061 u86 86) u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2138,Z5678,Z2138,Z2138⟩,⟨(R u64 Z2877 64),Z6767,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z469,(R Z4226 u87 87),Z7454,Z469⟩,⟨(R u96 Z1427 96),(R Z5194 u87 87),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2291 u106 106),Z5860,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3027 121),Z6896,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4382 u106 106),Z7671,(R u15 Z710 15)⟩,⟨Z1724,Z5335,Z1724,Z1724⟩,⟨Z2491,Z6202,Z2491,Z2491⟩,⟨Z3384,Z7039,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3713,Z7183,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z4653,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2011 103),(R Z5522 u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2717,Z6658,Z2717,Z2717⟩⟩,⟨⟨Z281,(R Z3934 u106 106),Z7339,Z281⟩,⟨Z1312,(R Z5090 u86 86),Z1312,Z1312⟩,⟨Z2196,(R Z5756 u106 106),Z2196,Z2196⟩,⟨(R Z2911 u128 128),Z6787,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z543,Z4265,Z7476,Z543⟩,⟨(R u94 Z1474 94),(R Z5228 u87 87),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u14 Z2361 14),Z5998,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3092,Z6915,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z728 15),Z4412,Z7727,(R u15 Z728 15)⟩,⟨Z1789,(R Z5378 u106 106),Z1789,Z1789⟩,⟨Z2560,Z6278,Z2560,Z2560⟩,⟨Z3488,Z7065,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3778,Z7203,(R u4 Z147 4)⟩,⟨(R u53 Z1043 53),Z4676,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2052 u39 39),Z5553,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2745 117),Z6722,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4143 u86 86),Z7385,(R u68 Z365 68)⟩,⟨Z1353,(R Z5129 u86 86),Z1353,Z1353⟩,⟨Z2225,(R Z5783 u106 106),Z2225,Z2225⟩,⟨(R u121 Z2943 121),Z6825,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4301,Z7534,(R u68 Z580 68)⟩,⟨(R u15 Z1567 15),(R (R Z5274 u87 87) u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6074,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6938,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4497,Z7805,(R u65 Z845 65)⟩,⟨(R u4 Z1836 4),Z5406,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2609,Z6366,Z2609,Z2609⟩,⟨Z3547,Z7086,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,Z7258,(R u68 Z164 68)⟩,⟨Z1155,Z4701,Z1155,Z1155⟩,⟨Z2070,Z5579,Z2070,Z2070⟩,⟨(R u117 Z2784 117),Z6744,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4174 u86 86),Z7423,(R u65 Z421 65)⟩,⟨Z1392,(R Z5161 u86 86),Z1392,Z1392⟩,⟨Z2253,Z5814,Z2253,Z2253⟩,⟨(R u121 Z2976 121),Z6865,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z656 14),Z4344,Z7601,(R u14 Z656 14)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5310 u87 87),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u64 Z2466 64),Z6145,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3325,Z6983,Z3325,Z3325⟩⟩,⟨⟨Z905,(R Z4566 u106 106),Z905,Z905⟩,⟨Z1924,Z5445,Z1924,Z1924⟩,⟨Z2661,Z6466,Z2661,Z2661⟩,⟨Z3583,Z7123,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,Z7163,(R u65 Z24 65)⟩,⟨Z970,Z4604,Z970,Z970⟩,⟨Z1968,Z5489,Z1968,Z1968⟩,⟨Z2701,Z6602,Z2701,Z2701⟩⟩,⟨⟨(R Z225 u101 101),Z3877,Z7301,(R Z225 u101 101)⟩,⟨(R u121 Z1271 121),(R (R Z5071 u86 86) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2147,Z5691,Z2147,Z2147⟩,⟨Z2891,Z6773,Z2891,Z2891⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4234 u87 87),Z7458,(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1433 96),(R Z5204 u87 87),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2322 109),Z5869,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u121 Z3040 121),Z6901,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4396,Z7682,(R u15 Z714 15)⟩,⟨Z1735,(R Z5353 u106 106),Z1735,Z1735⟩,⟨(R Z2501 u128 128),Z6218,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3427,Z7047,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3719,Z7188,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),Z4658,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2021 103),Z5527,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2724 53),Z6674,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z334,(R (R Z4122 u86 86) u87 87),Z7349,Z334⟩,⟨(R u94 Z1319 94),(R Z5098 u86 86),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2207,(R Z5768 u106 106),Z2207,Z2207⟩,⟨(R u57 Z2922 57),Z6791,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4274 u106 106),Z7483,(R u4 Z548 4)⟩,⟨(R u94 Z1481 94),(R Z5232 u87 87),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u14 Z2366 14),Z6014,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3099 u128 128),Z6921,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4473 u106 106),Z7771,(R u15 (R u14 Z759 14) 15)⟩,⟨(R u103 Z1802 103),Z5384,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2583,Z6302,Z2583,Z2583⟩,⟨Z3495,Z7070,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3784,Z7219,(R u4 Z151 4)⟩,⟨Z1082,Z4681,Z1082,Z1082⟩,⟨Z2056,Z5557,Z2056,Z2056⟩,⟨(R u53 Z2754 53),Z6729,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4151 u86 86) u106 106),Z7392,(R u68 Z372 68)⟩,⟨Z1367,(R Z5134 u86 86),Z1367,Z1367⟩,⟨Z2236,Z5798,Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z6835,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4306,Z7562,(R u68 Z587 68)⟩,⟨(R u63 Z1571 63),(R Z5282 u87 87),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u109 (R u103 Z2438 103) 109),Z6090,(R u109 (R u103 Z2438 103) 109),(R u109 (R u103 Z2438 103) 109)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6943,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨Z859,Z4502,Z7830,Z859⟩,⟨(R u68 Z1851 68),Z5412,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2623,Z6390,Z2623,Z2623⟩,⟨Z3564,Z7092,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3833,Z7262,(R u68 Z168 68)⟩,⟨(R Z1207 u32 32),Z4712,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2076,(R Z5663 u106 106),Z2076,Z2076⟩,⟨Z2806,Z6749,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),(R Z4181 u86 86),Z7428,(R u65 Z428 65)⟩,⟨Z1398,(R Z5173 u86 86),Z1398,Z1398⟩,⟨Z2265,Z5841,Z2265,Z2265⟩,⟨(R Z2998 u106 106),Z6874,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 Z663 14),Z4353,Z7639,(R u14 Z663 14)⟩,⟨Z1659,Z5318,Z1659,Z1659⟩,⟨(R u64 Z2470 64),Z6153,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3341,Z7004,Z3341,Z3341⟩⟩,⟨⟨(R Z915 u86 86),(R Z4572 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1933,Z5450,Z1933,Z1933⟩,⟨Z2666,Z6482,Z2666,Z2666⟩,⟨Z3591,Z7137,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,Z7170,(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z4609,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1972 u101 101),Z5495,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2706,Z6618,Z2706,Z2706⟩⟩,⟨⟨(R u14 Z242 14),Z3881,Z7305,(R u14 Z242 14)⟩,⟨(R u121 Z1279 121),(R (R Z5078 u86 86) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2157,Z5698,Z2157,Z2157⟩,⟨Z2898,Z6777,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z506 15),(R Z4244 u87 87),Z7464,(R u15 Z506 15)⟩,⟨(R u96 Z1439 96),(R Z5215 u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R u109 (R Z2342 u101 101) 109) u125 125),Z5966,(R (R u109 (R Z2342 u101 101) 109) u125 125),(R (R u109 (R Z2342 u101 101) 109) u125 125)⟩,⟨(R u64 Z3069 64),Z6906,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4402,Z7699,(R u15 Z718 15)⟩,⟨(R Z1762 u106 106),Z5358,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2505 u128 128),Z6234,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3454,Z7055,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,Z7193,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z4662,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z5542 u106 106),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u53 Z2729 53),Z6694,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4127 u86 86),Z7364,(R u4 Z341 4)⟩,⟨Z1328,(R Z5106 u86 86),Z1328,Z1328⟩,⟨Z2216,(R Z5772 u106 106),Z2216,Z2216⟩,⟨(R u121 Z2930 121),Z6802,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4289,Z7493,(R u4 Z557 4)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5252 u87 87),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u109 Z2377 109),Z6034,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R Z3103 u128 128),Z6927,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4485,Z7782,(R u96 Z803 96)⟩,⟨Z1818,Z5397,Z1818,Z1818⟩,⟨Z2598,Z6322,Z2598,Z2598⟩,⟨Z3527,Z7075,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3792,Z7229,(R u4 Z156 4)⟩,⟨(R Z1100 u30 30),Z4688,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u103 Z2060 103),Z5569,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2759 53),Z6735,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4162 u86 86),Z7399,(R u68 Z379 68)⟩,⟨Z1379,(R (R Z5150 u86 86) u106 106),Z1379,Z1379⟩,⟨Z2240,Z5803,Z2240,Z2240⟩,⟨(R u57 Z2951 57),Z6850,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z595,Z4324,Z7576,Z595⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5295 u87 87),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2458,Z6114,Z2458,Z2458⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6956,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z879,Z4508,Z7838,Z879⟩,⟨(R u68 Z1859 68),(R Z5421 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2645,Z6414,Z2645,Z2645⟩,⟨Z3570,Z7107,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3840,Z7280,(R u68 Z172 68)⟩,⟨(R (R Z1231 u86 86) u87 87),Z4716,(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R u57 Z2091 57),(R Z5668 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R u53 Z2817 53) 63),Z6755,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z440,(R Z4192 u87 87),Z7432,Z440⟩,⟨(R Z1415 u32 32),(R Z5178 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2274,Z5847,Z2274,Z2274⟩,⟨(R u57 Z3002 57),Z6881,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4358,Z7656,(R (R u14 Z675 14) u30 30)⟩,⟨(R u65 Z1700 65),Z5323,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2474 64),Z6162,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3355,Z7020,Z3355,Z3355⟩⟩,⟨⟨Z930,(R Z4577 u106 106),Z930,Z930⟩,⟨Z1942,(R Z5466 u106 106),Z1942,Z1942⟩,⟨Z2677,Z6502,Z2677,Z2677⟩,⟨Z3596,Z7141,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37793 ok37793)
