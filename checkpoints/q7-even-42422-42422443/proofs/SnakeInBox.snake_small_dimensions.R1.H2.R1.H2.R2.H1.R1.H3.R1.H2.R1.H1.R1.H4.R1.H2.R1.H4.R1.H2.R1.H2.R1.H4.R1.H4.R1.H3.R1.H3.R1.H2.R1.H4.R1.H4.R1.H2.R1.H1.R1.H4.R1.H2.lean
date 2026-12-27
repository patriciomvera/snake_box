import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s30615 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 12550758563) (lf 8486511182484352008250) (lf 12550758563) (lf 12550758563)) (node (lf 14966939791) (lf 1022438074980466758) (lf 14966939791) (lf 14966939791)) (node (lf 8523735143) (lf 999890387479085088) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 1035930177937129530) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 9371954915616207143002) (lf 16174686383) (lf 16174686383)) (node (lf 135804653084887) (lf 999880490666328078) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783959) (lf 792724797909237798) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253525) (lf 1144037459715145824) (lf 1253525) (lf 1253525)) (node (lf 105015911276715) (lf 1044959917650018318) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843421) (lf 1153049057485979662) (lf 1843421) (lf 1843421)) (node (lf 1157564758855909600) (lf 1044956066809086012) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 6509830161) (lf 1144008871808630828) (lf 6509830161) (lf 6509830161)) (node (lf 118210990497987) (lf 124805576097828) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500754985) (lf 1153009475603660822) (lf 66527500754985) (lf 66527500754985)) (lf 3211591))) (node (node (node (lf 1335435) (lf 981879285692973100) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 963882477154910284) (lf 130304007577741) (lf 130304007577741)) (node (lf 16175079629) (lf 140754334482524) (lf 16175079629) (lf 16175079629)) (node (lf 13577312605488510992432) (lf 1044923081459990560) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887797121270128132100) (lf 1035940073407561804) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4094058533) (lf 9371981940512506298464) (lf 4094058533) (lf 4094058533)) (node (lf 9076798001593970114710) (lf 7010456380421731205134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283609) (lf 1153049059096592422) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5973155865) (lf 1117024658043895920) (lf 5973155865) (lf 5973155865)) (node (lf 8523341883) (lf 1044959918052671508) (lf 8523341883) (lf 8523341883)) (node (lf 193520556802080) (lf 7010501419716539875348) (lf 193520556802080) (lf 193520556802080)) (node (lf 3326221) (lf 140752388128836) (lf 3326221) (lf 3326221))) (node (node (lf 92370051022980) (lf 7896125293534955274286) (lf 92370051022980) (lf 92370051022980)) (node (lf 13490512069) (lf 1022438072832983078) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664621465768) (lf 972859988790181910) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3359067))) (node (node (node (lf 122887) (lf 981880385204600878) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169894) (lf 1117004865827799116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 7010438364923710062604) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 140752387833888) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 1080981567373705302) (lf 1140973581) (lf 1140973581)) (node (lf 16577405095) (lf 1022399588180606988) (lf 16577405095) (lf 16577405095)) (node (lf 15101272265) (lf 1153011674090078222) (lf 15101272265) (lf 15101272265)) (node (lf 2056411) (lf 1153040263674527792) (lf 2056411) (lf 2056411))) (node (node (lf 12550627467) (lf 8043618180232095678508) (lf 12550627467) (lf 12550627467)) (node (lf 17248542897) (lf 1044959918186889238) (lf 17248542897) (lf 17248542897)) (node (lf 1859683) (lf 1153022669609173012) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 140753059430504) (lf 3244321) (lf 3244321))) (node (node (lf 2751782949) (lf 8855446057362144362542) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 140754334122032) (lf 1663171) (lf 1663171)) (node (lf 1941731) (lf 140752387751958) (lf 1941731) (lf 1941731)) (lf 3359079))) (node (node (node (lf 1187975) (lf 963872580610506757) (lf 1187975) (lf 1187975)) (node (lf 8781442908838841073806) (lf 8855446079352376918102) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443285653) (lf 7010555458514021908492) (lf 16443285653) (lf 16443285653)) (node (lf 1859763) (lf 882795691481989156) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 1117012563415990362) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 140754333827084) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 1044913185855340558) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358756543) (lf 999920075904090168) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 120957017735316) (lf 9150548925446248644652) (lf 120957017735316) (lf 120957017735316)) (node (lf 14161600707) (lf 1022413883174158368) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 1153049057888632852) (lf 135805324288199) (lf 135805324288199)) (lf 3227961)) (node (node (lf 15637749925) (lf 8855355991966666555450) (lf 15637749925) (lf 15637749925)) (node (lf 14832738501) (lf 16846143548) (lf 14832738501) (lf 14832738501)) (node (lf 925805) (lf 122056125939738) (lf 925805) (lf 925805)) (lf 3506547)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 1035930175722520634) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845455) (lf 1044959921408114758) (lf 16040845455) (lf 16040845455)) (node (lf 17114734831) (lf 7969786161343779700768) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403029131) (lf 1116994971229945914) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 1144034160576069722) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631495) (lf 6051207674188580175886) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 999900283486535718) (lf 2023639) (lf 2023639))) (node (node (lf 14429642899) (lf 136348368306276) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078634) (lf 1022401787740766228) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321435) (lf 7969669061156398088212) (lf 15101321435) (lf 15101321435)) (node (lf 3383707) (lf 140753058463804) (lf 3383707) (lf 3383707))) (node (node (lf 1843361) (lf 9150666019036560490540) (lf 1843361) (lf 1843361)) (node (lf 14430036163) (lf 1022435873675477028) (lf 14430036163) (lf 14430036163)) (node (lf 66527500738633) (lf 999889287296352278) (lf 66527500738633) (lf 66527500738633)) (lf 3457357))) (node (node (node (lf 1597603) (lf 94566926286892) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 8265123241897275113548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16175079569) (lf 140753059471464) (lf 16175079569) (lf 16175079569)) (node (lf 17248952559) (lf 999903581618815008) (lf 17248952559) (lf 17248952559))) (node (node (lf 13758472331) (lf 1117004866700378188) (lf 13758472331) (lf 13758472331)) (node (lf 4094107669) (lf 1080990361923141732) (lf 4094107669) (lf 4094107669)) (node (lf 66526963769417) (lf 6493974567954688507918) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641107641) (lf 1153022671488221232) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563877015) (lf 1144046255808168048) (lf 14563877015) (lf 14563877015)) (node (lf 17114325179) (lf 1022405086409916438) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490653) (lf 1153011674492731412) (lf 141302345490653) (lf 141302345490653)) (node (lf 3293455) (lf 999920076843614278) (lf 3293455) (lf 3293455))) (node (node (lf 88859811084653856798556166) (lf 9371864819434403758126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646789) (lf 140754334040102) (lf 1646789) (lf 1646789)) (node (lf 1117024664621220008) (lf 7969849206241004863510) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3195229))) (node (node (node (lf 1171591) (lf 1008901983103090734) (lf 1171591) (lf 1171591)) (node (lf 105015240155303) (lf 9371981929517390020684) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564352149) (lf 6493974566855176880140) (lf 14564352149) (lf 14564352149)) (node (lf 2056437) (lf 792723698397610020) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 1144031962022789206) (lf 3288473613) (lf 3288473613)) (node (lf 12013854871) (lf 1022408384273760268) (lf 12013854871) (lf 12013854871)) (node (lf 16711884953) (lf 7010555459613533536270) (lf 16711884953) (lf 16711884953)) (node (lf 25502253116) (lf 1153049059767681072) (lf 25502253116) (lf 25502253116))) (node (node (lf 10805797013) (lf 8855274919476792344620) (lf 10805797013) (lf 10805797013)) (node (lf 17248493729) (lf 1022413882771505178) (lf 17248493729) (lf 17248493729)) (node (lf 1859779) (lf 122055723286548) (lf 1859779) (lf 1859779)) (lf 3162407)) (node (node (lf 3288670245) (lf 1116988373153382446) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 1022425979412856888) (lf 14698504331) (lf 14698504331)) (node (lf 1958115) (lf 7969714100451206758426) (lf 1958115) (lf 1958115)) (lf 3391851))) (node (node (node (lf 1187973) (lf 981886979388424197) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 1117010363385938006) (lf 1450033) (lf 1450033)) (node (lf 1098997070428668052) (lf 999900281741705228) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023543) (lf 140748494700580) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 1144034161180262490) (lf 3422740499) (lf 3422740499)) (node (lf 1515673) (lf 1022405085873045518) (lf 1515673) (lf 1515673)) (node (lf 1810525) (lf 999903580410855438) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 972881979022753852) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2214813719) (lf 8486484153190006341676) (lf 2214813719) (lf 2214813719)) (node (lf 11953832472922519257092) (lf 1022424878290599968) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394278) (lf 7969687076654419230742) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391803)) (node (node (lf 8560118009301034123428) (lf 8265105217603160948794) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832738445) (lf 1022425979815510078) (lf 14832738445) (lf 14832738445)) (node (lf 7315693645) (lf 999903581216161818) (lf 7315693645) (lf 7315693645)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 95666437472263) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 8855473085556978401338) (lf 33538124849165) (lf 33538124849165)) (node (lf 1974477) (lf 138003609223256) (lf 1974477) (lf 1974477)) (node (lf 1958119) (lf 828750296393383968) (lf 1958119) (lf 1958119))) (node (node (lf 11476787339) (lf 963882479369502796) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 9372026973210245202010) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 7010438366023221690382) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264484920) (lf 122056931246118) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 2214797335) (lf 139647037456484) (lf 2214797335) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 1022413882368851988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699612375) (lf 1153006176934510612) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 1153040264614051902) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 7896044228741662457902) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 140752723410980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 7010555464011580047382) (lf 136905372803303) (lf 136905372803303)) (lf 3473751))) (node (node (node (lf 172037) (lf 1116987274514333740) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 9150566957436944203852) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 6493893502061884063756) (lf 6107586579) (lf 6107586579)) (node (lf 17248952557) (lf 1153029267484344352) (lf 17248952557) (lf 17248952557))) (node (node (lf 7527046280383705464964) (lf 981902375437156438) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387141674337452052) (lf 1144046255204073572) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 12691900407449987383320) (lf 7969714093854136991758) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136904835801273) (lf 972874282441343024) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416458905) (lf 1144050653854679160) (lf 12416458905) (lf 12416458905)) (node (lf 12819325103) (lf 124804636573718) (lf 12819325103) (lf 12819325103)) (node (lf 17248821471) (lf 792714902304587796) (lf 17248821471) (lf 17248821471)) (node (lf 3277077) (lf 1153049061244076102) (lf 3277077) (lf 3277077))) (node (node (lf 11745435815) (lf 9371909855430677545006) (lf 11745435815) (lf 11745435815)) (node (lf 1908937) (lf 138000520937520) (lf 1908937) (lf 1908937)) (node (lf 892971) (lf 999906879482658838) (lf 892971) (lf 892971)) (lf 3473761))) (node (node (node (lf 139271) (lf 1080959577006932014) (lf 139271) (lf 139271)) (node (lf 131403519221903) (lf 8265123247394833252438) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482329) (lf 999887087601975308) (lf 16443482329) (lf 16443482329)) (node (lf 2056439) (lf 8560081973902582349860) (lf 2056439) (lf 2056439))) (node (node (lf 11879456911) (lf 119855693725786) (lf 11879456911) (lf 11879456911)) (node (lf 16577257623) (lf 1022421578413490188) (lf 16577257623) (lf 16577257623)) (node (lf 1558296054712647706) (lf 828740400788733966) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 2089087) (lf 140749836877880) (lf 2089087) (lf 2089087))) (node (node (lf 14832328853) (lf 8043699245025388494892) (lf 14832328853) (lf 14832328853)) (node (lf 140750240546976) (lf 1022438072027676698) (lf 140750240546976) (lf 140750240546976)) (node (lf 13134568226422340206628) (lf 1153025968144105492) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3522861)) (node (node (lf 7046832169) (lf 9150666020136072118318) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688525) (lf 1044959920468590648) (lf 51132458688525) (lf 51132458688525)) (node (lf 1859787) (lf 1153011674895384602) (lf 1859787) (lf 1859787)) (lf 3375473))) (node (node (node (lf 1253521) (lf 1008908580038639674) (lf 1253521) (lf 1253521)) (node (lf 62125695672337) (lf 9371981935014948159574) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 122055186415628) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 1153029267752779812) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 1035951068658057312) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 1022418280012775438) (lf 16711622809) (lf 16711622809)) (node (lf 6510321741) (lf 8117459183229922230286) (lf 6510321741) (lf 6510321741)) (node (lf 17249067257) (lf 140750239547452) (lf 17249067257) (lf 17249067257))) (node (node (lf 4228128791) (lf 1008900881242652716) (lf 4228128791) (lf 4228128791)) (node (lf 13758931139) (lf 124809469231136) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 6493974572352735019030) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 3959808043) (lf 9371909862027747311674) (lf 3959808043) (lf 3959808043)) (node (lf 1663119) (lf 140752723623998) (lf 1663119) (lf 1663119)) (node (lf 16175177933) (lf 999920073890824218) (lf 16175177933) (lf 16175177933)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 837764092583575559) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 9372026955618059157562) (lf 97318390292621) (lf 97318390292621)) (node (lf 1974497) (lf 138003609256028) (lf 1974497) (lf 1974497)) (node (lf 1958063) (lf 855771894291857440) (lf 1958063) (lf 1958063))) (node (node (lf 7453250302387237781643) (lf 1008918475643289676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466515) (lf 1117015860944076896) (lf 1466515) (lf 1466515)) (node (lf 8191327264458147414166) (lf 999881590177972238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956299961) (lf 1153040263003439142) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3825410069) (lf 1117019160485757030) (lf 3825410069) (lf 3825410069)) (node (lf 499757) (lf 1022424877485293588) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 999887088138846228) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 1153049060707205182) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 8486340039101441851438) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1022421580158320678) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 7010591492808599076886) (lf 136904835915945) (lf 136904835915945)) (lf 3227993))) (node (node (node (lf 1220741) (lf 918829990421299246) (lf 1220741) (lf 1220741)) (node (lf 34637904994319) (lf 9150593979034708475980) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728659) (lf 1152999579327774732) (lf 1728659) (lf 1728659)) (node (lf 16175145137) (lf 1153040262600785952) (lf 16175145137) (lf 16175145137))) (node (node (lf 11745239183) (lf 117656670470230) (lf 11745239183) (lf 11745239183)) (node (lf 12819308711) (lf 9372063008604333998182) (lf 12819308711) (lf 12819308711)) (node (lf 14564384921) (lf 1153009475066789902) (lf 14564384921) (lf 14564384921)) (node (lf 9187586568371679461560) (lf 140749300006960) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269787) (lf 9150368781461153497132) (lf 1269787) (lf 1269787)) (node (lf 12819308721) (lf 1022435872735952918) (lf 12819308721) (lf 12819308721)) (node (lf 17248821465) (lf 7010591491709087449108) (lf 17248821465) (lf 17248821465)) (node (lf 3211543) (lf 1153049062452035672) (lf 3211543) (lf 3211543))) (node (node (lf 15503515811) (lf 8855419035764380090414) (lf 15503515811) (lf 15503515811)) (node (lf 1679563) (lf 1022438073504071728) (lf 1679563) (lf 1679563)) (node (lf 811083) (lf 1153040261929697302) (lf 811083) (lf 811083)) (lf 3391845))) (node (node (node (lf 598041) (lf 1144009971790233646) (lf 598041) (lf 598041)) (node (lf 131403384938639) (lf 9150566962934502342742) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449493) (lf 999889286625263628) (lf 16443449493) (lf 16443449493)) (node (lf 2056419) (lf 8117396144929766834212) (lf 2056419) (lf 2056419))) (node (node (lf 1187981) (lf 1080983766262743130) (lf 1187981) (lf 1187981)) (node (lf 1107986675349635222) (lf 1022438071088152588) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610379350171) (lf 855761998687207438) (lf 122610379350171) (lf 122610379350171)) (node (lf 210015244632126) (lf 1153029269094957112) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14832377997) (lf 9150503889449974857772) (lf 14832377997) (lf 14832377997)) (node (lf 4765294659) (lf 140752723329050) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 1153040261795479572) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309873)) (node (node (lf 12416524455) (lf 8043699252721969889338) (lf 12416524455) (lf 12416524455)) (node (lf 12249124504285601153036) (lf 124807857881148) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1663147) (lf 828746997858500634) (lf 1663147) (lf 1663147)) (lf 3482023))) (node (node (node (lf 1646745) (lf 102263641899066) (lf 1646745) (lf 1646745)) (node (lf 11879702701) (lf 1008926170010091610) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419007622332438) (lf 1153040261258608652) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130791) (lf 1153042461892509732) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 1117015861816655968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455804051482) (lf 1022435872199081998) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832853197) (lf 999920073085517838) (lf 14832853197) (lf 14832853197)) (node (lf 141303956250849) (lf 990910671452045372) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 4228079631) (lf 9371954890327439704108) (lf 4228079631) (lf 4228079631)) (node (lf 12027664485213765386246) (lf 140754333990944) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 57731273498665) (lf 7969714098252183502870) (lf 57731273498665) (lf 57731273498665)) (lf 3227973)) (node (node (lf 11611234443) (lf 8855419042361449857082) (lf 11611234443) (lf 11611234443)) (node (lf 1826959) (lf 124809469526084) (lf 1826959) (lf 1826959)) (node (lf 1957999) (lf 738678303845810208) (lf 1957999) (lf 1957999)) (lf 3416479))))) (node (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 12550758539) (lf 8855446063959214129210) (lf 12550758539) (lf 12550758539)) (node (lf 16040845511) (lf 1130524466037358662) (lf 16040845511) (lf 16040845511)) (node (lf 7449927727) (lf 1153012774809681952) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812045835) (lf 1080966174076698682) (lf 1812045835) (lf 1812045835)) (node (lf 11879686313) (lf 1035947767908565082) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881943) (lf 1153002877996924942) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089207) (lf 999895885439959078) (lf 2089207) (lf 2089207))) (node (node (lf 1237015) (lf 126452763508836) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 140752723230734) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305037) (lf 5903633724897170210836) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 140752253059132) (lf 3162371) (lf 3162371))) (node (node (lf 1297089471455625232) (lf 8855473077860397006892) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14430052551) (lf 1022421580024102948) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642341) (lf 6789140491931134230550) (lf 66528037642341) (lf 66528037642341)) (lf 3227975))) (node (node (node (lf 1597579) (lf 981879285827190828) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 8855401037858544992332) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101173905) (lf 127558584352872) (lf 15101173905) (lf 15101173905)) (node (lf 1657386792662171696) (lf 140748226265120) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9887797121270329483268) (lf 1035940073541779532) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4094058517) (lf 9150666047623862812768) (lf 4094058517) (lf 4094058517)) (node (lf 1777753) (lf 7969687072256372719630) (lf 1777753) (lf 1777753)) (node (lf 141303956283577) (lf 828759092486406192) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268893333) (lf 1144046255204073477) (lf 10268893333) (lf 10268893333)) (node (lf 8523341871) (lf 140752723279892) (lf 8523341871) (lf 8523341871)) (node (lf 193520556769312) (lf 7969732111551181389844) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162383) (lf 1153049061109858372) (lf 3162383) (lf 3162383))) (node (node (lf 94569074278532) (lf 8043699246124900122670) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646791) (lf 138003608813606) (lf 1646791) (lf 1646791)) (node (lf 1080992019110232232) (lf 990874387568099350) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3391835))) (node (node (node (lf 188423) (lf 981880382318559239) (lf 188423) (lf 188423)) (node (lf 91277957880799342247591950) (lf 1144026463994675276) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14698569875) (lf 999881590043754508) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 1153049058693939232) (lf 679987) (lf 679987))) (node (node (lf 2214731791) (lf 1117010364258517078) (lf 2214731791) (lf 2214731791)) (node (lf 16577405079) (lf 1022401787203895308) (lf 16577405079) (lf 16577405079)) (node (lf 16711950553) (lf 999890386271125518) (lf 16711950553) (lf 16711950553)) (node (lf 2056379) (lf 999920075367219248) (lf 2056379) (lf 2056379))) (node (node (lf 14698111115) (lf 8264979109117012951084) (lf 14698111115) (lf 14698111115)) (node (lf 17248542881) (lf 140752723296278) (lf 17248542881) (lf 17248542881)) (node (lf 827491) (lf 855765297222090772) (lf 827491) (lf 827491)) (lf 3277089)) (node (node (lf 3288670247) (lf 9150593962542034059310) (lf 3288670247) (lf 3288670247)) (node (lf 1794251) (lf 124806918275128) (lf 1794251) (lf 1794251)) (node (lf 2056429) (lf 1153049058022850582) (lf 2056429) (lf 2056429)) (lf 3457383))) (node (node (node (lf 1253511) (lf 963872583764852794) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651726) (lf 9150593984532266614870) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269854691524) (lf 8117360102938608271372) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1728691) (lf 972867685371576356) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 1144034160575987717) (lf 1543675923) (lf 1543675923)) (node (lf 8120639513) (lf 1022398488803180558) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029609626) (lf 140747018305550) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140203773386943) (lf 1153042463234687032) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120957017735308) (lf 9371909854331165917228) (lf 120957017735308) (lf 120957017735308)) (node (lf 8338874188302428700867) (lf 1022418281220735008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 5903651740395191353366) (lf 128108608413863) (lf 128108608413863)) (lf 3277113)) (node (node (lf 12416589993) (lf 9150503897146556252218) (lf 12416589993) (lf 12416589993)) (node (lf 15906480325) (lf 127558583386172) (lf 15906480325) (lf 15906480325)) (node (lf 7584194637) (lf 1044919782925107226) (lf 7584194637) (lf 7584194637)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 33538393350181) (lf 1080966172667314234) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978770662473870) (lf 140752723689542) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974511) (lf 8117360113933724549152) (lf 1974511) (lf 1974511))) (node (node (lf 11476770955) (lf 1144016568860000314) (lf 11476770955) (lf 11476770955)) (node (lf 16174686377) (lf 8855473103149164445786) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 6493929531958414721038) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 8560118003799113007142) (lf 2039929) (lf 2039929))) (node (node (lf 963853893275631750) (lf 139646433263621) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078618) (lf 1022405086275698708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321431) (lf 999881590580625428) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 999907981678657598) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 9372026947921477763116) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 1022438072698765348) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642313) (lf 1153011674626949142) (lf 66528037642313) (lf 66528037642313)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 94567060504620) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 981896875664425036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069563076752) (lf 5534662810227242549260) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16175194289) (lf 8560145022098342395936) (lf 16175194289) (lf 16175194289))) (node (node (lf 11611021453) (lf 1117004866834595916) (lf 11611021453) (lf 11611021453)) (node (lf 3825508373) (lf 1117019159478976612) (lf 3825508373) (lf 3825508373)) (node (lf 66526963769369) (lf 6789122473134578204686) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956185305) (lf 855780690384879664) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805780629) (lf 1144050653250650117) (lf 10805780629) (lf 10805780629)) (node (lf 1564847) (lf 1022407285433204758) (lf 1564847) (lf 1564847)) (node (lf 15101321433) (lf 999890386673778708) (lf 15101321433) (lf 15101321433)) (node (lf 3178773) (lf 1153042464174211142) (lf 3178773) (lf 3178773))) (node (node (lf 10847144904496058220550) (lf 8043744282121173909550) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270277) (lf 1022418282294476848) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 8117423158830949711894) (lf 909421) (lf 909421)) (lf 3318163))) (node (node (node (lf 1237127) (lf 95666437914670) (lf 1237127) (lf 1237127)) (node (lf 97318524477583) (lf 9150666036628746534988) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832787605) (lf 720652910220017676) (lf 14832787605) (lf 14832787605)) (node (lf 2007267) (lf 7010555471708161441828) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 1144031962157006934) (lf 3288604689) (lf 3288604689)) (node (lf 12819161239) (lf 1022413881831981068) (lf 12819161239) (lf 12819161239)) (node (lf 9150593986187843141784) (lf 7969786151448175050766) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 25502122044) (lf 855785088431390776) (lf 25502122044) (lf 25502122044))) (node (node (lf 10805797005) (lf 9150422824656682041388) (lf 10805797005) (lf 10805797005)) (node (lf 17248428193) (lf 1022424877887946778) (lf 17248428193) (lf 17248428193)) (node (lf 1859747) (lf 140747420958740) (lf 1859747) (lf 1859747)) (lf 3227943)) (node (node (lf 3825541157) (lf 1144009971320258606) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 1022435875017654328) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 999887088541499418) (lf 2056431) (lf 2056431)) (lf 3457387))) (node (node (node (lf 1253509) (lf 981886982274367546) (lf 1253509) (lf 1253509)) (node (lf 62125695688749) (lf 1144031961552814166) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269451923604) (lf 1153022669072302092) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8523817079) (lf 7969849213937586257956) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 123154228609120) (lf 10134659219) (lf 10134659219)) (node (lf 2039993) (lf 1022407284896333838) (lf 2039993) (lf 2039993)) (node (lf 53332555817037) (lf 1153025967741452302) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445881521099197104318) (lf 990896377800671292) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2214813711) (lf 8855419034664868462636) (lf 2214813711) (lf 2214813711)) (node (lf 11953940559313576148996) (lf 1022425977802244128) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8781695141208057757862) (lf 999883789738131478) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473723)) (node (node (lf 1400875) (lf 8486466146488078221370) (lf 1400875) (lf 1400875)) (node (lf 15906480269) (lf 1022435875420307518) (lf 15906480269) (lf 15906480269)) (node (lf 7315693613) (lf 1153025968546758682) (lf 7315693613) (lf 7315693613)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 139647037456389) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 9150620990736868098106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679505) (lf 1044959922616074328) (lf 1679505) (lf 1679505)) (node (lf 16040911023) (lf 7010591498306157215776) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 963882479503720524) (lf 13624270987) (lf 13624270987)) (node (lf 483379) (lf 9372063002007264231514) (lf 483379) (lf 483379)) (node (lf 135804653068439) (lf 7305586271203111387150) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264353848) (lf 140748628918310) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 3825410071) (lf 1080990363332509798) (lf 3825410071) (lf 3825410071)) (node (lf 4094124077) (lf 1022418280415428628) (lf 4094124077) (lf 4094124077)) (node (lf 17114587355) (lf 6051252713483388846100) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 999920076306743358) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 8043618181331607306286) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 140754334023716) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 999895884366217238) (lf 132506789404873) (lf 132506789404873)) (lf 3490135))) (node (node (node (lf 303109) (lf 1144008872278605868) (lf 303109) (lf 303109)) (node (lf 26941189349391) (lf 9371927886321861476428) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761491) (lf 639588116927201292) (lf 1761491) (lf 1761491)) (node (lf 141303419347121) (lf 999907979665391648) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1171471) (lf 981902375571374166) (lf 1171471) (lf 1171471)) (node (lf 1387141673934684180) (lf 1144050653250650212) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 15101272279) (lf 8117288046444081840142) (lf 15101272279) (lf 15101272279)) (node (lf 9445854497302812360920) (lf 990888681219260464) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14563942553) (lf 6862972516317008347180) (lf 14563942553) (lf 14563942553)) (node (lf 17114325179) (lf 1022421579084578838) (lf 17114325179) (lf 17114325179)) (node (lf 15101321377) (lf 999895884231999508) (lf 15101321377) (lf 15101321377)) (node (lf 3293461) (lf 999920078051573848) (lf 3293461) (lf 3293461))) (node (node (lf 15503532199) (lf 8265123225404600696878) (lf 15503532199) (lf 15503532199)) (node (lf 15638143177) (lf 1022421580829409328) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 999907978994302998) (lf 909411) (lf 909411)) (lf 3490145))) (node (node (node (lf 335889) (lf 1080959577141149742) (lf 335889) (lf 335889)) (node (lf 105015105904807) (lf 981902373222563926) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832836757) (lf 1153009474932572172) (lf 14832836757) (lf 14832836757)) (node (lf 2023651) (lf 1153018272636338212) (lf 2023651) (lf 2023651))) (node (node (lf 1187983) (lf 119855827943514) (lf 1187983) (lf 1187983)) (node (lf 855785096216887446) (lf 1022424876948422668) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1558296054712582170) (lf 7010591488410552565774) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 210015244697710) (lf 999903583229427768) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14832328845) (lf 8265060173910305767468) (lf 14832328845) (lf 14832328845)) (node (lf 140750240481440) (lf 124809469181978) (lf 140750240481440) (lf 140750240481440)) (node (lf 13134568224772871192612) (lf 999906879348441108) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3457327)) (node (node (lf 7046897705) (lf 9372026949020989390894) (lf 7046897705) (lf 7046897705)) (node (lf 51132458639373) (lf 140752723574840) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859755) (lf 999890387076431898) (lf 1859755) (lf 1859755)) (lf 3408241))) (node (node (node (lf 1384593) (lf 1008908577555300359) (lf 1384593) (lf 1384593)) (node (lf 11215841098488869093392) (lf 9150666042126304673878) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713788998) (lf 140746884087820) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800663) (lf 999907979933827108) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 1080987064797626464) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 124804099702798) (lf 1531963) (lf 1531963)) (node (lf 1567305453124927564) (lf 1153030365788028942) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 141304358904033) (lf 122058944577596) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 4228128783) (lf 8486511174787770613804) (lf 4228128783) (lf 4228128783)) (node (lf 13758963909) (lf 138003608764448) (lf 13758963909) (lf 13758963909)) (node (lf 62129454243941) (lf 6789122477532624715798) (lf 62129454243941) (lf 62129454243941)) (lf 3547567)) (node (node (lf 11745468587) (lf 8265123232001670463546) (lf 11745468587) (lf 11745468587)) (node (lf 1827015) (lf 1022425980218163268) (lf 1827015) (lf 1827015)) (node (lf 16175177901) (lf 1153042461221421082) (lf 16175177901) (lf 16175177901)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 918828890909671468) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 9372062984415078187066) (lf 95119232770189) (lf 95119232770189)) (node (lf 1974417) (lf 1044959922884509788) (lf 1974417) (lf 1974417)) (node (lf 1974385) (lf 972865486348320800) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 1008918475777507404) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 1144037459110953056) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 1153003977508569102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456473) (lf 999920074696130598) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893717) (lf 1144040758115811430) (lf 5972893717) (lf 5972893717)) (node (lf 1564735) (lf 1022425976996937748) (lf 1564735) (lf 1564735)) (node (lf 53332555800609) (lf 1153009475469443092) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244301) (lf 1153040265016705092) (lf 3244301) (lf 3244301))) (node (node (lf 6778363941) (lf 8855274920576303972398) (lf 6778363941) (lf 6778363941)) (node (lf 5973286981) (lf 1022424878693253158) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803273) (lf 999900282412793878) (lf 136905372803273) (lf 136905372803273)) (lf 3277145))) (node (node (node (lf 1351813) (lf 918829990555516974) (lf 1351813) (lf 1351813)) (node (lf 61027123601455) (lf 9371954907919625748556) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698602707) (lf 666609714691473420) (lf 14698602707) (lf 14698602707)) (node (lf 17248952497) (lf 999920074293477408) (lf 17248952497) (lf 17248952497))) (node (node (lf 11745222795) (lf 1035945570965700694) (lf 11745222795) (lf 11745222795)) (node (lf 12819308695) (lf 9372063014101892137072) (lf 12819308695) (lf 12819308695)) (node (lf 136904298930391) (lf 738668408241160206) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302006923448) (lf 1153025970023153712) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6107389979) (lf 9371729710346070769708) (lf 6107389979) (lf 6107389979)) (node (lf 12819308705) (lf 1022438071759241238) (lf 12819308705) (lf 12819308705)) (node (lf 15101272225) (lf 7969822183543728963604) (lf 15101272225) (lf 15101272225)) (node (lf 3227927) (lf 1044957174105440348) (lf 3227927) (lf 3227927))) (node (node (lf 15503581351) (lf 9150566940944269787182) (lf 15503581351) (lf 15503581351)) (node (lf 13758980291) (lf 124809469362224) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 999920073622388758) (lf 614443) (lf 614443)) (lf 3424613))) (node (node (node (lf 598057) (lf 1144009971319816199) (lf 598057) (lf 598057)) (node (lf 131404458745999) (lf 9371927891819419615318) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443482309) (lf 1153011673955860492) (lf 16443482309) (lf 16443482309)) (node (lf 2056403) (lf 8560118002699601379364) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 1080983766396960858) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287171734) (lf 124809469067276) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610245066907) (lf 972855590743670798) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358953183) (lf 999907981276004408) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14832279693) (lf 9371864818334892130348) (lf 14832279693) (lf 14832279693)) (node (lf 13356277955) (lf 140754333941786) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 999920073488171028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424565)) (node (node (lf 15637749927) (lf 8265060181606887161914) (lf 15637749927) (lf 15637749927)) (node (lf 12249124504285601103884) (lf 124809065988156) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9224444023323630321834) (lf 999900282681229338) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359091))) (node (node (node (lf 1646761) (lf 1035930175722176517) (lf 1646761) (lf 1646761)) (node (lf 132503030849709) (lf 8486511200076538052698) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110882003) (lf 999920072951300108) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130775) (lf 140752387866660) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 1220629) (lf 1220629)) (node (lf 11584834534455803985946) (lf 1022438071222370318) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1810651) (lf 1153042460416114702) (lf 1810651) (lf 1810651)) (node (lf 17249018097) (lf 122060286918716) (lf 17249018097) (lf 17249018097))) (node (node (lf 4228046863) (lf 1035922479141126188) (lf 4228046863) (lf 4228046863)) (node (lf 12027736542807803314182) (lf 1022408385884373028) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642343) (lf 8117288050842128351254) (lf 66528037642343) (lf 66528037642343)) (lf 3260741)) (node (node (lf 11745452195) (lf 9150566947541339553850) (lf 11745452195) (lf 11745452195)) (node (lf 1958031) (lf 1044959921273897028) (lf 1958031) (lf 1958031)) (node (lf 7584211047) (lf 7010501426313609642016) (lf 7584211047) (lf 7584211047)) (lf 3441021))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 6862972516324592599178) (lf 9150593969139103825978) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966907023) (lf 124809469542470) (lf 14966907023) (lf 14966907023)) (node (lf 8523735087) (lf 792721499374354464) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812062219) (lf 1080966174210916410) (lf 1812062219) (lf 1812062219)) (node (lf 132503030833321) (lf 1080983764853358682) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441649815) (lf 5682272792713718054926) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 8560081975002093977638) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777027746147745798) (lf 126452897726564) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015911211163) (lf 140754333843470) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810637) (lf 6789077440436839301140) (lf 1810637) (lf 1810637)) (node (lf 3416479) (lf 127558247841852) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 9150620983040286703660) (lf 1319065) (lf 1319065)) (node (lf 15503794375) (lf 1022424878559035428) (lf 15503794375) (lf 15503794375)) (node (lf 62129454227529) (lf 738672806287671318) (lf 62129454227529) (lf 62129454227529)) (lf 3260743))) (node (node (node (lf 1335443) (lf 1008900883457245228) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 9150548943038434689100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174915729) (lf 17181728990) (lf 16174915729) (lf 16174915729)) (node (lf 1657386792527921200) (lf 7969849211738563002400) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 9731940491) (lf 1080976069681348684) (lf 9731940491) (lf 9731940491)) (node (lf 3422855189) (lf 9372026976508780085344) (lf 3422855189) (lf 3422855189)) (node (lf 53332287348809) (lf 999883789201260558) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641238745) (lf 999900284157624368) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805780631) (lf 1144046255673950320) (lf 10805780631) (lf 10805780631)) (node (lf 1564859) (lf 140754333892628) (lf 1564859) (lf 1564859)) (node (lf 1585320401323098144) (lf 8117306064141126238228) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211535) (lf 999917877820325958) (lf 3211535) (lf 3211535))) (node (node (lf 94569275629700) (lf 8265060175009817395246) (lf 94569275629700) (lf 94569275629700)) (node (lf 14564270279) (lf 1044959919260631078) (lf 14564270279) (lf 14564270279)) (node (lf 1117020816129196200) (lf 122055857504278) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3490139))) (node (node (node (lf 319495) (lf 981880385338818606) (lf 319495) (lf 319495)) (node (lf 91277957943849737030778894) (lf 8855473095452583051340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832836819) (lf 1153003977374351372) (lf 14832836819) (lf 14832836819)) (node (lf 1666396739890462770) (lf 1153012775078117412) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473615) (lf 1117010363385823239) (lf 3288473615) (lf 3288473615)) (node (lf 12819259559) (lf 1022405085738827788) (lf 12819259559) (lf 12819259559)) (node (lf 15101272217) (lf 1153012773601722382) (lf 15101272217) (lf 15101272217)) (node (lf 7315628093) (lf 1153042462697816112) (lf 7315628093) (lf 7315628093))) (node (node (lf 14698373275) (lf 837764095402262572) (lf 14698373275) (lf 14698373275)) (node (lf 12416589985) (lf 140754333909014) (lf 12416589985) (lf 12416589985)) (node (lf 843875) (lf 972858889278554132) (lf 843875) (lf 843875)) (lf 3178789)) (node (node (lf 3825541159) (lf 9371954891426951331886) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 1022421581366280248) (lf 1663115) (lf 1663115)) (node (lf 1941707) (lf 720660606801412122) (lf 1941707) (lf 1941707)) (lf 3309929))) (node (node (node (lf 1384583) (lf 963872580610506759) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715618958) (lf 9371954913417183887446) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990910679371776148) (lf 999895883695128588) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9224480056518695862450) (lf 990882084149493796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 1144034161046044762) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058262794264) (lf 1022399588314824718) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9224362949183415074970) (lf 7969849201842958352398) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099734106334) (lf 140752388030520) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 120956615032972) (lf 8265123224305089069100) (lf 120956615032972) (lf 120956615032972)) (node (lf 1613893) (lf 124805307662368) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 693636810013884438) (lf 131407143297191) (lf 131407143297191)) (lf 3309881)) (node (node (lf 15637815465) (lf 9371864826031473524794) (lf 15637815465) (lf 15637815465)) (node (lf 13758931085) (lf 17181728828) (lf 13758931085) (lf 13758931085)) (node (lf 7584194605) (lf 140747823611930) (lf 7584194605) (lf 7584194605)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 1116994970223149114) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679561) (lf 140754334302278) (lf 1679561) (lf 1679561)) (node (lf 16175194287) (lf 999895885037305888) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 1144016568389681159) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 9371981937213971415130) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 6789077437138304417806) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 1153022670817132582) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253401) (lf 139646903238756) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 1022407285298987028) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17114603743) (lf 1153003977911222292) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 8560181067388035842110) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 9372062976718496792620) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 124809469263908) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 1153012774138593302) (lf 66528037642281) (lf 66528037642281)) (lf 3408215))) (node (node (node (lf 1089541) (lf 1035922481221517356) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 8486484170782192386124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 5903597691702104670220) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 1153025968949411872) (lf 16175177961) (lf 16175177961))) (node (node (lf 13758505101) (lf 1144026464464650316) (lf 13758505101) (lf 13758505101)) (node (lf 4093943829) (lf 1144040757645852772) (lf 4093943829) (lf 4093943829)) (node (lf 12691792317210438467608) (lf 720654009731645454) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141303956185273) (lf 882802288551755824) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416393365) (lf 1144050653720461432) (lf 12416393365) (lf 12416393365)) (node (lf 2089151) (lf 1022408384944848918) (lf 2089151) (lf 2089151)) (node (lf 141302345490649) (lf 1153012774004375572) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195157) (lf 1044957172629045318) (lf 3195157) (lf 3195157))) (node (node (lf 10847144907794660253702) (lf 8265105211006091182126) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012101) (lf 96763667513392) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 999903580947726358) (lf 893027) (lf 893027)) (lf 3375457))) (node (node (node (lf 1368199) (lf 1035923580733145134) (lf 1368199) (lf 1368199)) (node (lf 131403519221927) (lf 9372026965513663807564) (lf 131403519221927) (lf 131403519221927)) (node (lf 14161584277) (lf 7010483400919983849484) (lf 14161584277) (lf 14161584277)) (node (lf 2007251) (lf 8117360116132747804708) (lf 2007251) (lf 2007251))) (node (node (lf 9731956877) (lf 1008926172224684122) (lf 9731956877) (lf 9731956877)) (node (lf 16577454247) (lf 1022418279878557708) (lf 16577454247) (lf 16577454247)) (node (lf 1794139) (lf 999895883829346318) (lf 1794139) (lf 1794139)) (node (lf 208914457788476) (lf 990893079265771576) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 14832378011) (lf 9371783753541599313964) (lf 14832378011) (lf 14832378011)) (node (lf 104465954111648) (lf 1022425977399590938) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731139018789) (lf 7969849205141493235732) (lf 57731139018789) (lf 57731139018789)) (lf 3309863)) (node (node (lf 7046766629) (lf 8855473078959908634670) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688581) (lf 1022438074040942648) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958091) (lf 1153009475872096282) (lf 1958091) (lf 1958091)) (lf 3539307))) (node (node (node (lf 1384581) (lf 981886979388424199) (lf 1384581) (lf 1384581)) (node (lf 62125695688745) (lf 8855473100950141190230) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269854576788) (lf 855760899175579660) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8121147495) (lf 999903581887250468) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 123154362826848) (lf 10403094675) (lf 10403094675)) (node (lf 16711622825) (lf 1022408384407977998) (lf 16711622825) (lf 16711622825)) (node (lf 6510321755) (lf 999906878945787918) (lf 6510321755) (lf 6510321755)) (node (lf 9408965512754617893054) (lf 122058541875260) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4228128795) (lf 9150566939844758159404) (lf 4228128795) (lf 4228128795)) (node (lf 11953940561512800755716) (lf 1022435873407041568) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076843046387410583718) (lf 8559982887014198624278) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506491)) (node (node (lf 3154485291) (lf 8855401027962940342330) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 124809469476926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893005) (lf 999907979262738458) (lf 893005) (lf 893005)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 783720902088310828) (lf 1335429) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 9371981919621785370682) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1843401) (lf 140752723837016) (lf 1843401) (lf 1843401)) (node (lf 2089199) (lf 999900283083882528) (lf 2089199) (lf 2089199))) (node (node (lf 11476885643) (lf 981896877879017548) (lf 11476885643) (lf 11476885643)) (node (lf 1532083) (lf 1035951066443448416) (lf 1532083) (lf 1532083)) (node (lf 135804116066455) (lf 7969669057857863204878) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956300009) (lf 999903582021468198) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5972893719) (lf 1117019160351539302) (lf 5972893719) (lf 5972893719)) (node (lf 499771) (lf 124804502355988) (lf 499771) (lf 499771)) (node (lf 17114587351) (lf 6789122476433113088020) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 1153042463637340222) (lf 3326217) (lf 3326217))) (node (node (lf 12013887651) (lf 8264979110216524578862) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 1022413883576811558) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404841) (lf 1153018271696814102) (lf 132506789404841) (lf 132506789404841)) (lf 3178841))) (node (node (node (lf 565253) (lf 1144008872412823596) (lf 565253) (lf 565253)) (node (lf 34637904994343) (lf 1008918473428697164) (lf 34637904994343) (lf 34637904994343)) (node (lf 1794259) (lf 7010402336126691033100) (lf 1794259) (lf 1794259)) (node (lf 16175177905) (lf 1153030366995988512) (lf 16175177905) (lf 16175177905))) (node (node (lf 9961448974183116652550) (lf 1008923973201428566) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819308723) (lf 9150666050922397696102) (lf 12819308723) (lf 12819308723)) (node (lf 14564384969) (lf 999887087736193038) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360888) (lf 122057602334768) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14564139161) (lf 783720899873718316) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866543) (lf 1022424877619511318) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890961569) (lf 1153018271562596372) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326229) (lf 1153042465382170712) (lf 3326229) (lf 3326229))) (node (node (lf 11745419427) (lf 981880382990008366) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 1022424879364341808) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 1153030366324899862) (lf 909387) (lf 909387)) (lf 3514795))) (node (node (node (lf 598033) (lf 1116988374025961518) (lf 598033) (lf 598033)) (node (lf 105015105904783) (lf 8486484176279750525014) (lf 105015105904783) (lf 105015105904783)) (node (lf 16443449541) (lf 738667308729532428) (lf 16443449541) (lf 16443449541)) (node (lf 2023635) (lf 828752495416639524) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 1035947769988956250) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974287270054) (lf 1022425976460066828) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12765561280206010400794) (lf 999900281875922958) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1720444884563640382) (lf 1153025970560024632) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805747853) (lf 918828888695078956) (lf 10805747853) (lf 10805747853)) (node (lf 1153025970560958624) (lf 138003608715290) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1892455) (lf 1153029266679037972) (lf 1892455) (lf 1892455)) (lf 3211569)) (node (node (lf 11342766245) (lf 9372062977818008420398) (lf 11342766245) (lf 11342766245)) (node (lf 12249124504285601153092) (lf 140754334187576) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2056395) (lf 792718200839471130) (lf 2056395) (lf 2056395)) (lf 3441009))) (node (node (node (lf 1646737) (lf 1008908580172857402) (lf 1646737) (lf 1646737)) (node (lf 11216124826914795094032) (lf 9372026971011221946454) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788950) (lf 999906878811570188) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798679) (lf 1153040262869221412) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 1080987063388209159) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399003) (lf 1022424877082640398) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305051) (lf 8117540248023215046670) (lf 15101305051) (lf 15101305051)) (node (lf 17249067249) (lf 140750642249788) (lf 17249067249) (lf 17249067249))) (node (node (lf 1812127759) (lf 8855446056262632734764) (lf 1812127759) (lf 1812127759)) (node (lf 918844288368394372) (lf 1044959918857977888) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755045) (lf 720658407778156566) (lf 66527500755045) (lf 66527500755045)) (lf 3178821)) (node (node (lf 11611234467) (lf 981886980059775034) (lf 11611234467) (lf 11611234467)) (node (lf 1630351) (lf 1022435875822960708) (lf 1630351) (lf 1630351)) (node (lf 15906480301) (lf 140752387784730) (lf 15906480301) (lf 15906480301)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 918828891043889196) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 8043744298613848326220) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101173961) (lf 140752253116508) (lf 15101173961) (lf 15101173961)) (node (lf 62129856913457) (lf 990879885126238240) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887652990688889487364) (lf 112159112331340) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 8855473106447699329120) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 5903651735997144842254) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775325369) (lf 1153042462026727462) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825475609) (lf 1144040758250029158) (lf 3825475609) (lf 3825475609)) (node (lf 4228341807) (lf 124809469132820) (lf 4228341807) (lf 4228341807)) (node (lf 193520556802136) (lf 6493992585651732906004) (lf 193520556802136) (lf 193520556802136)) (node (lf 3260685) (lf 999920076709396548) (lf 3260685) (lf 3260685))) (node (node (lf 88255274378863047984037892) (lf 9150422825756193669166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028805) (lf 1022425978204897318) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803241) (lf 1153022669743390742) (lf 136905372803241) (lf 136905372803241)) (lf 3293529))) (node (node (node (lf 1613957) (lf 963865986695086126) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 1035940071327170636) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 999880490532110348) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107210014896) (lf 1153042461624074272) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 783705509597364358) (lf 1035945571099918422) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16577454265) (lf 1022395190134030348) (lf 16577454265) (lf 16577454265)) (node (lf 136903762043081) (lf 7010501416418004992014) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445854496202495295672) (lf 1153029268558086192) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550627475) (lf 7527109346167288709164) (lf 12550627475) (lf 12550627475)) (node (lf 17248542905) (lf 124809469149206) (lf 17248542905) (lf 17248542905)) (node (lf 17248821409) (lf 8117396136133673811988) (lf 17248821409) (lf 17248821409)) (node (lf 3277079) (lf 140752388325468) (lf 3277079) (lf 3277079))) (node (node (lf 8486285992611741450374) (lf 9371927869829187059758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698520779) (lf 1044959919931719728) (lf 14698520779) (lf 14698520779)) (node (lf 13355938164704931299370) (lf 1153042460952985622) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3457381))) (node (node (node (lf 79791760605869320014184452) (lf 918836587491065914) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7010555477762724118670) (lf 1008923970986836054) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832672917) (lf 999890386136907788) (lf 14832672917) (lf 14832672917)) (node (lf 2056371) (lf 1153022670682914852) (lf 2056371) (lf 2056371))) (node (node (lf 1319057) (lf 1117012563281772634) (lf 1319057) (lf 1319057)) (node (lf 1107989973884518550) (lf 1044959917515800588) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610245001371) (lf 990869989521588238) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358953151) (lf 1153030368606601272) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 87971266199692) (lf 8043744281021662281772) (lf 87971266199692) (lf 87971266199692)) (node (lf 13624713411) (lf 1022407286104293408) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 1153042460818767892) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473717)) (node (node (lf 11879653541) (lf 918836585276473402) (lf 11879653541) (lf 11879653541)) (node (lf 13758980293) (lf 124809334456380) (lf 13758980293) (lf 13758980293)) (node (lf 1941613) (lf 1153022670011826202) (lf 1941613) (lf 1941613)) (lf 3391859))) (node (node (node (lf 7379454317793767374980) (lf 1035930177802911802) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702697) (lf 8855446081551400173658) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748119) (lf 1153042460281896972) (lf 119311441748119) (lf 119311441748119)) (node (lf 2040055) (lf 1153049058962374692) (lf 2040055) (lf 2040055))) (node (node (lf 1243006692703223812) (lf 1144037459580928096) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11584825526706189451290) (lf 124809469083662) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832853197) (lf 1044957168870948878) (lf 14832853197) (lf 14832853197)) (node (lf 17249018081) (lf 140751984590908) (lf 17249018081) (lf 17249018081))) (node (node (lf 1318945) (lf 1080958476085919788) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 1022413883442593828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 999887088273063958) (lf 62129454243913) (lf 62129454243913)) (lf 3342661)) (node (node (lf 12550791339) (lf 9371927876426256826426) (lf 12550791339) (lf 12550791339)) (node (lf 14966939847) (lf 140752723673156) (lf 14966939847) (lf 14966939847)) (node (lf 8523751535) (lf 999889287967440928) (lf 8523751535) (lf 8523751535)) (lf 3473789))))) (node (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 9371954898024021098554) (lf 1417261) (lf 1417261)) (node (lf 16040648847) (lf 138003609075782) (lf 16040648847) (lf 16040648847)) (node (lf 16175194343) (lf 7010555469509138186272) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 1116994971095728186) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 1117012562409193562) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 5903633721598635327502) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023655) (lf 1153018272770555942) (lf 2023655) (lf 2023655))) (node (node (lf 14429659287) (lf 131950321729636) (lf 14429659287) (lf 14429659287)) (node (lf 102816351084699) (lf 1022399588717477908) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195735) (lf 675621311992741908) (lf 123710025195735) (lf 123710025195735)) (node (lf 3514795) (lf 17181687868) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 9371981911925203976236) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 1022425978070679588) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227497) (lf 7010501420816051503126) (lf 62129454227497) (lf 62129454227497)) (lf 3293511))) (node (node (node (lf 1597587) (lf 1008900883591462956) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907620) (lf 9371909871923351961676) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079625) (lf 17181925598) (lf 16175079625) (lf 16175079625)) (node (lf 16175194345) (lf 8117423164328507850784) (lf 16175194345) (lf 16175194345))) (node (node (lf 11610988683) (lf 1080976069815566412) (lf 11610988683) (lf 11610988683)) (node (lf 4094107685) (lf 9372063005305799114848) (lf 4094107685) (lf 4094107685)) (node (lf 66526963769431) (lf 1153006176531857422) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238713) (lf 8560118009296671146032) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416393367) (lf 1144046255204073479) (lf 12416393367) (lf 12416393367)) (node (lf 12819325103) (lf 1022401787874983958) (lf 12819325103) (lf 12819325103)) (node (lf 15101321437) (lf 999889287162134548) (lf 15101321437) (lf 15101321437)) (node (lf 3244303) (lf 1153040265150922822) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 8855355985369596788782) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 140752723427366) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579047833768) (lf 140747555176470) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539291))) (node (node (node (lf 581639) (lf 1008901982968873006) (lf 581639) (lf 581639)) (node (lf 97318524510351) (lf 9150621000632472748108) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564352197) (lf 6051252709085342334988) (lf 14564352197) (lf 14564352197)) (node (lf 2023669) (lf 6789194542823244169252) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 1117010364392734806) (lf 2214731789) (lf 2214731789)) (node (lf 12819259543) (lf 1022407284762116108) (lf 12819259543) (lf 12819259543)) (node (lf 16711885001) (lf 792711603769704462) (lf 16711885001) (lf 16711885001)) (node (lf 25502253148) (lf 140752387964976) (lf 25502253148) (lf 25502253148))) (node (node (lf 981886983751221386) (lf 8486340038001930223660) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17248493745) (lf 1022405086678351898) (lf 17248493745) (lf 17248493745)) (node (lf 1892579) (lf 990873288056471572) (lf 1892579) (lf 1892579)) (lf 3195173)) (node (node (lf 7046766631) (lf 1035923578652753966) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 1022424879901212728) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 7010483408616565243930) (lf 1941675) (lf 1941675)) (lf 3359083))) (node (node (node (lf 1646727) (lf 963872583899070522) (lf 1646727) (lf 1646727)) (node (lf 8781505959233624260750) (lf 1035945568885309526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854691476) (lf 1153018271025725452) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2040053) (lf 122056797028388) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 1144034160575987719) (lf 1812127763) (lf 1812127763)) (node (lf 1515689) (lf 1022401787338113038) (lf 1515689) (lf 1515689)) (node (lf 9224371956382669815962) (lf 8117423154432903200782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099734106302) (lf 1153049060304551992) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120957017686156) (lf 981879283478380588) (lf 120957017686156) (lf 120957017686156)) (node (lf 55530505183301) (lf 1022421579755667488) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394310) (lf 7010456384819777716246) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359035)) (node (node (lf 15637881001) (lf 8043744288718243676218) (lf 15637881001) (lf 15637881001)) (node (lf 15906611405) (lf 17181925436) (lf 15906611405) (lf 15906611405)) (node (lf 893029) (lf 7969849208440028119066) (lf 893029) (lf 893029)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 1144016568390025274) (lf 33538393350157) (lf 33538393350157)) (node (lf 1843405) (lf 1022438076188426328) (lf 1843405) (lf 1843405)) (node (lf 17114718439) (lf 1153018272367902752) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403045515) (lf 1144016568994218042) (lf 10403045515) (lf 10403045515)) (node (lf 8855234388183685070992) (lf 9150666044325327929434) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653068487) (lf 675618013457858574) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264484952) (lf 990883183661121574) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1677910037) (lf 139646433263623) (lf 1677910037) (lf 1677910037)) (node (lf 1126002723126591642) (lf 1022408384810631188) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967070935) (lf 999883789603913748) (lf 14967070935) (lf 14967070935)) (node (lf 3227913) (lf 999917877283455038) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 7527109347266800336942) (lf 11476967587) (lf 11476967587)) (node (lf 15503909063) (lf 1044959919126413348) (lf 15503909063) (lf 15503909063)) (node (lf 108807751488355205487591464) (lf 792716001816215574) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424599))) (node (node (node (lf 106501) (lf 1080958477495304236) (lf 106501) (lf 106501)) (node (lf 1062946280693858444) (lf 8855419052257054507084) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 6051171644292049518604) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856689) (lf 999906880153747488) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13758734477) (lf 1144026464598868044) (lf 13758734477) (lf 13758734477)) (node (lf 1387141674337452068) (lf 1117024657037197412) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 12691900403601495359512) (lf 7010483402019495477262) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956054201) (lf 891809487940714544) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563877013) (lf 1144050653250650119) (lf 14563877013) (lf 14563877013)) (node (lf 17114325167) (lf 1022418280549646358) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 6789194534027151147028) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227925) (lf 140752388145222) (lf 3227925) (lf 3227925))) (node (node (lf 11342766243) (lf 9150548926545760272430) (lf 11342766243) (lf 11342766243)) (node (lf 1777865) (lf 124806381404208) (lf 1777865) (lf 1777865)) (node (lf 893003) (lf 1153025968278323222) (lf 893003) (lf 893003)) (lf 3408225))) (node (node (node (lf 1630343) (lf 1035923580867362862) (lf 1630343) (lf 1630343)) (node (lf 105015240155279) (lf 9372062994310682837068) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832836805) (lf 8117288045344570212364) (lf 14832836805) (lf 14832836805)) (node (lf 2007219) (lf 999895885305741348) (lf 2007219) (lf 2007219))) (node (node (lf 10805715087) (lf 1008926172358901850) (lf 10805715087) (lf 10805715087)) (node (lf 16577454231) (lf 124803965485068) (lf 16577454231) (lf 16577454231)) (node (lf 1558296054712647754) (lf 1153018271159943182) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 208914457788476) (lf 122058139205688) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10403094669) (lf 7896125292435443646508) (lf 10403094669) (lf 10403094669)) (node (lf 140750240546992) (lf 1022435873004388378) (lf 140750240546992) (lf 140750240546992)) (node (lf 13134568226422340206660) (lf 999903580813508628) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3457325)) (node (node (lf 3825606697) (lf 9371981913024715604014) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 138003608961080) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958059) (lf 999889287564787738) (lf 1958059) (lf 1958059)) (lf 3285391))) (node (node (node (lf 1646725) (lf 981886982408585274) (lf 1646725) (lf 1646725)) (node (lf 62125695688721) (lf 9150621006130030886998) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 990868890009960460) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1153025969217847332) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1035951068523839584) (lf 10403111059) (lf 10403111059)) (node (lf 16711622825) (lf 1022413881966198798) (lf 16711622825) (lf 16711622825)) (node (lf 6241869901) (lf 1153029266276384782) (lf 6241869901) (lf 6241869901)) (node (lf 141304358969569) (lf 1044939574134423612) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 2214780943) (lf 9371927868729675431980) (lf 2214780943) (lf 2214780943)) (node (lf 13490495683) (lf 1022438072430329888) (lf 13490495683) (lf 13490495683)) (node (lf 9076870067985174806694) (lf 1153006177068728342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 3959791659) (lf 9150548933142830039098) (lf 3959791659) (lf 3959791659)) (node (lf 1827019) (lf 138003609010238) (lf 1827019) (lf 1827019)) (node (lf 892973) (lf 1153040262198132762) (lf 892973) (lf 892973)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 837764097616855084) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 9150666026733141884986) (lf 97318390292645) (lf 97318390292645)) (node (lf 1974473) (lf 140754334449752) (lf 1974473) (lf 1974473)) (node (lf 17114718383) (lf 1153022670414479392) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624369291) (lf 981896878013235276) (lf 13624369291) (lf 13624369291)) (node (lf 1466531) (lf 1080987063388242016) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571270) (lf 8117243010447808053262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956299993) (lf 999907980068044838) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2214797333) (lf 1117019159478976519) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 1022421578950361108) (lf 4094124077) (lf 4094124077)) (node (lf 1144037465621479638) (lf 720657308266528788) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178765) (lf 140752388079678) (lf 3178765) (lf 3178765))) (node (node (lf 8338730055520019054755) (lf 837765194913890350) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 1022418281623388198) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 828744798835245078) (lf 136904835915977) (lf 136904835915977)) (lf 3211609))) (node (node (node (lf 1155205) (lf 837765197128482862) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 8855446073854818779212) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728707) (lf 999877191997177868) (lf 1728707) (lf 1728707)) (node (lf 17248952553) (lf 999917875270189088) (lf 17248952553) (lf 17248952553))) (node (node (lf 96216999387275) (lf 1008923973335646294) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416606359) (lf 9372026979807314968678) (lf 12416606359) (lf 12416606359)) (node (lf 16711885015) (lf 8560009904213916385294) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 1044931877553012784) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7969822190145161576596) (lf 8855220876281263800364) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325167) (lf 1022425977131155478) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 828743699323617300) (lf 17248821469) (lf 17248821469)) (node (lf 3162391) (lf 140752388292696) (lf 3162391) (lf 3162391))) (node (node (lf 127005338427555) (lf 8486484154289517969454) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 1022435874480783408) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 8117540252421261557782) (lf 909355) (lf 909355)) (lf 3375461))) (node (node (node (lf 335897) (lf 1116988373152940039) (lf 335897) (lf 335897)) (node (lf 105015105872015) (lf 8855419057754612645974) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564237461) (lf 7010501415318493364236) (lf 14564237461) (lf 14564237461)) (node (lf 2023603) (lf 7010591500505180471332) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1035947770123173978) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287270038) (lf 1022435872064864268) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1558295504352788506) (lf 1153022669206519822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 210015244697662) (lf 999906881764360248) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 14832378005) (lf 8855355984270085161004) (lf 14832378005) (lf 14832378005)) (node (lf 140749837828256) (lf 1044959918455324698) (lf 140749837828256) (lf 140749837828256)) (node (lf 57731273252903) (lf 999907978860085268) (lf 57731273252903) (lf 57731273252903)) (lf 3260721)) (node (node (lf 11879653543) (lf 7896125300132025040954) (lf 11879653543) (lf 11879653543)) (node (lf 12249052438445024641036) (lf 124807723647036) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2056363) (lf 1153018271965249562) (lf 2056363) (lf 2056363)) (lf 3457393))) (node (node (node (lf 1384601) (lf 102263507681338) (lf 1384601) (lf 1384601)) (node (lf 11216124826914660876304) (lf 9372062999808240975958) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12618104419557713690646) (lf 999917873928011788) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17114800375) (lf 999920074561912868) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161240211) (lf 1080987064931844192) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051498) (lf 1022425976594284558) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305051) (lf 1153040261392826382) (lf 15101305051) (lf 15101305051)) (node (lf 17249067233) (lf 140750776483900) (lf 17249067233) (lf 17249067233))) (node (node (lf 4228079639) (lf 9150593961442522431532) (lf 4228079639) (lf 4228079639)) (node (lf 1630279) (lf 140752723378208) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 7010483406417541988374) (lf 57731273498697) (lf 57731273498697)) (lf 3195205)) (node (node (lf 12550774955) (lf 8486484160886587736122) (lf 12550774955) (lf 12550774955)) (node (lf 1958111) (lf 1022438074846249028) (lf 1958111) (lf 1958111)) (node (lf 131957301805228) (lf 6789140497428692369440) (lf 131957301805228) (lf 131957301805228)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 963864887183458348) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 8265105227498765598796) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174915785) (lf 140752723869788) (lf 16174915785) (lf 16174915785)) (node (lf 1657386792662171752) (lf 122056528592928) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887797105876965343236) (lf 112159246549068) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3825623077) (lf 9150621011627589025888) (lf 3825623077) (lf 3825623077)) (node (lf 9076798002144061472918) (lf 693632411967373326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283625) (lf 140752387883046) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5972959257) (lf 1117024657909678192) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 138003608666132) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401323098144) (lf 738671706776043540) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293453) (lf 1153042464039993412) (lf 3293453) (lf 3293453))) (node (node (lf 774711505958748292) (lf 9371783754641110941742) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047159881) (lf 1022435873809694758) (lf 7047159881) (lf 7047159881)) (node (lf 1117024664621465800) (lf 855766396733718550) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3342681))) (node (node (node (lf 1105927) (lf 963865986829303854) (lf 1105927) (lf 1105927)) (node (lf 61027123585039) (lf 1080976068271964236) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430134419) (lf 1153002877862707212) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 1044957170078908448) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1080981567239487574) (lf 1187857) (lf 1187857)) (node (lf 12416508055) (lf 1022398488668962828) (lf 12416508055) (lf 12416508055)) (node (lf 136903762043033) (lf 999889286759481358) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089211) (lf 1153030368069730352) (lf 2089211) (lf 2089211))) (node (node (lf 14698111123) (lf 7896044227642150830124) (lf 14698111123) (lf 14698111123)) (node (lf 12819243169) (lf 138003608682518) (lf 12819243169) (lf 12819243169)) (node (lf 9445746397716005191840) (lf 999900282278576148) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211553) (lf 1153049062720471132) (lf 3211553) (lf 3211553))) (node (node (lf 1384489) (lf 1008901980754280494) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 140752723509296) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 1044957169407819798) (lf 1958125) (lf 1958125)) (lf 3539301))) (node (node (node (lf 1106053) (lf 918836587625283642) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715651750) (lf 8486511197877514797142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443482261) (lf 792710504258076684) (lf 16443482261) (lf 16443482261)) (node (lf 1859795) (lf 855774093315112996) (lf 1859795) (lf 1859795))) (node (node (lf 1450129) (lf 1117012562409111559) (lf 1450129) (lf 1450129)) (node (lf 1515577) (lf 140752723214348) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 122055320633358) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358887647) (lf 1153040264211398712) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 990879889287708812) (lf 963864884968865836) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 13624729795) (lf 1022408385615937568) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 140752387735572) (lf 131407277777063) (lf 131407277777063)) (lf 3211577)) (node (node (lf 12416524453) (lf 8486421110491804434490) (lf 12416524453) (lf 12416524453)) (node (lf 13758980237) (lf 15235530812) (lf 13758980237) (lf 13758980237)) (node (lf 7584194661) (lf 855768595756974106) (lf 7584194661) (lf 7584194661)) (lf 3424627))) (node (node (node (lf 1138699) (lf 1035930175722176519) (lf 1138699) (lf 1138699)) (node (lf 11879702673) (lf 9150593986731289870426) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 140752387670028) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783975) (lf 6789194543922755797030) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220755) (lf 1144037459110920199) (lf 1220755) (lf 1220755)) (node (lf 11584834533905444192282) (lf 138003608616974) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305037) (lf 140752387686414) (lf 15101305037) (lf 15101305037)) (node (lf 17248952545) (lf 122060555386940) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830169) (lf 1116987273641754668) (lf 6509830169) (lf 6509830169)) (node (lf 12027736550504451858438) (lf 1022418281489170468) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66527500755017) (lf 8560009908611962896406) (lf 66527500755017) (lf 66527500755017)) (lf 3162439)) (node (node (lf 11745452171) (lf 1008908577824047162) (lf 11745452171) (lf 11745452171)) (node (lf 13624729743) (lf 1022435875957178438) (lf 13624729743) (lf 13624729743)) (node (lf 7584210991) (lf 1153011675298037792) (lf 7584210991) (lf 7584210991)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p30615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a420886390b221b0435f86c30c924132829c4eb2001413e25b84968c9300e401e86c10d7e196c324846b08d213a425b904f10662084416881f076e19c47ac9002a09f00dc01d904ea0a31f643de504f97822e4c1068ae0a09b22b4450885d103622543388601062e412c20c8898a09713b47e3503b8c021562387c7e30e1e01723ccc7bb0fd61fea258c7e30f3212c2818c12700f9092612481bc8e6f1fc439b47dd8ff21f74322483fa06640c420d86510c9240ec35b86390b960bba388c71100b9172e60b8bc10cb619442eb85cb00960124026804f168a2c145d48261181a127411b8471107d41263cb872d8fe61cb238cc4ef1475123e38c848f04ed411e18a8942a08b0c544a65043a06e1c32820c7990fc640fe3a08182a077106c358859d099240ec03e503d89de13b444d503b809a012c328865d05b13e5e7cb8718885310a403e47df8fd61f7c32250398fc61e62391c7f10e4540de3f98718a06b04cc06d807ca067192432882eb0d6940c632886490b3640be1d786b2a05b037403e502b89921ada469c8d311a201f2814c8eb11da01f2813c05d033a1d1c38647118e2203f43e787309f3701747cd879aa04b2434488807ca047034c03e5021826a01f280fc28d051601f280ec60d04c51dbe17d876f09ad11b616e82d501de049c085446588ca1934236501b9ff613942ed8443088207e40fa802aa0330d841ad84628edf1dbc3b987a68f1f1fac3c7501781be01f280ac7730edd404e13c825ea02309e413147c38fb21f0a401c8030ece1b54807c64105ed403633986d2a0173ddc3fa50098c4209a412f5007885e1342802c3b72001400e21784cea00304ec2694fff8ff21eba7fec6710c021b4a7fdc5d10cbe13927dcc7b31f713fe6327829b08c60dc40154ff78c32176a7fac3230c0a1ecc36c4ff3875a01f27dfc3bd086a13e42724f498d863d1c1878f4905360a747df4ff19f3601727a3c6c30bb208041018f468ec31f8c3b0479d8f3a1d963d587649fdf10bc23a4fed896614fa7f5c5630b493fa62fe86d28f971f2c2de4fd18be60f0c7e84fe78c1a097a7dec6c30cc60a6c14e8fbd09cd1c1638287f69fcb17b47d647098e121fd43644fe38d8607f4193830c9fc31ecc3d08fb89fbf193c33184669fb717d47ed4fdd83ee3f6e057822a8f431e8438487f50d8d3f6640287a09f73134c26885b51f713f5e1c78f429fab0c94361829506151ece40188070e121c143fa87a31fa91c1e38387b29fab134c2d786c69fa70b7c134834c9f8f17bc7e386d2893f10dc21c802a8933127c32a84989fa3182c2ed4fcf878a0f040154fcd8d8e3eac7e5c6710c021b522aec5450ab93f262a38611071e1a142b74fc79f561b327e2c5470a9606f23e3c7090f8e16f27e1c5bd0fea20143e347a58e0e1e927e0c7f90f453efe1e48fbd878e00aa7ddc3bf077600aa7b6cf6d0f453ee631f86d29f6f15242a5802a8f131f643c44fb58c423ece3fb87f90fa53ec67a687d09f5f17d47c64fad90061c243fa84ef0d8d3eae7d088029f530a547d443098b9e172c18447c98f9216f27d4c5cf0b960c941844fa78512089a7d2c0af04593e8e3d08fa1900a1fd23a9c7d90ea53e7e33e82eb0d713e76172805d0ec63e6e3e787108abf0a6433280f305ad0936026855f049a06f27ccc03b03aa06340d04f978fe61cfa7cac68902153d0e3438f429f27195c331849688f711ec24086649f2300e4096807c8acb151c2b285da9f1f075c0ea822684a7094c182819304093e3636181f70bb53e2e30883b90bb53e2602681d900f93e1e0a78d169f0b0ef42ed448f8fe61d52244c48f091219927c1c04f074e01f27c0c3b10d5a18dc2d34f7f86760d141a48eba8e8f1fcc3a3477f8fe21dfa7bec6bf0cee0bc27bdc41d00f91db63b3876d0e121c1c3fa87a509a616bc36742f18c2e0cbc37342ef85de0bc403e4f79876201f27b0c43509ea1b042848f609eef20143b341af852e0b9c0d782d49eeb06c413e826494db29b428e4f6d8e0a201a7a2cf4509cd3d8e2a185eb1ec52aa6344866486030c0455b4a6d9e9a1eb2180c301142229b438487f5062a2aa27b3c6c10876143c7b0c3c309bd29b6190876710061b5c36c86410ce616dc53682ff027204ec5458f5f8d8210ec28783c309cd0c067af8f6d06021fd438488030db2181419889cc86033db41808f670d860c3c2ec81f713063d2c27484ed1ec22a2a7b3c1391ece1b1c2d585af0db2201c0a2870515161e8c269430186060c047b489831eea1b1c2ee85ed148a02bc115833f0a0a058a7bac6c309d213b42788a8b148a0ef47a44f698bde3da27b6cf5d03fa07dc4e689830c0a17bc36c88030e121fd47b4c3190d913d9e2768f669ebf1b0c7b44aa995521b223b4cf6d0e121fd47af87690e0a3dce40386d90b561b227b8c8071edf1fe43b44f6d8ece200c17c86410dad3dae14982f69ed30c6c19189cd052a07f41844f67828a2a2a7b2c5431ec7066c2a94f61886a13927afc2fb0b621b227aec2951eb71b0c1844aa98bce2aa27acc7a10f461c2438287f5100e3d5e3638f558b561b4a7a9c13b03e2134432182fe8f931fe43e44f518bda1b227a7c13b05f53d3640288029e9717bc3634f4989ca198c1874f4789ca3d16220844300553d0e2a38613037615ba2d0c6830dd9167e2cf807b0b41) (ReplayFast.packedGroup 6 0x2782896c6f11f4944ae33c856e939b18144e6512984f20d4a85ac5ed2169449e7ac8fb8a24b17bc4ab512381be0d4a890c7b30dad447e2dd84d2a23b15c42b4511b89a613441db842f1445446609d82ff0b76400288bc0af0bea07cc13c822aa22b1c543fa51138c2a1b9a888c5d90455443e3b682f886130c24373510d9f46134a885c37108c544261008f5aa20f10d488051058c2a1bb2881c071085544061e184dea1ff0d0437650fd8a7a14e471b50fb865e1bb287cc1f71eb543de1de84fd09c943d633590eaa1e7179c36350f18402080c24f50ef8d0a0e3c21984b3092d43b619390b2a1d73d6426785af0b6a1b1c7d586d2a1d31ebc3d687051e9a3d5a873c4a30d1d439621a8462a1c73eac3644f49828a3d22870c0d304c5426e84d87fea1bf1b2480582f8a1bb183c33f856f0ace076c2d450db8202059a86cc43308c502de0ff80b704c5435e3ff86c6a1ab03bc7ca50d39f82133a868c3690ee201723c5c78b0fc9433e71c8e3508e23602866c13906151f7619082930daa1f7440350cb85421542322c7a50c89432604780bca18f199c26386b6a18b1c143f350c383ce168a860c5750d2142fe3ac8712a17b42d426950bb8b461aca85cce431c721a3470b50b78e261d6413a4f879f0e3d0285acfa30d9d42ce0fe8f5aa1630f0c21a84fb09bd42be08287370e1542b613f827d00f942ae27583b7200542a627c90a7886a137a852c4eb212d428e30b86eaa14313c484fc5ed0d8d42762f684ef0f42426284dc7070a39426621784ef212f0edc26746e58c2a14343725093997205c464d50858d0214547a2507183ba0692833c1e50b454176143828300f9416e1db84d2a0771c4c3ac8276a03717b42788fcc9ff3129c3474fad82de38d27d2c6771e893a6674c85571e4d3e1e772868d1e6d3d4e1ad83909e8b185437248058aea1a3a3fcc29d1ff11fce017905c8fe31b0480d47eb863a3d4a3f4c049212511b683e846c8fc71b047a247e18bc23eb23edc6c121091f662a2903a8faf17cc83347cf8be641c2124c04d04911f3614a905a8f8317d47d247b982963e1a2a7c5430a9d15662a28558833b00cc0ce4369806a0da21b5c03506d5028601780a0813b00bc04e409f805e027a051c02f014504160218104816b010405a41a9808a06a20d5c04503550db601a836c835b01140d640fd806203f21bdc04706f50df6023837c86f3011c1bc437f808e0dfa2adc5450ab51ed63fc87b88e2b201438a478b900a1f023c2c8050f151dee3e7877a8e3b1f3c38e47578f9e1d5a3c1c7cf0f091de63f187788e971f8c3a5473b8fc61cea397c7e30e5d1dce3f187828ea31dcc3a847938f6a1e4a3e5c7d90f951f163ec87d68f771fac3f4475b8fd61d6a3bec7eb0f751dc63b8877c8f3f1dc43cf47ab8f561f123acc7ab0eb11d363d5874c8f531fcc3d447778fe61dda007c7f1001d1d263f887488c8b1f8432247158fb619122dec7cd0b79017638a805c8e271c4c02e470d8e1a0172385c70b00b91e8e190813b05f2190c17d85bb0c8216dc36a88070ff21e8c26b4f7586563dd22a8c5430aa1154e2a185528c131afc30450598a8e41627eec5f51fb93e560258f94849b075c1264253812a094a7c0c1e71f010bc635f82f0837b01340de4391809e0e42374c6bf0dd11b9e35f86e68dd71afc37546e58d7e1b92376c6bf0dd9168635f85a089c71b0427144e18d821382188c6c30621139e36084e689bf1b0426f44e58d8213920cbc54b032d0d8e2a483628adf151c2b7410b8096042a05ec049017902c601b80b08adb151c2b6456b8a8e15aa2b4c5470ad1159e2a38566833f00ec0cf41a5807606920d0c03b0341068e01d81a286eb00f41ba430b8d860c2a186c6c306190c3e361830e9f7f1b047df507f807641fa831c5f320c53fee3608ffa9f8b01347e24f7d8de23df2381c20f0416316a007c703001d425633386b4a12702f404880938126176a848c66501f24232847c5d304060804332843f887a10fc015508d8ba6174404c8fb6a117059c0b08089016140ae32586530d653e862a381bb1f413cee2f5819b0425126602784989e3b199c8154e779e7639dc2a68f1ca10f041c84346bd8cf6199c25b86b68d771aec32386bca11304a409386b6a10f12fc24c50858cce10d433250838cfa41f416e82d508da041c176807ca10319f42ce82ed0d6937f66fe8d190556385283fc0650036068283ec04b009a0b7283dc667205d41b6836828120f30bac195834ea0df07c47ffc31f20f11fde7ff87f6a0db41bc83680370076419c18a8319102d41e63028802a0ef04647ce5069807200f4834506d85d641b2837c05f00da005483750758bce1b22839c5471f4141c614481f7045141be33e829520b606f42c88667107d1d763ae874f8fb21d3a836c039007641ae7348d4b05563b42834c4c308c93dae0f88f6a9f43164433c905890071b247d088028ecf00e401b80130022059c0ae84d9028d1c263848766a0cf0a241175065855e1ef63de87d90eb9418e01b803b04f607cc114506183362e0282fc1c11749410e821805ca0bb017482180a2a0b70bac19282d48c13182437350598c0e15a282bc039007a11a423584a320ab13a428e504d886a13ec23550338c1a0a0431e483f85d619f435a4649852a0b522ebc83f006e00ec81985d70c72)) (q (ReplayFast.packedGroup 6 0xe492c436d971e2c841558bd080bb01743b8836ca4cf0ea406c83e5085549962a3806700ca168a8dfc0d9237d498e85f8272a4c33e6412f525f8ca619842a3854b00ee04d40de82d8a05f194c32583b1205d49760ef81a0a4b7075c0de525981da02247db52578a8e01e403b85a2a4ab050c09f802aa4a717f433586d49fd70e9c7f5524f8086493c64d4f9b9f3612b23cec2e50f3a12ba928c5bf0b8e098a927c045198a0afc66b8f99198249361538ce29fd7076c7f544958ef61e6a246c48d092a19928cfcf95233d492e0c6819e88e710bc2395109852a1a1c16b429b85364422924c5f5045948d633b9234a247037489146a398e2399c1068eb48d331a643518664a48f0d4431d834ca48b033c86452438c6a18ac2ed4fbd8cc63ef23f1c5d90402080c3f15241851218f28fad1f50fc948fe339842f247542d684c84ef216948f687186d2a47713b4875523982f632b291bc125021548d619492338de21b9a918c66f09da129c917c6c7218a1a3a2acc5590d1e0ddc25184968afb07342be522d8a221bb290cd2190c3d48ae3fe87c50c3d3ef627383c91f7940fe387903ea45319f489852278b061a3a912c2a70aa13e2e2a38f8aa4471bec2c8883ea2631b0c89852219e9a3ff290fc0c904e6027481b8754a4034804347521d8daa16dc17b521b8d2248663dd87d4a42f07840d25215875a0dd2909c5fd0bc6187a908c1ef05ed483e2b882690c4148362fe866b0b0647a436a520b86e20d8a8fdd1fb10151ed63da87d2a413460c40452078b0615449008690a40b10cc26552038b06153a900c7b50fcd1f862fe87e10da547fe2b9854ea3fb15c48fdc7c50c4147e623191f78caa1ae28facf4d0da547ce18a86c8a3e33ec436951ef8332089a8f6c1451f7d47ae2ab8f3ea3d33ec430f51e786022a728f2c59d20da01f28f1c42b01a6102a8f0c0f101e6477e352869b0cc9477607980f10cc9476e0fd81b723b3184c12f51d78042033c0da80bca3ab168c89585a8a3a71d9439951d1872a0d6407e91b906d106a62ab81a8a39f000404f51cd818e00bc02180e30e21472e1d8842b0c5a189c2ed51c980b6015c0299041a08212b28e3c35906d1471607d84689b67011c0218db28e8b183c376457d808a00cc0c5857d03521d243a2870b0b0a0672390c3690ee21c828e1c39d0fe5470606f842a9e7301c42654e999d323ce28dfc3e9085542a61de90a8a37b191c32a8466a37704841cf87f2a3731dc439a50278266132a2bec0330afa15cc813518d8bc246328dbc3990e1d46d63438613037615a28d9c5c50bb2089a16dc3df07d6176a169c2db0cae0b4a8d8c11b01c611c408251af888e11543325185819a46128d6c207033d46ae07a8664a353038c07e51a78cca46960c881a0a34700940d051a185860adc332519f859219928cec71b0139466e07280fca3331cb407e5197831606aa8cac0810169464e330865305b1464636a8f7105ed463e0ee81a0a31b3ed4363518b83be067a8c4c67d05a944862769120a30f15542d24ff3807a3fca8c2c0870161347e6988d1f041a30ea8c1c7bb0d2111ce33784a708e546063cc854ea2ff2ffc5cf855718253d4e1d08f52a2fb1eec404517b843a067a8bccb21055a2e3a8b9c50508cd11de27d847689ff1b0c14a8aa888ef13fc23b8a9122e645de8b487f513723d348ad5175a19a2a2a657c175195d11de286851308ed1b7e14a82d688ef13fc53e84e906520a5434190f912d617bc28a830914ae1b7c3788a8f094e19bc36387fb0ffe1e3c3dd87070d261a3c28f82df0ae205f416a82d7020645a423b911b069a0ddc10081d70ace06f28b9c4e9052a0c9487c8f4b12d50c2e14a8333061545c638e8730a2db3fc48b6516f8cd61b5a8b6c79b095d45ae8478f5aa2d30a54876516783760b728b2c5ed0d99458e077810aa2c318fc2da84cea2bf20343ff91598db2450e2d586c69e9f07c47a75131852a19923d3c66b22750bfe3d387a5202a203417f511b852a0c947ad50cd8c221a141c78566a00b066c2a844ffa19a13348a1915909fe145c274900489ff13a42859131085e27b427f813b223544c627484d1099e04ec1db9130a00b14148028fb9027627847f2915ea00b28648028a4ca2b3133414a832522b20a5419290f921660c2c0a6835106a60b9c891828e8c830c8c36b42ff86421b6436b85b70c820bfa8afca1914063ff4180838f1e86266c8adc32322b5450e28091430f4a1ffc274850522a6280c85089e0a2bb0c547b5515b8c0a1b628acc5290e02145c33e82eb05ae1244245915905d619f43e68325052a1b0c7d48f5b21660d342e9820103ae19940de869f0acd45660a6830aa28319f48a051438f4a1ffc192829509d2450a8abc2eb06a1455634182f0a27b19b43ef512f852e06f2866d0cd225e04ec2748505227a1e943ff9153862a1b2a897c51513da4274897515185d61af28a7c1f3045545360f98262a297031c05151498d060cb4889514782760bf28a2c6832225433614a833309d2450c3fa8fd90a0a433489e51438d8e3d6c0fb913e86130ccc14a8683061144962f69124a283199c17586b6a27f179c2f7897ca27b145488d46eb8c2a1baa89dc6c71f561b5a89cc6850cc944de2dc84ce8dd319dc3745135810e00aa87dc61721f544ce2538692a263140c4f0512f8a0a) (ReplayFast.packedGroup 6 0x15823a4c0c118bd1a7634e8e0525ce1e7c0bd8cc6835b08f40d645618182027a10dc21b0bb5122675b82c183c2079c2b0400d81fe0032117c3a500f900366988489001a3adc1178eb1073e0b0402d80e10e22011c02092e31d5d122605f87490032004c3c1807d024a381406184888f3f0fe475a478387523ab469882c1045e3ac40068eb725be3abc1ac80e1004a03f41cf87310ef60dac2a681a11c911d260068eb7045e3ac41cf82c11a62016c0708d8f00861c443a4847125c11d2607e87350f3e0e7c25784ad0d1a06049728ea28e731c2c3bf837e845f08bc702869d9baa122696b8eb4835b155c0d6447f9d720e9e350869723b90b06698811702363814758822f875e461a06ac69d090e4b52006cd31003211fc00681170236381406a8eb0801b11fc8d18e491a620064009800d1d620ecc06a8e05045e01f406692f4845f04d4244400d858211fc698805b01c203f439587310e921dec11783cb07ca3ab41cd91c706d23abc00683a71fd616947408555035508be8d1847f1a6208bc06c801f016246cc07080fd0e62128c02d83b10e723ab43c192988f2f18b42d44783803e02c45d78bb108ca05642808e052396030c0f980bd198d1ce601383748583468c16085639a621586724848985563a8a23fc48908fe1a7c75c447f9a6208bc62f848908fe3ac408d83b101c203f4398805b004e1ce42b092990ac515869658eb1018e03047028561198d1ce6070811b01fa1cc4117805b004e02fc94c8ead0b521a96212837488ff08bc02d80e10032004c1d986a508aa3ab439c8d8f021e1e0c03e92d5017e1c441ca8eaf08fe3ad23c1c10f00b604cc3cb8e051d5e0e548e64739876608bc02d80e10032004c094807d017e1ce438883951d5e121496a47398766045c8c38e04891334c45d78bb10912043c08d81191b1e3ac475191e125ee4772244cc5f1a62038400c801301fa122405f80c70182381466383b1230e01f47588561824a4b446c7872b0e6e46c2244c0e11a6208bc02d801f0032004c0128027175e2ec438883930f060e5c757849f0e722ebc5d886570ac20e442448eb48f0734c411780e100b61c441c98eb10f063ab4227918702cd1e0e1c983951d5e461c3c145639d5a16a42088374845f010c2b18d8e81ab0ecc06a4225844a171c11752f7890e4bfa2b1c027008e01147578e8102120e9c2b18390a30f04cc06e92ca8f2f04cc3c1ce051d6a101497a477786d61dd41bcc77f06f11cf606192d681ab04cc06a405b804a016c75181cb25f6392239cc2990cc912be25791990f2d125624a84ac8d4f1ddc1b542c18d5a3ae202dc01f0032004c0128027175e2ec414c92fd1c9207040e68e811d6e0b0402d8563260210fc33286a71fd5016e1758eaf25fa39240e08e810582073475b829925ee363c02d8057037e038400f8019002600945d78bb10e720ecc97f846f087e0414332873d08aa1e0c7568359230e0df239cceaf25fa39240e08e8105820a6497b8d8f00ae038400f8019002600945d78bb11d6211c408287390e7a1cb43c1849f0cca4c14756846101fa34c2982c05b26070d641bc5301874e0e4297fc13507664b5696a84caa5fb009497dc1bf03414be60ad822aa5ef06fc97c8ea3057e4bda97cc1c503963a047cc8e48a5ef3a048d181c11c914b969728e04a5eb331c6eac16f02d6363c0778dd4a5df1a3497752f38106027a978c6810a2a4412977d2e51d454bb60f3807ca5d713ec974c43509c94b9e75583431d714b961a48eb8a5c70fd466352e19d5e4b7e1f98eb4a5bb477408552db826a3e2296cc2c7059e199296bc3f9198d4b5675a852d1d714b4e075810a856b0af415a8664a5a30fd475752cf886a1382966c3af0a76132a8dbc047236d4b2e009801900f94b26008801700f91c86005800507a61c8404f52c787a6027a962d1dd25490d761ae8374a58719ec33c8390a583011c1ac90d0a57f079c2d252bd946a13bc53c52bb8c2215a2046c1172335022e045808d0bb54ae624192b6a4970754925471180621c421bdc3590aae0dea95bc12922c54ad621984a081ab00dc06a807ca5670fc41fd85daa5630ebc29c842aa55f0e541ac8379255b0da43bbc7770f014a3e30c928e87ff0ffc20385da84a3091c12885daa55703641ef808d01614aa6014838b03794a9e1d685a8a54b04a4241810a8e2701141cc85570e261d340d55049823603f482484aca547122c079810aa5430f0c272529f837a008405e529d886612dc333846881d3039c074864509a94a6e2f883ec9ef3037c7bc5299806a0e6c7f85297811e3eda949c5d325254a56025804d23252c5658a8b7f17860ab45895293845a4a2411552858ae6291a82fd28520be2e3a948c0cd251f021c05e528d818e4a2e041809ca513152c8c74b15a5122c541538b0ca5130aa41558b80a50f14dc8df5285839a071c5bd5283a5062ef40e18ba4a50707440e38b94a4db0e949365281846e2c02906c5df241949762a5925ca4ff2f343468c0e953b49fc54a8583153949fe2ba857b152d49f62a68b68a4f7011c0218b36a4f3032c81d527796c6146c5e6449b8ca6197c24e83f3093549d66148c150d1a2f4a939c6530cc2151c2a581bd066e0b5a938c54b24df07840d047ab8f561c4a936c5470a9211fc1c8526b87c249a61d48374850b0a140f3863ca4b3))) (q (q (ReplayFast.packedGroup 6 0x1e726c8cd910b9a1cca9c3c2e9030a0d529c2c28104b93d7e7b3814d1ebd4e0e27e8f66a703173c115530f8c0a4bf2273c66309aa0f1c273530da61a4c3c26f537f82860f24273537d8be608aa9bdc57520093ffe18b81ef0bde3ffa9bcc27906994dde8b4829b03794dd60a28fd4a69b01dc173934c952b160c54a53738d06381a9b8c57b267e3f4c310530b89fa4c2a97bc31525ed4dbe149911523e54db60f9827923b14dae0b081670112051a9b4c31d24214d9e06d81d7051d44fe89f86c6a6cb0cb497853638d060cb402d4f4f863a3d3a26ac29709a94d8677e8f090d1a3b429afc0d3219148b634086649c0f144c8824d918d0248b2664ce071b2205bc664535d8ffe427a17fc13b05fe134282cc68720b14d6e2128f88a5ef4bdc7b553058c1a4c129acce3919ee05bc6dc4e2799ce36ac0b78e26a6af07cc7ed4a358bda28d20afc17d02bd4cd699a83eca6ab09a40cc8224a6a7183c2b353518d0e0b529a7d18502b944f62a2913ca11f1a2484744e389ee138a907c6110acd06de0db920ea69b042c16b51f78c9a47da9a5c64f0cae1ae20d5c74b03554d26026804f0add4d1e1db83d8a68b063416c5343831a06f29a0c5b507b14cfe2bd866d0d214cf64c890cd1331138e1e1850909c5135614c802a85f713542dd82faa23b06ec16a47b5a4061ed430f42418ea61f141208621034e447299dc1a705be0b5299cc1a705be1e2a99bc50d22094cd62e285d904594cce01d803704494cc60a380ed02cd4cbe30b83370b414cb605680a901794cae01381469f0b17c47c24fbd81ae02c266fcda502de337a66ace1519aa366a281c503015e059a3f1c7e31f7a0c3a994c17d02cd481e2ef9206a64f19e42b4532582ce035c845532399ba38740b78da2a643160c98c531f809e0e34015531d83b206f298dc129021547660dd91d8a2cf1a1c8b353198af62ab298bc1b504b94c5609a82d28f1719b42fd857b0ab61e2c348455d8f861572869d00d085e434c4035313824e042a988c1bb0d0e46d416a857105be1a42907c61304be483c2b445518bce1542221d30d24aa13842718443261f0f24015530d88820f1c26f530b877a02bc886c5f507d93dee1db84ef221a43ca211c4231ef5494e2c1920924a547ee2fe85df24a6160c8fd50098c2646d40dd857120114c2630681f304f617cc12f8f99044d4bd63fa85b725e94c1e0fb8f5ca60b07cc2f985da8edf04ec36c86d70b6e16d431f876ea5ff3da47d5915aa31f17d4924918f045542f61db84ef2179486e90d862090030c640f6826b1ed23cec3a888008853438c36a4427884e10a2908d1f3201645723cec29306264842218c1210f3903a621880e8a3cb166c8f2516b8d8645aa3fcc6630ff112561cd8494895f046c25752c1872a4b02389c1c70e25423e361908ea5af048496b52d1873e4b420d6c1c703594bf6335923ca39b04448e651ab875246aa740c04b1d0134c60f18d3086f70e741bd42858be60a1297dc11701f906a60e381a8a1fb14c487e50c18cda4302966c13325994b4e09192d2a54f078495352038bbe480a949c5c12525497e094925ea32b03048ca517b83ba45ea892c5e1224944fe2f0913e8fb319c43ec424983ae09223e6c67d0f994a3e066928ea49f010492747458cfe1d122ebc5c30bad33560b78cd4a29f09ec8a752f7a02a200436552f59eee0bda7b6cf6d0da946462d585b123214bbe343856ea043078c81052e786ea008c05852e583ba067a971c3b10c7207942d452e1875a169296fc44d08c2199296bc68d05c915b6342856ca5ab010c08a870e833b071c2a6818b033909660ff825901254b460e992c382421c3a001c0350ef21c3c0018368a3ff034486451df8b9e176420551cb8c3609da7cbcf970305471e86e859ea36316fc2e78226a35700f406c83e500fa00741ba51a984ee468e3ab8742a33304cc06e8ff2891303642444f7983ca3de28c3c097012a176a80ec0df03ca18e41474feb86b60dd27a2c0dd08553ce61f283749d6f00a40cf4eaf8c160ee42f885da9d4717b41db84ef07a93a06092902c892b12541b44e49828204f47db4e0584a2375606887e89b1f3ecc3114d3183be0892132c0751e71097613285cf04b92ec619582d68f3f44141a18f448f070a5419290f88ecb1ff482885528c130a5419286088e7b177c8ff47338876144426f46a98502407234ec64f05ad182617582d688ff17848f9437f8c0e159a160c10f235103c67ca92a30cc90356248810a80b71bd4304400d975e2ec4006807b00ee1a746c782c108de016c758847f25a9016e02d839701e23aba02dc0d50d3a363c0758d31001a016c07092df1d5e011c75a80fd0e221ccc39e87651c0a0b9c75182e525de0aac75b81e11c910b061bf92e081e31a746c780f1001a01dc03d8027175e2ec41608eb7073e0e747588ead090a4b5496191ae85831a746c780eb1a620b04006448987ca02c21bfc69d1b1e03c4079800d00ee01ec5d78bb106fe0e5c1ca83991d623ab475b91df08aa4b5424391dc86ff1a746c780eb1a6200341bf8e8103b23a8c0ea82ab1c910dfe34e8d8f01d634c400686a906fe155c24446a98d3a363c06a80eb1a6203848cc878081ab1a746c780eb1a62003403b807b175e2ec408d81191d623a8c06a91dd0d524b542418eb481ef03dc8d545618102) (ReplayFast.packedGroup 6 0x220426f894706aa07d42ec81f3088613944cc925507aa277c9f58a0109e23dd44fb8a0921e61fd47a6851322b628521eac37126150d5626f89471eea27dc360887d11020d544ef90a91f7e0ef42fa813f02863edc9e2435586aa284426f89470bc24fac5008f7513ee13ec21a84f123d2284c50490f30ffa1ffc81683d520a21f14383814f2646188c13482250332154c1b293b10a394c8e2fe85ff142a3df44cc51e9a7d6280427885e11eea27dc27d90a10ffa40b41ea90510f8a053c50485e10b0615449aa86249ecb19ac2c185fd23d23fa226fc35514224fac5008f6513be17947ba89f709e213ec21a8f69063240b41ea814907863d9c26f92d307f24c8a1eac7ff0e0e1ff43c4843509ca0ed428e93b307a9480e1b28462a05b1ffc383843508ce128c28e4f659eea27dc21a86c110fa22047df8143027e3edc1aa8a110bca3d94332866909f64ff47ba89f7086a3da43fa92031e9a284c7f4902c9ecb3dd44fb84fb086a0a447b483190ffa1fec828875b1eca11ac07d82b3033628229fec9991eea27dc85492ff0a2628529f6c2891fb50d561aa93fd27d628049f6936314294df6144937ca7db13c44cc915b100e1c149f643559eea27dc9f58a0110fa2204a0389df09e250141958354a80f183427d84351f7e0ef42f8813f02863edc7c281fb24aa0dc41f6814f08d550167ba89f70df6284c37a8a150cd613ec8749386a7fb10444ef5387a7d628047ba89f71ece40544f54355a7d62804140841113be13c41aa8a1321421ffc3838f7513ee13ec78a843527d6280479e93870a1e0f0c4f584e5094e458c28f81711b790d56440887d050219f41758354a05b3df450a4f75a05a284c9f58a0127fa28543358f7513be3f9427590e90dae3d647dc816d0a41500e85b81cf03a21a42a00c46302ae11a2816c66727fa28547ba89df27d6280443e88811fca456c4cc82eb06564ffc33e87e114221bec1408355a102431c78e902d06a94ffe2f684eb0c7e1e84852515f89d63f948af86d70f4a18fc85253fd9eea277c9f58a0127fa42ac9b289eaa7fb1e943ff90a0a7f71fdc29050fba2e20b027bad0fb22923dd2996c4a71e693dd687d93eb140213b42828f751c7a3cf450a932d07f233ec0b590d78f663ee436c87a50b56435a996d3eb140213b479e817307f233ea7bad0fb27d6280428284ed1e7a13340c28187265a33ec9fd8a150a2e4ff478a817902f60c8c6f98dbd1332052495c80ef0c323dd4232814706e64b229fec31b06761af42088a13142219ac2f0913aa7f7061419685051e2a05e40bd8df31b7a14548b1532da1f64fac500850509da0fe479e5231900e1c147b450fba7d6280427693ed0ffe1c1c87d817d0a4143ee9f58a010a0a13b491893ed0fea3f6471d90fb19f205ac0b98fb91e260cb450a50fba7d62804282923109da38ec9f687f51fb243ec6f8816302da4cb41958f12a1f7133409c808f1f7213440a38a15085e03b44f581670d0243ec99653f981de4fc60478146a46348c49f4c411142148c628293eb140213b49f687f527e23d343fe9051099a186c9188a150a2e1c048ad8433096e199c4cc8463222e3d944a35231a7d628043788515142627ac9f49230a7ef040423253f18bce28229f6d0f314114fae9f586f70dfa1bfc50a8a13142217842fe938f10161f149f4861ea7d74fc49fb8a1527da27ac33993eb1fd2106450853ed8a164fb29f5cfe527d54fde28693ec9ecb0d947b28a08a7eb13bc84f53f3865a1baa976c3b125d94fb628093ed27e33d844fb53ef99fe05bc6e053ed9e7a13bc9f5c40f13bd4fa62c18a08a4071ff43fd90510f76480a9f3c4ed21e54f961d491e2a407480c50453e3833639b29cccf4b0632066c9cc87fa9fef07f47fb5341a682187a1ecc5bb07b14d763d2935c8f3315443cc90f2a7c31d6413953df81c61c429eec3b70f951dbe190876ea6f717ac9bd4f858d823e1296bc1d325ad43be28590eea26f1b0489b536d86564db2802c5eb20094eae13c93aaa7b70edc27583d8a0cb17ac802819b20c94f6608b87108c8b191480153538cfe4d4a142c289050944062899100a7af1ebc28e53d58bf6187a9e9ce2502de33929e8c32f25e14f3e37b9084a79b07c417b53a78d0a4e9a9e5c7990d8d4f262f18622a78f17f430f53c587ee176a995c3b907d9008e011932aa78713b42788950a7833d9c26553bf89f64b3a9dec46708d613041ba53bb8bce154a9dcc18d24dd4ede2828160a0a70edc82953b58b9a0fb2901d203244e4ece1b293b18946118a9d7c3ab08d54eb61d484629fdb14047f653ab83e6089a80ac4a70a39203e1cf870e8edf1e8c80a880f0edd4ea62da84d6a74f0e3c25053a583120d4a9d1c217043e176a9d0c6070ad545d62b891748b27164c3428607070e159a271c14509c54dc62fd93708853464421451378a8e44da9cfc2f720161b3a9cec6f521091ed62c187b4a73707d493753998eb60aba9cbcf6912854e5698f856ea023185c80853938bc21b1a038c071051d44562a1911521e546c61c48362a27300f401b83eca26f10ec89c428583be46c414247918ff61fd43ef8fd9226d15762ae8790836f07ec0db5391863210a2900c5832402480a9c7c66b1fd14e362fe900c9ed70c747b5538b8a8e167c614520f8d0e483a3dec19b200a1ef415953898642)) (q (ReplayFast.packedGroup 6 0x14e49f7900e956b0184033842a951f017c027804b151e21bc55a843b0d12128255aca8f10de3f0c447851900be018c03384a3099642a455a4fc380be013c0248abb8786454a54cc6150772102a547ca8f10be13b402f804f0092128c1dc840b0a3a185430887ad155e223a547c4a3090313b483993d680bf128c2958875151e21bc2768fc310be4ffc02f86151532223a02fc4a30a5621d4547886f1f86217c0268019002e017c00d8fe515761fd47ec909910ce14542409395111e428e7fe8354957713b455d50738e0a4fd27e1c4ed082222142f0851d0f5e1c143634abba1e621e2547c52b00c6019c251850f0a26219c265888f0ce62ad420888850bc23fa42fe880b0f8a0fdc2088885009e013430f85710ad62a3c43c4ab590ea0184026806710be13c4215851d20e61eb4557d22106a92a662fc8a6d94da1b4a402c66d10092a3e2b983548c1f183c33f934894e70cbc28690a2942f42ac4fc938d13f9274637d883e89ff199c27f492184a21fa23edc67d0fb5247e2388dc0845f013c11747e38bb2171c89c44d193a2285c2688a8f1242247c3f184771e911f8e4e88a1709a22a3c490891f028a1f8a525c4fb1ecd27464e888070e0a0c5483a8aae93a3274455d8321156927462688a05151d262630a87eb865a16823d1c12722c5134626889890f462aec3f59405142d1fae7e184ed223e2ad4403870526a91e8e7e184ed0f460c5450b81f706523d6c18686610272501c26987a50ffe3f0c27693548f473f0c27687a3142e07dc1948f5b061a198409c940727c6134a3d1cfc309da0a4c09d910f0eda0c748a389d10b62445c85e8a4a89a33f0c2768f4b0fea3ddc18c84d11576502488f87a3142d13467e184ed1e961fd47bb8fd90632134450b81ef2651134626889d1065e3f0c2768f4b0fea3f6454c8fe289a33f0c2768f4b0fea3ddc7ec83190bde503453987eb09a2285aa06cabb281241bc88f8a1694e73ddc7ec92f106521fac50b44d194e610bc268940b82723f52a04cabb156a3eac3655407876a0edc52586151f5d4ff628281669f874ff450b8fc311f23d845479405862a1dba9fecfc322d227443c192ff13113f0e47c8abb065a3f0a9f5c3290dd7143437553e39f461b2a9d8c1e3051d4e462f793909f871b443418fc2a6ab43cc557534782d633a28a9c6150815447e8b4832313a12ad636c86d71f9618143398ab513a23f5c53946eb8dee1baa7e1d33715752a6609c8145151e13b4268842f25e229ca53fc3a3072128e6149939e940b13ec21a910091f323ec47c8a7f140a13ec8804a0591f210d453f49c381520fb24bbc5430bce3f0c83a48f991f228144bb911f09de28e488b89c3063a2a6288fc8f9140a0c5414993b10f4a04ec8a987f51eee447c8a3515391f2454c502497792ee17bc47c8a05062e07bc14993550e131c2417e43db876e13bc26943d787b616bc1eb4aa78a8e1692551c5ed09de4d1a54cc8fb065a2a8a47dc8fb0bce2a6247dc8fb11f20c5450248fb954e4f8c47d53e98ffa414480248fb91f62a9a9d8c8f9140a0c543ff93b0a7c723e41908a04a79b178436453b3852648729d8d07515314dce2f484ef0d9d4d5647c813b14092a8e47c8a0526c62a8c2f08293062a437c9b9813b14fd404e0f9901291f323e47ea50e383c2067a47cc8f9028a29fa54fccd91c3205bc6cf4a639b4e05bc67148f991f24ec455348fba1c6298a47cc13d02820c9436884cd26aa1edc47d88f9053600ac3c18977153217ac0cd8a9f0aa63f3c28b8365087e46c29aad3551e9a298a54fd3550f0625dc54c81a327c5298e36c86d71ffa18143398a9f13863f5c53153a99e9a3f6421793a920194d569aa93b18f0625dc14a9363154643b44e1880115314e1e33990eaa6ab2a9c8b483231385404e30b9012a5eb02240155191a32210a497a86c8a6773d0c0dd840504b9402e80593cc9af332c40bd8d78a66b335c6ce816f1c2d4ca609d91470c861342991c5f526694906828855089af10bc09d84d6a45f0fcc1b152099c7a1b8471d4ff98cde3fe28a7c5f3229d15663368558a40317cc92051e99d7a1534729511da18a1b223ecc3770aea1f62816c2150192084a807c5390a7639027bac75704e53db6335938f22fa489a50acf1302e633e2509d0cd06a928467d586d88b6f1b6436b85b7201d1576194805a88f3157423c4a0984de188a500c3770ae61f624fbc5fd0db127ae2b993d48ab71fec3dd87fd0f8619b432786470ab64cec34842f18dee0bc24a3c329128d277e32786472239266637b86e4928f1bdc37348818cda17842bd922e90ff033c05e487d9eda401a43dc66b24124e3a3f7c4c30f57199c35b458f8f56163a2c4c17319f514461d2839089bf19ec35c43559eea27dc27d93eb140221fc43d83550cce282450985e709be277c2888a150cd63d9c4f584a70fde4c2c4a3819b1ed20c6497f87fd0ff64bf4828874f0f7616dc2fe9005042a1a4c109858901920b8ca0147efa7d628041aa866714263dd44fb84fb1ece27ac2538511142a19ac26f89df14120d9490093e88a233dd44fb84fb06aa137c4ef90a927d628043338a13141214444f584a70cde21f43f387ef0e0a1c1c7b48947261602bc23093290a4521f691393631421137e9f58a010cce284c27890a10ffe1c1c9c343559eea27dc27d843510fa) (ReplayFast.packedGroup 6 0x1ff42f68547155a194c330854113021d7416a81b11396180c0f687cb076e13ec544475d864a283c18b8bdb0d1a2f0a2bcc5251566243415885710af20b8a292c2b10ae20b8c2a385770a4a1d7455c85798ca6198414582810af23f1453892748ebb0ac4292857505c6194c33085470a960a2c1408289033e3f148d582d5064a460c50d4579a2a604a494a83af203d1496158857105c617242e0863d0dfe1d74251852509d243cc3ff87070af215d428e88fa8af3151c28e8aa08aef246c2ba892c8a4b197c3258525007a00e4235452589464a5492b85750af215dc495892f11f649f48798bcd17721ffc38391390a49495e2a38aa125f2426c879475d85c615c42e085c90c7a1bfc94a85490eba00f41d4837507c20f9492b857524fe4be62a392972829495e2a38ab9125624bc47d85790aee495c93ec4ed252e2a4a92bcbcd15b2303c5dc812101923e723aec65f0c9611a423190610eb9486e3468f9ca0c3174c2e0854b25f2068a3aec5c10ba6089c2a3906085631d74158921b0b82174c2a3854b05ce06841139061a3560c6483051ab931a15d44c346a5807a1a92854c4e9252e1c62158c57105c6192c4e882b08d4b15241d486a505dd0ac63ae8547155a2acc33685c105be197c2e9854b0c960b9c17481a12236089c5078981062a0a4c7b48b81175e1fec106875b0f762b3c1588693235603ec25184688ebb0b7c171854704d2486c1a3828921521d744c0831917c91d7692b857506aa1d744c35257931a286c3aec3190eb9486e2b882e30c962742724ce49061d454e32986610a8e152c16b82492325447e93e8b5c8aa305540a4908c85c715442e985c10a8e178417182df05d649742cf915322362f8c18a831906aa286c4a685fb0cda089c134921a85c70b8c88f925717a22c841548be2a4af154488f85d30a96192c8a99409107e495c94481a1034601cc7ed92b0a4af0b8c58a520385261e740f7816d05f945462769297151144e608e80cb1f39447e90186610ca644e416a832b0a8e167c32586b70766503c9eb92570b92174432f8549223e4544980810b256e007c05e842b21ee145c20552038a8e167c171865f0a92192c355846922e64852538c34105a90b8e2a8864b24060b8c41f92fa85c7480c01c929501fe3edc53885512822454ca068ab317a214640c4850105c62dd4a0c9416a82300e494a80ff1f6e192c7cf845308ae12dc94b89c314d62a2484e8a42a40729c494a85510bc2194c33085470b3e506c355941d05aa1f3418d832b282129c694a85510bc2194c330854714e215c42cf941b0d56480ca0e82d50656504c30f541da7ae00e407f8fb70202197c32581db1f8a3fcc231815102b602ec846541ba81e151c2cf915125a5447e37e87ee94e300e494a80ff1f6e29c45e8911f281a14640c4850116ea0474a0c94172715506603f83cb01522b740638f979f2e027aa0bc54924d2197c325853908c5447e01c929501fe3edc3258f9f223e114c22b92971836270c38cd41709da1c62a0bca8109e228ca4e1c5d10b82270aa0acaa109da2a32538c039252a03fc7db85510ba217042a39153281215cc2298457096e4a5c5388a8d213a270c52452978a96152494b54138bfe17ec4e753cba796153aa08c9cb2422283aa07c6530cc20b5c8c9832b27c55036380938aa813154432585711f3e454a901c7d30e0a1f543be865f0c9643cc2a784e924050abe1498315055d501e5c88bbf041a2b7a5e9cb9117a60aac59153e383b63f129ebc54726ab01d403985a2a63303ac01552fba716454e2a39152a52f49547fd5153a2a6160c2b98ab8a2a7151c98c8ab2a23f194c32584c30d7141960cd898a8ebb0a4c0f7819b1e761d741574f8f971615345fb49238756119a3dec00525f515465588547156e174c2e0854b1f1e446c50c85510f7a248c17390650342447a491cab11246249c2a38ab7062a2f0c5b28baf17c6074c08e80cb0aea15dc7ce47bd8aa22ac42a38ab70ca6192c94b87bd06720d048a952978ba6446c50c8ab10a9609f413c819f2306262a3dec5d3223628645588547156e194c330854b0f7a262c832925ba4b60b52832c2df05d613442ba8313052641923dec5510ba6446c50c8ab10a8e2adc329866105063f1416a82eb09a20c542ba8be28aa3174c88d8a191f1e194c33085470b3e0bac3de855105aa0d340ed82791f8915462a3859f1f1e0bac94b86fd154a2ac42e9911b14321ef42b885c10682089c0cc85510efa1fec8508fdb14994a5e2a3859f0ca6192c1ab86b70766419a940cb87181215345f9522181de4a5a8a9c6b509a215d461451398ca6151c325859f03b61adc1d985a29f1f05f489c85d3223628647c787bd24e24a4c0aa8b148f7b15c4558854b1316438c2f58b1505260c4c07d87bc9f1f05f489c915309a2174c88d8a191562194c330864b0d6a0d0c1a582d51f1e262c9259183862e41827c7c5d30b82152c1138f8f0341454e2e9911b14322ac42a38ab70d1615d42cf831517c544e65588547156e174c2e082eb0b3e134492e8575171e2dd40cd8345223f089c4c54ba5a5022e92887c2a905563992854c5d3223542661d88aa6a0470ebc8115073a3061fea27fc43309fd3f0e3d98ffc955313545544a8f885e43d22cec5ed0af648ac84f459b8b36167403e405f951e21d402f80490096)))) (q (q (q (ReplayFast.packedGroup 6 0x8f45af863917662c4419d8baa962315241d683750ba6152c0e28b67176e115c58882ab27da438c5be4b67872e4b0a5afc3ad0ca6151c32585a30b3e430c83381e117662eac5be82ab1622115c1a186b6835b151c2a483a916960dd456283cb005e0204060809f0e361c5c39180b5046206b49f18b5f046e2d843a5c63920cd06b6397804116ea0e640d68b6d08ae2c2c1608b290e962d8c08c81d30e1d1d2e15f8b5f047a0aec5b341ad87321d2c02092d116c649745ae81cd25aa2ca415d82bf16ce06b45af4bd7981e11c459d4bc7862e1b3a491c65f0a92192c491837496d303fc2a84b4b8a920ea479c4b198bce4f2a57ac12522c52b4e02580ef25e91606355859e8a5314a45698580874b0e942424ad38a722ff2294d41b0b0214a45fc4581a5c22c642a38bf923262bd45fa8bf709222fcc023839717f605440ab815b16962f5c5b48ad3023e00bc0638581251a1c6c3878bfd26022f1c92e82bf1f02417a5fdcaf528352fde57a941c9737194c32f8b358096013c24e4af5a3262fe42418b35282a2bd40268b9b00ca019c8c98bf909062cd4a0b8bf724da2fcc9708b190ba2197c2a3814909ca508425b8557154e2fea57acbf925c22c6407f8af516d20fe42a85273a786254a57ad19317f2120c57a8b34953b2a7447c519397f24b8458c86530cc24b4c59a927305ba464ca0c927f0a2d464ea0f927325c22c64969812f2326019c17584caa843235c27688f0a4e74b8458c92d3166a2fe40269419283e04bc939541fa5c22c64969941d966a505ca0dc65f0c96118aa0bd2e1282e2c62a0cd2e1163200e494b941782ae505657a8b68a4e74b4c32985c90a2e49cc15c86e70d5e5042939c6530cc2192c16b92730dc201ec0ed86b5099544d60249134a82718ec8e05411825e503e1d784ca95eb4b8458c816902de2d2c5c28af4953b151c54e540d81d63eda92fc0eb25492ed631b859e970b012492f4a7f8a8e152453f4581840e08441078b850b022ed2294c52917f94bd62a58549006e4bd2a04c1d704963f1298cc08301920272970d2e1178e0aa45eb53018a8e06fc0e981cf17f62ed431c83b10b454bee12790c8a5f3056423552e1a4ba2f5c1568b84a133038c087810483cf079c3589098a4ff1b845fe527d808a071c3864007800e027283cc0c301962bba2a8c0390aa1243e2e485c1121e41e49f1863ca0f341e42e0903303b6426283cc2810df641e293ac5750ae61342935d26b02d205ac57251e58b8203748f2526b965205d4574525f8072152c2a4808f01da00aa92bc5e10bce2ac2830c15308d52fc65d3906117e146ae5b88b1d15b6473459e5139a2722daa8c1c399072e304a8a8c54924d544e65af855716e9302e6058c288ecb179c3b290f298172e9c2ab8c0aa23b30a45fe854d172142a688f8b74a0cb41945584e498ba619847245061846a2efa82ac75104292f6e1d98bda9f4f079c84c4bdb83ca2a9a2c0c54b25c90b8e5b0820b16c90ac62c082b103ce0bac84c42b18b020ac41718bdb17c50b8e2c082b105c6174c3308be324ba41540a7830f1f4e411618c90449f4f174c2e08fa6a0ab0ac42c0925d171e2f8c2e985c115ba08b4108911b20892f6e92e91789787151c0f392e09763418c4194b278456067a573d11d0d212ab65938ae702de2d1a538c1db037929ae802877d0ff63da2485c3b3154d23ee03a8073154d1606171890b0b02194c330890f067e0b522c0c90b0b024a5432985d30cc223ec16b911b14d617042e98227129a26044198b15062a179c075815517022f0c5d793691f6e2b3c0e5807f243d23ee48585810ba6170418d832b064a089c47d8a6b962a0c640aa89d197022ebc1068ace925f2ee45c5820d15b124ae0e581cf16f9243e2a3854b05160a040de490b8b024a5415882e30ca6197c2e986610c96446c487915305160a24140828d1f8a0b5418d890b130220cc49d894d0bce2c540f88315024628e45f1901f09d23fcc1d984629217198432982e3121e0a041458fc505aa0c6c2e9911b0b02242a487c5d3223616042e08227069a0c6c19588fb12173da418c87f517023ddc0cd879d141d23ee4c0893b129a1d762f392108b034a5415886530cc2152c2a4803b03463e6493882d917a24a4c5f182a9014e4c64590457f8ca6192c35c86370d6d15e631c83568a83073c065827685630b8c325857113a20ac2292c1b103d112162a38549090a0e42158c2b105c6194c33085250a8215e41d7841b204a497c0948bb08af30b8c20b85410ae2170417185c90af218f42928ab305621bfc54d857f094e29ac24d8107083640922bfc2e30ae217042e4863d0dfe243494a8bb70afe409421290a911f515fe2a38aad0b0215fc487890b05c6186c3298661021a24ac5b680cb24f242dc3ae82311f8a0b52495c6530cc20d0c09282d691f7037447d8b6c8a8315e429282b10a8123ee17186ff1536151c55685810afe243c485861b02fe49e484d8f4a8a830b8c2b885c10b9218f437f8a9b00ee01ec55985d30a82128c26588fb09d241543d787051e96427c4c093ed148523ee54d841114863d9c2408a888a830b8c2b885c10b9218f437f8a9b00f6243494a85490a820dd41f0915124fd150617185710b82172431e865f0c96118c23488fb0a0a150247dc5d30b824184113454185c61bfc54d8a432142) (ReplayFast.packedGroup 6 0x2e245cf917f0e36062c0d541ad8a5200f45a5865f0c960ea423380ff121e02cc2a4854b009600ac03f8375079602d40d68b8516022be457d8abd25a60e7c28d809f08de1c5c25641ad8a5200f4025865f0c96119c5a58653211a02de1fa92d307f2125a059c5290752197c325846701fe15242a5803d121e012c0158375079604045a580b50166030c846929303464b4c23780b7035a016458783f308261044207807d0afa0aec16581e9068230922bec54b2526068c05a817d0a5200f4978857d03b2075c1a6457d8ca617242e9866105aa099c84181e30e02501c5d38bf118522e442be8936835b079c06180411592158438d870f023e154415d817317d502de02585c9037e417c0d6807d0596037c05b4ac983ce2b7456b8ad9158e047c28d8b16921f14a41d4865f0c96119c07f81010a920dd45a585d30a96243c564918f03452b2605a80c30a8e14a424d8f53161e2b4493d8b4b03ce2b2456e8ad715b22b0456a8ac70a3611c458bc1cd1f352b262948b4b03ce02d4061854907520dd41e5803d0b92152c2b0871b0e1e06fc82f81ad009a00ac03e80df016e05bc49582b9165d243e2a3852909363d4c32f864b08ce03fc0808b4b016a152c5648b85121e2b3694981a2959302d42948b4b0cbe192c233854709363d4c5878ac9007a2b34487907f21192b3605a80c7005e151c29483a909363d4c93d854906ea0f2c5a5803d0a960124069802b00fa01fc0df8acc95932af45608b8515912c4606580c715952b365688acc961f460c5ff839f18112b4608f811116712b363869037013e2b04564c1691585243e0f3927b16022be457d8aeb157a2b9457b839f023e146c0e680c70f6b11c47cd479f808e01145ce472997ae3002376c54b0341154608f811d1795079e019802f158d06b60df8fc520bd02d629485510e521e7c05a81ad0692079c32586530d720ea41a181890ca617242a4837507f21bb4292c4110e01079e0678049007a174c2a58457075604cc491807d06960d247ed81a303ce149405e423d96820e6459b41e7810e023c0b241ada2a214a205ac79f0e52154405a8529035a2b8c1a48af305522bc20d6c157007a05240f38155075214f45b481ad04791e7e39485510f6a1e7c5b4863724c91e7e29480b50aa21ed43cf83ad0a920dd432f864b22e51e7e3cf8af108ae2b8c1548af28f6b154429483ad0f3e194c32f86610a8e192c8a8863707ea168c2cf83f903b61aac24b846725a60b623cfc6ad17851ca605a872915d11e6e1568b648e530fe45b84551816a154238bc71d0f35154658183f9184908f62a38049009a2bdc5808afb15da155ca1041e789f63fea0d4c5ff0bbe1ed207dc1c3041e08dc90f40b581f602d45b583f316e102d62948549075245445a58375079606a456a80c10102158438b8723016a02cc32f864b03ce2cdc0258b691636119c2a88be906762f241548bd883cf158438d872f02ea0b045a68149163506a62a483a906ea2d2c8a880b3007a151c7a983f3081e10440d481ad809e194c32f86610cb2192c84680ff08ce121484841a98ca6197c325814908ce12dc3cf8701184903ee29481ad03ce197c2a4864b075245441ba83cb0352158438b8723232a03ec11e84670aa21ca4487833f06862efa487cbb3162e2f1494482ab1705154632985c906360c8c15886e70de24bc4966423d81f606a42a483a906ea0f2c2b087170e46465432985c9047a0c6c191817905621b9c0a4834b169108f607d823d0aa21ca61a2833b176515465d5833f178908f622b9183035215241d483750796158438b8723232a08c481b871b018200bc020803d0a9608f47408fc50342417c3868b6702262ce211ec041016601940df870d16ce044c59c80eb0aa103ee0d4854907520dd41e585610e2e1c8c8ca82310e3640dc060802f008202cc2a3854b047208dc07d8ba5037a07640ea81bf17a22e3c5b382ab1826115c59040fb969645441bb865f0a8e152c325839903a21c3411e80fb0e4e046423381650e522cb498e8b2e8e5317242e892b9081508f65a5803d0e52243c025908d01d608f2487cb4b007a243c22b80ff211a01345cf811516591ca63948149121f151c2a58b0f160e06f40ec811316251ca60a4823d961e0b2c58b41a987522d2c020803d15ba0e6411e8acb018a07440d487291d02243c0a48abe921f0b9c56782a915991ca65a58ac102922afc393c10f27bd06a61d48b4b007a2b0c0d48175158106a6561808503a203141cc80dd008202cc0258e81024a423407080eb157e1c4408c8acd1f12077c5648ac7046e062c05a81a90e9a1ca2392c179067e2b4211ecb4b06962b7a0f3c3ad03ce03040628b4b0e962b2a0f3c549075a0dd41e5865f0ba617042a5864b047a1c6c393856122a22d2c3a58acb04ea02d404281e684eb08c411b93e3159108f632f85d30b82152c3258b11047a020404291511696079e561814908ce08ac0f390e3162908f6588823d0a920eb41ba83cb008202d439487250eb240dc04f8b4b15962d7c31b861b04ea243c0e18ac896bf0eb42a385a3218606fc0f08acd158e00cc1558b67157e115c56b4b11875a1d2a11ec23127c60eb45a5874b047a00bc564823715951d2e2a3874a847b08f411893e300822e5411c8b9906762e5c0e78b67173e115c58782ab24e22dea11ec041046e)) (q (ReplayFast.packedGroup 6 0x55420a814f168e49ac0aa823d0cc2053c2e9830f16ca151ca0483f52272121618a8354882b0234127805302aa2d840628ae906f703fc05a424f811a015c1b2865f0c96418404680530cbe19842a580f9016a093c5858ae9018a2d848bd879b16b90db602b83650cbe192c235424f8cbe023402b83650c964be20cec05706ca197c3258468816b00dc2a58549226902360ce80b5019203040468aee833b06741a29152833b02d4060805315d20fe40298b7082bf015c1b2941a816b02d456a8053158a015c1b2865f0c96057c0ab846324da2b6a0afc65f00ae0d9432580b515aa2b6c9368468817f4a2458a40b595b602d41fc8abc816b02d455f805706b22b0402a80c5159608f456e80bf0a9a4a2456340bf80ae0dac3b88735058102d60298ac5016a2af40628acb02921c94561405380a6031c0618abd016b0fe456d405380ae030c0af824f15ee0d6405a823d1602152c8bd8aeb0a9a00dc02a80bf00a6012c0ce83af025201f41b581d70eea2bb43bf837a833b00dc0af854b016a45ec0618aeb049e014c0258af700ae08f45808055017e0d9432f864b033a0db457681d700fa048c8e28ae286db015c1ac854d0d4e0dea0cec03702be152c05a917b01862bac127805315a62bdc02b823d1602174c3308547082a105c1b682bf15da2bcc187837b0aae1e041aa8747062606721b6c0c302be2be402b80b5047a2c041b286530cbe192c35c8a9d238a146c571815b15f5014e0618af700ae02d411e8b010a9a194c32f8ae500a60ebc20a8af9093a11c40c08a5c80a7030c572805706b202d411e8b010a9a01540298af908e21dda029c0c300ae02d402980bf06da2bb41bd85570f0e1d348cb436d809a40848a9424f8186057c1f98afc82bf057c325815300ae0d9402492590cbe11aa0afc08707f202d405f815f16a508f61d8874a82bf05b405e824f17d902d60659079011b0fe45dd40578a5202d40af805716962c4202bc0b50a52015c22b844f0e3e248c3ac815f0796152c11e808d037e1214487849b0f6a1c6c39782c115ae06842c0905f06da0afc5a0449b837e07440e68550890b015c0af8acb03a2126a11ec71f0eb214a402b844f08ae248c1e580b5047a243c56d926d15a908f605a87bd02de14a402b83ab047a30142428b3c847b49b459b92b91699023605a852900ae115c227871f011a248c3ac811700620f2c02383770e1a0e6424d890f0f6a1c6c39782c115ae16045ab8c23257208f256bcc2516864ae45ac47b5816a14a402b844f08ae248c1e5849b02be152c2b0914b040e1ed42c090e3280d16062a3858095a3151c5da449b8a8e2b7c2c08adc811b14a402b8759016a1cb4046844f08ae248c1e5849b05822d2c02b8ac315824ae456d45818c6e160224dd0370e5a126a564c0cb03051ef602b87bd15ee49b457e47bd87ea0fe460247b596020fe4611415f8a52015c1d584570e3e1d2c05a817d007a1ed402483f528124a2482f815f07f248846118c05073246aa3dac7bd0f6a057a487c0c7011a45c4979415f8a52015c22784570e3e057c05a47bd8eb214a402b844f08ae248c2e8871f07960eac2e48afd15b6158438d840b0e5e12141608b3c8f6b1d64294805707561c7c3a580df016a00f493692b90f6a2af45808af715ca0e648e681d3038e2bc496d8aec8f6b1d6405a80c3022e00c429480570756113c22b89230e3e1d2c1e585470a9605bc0b98ac1047a2d045998561049240dc93e8b2c8eb314a402b8457016a2c741fc8ae302de05ac58392b916111c7e5a585288e2f0e647f846a5849e02f22bec54b250645ec82f45518ba617042a58b2716f9150606892fa89371ef404f40578a52454402b427581ca1c420ecc54703b22a9a0f3c1d10392073c5c7925d17a107662bf85a2835b17242e985470a9607640de8f890572037c87041ab88e212b205bc04b2819015e2948b4b00ae197c294864b08ce0eb405a874b016e06ac5db8bb9023e146c9388529075a17042a483750e962df42e982290a8e06b48618541084223b40cd8826835b14a41d6854906ea1d2c05a8b1101fe0f2c01e854b252a00ac03f8f96835702dc05a80570a520eb42a483750e962c4432f92710c96119c07f83cb020200f42a581ad0356012c015807f013e1c6c38f90370ec21d6439f85410aa249c40f38275093618dc1068b908a830eb42a390c30d4a2f0a24dd1cb04eb151c2cf868b02fa060c172927683cf151c5c4820d04ea2f2c2a082e50c361a2c2cf41ab8a5200f402b83ad0a920dd432f864b08ce040493881ad016e02d43a58b1103ce0f2c2a3849b15a23d4c0d58b3917120834051871f0eb209d45e5854104e6186c0b7816904624f5c57c90c9169d09d62a38f81182906b63a58547037e24ac0e481c30b462dfc9ad8b7a835749ec0d6820d17162cac5c3851b035506b693d87f301460e5c81b8c010e7e146c0c140b7816a015c56b8ad90a3602da0d5c3970f6902de29483ad0e962b2c9388ac7039202d408f8b1103ce02dc55e8275159e082c0c191a304e502de05a811f0a520eb43a58b1107ea2b5402380b3872e40fa02bc0b50a52194c32f864b1696119c48780b300ae031c05b8abc80af14a401e8b4b0cbe192c1d4846701fe243c05985490a96012c015807f06ea0f2c05a81ad00ae047c2a88af915ae497415f83f5013e) (ReplayFast.packedGroup 6 0xf401c929d0cfa0ac437c92311ffa22ec339938d1ed21b4c48987fd0ffe1044828870712062284802909d0ae215dc27a843520ae23ba37cc29105623e848da8571246229ac2f4c907271a22e22bbc291056217f430088d91f42235227ac66709861be435942f1806e00f41de84fd25350a4617885010f6a17a427a8f690fea3ddc3fe905105e21d1c1488f6110d623443ce937b157d13d627a864f21d90a4615885e905224fd43fe905109de2a3c3da82f11172245480244f58aee0bc43da85e905221d647b4857705e213d43da87fd20a240144684759856219ac01c803d27ea1fec3dd87590d1d15de17887d909ea0a442f48915083215da48ac2b109de2a3c45c8583083222fa3ecc039007a10cc25984688f6b1ed420c82f089eb00e401e843509ea11aa3dac7d90f6a23263a688288fb31d3441747b585e200e401e82b10bd23db43acc4a30a0211922f4c2f10a020a44178874711863d8484e88dc8a4b0edc27790d285230bc4148840f11510a461788291081e2272148c2f1081e150c158866b0a4a128c25982910fca1fd491388a520c63da440d429191220ac47a687851ec222542178fef0dae3ff438a81030636228414891668a4b00e401e846509d213d444a8a8f0bce1b1c44887fd08661f0c23490ef0a16191c45087d9092d0bc601c803d00da01bc17885250bd21d642b885a90b4a418c40d87b508ca13a456a47b580d601bc7eb84ca8eb30bc42f485250f6a0ac433591b5114215d448a45e98eb217a42b885250f6a15d4496806b007200f403784651192132c86688d4925b1ed429285e90aea15c43ac91b509f62352466c043215d17a63ac82b10f6a19ac29285e9125a418c4668ffd0dae0c6c55f8435119213a4561882d15ab066c3cc4ac380d600e4009803d00de3f5c26584690c9e042c8b34abf86360ac446a87e1064221aa496c06d00de0ac43da866b0a4a1b442d491b523ce24567fe88cd807200f440488070f761c1434790f30946218e27484648eb301ac03785250f6a1d6443184cb09460ac433588cd0d1e1f947a689151fae23ba48acffd056123362b88575219a23ba431c2b1007200f423284e9213e2a3c3fa88b51e9a3f5c7fe88ee8fc33f8c14a8fd703761a1c23645e98bd23d923acc2b10f6a19ac368806d00de42747f287e11ffa218c46690630b521d62466c82d1fae207a431c52505623dec09c8fe509d642741db88631fc6233418b876e919b0ac47fe8fd706a9218e15887b50cd63d648008fe310c51ed629282f1056223e445484f121e61fd47a688cd11ba42747fe88c31fae2452292c90911d61ed4178806d00de227429285a521421fec3dd8ff91fae22e248dc7d11e9a4e3a3dac5710a4b23ac178889d21421fd47a682b11ffa46d448142f185621b4429282b105e2156c2b8891b11d6160c3da88f292370ac427c82f08f6b17c481944f98ab615c4368841109f215dc2768a8f0f6a22e448390cd0af6240a3dac5710b0615d43acc8bf219a479a2bbc8d90b06234227cc4f91191156e2b8806b007200f403788f91212104493a8915219a230c265923f08ca13e446e42f1882201b403785a900d600e401e82f111f214142328f3f099613b47b388dc85e300ec036806f0b5239f401c8d61056219ac178891b120d0bc601d8e7d00723584158866b0bc20ab41558ae6856300e401d806d00de0bc43da892d056224943ac855b115a24342d48577081e1c046b08e7d12370ab4155907320e918360358039007a01bc56a457785e21ed4496866d236a246a2adc2f1056224943da892d0eb201b4037857711ca0edc27793f50ff61fd43dd8fd90c1a16a48da891b0bf60cac2ad475980d601a4036806f0b064092306c2f10f6a24b401c803d099e10b431f87588aef0ac41e5806900de3d8421542b185e218342bb82b1115a2afc27788e485630ac4561842111ca13b447e4ad588ca4814235457785e21ed44868bb11e961ff482890050ae246d42bb4ac389f21f8c7c24abf9ec21ed4466c4fb119301ac01c803d00de4f0423248718a861f7a3dac7710cfa1ed4178803d00724a7447e801300d6042c47284ed0e9a21c44194887841e393a438c2f1007a00e494e88c9085e0cac17582d305ae06ec7b48291123619d43c847818bc21b3219ac4cb08d10bc619a887b007200f4232806b00de3df41788870866b00e401b8013002200f427d85010f0205740a383352166193c331846900d601bc7be8871a7a2132a3c0c4fb0a0214143a6814d1fc61e044388825062e23323c0c4e909f614147be874d029a3f8c44387810ffe1c1c3fa8f771fb205f428f84a7157e2b0c18a85ba95874f444314abfa7a222c22ddd0010b764ca2443c88710622374454813b0bde0c5c85e48cd919a21c444c813b153b17b485e4a5d82ea35f2491cdf7055a3842487c66308d521ee01c803d0f7b191c32a846a8f6b00f401c866720991e6e6e38caf1aed1e068508f4b10351dde0c481668ee314048344759a1ce11a23a6c27926651d2e2808747807200f425984648e6b17847e6442986420a4c18a84288e4b1a2495a471f808232641fa8db287430e847f54273846e09ca353c1d7067e0b4a2a8c44908b21992294c6830dc910562c185fd0bce19ac20a8fe88863202c1539240882b202c97e887b20a24892127c68d08610236029808d049e))) (q (q (ReplayFast.packedGroup 6 0x56016829110b209a413593331065004e01680110026103c456401380221e0c0168215124a178414888590bfe01a401b803d00da0a3c419831903da3da45d68ead18be18843fe40118522004401d824310a90046008801504d20a44035801300760ca499992f1102a042c41e8f690cde1fec3dd8683052a266416b884705be44ca01dc03b00220054134826b26660ca4978881f0d06381c410909d2236206c28287e2807317849b440118c2a00e401b801300221a0c196899925e21b9c7038335028e0d240ae403b8472085412184d100d600e401d806f0d060cb499b92f111e6132c45f84a71a9a39ac1568ee88473090c10a829110a2005430a806b00d20044037831b04724bc405e831d11061a0c2d089470f0611dc265882f04820c6466e42438c2a0cb427a4015865a0052120c039007a218a00ad2f10c2a1a0c2d093370dce0cd427a8349068e0054999806b00de132c1488855108e20f440a84a706323ac200ac01300d6042c10a8767052200e401b801500da0a5488d82dd03d6069c0de816709d211dc9c985ff0ffa1d4c12184f90bc2090227cc17302f635c219ac6830dce004c035810b05ae193c33186f100d600e401e806f066913d633b923285e319dc37786e4847f1a0c19986488477179c9b44215a6c600dc01d87d7005a20cc18c823b064a24340cd8e5f006e00ec3eb802d1066066c148885903da0c64034801105e202f44568cbb047e085211dc03700761f5c016883311160a4c016829110b207b418c85ef006e00ec01e890d0336398462a82f1115a08541e986cf273e1ff411d84f485e300b401d84210a0a0bc447e8e6509da23921e8ce5318ce084475c431f806e00ec0fb9248805b00b41488039007a0c7c27c87f51e9a0f4441c938d11224a743b588a887a314141e844f9863e0f4427490f30a0a227218fc06900de0c7c016861b09f10f4618f802d0c3601a403783d109f30f2c21543d1863e00e401e83d1113213e4333929d08d6224421a923f112913e61e8802d1152105444e43d180de00b430d831f007a00e423284a30da201ac03683d10cce1c0426585a908de13e47a08f2307e64abc79844f9863e00b4035806900da01bc2ad84f91eda40a21e8c03d063e00b42f080390c1a11ac94e84350a4a4f1c2b883d08a4b00b430d87d30fa21c147a6938d0bd222d49f388b087a300f401c846b086a0c7c306929d00d200b430d829100da00dc1dc83ed0bea0a3c2df803b10f61194035801307a214942c285730b0e16f42b383f307ea31647278d27197e0324020872702163622292c0690c360a44036828f007623ac468884b105213b41358e4c87a301a4016861b052201b4147803707a2149447588d1109620a4276826b18c514960168037007a15cc2a685bd18ea0fcc2b343d1805a00e401e83d10ae615342de856707e614946a945bd91de22ec91f88d48a4b00f479086af05563b5a1e8c02d0bfa23ac45c88d1105219cc108904a863f103c01c803d0a021194251831f20d200b44548f6d11390c7e18f802d007200dc9c984e90eed0c7e3b883d11ec20c7a1e8c7710a0200b42fe8525007200f423287470946230c7b688b8863f1fd47a6802d271e2372016c02d05222144302831f07a223cc85087f51e9a16f480688be8b7b0a444288039007a4a743b584d087a300b41e8874b117d0f46148802d10a2181418f85251ec2236210ac3190bda150c0cd82151ec60f447a587fd0e9e1f3c3e543d1879a0f4c82a85bc842b0c642f687b70f7e1df43e387510ff608541e88f4a805b17c418f8291007200f401687d9102a212c18c8f690ffa414480285711022210485a883d253a433442a937b1099204601c803709f605140b247d98be20c7c3ec8811100e1c149fa90a1102d20463028811201a207a40bc8211ec22092408c039007a4a743b588308fb300e401e87d91ed21fd47a686410cd619cc484929d11711f6618c81ed0c0a0c7c83a89770ffa41443ec83cf1ec51f6683a87fd0e9e0c7c0f685ed03360852016c31f0bda00b440188170fb221da401c31520dd1f662a186050bda07b47b487fd20a21d3c3e5831903363d8c3e7c3cf042900b618f85ed052200b44088815109620dc3e783191ed2066c0f782930ffa1fec828874f0eb61eec7b19005042640b415782b306ce074c08c94031f391f3e1488039007a19ac3398855253a20f22f8c03700761f5a1dac67324790c7e1488037007617c41da84111072206c3ec831f0f9d1f6644e85e7052220e401b803b24221f3e3e7885c876b17c4452882f120e179c2a183b48f6b0c5c40145f18be20a443da88511ed213443fa866b1e9a19023dacf690fea3d341488411115220e43b5c66b0c8117c61488039007a17c44288f69253a18143fa88bf1e9a40322f8c291002a01b437d906d0be220e43338fff244621740de87cc8eb30c7c8ae43b5852221443028037007a1e0c2fa888303e20c7c8ae831514721dac27487cb076a0fb23a6cfe90df33eac9c94621879e1f2a2dbcf771e9a0c842db457790161f149e344f58e9e3cea158c5fd0c410a4614884f511910a4627a8291007a00e494e85e7056241d48b4874d062a205a158c2b10ffa1fd43e28f4d1ffa15dc37c85fd271a27dc40f831b03e6402237cc2911f424db44174577856220b445d9063271a244a27ac2910cce) (ReplayFast.packedGroup 6 0x41f2225c29f09f610cc21685050a02289c52d8a65214a1e943ff93f4854b0a4c18a87910d9d0a8614f84330a0a140427d82a1144e296c9ff8a6485430a7c282850109f619bc15088f915264ffc52742a1853e141428084fb054228ec84e8a8085430a7c222864d0a0a13ec27491410df60a845198a910bda42847cf87fd0ae22a2482887890f8a1e6480293410c4a06644b7809b04d20892150d3ff149a3e7c2f093930ae21ff43fa87c51fb2400c2da861e853f242423a84fb0866198c216850509d20a7c4838903146217b4850913b0ff61fd418d8f4d0da616cc30287df13760a4c85989fa853f242427d8433085a141414f82a10ce6294c9ff8a20854313a491d82a1054628ac85087fb0fea3d347fe86d30b6618143ef82930d5a2a142c891b513690a8e37c938c854348ec529429f89d243cc14f87fd0f8a179c222864d0f090a7e274890921e61fd47ec84fb088a10cc2258655085a1414280829f0ce623cc52b90a514450a7e27490f30fea3d3491d911505260a7c7fe86d30bf2181435685691f32145c15182a1054a3522151cd270546399a356c9b722d20d5214fc4e9222a43cc3fe90510ff6179c2b88799121a0a9414f8d4b0d5a34da484c4fb0866198c21685050a022422486d0cb10e1242627489090ce64e1c514909f0fea3d347bb86411366243487689f2921b19cc18a83212765242650f8a510bda0edc36387f51fb2133a483c67314b2240e875923f27fe289247ed349123123ce37d91408f0b4f1c2b88f9e88eb13ec2198663085a141428088f311fa19ac331842d0a0a140427d84e9120611d432089b30f0a42cc18d86d688eb19ac23a4903900e1c14879909f14551e16335842d09d21e1423ac4750da61fd48a147858cd6141428084fb09d227cc514909f0ff61b5c3dd850109f619ac331842d06364c4453d8293227911d63c2866b094e11d487486d702e2147a47ec66b14a2287485087fb0fea1eec7a68f7711fa279c3ac8293062a4ecc4d5913d06364c4452a48fd8c8245a44d548f389d210b487a48efa75e119a475c6010bfa27320d5c115072e06aa24ac51b023e125217bc31505ed10ee21d850f106d2396978810a91bb236436b86d90f4a458246cc80d0ffe13b48ac48d5a00a282a468c64305f123264cd8fd713d9230e3418998917f1bc484248a583aa4d0a045c08b016116560d9859520b11fa61d8842a8f2f1a1c30893491f920e3c86681b903b620dc32d843f078a102c1d880d300fa1fa48438796906f43347e481db03720e3c34386112692125c9d38109025220dc452840a917718542d048b9a45222d642c911a8b37061c0c2859a916319dc35b429d853a20da456c0d7051d1fbe37e82eb0cfa1fba454c6b106ad06b606481c320864c62008c011035902de00880b6914b004481148a18022392244ec011252d166e008859a845f0044117489980222aa244ac0112729135600884d49123004498644e78022139a445c011211d220e008931e90fb004499244238022108a221c0110885109e008842690f70044740487780224082435c0111e91218e008925490bb00447bc4859802243c242ac01122d510fe008843e90a30044856484d8022422a425c0112121211e008908c9083004482e483d80223d1a3f8c0110fe120e6008901e8ff300443fc483780223f3a419c0111f75127e008849e906300447db482f80223e22416c0111f0500ae008802a80fb004403e47d98c0a1f62414c20f20752096107820b185d20861e9874a903f31cc1068e6890371afc916481784ca4ac240aca112799204600883af202d1f8e849817b02e636023f0c04716cd1f66339887c842713ac10947cf8d863fda0ecc3b103b11efe2f78bc68eef0e549814069878a01a2352c0d10d490cc619887e08ee31bdc539476b887a46c23b3c51315751d6e19790128e8f0cbc3a3471f80861c7a3a8c66b24a51d2e01a92c08e8f07cc808472780220ecc0f2903480d703b4091810b02a201aa377d2a3233d16c67208f1702e633fa17bc7051ede0a4c8f985b105ed1b9616e82d501e64c4a324cdbd19f605bc71e46219b7a05d467d460d82d236f22f8c689093917ae34293488bd310cc25b82388b7b013c025867b096e10cc24e4273838642fc13945878c8e193424e458586420c543b4455b823e0474349452582e605c464c447782aa11921b5c2c70cc90cd609392a323410c7e2048dd48627083c98c42ef80220bba17ec01125d90bb61ac839506d50ace01780c10e150abe17691888523451428b4249886619ec827424185a644bc16b42398cce119a10ac3af2825084e8558fd90f5a40520f6c5e503da09ac109406f862607bc149819b0bd61ff43fd87f520a21d3c3ad8f771ec6084c81682af05660bf41ce81cf023209d2036c14d01de2bd4922808f00d745a47b3814680d307fc05d8098807b0894115818f034100ee00880df1ef2408435a403785ae092416c402d8022012c8184015863a4e7a009c5bf0b9e08b2008c215005a00444928013111611fc0168011042a24941488859002a20cc1358013111607c418a87fd0e9e3cec4864015802a09a49994015805a0044009888b042a249401685e1052221642ff8d8f23e5004e0168215002224942f0829110b217fc00a801311fa00dc419831f115a363c8504037805a0a4442c88011219)) (q (ReplayFast.packedGroup 6 0x11a405281350dc22cca4bfccb71afe05ec71540a588d21b6c37080a512fe053c0a9890f05ad25fe23486e1069a11a44bf92910dc2092c169497f88d21b84250c97f094111a60528469029e054c3de832d2209243e327890e96572cac1024439887210d49b5446988d20cf445d4b33875e2cca234cb4908d21bdc378834116cf4bc4a0840f981f220c2234c61b02c2114437b844508d12d26196834c96231ef4882444f829e113a4bec1771b891ee61608b488f371bdc26540a587ca0292250c79b12fa32740bd8d62889f248c3dc40a58dee0292223c16902e237a2052c3ab0de20cb459983ab014a0cb41b280570d7e04d45b3834c84cb045c58840a586ca015c22a8447089e115c37886bf16da018405282650d02058407b84a11b2244c40a344a18d020d9402b881b0dc212841ad84d496db113c22b884c96cf0864110835d0c2a176a001c00316ce00225b5c1d10392073c5a98e5a801300d4387871b07a64b1c00490d096cf1c6c8e74b4f96a62d3a5afd18700552d662a5866496a73e645104b4f8396074c728472384160cc219bc33705a50176019854d073a0172159c72305652d360b8816f186a1b8461b4b4b809a075c03e4b499692360c1568d969247248c15482ab1bf11ee63dc8d15054e344a5a4c2a9055636125a3ccd302e2323259ecccf1bae05d46ca4b398fc633ac716816f1b5d2cde1d683a123a92cce97884ca965b0084595c025028d2c9e67f81791e2d17de10f85f69643046408b810f1ae52c769648146920f012448347238e4646524bfc97d12fe05cc0b88c8496132c2465480c118912c6e6e68cb902ea360258bc16f19992c4608e81111a092c3e02480cd00f92c2e35f810b15da1a0c2af4a7394e6346a54ac57b15292c2606380c318612bf61d984ca95f3333c707816f1b292bde19d911295e34cac2154aefa30241d2518c1131a1909861ab81331461024e0ff809304c12bb635f810b0dba4772575c20f01452ba60208c9295cf08344124ae5818a0324616436186c211aa571c51509952b5e6e1816f1a012b0e0b78dbe957f05bc6854abb82de310a554c111023e3422539cd0d02de320a38bc0470e2d29ae0698970874f0e9c0854001a06e000404e4a5d81b210aa234d1bf24ce0ebc2344a53979e0aa45f04a5182d22d5251cc129099528c60c3807c94571afc3608516944b08747de4a21944228940e881c31d1528965108e7f038e3a9a510c1c503a6073c7424a119d1a070c75449cd85520ab472b49b785b602c24dad1b905d9149e29383e700f1222e14a888a8f9f1a1424e429d864e43b43e7829b053926066568dc502ea35d24bfcd671b8e05bc650497d92fa05e40b68177190d25f63cd816b02d232421b5c47d06d524364bd890d02d232624bdcdcb121a32d240fd0fb01391c0e08c871087a30f44381881e889707c4225497786e200aa4b8c3a90855035e06b93b092cf0c5c4afc5ef0d9115662bd855892ab04c406e82fc8f6b07bc3da406f8ffa41440379004928f10cc25a8468928b0ea48e049378c9e198c23149358236047c0908d14925b007c05e4925811e025413149159d6e4852489d1dd246d24360b58a5c80e301dc03843d98f120f62484cddb1a1e0aac6e7490781a201f2481c51709eb185427a48b58096013416948879ee227da440c04d03b601f2438c5fd0c0a24da0c8c19103451a8e351883d907a082c1088c64907b221c62c482b842220962a6833080eb01d403d828e8fef209465d820d18651f7e92581a504fa097a3e3c43b06a91e466b5816f19490dde191893286630ddc4a2832506610dde1bb898106620c6c3c8897d13ee201c382847e8f230ddc4c0833106361e444bf916f0f8e201a3c8c331063616cc3c847c786620c6c17b479186ee2604198831b1f96456c4bd8fa112691e3e09c878589f619fe1e192e88c4b397c76582ab1a850cc61bb898110560cc43128945052a19fc4b3818921da24d43c2897f0cd619047f2840f12a91e1637e91568cff13dc0a2883d06211896312896706ee50144c046259ec20cc6198894506ee26044b8862509e213b44aa89671f7e04e42c24625866225144b8862506ee26041908f150b6645bc4fb897f0df625f2239c3210276435a198c377130225c423993751faa259c09c87b3066118961bb89810cfe25fc3c2862512891e161bb89810cd613a41908f59227616bc2f6900112aa13f44b3467f89d219fc1bb8981227e1fd47a68331128a0c542db467f8df60bac1bb8981069e0d44140814d126a3f548ad8323128a16ce17b880687930f1c1e4802a88e713b427885b312cd0dde8a483770dee25c21bbc32d0f22452437a86f112fe1e1489f87fb0f761e3c4be84a71ff222042b8897b26a619fc1bb84731c0e259a3c2c4e909da1e1488089668f234bc44af478589da10d44b346d3839e40fa367c5210fee1b32356c14d1c1d1916332846306ca015a312c331100e1c143359169126a0c8c312896728164482312d0a10b6747b44aa4331a2b63ff449a833112f516b62b9900488eb178c312444b8bfe1f1a152c3b709d6134a150c08f04cd01e603c9102853f11d4150829f09f610b428284e9054a28cc4fe85ed062a0a4c36787fb10e22a22152c47508960a8414f842d0a0a13a484e89e5054a0a4c2d685af0c8916462f193d488eb195433188b5064a) (q (ReplayFast.packedGroup 6 0x30c44e54a67996607d4431813f07860a2421a86c107ae4394233901906ca053c3eb81991f3206849378765274234c467e834d0bda0c6c89d8fcd0ce6299a1ebc1f503f2182c37d86470c9e340c96f83650742059c04d86370ace342467e83d72141342658c90f31a0a0f5e3fe878907ad0a161448284890b0a24242828586ae0a1420d841705d201f2682c31506aa15d44f1448589c21214278831513c9291e1f9920e890b32cc0fa886309ba182c0a1813f0df6291c3238d0306ca0e8427886c519fa18dc2b38d051ffa1212682c80b101241443dd8553062a0a9c1aa90c113c5340e1f98aec948f32cc0fa860b051210d4872846720320d940a787d7033249bc7cc81a10ad634c41a6831b09e21b1467e85530f6e3d347fe916f148d33f618a89dc99e30e849f24cad995a3bfa675ce291e1e146c7894ce7a6aa1fa217cc29305f133766548f02995f32bc79e4cd38cce43924b3c70512cd1096212841f00f9063e0c792e4999b146c6d0816f19b533260fa802a89c310d433f84e0997f13543ed4cbba69619f43994cb78cce442a659c6c11fa1022e06c808a995f390428d8f36995b387c28d8efa99533bf428d8e229943353c76982ab1cd9327665a817b1af932463148c90970f015c02e874b170d30161908c04993329f42778a36992f015c1b280af16652ede5db89da99270fe458d4c918c62176a646c0d9136d322e6da8dc30aae36325afcb2d004603bc5af4c8789e213b44d14c8598c625e262fc5ef18bd31d636b88070e0a0bdc9cb4c658c5e2a6a631c5ef0526317e0f7870898b313c4517c4ed145d315662a817102de339a62acdab02e6325a627c60b0815312606580c718c9311e6238e0b0192313a623c0cb018e318a621c057073a0e546044c31863a4bda617c1b9005530b679591eb1d3930560f78834982716dc1aa4c0f9fca3ff2605c5e706613016191899a97ff286418e89d297fb302c4824bfb82da3c5a5fcc5e11f6a1e025facbf517ef2fdc0bb817919352fde653817b1add2fd66758daf02ea37aa5f9c1b305a525ee3bf837c8f2324343c8897a96ab2dcc5aa816b15fd2fc65ad81691689139e9bf84e697c32f845b94bef9aa234440bb8d0c97db4fbc7204beb9e2a36f40bd8cfa95df135416b48158bfa2052372c6630dc92aa666f8e1e921b04e4486462f8bce2bba2fbc62f0bed11ce27684728d4f0b9c35342238d06088a48ac117155122560f08914842b14e410a476b87821daa139c04504e500ee1d7803a8b3b17ec2ce46858d0a22525f4ccfb1c7a05ac6f94be197de05b45aa4a159c0636340b78cc489f3332427c8c8b02e232a217cc32105f1221e50a8e3a85f3221c17c4b538ec20b922eac047008233c22e1c5c30baa0fb2588cb5316212e9e6af82c11b8119fe33f85168b9b17345d34bd79f620ac25e8c11d0222366a5e7c4d526a12f2e67c8e3b02de36ea5e4c1450a2d2f1e105820f188d2f166a38d3d054e34925e1c6a10e010f261e492e8977f00c483b4bb789de27ca5dac0dd25612ece8f886229763177c2f2833096d72dac71d4baf9c822eb66fa81691b812e9e9428a4095872b0c71f4b17839607147224b09962e3832572cae516112e96143828308a12c5e58b8d92963b045c08e8d4094c7298c7114563963a158a56bcad71c852e7e06180c7187125ce4d984ef134925a64b484ed12e52e7608781191b392e3e5c78ec8963b2c7469782a71a392e6618a894309da2502556d26b15592b960658ae4972f17d41154b95822204746ce4b8f9d0e155c75f45bf8b7e4ed2052c0a522912e2644d84ef119d1b8e37185da8c4318846f9492180ce018c2654401880224825c1c16b19d52df61d7842a96372c6c5be8ca702de35ba5bec16b02d2326a5bdcb7b02d605a46454b7b995205d46b8460da41218346f94b6d8b3201f25b5cdf102d236ea5b3c17102e6323a5acc5fb06a92d266bd817b196502c604480b0877f0efc04c4a2d8af628b2599c5c10ba20fb2590c83312ee2bb2133c2c904cd03e6330865f01f12c762b182ad0552391a574c04315d12c465a48b6b1c8e07347534b0b83ca241a40dc3b9221908b62e085d304591cce7cc82d88e4317042e9822a8dbf1c841e991d08b8b171488845cf8b7e4e022e6c5830af628f2132c265164111160c781a2814b1114052834325e10dc616b84d506e2243a228d2cb1639111637892cd0149088e19986de8437088c10d436b862a252a052c0a502520dac35786f7088a120ca07444586d6029435f82b70d060aec2d085cf0b9a17242a8873302c2114422291a08e670adc07787a30866206c228873322364daa0cbc19715db00ac24f836286d70dac370834d06d614b4052848325724b4c0b085050429248e0d0802502150dae19692f1014a0dac07f931a86d70dac052845102524414978865316151e6e4918d131a2a0a9c68b436b86d62c4236ec84106990dae052836b25e2029437883ab02521e6a22ac5e124564f321b5c36500ae115409486bf0dba0dac5764275822e09d2571c1a1234a2d6240bc135075e2b8a052c9890dc214b405286f10c36205c2828b3295d3011c57448178a5a145440b4b219642340c0898d1495872b0c67e4b4f8b0626125a4cb6b169d000e1e9800296672d9c0b34acb80ae08945658baf177a20ac5be44699f320b72052c6f10dee) (ReplayFast.packedGroup 6 0x32ec657812d0c760d1c93387010202199c66e412d8146058c65d80d9195e05841c8808707f6065c1a68485017a04b48c281f304be20bc20b8ae885b7372c0bb8d7c832f32ec0518163072205841f883fb07ea021c06c80bd04ae09545b58caf18220b6c6468c91043633c407f8937032d0e460518cbb0f210d76328865d05ad022e31a828901150a7620b841b1f21035e1a681371081028e06b835d053a32ec657839101464b4c0b38ca9015a4aac1f5841f0e020bac1a6869f1832094444340a3995a0f2c21b814f0146177467540a398f600bc657833d0682311c761820f01463ccc770871b039e1f845e583f51e5110de21b8cad195e12141a38976886f059c6568caf067a31621c8c63102ce4b4c3188cbb053a0d741c88167081a121465784110e0203b4656843702820a6c015849f196d10de675904506ee040442843918c62059c65d8cad053a0d7406b8caf08221c04206841307720d0419e883d060a0c9c18190c90202199c03e844d0b7e118c205843723ee16641c8444d98ee304420883e3089a3e2c34a8969041e2c224b4c969066213b44b58573158520f659681a3107a2e6220fd247083e0f5a608cc110a362dca654c0ef064a4daa318c29d029e0f94232448588220d341a98ca90e010a761ae8cbb195e02c40b380ed090a34140a088eb01a60fc405e832721660a7414d86630c6200ac51e842a9a0b0d74058816701da035c9f88cbb06ba02c4242816711d74b4c5e5448586ba32ec058816701da32b465780d7278612140a092d318ee083c682829b11d600ac24f80d307e228f405e842b0c620a72682c341064e4d7c5844c7798a2146c63b4cbb81ae145a475cceb11d6327262cc14f12ef3b841548d5a8aef1714206884086bb15dc175835c8bbb36ec0b88e3a86bb0d7406b8701197515de1ae8a6702ce040407680d719761c0433385770b8a217442091f7275917162fa85c51fb60fb40fc81f512ed15de1ae80d719761c043338a6702ce04040768d030b8a173c1a6831b0a2e344c7c692d30bba33c423191f70ae21fa40698d050aee31645e54d138a2e08942e785c527e2102c1d1842b00e6342659681a09a0b1c645e54d038cce251466ec85d23f132ee28b8cae86bb0d74314814f015611941d483d68c530a242f987d7045634c40fa81a086bb0d7414485f3015e4fb40b385c503f207d4076897707d90d7606b851705120d5c31485f3074207dc7c6822b07e2053c1ae43a1851232ea1aec46506ba0e8265fc43908cd0d761d4835c874311941d08c4e997717cc011926908ca053c076822b03f2051a654c413081a0bba602c3a907d91a7e06f901d051e4d2c0eb82ae8d2b1a7c34a866497ff10d411c45778aee27da34ec3210adf0c644a443bd8c8e1a7215eccb7197d094e6028bfe8477053c055813700f9065633e8cbb0d3e07848d340d7857a0ef497482bd04761b040ca80df04a60d1c0f18caf07ee10347c8816724ce02bc16d8b3703f6035a129c2bd077a429c6818167032a0af4435823b07ee0fcc2068ca902020d4418d80df04d221744208b4b10a21aec2b58cdd04a615bc8224ca982ce1c04080866710ba3e7a475cc550a3633322b7c8eb0ade202c3e285e10c45094e8f384d1185a3a6428d90b8832b0af41de90a7057a104c206823b032a094c177870119f9094e1ab8cd30e0106561fb82bd082610346818ca9077a08ec36083e30bb633f40ca82ef0e0106560b392d3028621ac1a682530e020cac33e8205032a0b62681c23b14cd332e68180cb0186332a681ce09018a32c267ec3d706ad33360b88173192932a67ed83d583ea0f5443142bd857a138259bc3c30886218c26d922e81630364058456f91d61b6215ec143027e08ec85883f30ade32a411d8079027e042c85883f90ade0cac85883f307ee21ac15e8cd30cce1f6c7cf8971058a01cc59b42bd95ca1c0466e8357057a1922654cca9078633344a28c4a999b439449b8aed0c8e06d42364ca995ca312e1a9834d15d30bac3804ae580ea47022b7c23b14ce42c41fc8079027e042c57490b107ee0fcc4358ae50e02192427880790e0232a415e835710ba483c62542bd89e20af415c856f19ce312e67e93591a0a146c7214ae995d2334c4a28c0b85d60d32574c70116712b9666986670fb63e7c4a2829724de0892533d2671483053c232423b90d608ea354c1fd064e1aa251ec3a907460d8a3b2c41b082e1bec3b2487d8bde302a3f8c60b078617cc3f8476585de1aec2bcc6370af10f5e17482e700f908ee20883d705160a3411d887d0202105c03e43d789c208ec1eb85d586ae105c20d884d05ce3e421bbc32106320dda1ebc23b07ad12162788315063224f21ebc3c30d8218dc20b841b19222134080807d088a0b9c1a6825303d10a1633591f50d2108ee14490b108220f5c1428207086a186c36083c309c24c1411d8eb31c3a3be408f80cb0c6e0fcc1fc8f010baa07441cf903b006200bc6a3814f18dd08ee30586fb0c6e0fcc1fc84170836121427889e5148608ec4d444858512081c278848508ce053c08092d315ca01f45748ccd037e34c470d8c4b1c2246ec71044858c8e159c24287f520ea1b2451e89dd148216ac3368428890b3d342db90a287af42c41428485086a1b041e18cb309c24c1409f8a6707ae43942338365029e1f5c0cc8765141e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4683a86c90bde0cc2396c4c9098e2142159c04105651c262e48a7f08150d860d992ba864f14447a9836085b70b6c1938e288c63020411b86308e0722d457740fb810203ea362c1c5039e3a1a34fcb9f018232e232ec1cf018a1c0a188c66724520a5442c83108ca300c40178c3a8c8b192c330865f0c8918e604a8b2a8b7f16fc31c8da902ea339231cc17702f2325231ac1f324c118c60e7921e8c57192c32986b88c13073c41445d58192073c247421b8436175471245dd97f639022eac21b1b9205e465840858106021461c45bf9946379c0bd8d688aef37d47838c7f1d8e357c7978f41062600bc064811b008e0e5c0e890428ac7357c783855385523b92247c20f091e0c4a1dfc1ff077d0b6e19382da89bb0e5c1cf8f0c891333346bc4235808a010466141c3846a070c9314447888e05b49a344479bd205cc6524327864e111a242c28123fd111e2238d6a889b037c31c87e88873289410e802125c90e466e68cb902f238b2045c62b01150c9e0b681691b590a760b58169191d086e10d8de702d6339210dc16d02e6328a0d5cf1702e237020afcabf190100560af8014833327fc9c483308147127c885802a802b06647ea8199002a028c10d8f331c76047c14e814f25a631ec6dd80c703061d0481c81ab1e520fd447542bd83ee4df214ece3b02ce356c799811f1dfe3f7c876929119f2030c0c182a90e7e3b8439687a3058236ea10dc199057a4b4c0a0886b002a028c14e832704361fe4876421b8722028c00a819910d60af4969829d064e06640a0821a8743314455d8c3684374b4c20980bd03320054227821a8723028c00a819910d60af4969829d08220c9e38c83910632387c6d281711dda0c9c97f897287232594277895285f333a46d6816f1c510af60cc829d02ce050415ac48908c90a763c1819884371c045f64199802a086c70f81991bc20a740b0421b8436028c132421b8332058400a821b1bc2387c14ed2d302d2369210dc199002a086c0b092d316d5086e051801503324b3c0b180af0539066605182b504ca005470f82bd03320be49b580ef0272104465f866704350be607692d327e2337a15ec0a3056a066400a82651dfe1c6477f8bb702720c843b442b5833204e400a80a3057a0e8415a8eff19321c6417c8bb6857b2cb405785f502ce03b408088330b8a30145d242b587420a7415a82bd087208e215ec7011e790ad607693f111d50a7618a8bb68333005488340d798aa2d2471340158a2e13840cc814309b6005443580d70146099414e82bd05690a761328ef9053a1a2c15ac7011e050a7670e811f11f20bac76680b118de031c0c187410ec20b940e281cb1d1e492c73241998286005406b80a303322ffc669814f02020bac3ed829709aa4d2c937836f108208920ccc7011c7a3cd408f8a6702ce31f496980c71b7a19240c184050e823cac81c81aa802b19fc20880a3053a21ac06b82651c3a23cc47c801505020cac1a68eeb0f4605c46d1401584ca06645038a3b12f2271414985ed03de00520ccc66b033231d214ec7f10d82035c05184dd260a1d9447c8411051221ac14e82b5069a0c6c3d38a071862271215ac3910c510a762f38a3481af035c33f423b8762297206bc0d70a2d06561f193c481af035c0b392d30286136c5e481950272028c11d8411057a086e1328701090a099410d423b814606545e480d702ce4b4c11d829d056a099422683471de212166d381711c45113608083511a061c0215ac1670202105c41c429d814615041a0826514c508ee14e8c4b01ae059c051813917920654132829d090a11841b284db0d8208ec15a835684770cac18d82650e0244947cf823b0ae22054632429d81ae059c5e48195027211341a682e705391136051831b0baa099437d821b91f2086c2264195832a145a0ccc323064226520cac0d702ce03b4080857701ae136c26e8bc9014606540cc82790c3207cc1959261044906660b392d30332154c8ff894519a61c045314553827208942a9848599a61c0463983531dea0f4c18d89db0ed228ea0ccc1670d8a06648ff856304d21b149698485128a334c47c87010fc647ec11d4199844a0664242855319a623e4380835306ae0c6c16f823b0ea2481c3378a648aa749a44b8802900e606820cac16725a61b0409c80a3051232cc98287d703ea0664314834d06ae0c6c0ca88f9166e0d942a985bf140e2a6c3ae89c48b7f45bc3b4880b13fe41449dd45538d8a12142a987b71e9a45bc2b1c315140d121618a89fe889f19f4304444d990a281a132c319208d08ee50192111381086e3358c7481af035c28b410d85261c2206bc3f709ba1b0406c814f0112028c53384650c36105c20884890116081c10d8cfd0c6e04341c880d7069a24d41658a210ac609943cd40d7829e035c11d844e886f4da41aa423b829e2454103833d047606fc2b182659592032c8d4410d81b2105c67e8637040e186c1fc814f199604342268437067a386c7588e6304ca0724242410d829e458c3d1810d069a0b2c510844f090b060c3a1875704ee158a21bc0d9082e33f40a7844d067a099421b8183089d10de39f872d086d11361c89246886f0cf43dc8d3b054e348a20fd3a320e10fc610e9070825b074c8db40a3825a028c96981608723036420b83d6832f3cd46de84711e5504b6051816102c6) (ReplayFast.packedGroup 6 0x411e9289045a2c8a08bc0010a9645ec58a854b22f60d1c26140f9a1fe1c02000c057006a174c2e0809901f208ac56280ab02622b2c5678b2b066245e41ce849b055e153430d8ac7161a09dc08b8755000249e207cc09900be1404329865f0cb2192c2bf8b110d6a02ac5718f99040e01ec0a980a701f206741d28c430f3e46fc30d8b128d6b2c542bfc0d9033a0ebc1eb40998132004456840bf802223ea04ccc2500bf017c2bf80bf02b6054435a83410ca617442e9854907f2211c04c80eb0e051ad611e862ba5121d2a05fc57f017e017a2bfc05f047a0d1c454805f05c60672288c01f1f790b8e06f83af10ed0abe0088547066249d45a789828393174c2e0822b00ae00d41b28acb03922b3c59583312076011c940405f80be05440ad83f901fe211a0edc0110a8e167c7d385788263174c2e0822700ae0d94171405f833a140400886530cbe198432c864b00be05340ac8a1107f2212a02fc19d0a020044508805f01561c840538a5c8157152c0d1405f833a49b4280801100be284493d808d0b8204c41d7861b0156310c02b80350ba6089c0ed815d15ce2b2c26c8b07159e2cac37a903b0a2e06fc20d84b900f9076e0a983f91559017e0088501033a02ac380881700bd02ae1ab81310b82172431e819d0a02174c2618b630e423f6c0558b7c82630674008854707662a9c95f81e11629017e51a8700807700442a3859f15de15e2008c0110afe04c401d805706ca17442e0853b03b60fb415781491ff6017c187cb89207a13c444b405f855e04c42bf85d30cc200ec0a4830f00be004418a8bdc855f00441b641db807600440aa836c802315fc01d851102ae004405f41d98df62ad2098c1d902622bec01d80dd075e14ec2e0805706ca076c0aa86fb15e1076e57d836c82632bec098803b03b204cc06e83af00fa14ec2e0805706ca194c32586b523ca0784578815517a50766098803b0ca6198432586b70c5607640ed8343055d04c601d80dd02620ebc1774131807604c406e82fd069240aa591c82b17bd2bee01d857f0ca6192c288872700220d2c35a4511807605640ab85d30b82152c115851103462c52288c5d30b8208ac35786b116c6144256dc65f0c96015c1b294009057015c6118adb10562e32114c5d30b8208a44978330816f2ee45d0823715f500ee01d9295016d2b4e02b8b810a9a2f8a05bcb5d0afe2b4c59180b700ae0d9410a89c301fe20c2569c57f164600ec05b805706ca08545ae8b3302c22b4c8a94b5d964602dc2bf850504292c8e05b86530c9600ec11e86b494bb054c07c403b816e00462bf86530c961abc09a86b103c649741d780df002200ec117892b80ae0d942a3911d17f922a692e815b0e9708b4288c05717ca30a456f882b1721130e5f28b23055a2e4205bc4c31152152c5b288a900ae0d942618a5d0afe24ac5ae86ab16220f2c4e180b71592023402b85470a9212dc3a58511181249ec5c34b65992e068a5aec357125715fc09a84c300ae0d944548b3314ba053c25b80ff016a24aa52ec36d11531414261c57f098e12dc45484c30dfa1bec2a385490afe14442e485d1156a478c44e86f10a2d1c8e2e985c1044e015c1b28bdd1772306c5c58f8f0e4522a62bf84c3075e152c45481a30e421bec94348a98afe130c22988a90afd24ae0858aac91531abc58a44c38afe194c2e485c10c9622a431e86b524ba130c1d78a5d12552cae105820f158d22a6454857e960f045c0888b068987130c2bf4b1380ae00d45b88bbb24f2045c08e8b129257174c2e0822900ae0d94595457f8cb21914175862b1256151c2bf850519cd0b8e5ae90a905c60cc25b0c04b00922ab2573c22d16ca015a567c057159e2e045738be2958b014c5b080c915892d8e2a5918a9257194c325892b0dfa194c2a3864b0d6640bc20c90c292571bf435b41c996c624ac0e48b7e96cb2d745b28ac510562dd25b1c92b17552d262ab88bc966f0e7c96a4b2f91f223b42ba88f096574474a0383309653143c9694aef8b9217047d3863c95d3019c0328aa695932b245b1811316512b26088811d165d2afe2f687a6884b0a2c2124a7f822604746c04a39876216a2508c4831471127e24f84668d8b1b145084391872205cc0b68ca68dc71b0c18286e294730ebc51c47658eca0b5a533c2d3221206f24beca6714fe25f46ba4abb9aca05bc64f4a7f82e205b46b24a679c32367c0b48dde946b1b841a64a3199b2367c0ba8dde826f12e409b4a21839e072472a49cd8d120b624e3c225273608aa4bbc635249525a61c787ce92a72e74518469f973e1a7c629494788660e8c1d484970c8e251a49ac96d04d626ea3dcc67b096e1ee202ec1cd00b92456219846a91e70d641ca92ad06f91276331849c904b3c147338ef30d462092475c12102323512468c1190226341a3cbcee91d961a3477744bf8a8e1e5a25ec4bf097a01f2443c0430082323a2cbc59716d921664e68d21054e34e241ec57b0b06271a139c0c504e500f62fa803c90530e8c7a247f99ffa0c022c8c57b0b211fc6335874c8fc711c428e47d78092013c62746038a8a180c9ee47b98cce1ae23dbc687241e4aec1c58c2e8b33199c24f922883fb07f480443618cf216641b0479b8a864dba17dc8d105f51da630893268ecb4c7416e475d8b064012322c6530c891d5e33985e72479)) (q (ReplayFast.packedGroup 6 0x19161a38345167118fe09d85e10c7b07bc05a43d587aa3efa1f1c1f91991099e2e4826687bb0f8c1ee82ae8c572cfc5288b728bbb17746fa45d18ba22eba304c64f05a90db62f9836c8bb717bc2f689508bab04e405a45d38ae215ec50945d1a1922fb22e6d35f17d9000600086e28b3300042cc431180020c422e4c00125b1065600081948117000404545c180021a522c0c001196515fe0008698883f000420f457d80022d7a2afc0011919156e00092dc880300042004559800226da1d3c001074d024e00080928aa30004489454d800222e22a5c0010ddd0cd60008334863f000418f454980024e8a2a3c0010aa114d600087da89ff000470244e780022262267c001230d130e0008f8484b3000412c449b80024b7a247c0011d5d09460008250891b000496240f7800203da1ffc00107fd11ee00092b281e3000407844798002490a223c00109190fb600091e0874b00048d7439d8002157a1c8c0011f5d0dee000847a86db00047c642af8002176a13bc0010cc908f62f093c6845b000427f422b8ab640fa114c5fd17f108561ac837c83cf05cc6cc41dba5a612820e4c321064626720d6c55906a9067608f81151b01057e5eb8ffc8263057c68c4117a36a0d52086c9d5063a286a07cc66b0d2102fe05f84471b9605e465a40bf888e38a205bc31b072102d618a810c8157198c27340a7875e251a04fc2df12a5026632a86e4811b13bc7f28fe9076e18fc9ae84ce80ff0d2457b4059805e06b202bc4450fbd014e33a8478807722d45e74037990e25ca008c5ef0f6900062e085d100ae0d940008053002200dc1b6803b029205547fd83ed061d0046000801100a6152c1b68b6902aa4a4c0d183f91645004602980990076000402b836d02aa00441e9858115bd0046000805706ca17442e0803700220264029836d02aa0fb4949889d022e07845ed803b24e60c644e8403b80a6000404c807f1836027c30d803b011a05240aa805916a1027e000805300ae0d942e885c1007602340aa83ed17690236000836c80ff014c00080110a8e167c5ed83b30c362ee495f836d179a05240aa8bdd16a2175456c40598696000456c8bdd1772126c064848e80a70004008805706ca151c2a5803700a60194026804f15d201645b7913916ea23c4482911f033e13c464b88a280b3014c025808d00222ba4027804d007e019401b800100ae0d942a3854b00fe2cbc02c83cb1666325c2be819f02fe2e1a02cc05900a601fc024804b00ae02ac1e9809f158205bc55e409f8002014c02c803706da053c7fd830e80b3014c01b801101f20164237892080ff014c0088ae900962d04024816f160101660088ae9009e310c025808d009a00fc0008057006a2cec5d08c01183604440e383590aae25ec38540538002015c1b28053138620c407f836c80a7152c029857100fe01645668ae680b302dc02c807f00a600041b680ff113a15c404c854b02c64a4c9e18b8503462c8c18c92a515e605bc598405980fe00dc05b8053000222742b888a12526016203fc0110132000401b80b700a60db4a08846f0a96152407f802b113a15c405388a100b24f0c2788057255e0c645ec926d17bd01662a581a304ca2b4c95e4053816e026401b80010022015c2a5854906da50440ed8b7500a603fc015807f016a2b741e9809f0e361de402c8c29184608549368483177a310c93d81e70011016602b805902220da45a08359074a302205ad259016a2d5c0b58b00816f026401b80010022015c1b28b6f06da02dc1e58b33282249645a880bf02d22cea05fc46f0002015c1d292af180102de000809906da04bc05b854b0a9204c405f80ff00561c8c05381a28263000410a8c1e817f000456c805701320db409780b718360e745b78053006e00d45dc80bf24ba2f3408e86ed00e607545be8ba10c3601143048bdc817f000402b83651f1e08a205bc00116de014c008854717b6167c05f83b3022e186c95f8881037e07845e6811d0262104405b41318002015c1ca8c0124da0fd41d28bca816f00045d080451772015c01a903b216e081c4979185016d045e008890a806f00dc04c85c9009e1744024852b081503e65cd801115d2013c026804b0002151c60d8ba118021ca45a440ab8022151c45588a30aea227a01bc117013203e405585390b82172431e82e3075e20e432986610a8e152c09480368157103c29c852b0ba2197c00080570a92192c25993bd01560f4c56f837b0e1102ae00880ab2715045e00885470832167a07cc0990a7200ea055c0110a8e173451f92751489026632c80010c8900ee60f8001800200ec04c834925290266000803b013214d4008806715d2013c02685c90b8214147a2863d251224aa04ccadb00770004280801115d2013c621804b011a018c030806500ce174c33085c10a9600ec28284fb01322ad410a861b0156054c228822b1eb6067c19e8ac9039102ae5b080008133012c0248b77168605bc581405f8a0a2ad201dc001009601240ce81511559000602f86530002140400885c9184a18ec07c40018002055c04c805f0ba617042a5822b0076068c2e985c104562c8a01dc01115a200ea04cc15b00030264000811701560d2c31540ab81320004008805706ca197c3258bdb2801026602f85d30b82045c115809901562b2c4158ace822f0564000c11700be) (ReplayFast.packedGroup 6 0x13f603f84fc86cf01fc1b384fd861613c42f685d486cf199c33b807f0c1e019403384111182029485d407f809e012403f8767009636f40278f2b08e214743d7870521e6018c024800f00c2019403388d30a3a1ebc7e08175200d01fe237806309da01fca0780a51f4a144c187841111b501fe276804f00960d9c6da8db90a36247c253807f1b010d9e276836708e23cdc307804f009a01940338513061e235c20885a31d310d9e027804b1e4e146c2538f2f219e01fe28988e10cee199c03f88b0832f013c025819681d313f447480e9120213b40278f2b009636f448890f30ffe1c1c1b385bd0fc6232a1b3c90100c6019c49883671196132c996436780ca019c1b385a90b4a189c2f54367809e01342b68c2d123903a627e850501d222ba0e0c4a30b960702074c90111d213b448890f30fea3f643fd87bb0ffa1e242a188130092003c027804d0096019403383b71d462a8c85583670182232c2de8fc9126224742d2866d0aea1a4464580e91d421b7e08986de89fb13f420888af120213c42f684fb0bab0124007804d00963a746de8beb0c9218840b7833f02961b3c17680fb18f913f685883f707861b040308067085624a427e81eb23da1b4c60a888e89fb13f42f091ed25d2175444747c1809e01340258f311d3211c464547b78d060ccc3db466991c222ac7f28ffd0dae19a447e47b7852a41f23dac04d00924e1232bc4a1069222d22edcf591f72176c89d449d809e012c32b849c8f3f142c465477b809e013448e861122551dd6027804b123a232c21987ce8e9723042bd88c68e533f2428b44b389661262391d09b0d9906a61b281a88e431ad41aa470d8a3e1ffa369c3b90da51c2e057881a8e0701240278a9915691b4e2fa82ae8c6b00540a48bfe83b7076c0b043d5878642c4360930b07aa06522f8c4c527ed139e7178ced02de36c225fc2cf0c69032e08e80cb0da5117627d92e9029211921dfc0ff1f2907063448b3509cd06de7168b831bd5062e21985f0822b36940b48e1e81cf402c36440a19fae12fa042c06f23e50166344900903763d0c30981b703fe0e3434284d50212459a019c0bb01520efa007cce3006632e4007814b0e16335c025833b17e9003e0198cb9009e33cc0268cc50096326c00d8065249e30e401781c10292055c6538cfb010a039c02c8cef072a0d641e983690eea1de4007871b031602848d68cc080b3012c64d8033197207040a48ca718721c2c66b804f19e60134662924f0e42115c67b8115068a0bb410780588383320c1568702822326d407e40338e061c8c3868cef009a33140e080330096326c088804f19e6493c5cf82ad19061174390845719f633dc238851b1f351c360268cc5038200cc0258c9b0222013c679924f072a1c8c61c8b9f04221fcc38682ad07a640dc6418cfb251a05446534723855a320c0a7817d00962c6a390c395072e33bc22b8cf68e17493438147098d160b92381d07f19811b7e0e288cc8d5b058c22f815c85db1c8470782ed07461ca459e43a39d8e1c0c3908e0f0e961c8470782ed1b2a05ec7bf8ea902261ab476283a307e63afc07e873102961c7401887211c1e0bb46ca811318ce02040608561103e4b1c3aa83cb040e0f4475e88951d910e8e39083a31c1d1ab639086ac8c6b0b1c2a344af823e203a1d1c2ed1b2a039c071874b1bad0bb606e87091a6a0bb40a5806d029a319c6678ec5018212bc1c983af07520e8c7608ebd1d7e046c36f44af9d72012c1eb863485db1c2469a82ed023604647608ea9075e12ba176c7091a6a375c072812500961c2c75489551d9212bc1d782ec895f037402583d685db3b041cf8d3500f60ea41d18ebd1d7e03f439587310efe1dec17691e9124611bc10ac4af0aea0852385c7090e1518d61548ea88b9f08942e786348e131e7c38482c7069d1c263cf8ea9178203ac09287b5246e3e540aa854702ae0b2c6338ec11d0e1b140228709199e0fd41fc8433092d1c2676280c10e461c24763472382422f0400487228f6b0d3c3cfc0eb024a2f040ab8ec5056e3b1c06a8ebf02aa319c969846f057e3e54025818709363af41e988f305fa2e3a3c9c3b1110112c63a082e109611d560e987168e97052469a472182fa1c8457c872987f23b1a014c02924dd1c863908ec68e47126c75e472182fa0fe466781731d760aec1ab470b9a6a0aa475c4709872e0fcc75f470387f2333a379d2d305860adc22c847d04ed1aee35d8f8711f1071e0e281c71dcd07de379829b1fba0cfc7ee80df03ee1f040ee80af081a01f428290da8de707dc057918e8ddf141442085c48ddb131426088388dcb1434371c0a50d6f140429f43fd87fa152235ac57b0ae6283234ccf1d218e20e234ad0890ab5199618c83151281126602584988cc3185491a4529a41e013c3db430b8a52288c2f0866113ae197c513830b26d21dc44d045298cbe289c18586f30a51198632f8a2727d60c2e1858a270cbf19644eb8783129e45a497f89a08cb30c842dbc3150b6e0bdc3fa8f728617287c9b18683065a288c18589d7062a11fc3fa8fd91eee16ec7038a1c8b7713b42dd430b943e4d8c51185e1065a1a0c44993750f060c2c14a8a1d129e45a409e814108da13b47a589a1269a4ddc3fe85ff04d647f43db46539ffa479a325c43304ed147e3d287070f26401c28f81691fdd))) (q (q (ReplayFast.packedGroup 6 0x1240258bed001e006c0008419081e142418588c1011a22ca00ecf610037006c000804d08e6018200dc001009a018400e801b033a235c7fe88070e0a11fc46d84112142225a026c061003a006c0008065009a48fc437404d803601343e64065801e01343e6886680c3003c45b8001003a233c217801b033a23c430085450ce6012c22787dd10e9007600d819d0002007447883c325d6051443a83211f96201c7b782eb116a0cac3ac8848803b0f0c00e84fb25d60184000801b033a0074208806310161f141e192eb028a01942f0806706aa27ac43c40678cb20002032c6591109018e368938d0ca5018600d8001156a1bec030865901d101860008673032e175425185ab14d9013e2ef89ea803b0f0c9758001001e013a00dc00f0002006c00e90b109f610d41f784e5009f051432c8866803b0004007801b118e19ac45b86d1116613b487491270a4204e40be85170579006e000801b11f200744678a8f061e000420888f7082a23b200ec0010da2003c85884fb0cfe04e40a2858510e9006e00d804f09f60072027c01b000219cc007807f2476238200ec00f00021b44858867f028a1964444401b800219cc0078063281e1b44027804d00ca019c253801b216213ec1fb867f028a007403087010b5215ac74c865906a9018600086d1001e42c427d867f082203a403085b322dd01861908000803b0004024804b0a3a33d46db87ad1e9a05ec36b401b894e0004339801b0a3a29b43d787ad0b6a18142fe8fc11e9a400c36b884511b60c6c3da401b89da129c000806300c20194033830f0822236c7b688d2801f013c025872500021b4402681d902fa0624007801b0946143c3948411061e007429087ad1e9a3ff446b84811145006e287804d00021b440ec8189009e012c2c3849d0036003c0be8411061e007429087ad1e9a3ff48ad884f0d120cac83e401d919e226c60788f0803744dc394400f83b2062400086d1009e012c00e85871786076403383f700c206241f7842b03820e44032801d0c9e43b4147801b033e4e0c7ea814b001e0f4441184ed104d0706025801d0c9e01840ec818900ce10ac9c18063009a0124032845104262fd419d89cc803b01840ec818900ce10ac9c1800100c601240258065055e11441098bf705c20c0c4fb8807003a0bdc43a401d809207640c4800100ca018c033806108564e0c15784510096084c5fb82e1060627dc406870708662fd419f817d002e00740e08522860723dc27688da85c307640c4804904260194031806700c210ac9c1845100960b82157c2af1fa90b862828620855f1b0c030806703b206241f7842b029205342198467122a0dec1838194801f0124007814d029601340258c7d1e063a745f580fb067e0e8a109c1d90312084a0ecc1d90a160b84109c0010da216f438041d980c20fdc1f781d90426005c9c18019028e0e44361804900960abc59c8305060615641bd845927f90abe170806107ee0fbc0ec8213002e4e0c00c814707221b0c027804b00ca161c24e90ed051e0d4c18282af032a0f9c86c42e1882207662858213027200040268019002e012455a81d90a1e3f241f78147061e1aa41b685bd05c223847e1891885c319ac2ed912706462112109c04900960b841098b1a85c3143c1f783f70b7a012402584a1063600043688b1b0e021044334830f0cd61e9c7ac85af0bde17b444b881d20020db442f42bd8092012c3c842138a7214c424c419d8c2206720ecc60b15690676027804d225503a6187814510be13c443a403f8002103c01f84b31ec222ca01fc4ef0966197a000c0490096000407485310a6e14f40ce803f1795067620780e8807f00fc457819d09de23a20cecf6101d307640ce841101d10676027819d007e0764498890100962ad445787d7078623a410987251195076600081d9007e1dec480841105790676000819d0df600fc0ce877b12020184033842b057b00fc49485e1122227ac2b987d50fa61df4382854f20ea43cc9f3836509d223a438591ed2089067601f89311202000400d804900960194074863b082222bc85084f10ffa1fd43ff87891fb21c1c290851d02fa129c465850f11d2414c1db8aa3111e134c04d82bd16f605ac0cf87f7106903a601f8701000100fe000804f0032005c024804b0f6e1bdc37a87030ece1b840a386568003000401f8189009e006400b80490096143437587670652051c3c8407f91c210bc463403f807e0004024804b001e01fc074852b1b7205bc71c40e9807e01fc024804b17d901fe00085330a763cda01fc0010832000428084a30096062403f819d007d01fe29f8049001e013c02580c3219e1e7a01fc929000214640c4807f126203a42f084a31026013c026803f00960d9c33790cf207e163417086910fda1f1430f85f90bf64bbc48e43679252000428c818900fe24c407484a3102600fc03280670eea3e6c2aa857b2392169c72140e98092003c027804b072e3eb46da407f8fde000202fc14925d10006074936300be421403f88b70c1e23c4027804900ca019c3b388cf000240f420888f7014a23b42d185730f81000602780490ece185445b860f11e2018c0268019002e012c0cb8c2d281e029434d8f3d11ee1b9c1f7862d0c4200040a3407fa10a01fc1b384fd0c1e22f4027804900ca019c3b384111166169c3a584ed1e7d) (ReplayFast.packedGroup 6 0x2c1bc41cd863e049c01a8d4b09063bf42488ef7072e011c711854d0a360364781821307d2054c7848de501ca073417681d127b1073609380d904263c246a58439039a39a219ac0651e110c7e711803517ce0cd40b3864f02ba0aec077831f1de205cc671431f89b24fc47ad91690b8e0c7c1a9403589063bf42488ef7092611bc711854d17ce00d41ca847b18e60cd4230845f1dea3c0c1ac83d3092911ee2498e230a9a00d41ca82bb029e3bc40b68de4806b2f9c01a802f1dea31cc24d814f1bca05b41638ef0872b3b442418efd09223bdc1cb80471c46047c245846f17ce0e547cd851b1e0611ec22f85c91de111ee71181730a950e560e281cb1d263e6473442b399c6388c76882ed013605ac5318f071bca03bc9528efd072a3a4c318820707a20acc77b80d500ee0692159c237039e04741cb82b2872b388c0b982cb1de108860c2806481d33b44639802f05da03240e787551fe23c241ca83971dea3bf407481e108ae41aa10cc219044211ea2b6cce307f23c1a2b5ced1038a074c74993b91e111566060854a8a9b030c2a5c3f919c5070e022834506760bb41e881c31de1151693391bf08c50da61ac839506d101e630d807887cb0f941d480d925cd14f609a82128a77021c35241e583ca0182299cd4f1a1e05dc685451da542240a286c7fd2725121e243867d281d14266228c3902de314a27ec1e100c113968ec81ff084d0046190801089c70b4c86a82d489a7080c0a0830c85e31dc417884d327a227a2269d1550dea13c417885ed09c64f441978f7d13de42842ce87fd0ff61fd41aa87890f763f643a2851313ce0edc9ff93db09a6026c09c8069084d138e17893d113d90bc62718f7d08de281417844e38ee2427450289f30877129c85084f121350bc64f7909d13f5089e1788993044e28144cf42f182122644178838f132a129c337899709da1c349f34227821226441c78995044e48fc4c94227844e266c271843b06a9138e1c789950212264417884590aea265a21dc38f132a04244c882f107864bac09f81430a5215c47fc843b0fcd10b627686ca871f10b437b86ff071e267a216c42d0a12264c0848991081e42744c7442d885a3d844c9442d85e204244c884e3131e13bc547842c89c710841c7842da7e6267a1c7c99b044f0e3c17841ad8a2a0282084c227132a04244cd85e105e210cc216899309da1b1c3fe87fb0fea1f0c3dd8f4d271e267c28a81ad106e2d620d6c6810a2a20dc0d6442d885a4e0c4c7442d844e26541788109133613c42ce87c687af16748778354844f0bc4113810913360e3e20a8996844f4f3c4cf4109821226542858109132a062437f8fec821304249ce899e8213265c178866b071e264c91d842d09da11bc9f387fd0ff61fd482887bb1e9a3ff41aa933d1f9215c47cc868f163240142518365126625a43b585f3051204241eb8226871f0e3c403843b8e0a4284208898e871f10ec85142f1933a1fbc4ce84e31336199c2f082f1133e265427287fd0fea41443e28f4d271a3ff44c88355267a12dc219883708763f241c7857112d2264c90989970212041c276898f0a9e152c28292af180513967b49393214224cc276898f07aa264a271c99d132a138c178899f0cce488c20883552036263a271c31b05d619f437d85d70cce1af434a922321020902178c8bf0de213f44c786770c2a1b9c272899b014a138c4c982f1132a264435f86670f561a54276850d0fea3f6480381390a0a0cec306450d85e22654271899327ce265a27ec4e51336138c4c982f1132a26442f184eb0f4242aa272c9910822263c271909d1325138e289912c89ab08948d9814b09c912f69988162839b073413a44b3864227da1c0c64d0c8e0e0424b449f809628f224ecd31044a0754169449987624802233c67108510bfe17f86430642446222ccff922fa3ff2228c66b2721110e6248e0d0192314221fc12905790e9e09483a6884f3d0c988838b03b1109613493c8884707c405a4001800218d21eac00107a90166000805887df000434c43e780021bb20fbc00103ed0f8e00086ee87af00041f142e380020b8a1e4c00108490e8e000849e872300042cb437b800212f21b8c0010b310db6000872c8623000418840a38002028a00ac00100290d9e00083d6865300042e2430f800215f2055c00101550c1e00083c8860b00041b8430380022bb217ec00116410bde00086dc84c3000413042ef8002166a170c0010a990af60008810855f0004393421380020bf20ecc00109a907060008890833f0004445419d8002108a0cbc00108850516000842681d300048cc407f800221da03ec00110d5019e000886280cb000442e406180023fca026c00110a9012e000843e80930004428403f80022102015c001107100760008832803700040154019800201f200bc2ef0003000400b400f8bfa2eca000d1690002003c00d840f0032007401f85fd0bc202349d4883b0fa2188c1358039103a1e0c42f403f803a006400d840f0832003c0008853114e0c8c27787d8803b04e400d81890092012c026890c803300fc2f080010bfa003c3398fe910161f14311801b002e138c422826b0f06208a00bc01b0312006400b8049009600740a38791009b14c458d403f803610647b088da801f006c0c480490096003c29b8531007e2f2a007c01b0312)) (q (ReplayFast.packedGroup 6 0x1fec4048f56805300a490a409383fe024c12c826286d30974947825e86c30d24004435da21e39641568ecc86b31bf435b435182a200521a7c5531abd0d2e333827708921ae21a2c9bd135242744d8433f825e0a2c15e4335897212d40154329a7a636a218fcc35188205bc62642ff8e020022170c7ff056719bc253851e855f0c5c09d876d0b761e943ff87be852304ec36582838eda1fd47ec85ba84eb23744038f6f11b21e9417f41e9a5a6458c0ae41a3834607a2139c3150011036e37d82eb0cfa036c1ab82ef2129031613980c50e9109ce66380c91865093e220836284430c6c0e64213867219120cac3b90329069605781a482bf10240af41e58776482a0e6c34f001e0d420e5c225104907266498bae834b1414194415f81a21002086c66705c103a626384c90031036e17586fb0cfa0fba007c34b22920d14007833f077a1a9c06d81850032038c074833f068a0d2c00786a7030a043406d801905a6057c5fa8157253e0e14343920f05ae0abc0f28936821b0d2c19f8345001e0434169415f85a60d7400480db17ea092c948929f017a18440b283c509d2107c0e6814d17de0aa41568e5c81d305240a688ee80270a6c8b48a66801f004c06d8125069600240e48345067e09a482280e906ee0c8413e82810d3a003c2b8882d1e8617840af8354801f41148da800e81d3049476a8f1701d203ac969925f01aa11bc78880651e3213740e9824e81d3069476a4013851209e40748013069600240e48345067e09a40e582130386049401f834b00120d1419f8ed505520a9c6a88e6f25a63e6425a80e300da0ea4a004213862a13c427689e51f7e27f20e5c1cb04a60c5411385ff0bc207866c7939281d306241a5800903920d1419f826504f20a2407481e10386072e76a8f1502ae06961548d5081d306240e4801304f20a240f08125007e09e42748189069607241a2833f034a4b4c0e184b50d7a23e403280e8834b09e41a2833f0696059410e81c30349004e09281c9068a0cfc0e582790506004c01f41e1938a2a9401c8a068027049486a81e1024a435457a80131ebe2cb2009c0db029a052c0a481bd070e12d47cc8465002607942b341e1829a052403682d50cc623ba0e6cd5d05523b8a0e5c1250292053486a834b001207241a2833f208a073403682d50cc60a5c97281cb11de01220e6c34b001207240a49045068a0cfc134924b03960a040dd904501961a74190800f8bc20d54338800e83970ddc06541c9824a036c1a2833f05363f548b49307052a2bd486a82d503ae2d2c9b385930379070e1908323044d06966a88ed5055639ba086c24b17e903a676a8f110d1a3c62071c64d0cb6198c32a84330aa20b5a065c8590c4901b6323860880ab07240864051815e089499183a9007d00d605783e280630ecc4404009806200d477e80091b4e3c1c23881cc806b00d40c4801f803e01546f2401f803e11bc018c0091b4e01446a580e3021e03f439587372131007e1d780091b4e01446a580e3021e00c40218f07003e04cc81380dd0296053400c8c7300da005c0df80fd0ab23bdc3988717066a03a2036c3af0266409c06e80190cce0d841934051806a014402ac0091b4e05d42b640518292379201acf07003f0fe453180099e0e2f9c00f8125006a002429792a50906503c24383ed2129002600480510ab231ca028c01f006a3b44036800902aa37946a580e500a23ae41f882ab1cd101466a5805100aa19742a540099dfa007c0048c7302aa01b46f28d4b01ca00d4768812107e63bdc02383970e22073c0e58eb907e239a2004c1cd006a3b4477e8121072e00bc02380cb1fe21cc40368de5003e04948cd8d4b25a6055c2378008819700d410940099e063bf41cb8047013600bc76881210fc200248b6871b1dea4d8494580dd044201840f083d080db00d4768801f024a2bd495c814909223bf44758d4b1dee011c1cb814b18e601b40a68ce31e06030406e80cb177e00249b0906b09fa3bd2065c1bf03a600641d88f08806b007c19d8ef107f2338c01a81791bc900d61fc8ce3003e2bd495c81490296124415f8efd1a963bdc749811b072e31cc0608651068a0b9c0e182ed04e6081c0d2401f9c46032c00f8efd0a363c0c28c803504ea1364148832d0a2d09d67118de502d6152a00fce230a9a4ae46f2831f24be10146a592a51dee009400f804705663b440b682ab1de239a416586a524de1b14784839904e90c7e95c831f1bc9032e06581cd87e63bda065ce23008e073495c8de524be352c01883591da205ac0b692a519c63bc4012801f0d4a0bb4065839920d649bc7844359839a0ace95c8de50566388a18fcce302d6388a0e6c03525a63bf41cb8e23008e00d42a681cd0f463794159c16d05763bc20e6cd4b039a3bf2109ced103960c7a0e6ce230062047c81f8ed11c46047c2588182806b388c2a6846f0906124477e8ef7023e011c1cb80351a9600c40e6821318e60acc8e48f9a863f15ac73442b39dfa0e5c0238e23023e146428d8f0305660fe418f8ce307960f842b08ef50e361de41b442b387f20aca18fced11a9600c477e844d1e124d840e9916c8427120c77e84911dee388c2a682130a360fe47818ce302a605ac6f242139dfa0e5c711811f08de41020e6c0351a96120c77e84911dee0e5c711811f08de073425690490f2a) (ReplayFast.packedGroup 6 0x13442f0832f0dee23e411f8139037a27bc4b0911704f2173c185847f016a026c27883d90ff90bde0de831513dd08fe0de89ef140a296411f91490dea1344173c5e1062a47cc3fa8fd91eee16ea16ec1bd04e627ba11fca0514b206f44f788f90dee14041bc813b12c237cc13d84ef061506f60de8a7704471a0c2ae8074837b1e0c8b4896125fe26ba0dbc70508590496282827a81ab0a4c4fc4075a2d20ccc14a90f90cc20c247ea8fa90fd60a6c09e8125068e01c403a8223047e03540eb90dd03790496092866122363f5409e822305ce06da142c20311060bf2092cfd5027a0ccc09282e911c904967ea813d066604920dbc683052a0ccc14d876505ba080c0db801a824b0d3409288e4836f4aa429483ad036d08e671e85891e2906e62e68bae805306c40148239061500a60dc838d13ca00a41aa86010eae2772014c2850ae20e344f281b90052278406d89e30cd606c434391b506fe089c32083c3100e1c1436583f309d2429a142c1b90052278406d89e30362277483a83630ff506e61c689e50052278406d89e30cd60bdc18581b906960d544ee8319127a4db411386050c8210c4142434b871a27940d8845906950d8e3dd8ff906973d844ed41b9805227840d8857107860d2c1aa85950d0e46d495d920f03724aa403392ea869700a44f080db13c615d44ee42f7836208e628790b103630e344f281b113c60bdc335802913c208e449e85ef1ed24bfc91e87fb044e18043dd832b050213941aa423993b20bdc01489e100121bfc4ed84ed04710bde17b89d900522784276841913b50bde18c893d047308e41c689e50052278418d9309038508e60d889e3071a27943d385e713b906c601480db13c100a61c689e50052107427484fb13b64e4c4ec82a30fea0f5c1858f4d0ce227dc1aa8fd7038500a61ff8667071a279420e89db05d60d2c18c893d036227dc405880720a21f0c382939309da276436084350a6a0f0c7b38307052e019c00083e1098e132401f8239058a00a41ab86ab0ed20d5417b845706c628044ee42f787fe199c23583650e7a2772014c4350cce0d0c0958091107e00a423542398992131c21a82eb05a60bdc7cc809083630bac18d81c30c3207cc13c825f069a173c0d8818701c6055411c434b871a27942fe85e10d920ed491e88150ffa0c2c338831b03861f141a5441d8fde0ffe1c689e513c610544ee43d789da1d321c6d36313c20e341bb89da871b090c4f19365061628144ec9363081227821a5c05906a90c4e37f86f714320c4c7b089f886271bf437f84ef011a134454793f513da1fd48778aae861b103c37e86ff0dee286c50c89e51ec227f484e86f71ec227f427783d713e10af60c48503020203fc20e803483970d0c004419180120c5418c89fd0f0625ba095c187031204ac0ab8149259a064437886e9089214720c8d2cd025606440e684c7002d064696681550292055c007812b08ae0d2437d86970d560af413d83af0b862bc41a5867f259e171c0c8830d0d46072c198866504ca13b473b42bda59a1bec5be42b5945e28da095c32d02550abe27682ae825705240ab815506760d0c007812b0cfe4efca0792d308ae1a2c2638019037e0af415a82ec857b31c46f08eff1d9e3ad47798da501920f4c979811316a61c6a15ac5170e3e3b946fa8dc11e423cf463f81cf0226032410783d306261fcc38d83930ec21c24265405d80ba39ea128c38d0f9d09260a782b483c7115c1a84179825e0af2093c17b02f235b208acde302f2338205ec1151bc1024600784d4810f2f8405f82db01220d4c0e680d1010e049a048c8bb17c202fc16d81e302c6057429b812325a6049c1a680d1049202f4048815d25a6048c0b183e308a63e4c1ff83830c662c2c9a5870084930a0413e89070e020e0c12441e391762f8405f82db25220334220918508f2078c13e825088f30d34175844d8822103c380444183e609e41b482b7857e0d32093c127056e0f8e35683e303d110e614b934486bb0d745e2441f857a14fa0fec6c90fea3d349c687fd0f8a20548ad8ffd063626bc0fe8a6e88171bdc372440989da19bc253870d27250836106840918c2082c62b44098422083c725420d9cbe3aac1068c6c8127185c0494401a12a41ec00b43ef8c2a1b4a1afc35f00350f8609483e0860f13ec29a8299052e0c1a1acc18906b107b60cd90510e9e40140f68571236a089a1f6d1d305c90fae0ec8534822f15c42ba811687c71a2432541e783ce35cc655817b1c250eb61d691c687c319f42ad43df9db20f4c63543c58ae215ec1c7c117071d0e268b4911b1faa3ea414d85d9040604f49af801b0712102a1ddc32b22510ee63b5801a8383198c14b80f5038109ee057816302ca003c07f81a4835706ac720423981d208e212dc2f1044d091e7ec842f09ae16e438a42198bfe28220f3cb4702de079a0f1d291048e09ec1dc418f825e00fa045c21d03ba4aac456818f08f1021e04381e30116094410c8fbc84a30fac1ef80af04a20a3a045c41101150956948808704b609542af43b9891e46121d8c1350d622bf2002c00523390e562b885750a520d521c3c143027e14a21c2c5710d6a045a1bcc31700110dde37b81890dc90c0e25d835884c7199c2bf867d0b821ae2100d0d9002906de2ec820304020c0a05bc0b7036d000e1cd800284b3)))) (q (q (q (ReplayFast.packedGroup 6 0x39e424d80031ce104ae09183e28223030c088853b1981047e6c5816f02d233042a08dd0822337fc0638c5a81fb0ce41a080fd18d6003c70b811f1dca14ec66b816b1bba4ae41a083391dbe003c70b8111023e03f463580090a8202240778cd702a6030c771851b03061cfc3d48325028e053c2668d4109e60f2c1568a251cb903f619c8341001e385c017809b018e03f408f8ee50256003c1a08339065a385c08f8111059604cc746412b9c2e4ae4095815c8267011428c8e171dbe146c7718ee507f20fcc66b8edd02d60e5c6ee84d90a2e11bc08380651dce071c2ab873882570b1c5ea812301d612fc76f851b1dc63b9422f80f081fb0ce41a0800f01fa047e6ce8e17266a05a42a08ddc81fb0d0419c8009001e385c063811103061cfc81b80fd04223974103809b064a047c132833906822f5409182c70012003c70b80c701fa084472e81dd01360f8c5ea80eb0246026c2a0815119ae107c771856101e211841ef411f84ca4b940ae816709ee2cb2088cbd5023e2c745ca84bf1dbd03f6945809d1bba02042a08cd6819f046c07e872b0efe04441cd82148177186c380406b8a0a4d3a02ac11d024238da029d35f010d011e30d82dc8063011402390b100d604ac0298e971ba6101c018805506563a5202ac04506360154436816d1c023a4400781891d06097c43981f309da206474d820f02b2317202ac04505ea3a42018c047008a014c74b840700d6374c09590b100623a5402a831d0276210a02ac227064616844464031808a014c0238e9700d62e8c38f9291058e0aec744803100aa0d0c74f4031808a00c202ad2d30d5a111a029c71f059604ac03590b10e3e0afc168910500aa3e6402981bb017604ca029c71f25a6014c47380cf1119014e0218045008e05dc1aa886510da1804217805282ef0c8465041338e3e015496982bf1f3201ac650890902da37f2067c13b121102ee067892d246d01561fa806b008e37b4785805523ae04ca02ac0470e3e0afc1688edb1e160d8c0509105025605dc326804b08fa02ec7928a711f3e3cb4346805482ef011c38f82bf1db6301c05082d10592125c2a38d57055639cc452861912ed04ce0b68e3282573f54035c71f011e011402383f507f64d7c74b824b00d6095c15f8d571db625dc1558e72821f21f436340fb801e06aa01bc03706fe1c64191820c813f13b44fe401f83120ebc8138667030e027c00f812b01ba073434b86fb2562141407d8a2b120619fc2468143060903ee0c48133075e409c06e801f039a061c00c81bf0cce1a2c09580fb07c2043c6a48ecf1b4a23441f682c0821f062409583af204e04cc0c380190df64ac41e581bf0d16007c00780dd02ee34fc6998d0b021e0b943af903703ca30f40a5853282ef06241d79027030e1bec95883cb003e003c06e82a91da6366c75282c10e621c740f28c69029605dc6ed41e581922baa07dca53163d027e1d7801f0312037481386f10399007e196801e806334ac1548e90803f00c41a18189003e03ec0ac809f025619fc1548d5e813f03ec0ac80310686062406e809e81f706241a18031025603740b284fb0a2e158a04fc67f1dc900c6095818901ba053457a8031013e409c1d5890f0f7a0b6204fc68b00622bd40c4814b0686061c095800f01ba0794176801f064e1b1404f8e8d01f6335c864914f26ae2df204fc20f0192027c1548d2d01f6320c17290c90ec608c47ba4327987e0aa463541e583ca037457a867d0872438c1b841e583120d0c00f800f01ba00c4095818715ea0534099814b064a0c6c11283d108020d3c196832b0cfa036c28b904505b221c40a184db0ce60dc432781d90daa15c41c8846b064e0794198880b06ca4144892854e88030c5449f4031830e04cc0188343059a100496643718686061c200434f869e007a087c113021e34fa188cf1719fe05ec6e040dd81ba0ebc1b342fd838641120cfc19f1eb9050614d831102820dc20f0c2730dfe13440f08a1b05fa00e44ea42fd83c2286c18a8293083a263462f8f6105f910760f08a1b0dfe134423f87fd0f8a4db455984d1009e2ae217ec13b152507868b486ff05ba13442f0807d152627540fe82fd0bfe26340fb8a4f09de07821ffc31718bd000627d800125410d460a4835087b314ac8074299a3b64c448ec81bb053207fc342429d93020a7455d437f86fe49ca1d6d0750661019e03390f6871b13ec270437fa78613bc4b2437986320daa1b1c0d10496075c050929e86970b843654333a0ea4314402432fa456428217ec78303fa24e42ff82fd126a00e44a58309131a0c8c36c808d100e2564382939309da103c47c43098c3601d217ec1fd12724dd401c894a85bb14dc380423f9bf6361c0b78cbc83fb07f42ff826b0bca363c7b441fd85ba179430d89d50bfa08fc113832506320bfc0fe82f78a160e2211fc2dd047e275216ec61b065a1bac47c868305ba0c649e687f51fb23ddc03a82270b76381c4dd42dd8072186c4008075141908fe2fe8010837b0bdc5349075037a27bc11f88c500dd08fe4b0823f14ee0bdc0de89ef05ba13442f0847f20de1fd44d78f4d26da3ff453742dd837a27bc11f8a7705ee29a42f3906f135e0cac984423f837a27bc11f813905ba1bd426885e106120bf421189ae86130b7437a84d10bc208fc09c81bd0c7a27ba17ec2dd0dea) (ReplayFast.packedGroup 6 0x18c06380d513f208b43c184d1150a25ac18c895f0ffa4144802937b22e9035632c8a90818f4d94031c06301aa1e0c4b5831901d62a448bb80c681d701d406ac0eb14ae27e418a80d5065a031c3fa8f7701f63dac4dc40fb8dd629f42688315018e1fec3dd8ff90ae2129c8da8a8b06662a1206ac9f9062a035452b80eb09a219bc54880f186424642075c2431522043432c89f8818f41d454240c382720c1a031cf6100c502ce189802880c7018c9ba8a03140a19645524063940a02cc9ba806304a6030c50c89d324ae4842061c6590ce6089c36b92ff100e252438290a107aa2782031c063016729d432c80b280c74dd4195838d0272050c017806500c62864631898a80c7019433987510ff61fd43dd8f4d00c63d0c213838b07d61342059d37513d9025e53a807513d9022e1ab80030399019618a856e80870c9417b402f865609e401785ce807f0da42e7402f8296312a016c153148100ae3358673037900860078021000600ac1a380b707f21772015c003001e491a010c28b051a000c0078021082e00b4923402180420cd4242802b0706062a015c021001e00ac0808213026d0086001802126c60f9c1448281051a003c01f802f008647fc19f80650a2e13ec0a1860b109a130c1e4820503264c52032caa905fa0be2021c00f0042000c9b183e7071a145c043402f82524adc96993b7005d00fe145800305c6004c95b8fd480434d8c20b802109f61404145828d0006003c28b92470c7600b407d402f821614440f4402185120a2c1468003001e00840809363028a0052010c84d237a016c21080148017416c803830a800f2aa466a82a90261001625d850b0d6d000e0018341000a0fe46134005801e001400185410a760b1c0954003822200140ee843f01fa003c1a08021000a0b2c004924f000e002c7208005058e03f400781110682002400182a91a36048c07580f107e21ab2001c005058e0c9407e800f02220b2c1a08e03038a38e4927832d067200fc00184d902a600bc34f81511c8642e468d839f177d000e0778e390242002471e80150552041c68d80f1029e118434f8c53000638c201fc005064a03f400781110682077400482a91a364b4c2838d0880430d0400480fd05520082017cb2d24dd0086003816b018603f408e800f0682002400282cb249e002c01780211ab237bc79b92d3024603ac163849101e2053c0a88f2718f23cd423088211e3500be1a080fd000a0b2c0e981c51a5a3a8409180648043001c0b580c30682493c0108d111abe0c9407e811d022207741a0802f0306146c6ae84d91a1100be3a087430ec24a6417292d71aaa1a2c6b0921705124a9a010c00702d603f400783410012001408882cb249e002c0ee8339024600846fa8151195e107c03286ba80430014163832501d6048c08881dd001e03c422f9071034208740108b290979002e36186c116f22ea408e80c302d607145ad8c2701de051c95c8089182e2b84154802f164a4b4c0a884911842303428d80b2800f0cac1a08111160a001c07e800505963314004803f097e002a01fc00f19722c1402181c5023a493c0ee8cf70552320c091808b187200bc06f901d051e006401f8d010c360e4c67985570265022e582808a8087022c34f400781fa0d040028009000e33cc005803fa5a6124467f400781fa0d04004800700170aa464140078682044410e8c39001e1a7c10380fd1972047400281230596331400380651a01001608881dd01fa0d04004800f14fe047c1038279050e087410f8217007e010c2e8800b02de031c0af80050d3e2c6c2848ad7005e074c082818d114a0b1416682a914e603b404b8cf307323e74346854719ed025e2b2809706bd04160e9802f008629fc50a82a914e6001c679810519ee0e7c90d4105825e08ba003c02f025a1c4c38d8006818f2c142a08bf0800b00fc005816f0682003c08f828704f21744088821f043a081c07e8a7f0012057c34f85091f3228541548a7302d205b467b8cf3038a00bc021839708e21b7c387800480170d04007811f050e09e42e8803f0222087c10e820701fa29fc0ee800916f2314c0af802f0d3e32e4040809d0e361dcc39d82a91a36031c72181691c7205dc082800b02da38d41cb87e106fa07142aa88a51c0505de5bc90cf02db100c1fe41698766063a063c1d3166e05e471c403f8682003c6c08111023e087462280c7005e2d1410f828704f2081c07e8a7f001217440af924f1936020404e871b206e1d8439f818302d206346c681c5007d05a61a0800901fa003c088811f043e2d1414382790ba2057c58d817702da05a400d83c10a9105de07682a91a1905a6007834101fa29fc6c08111023e087462280c7040e087c5a2828704f217440af8c9b0102027481b873f03061c6c3b0924f005e05a4004416d801e0d0407e8a7f1b02044408f821d188a031c103821f168a0a1c13c85d102be326c040809d206e1cfc0c1871b0ec22c6c927802f00120084267816982d200fe3878393007e0b9415484a91a1a04bc6dc416983a607146e1824d1b1904ce346858e823f41c4088c0fd068200240078111054e37fa088c0fd02220d04153800882230d0408f83410012003c0888b9301fa0b2c16382cf162e04cc66085410a7604ae095815c82672e4c08e816b1cf6374495c8e75055234a40a7815118b6)) (q (ReplayFast.packedGroup 6 0x8d2021c325053603bc88d820300361e0c8b48071033e0a5406f876a806f446c1018fd506360a6c14a8037008645a411186c30166041c0919375027a145c00d80638d12018c3b5410784420c6c14d911b04063f54077801b06b6041a110c31b22d200dc3c18fd500e20a6c077911b04060ee2038c0710f460882083d11b0166041c8ef422180420d3206fc6c30c8e037a083c31b0536446c1018fd501de006c14a8783006e010c11186c326ea145c0cf86890ed60f9406fc49b020d02ce7ea916926bd018e1d280b2809b462c972834c806f1e0c0268fd5029645a492282950692003c021831b04464dd40c2813d029a018c06f80bb09c6492c0978389006e48dc11f40df80c606147ea831b089e0e248b140638636013414d911b04063f5409e9375052a0d2402182230d86145c025819f077a4a9413193750446010c18d804d0536446c1018fd5027a006c28b876b22d20ea41a4819f00da0ef443d81d5029a05243c1814b001e113401b835c809b010c18d8223009a088414d8fd5223617641019375030e04f428b8367093e006a026d1690636088406e829b09a6061c43f8311052a3f541618367027a2bd402683810035010e0c4806301be45a418d808726be048c3c1804300e1018e18d8062846b496c1a640b38d1202cc3b240df8a62037a038c7a322c601c41a640df8636018c3c1818922d20c6c9d2808b01be08d2030c10100c1087637b86e2840327cc01490b513d104969b2820106ee23e410e84ed037a178418486c7213a1fd47ec9007027204ec0928028843b178418489fb043a4da44dd421da65e08041fc874684030c2410e823712960b9c100423b89da05c618a8170846f087411b830903fa18fc3b888f9047601941aa423b89da283435a8ad4846f45540fe421d92da0c244fd831711be257c0378a868403230c47c41f9812a4cc20fac2371971016e02d8309062a27ca0dcc4890651069634b821d04ed048e09182f880ab01545e88e148247149464e411d8a0a02bc0918167023a03fc27a80030349048e28280af001e2e5c13d81f503f2048a08ec40f0cce14140578167020203fc01a84c706e6080208cc33d06760cac0dc4113953e2d9c11d4055823a044c02a811916e635f425f8d18847f3c4c67c817b1b7508ee91c8d7482eb365c6ec817519a107fe370800882e30a0c3c04099847e05cc0b88c88800b1bf40c4800480cb0cb497888bb0c2a1a0c35f8f43267606ec202838b068e0cdc04c82d500ca07fc01d41f38bea02bc4e341af8f1e0ffa05cc32b09c901260249317035e02e400c41d983e6071a086c46d03b20254150402f805e0c1a000c435000100fe0f9803e80c70434031402f8c3600ba010c02100c508d630d93b0845f186c17f422d8c36151206dc0db00c5087e24c8062843b186c5e14219a73a018a10bcfe700c5085630d8a38841b186c11d42058c3620a20f1c61b14d50776900806283a7186c57241cd8af2018a0e3c58100c5071631480628383186c62541bf8c363d120d9c61b16f906c630d89708343186c293419d8c362512038c61b00e1066e17780628327186c3f4418f8c36285a0c6d36300c5062e984806280b7016c03141838c364ac20bcc61b24cd05de37d806282db18dc03141698c16018a0a7c60700c505162f98062826f186c21541338836018a098c41700c504be2088062825b186c2cf412b8832018a086c0210219048e333814d029217a400f83a2823f13b446e41118336272a086c6ff274904264d989ad213a2692083c45b02cd04160a481e281f713b414840eb864209d2049c6bf012503562f18218816710f412840ab8d7e0fba04bc1c1015501d61e3824e806300c411a40658c9e099a031c0b300ea025c031810d05fd018e04b878300ea019405980970a02018c8328e65088a446a031c0b300ca01d406a87fd20a2025c03184e909da13bc5528a4d15620af44c580090dfa13447b1937b200a0d9455b85710be23ea434385690366067203ac075012f02cc0328063012e035450c87f502763f647bb8f4f13a60f6c0328a19124e2934558911700de262a04bc0b300c603ac04b84ed020a280a04bc09701d702cc03180eb09da03ec83a8a970166041637b800881f7230c05980630fea3ddc7a780eb09de13b426688f513820ad488b8a9700de25d2075c063027602cc36587f51fb23ddc80382fb0b760c6c37592f114c102ce18a806500c603ec27780eb143229340fb80b281d703ec082806309de13b426693eb01d60ad2082c06301f613b44618a0281f703ec03a809780ca0cb437584f51406134408292f1012d041603182e121e6282a07dc065143201943c180b38632262a032c06300ca3f548b4810d02721344335912709da13bc05989c1081e269a059c06300ca3f5409c810d09a219ac89384ef09da1e0c43e930f01664bfc4ab40b3881e03aa032c65900c613340598a0309da48fc4f6806501f604240e1915b22be1ecc0d880fd8272049207dc0650cb202cc50180630da2445c9b68029181e0c02032c0630cb202cc501923f0da2252403292ff036e232440387f8816719643f784d10cd602cc43e894900ca1b2491e92ff0ffa18041c790510ae22352059c1890cb2018c15e802901663f9484e83bb22b604244f640eb83ee0c644ba40d5a0ea2ac2063c4ed062a0d2a031c0631496) (ReplayFast.packedGroup 6 0x13a427684f10052445c3858227035227d2029c5e1005b4fec363400b86ee18549b2801d06121afc01683150c2a178402984ed0d8e1ff43fa87ff0f121f147ec8707056613b418485e1040e2194430805b0052002c12d848127b6020c29085ff01aa0274197871b0b1a12ba02dc6150d7e0092029c3090d7e279c21d8025005100b60128029062a009e4f4909d13e5009605785f50a0a12f42678162803b4d94184804d00b6090c1bc802d094e00740299237004e0094079840900ce1992029c309009a016c1218379094e0074081866f25a628143328fef010e1e3409c80ef1f824dac2749006803b0c24052801d04ca1bdc0c4821d07f24d6200ec309003a090c1bc401d865a45240298349005a0c240268505014a1afc34183bd05ae038c204839d22e60a5c332801d00bd014e184804d014a06e402984090a261992029d32f00a5021e016832d010e0fe428281da80b70c24047402d8612016c026802d011f0ddc132405b86122814332868100b62664132405b80520c249fa87f51fb21ff43e2859120a606b41aa402d805a1ffc383802909e24052026c319080100b68508028801b00b40078187030a145c0928615061228ac003888700b612ac254808f0462494412e809312ee00343c9804c801b052c0a48147018a1944070800d14421c4468f9262811f001c0c38185008e05340a4863908ca0f740d84047800e016c026879305a500b60038047005a16fa02dcee91b4205ec66d40478a2e0494023805b042a2fcc09640898612042418e820080b7003c28b86150612001c1f99353009a09948a683bd0482038c03d822d0939013651881750d1a049c6704047800e00b60a681491fbe0b5a011c0070a2e1b8430a86f1024a0c242508b2d011e044c36d802304ca016c0238505015e00b2023c3090052042484e803913d100b62508309097a035c04a80ab09de00a2011c0070a2e1b8430a86f1024a0c242508b2d011e04e40dc8a2b094e011c0168023009a035c385805589e200a2026c30909d2141401485e121421fd47ec800b13564da44f3402380460ea41ba81950a0a07e2016c1790059011e0dc84a7022612840268401012e011c27c8bc70112015204bc51b0132035c105850503a613e2047c113094206e437883090e8e099402684a70802023c28d809901ae08440a9831f169a05cc615408f894206e402384f9124a2f1c02ac1530491011e1a392e303ce1a344bf4007814a01d404b80070a5a145a003c0cd008e025c00f808f017e000c19e8075014a02ec02a800716e62cfc0b78afe819b14e404b4047812e007c04780a5256e4b4c5aa8161074e011a05fc123256e02fa047c01f011e04a495b81e901d2021a047c09700ea007c052808f0006034400982db21924fc41b6827d01da02ec023816709821314587408f812e01d400f80a501be1abc19e80bb008e004c16d84c1011e12f4066836681d30cac94840df803e0d3404b8075014a14e40698183017603a428286ab01be18ac0b1827b04a9037e9af801304ae445c59681a2800f007c66a8b09039e1e4437e86970d421aac07b8ac3000e037c082c0890026051a06fcbcb15522c243c8871f08860e840b3820f020a139c1e991c2800f1e440a88006812f037c00f809702764adc15d85dc8277025c06f801f020f04640d540df80ea0294295851680eb037c7b0801f00ea1aac1d8808a812f007c0454075814a3d841c681430d82037c33384fb086a007c41f81a507d6025c083845707e601d2083c46b02f2059a06fcf61003e029405d940f05d2022a061cf6113f502ce20780288147028c07f83a28163246c9e3406388e6428a025c6fd011500a60098063031200a4205812a805304ac01485e105260c540c4804b1ec228cc09d87ef149e4f3401c83ff21be1ff43fd89a912b60c6c3e287bb26da4dc45244063802600a403180b1016602d618a822e816700a4058804b0166256c0f780df0bc2030c05a40b3805202c406f802f0165037e0258a3b14661c6409d8170816702c40258029007226a2058c04b016228cc0148293016606bc4ad40b3809602cc0ec89a88167012c18e92110bce290a058c04b147600a4038c31501f5018e0098029140a018c038818d06160b9c0588f7d00722692058c1250cde0a4c23f82470fe901c601480630276086411d803927a22692031ca050052018c10c803927a2268a031ca05145200a4185818d04e61bc4092866f094e11fc01c87fb13461eec0328a2d0d1d005e0bb80168097004c01483210b6e00a200bc1690266087c0ee801703360732021c66b094e4e34404880d0f761c1c34982df011605f4291401b8d660cf435c40139faa1b0c021911b1f52171c2ec801b09fe084c009401b80860c9400d8189052a43b41a985310161006e09e9375064a00dc11180710036052402583490a2e3bb46a782a91da5006e1118043027a0c94269829b00360a5487693750d86018c058c0530245018e031851680e3446c2e38043064a1b0c03881ab06a6057c59c407180860c9414a90ed027a134c9ba822310fe012c28b831080270c9416981d70025010e077804315ea012e0a48783064a134c0c3911b029a0a6c00d8445009612d41b7846480970c9401b83670195010e0778325052a1e0c8b4829b223601c42ec82030d12012c00d8a3d008602c406c828506ce))) (q (q (ReplayFast.packedGroup 6 0x14601892cf00a202ec79e80130176005c050812d1e821c84276865901c20242028c0bb00623cf400b80071e6e004c02a8017007a038c02684a706f100c62828031003202ec03c8051029a458c083808a80a301e40038f3700a2061c0078157040a064c2bb40519bea39042ee8baf02d6042c67f832b01a624b2018c0bb184e006428280c500ba01dc018805080ef017428281510116029c09b80d322460aec5f6405d8a0a055c05381be80a337d403c8e41175e05ac67f80d307ea04dc24b83bf014d00c65d7815d0de6022a00cc01901b205e40d9803102b211da018c0bb002e006406c81b31c8232bc04581530bba0aec5d640198176005c0288e4102fe0604045801907d232ba00cc0bb015a14f47a08135079605e42068f21003220bc0ef803100b901461e580bb02aa038c6af8553029637d40aa8d5f01ca0cec06e8b271e6e0fd408d81791e5e4744790403d89d202bc01e807b00ee34c402881d5006a02bc07f816702ca03d407789cd05b2007c8de403d83ee02bc274803d001e059c0b183d502023424028403d815e00f2051c6670a0a028a005c00b031d039e005844c81c7002c11740e180164c8206fc00b0221036e00581c08177002c05d40d780160e3206ac00b03c1027e005809e81a3002c0c840cd80160d12065c00b0e310316005829e817f002c82240b58016239a055c00b11c50296005894c813b002c4e7409b8016216a04cc00b13e1025e00589b0812b002c4ea40938016286a048c00b1525023e00585168113002c4fe4087801626f2042c00b14b5020e0058a8c80eb002c4c6406d801624ea035c00b12dd0196005896280b7002c4c340538016283a023c00b139500be0058a88804f002c19581c0802f004c00b802900a604ba00bc00b00b600bc503806511f219ac02385e700a6008400b84ef1fca009c3d382591ffa190418d87bb02d20d5414c822680cb036c029c00b005e004c503804700ca00bc009804700a6250a032c065082a23e2032c00b005e004c503805b023a019200ac00b0029016e0178017002627ca00ac007002900be02d802e80cb0234014405b80ca0cac02d4065862a011c2f3906f002e1dbc4d9405b862a011c83a87f51eee4e2418a80170ede25949b6818b14f617f4233402f801600bc18a80470bce005c2a188ff14ca2a0402d897900d6036c1758667023a12dc26f802920ea01942b883b70fea18bc2258365138a4a7486c827902b6173a035c00b062a011c2f3822f00ca062c9b489c480cb002c18a8293008e179c18d832b01ce271202dc05b008d00be00580470bce00bc47f8065010a25e2032c00b002e2a042178315008e179c2a180650cde19d447c8aa101b604749b68029138a0edc9b9844b0fe9019602385e70f3500be18a82930ce603c200bc00b002e00bc1798265008e179c364806511fe01bc4bc4065808e179c00b802f05e6019406d82650d921fd47bb8f4d0526292c01583212439019e195818a802f0194017801711f2196403384a300160c5402385e726d20ccc4e2936d1541019e0058a4b071a04fc27d843500ca00541a8923702963f7c8de8091038a1cca032c00b005e02d402fca4b0003002c000405b8bce0212017c00b008e004c2f38a070a8600bc113860500b623e4335805f03861904228880b100e250c828870507aa43cc0148785028604fc0e381eb0f920f341ca854e80bf070c906405b801600bc0098a070386016c06d89f710161f1411e405b8026011c06d85710ae60d541c38306805f00bc00580470026281c47c811700b609943a893e91285016e47c832b008e10540c5402f8016004c02380db00a600bc4a1405386323da43fe905103da16b41aa4047808e036c2f080530026016c13286c90fea3ddc0cc405b80b6014c00989ff280a29e202dc00b008e036c02985e1002627fc401802f137d014e0058a9a808f002c54d801313fe0a4c47c866b062a03c2000c0750001008e3828967075900768b28fa3212d003627887228017063400580090dee1bc4052800d00160c2435f8615131214543708513024a0074969804700a6008c66c4053a5a638640b58ddf01de1e8c187936b069a1e5c28285f70195011e4c485150612003437b8513003a4b4c30a86bf008e458c077830f03424daa023c04713121454184800b001a029437b86e10a261bc4092801d25a6076c0ae821b013614140148f510ffa1fd43c48f7700a602242f184a727b626ac7b589e680a7002c37889890a2604941848047001a1b8428a81db0dee029410d850500523d443fd87bb0ffa1f1427487470bc20bc49b8805300ca297c85a8a7a80a73d443fa8f77094e03ec367920312b9011e00689890a2a0c2437b86e10a2600749698023a7f205740b0929100d6003413c82b70eb500761fc8022801b002c00e81ff003a0fe4029801d001613d400486db0a2a0294289812506c2003c0c3818503120034023814b029205341128fdf08d1014e00e800b09ea002436d8515014a144c0928361030e061418486bf22c6156c036805b00be1e4c3cb8115148e014a02fc3610312277c0968797022a2a541c285830af603ec541405b87f20072029c721007220f200ec00b039622ea005ca050016090c092400b86ee4d9400e8309001605f4029831513d227cc84e8029222e14143858227035227fa029c31500a6) (ReplayFast.packedGroup 6 0xce0e781210312005c005802300221a2c07d808500d602d405584a504e23e72005c01100160cac13c82eb007e1fbc01380170032173c7cc815502b20d72005c00b149600cc2b880110fde005c00c80130bc200d411385ff065e4634014826903e500d60118039062a03ec043403380220184005c0130016008c04c8039012d002e00580190065002e23785e100460044018801700021b1c3fe87f50f8a3f640059117005242ac017804f26da020a005c5e108de00c400b86c70fea3d347ec80110002008c009811d005242ac0058c31010d008e01980490032011401a802327260a8c3fa8f4d00a200dc25989e680a300cc02480190546011401a85e100461cd452a801326da279c40189aa803313c400c4049802601244fb88070e0a008c02286652799012602280350bc2008c2fe80370642279c33283b4808b00cc0228035806a0c6c008867b0bc227dc40587c50cce12dc00d8571278d00d60248035006600a427880250df227da01ac04900a2004433384b7086614148b98463020203fc1b980350046004c01286651029012602880110cf6186402c80730cce12dc219850522e6118c08083730092028c054892500d101ce019802909e214343e292130ae20044030c667096e3e7a02cc0330022004c011826904fa09e413f80590f72016c3328571005213c4114405b86f6199c219850522e6436403087b880b3008c1a38665001101460199383005213c42fe80110a1a3d7c3e2842518150096191802480970bac00840458022146400040418fde005a01ec3551fae089a01dc4b7000d00ce00b80318fde0042002c0050021008e018801106461fbc0118016806300c433880330076001c01e83d7002d00f61ac8010807700cc018867100220f5c00b8189060500ce0188671011a00a4266803307ae142c00b4033881e023a018c08d0052004400982eb0cfa00c41aa8227065606ec7a186131fae0e2c01d810d006500c60088473002e0624025402389da1be408f4019807a00a2008c0190062008c0098011222e00a404680450186010401840458062008c00885fd003219ac214827900260624195936d26f200fc99c8354802300c4008866b0bfa10a400c8031004600449c788090f76202c3e285e1002608c40c483c506560ac47e980f88023008c00980310bfa1784022801106f24f343fe87f50f8a3d349c68051037a0c6c02c90a2808b004c018894b00830c842d98050804700c4020832300a2008c13485e110161f142fe8622808300c40128051100e1c149e68013062a089a012c0370642089a011c0310bfa178400c832300a2202c40488070ea61f143dd8705279a4e4c012866b00e6016c3c1803d0052023411e862300ee008c0228041048a07c47b0886c80ef00c401e8029011a1e0c00c83151ec221a2039c031064648c4028405b80620c8c02888070e0a4f349c98025241a0cc2011c26d04de14642c5822b07b2016c0398023274901ce0c4833d05721adc70183f903e9016e0c4808b0a6243f43468e14804b07f40188013004a016c0468029007a0daa02dc31513f501464fb80318bc2004c018805101264da404a4055808e4da40294051803202cc01880130bc200641e580510086015401c8f6121de033202ac0131ec243bc02a40518026178400c85fb0af6014490c8189267e0b7c186808a80a315ec2fd831508a9010e21b809c8063004c00c8189065600c4021936d222e09e401f8029069a069c16f82bf0f160d5418a897d02723d8454e80828087006400980310086014401440558112427404c4051802602fc0288f6100d613bc84e859d00ca43bc02d4051a79a1ff43fa8f7720a201440f782930eba451c7b0802e80a31d740294043881e0062018c0d5012500967b08018804716340c4851904de08ac2988e288033008c27480190176004c01285e10d8e1fd47a680311fc21fc425982a313f6143c0de403189d2178436387f51fb21414014905b09f60342012c02309d2006428280290bc61b1c05d8025027213a400b87ff0e0e14840be808b01b60aec0e440258272000c00783f9016d008e00c80430a1e00c405d8023040e1e0c05785f5007a09ec63e83f907ee308467d8025061e030404081491b7a207c6ae402380260064021850f002e014402a8023013e13b49e680b500d60176037802e804701545d8805d0966008c403405d80ba13b44fd405597620de405f938f100e3dbc02a805d8ba602c202ac321241a1e74198405181c60de43f880be808700c400c808f07aa01f405d801701c60de40268043017d00c602a8051003202ec237850f006203640bc820d07e60fe40d98f1f1e7e3cac79a805d0c922fa4077810480bb052c0aa8df31aba03940674051802e00a42f18019017601440be8187001e0bb402a846f0062307463e852107e60fe40c981b101921ec47958cfb1e7e3c7c0e8861d079e1ddc3e58787046608249f0405580a2006404783c3000e061c0d8845c80a300c405d801907f208e432482bb011500c601484f1002d006605d8017003231fc0188f3d00a200a41e98f21033a06c41d481e300e6061c2d88bed195e0aec130405180a202ec0188f3d003231fc61383cb00aa061400780130292002417681e5041e1c6c397805d22c62e9a02ec03d1ebe2e6202ac017195e0ebc2098167011601fc379811906a5)) (q (ReplayFast.packedGroup 5 0x24015801306f248f436485f90c0a1fd47a686d70636006c02b822680371964007c001001605dc00980930526002400b800f01ae04e41ff80750032000c6188094802b000401081b503f6085a008c001001605dc07340099496005432c801f003a004400a80130036250400480030052009455f401f8002002c00a8017002605dc00f80631fca008a00fc001002e005400f800b02ee4db4012915f0047039c014401f8002004400e8015002e03ac3358013004209643dd801f22b6047c03182270636053c14c401f900e1c14087401b803a004400a866b00260c6497f801b1f8d007600b801d09d60004003401d802e006400986650022005432c887d25fa4c3c00dc601007900560098017002a022405a801b003201ac02e8f6880370004009801501120c5405a8c310d96021c195802f031601bc03540158002001c00b84ed0026006c05f86cb0ffa414400a80a50022014c00b84ed003a190c80293990d1a120200dc001002a004c008800b0006089c00480290bda014c00d804302da433200dc001002e42843fe85ed028a13b401086030aea07ac8f78798802b01c400b40118002002c0bb8013001e004432c89fa80230004009800b02ee005c007865909da00441bc8003004a089c8af8ff501fa00a2008c017002600440db8025100e3f5c031400f8002002c0bb80170122024c00780fa8023005c08f81b7100d003e18a831901261e0c03a400b8002005c097802909e217b4005817d0059002e00081310002022c0998366801300040974007825e00a2002c0010255000e03380018016001400385ff0062005c276810f0ffa1f14004833104d60c649e480290a0a000401b80028003008c00485e100020152004c013000e2004004400780220104011800b000201b406f804701360044002866709da043c3cc806f0ae215cc113809d028219e400d90cd000d000e75980031dd500160098011000a1bf40008023001e021c01c8088801f017c00840098002002c011806d00720292002c0110076450400840018026002c01180bf0022003c002800100121bf428280148003001400780130016008c05f85e1002200a4018801709e21b343fa87ff1fb23ddc3838079003e009c09c82a50a420004044920300d5009e05e83f90539007e08581e90a22009a002ca4b0026002c01180bf000a003c2f0801100961ee42b8802704d209fc13e805b0052032c3668fb308e9003e00780130016008c05f8189002e0d8400886670f7212dc219857128020d94317833100a60abc7af802e801f004c0058023017e062400b8361001e05f42f08011003e00040478eb51d9e3bec019809f0d9d) (q (ReplayFast.packedGroup 4 0x1e1409c800101320a4c1ff80650032000c618809680030004003800f0876005a006c00b001e004c00b801b094e00540448315002200a42f6800c8037002c0098009002e02640388084802b002c0078013002e13b406382e127ce014a005c001002e002400581770056003c0098021003648fc00e86d71ffa0c6c190802506aa4cec9b680b92162199400a401d8002005c40387052142001a00dc001001605dc00b80090056006c01286d7100e1c1485080110051006e000800b02ee0024015800f00260084195801b002a02e40c5887d0ea248f43fa86011825006e00980090006013200ac0010012002c0bb802b0fce1f943828f4d1eaa1b22007c0010046003c00b800b02ee0024015801d002a051400c93ab003d0056000800f002e002c0bb8009037a48fc0098027002a006c4fd40278002003c004800b02ee008c015801306f248f430286c91272089c42b806f1391005600084fb001e002c0bb8009004600ac0098379004e1b243fa8f4d0dae0c6c01080152676065a013c001001e00240058177004600ac0098379247a18043648355130a245c0378aaa804700040078017001605dc00481bd247e17b42f3802910fa0004005817707aa2a1a00ec001001605dc0048017001e00ac00e80190006007e012913a803b0004007800b02ee) (ReplayFast.packedGroup 0 0x5002e0024009800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30615 : (runProg 6 (evenMask 217) (s30615,get4 s30615 0) p30615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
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
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h47 h62 h64 h78 h91 h94 h96 h103 h104 h106 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u26 Z2953 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s30615 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1067 117),Z5567,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2018 103),Z6638,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2817 53),(R Z7420 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4404,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1217 96),Z5822,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2221,(R Z6898 u47 47),Z2221,Z2221⟩,⟨(R u121 Z3037 121),(R Z7568 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4672,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1484,Z6094,Z1484,Z1484⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z7036 u64 64),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R Z3311 u126 126),(R Z7764 u94 94),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩,⟨⟨(R u15 Z767 15),(R Z5182 u114 114),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1793,(R Z6362 u94 94),Z1793,Z1793⟩,⟨Z2675,(R Z7201 u64 64),Z2675,Z2675⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4158,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1118,(R Z5674 u114 114),Z1118,Z1118⟩,⟨(R u104 Z2070 104),(R Z6700 u64 64),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z2881 u64 64),(R Z7451 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z253 u14 14),Z4494,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u26 Z1293 26),Z5846,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2241,Z6923,Z2241,Z2241⟩,⟨Z3090,(R Z7632 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u4 Z566 4),Z4712,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1569 15),Z6162,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),Z7086,(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨Z3380,(R (R Z7816 u47 47) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z5249,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u68 Z1848 68),Z6434,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2714 u114 114),(R Z7252 u94 94),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4222,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,(R Z5695 u114 114),Z1151,Z1151⟩,⟨(R u121 Z2126 121),Z6755,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R (R Z7487 u47 47) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4608,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1376 91),Z5962,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2279 106),(R Z6958 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7681 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z5107,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1641 96),Z6226,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2507,(R Z7127 u64 64),Z2507,Z2507⟩,⟨Z3471,(R (R Z7852 u47 47) u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z973 4),Z5294,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6492 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2738 117),(R (R Z7291 u47 47) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4385,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1178,Z5798,Z1178,Z1178⟩,⟨(R u106 Z2182 106),Z6820,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2943 121),(R Z7523 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z387,Z4640,Z387,Z387⟩,⟨(R u26 Z1409 26),(R Z6028 u64 64),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2344,(R Z6999 u94 94),Z2344,Z2344⟩,⟨Z3247,(R Z7727 u47 47),Z3247,Z3247⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5162,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1700 65),Z6302,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,(R Z7172 u64 64),Z2647,Z2647⟩,Z3583⟩,⟨⟨(R u68 Z1012 68),Z5528,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 Z1961 104),(R (R Z6560 u47 47) u94 94),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z7359 u47 47) u94 94),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,(R Z5572 u114 114),Z1079,Z1079⟩,⟨(R u103 Z2023 103),Z6646,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2834 117),Z7429,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4412,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1223 96),(R Z5827 u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2226,Z6903,Z2226,Z2226⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7585 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4682 u114 114),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1495 u94 94),Z6106,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u103 Z2429 103),Z7048,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3341,(R (R Z7768 u64 64) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5187,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u103 Z1802 103),Z6382,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2680,(R Z7212 u47 47),Z2680,Z2680⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4166 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,Z5680,Z1125,Z1125⟩,⟨(R u104 Z2076 104),(R Z6710 u64 64),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2893 104),(R Z7458 u47 47),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u78 Z263 78),Z4502,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u26 Z1300 26),(R Z5853 u114 114),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2259,Z6934,Z2259,Z2259⟩,⟨Z3094,(R Z7642 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z581 68),Z4720,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1583 96),Z6174,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2483,(R Z7094 u64 64),Z2483,Z2483⟩,⟨Z3388,(R Z7827 u47 47),Z3388,Z3388⟩⟩,⟨⟨Z940,Z5257,Z940,Z940⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z6448 u64 64),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R Z2718 u114 114),Z7260,(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4228,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1160,Z5701,Z1160,Z1160⟩,⟨(R u106 Z2166 106),Z6781,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2931 121),(R Z7502 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4618,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1381 91),Z5978,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2284 106),Z6973,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7687 u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z5111,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1651 96),Z6246,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7134 u47 47) u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3498⟩,⟨⟨(R u4 Z982 4),(R Z5300 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),Z6506,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2742 117),Z7302,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4389,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,(R Z5804 u114 114),Z1182,Z1182⟩,⟨(R u106 Z2186 106),(R Z6836 u47 47),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2999,(R (R Z7530 u64 64) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z401 1),Z4648,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6042,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2348,(R Z7006 u47 47),Z2348,Z2348⟩,⟨Z3260,(R Z7736 u94 94),Z3260,Z3260⟩⟩,⟨⟨(R u15 Z706 15),Z5167,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1734 u42 42),Z6318,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2661,Z7183,Z2661,Z2661⟩,Z3591⟩,⟨⟨Z1018,Z5552,Z1018,Z1018⟩,⟨(R u104 Z1965 104),Z6574,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2759 53),(R Z7367 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3907,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,Z5577,Z1093,Z1093⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z6680 u47 47),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7434 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4478,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1235,Z5834,Z1235,Z1235⟩,⟨Z2233,Z6908,Z2233,Z2233⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7594 u47 47) u94 94),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4692 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1499,Z6122,Z1499,Z1499⟩,⟨Z2439,(R Z7067 u64 64),Z2439,Z2439⟩,⟨Z3355,(R Z7790 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),Z5226,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R Z6398 u64 64),Z1815,Z1815⟩,⟨Z2697,Z7229,Z2697,Z2697⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4178,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,Z5684,Z1129,Z1129⟩,⟨(R u57 Z2102 57),Z6719,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u104 Z2899 104),(R Z7467 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z277,Z4590,Z277,Z277⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5859 u114 114),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R Z2268 u42 42),Z6941,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3098,(R Z7647 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z589 68),Z4728,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1590 91),(R Z6194 u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u104 Z2488 104),(R Z7108 u94 94),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3417,(R Z7832 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u91 Z948 91),Z5284,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z6456 u94 94),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2725 53),(R Z7269 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4238,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1165,Z5789,Z1165,Z1165⟩,⟨(R u106 Z2174 106),(R Z6790 u47 47),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2935 121),Z7510,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4626 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1387 91),Z5994,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z6982 u94 94),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3211,(R (R Z7696 u64 64) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z685 78),Z5130,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6278,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R Z2582 u58 58),(R Z7144 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3534⟩,⟨⟨(R u4 Z989 4),Z5307,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1933,Z6526,Z1933,Z1933⟩,⟨(R u117 Z2747 117),(R Z7319 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4394,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1198,Z5810,Z1198,Z1198⟩,⟨Z2198,(R (R Z6845 u47 47) u94 94),Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z7545 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4656,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1439 96),Z6058,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u62 Z2362 62),Z7018,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u96 Z3297 96),(R (R Z7740 u64 64) u94 94),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u15 Z711 15),(R Z5172 u114 114),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u106 Z1743 106),(R Z6338 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2666,Z7190,Z2666,Z2666⟩,Z3613⟩,⟨⟨(R u53 Z1038 53),Z5558,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6598 u64 64),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u117 Z2782 117),(R Z7392 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,Z5583,Z1105,Z1105⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z6692 u47 47),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7444 u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z225,Z4486,Z225,Z225⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5840 u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2237,(R Z6914 u47 47),Z2237,Z2237⟩,⟨Z3085,(R Z7626 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u4 Z560 4),Z4700,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u62 (R u26 Z1518 26) 62),Z6138,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,⟨Z2454,(R Z7079 u47 47),Z2454,Z2454⟩,⟨Z3373,(R Z7796 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z864,Z5230,Z864,Z864⟩,⟨(R u4 Z1828 4),Z6414,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,Z7239,Z2701,Z2701⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4206,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,Z5690,Z1137,Z1137⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6730 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u104 Z2904 104),(R Z7482 u64 64),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4598 u114 114),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u91 Z1372 91),Z5867,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2272 106),(R Z6945 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3102,(R (R Z7651 u64 64) u94 94),Z3102,Z3102⟩⟩,⟨⟨Z599,Z5070,Z599,Z599⟩,⟨(R u96 Z1637 96),Z6214,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u104 Z2497 104),Z7119,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3424,(R Z7848 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u91 Z958 91),Z5288,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6478,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2731 53),(R Z7286 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4250,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1174,Z5793,Z1174,Z1174⟩,⟨(R u106 Z2178 106),(R Z6803 u47 47),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2939 121),Z7518,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4634,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u91 Z1391 91),Z6014,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2325,(R Z6992 u94 94),Z2325,Z2325⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7711 u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z693 78),Z5135,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u1 Z1663 1),(R Z6290 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R Z7166 u64 64),Z2634,Z2634⟩,Z3550⟩,⟨⟨(R u68 Z1004 68),Z5524,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1948 u40 40),(R Z6542 u94 94),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2751 117),(R Z7343 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4400 u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1210 96),(R Z5817 u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2215 u47 47),(R Z6877 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3027 121),(R Z7563 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z436,Z4662,Z436,Z436⟩,⟨(R Z1470 u61 61),Z6082,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u106 Z2379 106),(R Z7031 u47 47),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3307,(R Z7759 u94 94),Z3307,Z3307⟩⟩,⟨⟨(R u15 Z719 15),Z5177,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1787 u39 39),(R Z6348 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2670,Z7197,Z2670,Z2670⟩,Z3635⟩,⟨⟨(R u117 Z1059 117),Z5562,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z6618 u47 47),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2806,(R Z7401 u94 94),Z2806,Z2806⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1069 117),Z5568,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2020 103),Z6640,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2819 53),(R Z7422 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4406,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1219 96),(R Z5823 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2222,(R Z6900 u64 64),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7575 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z493,(R Z4674 u114 114),Z493,Z493⟩,⟨Z1485,(R Z6098 u64 64),Z1485,Z1485⟩,⟨(R u78 Z2389 78),Z7038,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3317,(R (R Z7765 u64 64) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5183,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u103 Z1796 103),Z6366,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2677,Z7204,Z2677,Z2677⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4160,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,Z5676,Z1121,Z1121⟩,⟨(R u104 Z2071 104),(R Z6702 u47 47),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R Z7452 u64 64) u94 94),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z4496,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u26 Z1294 26),Z5847,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2242,Z6927,Z2242,Z2242⟩,⟨Z3091,(R Z7633 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u68 Z574 68),Z4717,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1573 15),(R Z6166 u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),Z7090,(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨Z3382,(R Z7817 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z5250,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6440 u47 47),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R Z2715 u114 114),(R Z7253 u94 94),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4223,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1152,(R Z5697 u114 114),Z1152,Z1152⟩,⟨(R u121 Z2128 121),(R Z6761 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R Z7488 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4610,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1377 91),Z5966,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2280 106),(R Z6968 u47 47),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7682 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z634 78),Z5108,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1642 96),(R Z6230 u64 64),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7128 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3472⟩,⟨⟨(R u4 Z976 4),Z5295,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6494 u94 94),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2739 117),(R Z7292 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4386,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1179,Z5799,Z1179,Z1179⟩,⟨(R u106 Z2183 106),Z6825,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2944 121),(R Z7526 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4645,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u26 Z1410 26),Z6030,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2345,(R (R Z7000 u64 64) u94 94),Z2345,Z2345⟩,⟨Z3257,(R Z7729 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5164,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1706,Z6306,Z1706,Z1706⟩,⟨Z2649,Z7173,Z2649,Z2649⟩,Z3585⟩,⟨⟨(R u68 Z1013 68),Z5529,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 Z1962 104),(R Z6562 u94 94),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2756 53),(R Z7360 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1087,(R Z5573 u114 114),Z1087,Z1087⟩,⟨(R u103 Z2029 103),(R Z6650 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7430,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4418,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1226 96),Z5828,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2228,Z6905,Z2228,Z2228⟩,⟨Z3052,Z7586,Z3052,Z3052⟩⟩,⟨⟨(R Z541 u79 79),(R Z4689 u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1496 u94 94),Z6110,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u103 Z2432 103),(R Z7050 u47 47),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3351,(R Z7779 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z5189,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1803 103),Z6386,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2683,(R Z7214 u64 64),Z2683,Z2683⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4168 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),(R Z5681 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2082 104),Z6714,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u104 Z2895 104),Z7459,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u78 Z268 78),Z4504,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u26 Z1302 26),(R Z5854 u114 114),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2261,Z6935,Z2261,Z2261⟩,⟨Z3095,(R Z7643 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z583 68),Z4725,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6178,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u104 Z2485 104),(R Z7104 u47 47),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3412,(R Z7829 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z941 u27 27),Z5277,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1859 68),Z6450,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),Z7261,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4230 u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,Z5702,Z1161,Z1161⟩,⟨(R u106 Z2169 106),(R Z6783 u94 94),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2932 121),Z7503,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4620,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1384 91),Z5982,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2293,Z6977,Z2293,Z2293⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z7688 u94 94),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z5112,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1652 96),Z6262,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7136 u64 64) u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3501⟩,⟨⟨(R u4 Z984 4),(R Z5302 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z6514,Z1924,Z1924⟩,⟨(R u117 Z2743 117),(R Z7304 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4390,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1186,(R Z5806 u114 114),Z1186,Z1186⟩,⟨(R u106 Z2187 106),(R Z6838 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3000 57),Z7534,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4650 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6046,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2350,(R Z7008 u64 64),Z2350,Z2350⟩,⟨Z3261,(R Z7737 u94 94),Z3261,Z3261⟩⟩,⟨⟨(R u15 Z707 15),Z5168,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1736 u42 42),Z6322,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2662,(R Z7185 u47 47),Z2662,Z2662⟩,Z3594⟩,⟨⟨Z1023,Z5554,Z1023,Z1023⟩,⟨(R u104 Z1966 104),Z6582,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2760 53),(R Z7369 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3970,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,Z5578,Z1098,Z1098⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6682,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u117 Z2845 117),Z7435,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4480,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5836,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2234,Z6910,Z2234,Z2234⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7596 u64 64) u94 94),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4694,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u26 Z1505 26),Z6126,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u103 Z2441 103),Z7068,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3357,(R Z7791 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z5227,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z6400 u64 64),Z1818,Z1818⟩,⟨Z2698,(R Z7235 u47 47),Z2698,Z2698⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4186,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1132,Z5686,Z1132,Z1132⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6721 u94 94),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2900,(R Z7471 u47 47),Z2900,Z2900⟩⟩,⟨⟨Z281,Z4592,Z281,Z281⟩,⟨(R (R u26 Z1313 26) u58 58),(R Z5861 u114 114),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨(R u106 Z2269 106),Z6942,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3099,(R Z7648 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u68 Z590 68),Z5059,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1592 91),Z6198,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u104 Z2489 104),(R Z7115 u47 47),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3418,(R Z7843 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u91 Z952 91),Z5285,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1864 68),Z6458,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),(R Z7275 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4240,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1166,(R Z5790 u114 114),Z1166,Z1166⟩,⟨(R u106 Z2175 106),(R Z6792 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2936 121),(R Z7511 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4628 u114 114),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u91 Z1388 91),Z5998,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6983,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7702 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z5131,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6282 u47 47),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2585 u58 58),(R Z7149 u47 47),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3540⟩,⟨⟨(R u4 Z990 4),Z5309,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1942,(R Z6530 u64 64),Z1942,Z1942⟩,⟨(R u117 Z2748 117),(R Z7329 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4395,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1203 u32 32),Z5811,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2210 u47 47),(R (R Z6847 u64 64) u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3011 57),(R Z7549 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4658,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z6062 u94 94),Z1447,Z1447⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7021 u64 64),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3298,(R (R Z7745 u47 47) u94 94),Z3298,Z3298⟩⟩,⟨⟨(R u15 Z713 15),Z5173,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u106 Z1749 106),(R Z6340 u47 47),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2667,Z7191,Z2667,Z2667⟩,Z3620⟩,⟨⟨(R u117 Z1053 117),Z5559,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6602,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u117 Z2783 117),(R Z7394 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z5585,Z1108,Z1108⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6694,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2859,(R Z7448 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z228,Z4488,Z228,Z228⟩,⟨(R u121 Z1279 121),(R Z5842 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,(R Z6916 u64 64),Z2238,Z2238⟩,⟨Z3086,(R Z7627 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z561 4),Z4706,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1553,Z6142,Z1553,Z1553⟩,⟨Z2467,(R Z7081 u64 64),Z2467,Z2467⟩,⟨Z3375,(R Z7811 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u26 Z882 26),Z5231,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u4 Z1833 4),Z6418,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2709,(R Z7245 u47 47),Z2709,Z2709⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4208,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1138,Z5692,Z1138,Z1138⟩,⟨(R u121 Z2121 121),(R Z6738 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2905 104),(R Z7483 u47 47),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u103 Z323 103),Z4602,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u91 Z1373 91),Z5870,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2274,(R Z6949 u94 94),Z2274,Z2274⟩,⟨Z3103,(R Z7659 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u15 Z615 15),Z5072,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1638 96),Z6218,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u104 Z2498 104),Z7123,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3425,(R Z7849 u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u91 Z961 91),Z5289,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1903 117),(R Z6482 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),(R Z7287 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4251,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1175,Z5795,Z1175,Z1175⟩,⟨(R u106 Z2179 106),(R Z6805 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2940 121),Z7520,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4636,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1392 91),(R Z6018 u47 47),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2334,(R Z6996 u94 94),Z2334,Z2334⟩,⟨Z3243,(R Z7715 u47 47),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z696 78),Z5137,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1689 65),(R Z6292 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z7167 u47 47),Z2635,Z2635⟩,Z3566⟩,⟨⟨(R u68 Z1006 68),Z5525,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1950 u40 40),(R Z6550 u94 94),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2752 117),(R Z7350 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4401,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1212,Z5818,Z1212,Z1212⟩,⟨Z2216,(R Z6878 u47 47),Z2216,Z2216⟩,⟨(R u121 Z3028 121),(R (R Z7565 u47 47) u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z440,Z4664,Z440,Z440⟩,⟨(R Z1471 u61 61),Z6086,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7033 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u96 Z3308 96),(R (R Z7760 u47 47) u94 94),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u15 Z722 15),(R Z5178 u114 114),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1788 u39 39),Z6350,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2671,Z7198,Z2671,Z2671⟩,Z3637⟩,⟨⟨(R u117 Z1062 117),Z5563,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6622,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u53 Z2807 53),Z7402,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1070,Z5569,Z1070,Z1070⟩,⟨(R u103 Z2021 103),(R Z6642 u47 47),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2821 53),(R Z7424 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4408,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1221,(R Z5824 u114 114),Z1221,Z1221⟩,⟨Z2224,Z6901,Z2224,Z2224⟩,⟨(R u121 Z3039 121),Z7576,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4676 u114 114),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1487,(R Z6100 u64 64),Z1487,Z1487⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7042,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3331,(R (R Z7766 u47 47) u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5184,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u103 Z1797 103),Z6370,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2678,(R Z7205 u94 94),Z2678,Z2678⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4162,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1123 u94 94),Z5677,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2072 104),(R (R Z6706 u47 47) u64 64),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z2885 u40 40) u64 64),Z7456,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z256 78),Z4498,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u26 Z1296 26),Z5849,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2247,(R Z6929 u47 47),Z2247,Z2247⟩,⟨Z3092,(R Z7640 u47 47),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z577 68),Z4718,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z6168 u64 64),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R Z2480 u40 40) u64 64),Z7091,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3384,(R Z7824 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z5251,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u68 Z1853 68),Z6442,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2716 u114 114),(R (R Z7254 u47 47) u94 94),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4224,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1155,Z5698,Z1155,Z1155⟩,⟨(R u106 Z2163 106),(R Z6763 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z7500 u64 64),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u4 Z340 4),Z4611,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1378 91),Z5970,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2281 106),(R Z6970 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u62 Z3178 62),(R Z7684 u64 64),(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨(R u78 Z635 78),(R Z5109 u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1649 96),(R Z6232 u64 64),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7132 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3488⟩,⟨⟨(R u4 Z978 4),Z5297,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6498,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2740 117),(R Z7297 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4387,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1180,Z5801,Z1180,Z1180⟩,⟨(R u106 Z2184 106),(R Z6826 u47 47),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2945 121),(R Z7527 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4646,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6034,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2346,Z7004,Z2346,Z2346⟩,⟨Z3258,(R (R Z7731 u47 47) u64 64),Z3258,Z3258⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5165,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1712,(R Z6310 u94 94),Z1712,Z1712⟩,⟨Z2658,(R Z7178 u94 94),Z2658,Z2658⟩,Z3586⟩,⟨⟨(R u68 Z1015 68),Z5531,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z1963 104),(R (R Z6566 u64 64) u94 94),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2757 53),(R (R Z7361 u64 64) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R Z5574 u114 114),Z1088,Z1088⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z6652 u64 64),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u117 Z2836 117),(R Z7431 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4419,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1228 96),Z5831,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2230,Z6906,Z2230,Z2230⟩,⟨Z3072,(R Z7587 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z546,(R Z4690 u114 114),Z546,Z546⟩,⟨(R Z1497 u94 94),Z6114,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u103 Z2435 103),(R Z7052 u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3352,Z7780,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),Z5191,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z6390 u47 47),Z1805,Z1805⟩,⟨Z2684,(R Z7226 u64 64),Z2684,Z2684⟩,Z3718⟩⟩,⟨⟨⟨Z35,Z4170,Z35,Z35⟩,⟨(R Z1127 u94 94),Z5682,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z6716,Z2083,Z2083⟩,⟨(R u104 Z2897 104),(R Z7460 u64 64),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u78 Z269 78),Z4510,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u26 Z1305 26),(R Z5856 u114 114),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2264 u42 42),(R Z6936 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3096,(R Z7644 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z586 68),Z4726,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6182,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2486,(R Z7106 u64 64),Z2486,Z2486⟩,⟨Z3413,(R Z7830 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R Z942 u27 27),Z5278,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1860 68),(R Z6453 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),(R Z7262 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4234,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1162,Z5704,Z1162,Z1162⟩,⟨(R u106 Z2171 106),Z6784,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2933 121),Z7508,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4622,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1385 91),Z5986,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2295,(R Z6979 u47 47),Z2295,Z2295⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7693 u94 94),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z5114,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6266,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2576,Z7140,Z2576,Z2576⟩,Z3505⟩,⟨⟨(R u4 Z986 4),Z5303,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1929,Z6518,Z1929,Z1929⟩,⟨(R u117 Z2744 117),(R Z7306 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4391,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1189,Z5807,Z1189,Z1189⟩,⟨(R u106 Z2188 106),(R Z6839 u94 94),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3001 57),(R Z7536 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4652 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1429 91),Z6050,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u62 Z2351 62),(R Z7013 u47 47),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3263,(R (R Z7738 u47 47) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z708 15),Z5169,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1738 u42 42),Z6330,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2663,Z7186,Z2663,Z2663⟩,Z3595⟩,⟨⟨(R u53 Z1027 53),Z5555,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1975,(R Z6590 u47 47),Z1975,Z1975⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7380 u47 47),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,Z5580,Z1101,Z1101⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z6686 u64 64),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7441 u47 47),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4482,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5838 u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2235,Z6912,Z2235,Z2235⟩,⟨Z3083,(R Z7602 u47 47),Z3083,Z3083⟩⟩,⟨⟨(R u4 Z555 4),Z4698,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u62 (R u26 Z1507 26) 62),(R Z6130 u94 94),(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,⟨(R u103 Z2444 103),Z7071,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3359,(R Z7793 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z854 65),Z5228,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),Z6402,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2699,(R Z7237 u64 64),Z2699,Z2699⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4188,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,(R Z5687 u114 114),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6722,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u104 Z2901 104),(R Z7473 u64 64),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z304 u39 39),Z4594,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u91 Z1368 91),Z5863,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2270 106),(R Z6943 u47 47),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3100,(R (R Z7649 u47 47) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u68 Z592 68),(R Z5067 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1594,Z6202,Z1594,Z1594⟩,⟨Z2493,(R Z7117 u64 64),Z2493,Z2493⟩,⟨Z3420,(R Z7845 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u91 Z954 91),(R Z5286 u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1871,Z6462,Z1871,Z1871⟩,⟨(R u53 Z2728 53),(R Z7277 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4242,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1169,Z5791,Z1169,Z1169⟩,⟨(R u106 Z2176 106),(R Z6796 u94 94),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2937 121),(R Z7512 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4630,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1389 91),Z6002,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2320 u61 61),(R Z6989 u47 47),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7704 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z5132 u114 114),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1657 96),(R Z6284 u47 47),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2613,(R Z7151 u64 64),Z2613,Z2613⟩,Z3546⟩,⟨⟨(R u68 Z999 68),Z5311,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1945 u40 40),(R Z6532 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2749 117),(R Z7333 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4396,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1207 u32 32),Z5813,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2212 u47 47),(R Z6860 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3013 57),(R Z7560 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4659,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1450,Z6070,Z1450,Z1450⟩,⟨(R u106 Z2375 106),Z7027,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u96 Z3299 96),(R (R Z7747 u64 64) u94 94),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u15 Z716 15),Z5174,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1761 u114 114),Z6342,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2668,(R Z7192 u94 94),Z2668,Z2668⟩,Z3632⟩,⟨⟨(R u117 Z1056 117),(R Z5560 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6610,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u117 Z2789 117),(R (R Z7396 u47 47) u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4144,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z5672,Z1114,Z1114⟩,⟨(R u104 Z2067 104),(R Z6697 u64 64),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2866,(R Z7449 u94 94),Z2866,Z2866⟩⟩,⟨⟨(R Z249 u14 14),(R Z4490 u114 114),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1280 121),Z5843,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z6917,Z2239,Z2239⟩,⟨Z3088,(R Z7629 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z563 4),Z4708,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1567 15),(R Z6158 u47 47),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),Z7083,(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨Z3376,(R Z7812 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z887,Z5232,Z887,Z887⟩,⟨(R u4 Z1834 4),Z6422,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2710,(R Z7247 u64 64),Z2710,Z2710⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4218,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R Z5693 u114 114),Z1146,Z1146⟩,⟨(R u121 Z2123 121),(R Z6745 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2907,(R Z7485 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z328 u79 79),Z4604,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1374 91),Z5954,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2276,Z6950,Z2276,Z2276⟩,⟨Z3104,(R Z7666 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u78 Z631 78),Z5103,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1639 96),(R Z6222 u47 47),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u104 Z2500 104),Z7124,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3427,(R (R Z7850 u47 47) u64 64),Z3427,Z3427⟩⟩,⟨⟨Z966,Z5291,Z966,Z966⟩,⟨(R u117 Z1905 117),Z6486,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7289 u64 64),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4374,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1176,(R Z5796 u114 114),Z1176,Z1176⟩,⟨(R u106 Z2180 106),(R Z6815 u47 47),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2941 121),(R Z7521 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4638,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u91 Z1393 91),Z6022,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,(R Z6997 u94 94),Z2336,Z2336⟩,⟨Z3244,(R Z7717 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5157,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1692 65),Z6294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,(R Z7169 u64 64),Z2639,Z2639⟩,Z3568⟩,⟨⟨(R u68 Z1008 68),(R Z5526 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 Z1951 104),(R Z6554 u94 94),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2753,(R Z7352 u64 64),Z2753,Z2753⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4402,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1213 96),Z5819,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2219,(R Z6880 u64 64),Z2219,Z2219⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7566 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4670,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1472 u61 61),(R Z6090 u47 47),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u78 Z2383 78),(R Z7034 u47 47),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u96 Z3309 96),(R (R Z7762 u64 64) u94 94),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨Z758,(R Z5179 u114 114),Z758,Z758⟩,⟨Z1789,Z6354,Z1789,Z1789⟩,⟨Z2672,(R Z7199 u47 47),Z2672,Z2672⟩,Z3641⟩,⟨⟨(R u117 Z1064 117),Z5565,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2014 103),(R Z6626 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2808 53),(R Z7408 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,Z5571,Z1076,Z1076⟩,⟨(R u103 Z2022 103),(R Z6644 u47 47),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2833 117),Z7425,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4410,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1222 96),(R Z5825 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2225,Z6902,Z2225,Z2225⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7577 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4678 u114 114),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1490,Z6102,Z1490,Z1490⟩,⟨Z2428,(R Z7043 u94 94),Z2428,Z2428⟩,⟨Z3337,(R (R (R Z7767 u47 47) u64 64) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5186,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1799,Z6374,Z1799,Z1799⟩,⟨Z2679,Z7206,Z2679,Z2679⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4164,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u94 94),Z5679,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2073 104),(R (R Z6708 u47 47) u64 64),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2891 104),Z7457,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u78 Z262 78),Z4500,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u26 Z1299 26),Z5851,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2248,(R Z6931 u64 64),Z2248,Z2248⟩,⟨Z3093,Z7641,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z580 68),Z4719,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1581 96),Z6170,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u104 Z2482 104),(R Z7092 u47 47),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3385,(R Z7826 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z917,Z5254,Z917,Z917⟩,⟨(R u68 Z1854 68),(R Z6446 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2717,(R (R Z7256 u64 64) u94 94),Z2717,Z2717⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4226,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,Z5699,Z1158,Z1158⟩,⟨(R u106 Z2164 106),Z6779,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2930 121),Z7501,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4612,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1379 91),Z5974,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2282 106),(R Z6972 u94 94),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R Z7686 u47 47) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z651 u79 79),Z5110,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1650 96),Z6234,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7133 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩,⟨⟨(R u4 Z980 4),(R Z5298 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),Z6502,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z7298,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4388,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1181,(R Z5802 u114 114),Z1181,Z1181⟩,⟨(R u106 Z2185 106),(R Z6828 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7528 u47 47) u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4647,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6038,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2347,Z7005,Z2347,Z2347⟩,⟨Z3259,(R Z7732 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5166 u114 114),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1724,Z6314,Z1724,Z1724⟩,⟨Z2660,Z7179,Z2660,Z2660⟩,Z3589⟩,⟨⟨(R u68 Z1016 68),Z5551,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z1964 104),(R (R Z6568 u64 64) u94 94),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7365,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1090,(R Z5576 u114 114),Z1090,Z1090⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6674,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u117 Z2843 117),(R Z7433 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4420,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1231,Z5832,Z1231,Z1231⟩,⟨Z2232,(R Z6907 u94 94),Z2232,Z2232⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7593 u94 94),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4691 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1498 u94 94),Z6118,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u103 Z2438 103),(R Z7065 u47 47),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3353,(R Z7788 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),Z5223,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1808 103),Z6394,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2691,(R Z7228 u94 94),Z2691,Z2691⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4174,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1128 u94 94),Z5683,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),Z6717,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2898,(R Z7465 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z274 78),Z4512,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z5857 u114 114),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R Z2266 u42 42),Z6937,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3097,(R Z7645 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z587 68),Z4727,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1588 96),Z6190,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2487,Z7107,Z2487,Z2487⟩,⟨Z3415,(R (R Z7831 u47 47) u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u91 Z945 91),Z5282,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z6454 u94 94),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2724 53),(R Z7264 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4236,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1163,Z5706,Z1163,Z1163⟩,⟨(R u106 Z2173 106),Z6789,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2934 121),(R Z7509 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4624,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1386 91),(R Z5990 u94 94),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z6981 u64 64),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R u62 (R (R Z3183 u58 58) u61 61) 62),(R (R Z7694 u47 47) u94 94),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩,⟨⟨(R u78 Z683 78),Z5129,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6274,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R Z2581 u58 58),(R Z7142 u47 47),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3531⟩,⟨⟨(R u4 Z987 4),Z5306,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,(R Z6524 u47 47),Z1931,Z1931⟩,⟨(R u117 Z2745 117),(R Z7317 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4392,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1192,Z5808,Z1192,Z1192⟩,⟨Z2189,(R Z6844 u94 94),Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R Z7538 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4654,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1438 96),Z6054,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u62 Z2356 62),(R Z7015 u64 64),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3296,(R Z7739 u94 94),Z3296,Z3296⟩⟩,⟨⟨(R u15 Z710 15),Z5171,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u106 Z1740 106),Z6334,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2665,(R Z7187 u64 64),Z2665,Z2665⟩,Z3596⟩,⟨⟨(R u53 Z1032 53),Z5556,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 (R u103 Z2005 103) 104),(R Z6592 u47 47),(R u104 (R u103 Z2005 103) 104),(R u104 (R u103 Z2005 103) 104)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7391 u64 64),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4134,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,Z5581,Z1103,Z1103⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z6688 u64 64),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u117 Z2847 117),(R Z7443 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4484,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5839 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2236,Z6913,Z2236,Z2236⟩,⟨Z3084,(R Z7615 u47 47),Z3084,Z3084⟩⟩,⟨⟨(R u4 Z557 4),Z4699,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u62 Z1509 62),Z6134,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2450 u79 79),(R Z7072 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3372,(R (R Z7795 u47 47) u64 64),Z3372,Z3372⟩⟩,⟨⟨Z859,(R Z5229 u114 114),Z859,Z859⟩,⟨(R u4 Z1827 4),Z6406,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,(R Z7238 u94 94),Z2700,Z2700⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4198,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,Z5689,Z1135,Z1135⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6728 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u104 Z2902 104),(R Z7480 u47 47),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z310,Z4596,Z310,Z310⟩,⟨(R u91 Z1370 91),Z5865,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2271 106),Z6944,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3101,(R Z7650 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z595,Z5069,Z595,Z595⟩,⟨(R u91 Z1597 91),Z6206,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u104 Z2494 104),(R Z7118 u94 94),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3422,(R (R Z7847 u47 47) u64 64),Z3422,Z3422⟩⟩,⟨⟨Z956,Z5287,Z956,Z956⟩,⟨(R u53 Z1879 53),Z6474,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z7283,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4243,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1172,Z5792,Z1172,Z1172⟩,⟨(R u106 Z2177 106),Z6797,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2938 121),Z7513,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4632,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1390 91),Z6010,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6991 u64 64),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7709 u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z5134,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6286,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2623,(R Z7155 u47 47),Z2623,Z2623⟩,Z3548⟩,⟨⟨(R u68 Z1002 68),Z5523,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1946 u40 40),(R Z6538 u94 94),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2750 117),(R Z7342 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4398 u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1208 u32 32),Z5815,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2214 u47 47),(R Z6875 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3026 121),(R Z7561 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4660,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u61 61),Z6074,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u78 Z2378 78),(R Z7030 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u96 Z3300 96),(R (R Z7753 u64 64) u94 94),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u15 Z717 15),Z5175,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1765,(R Z6346 u64 64),Z1765,Z1765⟩,⟨Z2669,Z7193,Z2669,Z2669⟩,Z3633⟩,⟨⟨(R u117 Z1058 117),Z5561,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6614,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R (R Z2805 u114 114) u126 126),Z7400,(R (R Z2805 u114 114) u126 126),(R (R Z2805 u114 114) u126 126)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,Z5673,Z1115,Z1115⟩,⟨(R u104 Z2068 104),(R Z6698 u64 64),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z7450 u47 47) u94 94),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4492 u114 114),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u26 Z1290 26),Z5844,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2240,(R Z6922 u94 94),Z2240,Z2240⟩,⟨Z3089,(R (R Z7631 u47 47) u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u4 Z564 4),Z4710,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1568,(R Z6160 u47 47),Z1568,Z1568⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7085 u94 94),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3378,(R Z7814 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R Z911 u90 90),Z5234,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1838 4),Z6430,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2713 u114 114),(R Z7248 u94 94),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3732⟩⟩,⟨⟨⟨Z88,Z4220,Z88,Z88⟩,⟨Z1149,(R Z5694 u114 114),Z1149,Z1149⟩,⟨(R u121 Z2125 121),(R Z6747 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R Z7486 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z334,Z4606,Z334,Z334⟩,⟨(R u91 Z1375 91),Z5958,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2278,(R Z6956 u47 47),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7672 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z632 78),Z5106,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1640 96),(R Z6224 u47 47),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2503,(R Z7125 u47 47),Z2503,Z2503⟩,⟨Z3470,(R Z7851 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z970,(R Z5292 u114 114),Z970,Z970⟩,⟨(R u117 Z1907 117),(R Z6490 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),(R Z7290 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4376,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1177,Z5797,Z1177,Z1177⟩,⟨(R u106 Z2181 106),(R Z6819 u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2942 121),(R Z7522 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4639,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1394,(R Z6026 u64 64),Z1394,Z1394⟩,⟨Z2342,(R (R Z6998 u47 47) u94 94),Z2342,Z2342⟩,⟨Z3245,(R Z7726 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z700 78),(R Z5159 u114 114),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1698 65),Z6298,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R (R Z7171 u47 47) u64 64),Z2646,Z2646⟩,Z3582⟩,⟨⟨(R u68 Z1010 68),Z5527,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 Z1954 104),(R (R Z6558 u47 47) u94 94),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2754 53),(R Z7353 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3837⟩⟩,⟨⟨⟨Z175,Z4403,Z175,Z175⟩,⟨(R u96 Z1216 96),Z5820,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2220,(R (R Z6882 u47 47) u64 64),Z2220,Z2220⟩,⟨(R u121 Z3036 121),Z7567,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4671,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1473 u61 61),(R Z6092 u47 47),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u106 Z2385 106),(R (R Z7035 u47 47) u64 64),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u96 Z3310 96),(R (R Z7763 u47 47) u94 94),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R u15 Z765 15),(R Z5180 u114 114),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1790 u39 39),Z6358,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2674,Z7200,Z2674,Z2674⟩,Z3642⟩,⟨⟨(R u117 Z1065 117),(R Z5566 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2016 103),Z6634,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2810 53),(R Z7410 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30615 ok30615)
