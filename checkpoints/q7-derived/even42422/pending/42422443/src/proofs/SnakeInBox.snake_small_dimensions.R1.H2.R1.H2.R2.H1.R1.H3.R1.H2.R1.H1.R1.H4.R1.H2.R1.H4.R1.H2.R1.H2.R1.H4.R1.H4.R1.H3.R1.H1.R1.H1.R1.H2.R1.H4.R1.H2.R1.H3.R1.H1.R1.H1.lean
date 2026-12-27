import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s33315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 140752253354076) (lf 57349)) (node (lf 6641602578041397330052) (lf 900815592314437678) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744817) (lf 810731503327019032) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927751) (lf 864793389479493690) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205152083657170948) (lf 3547567) (lf 8117450201319434911804) (lf 9740205152083657170948)) (node (lf 129754184655012) (lf 954873081494143048) (lf 129754184655012) (lf 129754184655012)) (node (lf 876635) (lf 9150449837458353291292) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 1144052852273938528) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 1135033563021803622) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 1035914783230836766) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114357) (lf 1112510066051481648) (lf 16712114357) (lf 16712114357))) (node (node (lf 120956816408724) (lf 954870333855924252) (lf 120956816408724) (lf 120956816408724)) (node (lf 35738222026797) (lf 95667176210478) (lf 35738222026797) (lf 35738222026797)) (node (lf 138553297944732) (lf 6641611587432091074604) (lf 138553297944732) (lf 138553297944732)) (node (lf 139104664395965) (lf 120955809267726) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1204359) (lf 3227927) (lf 8117459183229922230286) (lf 1204359)) (node (lf 15503581351) (lf 98965375418420) (lf 15503581351) (lf 15503581351)) (node (lf 1728707) (lf 9297870667660967264284) (lf 1728707) (lf 1728707)) (node (lf 7584145449) (lf 1135012667535917120) (lf 7584145449) (lf 7584145449))) (node (node (lf 1269899) (lf 3260747) (lf 8707854103567829532742) (lf 1269899)) (node (lf 131403384938639) (lf 1026937276360065108) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449862223) (lf 9371909845535072895004) (lf 7449862223) (lf 7449862223)) (node (lf 140203773255855) (lf 846775145363636232) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429642899) (lf 9664815200) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 810731505474502680) (lf 1515699) (lf 1515699)) (node (lf 14430150857) (lf 9371720700947792756776) (lf 14430150857) (lf 14430150857)) (node (lf 2039929) (lf 81372987424776) (lf 2039929) (lf 2039929))) (node (node (lf 122608365592719) (lf 963857191004717086) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899516968988) (lf 116557897007188) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699612375) (lf 864785692898099244) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358756543) (lf 90170288537626) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 8707863083279293595668) (lf 4630814725)) (node (lf 97318121808009) (lf 900822189384204346) (lf 97318121808009) (lf 97318121808009)) (node (lf 56630687899719) (lf 6420241642551826022428) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196226605658472488) (lf 963880278936961096) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 7600842271574581174410) (lf 3342685) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 62126769446957) (lf 117660831318102) (lf 62126769446957) (lf 62126769446957)) (node (lf 13826064528) (lf 7084306415907579953182) (lf 13826064528) (lf 13826064528)) (node (lf 1007733) (lf 13153894451) (lf 1007733) (lf 1007733))) (node (node (lf 1269787) (lf 900803497686532120) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 783713206245113886) (lf 4362543157) (lf 4362543157)) (node (lf 6376104027) (lf 9298023796645367906344) (lf 6376104027) (lf 6376104027)) (node (lf 17114816731) (lf 6051198663690790535176) (lf 17114816731) (lf 17114816731))) (node (node (lf 6510092313) (lf 878307491728326696) (lf 6510092313) (lf 6510092313)) (node (lf 103915996946589) (lf 136349106503792) (lf 103915996946589) (lf 103915996946589)) (node (lf 7181475939) (lf 1116987273641721900) (lf 7181475939) (lf 7181475939)) (node (lf 70927023743073) (lf 129753378816036) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 8707745998485074772004) (lf 10134560903)) (node (lf 1342130966965370914) (lf 954870336271843392) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 4899528713) (lf 783712104586002460) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930661) (lf 1026937269984690260) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1220629) (lf 3162479) (lf 1220629) (lf 1220629)) (node (lf 106114751733905) (lf 139647305891936) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327672045589) (lf 783713204097630238) (lf 64327672045589) (lf 64327672045589)) (node (lf 1859763) (lf 15972884590) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 1143997877564981272) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 92368641327144) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605909) (lf 92366493712424) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 8191237149027105013768) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528894341157) (lf 878304193461829676) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 8486258962213521129496) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681093) (lf 1116988373153349678) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224751809) (lf 130854501072956) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 286727) (lf 3326217) (lf 130857722298476) (lf 286727)) (node (lf 8412526040113556504708) (lf 1035935128356700206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 83570400690200) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 900825485033406528) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 84122371432581) (lf 3260741) (lf 8117459212916736180292) (lf 84122371432581)) (node (lf 1433647) (lf 1035937874786959432) (lf 1433647) (lf 1433647)) (node (lf 1925327) (lf 8412616103305648078876) (lf 1925327) (lf 1925327)) (node (lf 69826572574767) (lf 1117019159479058534) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957885309074) (lf 3416479) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 138547794247792) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641470535) (lf 6420241649148895789096) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547861) (lf 891820490371940420) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 1026927927893983260) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 98965710962740) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034775) (lf 9150368781461153497132) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345000124) (lf 140747018862606) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335435) (lf 3162395) (lf 7231862348601457147924) (lf 1335435)) (node (lf 2751782921) (lf 1026927929504596020) (lf 2751782921) (lf 2751782921)) (node (lf 46734143692805) (lf 6862945485923151052828) (lf 46734143692805) (lf 46734143692805)) (node (lf 8121098341) (lf 1035933474928508992) (lf 8121098341) (lf 8121098341))) (node (node (lf 1216014783430647814) (lf 3391829) (lf 9445795936206219739228) (lf 1216014783430647814)) (node (lf 1071953480082833550) (lf 1117009265149542484) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1827023) (lf 1134992876326617116) (lf 1827023) (lf 1827023)) (node (lf 1144045712696787118) (lf 12013649934) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1253401) (lf 9664815216) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 756690508969213980) (lf 2023609) (lf 2023609)) (node (lf 14430052505) (lf 7084360464600666636328) (lf 14430052505) (lf 14430052505)) (node (lf 17249018041) (lf 103363220307976) (lf 17249018041) (lf 17249018041))) (node (node (lf 999903581552459918) (lf 1026907585788018718) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139101174472891) (lf 1144031962760986710) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699579551) (lf 9371810775139363586092) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106302) (lf 108861986488346) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 9445579727140221845530) (lf 11074183301)) (node (lf 828759099802173604) (lf 107214866743354) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 98531217821732469624815622) (lf 7379472334386467536924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909419) (lf 109958679756872) (lf 909419) (lf 909419))) (node (node (lf 11879456905) (lf 3318163) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678124) (lf 1144031962425442390) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5839167571) (lf 9150341752166807830558) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 13289021510) (lf 2056437) (lf 2056437))) (node (node (lf 10404369013426501156891) (lf 83572212629528) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362543145) (lf 1026907586123563038) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 8412616109902717845544) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034554964132026) (lf 8191020976244990836744) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1297089473536049176) (lf 1026913083346157608) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 7084401006900703232156) (lf 7084252369413516525592) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 9298185928430976794668) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590881) (lf 107763951239216) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 7231970450385677025328) (lf 11208351879)) (node (lf 7315267629) (lf 107215269396544) (lf 7315267629) (lf 7315267629)) (node (lf 110514274869385) (lf 6862999529118679597084) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314408036) (lf 1035944470044786772) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 46732801187861) (lf 3309935) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446778294416) (lf 125353654616164) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12544308434414017740820) (lf 7822284265248361283614) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389599349) (lf 806229005224329230) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025429) (lf 756690508633669660) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124059) (lf 783720902826508332) (lf 4094124059) (lf 4094124059)) (node (lf 68725987057693) (lf 8486529186987256873000) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768189) (lf 8117459179931387346952) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88255274414894044227608580) (lf 94567328907308) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 6420241640352802766872) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079461) (lf 7084387492795500675124) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304291885248) (lf 122058944790596) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 548899) (lf 3260687) (lf 8781316789903305113614) (lf 548899)) (node (lf 6912548903) (lf 1135014320159031342) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620231151792) (lf 1116976278525575192) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1108012517094375590) (lf 954868680561950784) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 110512261177481) (lf 3211591) (lf 9445624786226239815748) (lf 110512261177481)) (node (lf 7449485359) (lf 1117002668079775816) (lf 7449485359) (lf 7449485359)) (node (lf 1925339) (lf 9298059818845317169180) (lf 1925339) (lf 1925339)) (node (lf 110620845065368920025317422) (lf 1144052852273938544) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2080579607) (lf 3359103) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460773) (lf 1135043454868357240) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038163) (lf 7379472340983537303592) (lf 14967038163) (lf 14967038163)) (node (lf 991351) (lf 1112511166905303108) (lf 991351) (lf 991351))) (node (node (lf 6375596047) (lf 1116978478823964700) (lf 6375596047) (lf 6375596047)) (node (lf 68723570860061) (lf 1135009370343440442) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 810742498443296812) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726687) (lf 103364025614356) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597603) (lf 3293467) (lf 7305793440084505690132) (lf 1597603)) (node (lf 2751766537) (lf 1116991672963498036) (lf 2751766537) (lf 2751766537)) (node (lf 97926681115941660810297348) (lf 7895963154052764991516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8120999977) (lf 1144019866925006912) (lf 8120999977) (lf 8120999977))) (node (node (lf 96216999387271) (lf 3359063) (lf 96216999387271) (lf 96216999387271)) (node (lf 1450033) (lf 1144030862913814612) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 9298185919634883772444) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946225) (lf 12013748250) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3825410057) (lf 878287699444989976) (lf 3825410057) (lf 3825410057)) (node (lf 1564839) (lf 954848892573876252) (lf 1564839) (lf 1564839)) (node (lf 16711852185) (lf 837761897184313384) (lf 16711852185) (lf 16711852185)) (node (lf 8389615723) (lf 122054918258696) (lf 8389615723) (lf 8389615723))) (node (node (lf 4362330141) (lf 1134993976845107230) (lf 4362330141) (lf 4362330141)) (node (lf 139100906021037) (lf 138548129792096) (lf 139100906021037) (lf 139100906021037)) (node (lf 1144036915530023070) (lf 954857685445673004) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 2105473) (lf 130852219371546) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3326251) (lf 7305703376888051138596) (lf 1105927)) (node (lf 828759099802157192) (lf 102263910432826) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 127007083520135) (lf 774704905331245084) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726115) (lf 1026930673720262728) (lf 15906726115) (lf 15906726115))) (node (node (lf 1812111379) (lf 3211625) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 126456924258400) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 7379472335485979164702) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 14899634270) (lf 2056439) (lf 2056439))) (node (node (lf 102815008776339) (lf 1035911486507892760) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639513) (lf 1144001176435408926) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 9371846801737359360040) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492573) (lf 6936714436824497684488) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11208532131) (lf 92368305782824) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 6641539518842936737816) (lf 4362592315) (lf 4362592315)) (node (lf 7315693667) (lf 1144008871808729132) (lf 7315693667) (lf 7315693667)) (node (lf 70926889394241) (lf 129754184122416) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 7305658333200028598407) (lf 3178813) (lf 8707746005082144538672) (lf 7305658333200028598407)) (node (lf 33538393350181) (lf 105562445316160) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646789) (lf 9150395794262824747036) (lf 1646789) (lf 1646789)) (node (lf 13429788193594314358828) (lf 1135032458745249888) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 83418980840616371656237060) (lf 3391859) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482931) (lf 1135032459752079460) (lf 1482931) (lf 1482931)) (node (lf 14295916693) (lf 9298023791147809767454) (lf 14295916693) (lf 14295916693)) (node (lf 8389566549) (lf 1071955127135223822) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241361941) (lf 878300893853155356) (lf 6241361941) (lf 6241361941)) (node (lf 138001394393243) (lf 963864887921655852) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861148) (lf 9150620980841263448104) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 9445804897225986129928) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517413531813) (lf 1035935128222482476) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575921) (lf 7822194189957278826520) (lf 4362575921) (lf 4362575921)) (node (lf 1099008066820260004) (lf 9150449850652492824628) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195139) (lf 120959567364166) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 8117450176030667472910) (lf 1204357)) (node (lf 15503532199) (lf 878307492533633076) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 7822131141761518780444) (lf 565315) (lf 565315)) (node (lf 6913040457) (lf 1026926274868412480) (lf 6913040457) (lf 6913040457))) (node (node (lf 7379454317793297612932) (lf 3342663) (lf 8781650085962545086532) (lf 7379454317793297612932)) (node (lf 97318524477583) (lf 963886881576763476) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 9150539909450900865052) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 16577003528) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893331) (lf 85771571781660) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759972) (lf 1144052853146370172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430036119) (lf 8486276985408123666472) (lf 14430036119) (lf 14430036119)) (node (lf 2040055) (lf 1112519962998456388) (lf 2040055) (lf 2040055))) (node (node (lf 105014032031887) (lf 878294296917508126) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221912093) (lf 1035937875122503752) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364418591) (lf 837764095133827116) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985967) (lf 122055723565076) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483101701) (lf 3244321) (lf 8117459186528457113620) (lf 2483101701)) (node (lf 97318121824421) (lf 1144013270727770164) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026930679425286276) (lf 756690506821730332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7583899689) (lf 954873078608461896) (lf 7583899689) (lf 7583899689))) (node (node (lf 96217938911367) (lf 3195229) (lf 96217938911367) (lf 96217938911367)) (node (lf 62125695688745) (lf 1026938375871692886) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714383) (lf 1134992876326748188) (lf 16040714383) (lf 16040714383)) (node (lf 8657969261) (lf 12013928496) (lf 8657969261) (lf 8657969261))) (node (node (lf 10268876937) (lf 774702708119928856) (lf 10268876937) (lf 10268876937)) (node (lf 2023591) (lf 1116978479159509020) (lf 2023591) (lf 2023591)) (node (lf 136353804877976) (lf 8412580081105698816040) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980599019) (lf 5460875831733246869512) (lf 16980599019) (lf 16980599019))) (node (node (lf 6510092319) (lf 878297596123529256) (lf 6510092319) (lf 6510092319)) (node (lf 139101174472885) (lf 1117018061578109028) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338141) (lf 8412679162496524402732) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841345) (lf 107763145932836) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764803079) (lf 3260721) (lf 7305757420083579682852) (lf 4764803079)) (node (lf 1342104577880981538) (lf 1144021520219095098) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8486466157489704943750) (lf 6641611578635998052380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1126030764565946594) (lf 9371981927318366765128) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10403094675) (lf 3244397) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783057) (lf 136348770959456) (lf 106114751783057) (lf 106114751783057)) (node (lf 51132995625029) (lf 8412490003615593103390) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 15838666860) (lf 2056419) (lf 2056419))) (node (node (lf 8043492070650799079562) (lf 1116976279800709144) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 864783497096069160) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 9298113868637915480104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 8117360100739585015816) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1351717) (lf 1134999474403246120) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 9150296712871999160344) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 864786792409727022) (lf 7315693605) (lf 7315693605)) (node (lf 70926084087873) (lf 108864268189756) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9740205143286557491204) (lf 3350935) (lf 8707854091473201627184) (lf 9740205143286557491204)) (node (lf 130304007577765) (lf 1135012668542779456) (lf 130304007577765) (lf 130304007577765)) (node (lf 745551) (lf 9150422815860589019164) (lf 745551) (lf 745551)) (node (lf 130307833233580) (lf 138546787516512) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 126453166243942) (lf 1482805) (lf 1482805)) (node (lf 14832803989) (lf 1116979577060327454) (lf 14832803989) (lf 14832803989)) (node (lf 7852433461) (lf 1112511164086730778) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572230805) (lf 878307490923020316) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126003273486450842) (lf 1135001673762045996) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053766813) (lf 1144006672785473576) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653501) (lf 96766553096206) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905424130181) (lf 1116999921515298860) (lf 125905424130181) (lf 125905424130181)) (node (lf 8657575985) (lf 783709905562746904) (lf 8657575985) (lf 8657575985)) (node (lf 1099008066820014244) (lf 900818889037381684) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3514795) (lf 140750776959046) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 129757271130206) (lf 155653)) (node (lf 8412526040113757855906) (lf 954870335063883822) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171377) (lf 864774697781821464) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927719) (lf 864793390553235514) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432583) (lf 3178821) (lf 8781532987974186729532) (lf 84122371432583)) (node (lf 129754989985965) (lf 109960491696200) (lf 129754989985965) (lf 129754989985965)) (node (lf 1486246157188972610) (lf 9298023790048298139676) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 69826572574827) (lf 1035953266137808996) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 1144040762276560998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206549) (lf 9150620975343705309214) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 882808893070671932) (lf 16980549861) (lf 16980549861))) (node (node (lf 120958896808090) (lf 85771235885084) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738222026781) (lf 1116988374764159022) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703452) (lf 7084333445201925619756) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104127525053) (lf 122055320911886) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335431) (lf 3375385) (lf 8781641049076476379150) (lf 1335431)) (node (lf 15503515783) (lf 98962489499700) (lf 15503515783) (lf 15503515783)) (node (lf 1859779) (lf 9371657643955939688476) (lf 1859779) (lf 1859779)) (node (lf 8121016393) (lf 1144019866924875840) (lf 8121016393) (lf 8121016393))) (node (node (lf 1171471) (lf 3293515) (lf 8781641079862801956934) (lf 1171471)) (node (lf 131404458745999) (lf 1035944475614822484) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989263) (lf 1026906483659112476) (lf 6375989263) (lf 6375989263)) (node (lf 1144045712696983758) (lf 882803942382665736) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14429708439) (lf 13087408224) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 864774701003046936) (lf 1564857) (lf 1564857)) (node (lf 16711868629) (lf 7084333443002902364200) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515448) (lf 84671522357256) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 855771350710796430) (lf 963877533244899358) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557187765) (lf 1135023663994601556) (lf 106115557187765) (lf 106115557187765)) (node (lf 122610245099679) (lf 864785693971841068) (lf 122610245099679) (lf 122610245099679)) (node (lf 140204578824415) (lf 96767358402586) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 8781650059574266019860) (lf 10000343173)) (node (lf 101716168319113) (lf 954870335869190202) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821735768226848834) (lf 6641602571436743295004) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 9371909869724328706120) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574514024582) (lf 3162463) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 62126769446953) (lf 1117010364661170262) (lf 62126769446953) (lf 62126769446953)) (node (lf 1687696) (lf 756691605259616286) (lf 1687696) (lf 1687696)) (node (lf 1007699) (lf 13154803780) (lf 1007699) (lf 1007699))) (node (node (lf 32437673631771) (lf 954846693215076376) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 864777999537930270) (lf 3825639465) (lf 3825639465)) (node (lf 6241869851) (lf 9371810772940340330536) (lf 6241869851) (lf 6241869851)) (node (lf 17114816699) (lf 7231790284410349322248) (lf 17114816699) (lf 17114816699))) (node (node (lf 1297071879068287000) (lf 963877533915988008) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 139100905971885) (lf 1144050654458658936) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023779) (lf 1135001672419639340) (lf 15504023779) (lf 15504023779)) (node (lf 70927023743041) (lf 130852890460196) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 8781641061171104284708) (lf 11208302727)) (node (lf 1417261) (lf 963875882702389312) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 9150368772665060474908) (lf 4899512329) (lf 4899512329)) (node (lf 62129722662957) (lf 116555749523540) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912544936) (lf 139651063988320) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 64327135043605) (lf 7084360459103108497438) (lf 64327135043605) (lf 64327135043605)) (node (lf 1728691) (lf 16577839214) (lf 1728691) (lf 1728691))) (node (node (lf 1946378261) (lf 1144021517937393688) (lf 1946378261) (lf 1946378261)) (node (lf 16711622825) (lf 1116985076229275688) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605853) (lf 1116985074618466344) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 8707745983091911983112) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88255274414894044227608610) (lf 864785695783780396) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325179) (lf 756688307798474776) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681061) (lf 1144009971320225838) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304291885304) (lf 140750105870396) (lf 141304291885304) (lf 141304291885304))))) (node (node (node (node (lf 548871) (lf 3162383) (lf 140753327095916) (lf 548871)) (node (lf 8412526040113757855876) (lf 95666840666158) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 869299194305118384) (lf 1116976278525444120) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143297191) (lf 8486403099391829803072) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 110511187370117) (lf 3293509) (lf 8191246189211708604484) (lf 110511187370117)) (node (lf 3288719399) (lf 109960491827272) (lf 3288719399) (lf 3288719399)) (node (lf 1695883) (lf 8486403079600620503068) (lf 1695883) (lf 1695883)) (node (lf 61030076833839) (lf 1144040757645934694) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7822230218758660702340) (lf 3441021) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 138551552344176) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 6641602578033813061672) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 1112497972765573188) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080595983) (lf 1035935127148740636) (lf 2080595983) (lf 2080595983)) (node (lf 68723570860085) (lf 954865385248292922) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701915) (lf 6862999537914772619308) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872513899808129212) (lf 84672327663636) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597579) (lf 3195163) (lf 8117306064141126238228) (lf 1597579)) (node (lf 31339370061861) (lf 1035935128759353396) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953940565910847266882) (lf 7084306414808068325404) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7584129097) (lf 9150620994035402981440) (lf 7584129097) (lf 7584129097))) (node (node (lf 1216014783430770703) (lf 3424597) (lf 8781713150650979549278) (lf 1216014783430770703)) (node (lf 1071961176731410574) (lf 1117009268907638868) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1958095) (lf 1144000075715575836) (lf 1958095) (lf 1958095)) (node (lf 1144045712428351662) (lf 16577052686) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1677910037) (lf 13087408240) (lf 1677910037) (lf 1677910037)) (node (lf 1564851) (lf 774704907478728732) (lf 1564851) (lf 1564851)) (node (lf 16711868569) (lf 7379508369780556333096) (lf 16711868569) (lf 16711868569)) (node (lf 1153058410315284664) (lf 107761266884616) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 999903581552427150) (lf 1035914785042776094) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103916399665325) (lf 125353990062176) (lf 103916399665325) (lf 103916399665325)) (node (lf 1144036915530088654) (lf 8486403088396713525292) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9445881521099733975230) (lf 120956614574106) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 8191246166121964421146) (lf 13221666949)) (node (lf 792726454291169416) (lf 1026922978950807610) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 118211393167559) (lf 7822194192156302082076) (lf 118211393167559) (lf 118211393167559)) (node (lf 876643) (lf 1117002666804510792) (lf 876643) (lf 876643))) (node (node (lf 96766755192968) (lf 3342687) (lf 96766755192968) (lf 96766755192968)) (node (lf 11216124835161333678120) (lf 1144031966183538774) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14430150867) (lf 6420241643651337650206) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 16577511494) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426366930962) (lf 107212585041944) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362543129) (lf 86871083188254) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 8486403086197690269736) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 8781316786604770230280) (lf 2072701) (lf 2072701))) (node (node (lf 1297089473536032792) (lf 1026927928699289640) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 9298023808194401697964) (lf 702645111196188696) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772442787) (lf 1035922479812231212) (lf 15772442787) (lf 15772442787)) (node (lf 70926889590849) (lf 108863462883376) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 8707709976285125509168) (lf 13355835527)) (node (lf 4094009381) (lf 1026926277485690944) (lf 4094009381) (lf 4094009381)) (node (lf 1646791) (lf 7084360458003596869660) (lf 1646791) (lf 1646791)) (node (lf 13429734148749317144620) (lf 117655261151318) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83417800140907063963435012) (lf 3342703) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434227) (lf 125357412712548) (lf 434227) (lf 434227)) (node (lf 12544308438262509764628) (lf 864777996316704798) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121131093) (lf 882803942785318926) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069845) (lf 878294296783290396) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341787) (lf 837764098355052588) (lf 4228341787) (lf 4228341787)) (node (lf 68725718556701) (lf 1026913081534218280) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 9445624753240890982408) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99517145063587) (lf 107213927219244) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 6641602569237720039448) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 837768493180338228) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304291852480) (lf 129755526299716) (lf 141304291852480) (lf 141304291852480))))) (node (node (node (node (lf 9518817198302440767492) (lf 3293455) (lf 7231916388498450808846) (lf 9518817198302440767492)) (node (lf 11342766243) (lf 1144021519413788718) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620231119024) (lf 6198817663272125448220) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108016365720617126) (lf 954868681635692608) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 110512261243017) (lf 3227975) (lf 8191345268403510935620) (lf 110512261243017)) (node (lf 61026184060967) (lf 1135017066589290568) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794187) (lf 954848889352650780) (lf 1794187) (lf 1794187)) (node (lf 110621361578709332567638062) (lf 9127223304) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 134702859460757) (lf 1135043458626453624) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134471) (lf 7822194198753371848744) (lf 14430134471) (lf 14430134471)) (node (lf 1040503) (lf 1062957276212330564) (lf 1040503) (lf 1040503))) (node (node (lf 52228882915343) (lf 1116999920441557020) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977645) (lf 105562780860480) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701855) (lf 9150395803058917769260) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634747966) (lf 107762072190996) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 7158066364012550996100) (lf 3326235) (lf 8117450179329202356244) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 1116999922052169780) (lf 3825606697) (lf 3825606697)) (node (lf 11953940565910645915652) (lf 756690505747988508) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778593321) (lf 9298276011418640646208) (lf 6778593321) (lf 6778593321))) (node (node (lf 113809185431687) (lf 3408215) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941189365801) (lf 117657073090646) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893165199) (lf 1035913683719208988) (lf 13893165199) (lf 13893165199)) (node (lf 8657969263) (lf 16577151002) (lf 8657969263) (lf 8657969263))) (node (node (lf 10330428896601853558792) (lf 711652313336627224) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564823) (lf 85771571429404) (lf 1564823) (lf 1564823)) (node (lf 16711753881) (lf 9297996775047603634216) (lf 16711753881) (lf 16711753881)) (node (lf 8389615675) (lf 129751499767816) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509813789) (lf 1144001176099864606) (lf 6509813789) (lf 6509813789)) (node (lf 139100906021021) (lf 139647641436256) (lf 139100906021021) (lf 139100906021021)) (node (lf 1144036915261587614) (lf 8412670155297269645356) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 70927023841401) (lf 140747824168986) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 8117360116132747804708) (lf 1006706695)) (node (lf 3959808045) (lf 107214866874426) (lf 3959808045) (lf 3959808045)) (node (lf 8486466157489772093634) (lf 9150359765465805717532) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 9150611991234194735176) (lf 16846266603) (lf 16846266603))) (node (node (lf 5570207763) (lf 3309929) (lf 5570207763) (lf 5570207763)) (node (lf 97318524526737) (lf 9329049696) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 7822194193255813709854) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 16577708126) (lf 2023651) (lf 2023651))) (node (node (lf 120407194820755) (lf 1035935126880305176) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526453) (lf 774711504548495400) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 954855486422417448) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492541) (lf 7231862342004387381256) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15235063971) (lf 107213658914856) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 7084261376612771282968) (lf 8523358271) (lf 8523358271)) (node (lf 6778806341) (lf 9372062976718496792620) (lf 6778806341) (lf 6778806341)) (node (lf 70926621089889) (lf 130853695766576) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1122313) (lf 3195197) (lf 8781532981377116962864) (lf 1122313)) (node (lf 59926672416805) (lf 107215269527616) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 7084387479601361141788) (lf 13490495625) (lf 13490495625)) (node (lf 139104127639781) (lf 126451354222688) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 86321931657363) (lf 3539315) (lf 86321931657363) (lf 86321931657363)) (node (lf 1532083) (lf 1135032463510175844) (lf 1532083) (lf 1532083)) (node (lf 121510330785941) (lf 900806794409476126) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566517) (lf 882803943187972116) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241624093) (lf 837755301926486044) (lf 6241624093) (lf 6241624093)) (node (lf 855787295844221082) (lf 94567664451628) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839492372788973043740) (lf 9371981909726180720680) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 81373390077966) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125905692598437) (lf 94567329038380) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862567473) (lf 774702706307989528) (lf 70922862567473) (lf 70922862567473)) (node (lf 1062975421309026468) (lf 9371810779537410097204) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3318163) (lf 122059079008326) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 8191237152325639897102) (lf 1335429)) (node (lf 11745419427) (lf 900818890849321012) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 7895918118056491204636) (lf 581699) (lf 581699)) (node (lf 6913040425) (lf 1035933474257371200) (lf 6913040425) (lf 6913040425))) (node (node (lf 7379454317793767399558) (lf 3162443) (lf 8781713136357328388164) (lf 7379454317793767399558)) (node (lf 131403519221927) (lf 116557561462868) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989319) (lf 9298113862040845713436) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 666607519627640840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671562903) (lf 107212853870620) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759956) (lf 1144052856904466556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 774711502401011752) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089207) (lf 999920075568562268) (lf 2089207) (lf 2089207))) (node (node (lf 122606218076303) (lf 810734803673841694) (lf 122606218076303) (lf 122606218076303)) (node (lf 33538661785629) (lf 109960827371592) (lf 33538661785629) (lf 33538661785629)) (node (lf 105784551419033653416149022) (lf 8412553061706957799468) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985951) (lf 129752305074196) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4630585349) (lf 3277089) (lf 8191246162823429537812) (lf 4630585349)) (node (lf 92919941079177) (lf 1144021519816441908) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 9150341751067296202780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8120770601) (lf 8486457146985404858440) (lf 8120770601) (lf 8120770601))) (node (node (lf 6420178585566483398790) (lf 3244381) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62126769446959) (lf 1035945571368353878) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893181585) (lf 1144000075715706908) (lf 13893181585) (lf 13893181585)) (node (lf 7584194609) (lf 16577331248) (lf 7584194609) (lf 7584194609))) (node (node (lf 12416393365) (lf 810731505138958360) (lf 12416393365) (lf 12416393365)) (node (lf 2023575) (lf 1134992877669023772) (lf 2023575) (lf 2023575)) (node (lf 136353804779672) (lf 8486367057400671240232) (lf 136353804779672) (lf 136353804779672)) (node (lf 16980599003) (lf 8117206978352254140424) (lf 16980599003) (lf 16980599003))) (node (node (lf 4362313753) (lf 878300894658461736) (lf 4362313753) (lf 4362313753)) (node (lf 106115557073053) (lf 1135032460087623780) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838175) (lf 9371909854331165917228) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808625) (lf 108862657576996) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 4764852231) (lf 3309873) (lf 8117414159328276348964) (lf 4764852231)) (node (lf 1342130966160048162) (lf 900825487919087680) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1646665) (lf 7084333436405832597532) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1117002666804641864) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3260781) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766697) (lf 136352529055840) (lf 106114751766697) (lf 106114751766697)) (node (lf 51132995624981) (lf 9371720695450234617886) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056403) (lf 16577822828) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539944263818) (lf 1116999920173121560) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526441) (lf 92368641196072) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 8486466136592473571368) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 7305757404690416893960) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29140078370853) (lf 1135014319756378152) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 6346436649659320827928) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 8486403089496225153070) (lf 7852564549) (lf 7852564549)) (node (lf 141304359002361) (lf 120958896275516) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9740205152082650513412) (lf 3375425) (lf 8781641067768174051376) (lf 9740205152082650513412)) (node (lf 130304812916909) (lf 1135014321366990912) (lf 130304812916909) (lf 130304812916909)) (node (lf 876623) (lf 9297996768450533867548) (lf 876623) (lf 876623)) (node (lf 138554371817644) (lf 139646433362016) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 86321931657349) (lf 3449251) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 126456924340326) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416773) (lf 1134993975838244894) (lf 16443416773) (lf 16443416773)) (node (lf 16980582645) (lf 882803944261713956) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730843) (lf 900805696709787676) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004372998078618) (lf 1144008873016803372) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053717661) (lf 9298275998224501112872) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224522429) (lf 103363622961166) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125906229502117) (lf 1135001673426501676) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 9150368770466037219352) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 98963563479092) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 122060555403356) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3260681) (lf 130856782774366) (lf 286725)) (node (lf 8412490009117514285188) (lf 963865987097739310) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728441) (lf 864774698855563288) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 9150449853951027707962) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001325703) (lf 3195205) (lf 9445615774628938547260) (lf 92919001325703)) (node (lf 129754989961380) (lf 109964249792584) (lf 129754989961380) (lf 129754989961380)) (node (lf 1695939) (lf 7822320292945868685340) (lf 1695939) (lf 1695939)) (node (lf 69826572574823) (lf 9150621013826612281444) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6641530511650192507012) (lf 3375485) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 136348770959472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 1116979577060458526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 1112496872717058108) (lf 16980549845) (lf 16980549845))) (node (node (lf 990895282651873428) (lf 107212853477404) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723839311931) (lf 1135002773273673774) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553297895580) (lf 783720899605282860) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445872513900345131228) (lf 129751902421006) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597575) (lf 3408153) (lf 8117261028144852451348) (lf 1597575)) (node (lf 8486285992611741450374) (lf 107214464090164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 6346436651858344083484) (lf 1613893) (lf 1613893)) (node (lf 8121016361) (lf 1026926275673751616) (lf 8121016361) (lf 8121016361))) (node (node (lf 1215997190170861574) (lf 3342667) (lf 8781650099156684619868) (lf 1215997190170861574)) (node (lf 855780697969049742) (lf 116557561593940) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449731087) (lf 85769423945756) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983726) (lf 1153019920025387016) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429642887) (lf 125353990381668) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 83572548304920) (lf 1515687) (lf 1515687)) (node (lf 14430150809) (lf 783718700582027304) (lf 14430150809) (lf 14430150809)) (node (lf 17249018101) (lf 90169080578056) (lf 17249018101) (lf 17249018101))) (node (node (lf 999886538786652302) (lf 86870747512862) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557187757) (lf 1144030863249358932) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699612319) (lf 9150449846254446313516) (lf 140202699612319) (lf 140202699612319)) (node (lf 140203773386943) (lf 103364428267546) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11074084997) (lf 3326245) (lf 6936714446720102334490) (lf 11074084997)) (node (lf 101716705222793) (lf 963872584167505978) (lf 101716705222793) (lf 101716705222793)) (node (lf 98530627489893313900199942) (lf 6862963500321660567580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449976939) (lf 1026930672914923592) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956873) (lf 3211615) (lf 9731956873) (lf 9731956873)) (node (lf 11215908654132681343016) (lf 1135024763170685014) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1638544) (lf 8486258965512056012830) (lf 1638544) (lf 1638544)) (node (lf 111830139851395718072385586) (lf 13154312260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404224882845128286226) (lf 954870333587488792) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825639449) (lf 963857191340261406) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 7822320299542938452008) (lf 6376087579) (lf 6376087579)) (node (lf 16846250171) (lf 7305577260705321746440) (lf 16846250171) (lf 16846250171))) (node (node (lf 1297089471254331416) (lf 92368305651752) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 139100905971869) (lf 5829873772398985314328) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772459235) (lf 1144008871808598060) (lf 15772459235) (lf 15772459235)) (node (lf 70927023611969) (lf 140748495257636) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355786375) (lf 3506485) (lf 9445723847825856102436) (lf 13355786375)) (node (lf 3288703013) (lf 963877535526600768) (lf 3288703013) (lf 3288703013)) (node (lf 13490512069) (lf 9297942725255005323292) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 1026937270790029396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190542357) (lf 3244399) (lf 46731190542357) (lf 46731190542357)) (node (lf 797232803100295312) (lf 1035953267949748324) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308438262509879364) (lf 810734800788160542) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056518695862450) (lf 17181335680) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4093878299) (lf 711654512359882780) (lf 4093878299) (lf 4093878299)) (node (lf 16711622809) (lf 1134999474738790440) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 1134999473396383784) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768237) (lf 8781532959386884407304) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88255274378863047984037892) (lf 878307491996762156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 9150341748868272947224) (lf 12819226783) (lf 12819226783)) (node (lf 125909316706469) (lf 1035923579323858990) (lf 125909316706469) (lf 125909316706469)) (node (lf 1157564759124410560) (lf 108864805060676) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 286739) (lf 3211535) (lf 140753461313646) (lf 286739)) (node (lf 1368103) (lf 107214061568046) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 1035911484695953432) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365720846534) (lf 900825486107148352) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 92919001391241) (lf 3342661) (lf 8707755023276515573828) (lf 92919001391241)) (node (lf 4228259887) (lf 109958679560259) (lf 4228259887) (lf 4228259887)) (node (lf 1794243) (lf 900805694897848348) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 1135043453861691504) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230220957683957892) (lf 3506557) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 139647305891952) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672326) (lf 6862963506918730334248) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443416757) (lf 990899676335603763) (lf 16443416757) (lf 16443416757))) (node (node (lf 6375596059) (lf 85771236016156) (lf 6375596059) (lf 6375596059)) (node (lf 33539064438813) (lf 102264245846074) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690034719) (lf 7084360466799689891884) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445872510601273245884) (lf 90169885884436) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335443) (lf 3244315) (lf 8707601874500905631764) (lf 1335443)) (node (lf 26940786647049) (lf 98965375549492) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953868501719538221060) (lf 7379454319987958022172) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7584129065) (lf 1116998268758130752) (lf 7584129065) (lf 7584129065))) (node (node (lf 9961593105864873598982) (lf 3490133) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8781505959783715618958) (lf 1135023663659057236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695887) (lf 1026906484464451612) (lf 1695887) (lf 1695887)) (node (lf 7584211053) (lf 12013699092) (lf 7584211053) (lf 7584211053))) (node (node (lf 1677910025) (lf 136349106659448) (lf 1677910025) (lf 1677910025)) (node (lf 1466535) (lf 783712106733486108) (lf 1466535) (lf 1466535)) (node (lf 16711852233) (lf 8486313014205142695976) (lf 16711852233) (lf 16711852233)) (node (lf 2056315) (lf 108860778528776) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 86870747643934) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 9664594016) (lf 139100906021045) (lf 139100906021045)) (node (lf 1004422578034032798) (lf 900814490990870572) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 9445881518900173848766) (lf 122056126218266) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 8191345245313766752282) (lf 13221798021)) (node (lf 828755251310133384) (lf 1026927929907249210) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127007486189767) (lf 7895981168451274506268) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007723) (lf 1135017065582428232) (lf 1007723) (lf 1007723))) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333661736) (lf 125353654517856) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14698586323) (lf 6641602572536254922782) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 14765416540) (lf 2007251) (lf 2007251))) (node (node (lf 102815008792731) (lf 1026904287253135384) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 1116979578671136798) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 900812291967615016) (lf 14832853147) (lf 14832853147)) (node (lf 70926889607261) (lf 7231817306008113594376) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 303139) (lf 1035920282600914984) (lf 303139) (lf 303139)) (node (lf 9298023808194401697948) (lf 702645112269930520) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 1116987273641852972) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889525345) (lf 120958090969136) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 7305793455477668479024) (lf 13355901063)) (node (lf 7315234853) (lf 1026927930309902400) (lf 7315234853) (lf 7315234853)) (node (lf 13490512009) (lf 810733701276532764) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314407980) (lf 1035953265466703968) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 483379) (lf 1117018061242564708) (lf 483379) (lf 483379)) (node (lf 14832804051) (lf 864777997390446622) (lf 14832804051) (lf 14832804051)) (node (lf 8121131061) (lf 990890333842407438) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569883) (lf 774704907143184412) (lf 51131384569883) (lf 51131384569883)) (node (lf 8254873627) (lf 900814493138354220) (lf 8254873627) (lf 8254873627)) (node (lf 12839492374438441861204) (lf 9150611973642008690728) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067180221) (lf 8707854069482969071624) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413499043) (lf 1026915282369413164) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592305) (lf 6862963498122637312024) (lf 4362592305) (lf 4362592305)) (node (lf 134705543946405) (lf 9150422829054728552500) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304157634752) (lf 130855037943876) (lf 141304157634752) (lf 141304157634752))))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 8191201123528620867598) (lf 1106053)) (node (lf 11745435815) (lf 878304193998700596) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620096901296) (lf 6641539521041959993372) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7584145509) (lf 963875879816708160) (lf 7584145509) (lf 7584145509))) (node (node (lf 7379382255801213173892) (lf 3260743) (lf 8707854102468317904964) (lf 7379382255801213173892)) (node (lf 61026184060943) (lf 1135017070347386952) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925259) (lf 8412670146501176623132) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332299202606) (lf 12013600776) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5838725143) (lf 3408255) (lf 5838725143) (lf 5838725143)) (node (lf 134702322458773) (lf 1144050654123114616) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038151) (lf 774711501327269928) (lf 14967038151) (lf 14967038151)) (node (lf 974951) (lf 1071964470836232243) (lf 974951) (lf 974951))) (node (node (lf 87421577519247) (lf 1134992877333479452) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977629) (lf 109960827240520) (lf 35738221977629) (lf 35738221977629)) (node (lf 52232909938719) (lf 7084387488397454164012) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457138711704186634616894) (lf 108861583835156) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1089541) (lf 3178785) (lf 8191237155624174780436) (lf 1089541)) (node (lf 3288670217) (lf 1135006071473012788) (lf 3288670217) (lf 3288670217)) (node (lf 1026937276696404162) (lf 8412471988117571960860) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8121098313) (lf 9372062987713613070400) (lf 8121098313) (lf 8121098313))) (node (node (lf 96217938927759) (lf 3539287) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622125) (lf 117660831187030) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 9150620974244193681436) (lf 16040845519) (lf 16040845519)) (node (lf 7584210993) (lf 12013830180) (lf 7584210993) (lf 7584210993))) (node (node (lf 10268893333) (lf 756688309610414104) (lf 10268893333) (lf 10268893333)) (node (lf 2023615) (lf 1026906486611935260) (lf 2023615) (lf 2023615)) (node (lf 136353804878024) (lf 7379562412976084877352) (lf 136353804878024) (lf 136353804878024)) (node (lf 8523833403) (lf 130851011411976) (lf 8523833403) (lf 8523833403))) (node (node (lf 4362330137) (lf 1144021518340046878) (lf 4362330137) (lf 4362330137)) (node (lf 106115557138605) (lf 1035953268285292644) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371950412022486253726) (lf 9298113870836938735660) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841393) (lf 96768029491236) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1543577607) (lf 3211569) (lf 8707655926492527198244) (lf 1543577607)) (node (lf 7181033517) (lf 1116994971498381370) (lf 7181033517) (lf 7181033517)) (node (lf 7896134315035445444742) (lf 9297933718055750565916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943843) (lf 1035937872975020104) (lf 16040943843) (lf 16040943843))) (node (node (lf 82814444134824463330082835) (lf 3178861) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751783081) (lf 7516979267) (lf 106114751783081) (lf 106114751783081)) (node (lf 8043744303020015894674) (lf 7895981169550786134046) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 15838576691) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 83572212760600) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 783718703803252776) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 8486457129393218813992) (lf 14698569883) (lf 14698569883)) (node (lf 70926889361469) (lf 8117306057544056471560) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15235080355) (lf 1116985075893731368) (lf 15235080355) (lf 15235080355)) (node (lf 8523341883) (lf 711652310450946072) (lf 8523341883) (lf 8523341883)) (node (lf 7852630117) (lf 810743596881182766) (lf 7852630117) (lf 7852630117)) (node (lf 70926621089857) (lf 140749300564016) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 40134926082057) (lf 3277117) (lf 9445615768031868780592) (lf 40134926082057)) (node (lf 59927477755949) (lf 1116998270033264704) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646729) (lf 7379535384781250838556) (lf 1646729) (lf 1646729)) (node (lf 139104127590573) (lf 1117019159478976608) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466531) (lf 1144039659006836836) (lf 1466531) (lf 1466531)) (node (lf 14832804037) (lf 963857189192777758) (lf 14832804037) (lf 14832804037)) (node (lf 7852564565) (lf 882803943590625306) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569877) (lf 878304192388087836) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004373065261234) (lf 1026915282704957484) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492374438441811996) (lf 1116985074618597416) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719037) (lf 84671925010446) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99517145063557) (lf 107213927350316) (lf 99517145063557) (lf 99517145063557)) (node (lf 8657575997) (lf 9371720692151699734552) (lf 8657575997) (lf 8657575997)) (node (lf 1099004218327990436) (lf 900818887963639860) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3416479) (lf 129755660517446) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 8781532962685419290638) (lf 1597573)) (node (lf 15503515811) (lf 954870335466537012) (lf 15503515811) (lf 15503515811)) (node (lf 1614019) (lf 711654509474201628) (lf 1614019) (lf 1614019)) (node (lf 8121098343) (lf 105560633245760) (lf 8121098343) (lf 8121098343))) (node (node (lf 7379454317793767399556) (lf 3195211) (lf 9445795923012080205892) (lf 7379454317793767399556)) (node (lf 131404458762415) (lf 116561319559252) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 963856088607408156) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 806229004821676040) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14429659287) (lf 107213927612460) (lf 14429659287) (lf 14429659287)) (node (lf 9002839869819446395028) (lf 756688309945958424) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 9150359772062875484200) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023655) (lf 1153057309192093790) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592731) (lf 864777999202385950) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570745373) (lf 1117002668415320136) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424664121374) (lf 837764096207568940) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887647) (lf 130851816718356) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 8707854076080038838292) (lf 2483200005)) (node (lf 97318121824393) (lf 864793392365174842) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276495052932) (lf 9297915703657241051164) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605658701896) (lf 954873079682203720) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 7600770206283894702214) (lf 3277149) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416605737) (lf 1035945575126450262) (lf 35737416605737) (lf 35737416605737)) (node (lf 1687752) (lf 9298275991627431346204) (lf 1687752) (lf 1687752)) (node (lf 70926084186161) (lf 12617932860) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12416393353) (lf 878300893584719896) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 756691608480841758) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 136353670561944) (lf 864783494948585512) (lf 136353670561944) (lf 136353670561944)) (node (lf 16980598971) (lf 8781289765007005958152) (lf 16980598971) (lf 16980598971))) (node (node (lf 6509797401) (lf 878304193193394216) (lf 6509797401) (lf 6509797401)) (node (lf 139101174472877) (lf 126453501788262) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838173) (lf 1026915279752134700) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808609) (lf 120957285662756) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764917767) (lf 3326257) (lf 8781496945983028166692) (lf 4764917767)) (node (lf 1342130966965370924) (lf 900827140743299136) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 4899528773) (lf 7379481341585722294300) (lf 4899528773) (lf 4899528773)) (node (lf 68727060930667) (lf 1135017065582559304) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161240211) (lf 3309933) (lf 14161240211) (lf 14161240211)) (node (lf 97318390276241) (lf 138547794247776) (lf 97318390276241) (lf 97318390276241)) (node (lf 64327672045637) (lf 7084333437505344225310) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056371) (lf 15972810803) (lf 2056371) (lf 2056371))) (node (node (lf 8043618171440365453450) (lf 1134990678310223896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526425) (lf 1026913083681701928) (lf 12953526425) (lf 12953526425)) (node (lf 53332555817045) (lf 963862686750916648) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 7305793433487435923464) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 55528357437477) (lf 1144021519011135528) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 7084306412609045069848) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 1035923578652721198) (lf 6778560549) (lf 6778560549)) (node (lf 141304359002305) (lf 122058407919676) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 79791760605869319544422404) (lf 3408193) (lf 8781650074967428808752) (lf 79791760605869319544422404)) (node (lf 130304812884133) (lf 1144019867797536832) (lf 130304812884133) (lf 130304812884133)) (node (lf 745539) (lf 864776896805077020) (lf 745539) (lf 745539)) (node (lf 1135037413930598572) (lf 1135043453861691488) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516339658901) (lf 3473785) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661720085) (lf 1117019160754192486) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295802005) (lf 1144001175227203614) (lf 14295802005) (lf 14295802005)) (node (lf 16712114405) (lf 882803945067020336) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719730837) (lf 900827138327379996) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548349) (lf 864786795630952494) (lf 1548349) (lf 1548349)) (node (lf 138553297944788) (lf 9372062974519473537064) (lf 138553297944788) (lf 138553297944788)) (node (lf 139104664527069) (lf 107761669537806) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905692565637) (lf 1135014320024813612) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691421873) (lf 9371729699350954491928) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449927779) (lf 1035926877858742324) (lf 7449927779) (lf 7449927779)) (node (lf 3383707) (lf 129757136912476) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 3293449) (lf 140752387571806) (lf 155655)) (node (lf 8412526037914533249156) (lf 1026916381881040942) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728433) (lf 1026904284635856920) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407143526599) (lf 1144016568390123578) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 110511187370119) (lf 3227973) (lf 8781541995173441486908) (lf 110511187370119)) (node (lf 1062952877965025444) (lf 1026930675532202056) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794255) (lf 900805693824106524) (lf 1794255) (lf 1794255)) (node (lf 62129856897071) (lf 1117018059967430756) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822122132367603810436) (lf 3391869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568007182266614972436) (lf 136352529055856) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 1144001175227334686) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 891820483057057843) (lf 16980549813) (lf 16980549813))) (node (node (lf 120958896808084) (lf 1026906486276390940) (lf 120958896808084) (lf 120958896808084)) (node (lf 33539064504365) (lf 1144009972528431150) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 783720900679024684) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 130851414065166) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1204363) (lf 3490073) (lf 8707556838504631844884) (lf 1204363)) (node (lf 1384489) (lf 1026919680415924276) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 6420223628153316507676) (lf 55531042054213) (lf 55531042054213)) (node (lf 6912811049) (lf 9150611986836148224064) (lf 6912811049) (lf 6912811049))) (node (node (lf 1216014782356905990) (lf 3375445) (lf 8781713149551467921500) (lf 1216014782356905990)) (node (lf 1071961176731410598) (lf 116561319690324) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695943) (lf 1116978477548699676) (lf 1695943) (lf 1695943)) (node (lf 1076488969238724782) (lf 1153057303420731400) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7895918115861830975622) (lf 125357412974692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 1116976280136253464) (lf 1515671) (lf 1515671)) (node (lf 16711868617) (lf 783718701655769128) (lf 16711868617) (lf 16711868617)) (node (lf 16712114361) (lf 96766150443016) (lf 16712114361) (lf 16712114361))) (node (node (lf 999903581552459926) (lf 107212987695134) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557187741) (lf 117657408634966) (lf 106115557187741) (lf 106115557187741)) (node (lf 122609976598687) (lf 9298023798844391161900) (lf 122609976598687) (lf 122609976598687)) (node (lf 9445881521099734106334) (lf 107762474844186) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 8117306067439661121562) (lf 13221568645)) (node (lf 6789194545579406164104) (lf 102263910301754) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217785703672605851654) (lf 7084324429206577840156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893035) (lf 1035937872303882312) (lf 893035) (lf 893035))) (node (node (lf 11879456911) (lf 3277151) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914795126824) (lf 1135024766928781398) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1728595) (lf 756691606333358110) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 16577495108) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033204142098) (lf 963853892469833752) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120639541) (lf 86871083057182) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 900812290893873192) (lf 14967087323) (lf 14967087323)) (node (lf 16846119099) (lf 8117233999950018412552) (lf 16846119099) (lf 16846119099))) (node (node (lf 1297089473536049180) (lf 107213658783784) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 139100905906333) (lf 6198808653873847435288) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 9150611975841031946284) (lf 15772475619) (lf 15772475619)) (node (lf 70926889590897) (lf 103365904662576) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10134610055) (lf 3522869) (lf 9445795905419894161444) (lf 10134610055)) (node (lf 4094042157) (lf 105562445185088) (lf 4094042157) (lf 4094042157)) (node (lf 13490512069) (lf 9371729701549977747484) (lf 13490512069) (lf 13490512069)) (node (lf 68726792429613) (lf 9298185950421209350228) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 864788446912512144) (lf 1035953271707844708) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12544308438262509879316) (lf 7084387480700872769566) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 17181892736) (lf 2007157) (lf 2007157))) (node (node (lf 6241361947) (lf 878288799225069596) (lf 6241361947) (lf 6241361947)) (node (lf 1531963) (lf 1144006673993547816) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 1144006672785342504) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768221) (lf 9445615746041636225032) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88255274414894044026257412) (lf 954870334929666092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 9297915701458217795608) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079493) (lf 1116988373153480750) (lf 134706081079493) (lf 134706081079493)) (node (lf 1157564759124410560) (lf 120959433146436) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 548883) (lf 3244303) (lf 7305577264003856629774) (lf 548883)) (node (lf 3154452519) (lf 1116999921649516590) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231151800) (lf 9150620972045170425880) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720846502) (lf 9150485886046581620800) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 110511187435657) (lf 3162439) (lf 8781541999571487998020) (lf 110511187435657)) (node (lf 3288719375) (lf 109964249923656) (lf 3288719375) (lf 3288719375)) (node (lf 1925315) (lf 9150485866255372320796) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332567834702) (lf 1144050653250650224) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7822230220957885309060) (lf 3539325) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 139651063988336) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248672278) (lf 7084324435803647606824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 990899682174271556) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6375596055) (lf 107212853608476) (lf 6375596055) (lf 6375596055)) (node (lf 68723570860077) (lf 1116994971833925690) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 810742497369554988) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 96766955749396) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3277083) (lf 8707709960891962720276) (lf 1597587)) (node (lf 3288670245) (lf 107214464221236) (lf 3288670245) (lf 3288670245)) (node (lf 11953940559313576148996) (lf 7822176177757792567324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121000009) (lf 1135012667536048192) (lf 8121000009) (lf 8121000009))) (node (node (lf 87420906365063) (lf 3539285) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664227982) (lf 1135023667417153620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972615) (lf 9150611967044938924060) (lf 14966972615) (lf 14966972615)) (node (lf 70926084202605) (lf 16577101844) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1677893641) (lf 138551552508028) (lf 1677893641) (lf 1677893641)) (node (lf 1466519) (lf 864776900026302492) (lf 1466519) (lf 1466519)) (node (lf 14295834777) (lf 810740299420041256) (lf 14295834777) (lf 14295834777)) (node (lf 8523849851) (lf 120955406614536) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080612377) (lf 1116979578335592478) (lf 2080612377) (lf 2080612377)) (node (lf 103916399599773) (lf 136349106503776) (lf 103916399599773) (lf 103916399599773)) (node (lf 1144036915530088606) (lf 7896161321232462676012) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9408965512754617893054) (lf 129752707727386) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 882795696851320965) (lf 3309867) (lf 7231916400593078714404) (lf 882795696851320965)) (node (lf 828759099802173576) (lf 1035935129162006586) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 127008023060679) (lf 774704904257503260) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 8486529204579442917448) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 3178857) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526761) (lf 125357412614240) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916691) (lf 6862963501421172195358) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 16577691740) (lf 2007219) (lf 2007219))) (node (node (lf 120407194837147) (lf 1026927927625547800) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639529) (lf 1134993977180651550) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 9150485872852442087464) (lf 14967070931) (lf 14967070931)) (node (lf 68727732019293) (lf 7305604282303086018568) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 811043) (lf 1035935127954047016) (lf 811043) (lf 811043)) (node (lf 9298010295745849426076) (lf 6198817661073102192664) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 1135001672419770412) (lf 1876069) (lf 1876069)) (node (lf 70926889525313) (lf 122057602613296) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 8117450194722365145136) (lf 13356032135)) (node (lf 7315365933) (lf 1035935129564659776) (lf 7315365933) (lf 7315365933)) (node (lf 13490512009) (lf 810733702350274588) (lf 13490512009) (lf 13490512009)) (node (lf 13429788191944845590572) (lf 125351842578528) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980840616371454885892) (lf 3359091) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 417811) (lf 1117018065000661092) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 9150449838557864919070) (lf 14295916741) (lf 14295916741)) (node (lf 8389566565) (lf 999897533097164814) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093878293) (lf 783712106397941788) (lf 4093878293) (lf 4093878293)) (node (lf 94905178124558541550665754) (lf 954857688666898476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 1035920280788975656) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 8781641045777941495816) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125906229436579) (lf 1026927928967725100) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575999) (lf 7084324427007554584600) (lf 8657575999) (lf 8657575999)) (node (lf 1099008066820260036) (lf 864790090944610356) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162371) (lf 140750642741316) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3522835) (lf 9445579720543152078862) (lf 1138821)) (node (lf 11342766215) (lf 864790093830291508) (lf 11342766215) (lf 11342766215)) (node (lf 1597507) (lf 7084261378811794538524) (lf 1597507) (lf 1597507)) (node (lf 8121016421) (lf 963875880890449984) (lf 8121016421) (lf 8121016421))) (node (node (lf 7379454313395251101828) (lf 3293511) (lf 8781641078763290329156) (lf 7379454313395251101828)) (node (lf 7449468943) (lf 1144024265844047944) (lf 7449468943) (lf 7449468943)) (node (lf 1053962173398139018) (lf 954848890426392604) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 140203773485287) (lf 9127780360) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 84023517438318590189256710) (lf 3441023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6936804533563976614036) (lf 1144050657881211000) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967038103) (lf 8412490009113151242280) (lf 14967038103) (lf 14967038103)) (node (lf 974935) (lf 1071964475467087940) (lf 974935) (lf 974935))) (node (node (lf 122606218076311) (lf 1135014318951071772) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311925) (lf 1026930675867746376) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451359) (lf 7822257251347178405932) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711701987074490430) (lf 120956211920916) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1409359877) (lf 3211553) (lf 8781532965983954173972) (lf 1409359877)) (node (lf 89462576903014139050622984) (lf 1135014320561684532) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 954873085387358340) (lf 8486258964412544385052) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121098281) (lf 9372081002112122585152) (lf 8121098281) (lf 8121098281))) (node (node (lf 113810124972175) (lf 3178845) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416622121) (lf 1026938372113596502) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972559) (lf 1116978477548830748) (lf 14966972559) (lf 14966972559)) (node (lf 70926084202545) (lf 16577232932) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10268893321) (lf 878294296514854936) (lf 10268893321) (lf 10268893321)) (node (lf 1368215) (lf 85771571560476) (lf 1368215) (lf 1368215)) (node (lf 117661972889752) (lf 864783493874843688) (lf 117661972889752) (lf 117661972889752)) (node (lf 17114833147) (lf 140746616209416) (lf 17114833147) (lf 17114833147))) (node (node (lf 6509813785) (lf 878296496611885096) (lf 6509813785) (lf 6509813785)) (node (lf 106115557138589) (lf 125353990160484) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329693) (lf 963864884700430380) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841377) (lf 103365099356196) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 7231970443788607258660) (lf 2617319431)) (node (lf 7181131821) (lf 1116999922454822970) (lf 7181131821) (lf 7181131821)) (node (lf 8486430125394151096454) (lf 9371720694350722990108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 9150620998433449492552) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 3195245) (lf 10134659219) (lf 10134659219)) (node (lf 97318524493969) (lf 13087146080) (lf 97318524493969) (lf 97318524493969)) (node (lf 1744981) (lf 774706003769131038) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 15839158380) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 107212585173016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 837761899331797032) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 954855487496159272) (lf 16846119067) (lf 16846119067)) (node (lf 68727329366109) (lf 9445471630853560107016) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1017911383462019235) (lf 1116999921246863400) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575611) (lf 711652311524687896) (lf 12953575611) (lf 12953575611)) (node (lf 7315693637) (lf 810743597954924590) (lf 7315693637) (lf 7315693637)) (node (lf 70926620958785) (lf 107764756545596) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9740061028098481635332) (lf 3326269) (lf 8117459201921619902512) (lf 9740061028098481635332)) (node (lf 103915728511141) (lf 1116999922857476160) (lf 103915728511141) (lf 103915728511141)) (node (lf 647235) (lf 837755300114546716) (lf 647235) (lf 647235)) (node (lf 138554371817700) (lf 136347495825504) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 99516339626131) (lf 3408249) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466515) (lf 1144039662764933220) (lf 1466515) (lf 1466515)) (node (lf 16443482325) (lf 86868935573534) (lf 16443482325) (lf 16443482325)) (node (lf 7852564533) (lf 999897533902471194) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914386186389) (lf 864776899690758172) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 1116987275252531244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766869) (lf 1134999473396514856) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224653533) (lf 90169483231246) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125906229469349) (lf 1116987274916986924) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362543153) (lf 6641611576436974796824) (lf 4362543153) (lf 4362543153)) (node (lf 9003074083391570215076) (lf 8486403092794760036404) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3449251) (lf 130855172161606) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 9445615749340171108366) (lf 1138823)) (node (lf 11745419399) (lf 963869285632622644) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 711654510547943452) (lf 1630403) (lf 1630403)) (node (lf 7584145481) (lf 1116998268757999680) (lf 7584145481) (lf 7584145481))) (node (node (lf 1171595) (lf 3244363) (lf 8191345269503022563398) (lf 1171595)) (node (lf 131403519221903) (lf 1026937272601968724) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 963856089681149980) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452463) (lf 806234502379896840) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 107214061830190) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 783709907710230552) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9076798001593970114710) (lf 9297933724652820332584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 78074452492296) (lf 2023639) (lf 2023639))) (node (node (lf 122606218043535) (lf 954849991749959710) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899919622172) (lf 1135017066924834888) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658223678075989245982) (lf 9150422824656682041388) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304358887615) (lf 140747421515796) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 8781641052375011262484) (lf 4630683653)) (node (lf 101716705222821) (lf 878307492936286266) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 9371702679952213475356) (lf 1630279) (lf 1630279)) (node (lf 13282160192310947151912) (lf 9298113886230101524552) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 7600842263877932630150) (lf 3293533) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695672361) (lf 117657073221718) (lf 62125695672361) (lf 62125695672361)) (node (lf 13826064528) (lf 6420223629252828135454) (lf 13826064528) (lf 13826064528)) (node (lf 8657969201) (lf 16577429564) (lf 8657969201) (lf 8657969201))) (node (node (lf 828746454143238280) (lf 864774700667502616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515577) (lf 774706006990356510) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 9150449844055423057960) (lf 1794139) (lf 1794139)) (node (lf 17114816747) (lf 5682263782215928414216) (lf 17114816747) (lf 17114816747))) (node (node (lf 6510092317) (lf 864783496760524840) (lf 6510092317) (lf 6510092317)) (node (lf 139101174472861) (lf 1117019161089736806) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 94565516967980) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808577) (lf 122056797306916) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 8117450188125295378468) (lf 9597689991)) (node (lf 1342130966965354530) (lf 954868683447631936) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 40136939708425) (lf 8486285986010308657180) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478821) (lf 1144024264971518024) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 138551552344160) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995510293) (lf 7379481342685233922078) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859795) (lf 15973376110) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539877081226) (lf 1135014318682636312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 1035920282936459304) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057755) (lf 1035920280117837864) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 8117450172732132589576) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 55528894308389) (lf 878300894926897196) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 756688306724732952) (lf 12819325103) (lf 12819325103)) (node (lf 59930162274341) (lf 95665028595758) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358969537) (lf 129754989428796) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9740205152083657170950) (lf 3440961) (lf 7305793462074738245692) (lf 9740205152083657170950)) (node (lf 103365905588388) (lf 1144021520621748288) (lf 103365905588388) (lf 103365905588388)) (node (lf 876611) (lf 864776897878818844) (lf 876611) (lf 876611)) (node (lf 138554371768492) (lf 1144050653250650208) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 99516071190661) (lf 3506553) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 1117019164512288870) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416725) (lf 1026907583976079390) (lf 16443416725) (lf 16443416725)) (node (lf 16712114389) (lf 1112496871911751728) (lf 16712114389) (lf 16712114389))) (node (node (lf 103364630364308) (lf 954848892238331932) (lf 103364630364308) (lf 103364630364308)) (node (lf 35738222026805) (lf 95667176079406) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510666338460) (lf 9372080988917983051816) (lf 121510666338460) (lf 121510666338460)) (node (lf 139104664527037) (lf 108861181181966) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125906229436549) (lf 1144021519279570988) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744829) (lf 810731502253277208) (lf 141300197744829) (lf 141300197744829)) (node (lf 6913024071) (lf 1144013269855240244) (lf 6913024071) (lf 6913024071)) (node (lf 3178761) (lf 130856648556636) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p33315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c0158455064a251a4a8c5c30c21251e31c8af90c22170c3198ae89287296c0e08a82928321f449dc90910c121a619383230142027c0d145f98e861eaa2d4c3270646028404f81b50346267a114c34305d608c411490d7060d0aae3fe8869063d01d638c82ab0e560d941af80750a4e250a03ac71905561cac2fc836506be26fc00f8017013201d42918a6315661f6455f40758e321cac1ac8365064e0c8c050809f0056009c00b810b0a6e10dc2d48a211536252454180e7022201d47a18947134916a638c872b06ca14dc1ac835f064e0c8c050809f128216a450b893b0f8a044451c9137133516a600b802b086e009c38c872b06b20d94085835f064e0c8c050809f0b52297c49f8a5b01ce044403a89511339251e4a381ac8b53005c0158437004e1c64395835906ca042c19383230142027c3ec87c5151204442d4899f226e2ac22d4c0a1013e044407385a9152e26cc03a8951835a3d0c4a3c515229d16a639b87ab0b5226b24a0c027002e042c24980a1013e44c42be81111282251c073895114f226c43e281ad0b522c624a8c7d10aca254452d4947955a1f4452f4941946a1f4450b42ab937e1bf438082ab143e289c293863314350aae0148701002e1bf410386ff0df626fc2498027003e251c293852b013215f408582ab12822a7c3198a80928325040ef894d15e22a1c073856512a301d47a3494192a22534319894092a3039c8158f410aca01d454949478df62b1455987cd157d17e61af83650bf2148c4a1ca63128e070455945f992a20d941af85f91286297c0e08a9a92a30d641b2835f1276285c0e08a208bf3009c00b835906ca042c1af89bf003e17e454480e712a2149c04c8e9b00ea296c54187d91515254619383230142027c53181b5034626822fcc35f064a0c8c4df809f12a2282c53189ab0bf2083c50282af0d3e2afc3e18ac8941726fc1af85271416296c31c8a709417005c00f83650a4e02644df89511512039c013835902160c9c19283230e32122c050809f0056282c36c8611222e06b40e08a831e7e26924a8ca41004e005c1ac836502160c9c19180a1013e45340d6895094172a2450581c115c21f0c5694a0b86460c84050837b002e007c1b2852701320d643938719137e00a43d487ab0d3e144437285c3040e0aac3ec8a511416083c2fc4a8986ca0d7c522c93f12921f644aa4a418422452c2fc8a4113570c8c19080a1148a0dec3a1873d15921ee45624951803e005c4a88abb1356039c293809915123cfe03a8f3ea29b009c00b835906ca042c015801f229a254455d80e70a4e145404c8437151201d47a1914f88ba3d128a6c211229617e4520832706460c84249848b0142027c522837b0e86068c2da4a4186460c8405085270c4e2a0c52087c506f61d0c54b514b86be298c293862714b517e637c82eb06ca1c9c1af833f0056005c1e8837f063e21a43fe885f060a0c0c07381d903b6077c4a38939129a149c21b91310cea17e24dfc9bf13a9437e26490df01f526fe4e889c50e321f643e689bf13b20d7c8a4c6fb0e55451e1ee8737023304643d551458dba0cf28a1c7370dc90466249848b0142027c0158029003e005c2d6811903454506385831c9e7f028404f8f391e92064c79f42ab802e00ac21c894915362b345108a83084e077c155513f834616b289eca750fb22b6289dc1671f2d44e60b58fa6904f1fe441351378b5206b285dc2f3217544d6179871b0e861b9218cc2f106310c76178831ca26700a400b8207040a0f0c1415131929225743e8893ea25f04e404c512d84da3f4285dc743217544ae48988b09ea71cdc3d442ab80ea3d4a154c2a906620aaa894c1d10449449e444881f91ce207a892c54d02b11e3617983750da20cf218bc2f1062d1e2e3c686c90f15448e179873d06f1448617983728be71c7410e85c90c1d10562f986cb0bf1104620a83230821447e6a18d370f7a34fa88ece231cf61f5473f511b8e1217ba88cc361049d102620484010679445e28a8454a22b44142eb88d3911618fc3f9c7f311a5444e46c888791ea221a22bc41f08ad444658a8ad90f8a29d2887c79d0d5212442d542518432184a125c24b064a094208cc11b023216b42498032a21b027c05f510b8442170c30750e788c2439a884c6bb2205441e4808848a20b10642eb803b085d440e2eb866aa203239c45e50ff8832177c21750fd8e061b9287dc039046201ea427c7f3109d43e63278496a1ef010420c842f03ce43d644588439192210a879c54f0dc943c632786789097240c42550ef852a02a2876c0a92187430c42550eb895a1302874c553092d439e02c807aa1cb1924148825aa1c7010411785dd03c943861ae8412a1bf1b1445990dd921223c2447c901111d436e358866aa1b3191c33550d7863e217c4898868a1ab090404b50d38a821672868c05b0151433e25584c0a19b02a423d825aa197240440550c98ffe431e4808828a18b20ac861c9031019210647a8840a18312b405f50bf8aca1bc43ae40fb8992143a079c0f301f600ca85ec71d04320cf285dc3e306f542e61f1874306ed42de25c80c2a16b42d4744862d1ae142d630a861b1ae942ce30a86191cb542c610c860ea15f147c08e853c889f086422786109cdb42bc736861d1cdd42be31486171ce542b61a0837f07f5379e16082b51bcd) (ReplayFast.packedGroup 6 0x1fe429c84930afa15fc050817f135a0efc1d9878312ee0444412c7d7127e29f43a68229836e2672088c2630052005c10087210a7214f438889c5153625245708a471442299c41286eb0e9a076c07383d108e6269479281110451209e41388fe8ff301d427c84f509ee1fe24bbc7bd0f7e299a458c0a105e622c247ec7370f0d23b616f8920908f211c47688fc927300a400b827f0cea081a49ac2f106a60c6a3fcc49301421fe40bf8581224624d449c87d312aa06f44c64939814205fc51089491306291c07183891f2124d6050817f05e20c6c1a989b1129225dc4c147f98b5215ec3c187f9126a27140de89688ff31fe449c894913d2260c1de89778376299a49cc7d712ee0ef44b681bd127125de49f81bd12ed26fe4f187d713d11fe63fc83b9136226ce53387d515a526c63e989598fae29c23fcc2630052005c10087f9104b18c420a8acc8ff318c420a8987037a25322d4c5a9138a1f244ec47f7927623da3b0c9e90f9227ea2d4c63706d72c243e48ad280eb02840148017137e01d42d48a3105d60d0c1b5855b104a1fe456c895909f215ec27a817f16220df437987d114ea0eec1d389f7040229540ed87330606218c3fb890b0ec2196c333841515d9256656c8959092602840138017021615f40bf83bf143d26be27c857c8ff30dac3fc8075137e124c4d8857c8ff301d441280a1013e2b643fc83bf14ea44440dc89af1047046c1f481a28ff301d44128ad90b5228c4050817f224604ec52a87f906fe29d420783dd160a1f0458a47f980ea028441289bf0b5228c41b5817f01c215ec55486f90ab60d0c175830510ca1fe445684e709922b0c2948822936314bc411486189f20432412c0751322028404f8ad9037a06cc0df8959135e29d408d81a987b6068a0d2c1a5066606a21b5c07501420dac0c089910ffa2b6405085bd14151ff605089b286d701d44df836b10451fd638d914686d703844d889bf00ea16a4518834305d602840148027002e14bc2908ad912b2041456181830e2e044c1be87fd077e0eec1d38b1113ee080452a86f303b60c1443087f5104a04cc2de836b208d26c64df80750b5228c41a180a1004e005c5548a35147a2c444d8810d03060efc3fe49b1814206044c880e9140a26c251eca3115521be417580a1004e005c51e818103060384085837d0a520c1456c8ac310ca159426487f9115a139a51ecaa91462009c00b8991021a03a42b589b09473240c41b4a35937e01d44114a178bde258636c87848ffb44f4582474d87d21d322d4c7fd00ea285c4c885a913591ff603a8a17132203f44ac896102fa2b643fe8a1f838229d23fecad906a6103c1ed87fc92c301d450b89611321286e383878892c302844b08182942f01d42d48aa9137e124c0508027002e058450b810702722b642bf85671f563cbc0b282311fb60c3c7de4a1782c216a4249857f00ea16a455480a1140a26c4505c1631f5526c605089b0940b159c56c49b3a2763e2a4d8d13b204926b624980a1030205fc1e2857c9357122c25e49a1892615fa4b0c3b7078a29d458887cf160925762e185ee91630f5c1b94823952218e458247fd836e26ba3a6c0a1013e048c89b45a980ea2c1456c870d05e21f343e0913d16222c541a983b90e6e0c6c27c878880eb01d408c8a210e3216a4395835f142e1f6451645a98df628d43e68a2c87df1c6437e8951064a1caa08cc7190e020d64395407580520be400b87190b521cac37e82070dfe1bec37389bf00ea1d3408c8aad0f9a2a9208cc9bf00ea1c642d4872b0dce1bf437d86ff00520be400b82070e9a0fbc364811915e21f345744119892615f428387190c661ff42998a930f6e2a5c1ee81188ffb077c1a182f9004e005c08587fd12ba1f344aa47fd85d61c5c08980e7060e40ac42f85b70ffa22c23a6c4930afa00ac00b843d06860be41758717004e2a6c5668add0992077c3198a830a66042c4a480e7060e40ac814885f0e9a174c47743ef86860bac38b882312c22a6c5668add03be0e5c18188610fea20943198a830a6644c408980e702660fbc114496190461f4457881c1226214cc3198a92928724244124823892615f40158017087a0be40138a5f14ce29ac53c81df0aca417c2138a5b0a66042c89880e7205516a64df82f900ea1c5c28387190926122c050809f004e005c1908323064e0d7c3938365128614b408585a912c2297c533893f0df2039c08989a1147a26ac53e882314be1be45338493014215f453c8565204a0dae1b5822893571c5c1ea8228934302841bd873d0e8629e43db8a7c92c3141c015802709261354193832306421c5c4b0811303822a6c37c80e713561b644d08a470e7a44d456e87b915c1268637c8717134126ae050837b148e26861e8822891df1ff447786c4916322c407d49618926122c050809f12c116a603a85070926250c296836506be0c9c19189bf06861c6424580a1013e26842d48961a26225243e2896110471cdc89f87aa8b530c8c1a185a902260bac38b80a109921be40738133104620943fe87f51162218445480fb060a139c1be837f0b6e448452349a18e2e297c533893f09921be407381130266208c41287fd0fea22c445480fb0b6e139a4cfc93b1049266e19283230f521b64307494783822b324a1c36506be01d42838719137e29144a186270916)) (q (ReplayFast.packedGroup 6 0x8d403f517583e6092a8b9c421092d45c620e804d08714216840875121092a2e0508a8aa1730bcc85c4477807e11e423b84df0ae610b445ec8bd11ce22228b7c071006545b67fd816d1f5945ae3a087aaa2d31d6433651679af635943de8d7ea2cb1e2c1418dcea2c71e7c15186a8a2b70f6c8ad81aa86ef0bcc1f08376a2c305940b98faaa2bf16f42b8515d85e60dda8adc32708154566372902b0846125a8abc325054d20a641480ed120220628aac03b1fd9454e1f882c890bb21e442e5149802a45228a8c23521cd23c647886c4a29f052c006825ea29b046c1f281a2a297008c102514980460802559c1651565451e4738804a27f1e8c372513d804a125a89bc2831b4144c6076881b90020206481881a80ff0204000807e86670ccc2054803859a200c47a8856954b014c552470f862a1c3a40ec8f510394496068814aa22320a44808882a1af0854153437585e60dd282fc09f00be031405e5047838620a44808834a057195c32a86e4a0530fc40e35025802a008c14182049e830d4c2054f3f883a011c23984389287081c186833c9153250c4544e9b84d219b258cc12f006e03440754b15805e125a588c7a50b612c363ce86a896131cf41ba4ae1892e2b7621186e495b30a3c1644873920621ca569c35d08152b262db8570958b0d6c2064ac3861a042a55fd10711a92aee23c8a2090eb239c43a4ab386d20e7a558c8e710752126424890110a52aa648188b8954b08d403d4a9b8a8e16c254bc5470f3a16c2549c0a101b24492548c3f905912a2e06c855302b116d638f871b0b692a2638f871b0b552a0e19686e10c1d2a0638d8729133529f601d85dd0462234e469842e94f3041c1db810a905f239c4174a758a2a16aa538c7690eea1b9229dc7290a75299e2d988be94c70bdc17a803290b7232442d48dd8096140421b45b3919223722d7c5b3090e16ba52fc489092216b22fcc71b07c617e23d5c71b0f55296e0238473087529561b1824e94a30bc407e835706350dce17983729017202c48087fe914b2294241437387c20dca523c3dd081925b603d894991ea200a152c2a504421a8a49fc80d11af240c46b41118f620442499c0a1013e0f6c09181a2845308a4533896d129108a61148933127d08a60e082288353124c050848b013e16c42d5851703512916245809f148312f42618a3d88ea032a476c09f07b223b251ac32508250dbe176836e922721ec488c913122125064a083fa946315140c98146945b0ccc2094a2181a2051a50fc80d110b240c4424a0b8142027c1f282a5066e068a4d2c41b093e016c22380a712df224c47a880e90c723ec431486d922621b2499c1b9126525b60da81c1134925664b7897304a625b24a8c2190c2123fe1ec8a208ffb1ff448c47f5866604fa3a6c3c70305044603a811113662562088c74d00ea0d6c1df81110e0616a44a88b05131a1fd447f495180ea0d6c08887030b521d341df8a1f0fea23fc50547f58e060ee41df84950916027c0158027003e005c38d873707ba1eac7a98a210d4e08642e18951222e145423387f50bde04143c187fc9443085416a82a4943f260c3e9899082231d3403a83bd002e0ee4014820906b6287c12482e112520444496c71922910446088892c943f125424583310672085410c86a71ea623fc8a48b0514172c543e08ad8940b14542d649fb88ea093a4f9c4ed0dc927161ed84128e9b01d43a689b38e320d8c8a4499d87ce1a9a4acc99d15a62564582499da27a26743e98a668e9b01d44e289b315b21f043a68b14936701d447f899d0fa626cc53349c580ea2b4c58287d711fe29c44d9c35b07ba103a4cec7d50fae2b4a4bbc3310646093a412c97722211d36582913d06b60f7420682e112591cae38c83630e5516a638c872a82231f4c490407580ea20943eb87bd0fa616a40888a7113a22c343a685290fe920962d4811100ea27144ce88250fea14a431d8a82933b26cc03a497792ee26724d8c1751f55219e0148017126a0c741da82048ffb26c43fe45a98b5201d21b5c3e306d51fee3fd8866860b0bac182495592aa25a24f4c71b0e6e1e9a4f1c909115127662c189b1814226c2413c827026526c60b181711f5526b617883b906a61c1c18d49558c7625ea3a6c6370e9924e638e895091db104c19282a48e9b18ec545436b81420bcc3a1837a822301d4088874d12aa0dac4f488250e6e26cc1de878b0f121c1c476893892ab01d43e987bd13a22c3403a836b12aa01d43e9874d0222028401480170e6e27cc1de88b10f1626b43c4818514a219d4383898d040e2ba4516838903be3eda4ceca7d0fae2b823a6c0750e9a25544d948f991f623e24aac9b100e91d3603a874d06d70dac3e387d315b91d3603a81110e9a098c0148017077e0ee4100899d002e009c08289d912aa18dc4c649d994421f4c516495583b618dc7c680e312a9267603a89c50fa627423a6c2630e9a1f4c3e487bd133926fe34f82ae935b009c00b87370f121c14383810a933b12545868b090f161cdc33c87f98e061e223a6c9c50c6e2b4a088c0750e42124c01380170ff215fc29c811102fa042c3a68353081e0f7447fc8ff104b2b843dd8ad28e9b25dc41289771292299c570874d036a269247fc7d30f7a2c32088c0750ff2124c2be857f014204440bf83bf078e26fa088c0750e42) (ReplayFast.packedGroup 6 0x51a561c13b158522ce324825a8333019c034833c832b06640ca450f8992143c27389e3116513f627e917aa3b3150c0c591d9028d497e0118206a1d340ac874525d827604d419e525ba18602aa8c7c41f231d49660c480a6a4af493492ac1c524a72ac4408512f808644ba928c06f06794936251924c9577062c55d80a6a49f0344076524d8322029a925c04309f204e408352498a221352923c64f21d30284874524587c222aa921c5eb2411490611890e6a47f014c03c523d825e01e2910d221101948ee2db856ca19b0a3c0e690cca31f193c8c752398946064c055523783d600ca91ac1050e1a041a919c49d0c02110a918c653245f1944372522d8cf6125c3a5853f0ae548ae10082050bd20c6a914c447051217ec35351b18c9207348d85227a2fa1b943298496a44b173c217522390422312910c6491041478e24e91e2a43f144c26a52078946481a90ec0db09a9486e0168204a43317ac8b8518ba3160c6a90bc49f0c020a5c90ac447021f25bc8684109821e0064084520d8bd2178c90652138ce6125a908c5550dc945ce3be876b22fa45cc372520f8bf6111a906d17d0b0215fc3b589f2a4170f7c45552098c9e09e433c52078326029a902c45d23f5480e34888e311ca212c44990e52403002422351ff8ee21b928fec7770ced47ee2ee842ea3f3137c21651f78e821eba8fac7ed0fd61cdc3d751f387c61d0c3d751f18b86183a88ac4a52229468624e91a0a3df019c19e51b5894a46d28f6c23508c601ec8c8842ca3d7194c32884fb89de13ec37251e98a8215ba8f1c5dd08ba478a8f3c88f110547962ee8463085d478e21786011106223c22351e1911e1ffa8e9d1d323b9473601f91cca3bf1e742d551dd81a205ac0a343778e8e0dda8edd0cb014d47664178811014d475e40680a6a3ab1c2428251d3a22246a28e8c1cd04b5473e44185430fe147362eb91a8a1d312d487451cb88e645ea8e4c7510d7a19b28e2c2692389471e28a8452a38b0a3c8e1880d0151470e4258647051e2084008825aa383191c41051bf88be10b28dec7f111a946de8db825aa37722dc2b751b98fe2235488451b790a222928dac05321dd46ce315862d00f546c614b825aa35f180434851ad8a8222928d5c1d1006517b62a181488bcb17942f686e4a353137c21945f18dfa170c2f851a791921a428d1d0c70a86468c0a351a588a200ca8d1c00f0fe144962a19124a3431804223519f888e4676348919b9192225a8ccc5fb0f1e1a3a280c0d902b110f602585010879465e32387f0a32b014c05351638962115288bc4b901814456029910f852e02a2859c053015142be1488d86a15b12cc03580c2962316c4586c74307c60dd2584c29521a12a5e0c98a3114fb001c053499b8c8a0a543494245801202b211ec23d048a0cf2484c28f21a1241e14780a891a71064469490388c629f2480c71f215d219e1a9886691f7118c88a48f5896a443a479c4b922c523c625a8b0c91c312d458848cd84ca44b2461c71b13351c8e2579116885b10642164431883210c2219c419086510ae20c842a885f1064217450d8e2e1432287c7170a1d03ee38b80fa8e231c4439147958e261e523cbc7130f2d1e4e38987928887106c221444988361122223c41b088d0c0630b90b285d70bac180430385d60c0a183c2eb060d111620d8444915b0f4485648ab85e62c22440c4b5152d035644080d490f323ec455487790f221da428c87910a1211643c8844906721e4419481590f22052410c9031041004e4818012907f240c41f48a3919a22b2450c90911e1227e484890690df2424437411791ea045a449c8f511251fc648087f08fdf24043f7489d9202238244dc90111851b1647986c489072284241486b913e120a410c89d0905205e45184828fe3226c241431f90d60c7a08bc821022d035640b80d480271fc400947ef8fde004a8c9c0a1013e0692885c41908c6175c01d9184a1a3127c8685105808e10e252dc41d14b5254638e89509ea71c6c7a950c18e3a442a128c71d04a1056e050815a82af02840ab415d814205720afc0a102bd42de231910488b3107c22c4453883e114a05dc09f017542c604f90b68187027c06147a78e361e9a1bdc2f306f50de617983788f5f1c6c3d747a98e361ea20acc0a102b1135621084d48f5b1c6c3d640df85ee037a18dc2f10635184638e86108c1b1c74306505f8e3a42c2307c71d0c1d184e38e861288ab107c22a45cd8846173221ac41d086910f620e843c8877107421d4439883a10e20ebc2f503ad113e38f844e8183027c06040bd813e02f2541c09f2181147e38f851e817f12e405f46d78dae2a0a46ec41d11b9239e256905e80eb1ec403a48c791ce231a8c8c8851001463e2588496a2fb152c8be4a05895e2812474c4870afd0a6614c833c91932324474518d8f221a4a14fc29f0d4d10de023841d09ea11cc21b518b809208128c4c06100c60cf28c3c6010c7946162179183a22619aa04ec4d70139202643c8808813b141c09485368137026c00a809ca303107427a804d086d43763ac857084170c7c36290dd10d5080e105801b040502fe04f8069054202fa8bfc35306ba04120cac195067945f62a486e4a28f0a24162482b920620aa41dd147107528e6016810a917315c40e58a39117145ee20e8436a2f33e940b38fdaa2ef))) (q (q (ReplayFast.packedGroup 6 0x45746c9838d1bd9324e1ca83890736324c9c4915d1b3d324e7028377036633ba638c7070d921f5c3de87d318e20e246498e310bf2380a649d39522ba0f747034c7198e24e541ee8dfe98e337cc98683e90366338a457c7070df622bc6498c710fa631ba649c3f50df61c0c64986c9195e32049c4915d18a60e1c63c4caf8fa618c463f841105c230e2649ccaf0fa632b2636c4c909cd22be38387050e061bec3738ca71946324c6368347084e321c2948c9d0992139c45787fb0bba0c1a817c1090afe409e81783f50a8e153482090270b7605940c68c7d183a0f6c0d38327081d4e661fc906aa72f01ac25984548a1f166408a850ea72b0d742075393966a18c45944b15962a0572233c4670869230e46185aaa4bf005492f5391895212fa9c7c4ad09851fd61ae87f5081d4e363fb8306a717023c9a3538985be10428f2c04123c94e1e024810b270b00b410353838a0e4e0624f9334a6ff1df43b9900a9757064c8ca4b95972a2e842138baa9bd305f40844d8b8dd61c42623c3e90f590e661cc839b071a37a2621cd8b1b1a310c1bf8c469b1b362c1c183891b19395e1b48fae9a9f395c6a7861d1a954df613c930ea6f7014c8ed807a90c30bc417b88609b1731146c583951b294d969b28fd104de3f1a9bcc26b1f814da60809368a6ef00ec03c4b5d96ba18dc5db53758ef616129b9c88308592a5e86390cb09462a5a9b8c09104954dbe029805b1e594db68c890e6a6d7048401949038832240a9b4c70d06394d969b28fdf04e23f02052c05301494d9e44f8914a693016c24f80ac9c8b39146a3862d1c914d1e9a49346a6cb09cc13a8fb6a6c7124433b53618c4a32ca9afc86d1209395e31b86211cad4d7630f86350c7235c29adc491090e4d6638e871b0d454d5e029807aa6ab01240825353910a21528f6c03b23d94d462eb85d91df54d3e16492e121a14d3691c934ba18a28c2969c0490212041c17892d2a6934d249a586390c5635b29a5d3491aea18cc74353498c6a18ec3178d6aa68f4d1c9a48e510c62396a9a4c62d0c6e394a9a3cd4d1a9e18a46a45345883e4a94391806b01954d0e25584bca68306242d6533f94fa051a99ec88523f14cee02d84469577058c55d5339812a025c10a8136a66f1e442ce533580b611128eec54323b9230645e857290ef21dc460533386d22294428825ca66310b445e856ea65f0c2c082532d8c8e097a995c05908894ca623780990a5611524cfc307133e04ca993c11904014c96110860ea647154c0ad4a638066298c10d833ca6431ce439d8496a63f00540118208a63b0a4412e531b8e6a0dba8aec3d722b94c66378856b0eb94c5e03584b322194c561e28a50a6271c1c5285311a622353c6a586171a914c4698886310c4a393a988ce570c36394a987c64f0cf54c3639b87aa95931504564530b8a8e4bb625a84968fe7106c976463f8c0218fc3f98896a6130fa43d7530789aa48ba982c6430e9619ea981c4d524614c062bf85850a7e1d2c3f888d50cd94bfe24492fd94be16ac1f487a8825b04b428752fb8c9e19da949d2930a014be62488678a5ef12442bf52f5806e48f2979c4ed09ee48c28efc4b523bd476e8ed87fea45f19fc33c8739245d4bc60c485b0a3af03448eb52ef8316029a422c84511bd4bb68d0864510d54bae3ce85aea5d31ddc2be52e790021ffc41f888f03ca185422352e5896e16b2971c54310414b868658852a5bf128c0c880aaa1eb073402085dd21c643d421751858832175c35d9184a5bb154c0d552db8c9e1aa296cc4a30a8a493440a88a4a5af00ec24f845f232a287e50f842e9517066c54552af8e164aba96ac1cd03c94b4e06b833ca5a3469c40b52cf885e222c446884310120794004807aa59b191c96452cba446166a964c6bb22154b1e3a5867ca58b1cf48ae52c3a1ea0792960c03301ee082293fc26924fd4afe404807aa57b479c21751b984d246e295dc5c30dc919ae3238269237a19aa95cc0410bbe10ca95bc05b093e029a435c89310d54ad644290b6a567146422a526b91de49aa958c33703554abe0fd8318a55b166c2838454a5570a54055425b8c8e09a412d52a98c8e096a953c15d248a0562950d2a108594a96032841f08de1c8a877c4a521dd4a8e26f91f9254322f48f4529f8ea216f42ba529d852e434294dd0f521c54a5e444888d103e202494b80eca53316042bf87050e721b9294bc00700f11d0e068926087c71d0c1f187a8a52b014c01f923d232247e2949c3e102b947e601f91f8a523227c3ad525780de183c22945e7832216e492b45e18bc2179c372528f80b200dc230923d251b1ffc945c88f23414a268f4924d102a2302943c691250b23244094abb806e014c91e88010ffe20ac8658abaa4e7062c8ca51eb88ce45ea8ebc41b00b6062c00991d683af08742e481d6a1b7177c27dc64521b504f6023841d220a45ec2f091eb24e613ea09bc13d026e0cf2570c76b24622b82941c54324c216e486391baa50312843f8527f8c8e442214cc0bd0532443293ec3570635449e893842ca4f70a84151833ca4f313cc91852778a8e15fa93ac19f03420cf214cc3e5053147a62dc91e8a4e7155c24b5271856e3452937c17901b20572936c49702ba1d141ba526b920a1d6a934c887216d499e0f78032a4cb217c18152638646069a930c18d0a8a) (ReplayFast.packedGroup 6 0x3e7c9e78af1078a058c4c353cf8cca2ba29e6c26d20154f2e50589a8a74f0dfc9d353c9a6d225329e3c6f306094f1615882dd07f60d244e453c38142060c4c3838322f14f06525836b15e94efe3768302a77b0d4c9ddc70706314e9e1cb8a4b274e2bc29dcc0fd02fd276624980a101c205fc18d89870e0e1c344ec514d8142027c8a653b78dda31c29dac24104094ece0508f2306d23ca29d8d00b04da3f129d7c73306dd4eb61ef837aa7570f7c35453a98052005c9d4827704114ea6014801704120e6c10353a781420ec48914259a20e431c12e8259090200340a553a5913e23da92dc4a524b646c286ec4a521b94e8e1f3930c8ec30ed41dc87609267028404f81a50926122c49987dd0b554e863bd8580a73f0cdc1574103892602840bf8183020615f29cec7350f294e6e1aa870b03ee0c729ccc7350b261e52114d19304514dfe1ac831a9c030d64380831893ef127c70047618ec227da9bcc49506aa07c414283190e161c1c33b53658e1a040c49a53418ef219ea99cc27b0cf52ab6050817e932b1e0c33d497f801602a2491c9230ace15a4556492392fe15944ca4921924624840194a4786be1f7c523531d87ca4ce2956c4f90a6d431637e872a81d703ac2cd48cb902a232a518c193146243149a4528d87761042928c0ab25c20b22920c1cd21c948f63c086e480af151c25485b080ab015402b45198a32182c19e5229a36a0a549144bab89462eaa914d2e1058d4786372902b08464c2a8edc6492639091e1b08246862f0d5c18b519d895e471a86ed0dd0151457602d91a0a297123c01951378272026a87fd1db00f143de00a914aa1bb204c4648692a0d7008c2f98456a08300e4920502f893a46746f550279132205405448518d2221444754e57894e11b4715c06508ad206e2e1860c81d7232c40a80a680fb01f440d80ea9c4f478403e4e1b8a86062c0a44e1580be2a0a23fd0cb222911f602c8461251a439a12fc47d001e11fc70a83691062213c12f4e1586d205b40a54e1182e640a2707c30f0401381e0bb8a8a887b192421e46418bd2178c372463d8e420464320863d044e173c1014e0583224dea701c4b900d6181c22b4b158142155c1b88b149bdb127c6f64e0180b6432c4479229015120be323826f06d2120c40b882f109e052c006932c9bff010487f888b109e16cc2ef81cd04da191c87b932d0cde0be41b3874b079d37ce2a18167028d37c60b985b90a8243726f7c5411136432c2dc924d032201449564ded911e432c02d9335014e141c9a044bf894e11ac25f4deb80b2111a6cfc4710979366623584bc9b2710b445e856c9b1f222c2d9866899df1b7c36585c308721412657c0dd09a9324e0358723883e1c8a08ac7790cfd03ee08a80fa98e30d1c388406d80da4942603c361115e2b1619b824e915f02341b0813e907320e41f9939890730fd483547f5894e12a428f450f8336057a21ec7910d1d0c1e1b48d94823b1df43828703023a143c7f5411d8efa04740648f32823b10f408e830726fe1df438286fb07ea05bc0978839039616ec3fa8c93093e3fd422790028feb1bec382877d060e047421e816f025e4dfc1fa8839039601cc07087030ee61e0436588af0a721fd456248399072252497a805319252b1629a83f5158a1f4c713846b0c5a185469f89511c552b1629a8e2d1c4a11ac31886171a7a254471448af87ea01cc07088af0a7a1fd47048e0f0fa63832457cc930a0e00fc029923d0ffe223c222846b1fe910f63be87811fbd047637d87030e0a0c1c22d853d0a6a0474064845b01c204fc1b09346872b0b845624307a6fe1c1c3be87050e061dcc3c086fb072a0c1c7cd843d1fbe15e40b0817907ea16ec801844f09d612a47fa8f3308be00ec25e844f1fea13ac799805909523ebc45788010ffe2014415888f1562301c0e18189031616b47c28529018e0a0c2088bef14724d92603cfaf025206dc29c8507088a11e472b8148915f016403c807b248204a411393871f8110f621e8f9a8a1f11c421a44eb88ea04e429e444f88d6143a155c05908be01e202bc05705550e6e16e8282860f1df43c08fdf0df61e043b987030e0a1df4383937f072a0e6c373855b115e0fd460384111bde387c7088e19068a113c18381d918e20a1c6d0444f8d961b9c43288a309d631b42138e150c62185c7048d37089e386a603c6fb0f021c0c9bf877307ea301c9c482dd1c3e38643188d36980f1bec3c087030e0a1df4383937f072a1dcc1cd83f5180e3e6c51c937898e337bc0f08e189473012451c8208980f36846e08dbd05c218c468a48af980e302c45783f5180522be20882e10c622f7a1cdc39b02f23e6a1cdcc71115e04a47ef839b07ea05848018faf039620d454b8c93818e3e121cdc3f5073531c60bf843d887a3faa457c1291fbe05841fa81cb106a20e48658949073603240638faf1e663e1401d818b00a6465403c849f08b63fd4287c5150a690e6e2088def1c3e38743dd8e23217238041c39136872b4dfc383877d0e0a1c0c3b987810ab640bc2bf85470a9a409c21e8feb1fbe1c1c38287030d9222bc638839507ea37bc9c4915d1b1e0e346f543958d921b9c1ca83890736324c7088e191c02109c1bb85f91c1233ac71185290a1e3852649d38922ba3662638c7070df61b246388c93195e06fc6f84cafa712)) (q (ReplayFast.packedGroup 6 0x266e358899a91cf127c4734e1b82ce386a12fc01104bd481613492cc9a9f4d746a742ef8082481206ac2ef01a946a601f91a8a5470d1c9df527d893e4cea927c3d5273949261ea931aa417153c924512582d644928c1d183085d471e25b81a107ce030a70ac0c51c2946ae1dc93bca3330d5c9b451938e0e4c528c5c4890cf545e63c1867ea29b1e0c99c512fa316080a895c45d2341436e032846d154943562539048a19b046c0d550498192130280bc6b10d2140562a0859a9c1f16dc99b4def82764cba552c045154931c638585ee95eb09f433c499d933a1a8a578c04527692bb6441842e95d3170c82f4ae588de44ba56ec0491c1d2a4e0bc8a92959b09cc86d4ab78a8e15f2556c1712545219e0628866954b032486a4a9f895212f2543c60111a521362538454908321044264a6b81ea00ca525c0532499289e2a08570941723bc482875c940f108456e49c988c627224ecc9d9085d27b62318aa493b3186c6f549c9846a21f485b49bf8a9a15fa4d4c05308c64bd23a1c1630e85261e2b88643258d25360b1924e928f27dc3ff41e580ee00240f24933895e14548e391990b5d249620d854109361fc248ac4610fe513f62548d9e8097012c23884fc86ef128c6f7415582aa0dda476d2c3085d21fe116826500a600e443f807a91cf117c99a40eb8322128c2dc854101d522b625180a690ff1ffc86588011096433243ed2bf111921ee25484c290df1504940486988c24682433c05f11ce4c7470a48238762482a355c4af096a1832352c6ab09121a923c9c0d902ad1da620f806f23551a8628b85ac8d371a6c35084968def1ccc3ae43918dee0c121b5c0a1069b45848bc40fb8b2203ea152c70d020249f20d6c0fd1559040e386810110cd00a605080290f62040c57881ad06fa448c525834d13da0e041c3838d14d6289c4c387e1054a4d949898aed122e2a7c4a688f906a2362a1a6c1ad06fa040c57880290f620d3453587e115d22bb4152891711f218dc4e49379276e289a152c0a102062bc40d6837d22460a94525434d82062bc40d6837d0142448c525837f144e0e0c4c39313128e25320d6c10315e200a43d8809f10de29ac1c881ad15ea0dac3ed8a4b15da2ba4411834d10fe23e438886ed0c6e187451389c915ca0f0c10c89ed04a6281c1f389be835b00a40818af107221da44378a6b014206b452583b306f6261c1f08868835b21bc53583d300520e443d880a1013e208c39a887b10da244498d939d0f26161c340887d140e06344d483e5273e06b243ec73500521ec44378a6b07a60e44411887b12221e4c3448ae8872329144378a6b05620e4443d891110fe23e4050810315e2448c52583d100521ec49e18773159a21f457a87db15da2ba41a687110dda1bac31b8a27153e27241aa84f9063521f601487b1273a161c2c99193135121be0818af10052027c3ee8acd15ea21f452583d5115a0a9449981a9122a26a443785932636062c80a48ad8052101c522487d81420ea48914823959a208c0818af1037e23b44c38a07078e0ad44f6482382062bc401487b1115a289c56683c5037e261a1c8c0a102062bc48918a4b00521ec41e883fb069a0d2c576887d12990a960818af100521ec43ee8933159a2bd44d483d52731040e01487b1054a208c53587df15da2b3457486e90206249448588f910f21c44638833f06a20d3c30e8635144e25344e48ae5150e0864049852f0a52446454f8ab7080e27642b28c6c82071d2c152836b14960df41c58391144e040c4c34925854a00a44118a6b0fbe2bb43748ae9159a0dac52587330f6202843ae875b0ab615a4332898713da0eec0c14823959a208c0e0894c922701cc1264823959a0a94050809f0372208c4d448ed838206e44a6914d135121f6245853309790a96152874b0fd200a21b6d12b12090bfe4898794854b0a9417f8a06854b0f6415282d912490a9624a848b013e0a9415442ff8052291420388b11496094c1b640298052044457882ff15ea1edc56642ff805201d417f835b07ba104c014807505fe0b8449242ff805204445788a6b0f9e2ba2014c02906fa0bfc7ea841107e229aa014c09f1f1200a417f8fd5051e281c4768a0b14d621a60d889a8805321f417f8fd5005227b424a898707820f1c9468a2715e229ac1a086f3202e0a3c50388690606076433b828090d30ebc52583d110be21b443493aea02f027c7c4487d85fe3f54050809f202e41241478a0710d3062c9e542ff805227b417f827915d2249416e93a9279e272217fc02913da0bfc4348a6b274e289c1be802913da4de49e8486980520db61b689ec85ff00a44f682ff14d60db616f892485ff0bfc1e883d327810bfe01489ed05fe289c1b6898707823f8a1b6d3d505fe289c01489ed278a21f444f8fe307860eac5788a4b06da050c4d49319153e06ec43493c8a78b4f1449253d581423eca17fc0a105fe3eca9d7c3af078e292c9d78af085ff0ac41a083fb10fa227c43f88f910c600a44f680a11fc63f1417f8987075e0f1c5258af106da1bcc3ae83050ab603840c042ff82c20bfc1828c7101d2038c5768a9f0a62253217fc2f9002e009c37686f905fe2bb454f8f9f27a714c408253d193922ba49e7c63702322bb29e6c86d10bd00a613184950cf24f347e2900b0052005c1318209014209bc7f18fb3061e) (q (ReplayFast.packedGroup 6 0x4bd2a5cc46b0aa62814391819d00d952de96e815ca96b0f0408554b3a57a4572a58c4ed09a908fe11f8239067929f60c58a7d1be55046217842d0b9e135ca08537589f24dd2a57c4f90afd52b61d3815ea1ab11b486a484d80ca11b442654ab94c6087c19e546f8192453e23a84c488f712a4a37447988f211ec8a742af86720abaa54c27b0cfe1dfc91754a78eaa2b22a52c4a321fd4c1e97c9306a947062c6f954a182724f8233ec7830cf94cde252854503264cdaa4fcd611ace1f0c69b549d8482032489b4ae580ca2b92a47d49705ca0ba41ec840927290b9e19e829b05ce430e1ee86a884bb430c12e4285850a0b9214dc29b291d513e17b944ea93705dc280549987fa4622a4bc2f105ea0802a4ac4751549524e0c492b6a26f11d489b549188ea4e42a47c29d0679523626b8ab6a9174344343927ca913129c6cc5487831605124a1c049281a008c0338942a48b2a4c937924527d151161789444a8db0124187946d15ba00b40e9911b021905161b4932d001a0512a42c40705c548964429224a907046c09f4f6b88c611747b554818c8a175c3569182a8ff444c219547d89461fc2a3dc119040d03c6444881f01e1120e24191010ae551e636d8784a8ef1e4486e51cfa39e47e2a3ac6450d5e19a2a39c6450d5a19a287fc05321fd51c6016801b0219130624384c0a8df151c6f6546d84ee496aa35c7190e361faa28cc4b10fda1fa4394879f00da115428c8456a8d301b43915467a422057aa32c29d0f3e1a92a31c4850985518609d84ff0a79517e2be89f389ee27caa2ec18d27e1457e3a8915ea7c30c3c9f053e982f24fa2513c5b9144d09661b48258a8b7085452a545986ce0a249dec5532779515e0be8584a84b05e4545537582fa4dd2881c6450d5a440a105c3d10415035e06b9424a8ab0eac0824ac380922b0a9cec49b2739514e11a847ca8a3108c0e98032839316ec1fc81c8a89f0bc40854a918d7a2a42a26c54d02bd512e38185f6a893048ca23c4cb0a3d51161a9833ca3a7150c8e951db86d2476a9b6c03b216e08d49b6544389fe0c540854a6794ce19c2a20c50703124052a1fc54309be05ac2b7430d861a042283bd0770c0241eaa1ec64704d24612a1dc71f0e3616baa1cc4190bae19aaa1bc82111c550d62a291c0a8671f747a9543187b21032934d269117550be21791130cdd50b6322886e829305940a45265a56a200202ac05524c905269fd883710560522823c18d208e1d0aa11c645093a1fc294bc03b025e47e426f8171252d46e620c864723711eb61ee87aca3c313c4a114de989f237a243bc87707411dce3b3877323c150ae44190b6a8531d141bc45238afa148c3f1542782ca05261b48148a84b03640d3542381b6482a450c801110a479208bc8a1022d50860e985cc9d37191c74d53e385224f8aa0fc51123bd507612a82caa8371dcc2be5419807e4612a0bc207005a0432a0ac3f10522099c16454138d3e1162a08c10d005a0822a07c4c90415469e24e91a6a7ef4fdc4454abf8d762afa8d3c6010bae1ac4322842f2306234c44582b3234d43d613290f4a20f441c12d540d85e20bd4103540b8f3a1faa8fdc04123f550263128bbca80f0bc417a86cf0dc217bc103428d8c024f6a145c331034d04ae121823b0679045e145828d063d0176067805d0256142c08b540582ee0572a01c2bd056a3492a00c11b0679454e13a9152a7ff180472a53d99036395208fc11f27b14fee0c693faa7fb05f42bf4abf8bae191c1348abf000a460a55fd27f157e096a9f1c26727c54f6e32493da9bd30c3c6f453fb82ca40a29fcc2a321594fde13985b30c8e4fdc86cc26921b128860b18a20a7ef213c42192d5057247429fac54327e91a4e148869283cb04bc3a18831105a210c4a481e481df003407753f582ce15ba9f9c2a3034242c29f8c3f90b76071a9f7c92527db22dc6f851bb8a8216e40b884df23754fae0ca80b522514fa62a68582a7cf05bc0e54acd852209a45664829825e1d0c0b180d110514f9646b8854905f059441753e387e205941b482c904b2214a9efc17127bd4f8606c817726a94f7e26f91e8a7bb15340ad52cb8a8216e49654acd91662afc56653358aa64cd29edc2910d214f661f08151034d4f5e1fc82cca7ab227442953d1913a23529e7d3c90afe1e048be53cba7921dcc8be53c98b02161427b917ca4df153493753c58b7a4f0e1fa81c6a4cf07fc933521b8032486a9e0c2f105ea08225dacbb5176e18745dc53bf830e4cd40c153bd833642c4010815ea76b124433d429980d20a629d7d1f9222247729d4c27b22f1049e033819f0a2e035c09a812691db17740e688ec9167073445953a78cee12442be539f893a4caa9cec5450fe14a062a08649250105262a2818d02914e6617b82f302b94de63c1936982f615342c0536581b205dc024830f021948462ab9210a6bb124433e533b8a261b9299cc01d00620802184c30904054cd606c815ea65f1c2c18c53298d921b642fa531d8ef24c3298dc7370fba1e228c6c4a123194c5630093138d661e4474552cd8e0617d2963c4ad258711d4824525b861e080a476c04111d9267e1a2899ea3af127c8eb51d982ce47628e9c03f23a5470e13491c29c0b0a5c92d4d8d8946381221ec4a108790e661cc8d8ca57f019499451e38082478a941c1672505) (ReplayFast.packedGroup 6 0x14a422b851e95e30d5c18d813f0e162bc208fc3d70f1a06ac08f840b00d24b1c0198049027d1e360e8878c94d7499c997439181fe29aa10bc217072155a66f687feaacf195c24b556582e24a22ab1c7511591529622f847aa8eb014c0755291902a292a476c46311d9485623190faa1f30644a52505d80b6117490b505b893e4e04a9c85070922477a21ec6b30879096e02d849f2429004642591c10522004412d476383224aaa0f8c1f10ec50e46109803287130e240718390a0b31cfc3d3504588324a027acc09f097243e20f4d29111ed078e0f4800503c53d567ac9053046a3d527acc22f04623d627a8cfdf0bb2416c822905d1ea251d482c55618dbe1b642ac555f895a0302aaec6211ad944f6256913d1505556620f9558aab7556caae8d6b0c2e35baaaec6310c4a3a0aaadc6370c3a18a46b45559894e125aaabd12106ea03642ab926caaab150425180532389534e02989c980762722817c6490d6a40ba422d4d3108a4362aa9c369185155462a9933529362c42aa7c6a90d460884308554d8aa62812aa5c4712721472e02391caaa9309b48d8554788c64a5aaa2c4f7156d19662e38658826f026c04b8063026d550e15190b0a6bf22849ab475b8e12141436f911a86df1ccc3ad935f06dd1d8e1aa93ba8ebf1d7c3608762aa830f6c0d5512d8fb627a2740c7c31d0136ee25684bc9b6f121c244874899af44b47da4cd599aa36dc66b85991b8933566dd8cd50b1e336a6ddc5910b2636ea234cfdf04da3eda04cc12f247d0196023846900ca0262881c45d22054b3620e92cca8c31c9ca30539d88364e72a21c049288501760c7805c905300dc414499b894a266a920c26524814a4e06c9292a71f031c9c754b18a9252c2936c0a124d901f601b807c8fe712743f952c180924b0294cc4912531225e324886b10d110f64348601087a225a875c0c721d554fe39f8496aa7b11ac9a1518188e246029a6c28f2699239601c88e494630a5c518553b8f321a8aa9cc05b0f3a12d490ac6a90d460a242fd9214aa6f19142509016a847106ca114c9388d6324aa9ac039045a01ea912c42f117a15c28ded2250cf113ee32291bd09f5212635a8848a05f1804148902eaa671a8c4ce916aaa630fe47f150cf88ea433aa97c475097954b622f89f6aa57188493e55298956130a955c4a52555534602d880f112644aa8bbc46322ed42762eb86450832235c442882129a251ca83ad075213a1afc83850758d761ae483a519ba2ba466ca93c6ad0c02191424e8690aa4b0f9c3d455238e0625842fb55218032008404b551f8046006c04b551daa020a9aa18c2d506b650c26d2c7bb0f863692a8dcfe500b63df2a8cc5d91f71545e2eb85dd1f814b8614792e1120d54560b885e6aa2701bca40551189f2543e2a681790afd1a6634c82212901530606294c0a80b155ca02550d8eee1602a85d17d25d1541e14a82c8a3e34efc991413d814204f221cc01500de47c421c45238a8e477c3ce85110ee6148aa09c19b0b6139fe2a78551092212d43ce930f0cf21a8c3b892ba98e71de49874c6b8b42504a2e4c21d0b921842634c18b256d310e65d8cb70f7a32921cccc43073231cc634838118d531ce1c9838718e538d6a838e351c3e1f0c73f4e358f821f6471a55099b4a1f646e055078faa1f4c3dd8e22aa0b01241878208aa073f6c7c8816b1f49173632885ccaa0344341f280bc96b31ddc987412189a6048406f48ad80a622b25aacb6116b20aec5aa54ff80d612cc22b41479056051a9edc5fb27b553f627c8108a9f709e42fa54f985ea0bc40248206a1cb193c9854b5f8c3a18dc5af4e9f845e3a7a758c77904fd2126872829110920b1a48bcea903163ac2431c863122d4b8697082c49d7b099c75e4ef582c63bd25e4cbc9036e06bc63e4bc9980606cc5e4544d85e60bdca2654f7839a535601e94d49d63062417982f71d523ac40c8815f0aa63b4296ec32b065e0bcc17b815725ba4e62a7ac13f0a71097e137825ea9e705eca7754f181a24762a77c54d273153b62ec85d71f71501606c8371280952062e3860ea51705c47f35103a902440c000928b11a953ae128881b0be60812570c09f15c152fea5f889695c312dc2a38a890a8e13e48f08ab70efa2b828f3d1e710d152c606e94b0a9d3066c06152fd8912144497e52e58aa6066c97254e781ba482aa72d28f1f25538e3bb93a725e619daa70c7770cfd21a602c8868a98b06343a18545298910f6464843ca9bf154c0cd8158a9bb066c99a54db81b250128afc54302ce457aa3ac543122b016424e8914a55300e4118847ca403016489591a3a3ce42da713c75128e9239623080590462389c8d0482f8c8a127434888e311ca212c4499201255119f6918867c84bf150c12f882e90cf11d443348b3a34622da428c64910a222caa6cc26d1f71535e4ef81df13dd535617e81e6a9a709b496a54d18ac210aa576c5d715d9533e47188e5110a224c2178001234105161378144a99b1b4c2fa54cb910647eaa64ceb31d620cf2966c423091e19ec9668678a98f09ac7ec54c5905623142ce4a878bba2a1a240c4810b39530e33d867f0ca217d2a60c47521d5492e0be924aa97f232434754bd8236069a91ec77b26d11dbe3b7923ca28b1b448a25411861e504272dcd4f1cb639543128d4ca8230124a0854bb80a6))))) (q (q (q (ReplayFast.packedGroup 6 0xbc408c840903a2100411f82df040a047c299852b14a21f843ef82a50b0a03d41ce85c30ed205442f9c41d0bdd0e7616c82df047e44a4034848b08d20e744e681f5062e189c31c8cb283eb324463a838f189106b61ab81f5035a17cc18d813f0e164e2a2f9c927035a0b6416f81f503ae047c15280f501fa26442f98929073b031c1ce8469069917ce18a80f501fe0bc438e804b12ba08140e885c90be607b44d8499185e20a9408f81d703ea249c07e831524de264438e85850afe124c246873b02a210243c34991925216142bf873b0a8e1e1c20081a713222bf45828621199206cc6b14b059a0a06cc73b4afd9a0606cc73a4991932218dc3128d01036639ca4c8c9910c3a35840d98cc69323357c0d98cc4924f06b416f81f503ae0a941ab8afd01ea03f418a8991160a0b9c04780c72912161429489270eee4e52582c1d703ea06b416f835715fa03fc4c88b050bc603f418a82a505e21c748be857e960b22ac10290f10be52bf618d89ad0e1619fa4c8c1ad03ea075c08f82a505e203fc07a80fd062a2bf49a389910ed20b9e1738e5b1a9e188c31d8d6e93230dac4aa476983ae178c07f80f505b22c145ae87690c1d25564aa899096bb182c32784b103da1aa2582c2df268653aa57ec2df05b214a425d80c708d6122c3c98afd069a24a496d94ea925324a45828c370c3a30e2582c63726c124a661d8cb70c4232d2493c2f1066a0cc498380711272249c4944afd8e364c6c57cc67b276a4c0a245c3db091527362d78c1b1fb9211e42386230c7630da423cc2d0c4a322a0f6c71b07ba51120d6c9cd03ae07d417281ad03f62d740f64237869e08dc423871095e303d4a28839114d7107c30849d1810e114403891170c2527360f681f513aa273431b9408939b2d7c5b04927924e273430e89d113a6499a4e6c9cf139a29aa493c6370c4a2bec57c8a6a83db07d40f689d5124e22aa4eac3d90e3a0884a22492783da07d41ab82f1124e2d8c5e08621177d24a64948af10c4227544eb926695e32c14583926692532bf457f9266924f1c7414d90c085cf396c6a78e890c4e35d20f6c11f171e07b41738b76891711a40d1439d87b61e4c1a642e784a62e0a11ccc8f1876189c65a41ed83ea06b40eb835705e207b40fd802915de4d1c455871d047205441c8808708a2184430980710caa12e4173423986ae2bc20fac1ad03ae0b840fb8bb905c2075c12081f703d608e40fa81ad09162edc1ab813f005218d44938b97072211441ce448b83ae0b840fb8bb5035b06b408f82d503ae07ac11c81f504820b841ab813f01ea03f4245931717362e7423481a312512e761ed892992522ce45d781b3169924a620f86170c5224a48d28bbc97372e74317862917352e765ce862b178126c625886a90922487c815448b85c20e761ab813f01ea518c261848b095a45ba0d6c1d7035a0e7464e89b094b7296c09f4ca181fa061a64ec5cf06ae0b7c04790f7115622c409f839108d617224d8c39d035a173c0eb89b103da0b44455871d116232841c88151010e1144a22807107b6557a458c5cf193a22c2650c357073a2bc623a813e9363075c4d8801b00922bc24d8c1d70b9e08140e889b1272a0cd4a474b9982ca3eba526c26f1fad26c62e782f10812246638e88aa873b173c9a3416d873a3e2c0b68f96873b05a44d8438d8f66359a18bc317185230f41c78c24862f16bc8b68cd5073a0e34699424d849a4c42180c31b0d9a037a142c5d71fcd06b60d68285035a124c152857f06d5075e1528357062e4cbc70091ab01fa075c24980290b060c0415291ab03ae0c5c07e84930b060b841b58918863303f4180c36b050b2644318896883af0d5c18c86cb062e3804997828503ae2932126c24d0c3218cc3178d70849b093431186271ad909366b4863b1d09075e1ab83190d960c5c700932f05c209340eb809306022e646508e830c6a3a12650c6230c3e3a1a5ccce531c9e1874728430186022e64315862f1d11075e1ab824d010a184420f81d6949b22ac308841f268e11440ebc1d707210a161ab83190d8e0c5c07e80f501fe46ac700932f023e0a941788285042e05444554469a96e055a0a8c21d02a10a161988485091a123c2c1815d050a0b8416a82db217a08f433b86a7194229344f78989071a11a2650c41f1ea2458448d4285915608842478677050a0b7c4588c9d149a27bc579838f08d13276318862913a522c64eb8b070c5a2bba08fc35707ae047cab883189157556c85a8e872aba3a120aac56b0ad22a720a8c2230721047e1eb88b106ae4e546508c9d02aa22ac5868375228a05440129573023d2e862b58569174155ce3f1852b1a9712a42d54d498c3618cc72a478d8f1a352431086391c9d35263c68d490c3e35a23c6c6150c5a18ac6a54151aae622c41ab83d706ea45142058ca1193a44840a886c9063603fc3b482f10da208fc3a286d9161a1e341c88225090a1aa4306557386ae0f5c1ba91450d920c6c178840b0da208fc3a286d911561e3445882d1043e44bc1c8841d2aaf19ec2f74ca1aae2294264ed57307ae32742809120993b121c246955698470f5c1ba4c1b9836308c64e85991955308e2c985911941306e60e8c1b0b1e308aab9c35707ae0c6cab8c6c906e955be5d88b330aca2cc25d8cb3b1746159c5d8556d989e31542b28c4aaad7) (ReplayFast.packedGroup 6 0x32623b0c241062d1bae20381188633249c18e429987fe0462095c3570e0204e418e871900520ed4178831702320ffc095415182560c5a045c53300520edc1dc81510636022a07dd5191fd5022e04581510a5211d418c802906ae04fc07a83b5076e0ff447c845107460ee41be82f101f63b3ca2240fb86721da414c80fb0ba709b47fe42998916069c25b8298863300a41ab813f061e23e47de41518052022c1fe84070a5223e422883b507460ee41be8357011e0b8409f80e1061e0c6448c94450ba61bac3b0815120c91d861be83b907460ed429480e10dd6176485481518ec222ac45881508ba700a41ab813f11f20c3c7de826d11f211447fe431980520b841fe840700520ee41db811f076a26b44d881dd06ae04fc18784511d6e511418c89230ba616f483345d38cc6199c5858e8d02a2556a18cd3b11f821d443318e788117114401483b707720d5c531808b011e04fc1878319023e023c238824b2a2e26c411a8f2a863300a40458357011e04fc18780e114c614a447c8451076a0e8c1dc837d139a1bac1258f551a3618a468e408b80520df41dc83a3076a14a41db831b011607b41b68a6311f211441ab89cd061e04fc049921b1d9e51141ed83ff0b5e1d540ab831920990db65b88b7916d62dcc52889ab16f624142c78b9a811700a41dc83b70636298c29488f908a20ed41d1837d06ae0cc420987b1011627345ba8b7116f22dac5b789ab0e2e132437782ed0e66242c50588790ba61392045c08b00520ed41ab830f124e024c09f40fb96e22de45b58b7716562dbc5b98b3f0e661f2498c836d01f51bae6e48db31b36371c6de8db90e661bac63687c90eba228c4864a6380520ee447c8451076e2bf45788a6295fb23e401483b707720d5c187813f011e0c6c7e64af195e22bf2045c35701fe022c09f4afd88e241c483785d9023d2bc62ee811f1f99298e8299055023e11c42eb904e823f2d1408f49adaada298c4d68dc294c715ac2b48db09363298c4d885690aca30ba531cd591aca159c61e4a518f921edc6e949d196ca0acc5c249cd9ffa09cc7de49b194a230ca4d6c5671b6926ae5bc8b6b16ee1ba437b4991892a452a249c493091a00ca4becba31776109c5cf497b98f2094c631424da88a1c7412648f980520edc1dc83570b0a040409f8029076e0ee42c29199076a011447c823b8476249a47cc029076e0ee42c29199008a04041da852509da14c4297897b090e124c246854d01be211c47c497b80520edc1dc858091f343dca28845516c5211e0228085246d1e569b387948f1b048406f84cf0a690c5e02290f7012d050e38c871f0eaa3be478e8143062d0a6619c829888a300a41dc83b50cfd06b603481ac871f3c9c1188fb486372bf4ab74319862e050c9c9900102d63e7a0a1c3190636050c59987c916750c6e5c887c917190c665a387c9169d0c5e59c8b8f02862d32180c90b120a23e4436830124922f0c5b3834f17490c065c78b57069e2e2a152cfcd04ca3ef20d6c331067206b20fac1711f2506b604f8a632219047e6588c950aca328a014c357035a00a4198840a805306b408f82a506ae0bc40f6899113560cd41ed8b0516be0c049dc80290e02380408c852b06361f842998139139a16141278319255e07d418b8639071e314218cc24f06322e642e381d3225e19dc1414319908e1e346a48c3883eb30b40fa8c5d18920acc7e340b392f625f4019402996ba0a944c889ab066a2c145af830127721c1c1ab93bb135a06b44d88bb1268e24a41ed81ed05e22ea409c8529173210442d786df08461b642e381d30eee15640598319005102ce07f8af1092e11444e880b300e12ec609c911897530a944c889ab066a2c145af830127721c1c1ab93bb135a06b44d880ff03da0bc4494913317324094a2849b183da0bc40fb89291272170c4d84b3196621bac59c40bb80be02ea1c7ccb9071e31da5d3cfc704d23f7a5d0c2b316512e7637586f119792e6e488924e869f0d3c6c54b998c2226c64d8860e908f30d46448639195908e64238238972f3f7c1338fd096db2db45bb862f16e92d7e1528b5f23262d846504b638c2209325b0c54d0af92d7e08f89ab07b60d5c3c9831b0e0226b45aec1ed035a1f8c2084b51a55e19ea582c16113560f6c4c881ed035a047c1528411160a1e4c1a6858525ee23a43bb86a905062d445af826f02ca3ec45ae8fa296bf3f1c1348fe116bb1ac48574b5197323f7a5a2cb450ace15a47334b459cc215ac7384b05835a10440f689ad06ae0c6c38087e295fb05845d08bb094a3354c2b58d648eab1d545288b510b1e2d12528c5910b262ea24d5c357035a102a4c8c1ad06ae0f64205498d87b6069a10fc3d9043e5112180c35701ea0c024b4c7c9197108fe3e3823e924f0744102416d82da540a3b4c79302ba249c245475597662e9c2cc8b4688031c6438d87e2873b0e748428fde873b1d543a9909486d7310c11f87cd0f6a32aa11fccbd0fa632a20ebcc851922159464341ad823e0a941ab82f103ae06b438c8701023214cc18d8a51080210243f0858501ea08fc1ce836b0ed20d340ae8469124f121c14c47698ed23234616897d0c42054464547698ed2263c61c81510c4e32ca3b4c6390c3e25ac0a88c3686d70dac4c6897b0c7225a21cec1ad0a6626ac0eb8357035a1c0418d80ff0e32)) (q (ReplayFast.packedGroup 6 0x40c2ad85af0eaa0db480182691f9d04de0ff8475012d02ee1ab80bb00520edc18c80fb061e02140ff810107460ee4178841300c611a4010949480c7040c2c2852f012e04dc031821081f70d5c0148319010a07fc08083b5076e0e8c1dc82f101f6149429781530176025ca90848b00c6055c0f685af183608dc1fe8143026d08de20983d91f9e2cb45d08b2a82a70d5c0148319061e03ec2978525010a07fc0f7810101261c2c1db83b90106054c249820d24ce0edc4aa420d884210742c0850483af26144c1926682a70e8c1da811f03fe07bc187870b076e0ee417884cf01be048420992c702a6056c0d592a503ae0a642e186e5041a1e8ca75420f841e329c11f8ca4841f0f5465e87cd196d08366db85aa83af1c7411c4153899e15342a9855702a614148b585e518360dac78e4121866a0f6c9ee815b0a0a155c2f240fb86ae00a418c830f03b2040404980850e160ed41db83a307720bc407d811f011e020c29a871f03ae0f6c1ee8959041a0484269932302b6155c3fa92bb2ad508360ff81ef0e160bc410641eb812600a404785350e3e020c04281ff03de1c2c1d183b905e2291454f81eb041b499c4c88493050907ae29a84d3291224020ebc11f00e60edc2099445056208340eb8ca7186618ec64341d7876a0edc1d18317076e0ee41da83a303ae07ac1ea8237041e30921eac7d312d103ee014810101260edc07d802906320764080807301260ed41db83b9087502ee96380bb082507ae1db83b918ca309c0f583d4841f094c63d820f185110ee5968b2916762cc459c8b3316560acc107c20f07ab1f2411b4319810a0d5c09c9140862f25ec629429985e251148c48224850b1d24503424d8aa6536a11ed4c308290846a6481631d5d07d620e867b0bed07ae1dc83b718ca083410881ed18be319c38e87b3288a0ff47ea41d7973a1ba464d411f87b20b642094101810a04e49cd40fb93aa24a207ac3dd0f55024e01480850126040407a852b07720c3c3858719076a0bc40258af90829024e1ab8029010a45049cd85330a6214ac37580f1076e0ee42c283b507460df404981190f62047c0fa81eb03ae03ec31c89b083d7325c6528cbb197231dc0f58c9e83eb312c6278c55189a311462b81eb8e5e42fc2c7890483af075c6198c3f185230f461883d50e6619943af858f0f29075e15f906f243218e483c86651921047e08f812a81e30f743ef8412812702149cd8357228207fc09f81d7005214cc2988093018a1bac1da83b7077204a417c934301e1075e25392be81e316142e781f5047a03c47e681d703d503c601f91a909be03c211ec5851f1e3e5c4d689b1057e325c6528565197107d62c281f51f2e3e5422e80fa83eb16140eb81f5047705c47e641f58b0a05c40f5cff11f022c247ff41d78b9e20344078885112646a47f88f811ffe06b602d912a82574a2c7c9411f83fe45ea081c90d1f56058c7cb409383fe4e6c38c82f1053204da045c74121e502267d38fe702d63e4a042c08b0a62022c080919900520ed41ab808507fa04fc08182410a5e0932042c08b02020d5c09f809300520edc1da808b23320224080870d11f20ee429783170ffa021426791050a09021604281eb008a211c490891b0ad224ba081c0450475024e01483b5011223e422883b907d604a47fe8fcd02062de45ba8b770cc2047c11382cd10ae25243178b6d00fe024c797411f876a2ddc5ba863116a5040e47c845104d23ff207fd0cb103102260458101233223e42288029076a0d5c4578525027e022449380ff03da3f347fe8ecf04d251141ed85af19aa3fea07fc029076a022c08088af23320d5c09f8089124e43dc081921b28a2023c2928451076e0e8c07f848b272e2d8a07fc1ed076e0e8c0ab811f03da16bc1da83b70772243460d90031da609a4a2280ff07fe401a08fc5af1f1e05c460d8fce81ff1d442de8dc281f71da40eb408b835a00a41db83b9023e04ac07f8029061e022c21d845101f61144014812b061e545a0d6c08b025603fc01480f511f20edc1d1835705e207d41428ecf047a1e4ca6d848b032a121c24681ac847b10ec7f3823d27222632142c12b027207d4014812b061e23e422883b5050a21e47de8f2f018e3f344e6822d1a2d0a160fa802902560c3c07a88f908a20ed41db83a309161e4c7de8f811f56062c2e98cd883eb022c09580ff087600a418788f908a205467fe8fe70bbe3ef2095c8f906ae04ac52d81f51fce175c0a88029076e0c641ab88f903ea296c7f3808b047b2e545a481b3166905461428029076a0c641ab813f11f207d4767808b08a20bc41ed823d1f9a05444e6428591f200a41da831906ae07d452d812b050a2dd20fac31900520edc1da83b903ea1d8211ec029076e0e8c1ab823d258e006424541f581160d5c18c8029076e296c09583b90ad625f40fa8b3a8ad7199c3328e650ad632b2486c17102ce3e2a485c26919ad1da63b4856b0ace39323b4ce3f0ad238e2095c319011623e42288029076e0d5c09f8a5b02563ff47f58f9b09be05c464a876919090c661ab813f011222bc0458029076a242c1ff890d0e321c0418c9444921b22bc0459346921704649a346f7a74a1bda482c3d50f2921e604682e104951d865bc8b2b0ad62dba05dc3db07b202ea11ec3b505e20ff43b0831d0d8e08f409b47698c5e) (q (ReplayFast.packedGroup 6 0x3b0c11a8b2f1d7a26543bc85051d9a3b9426f86bf1aad2cbe7618ead0dc6346c35a86bf1dbe3b945ac85051d9a137c6894b2d9a9a34441608d348eab1c7c39d8754817702ec8004b2b8c22184c2e387a5096a1aa2594c10b121a3802582ce451272278a57ece25127238a23cfc5f504f217ba307c3310f3e183a57cc4a30a824712578c49d233d14ae1b0852a94431cdc37d87db0f0d27560738a2086af0fac1618b5484871bf42f7423b84763e3a04dc243008a026ca8f8357040122a64ea8fda89d3154c25b94128267132409988a909d1139e1ec84e6926b0edc49a4a878fc2174a45ac7fb1169299e911859c89cf0b54209414d829a0f8427341f1878607c2531c35b05b6102a52dc353076a102a528c5470b01291637f85d2833306640614a21868a4f1a072c0e901ca24f2505cf9302c63e9a07fcc6901fe2532110c6a304421aa24f1ce491a8e188472349d582e205cc7c849d18f3a477c29387ea939b17243088423006526c6465859c89e713cc2819158935b46d414a84a5250d26ae3bb827929c619ec9da89918bd248c427692e89307118c22e8f311cae3fca4bec4a9094e422a485c04125a9233648588cd1f8125ee22e90f492eb09bc5d3496f9f4e440c7d849698c9e12e49ac8a0722fa3d62295c2150a5519f613e867c92b30c3ca3888f892ab39dc73c87cb1c3911be23786071c5524fe86586450fe2002c8774927845e2a1a491c601297e21a2490d3c9279e13b43b7491b8e3e1c742294919a32245da48bc327064606aa487c0e90609046e08d83e921792436a5a8106920f10fc300881b1d1124162aa86409203225c33d48f984fa541246ec45d287922be3b28771140d22963008a6e912f1db43bf8a0690f315043a8923a90a300ec96748478cf619e43a585cf24491cc62dd93368927278c44f849309c9170637787310b821b122b8caa910424c142b8482f8c8e51f240cc55302b11ff63a88a672ac51fd62ce82890f1e1aa236ac273045a1b523cac0b501951e361dd840e83274d2c5d541479756064c2a280d1028e20323b4d125222246a23b0c0db009205f418784f302191d76254854f092d1d5626886408e5f11c490c469589460a543c886948e1b1ad4386445780de182c22b470d8c020a44428470b8c020a4441746eb80a64d5c40590ee8dab1ac491446c38c8e09bc8b4463b8c9e453231ad1150c5f25bc43445e596522cdc1618b2e8ba70d7c2d445af87ba45aa2b5c30f0092505a295c3e52801143e380937e863b1c041ac831c824b04949b54133822604ca273c3b32589133e378830510ca1fec451890f09ce124e361875c8917041c085830f030511b634087b10d661e444f48e5f1d16188c3138e8f0e5635e2234c4a708da12f2228d4fb0ced10ee22f8dea87fb192424e88a487ab10ec25384a907aa00ec1fe8eb908c611a221dceb907aa00ec1fe834f05ea0bc46cc8ed71d9211449c78ea9122e127c21d937a88d33b5c7688ec909364e3c17a82f11d52245c6c6843ba1fe089c118812f1d6a3ab413c843a88a33a5422f8ec88877012410043fd8d9e08fc32d86e10bde0d3c75c8e950076118c85b888d10120ff49c78ea887fb014c04c90fb26ae3ab475a822729f10f561a78e9486db191425288a4869f11d475c831b8192131218cc0c929210c5e06490ce86030c040c8818d1dda513477443019dde3c6c0c5944d1ded0a6617982f70aa6143a11fc2371d7108e629687ec846f11c4196832b06420cbc8758ea9046e2a7c46e8ed11d5a13140648e950356292c48b944d101a53244158545144108de76684c50192031c7548e95046e012c756423780a605c409785e7153e3b42108c32d0642093ca0340718dc20cb417a832f05ee184403889910d4d07be20d849d112d07ae3c885bb19f9075e23594fe82b71194a7f415396fe2e0c3de8b86828749044278813161104de1408b6882430fe46874101a1b224fc48340fb851e436406ed3e5058d021642591d080c708d474f402986ae00a41dc83b5010a1c2c031813f061e012c11e40bb82ce3eca049c6a70f51018e049808500520edc1d183b90176101c18c806301f6291406e40fb83ee0c3c3d8870b06fa00bc24693a1041a057408181d71302264c4cb897512d62e741a785650ded0376031802906320c3c04281ff03de07dc05d83ff080e024c38583b5076e0e8c1dc837d0066037436a80df028203ec29793690e3a3abc7678171047103ee36983390e3e1ec429a808f08e617bc32d930f054e161438d871f06360c04780836d0ebe274206ec319010a07bc0ff8063006611d401480bb07fe0d5c1d183b7010a024c2038319061e018c0ff81ef03ee1c2c17880970f1a037407d86d9020203149a182a881f71e3406e809707fe1b942ab815b018a2a7c0d54087810e30ec6478639196d021e0438c2d0c6a30e2043c63b0c6e3232041c2691f91018e1ab802906320c3c04281ff03ee02ec1ff8093076e0e8c1dc82f10042021c041805f231211a438e8063047102ee05d80c901f5040638582f125760a6207dc0bb01060d5c07d802906320c3c042870b076e0e8c1dc82f108260f6c1ee810103d6133c09080de820307fc0f781570926160408140bb81f600a418c830f0202024c04283b5076e0e8c1dc837d05e202ec19a83db07ba0ff409b802102ae040c2c2920d0a4a) (ReplayFast.packedGroup 6 0x21c28284cd092e0b8c1a183fb153e3fa21fdc5cf2352220c4478dbb29122a7c25583d39fe640148ae8f8286870b8c0fc83990b72278a17fc8c123510b8e00b8673003a012438185eb0132021c28284cd092e131c26583df03fe07e40ec867507320b8a17dcd790b1e3572171c2e705c625042988a9f150e0d0c36084410c72187c2bb8d2d1a7635cc6ad82fb0fb20b041e9858f05fe0fea220c4410c4e38a40e08c0c888335e46b78d5d0882163c4c1897c8687169c1a185771af235bc69e8d2f1aba0d04220858f060622d4286408781320f7c0ff804903f2076433a870307320b9c30782e3120e13844a087690ace021a4a0c9411ce6189c6b049418c72187c6af4907920e18e430f8d54920f39a43138d568ed3169c1a18d570ace1da22d3c6390c3e15dc6968d3b1ae60d043ec82c10b4d1da61a18c391a5e039c5f18365125a1de40c343438c4e3a2c6fe83431c51183e4f1844b09c2159c04382bf857e37e46d68d4d1cbe38341a1c343057a1f1430742bf920e18846d58df71cb2382c15f83430ed1241e6888d2b1a6a2cb46a883410ed31f64307c3930b4f0f4c4a08302889738ec6a286211c79021e2258a87030e021a225c779077e174c04341538aa2190204cc15303f202641738399897a129c255881a855f112c3078dc50f76370204cc39902a61dac3bb83df03fe012402281f9003a00d400b80190bc617ac33986750e06173c38c892d06420c941b2917d0c8227cc29b84972416144c3088777125a0c942e987830956026417185a71fc63f74157846d08ba421a2d3c5770c72189c6fe839315f915de2bb861f1a7a0e4c69745779a760e4c69642e385c6346c30f8d1885c718e43138dca81331ddc2e9892d064a12ac26283650a6e141c58280990956126406582e30ed225f42dd90908a6b41cc147901c81331ddc49683650a6e141c2e9809905120b8c0654099813214d423686b327fe3fca29acf891ff23cdc08788e689ab1354320439982a636ea183c7190a690abe7f18fdd08da420a0a9c1ff0092011400e80170032178c2f586730cea1c0c18385a702a612b41cc849682a7006438186750ce617ac00b801d008a01240ff83070b4e178c0a982af07331d548be857706760ca4a7a42af8976125a0a9c6730bd6005c00e80450986121c34e85e302a64c9400c87030cea01240ff83070b4e116c3b5877707be07e401a82af0c8227cc90584d50a0e144c1cc476985121da44488899110a2054217890721663d847b393151ec9241e80d901f262a40723b4d23326564e0479e4399873202667ce8f351fee3e1c9c08899101202621ccc3991ff23fcc3598791262635e43128e8e87331804919889910120e643598e8b120e1ef473943999e6e3e7c04c8f88855f0cd415741538ce617ac00b801d008a121c34e83990eee19d40fc82e51faa0064381804903fe0c1c2d383df02a5183e3e087d31ba5112e6e68dd10f7a36fa0a9cf791fa60a5c0a943998ce617ac00b801d008a0e642a6869d092e0ac400c87030cea01240ff83070b4e1ddc3c183df03f212b425d841108960aa43b48f3687330ac400c87030cea19cc2f58017003a011402481ff060e169c3bb878322460e622d3c76b0bc61c0c38c852d0c8245f429384d4873310443c18675008a07fc3bb83df03f20e647f1844b9c6a112c2d382bd1c5a38743de8e308b4f37346d187d71b7d112e71a83f39662447a1ccc26707323cdc1f982351a160dfc68743f39b3a34341618d94873338d41f98da2860f1ddc3c182f306420cac496844b07320ac45978ebd081a3a847528e9d07e60c1a1ccc32b06420bcc1ea840f02fe0e62225c3210dc60cbca26854d29de125c2bd813f0a72169c225851e87bf17ac33986750e0611dc1ef439987323c0a23bcec3008a0f545978e9487bf0f7c22d87370e3607fc02481f9003a00d400b85e30bd619cc33a87030b9e19043ae860f0d3a121c29f87550aaa133423b916b133a0cc423589388ed308d45aa40e9809201142f58fef1e5603a47e446ab809201148008f2f1f9a03a635f80e888ef1d2c3bc87770fba061485c825787323f747eb816d08323f6c7d28f9108ee211c3b491cf23a6137c12b85911b5d1a7625584968c1f1cdc38d804900322ccc4f493090f5e47cc3bc877728ce183c0c2816d12510f7e0fc85e30d560f7c3ee87db26861a748fa43df8d561cdc38d81f90bc619cc38187ab06560f7c32046ab8d5612d425e46ab8ce607e42f187030d560b9c599c7db125a0c8c7a946ab8e36007400b86d70d56022c24b43df8e6e0f7c89689e90f5e1a7630782e687bf012400e801707be2ccc3bc87770fb60b9c34e84970aaa06140b6808696671cdc59983310646184449682e6932b0cc4308899c87bf005c00a84b108aa13448c740e98eda19cc33a899503f208d468d81ff0bc617ac0ec8703165e03a41ef83bf1a7a0ad45988d2707ce2cca1efc37d1a5e007400b8c3907be34f41d485d31a6235d4951885f10da2cd46bc83dd16672ccc9864b35a2764922599c01d002e1c6c3d4808b25d90f7e68d83eb056a0f2469383df16621ea434d930d0a9e44d2598c3eb1af21f14a4f40e9846a07e46a681ff1a5e2cc46ab80e918720efc1fc8d3c966314b42978d7517c6358407187d718720efc69e4b2f80e60ac43718321065a093ca4b80491d5a)))) (q (q (ReplayFast.packedGroup 6 0x15ce22585a701fe4004168801d005e04a44868f9f09be2a72225c44b0c1e3cda225c4d70b4e107c7fc803b08be10b4446880908963ecc3b482d1091a00740178129025e3e7ca6d817728a9112e20f8ff901fe40042d3803b09ae117c216888d10122224880881f1106223c8638ee71dca123c24681670a86189c8f4856f0ae63e7c803874b09fe281c3b481b70bda0d9c3a487a308951da620f8ff900b2169c22f937681ff107c7fc85a708ba1234168842308423b9c772876f0ed215f426b85a702fa3e7c01f817b1f660eec20f8ff9003a209c79b886708ea3e245428a5d038203fa413c03f025e449c4a6476985a2108c2108ee71dca1dbc3aac48d0b010eae246801d005e536c0bb83ab0219189ea1f894d036e47720fcc19b091a07e230fc423083a187c4e7862d0c6e2b9c3138afe8e230b4ca31461f8846107430e86210c2a275c31389ca85a3187c24292c305a11bae30e86c18c42275a341c48f090a1a9c57f82cf089b18dc4e742d18c3e3cdc1688f89018e518a168c2d10d0615dc02c841d1fde117c01d844d0d3a1ffc91f807b036a4adc40788932a551a7624784852196223c4fb948b20190b4620e8fef0aee117c30f848f091a108c0158485083e0b7c168913d1f121a7412d86a707ba1aae20783250c211a7648f829720191a0e30f848509860b744e0861f089a108c20e862d0c6e29b453b86278dfa1e7a30fc44d0aee3f8c131848f08461074242841f1faa10447f783f10c1e3cdc01d86b5046a454480689c1100e254442d91470d4d183e23a85eb890a12f2286c61514dd11362bb844d1faa14344959389019229cc2d38f891e6e127c01d845f15ae06e40e090fe8b4f10747f74577883e3fe2286c0c71255138e1448235058913864a889c089ab29b43308a72898f28641c58a3e89772bac4e5863715dd0e1e25d89e5070e286225dc38106fe277a23bc9370382271a226c2b11fc610441f88a72889721a480643fb891e09ec48043df846a1baa1e9c7030bdd0d4625b809f0aa2559a171c23108c64d7a12bc11306a2209c38841ff864e28b20fcc02f02b20ebc0af41858c9e05d625586a8814f126c02d8191014e03a69299028813309e433d4087a18a4c9a00bc049013203a43bc818701d206143f08779013201240fc80170e3a3b3c7578ebf02ea24a200bc0e9030a1f8438186750ce617ac04c808708ee005c00e83fb0976125c3bc83df009207e42f184c702da0f4a0c2c5cf0e0619d433985eb0132021c22d8477002e00741fd84bb092e1d5429f80e90eca1de40ff8049006a1d2ca35864105c6131c26681852246095a1fdc7030cea19cc2f5808708ee03a43b283df0032112c3f583fb28d614b429384d4889703a43bc80990092061c2f18087002e19cc00e80e907f6125c34e844b0fc202643bc804903f2006449492a702d9112e226860c87f7121c26143d3889624a2074c0990092007400b85eb0ce619d438185cf08ee03a425482e3092e50ec7678eaf1d8e154c0c491d31d6503a604c85eb01d23b3c1fd8ec681d31c0c33a86730bd6026423b84e107be012400e801707a63e4c7f48fe709c6125c07484c72271138e25584a710363fb498a8fe481d301142f58f2b00923e4c38186750ce60264043845b08ee007400b84972642131c3c48fa701d203449c781931ef90f4e38186750ce617ac04c808708b611dc1ef80490a1a0f4c39d87550f120fec7fd86ab271e040c0c081a518350fee1e9848709c2021c22d8049003a00d400b86730cea1d2c2e7842f11062224447910107f62b2491684df1f310f4e270808708b602641ef801d006a005c339874b0b9e125c34e9559095a206c2bb84e307a514362e787030cea19cc2f58099010e116c23b84e107be007401a80170e96131c24b869d2ab212b440d850d07a615de7fd8fff262a3fc21e9c42f11062224447910115920f4a286c087002e19cc00e84970976116c04c81f9006a006433a87030b9e05840ae873d0f120ea417486ab09c74af41fdc3df0092011433981711e4252241cc83fb1f291386043845b013201242f58ee51fde3b9c7cf900105c62ab480342e3803a005c33982e2898f1cec482444b88d60e643064441915205cc0b78f9687f721a47ce439989560b9e11089390d450b8e3ae84a926421902043c3df0ce6021c1cc82bf89561a8a043c08701320f7c0ff8049008a07e401a85eb03b219d4a4487030b9e206c1738a87057e3d7c84b90891b762a7c434860108c2406484988991cb2278c40a859311590afe1718dbb097a2a7c24c82bf1e763da47b7845d29650afe23189e3057e138c218844b1106141426590cb111e0fec84f9021088222b21fdc8692656408c852859111590b8e8198f47097a52242558463085e40e48f3903e810f0f7c02480450bd6021c171854107f63d0c25e9489073212ac24c9031206e106c23088690c02224472a8e590d0620821fdc08705c602641ef81ff009201140fc80350bd6076433a87030b9e36ec25e9489073212ac1738a8707f611742318f4487f710bc4f182bf11061374865888f08961414265844107f63d1479c915d1e950fee45683fa888316442c98e4287f7403c434901085c7012402280350bd6173c17184bd29122a7c255903b1e92410c22e8343a3ce10ba171ca9f2069021e04c8049003a005c2f586730e06) (ReplayFast.packedGroup 6 0xed4059801d0a6a0414086853121c20f742824535883a282a282c5050a6a2b8c3d98ade8a6b1ef43e48b1a8a0b2c4c58b87b715b50776382850483b7535c0ed81dd145113862478423083a19ec33b827d05a90b4606182d0889b0fa47a942d18a6a0a5c1489012859f0fd41fc90688493108c20f84e114dd05161988a348127108c20f8ae712a2272a038c09300e202cc2478423083a121420f860f028a1afc3598efd20e60924167832506be1c9c3088a070d4629bc39b87cf1601092620e80710166051435f8efd0c1e024c211841f04920dbc1d588970c4e10344a888b105a229b2206caff0c522b9a124c071083a02cc0a286bf0d6641cc1a780930846107c124832506b618442268afe869f123c2118485083e2652124c0710825051604980710846107c57d89510c220c9419882cf11620b442098a7281270d3c3cf881f0166183c1a7879f070217ec038848f083a121404986bf0c3a3bf432f8a7715de2674353835b081a08540a281f30491024e059860f069e1e7c1c085fb00e22bac5838a730c460d6c54780930dd60cb44fd40938166123c20e84850cf62c2c0f987b3265209245878331042a024a307c48f090a4d6430746eb8cea27d43818897140e50c439e8a0d04a6294a1c0c6eb07022c1a3cfc2cf0f3e0d7c539862113810d3e05988270e32046414f82cf0f3e1c9c1a78867114a18843e789cb0cea276a452c86715d619d458587d115ad219e30a861b13a5209e168881f8c2e185458342d187d601c4059876905a11e7e1b182ce85a310742108b0706de2bbc35f83ab0cea3bf477f82d08ed302cc3ea87d715ad1c4638d8737140d1b065148aa1129e2ae41a2813381ce04ca34ec56513091a0e20e841f1e16180478c465f883a107c839860120d9187e7f285ed8c023fb216dc41d083e41fc300908285ab1bf42fa40718bda01c416d841f0846183424782d50cf219dc32f861f15d6185c30d8b071366274a30fc6150c3e18744d98aee8cbf123c2f6807105b60b5433c86770846107c3068afb15ce187c31489b315fd0b6e20f84230c1a02cc20e832106563c0c7848f17081e0fd445242d5891e02cc03882db0cf64b3430785ed0842190431382d48c1f107c211860d083a3c2c3078f1885ab02cc03882db259a0b54043c031003a021a1e0d0c504010b5624780b300e20b6c33d873d083e108c30683c10cbe0eac34e82d50c3a2c5a16ac7bb0d06295c16a8253141d1a7657f87bb16051a0e3dd86c08cbf02cc03882db0782123c33d873d083e108c3068b0715f62c3c52987bf14e6094c50682d507010b6e20f84230c1a10743cf86750dfa0dbc16d861f08a32c1c57d83818c4a274a038c071090a123c9ac8423083a107c08c829f059e0c941b187270c22281c1a786a30e6e11421a7c423083a108499c85f5245d0b3e247892d0b521bf433b429f86421b3c2d44071890a123c9ac85ed083a01c42fd86a7053e1a8c58683810c42187430a8aef13ae295c16788ff261e27e41a78a768703121403885fb0bda123c3518b0d053e1a9c9ac841d160e294c30b862515d6274c16788ff261e27d4539834f8c4e0e047814071890a123c9ac85ed0166108c20f807115f6254430888b1065a1a72038d38f0bda0ac4211841d003a121420f865f05e20bcc190832b065a3c0c1a780710c22103c3888387149d197e242848f26b202cc211841f0d06254430888b1064a0cc411087690cbe2bba341c485091e4d643518683261e189c878476981661f1c31b89cb0c4e276a34ec32506620884575865f8c4e103c1b74627891e108c015848522e61cdc3fc45ed8166123c20e84850bda189c9ac8f188c4f107420f8f0b0e3a183e30086b315f517b620e8ec307f5169e39b83aa86df0dbc5858b070f9629ca2bbc57315b62b7c3e38ad68ae715cc58587d3162515ce3e687c9160d139e5428a950f9a2a3a225c73707562c3c3df8b06882f28943e28a3a878327fc4fa87bb13f10eae1d587c30faa2c5a1d7c3af0f861f3c58d43af961e1ee458543ab94fe1eec53b436f86de29ec3e38a7686df1f543e78b1286871f5456d40b3883a02cc7f741f98c4227c2059c60f1e6e00ec0fc900b1dce3b9420f8f6b0aee02cc2478421090a19e433d92cd0b9e190439b82e706864032168d2cd0e6e19020fcc41d1fde175c20e8fef0aee183c79b845f007607e4059842f1106223440482d1123a191c8c1869d018e3e22168c5770c1e3cdc02c841d1fde117c01d865b016600c49d8826f1fc64bd403d8f9f044e2b720fcc5770c1e10747ea8fef26da3cda0a2c48f1201046e40680ff9056212c0a240bb86b6139a059c44b05a2007401785730176243409480b2817703fc80085b9200e169c20f8ff905a20df420b8f9f09be05c44c083c707820eec1d78181155e28745308a43028207e42af86f303720f447c492b706de127c4068821110a197c8d440b381fe40042b985b9200e112c2d3841f1ff20b44246801d090a00bc48683ab027204ec05d8f370076117c15588010ffe22144478ded085a10bc7c485650166046ca3140b380620074012802f01660f1c54a411b883e3fe4772848f091a121429485330b5616b443488b1023602d4353900c8ae7112c2d380ff2002107c7fc857312962a7426f8f9f02723cdc01d845f05562a144008533110a2b5c56d8629085d)) (q (ReplayFast.packedGroup 6 0x4f121d7c0e303f229ec1d782d9125d0ebe05980e315be15cc585848f090a107c35383ef15e60eac31689da8757108c20f895081c702cc071857683bf057408141db8846107c1c0861115fd03960ed89cb137607844db40e38782291405983af09ce0f041af8249075603c438c83dd081e01c415883d507f61234018857d01c617dc13b90c515ba077c37e848d084610840179135126a05740818627131d038e03880b301c61f340728a9c875f14cc29680b3075e046451287cd145d0ebe17c83c106be02cc12483ab01e21c641ee840f00e20ac41ea83fb06fa123400e802f0afa042c1e78a9d12962b5c07383d702aa1d444c2878d075e077c2fb902d03c22b3a1ebc6b920790f3e37987cd154e255c2b289d501ce2194451852718da2b021e0c1f9079d0ebe4f587cd13e90eae58787cd15c50e0e0f9841486df123c246833507ae0a12124c0b304921ed43db8ad684932c2c3e08ade83f30dbc05940e5884e2b3a071caeb084e2a9a044c0e5143a038c4a2407181660eac03883af00e20eac0fc80b314fe29ec3da8a72810f0f0453f87c114e501c604482490e32108c210841704921bec1c1808702c201c4246841d005e1e1c39e815d1f263f5c0b48fa688970f04534408984921bec1c1808702c201c4247841d090a1e2c3c28b1501110e0e1c18249010e058400e802f27a604321d5c3ab04921bec1d6c29f0e210eae124808702c2123400e802f07060eb42988583021a0eaa1d6c08702c20e0c00e802f020a1d541d5c087083a04aa1c1c11904910dbe3758b0b0fb22b7a124c2490c321da4124c1f901660dbc0fc8a770756021c1c186230e221c0c53686310c2e09221c1c08702c20074017838308950eae0fc80b3075629cc05981f907560eb43df8b0e875b02cc0fc83ab160d0e0e03883ad010e07e405982f10e0e1c441d58a7305e21c1c388841d0f7e29641c18fd705e21c1c388841d07860c3c30789fe8897043427c808702c20074017810d0e0a07e403880b30f0a1cdc2d3844b14d1188e0b0848d083a4e6477a8ef2875b1c1c39e83ad0f0d021e043879e8c3302cc30c8ada873b108c20e8c70810f021c0388031003a0e74a3d82438846107412143c18dfe1f643e18ae2873b02cc1ce82270c461bac35541df806200741e08208810f021c31981df103e38040be831c903f077c1ce863303f201c4059836f01660f1438388fd0b4d077e0ef879f873a02cc1a1c61906862b5a30cc7d90fae2c1a2d3c5a715c61efc56d45a78fae1f1458b41df873a01c405986190df6077c2d38a210e56271c3e289dc8c470e7405989b30c451bfe58787c515ad188e4e987d9138d169e38c80870846108420bc29f0edd077e30c86fb0c66021c2d385cf073a01c4059841d03be1b7477d8787078e076a0efc6fb0e32108c20e84210ede281c510873d082e077c82b837f14921f1452c46198b4e173c37f879f0c461e7c54a8423083e254430c479f810e1234393c52d0af91bfe37f839c8b4f0e7403880b30b4e108c20e872728962b3c3eb8aee8e4f17dc56787d915d5169e1ce80b30b4e2bcc3e78aea8b4f01c420e841488971ef453f439d810e07e403880b314e60e7453d81f9079f02cc53987cd14d10e76211841d084229a43e087d314fe29dc38d8a211d861dba043c63303f201c40598031003a0f3c0438a7b0f160f141e3839d0402082438190c50f0a169c539439d83f2021c53d80710f160f1c33389e4810f07e4038841d010e10545368a730c2a18b41244087889602cc038841d073a04640fc8a7300e21074018801d20ea09dc0438208879f0f3c37fc0b30dd71f443e78ad6889702cc3a581f906dd0f3e31981f900e202cc018801d079e1bac3c583c5078e1bfc104870308961e1237fc0710f160f1c059841d0c1e27e43ea89f48dd70f3c0fc836f01650f3e1e786aa8c33186458045f7884610742fb46ab95be02cc3ec8b0a8bef1bf42fb43cf8c6601c4059878b079e1f0c1e283c70062007437d85f3041227d4333c41d0c1d0f3e31980710f160f141e38031003a1bec2f982090f0a1cdc20e89ff1476199c57b8663079d17ce21185f28ccf1bec03887850e6e2c3a319c1f912f202cc4c287d9131d18a63de8b068c4f1f344c2408381063faa307d4d91fd514161ec90c2879f078483042d18cc227ba0fcc1f9125601c4059841d0d723faa0fcc2d127120f3c16880710846107420f850505b2183c29a89b70c4e18340fc4627891e108c242841f069e1aac353460f883a27d429aca4d1fd514161688410879f0b44170841085a301c4059841d004a12141e783bb077e0e9c1db853520ea14141ad82d08a0b01c420e907501660c4499c85050c1d188e4ed8a950c662bca307c41d20e2418411789d28a6b107417082d906224ce4282906103b626dc4de82531371141635c89f509772bac3338b0a879f01c4246841d003a00bc2828535079e100c170831108a204642e9892d0dfe04342c1812a88a322c425d431188461074018801d082a17bc1888200879f1414038841d004a121483a83cf08a20b46209811f07b60d3c1688a0c88a3108c20f832506b6184422843cf82320d7c49683cf07ae104a29ac071083a14d483a898e8a6b1074170898f12d618843168637131626244c986fd12b91416038841d05be41d44c7802f091a0e940ae83bd05be) (q (ReplayFast.packedGroup 6 0x55455789970ace2b7a188c0e5068602cc2038063091a15f4188898f1ffa1aec7e6431188960d0c2f58063091a15f4a31848f090a00bc2c8810302ba05641d283110756024431186a68b23039405987df0729112e07283430166101c3ef87b100c612342be837d089605542bb8591072905560aa869d1301164620e839d082a076437f45778a1e41e435a90a68a1f1aec356907a8897108c20f860d16162c4c1d7c61d160102ce1ee8063016615dc07885d3075e1da21a1c06306860e8ea31848f05be19ea1a1c0e507ba018c2f5834328c6123c048835b049619ec13e840a8687039407883dd00c6123c24686770cf6077e2be8a5b091a108c00e802f083e228c3088325081622941d2810d03be1b6a199c01d005e042c1b78f4081cb121407284bc850b0c9c19942498e32123c24682f10e02281c3a483a30686143a072c063091a092424787e30e32039429984750e4a1d7427085f308960bc41d182848897018c2708249080e1c64247848d006200742258a5504960cb41048a07074a1d22225c36f0062007410383ad0cc6219c57d43ad8dd6272a1b7c01d005e29e2072c06304921f8c2998063091a15f412487e301ca061c1a1c35f28c600c400e802f289e042c38087951c0217cc1b7840b05c20b7c89740e580c609243f1835f28c6123c018801d005e041c287834307b6102c17082df0cf6090c10480e505a23f021a1c02f003a041c1a1848d0afa11021a1c967126206dc4c2406380c60d0c04383958846107c206895108a1021e211841d07a5018e2d383ad010e0e5438c83430846108453883d505620cb41908485097a123420e801d0a4e14cc23a875d10ca093c2d582110b22018c4e989dd0f1a1c4a1cac73d0df60d0c2428a21072a12f42f9852d0a4e14cc2258ae314fe07044b1444b90ca1d74314844b159e1854568444b891a12142d587130896163c2f7861515711c4e389868514de07044a94713a0fa1aec85546298e262b5c5298aeb154e255c5608afb05da1cd437a85bf0226163c86f459195ae29a416189c6872b0e544968343090a12f437d85f305620f544a1876714421cf424685270a661d7443285ab0b224efc3dd86291606185457b47bb95ae29cc0e089568c5318a480286ad200518a62f786150d0a2b3c2dc8ffe8bdf22d456845918df61c643dd898f131218544c543958e520d0c5108087810e02ca1a1c591075a17bc05985910e36518c1a183dd11fe247444b839508a117be2c8871b090a1f6c47e88af097a0f5423a801d005e0094015841f139a0ac4190824f1145164600e84850c521d9425e88fd0b221f844a1832107aa0ac423a852d0a662954a2785ef281a018c23b89c08b2318a42c888fd090a12f4a31875d12d622bc190894c92d71d742c88485097a518c194894d9146251604882e1049d18a60598629128a02ca39ec2f30e7a250a4a2c5a7010d17be3818423083a00c400e85ef0bea1de433a922a92871c6437d8a0687270ef49c44387870e28fc1c98a14928327340ed43ad8df61f6c1d64935891a12143cd85aa925f25ac4bc82c3131d247e1ce841d0062007448f492b92562c4a487cf9b04d23e3a47fc3210656243a314c629162e23fc587459186861fac059444b88962b8c2c889b48897112c4d3858f1345112e2c985991569091e211842108950236046824692572c1c33289f8923f080420a420d891a1c24106491d8e061c42487c3d50562104a225c2f10e0e1b921c9c39313c10d0e1a18a6914ee1f4c5394087810e112a3ddc423084229c43dd86e48f1b1e344ee490d803a00bc4c0810702d9241e00e802f22fd2416194833508151eee246802f0e7a1d9c0ae834c8c5318a43e087bb15b518a63148ad69203108c21088a308a21c743ae8703228523fe3dd87d315c51d76211841f10ca1832344c6890eba2c3a344c6890d1a2bea3c6c78d0b26266247ec339065a22ba3c6c5870b1e1e344e148b58b0e163c3c68abc91632abc3308aa68f2b123c5a886768ddb1bb43ca48a9821a040a452c3bb11491b6e36d896a914b123c33d831091470e044e78afb0c6e2bfa0edc1db0702273a432c48f003a00ac0128485005e107c11089cd0d45209e30e89f88dff28bc5838aa7068e4a8c3fb8d8a898f1bfc26347e58e321c6c3f2440d881a2c1c2068afb0c2e2baa206c40d0c2a1874577481f884629aa3cfc32715891e561a3938d276d1e36210841f0246147a374c423083a1b9c37486ef0bde2bba0fcc1f901c629ea124c0e304922c6a331c6150bae17744a98aa31456039c81644bb891e108c20e82d50dfa07ccaab42d1897627f416889f4897712ec332866315e51da636487a88b231644565475d8d0e2c0a3aac68514111bfe1cb838514291bce7eb87591fcd1bae575862115cd0b56211841d05a9076e0ed83810c6e2bea36dc9930c6e263a1fdc54907f51aae24892fe86df0f741b742ab80760aaa319c26723b518c637c890e8c4f10843ae462385b21e52180c1890601186613d934087fb106c1fe408b8e36022a1c4c461205d0d161a283888bef151c9fe446f896211ba078c35f01e1169e37d8a8688af12c422b458387ba50ca2b9c3d51df9038e3a580e28a3351ac28c41e5806e0792273c0af27d5109e24f9538882f09bca4343fb8db64bf21ebc069128504f6239813c879f058c82343c182e6) (ReplayFast.packedGroup 6 0x10740f440898a0e0fac04385eb005201c424784230842009401584e10cf619dc25d82d50dfa09e429685330fd244d423b80890052255c5178133154d02261f5862105862c042638fc68057009401580890bd6021c36485f30052518c20e801d005e107c296853302161b040ed80911ec63d947ae8f4300c622c430080e7145502260148071091e1214a9d402b810e1c642f5802900e2518c20e87250be6281c751809103b500960438719005201c4211801d00560094017841f0eba2734306832d0f3207d2043c087011205b2043c089010e07cc0fd808f14de04fc17882f314560dfc527413f83e6023c5688087005201c43b8848d083a121445787110e3e2a245818abd0b1e3c42047c087005201c447e881e8113021c0148071083e022447e808f075624e4228408fa8c6023c17088a2811f00a40388089091e1f7424286a303e62bec0438779083a241445785730d6a3c5a044c0870bd6518c24783a30cf619dc0448347114502260fb848f010e00a4038867703f219ec1ee871b074617aca31848d0846107400e802b004a00bc20f83ab0c1a27343cc8337065a0c9450383110afa08340aa834320660224047813e841b229456982ec83f30d4c247867b076a1e520fbc0290fc601c20f4c08902aa40ca0efc48f090a1a8c014841d01660832043c1df03d2077c0f98029091a108c20e841f12a22bec4f88ad1072a021c88d8b010afa2a8c33285652129077ea31802900e200740158025005e107c0fb83ab139a0cb40ef82df12021fb20efc41f03ee00a403884230c1a0074017802500562734196834f083a0eac24683951202446c0ef87ec83ef103418388a283e707dc20e81f905ae0e0420a81f3104e27d20fbc2d70bd6518c0fb838105ba0d1e0489174868717ac00e802f0667043429781048623123c38287090ced02260448310860f10741c142ed891a15f419980e483f307e416b42db8052199a16bc5fb08190836137908283f700a40388779083a3c0c78288ae83f3098c0fc81f7805201c42478423083a108424283810cf64b34381877903ee07ec9ac8865115e1f7489a83871e0507ee01480710ef223f42f594630d060b6c45782f3064225141c341f984c617ec2f5802900e2518c247841d090a107c043891f01221fb41ad82e1049e0854353865f04d24234300909a83eb1c9450340e38e3e0c1a059c689141a1a243aa8a12812700a4038879910c9018e059895e8053518c0fa8029012217aa014c5eb03ea018c01481f928c6123c24283ab0fda14b4293820d042207ec07186a70aca024a071c0e300c62c2c5798615160107ee0718aa1154e1854551409383f6018c01481f903ea1fb4296848d0afa089c24780e30cee518c20f90a721463dbc2eb82d126da024c16e907683f7518c0fa8063005207e43f68211075614b4293820d0a66038c16b83430aca0bb405981c103f50d0e5538aa30d0e280a16bc06305ae2c2a176c063005207e40fa87ed0a5a12342be8227091e038c33b841f21423db401d847c85af2c043438a1084230b5ca2d420d884600a403181f90fd210843f68725226a038c3d88acf15ae29a456f8ad1153a2ad452486ef0cc21c542df84c905da1ccc1c2926a83f7038c01484d483eb018c01481f90fca038c211841f0fda1fa439281db0c2218341968799140d076e1d6886715f618b44e740e380c600a40fc80e305aa1fb2071c0e300c600a40b6c7ed03f1057602d80ea81c717ac2998063005207e439285f301c612342be848f08460074210802f013219ec3f484bb09c207ec89a810b030e00bc00e810b005212340ae890d02da08444978f8e81c7018c01481f9090a08e425e40298bd60d1c1ca80290bd6518c0fa80630686038c1a387e307ba107c10682df0776298c20583251272076a106c48f0846107433d911a83eb00a42f5852f00c6108c20e801d005e0dbc384820d020a241c0fa8795223507d62478423076a0c3c0fa436f8bd60e541a3c52d00510d0e014806306862c4c29685ea8687018c585834700c62c2c1d583ae86232604108c0891262039c4b840e58776061a059c9570cc2253a014c0e5005204d41a1946301660b8416f81e9923e0e5209ac3dd06be1f7c20740b3805203941ee801d00560094017841f148e102c192835b128100a61a180e507ba1c6c0319463091a0074017837d06220dbc1ae80b301c61ec43ef84070bd615f40478135005204341dd83a703d20844466824b1eaa26da108c48f083a00c400e848503b2084410086ff067a0eac22585768167018c18880e10686039400e802f073a28dc08683bb016627f43d887df080e2c4c46681d90dd90e76188834300c60e74187951715e50d1e31b89da86230df41a180e500c6518c247848d090a15f405987b10fbe101c20285eb06220eec1d383b703d20d1c5858b130aee18dc4ed83ab128a112e10a86a6868f0edc1d383bb080e1f7c3d8848d0afa0df4a3186e9068e112c519892b207a0e5407388a512b60244603444b8f6212342be837d089628bc4ef86651ff9112e20e93b711ee24ec44f92a30ebe076420a82d0868f2aac50e8a430dee4eda0f4c44b0dd20d1c5558aa713ce28745218665276e1ccc0f443478aca137c56d8a25276e0d1c3fb93c68897018ca318aaf16162c4c51b84df0c6e1bb44ed81d926e10c46031831102ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1924349448f80e22732246d41d059912161718111156d11de7c084371ef9114e3c790d2883f3ffc20f8fec88a30fa4aa1444b844e01d221cc54b0491108e06c810a884315242be441f886e3cd220ec64f11e1105e46b8e9a881f1e94354440d8ffe0aaa1fac65512410f461f882671565083602d820c876f191c96c43b5839a4b9a186c30d25a507ce25a81f2875712d41d543af8aa20922159c4b729d1087e1598dd8840309f492d40618046018410f8200875b154c8ef43ab8aa2195c12443a786760cd40d185b487473e8c5498f8e810b0214484439d8c9e47f21cdc7770802538a1cbc65105c10e561bc8fd507ea3f1a1c8c547096e09221c3d2f30af90e163be9544810b099414780851019039601e827101c90e0e06c929305a903960b780e4870312d49ad8a8886ff04bc87c437987e254c21b7c2b91b050d4625a935921e609221a7c17310ee289a1a5c4d725110d261b88db68487016c121434784ee52121a1c2db0ab1007600e8350868300749094311803a52aa092c01d0249085e00e8216860f00741c842f1803a3d62176c01d248d0b8e00e90e485c3007491342dd803a1a6a16dc01d26410b5e00e930a85ab007493642d1803a4b02135c01d21d1092600e849681e700740794033803a00ca123c553295a2062121c2970c922bc2111c26705221924901421d84d646c2108c8c1085508369a5920683b7176411781da84171d1c1bc42058082249a0fdc84b2481051e0b4814683f300e417141f784d653da0fac3dd0fba4c320f9c79d05cd07a693a819883c7151c8ef41df85de464482041db8ce2078c1cb82cc82db1d948ff415591ae1b0a09fc649052250dc8c6413387ce1a7c7a941138226330466e82b919d9044e0898cbf0576331a089c2b705863382077cbc9037206d40d88bca80cb213472b8f3f23962ba4292806481cb0bf4059c0ef29a9024e0b284168123191435889ac811f141c4264089a48a1e0c9f44087877a0a0a038c01d043a088c0194063803a45aca9f87aa8063069c0cc402f88e24d0a015c5a522d500a6253846508aa10e4229402588d64e5a00ec01d0dce021c014807128c6009432d85f3005e00ac3f080890eba21940188aeb15ce076c35d82dd0cbd00c601285d5003900ae00e86e70bd6021c012865b0be614b4015402f803a1b9c2f58087004a196c2f9802900e21f7c3ed8239005700740158af30dea2aba015c01d0de21bbc5504025810e00a4038802b004a1f6c43240258056007437380870e3200a4247841d004a19dc7898093140d00ae0438719005201c4247841d0056426c78b88af004a19da015d4630056021c01480710fb6108c20f860d016600942f584750422076a015c025003a021c2f58029091e108c20e841f0cee4234296860d0c022c043788aa2804b021c012801d0dce17ac2f984e1012200a4038852d0e521e540994025810e00a403887e100c50076043802900e2009400e87db0fc2018c5398a6d0eba143200ec0870bd600a4038848f091a1074018801d005e107c04881130fbe219429685270afa0924085808f01ca19ec121802b05a20824846909b25524182089c02514f6021c38c85eb005201c42468423083a108420f852d0e4a149c2be8a6114d21fa453284c90aca44d438b84e521123c3c7868a3f114e281c39988ef012617fc3068a6e8123021c29985ea804b021c2f583eb004a0d241a583410122044c1d585330976255c4a7861512a5044e04385eb0a6624da048c0870bd60224299893703e224f2012c3eb010e17ac014807128c6107401287db00c61d74432811301223c5a089c02507d602240148071010e1c64a318423084222bc538839b010e00a403887db0eba0fac03181da8113018c043802900e21c642478423084219e40448a71005201c4043848f00c619e43ed85eb28c610743ae88650226426c048c1db016602441084113810e00a403887db0eba018c2f59463006200740898205012208440ef89f513e218544f74113810e00a403887db10ca123c03186790e7a107470082db070e27d43569082811300a420e801d1e264f049a882db13dd018e04386fb0e7a1c6401480710be61d940fd8675048e0e1a012c02505e2021c38c8701140e1cb41f585eb005201c421184210a4e1fa449a8093226a17ac043852d0a4e018c38b8423083e1834246857d005210740449097211e3c5484c85090a1616e45688a490c0a17fc10540898bd6021c296852700c61c5c211841f0c1a12342be85330052107404486010bfa180c783908b211216e4524894b153a0f44089940e811312342be8087005210745808afb15a22a8c52786ad0aca0e1484a84e12101018e211841f0c1a12342be8029083a2b1c54c8ab5157a15948448601212d009604385eb0052518c247841d00620074242841f00c604fc012867b048602241688209012208448468f6320c21a9c954909a827f021c2f5813f0dfa17cc270852d0a6604ca09fc025010e17aca31848f090a19dc04480910a5a0b7410886a702aa021c2f5848d0a4e15f455a8ac1158e2a642b2850e811300940ed4063810e17ac044852d0a6604cc2f58087005201c439284e10be614cc296802f003a042c0aa813f00c50556014841d1fd504fe014841d025e3e4a099c08f005e0074085848d0afa061a047c02f003a042c246857d0052) (ReplayFast.packedGroup 6 0x203c3c78893270616aa12ec645094a0a5c137836904ba02a24cac05b242d12be25785470491090e3598242930f175ca67421f843e261a460c27f0ef223024b5c84b12b504f62ee813c8ae705dc2b947758e7a1dd43f4440388060ba2420c29d1032519227bcf7904ea3dea1a4cfd902de3e5210ec4f7283507de7dd8f7f12d63ea209ec21d108207da023c047027a1db41a44403880652624c4c22f1311165e865859682030a3c08090d89327153ca0f498f806e44c403f4987930e36124c5c553049126260e682651091261e9388da0930b31ac16e497fa6ba15f24bcc2670c9225e23b9c215033114760b38f22870715340bc8382874f151c25a83a703c622043ce851d0a36068c3b9897e930741148dd4981852e48e24bfc3db0fd125f61c2897c8b6b1ddca70867b276a10042be85c50b6925f6544923088f30da4137847892f3151499949759552150c4c392e292e705840b38a8b1f5125c60c4954c8c470124311496b831638124b4c17d1e51259e425932c823705940c5811b25dd25960c5925524e50a2e19b828a92c7003c96c49618d9625823a3c05124b11d16865829712fe4a02380c7450e8d0dd61ba87450e011d1e3a38248926f24dca4d40e982e616e4074495f8aa647c2074c19101d21d8a4add00524823efa4abc8152925255629687252a15254e6f68882929f18044a6c45d0485081622e820492971db433d48458bb221124a2cdcd0fae1f241578da30b06373a4a1cd8f235125063c594050f0924be020892e8e7b1244a0f902a86270c4c39e493f902a4d2249ec883257124ee8cb8882912f0fc444b45938b26307a49bd293219a4f8249ac5d728fe49fa498c6bb059924be2ef93f72571076e35d81da9257175c93f828f0203040446a8009220d22c620c88b10ec5249e25185412371248e2a09438923f1fb41ee87e2923b22c458445978b2e24fa486c3bf02ad076e13a81da8b2f266c2cb92aa920f4e5ca2090ac920b04bc1e7490194e2146247fcd87056e368a47ec5c9040d23de251854115f20024005864704d20a3c8db40e5901a020441f80e48cd7126c33548cb91964052092c02d02490ffe20283ff08ad23061dd87ec8c37186c34848b5a55622c640a836c915f0fc413a86c311be217456c48a78b663a6a422c22f108917863de8d3d0b4e35d2023c0470bc23cfa3abc7571d023882452c78304f645349da83869147064452592530d111e9e08f83d922ad1d0682c87a70e82092244fc2651f85225e09793e690fb10441ca8e1c827f150420c86b7094204fa405ce7b0f5a38722ccce7b19ee166473547bf9b9a1efc6d147179c6a1c5c40587d70f8a3a3a405c7171c6a38c43de8e2c86af2d5443e8357101521f65c982b7170121de248854b0a92190433b48718c023792380c70122420284124440f89720a8c2074765a8521d92433c4872a650a3635a828c90cb127449146f184d21bc2386c2650e19049600c81248ebb1f343ae47578f9e1d5a396c71b0e5921462578a74904f0d6c4a244bb8bc612ea40fc4f928ad1c2e32d897489170124245446d8b0e11b207dc26901f51bc6358870a89271bc4249481986622caa34ac6b70d29202e15c8b7c8fef13c490e47e58d961b643c447e186520ce4127421fa806087c69b44d389924d52092c4d3024a147a3efccfd19f61ecc67c42478336091a3ddce1d1b7e0af46b041538a9e054a184c35b06111e363e6878c896300ec01f8f2088af12c422b806d923601b23dcd1670f6e1f246be47b582320f2a343c7b50d0e32dc3eb8c7e8d0f1f6434347b5994e32943ea8c7c8f4b046439582028f2b39ec73c87b91c3901b603692b30679134626884cd0a711e363e987d91c651da63b48c7f18720adc63047698ed20aec15c8c2a8ed3309c1618c5a8ecb2c349d591208ebf25543af8e7d0faa38823afc7cf0f9a1f1c70f475d8fb21f0471b47578f6a1f34711438da2ce0e346b1475587d2018a3a4cfd504ce3f8a39ec4ff02111cd690881828c2f38b430b8e288e670fa41f286a88e5b1c148a1471fa422056238bce35223a39dc3df8e1c8e2b0994485471388c643d2388c05309464d5c40580a88e031d1c1ba46ff825e014ca8a46f58dea34da37bc1731f8d1bd66b287b91acd1bbe13188508dd720dc41a882b21964cfa1b9c96506e625ca374c2651f951b6e147819124a113bea638fba85ff137c17f447384fe19fa023c04708e613ba360c25910e11a7636394cc8d374ca42df87ab05cd0c2613e83088d27153417846898b764f0a343c7d319010e76178854b073a178c2f4896886a30eac1a8468387f216f40e34667901a20aca13466587f216f470e46638b721672330c27d0821156699495610ab21b342fa465f8bd608bc792462981b603642ac462381420364019460d88b62a7a302c0cb2a51180e24d850711ea400a0a4c5b9029117fe35f8e1c8bfb1afc68d40f983a6012404f83d728a2081c18380f701f20c322f9d0f51e4917be03886a68bd708d41c745d5807621f421745bf866224e44ce45b58ca627ca2c8c511227d15ce13b946c89df13bc8bd4567aa3a4432281c50324f114be0b3945c8a1f1d5c2ea8668846708cc1fb82cc822b09f408a450d9bda1ffc8a844e58f46096a270c4d70a6d13561fd9004899300649c244c7a67a22421d7c653075d12ee3289420892f)) (q (ReplayFast.packedGroup 6 0x3e54327803b05da2a7c22d95290896028c2f384270ffe00ec0398f8b01963e5c0818f9f2082150c2de8f8d04f2211a225c2d714263e2c24f842703163e7c225937a881b11ec075840d06e5096612c87fe881b2a7c22d948905da01cc0978a1d12ad03ae2068f9906e603ac03980a30c0903ae2518a15081a0dcc029841908f6193c255935905620f547cb8a4b032216e42a080eb101a203c40885071126231c2ce878f030a1a8c2fd843b1f2a11ac25f916305a6007c878930f0ae209244f089d5020528562068f99095612f422d837300e6130c206803b0146128c5258191101e4dec44980cb014611ec255864f0756069425e845b291245347c8817f1f163e540b2952b183d279e13c89d4881b11ec1b9812f081a279c50a86ff145352247f84a15942a0dca206c4ab0c9e10324f3c3730076251e23d864f09560eaca4484bd08b612ac327837f29762aec4a3904a86e70dcc4f34a09a1e227849874a07a56e203c449845d24f9279e25584bd08ea3c821b9c47b0c9e028c4f382ed153e54a4a44845b08ea281c7a7816303164ebc7b482d7019645347ad817f06d20dca503d529153e11d422d85e7110647e479782ed0c9e028c16b80cb1e4645340b1818b02fe4ecc1b949e793ce27ee2559489097a11d479649f593be48224f3c05b08f6028c4f39529268628f40648f3113f63cba4f3c4ab0c9e12f41d584751e620834791447b88f628222f3c4b5140e2a7c24885e68a1b11842864971aad252ea23dc9e708f627d44b8847b093e2896a448fe492e328947f3805329e23e9c4b887ff0c1a52ea4b8c5532196281c8ca89711fc9289625a8547291212f47f2845b140e1ffca5d49e793ce282623d8f9293cf27d423d8fe9095600dc50444f389e63f222cacfe90dfe3f9a23dc5951f36279c2ca89f508c652ec94a87ff1ffa11ec50fd4891fe9279e2ca8f9b0b2a27d401d89f72005239e25a845f13cd16564fa859511ce118c25a90b71106279c50948bd917a10b2473c9f508c6239a0cbc1970d41287625a845f0556279c3ff4a19a9a63f3a50ad5471ff51036a96840c9277150425184191275283622f8ff0927724ec85b459593ea16545068a13a9123e52508c0cb097d28365068a0fa9123fca506c4ab0076282625e845b06fd280e95a880d149527de231837e8b2b27d44fb85951f3127de22f88e7a4ca52ea2cac4ab08be42dc44189ef2196223c456859511cd27d64fe8f2b13fa3ccc4fe9489095612c47968f2113ee3cc45018f2f13ea223c306817109be47e482d88891e6e440494f4a07895618346f64a03897a116c23d8aec93ef12ac25e845b0322175c50f92b688131e7425a86a904420a6c20487292815179e22d89f6813b03ac2f3809d25111fd625181910b7215043fa92de93ff11d454f49fd895654ba1fac3ab02f60fd2457c6bb115d27ee26f9564841b03440b1820c85d3191c17445ad8c8e09bca1745918a8e12d42d68591153527e60c892ca917b22f494f49f5910647324f8d4d31fa516fe36c87372a9d0b9e17385bf00c52676255864f0d46267498e42f3a4220bcc0ab420ba852082c12449ef893e106c3f8864313ed27ae3669478914f229c45f47fd8d721ff24f3cded092254b2213c4ab0f3a109a07dc6bb01f5209605089d5068119a63a886b90cd106a60d48824875702842a6824887070eac1c149e58306278e32790f1078e19da34dc4ab0c9e277c34d827d261d1d4e3a98f9c93c31c0c2e185f48f0f03bc5e28787182d0d0e1a1824893bf0b9c2df930c8a070b9c3d58867066224e2044c54d01420924281808893bb128c865889b01561674144878f0309220632784ab26b2186413d94a910ce4c3c38192ba90c7127c9bd48419ffe059c7d84787825207041b8475382c63ec21c1c4ab07050dde0c88377106a3842399c173189d13ce79595551fd10eae255854d29e605e454483aa892b191c4e5440385d6218c3cb43a796962cf41618b42874b0e94611437197aa33ac0dd8c1c85ab4dbc7918f290f0e3cb20f1c17d0ec21dbc5284179895615340bc80d9152649bc94982d503560dc419d84f2834712d40f188810246068c3998841092a0e9a174c26f0ea650ba172c27708050186172806105d10eae25580a107551e1e24f811a89cb13943c349db9e563e4c55d8fa692af3cb47d48abb1f29109e213905b092222644ab85b089cb195c27243ab875613ce2a680a109e6543a4ebc4d70915232e3ce87e8811f023c7e5489d894a064446587628b2f22742cb41378552233409b498b8952262a4a5c27b129527562aa85570c824be24e9d28f1fe9273e2a98b11266927364dd8fbe9167059c0c588b327e9272e971880d25dd271e3229016920351ac4804597894a165a49bc177126d1d16252874492ab1c644aa47a788ba469a16cc2d90f4d261e22e898690cf1244433437381420dca146c49d0519270e2aa8cae824b009c09246d38b9e22aa07cc6d301f1018600a80608447127411141e9896e07a248ec41b123a14fc4cb49c185b61e124ddc4a5137526f629887ea87bf00ec23183de8e1b127438649bb852e43b4aa449b98f1e062402b49b787aa3b0a4d3c5d711ae22144d39472936b0a5458489ada50a549a4d1c1911345269e215874b2919268e0c58fac93331ab479941fb83f620324cbc6b10c8a0a5402d8b0921ba) (ReplayFast.packedGroup 6 0x151c27c948907062a7c43d89af0bee068c22d8131096a3fd408e84e4826300ec0538fd91ff2175c17440a791ce50aa036c013096a01b418c8f330bae029c25e948908b6109c79640a79e5e3ccc79b85bd0d721d447378e7901331c0c50b406d80da004c25a80eb09f25224a9785f705aa3cca036c01301d6028c2a9838306323ccc2eb806d06321e744288f2d08ba109a036cf2f1e663cdc013c5bd0d721d447378e790e062502009c01300e6028c302806d002654a405389a3004e07e47df92090b9e4b5c50740278026292c40888c7101e252425180a713460ac41ea806d0956193c01d805301d603ec04c937d0262009c06d83428133026404e85b908a504c6525880d110a00ec90485cf08c643e4218812913ad03ee5258811118e128c05181a5095603ac070855b09f218ec25e845b21f204a409880fb0a7e15242a58105013a1e3c85c859d0b3e07042dd85070a72380409a94fd19c633a4673857919e20e2c26741058956193c9ac8641241103eea4484f90956193c97489af0492277c11482df21e1029e009807301461814036864f09560284124853f0756004c9ac82b107aa279ca94809d0f1e029c0fc8fbe814f014c25181911496203c4088949118e198c04c409d8956193c0c286a305a6282204cd2151f7901b604e801301d601b404c8a19200502660758013013a01b401d8a4b101a203c4428949048901b603690031fba02647d690b71116220c42790c70125026603690031fba00ec05183831ff61d642eb84630b5901b60368a4b101a221441590b71f5e509c7ef406d94962044463880f1126203444288150322128c15883d50076106405184ab0706029c2a085b906161674321878f0d521a8c110829d0bf610ec04c846b00da245c2318d8d085e18b4679409d81d6004c04e80a301f606944d1810520063eb47fd8a19216e175c23181f911064b5c7df90cb218e3fcc13b80a51c3611ac1298cd0820b03ec4d1801301d6027401d8a4b101a203c4428949048a292c40a84a304da190c082830b883246b2136c2b107aa292c40888c7101e224c4068885094612ac029841901d64d6405394750a8216e4283859d0f1e1aa43518221053a17ec92e843b013211ac8b1806d004200541858def021605841a541059496203425184191ffa50d47d540fb802603ec8018a192006014c07585d708c607e42ea8fbf044e15ca07dc0a301d60414009803b149620344078885129203ec122c9ed041b42dc7e841c79f96534c7fa410582ee4b74248949b252606ac866833b02460c4c3fb902a81f7028c075801314962044463880f112620340c884a302ee4b7406c84ab08324d6407d85410b7216743c786a90d46088414e85fb24ba10ec189809908d6181c22b89170e3d03ee075801314962034442809d014f42dc7fe409d82fa4dd427c80a309560e0ca5781a513464bdc2a5809d2006401c2eb86b919fe5224281409d894622b4406880f112614fc20c948910ce17ec21d8099a3823fd2009c01301d6028c4fe8f31013a3ca40828f2f0b7205cc04c80cb1e4e12fc0538f2c81333cbc79881730b7215040c884ab0c9e277444188b7144e1d2c25e809908b603ea082c4ab0c9e0eaca448f2326de199c926409d9e623a54255864f26b2106405181051e4615140838f2f02ce18142dc84a30956193c13d85710139041e4528a40820b3a54255864f01460284a0282490aaa220430240fba3f63c9206ad0f10ff24c3a04ec80d118a1fd2009c20d048a004c7998f311e4e23dc797401388ea004c4d180d51ffa3f447d790031dae16e42a0816709462a5c37588b70d06071c513900b07d61d2c28c809d00b63fd206ac013134603ac0828fad1f9e3fec2a1841901aa127c7f98ae5044e175c07d41058026268c08288f701d604e423a84191f4616e42518647259622cc28384e0820b128c00989a308323eac0ae8fcc802711d425580eb04da3ff47e890030b72004c7ef817306ee029c7fa401389463f442a085b91db23b5476b8edb01b2050409c8043083203849f08177280a3f040829235020e010417c84d709e22334372828f039a11bc96f91b700263fd2136c0eb04da0c5c7fd8fdd115e3f3a18bc0eb04da106418b8541094623dc8cb93ed1f8d0c5e075826d1f9a3f6c1f8827509461aec36d426d81b204e402193e102ee041c26b826d062e3f3c4978fbe862f1504251841911ee465c49e8fb484db3f344978fbc848b083420c80eb01460c5c7998f311e5e128c0c885b90a8220bc45b8df11e5209140d28f2302ce457c5138f370e96101c67b87e90cba1e3c53342458a8216e40c884a30832191c8e09197118a235445b859d0f1e175c3348f37080e1fa43a5856d0cde135c13693651e4905762a280d58c8e09a414791c3236e20341224013901a016c0ae8aa9107e004c28585090ada079c06a85c084b716ec1fc8cea841b028c2558a4101d6028c1c1841928de52247998f311e464dbc1db40eb88f6096c54f845b05da083403980eb13b5096e0758f93041a03ac2ca820d006e251a106c0eb041a2a7c23a8f2a841b03ac10689fd1e850836075820d268611d42358f5c841b0834075847b0956193c24f805b2686116c23a825b1ec23d7c3c7924d032215042dc89b0841b03ac23d84ab0c9e0eac4fd952f1e9a08347b040eb88f60dcc075840d2912))) (q (q (ReplayFast.packedGroup 6 0x9562e78fc3015a3f4c0258f9d007a08bc147826525aa20f486592df09fa4012056c013081202b479a831b1fda118c7718edf252a07e47ce8fc304f209548028a9f23c252247fb82ef0cf219fc91786530e0e13fc3b886ab0a5228e2177c4a90076173c0a989530819095601d8a4b049a203432191bc815b102400990d51fee016c18c90050322150423a90490932032418d8fed083211745568f9d293a44dc7e182270bba0bbc44588831086432ca3e890b04aa02b218dc4090026012c23884fd1f3a401437f831b1e69109e20d84a510d606b2204c649052e1294213831909fa2a7ca44936f08b602a44068813101e22144648949132a3f94796803b26ae10242174427889e0a5ca44946f084d113e3249489089e1bfc525824d101e224c4348fe500963e52227c19129121504a3783771e59112e3178a4a886311844d24427a6de12947988ff3204e21a2087c10f10d10b4e32282d2801f014c4dd400b8bae51ca003c0070016129400780078a86191425289cb06da001c41994a2801f003c8ec440d88be10ba204d1b30c350ffe14790d1101e224c02d849f04ce0fc4970934f0c7254aa1fec297135a4a72121c45d0c02090a1e0c45d035a0ede84e8890875b1ad44a78f2c871f3e848ee8f8c86771b64037833a871711ac8ce43838f1e4bc44d2406f88d61c8c03784a91236145450285ab07d21ea4a34925d0a750e0628a802886ff11ac00f4377852e24fc1fe43739612204c464828c804f24dc2438026869715047074229894a19241149114868f1e0c40f429d8832465a00fc723003e0a721a1c3e9067711ac3918015233a1454253891b0dae0c5ca348cef1502113a18bd25708a90c4e27694e6814b12a4052430b886e11c406584c485bf0e1491842d5a5d2121c52042d38d5e463214ed19d0e46544c257429b8d6651da13dd12b08ba131a13bc54307f9001611a8277000a212213bc2910d6a08d4163884910ae00244b6426d84ea24c2082c79d080e1dd408283ac84bf3ccc37f8f9a802700bc009425388c20dfa126c4a325220c2a114c8150615064e1ff89008263054c87841058a2e102207dc17d103e21843b740eba1ea3eea06ac93b1431029e32f838e813b196c1408fcb1f6a117c6ff40899e622be479340138112029c06a8089153e11d422d80a3291203ac8f084ab00263b0ca8d8fe51e5604142f38fb90ffe43ea044c1310026028c7f4819104523f5c0448fe70b7205cc04e81a50306307204ec01301aa3fa40448fe70b7215040c884a31d8612ac327935901420924a9489e701920274795878f1362292a044c0d501d6004c1148fd71fd2064476184ab0c9e4d64044952f2a523e9c79581650326000c07d4229802603540758fe909463b0c255864f26b2028c083894b04f618647f390f1261e3fbc2dc8703133a04442e182490dca18a490884f11f4e059c1148129027225947954229891615620bcc49f08c24dea06ac0d50263028c08dc4ab148103560098feb01aa0c64795805304523f5c08d801301d605e47dc80d506323cac7618ec702623f942f387ff208108a600980d501d60c6479580531fd6065c7f382291f4e52247f2841b093e1252114c01301d605e47dc80d51d863b1c7f58553026205dc12685011fca183c1b38189256e07344b3880c82f3004c06a83191e56014c7f581791fae08a408dcfa72912046c24f8fe48453004c0758feb01aa05e429a8fd70c8e3b0c76384ab01460e0c09889cf1fce1bcc7f28189256e179c40788d5106a224c361866f07823fbc315905a82f3004c075864706323cac0298ec31d8e12ac0bc8fa729123f9420d849f032e272c7f3419789f217da0bcc04923c2028406c855302ee4d940cb8def252613fc19e829b205617ba06ac01301aa3ee47f4946f1e56014c525880f129212ac25e845b21f5035600980eb1fd2128c7f5864701aa3e9ca4e8f2b00a608a408d8fd704ee05e2114c4a31fce258c8ec4179861e12ac27c948926ea05f44d0947125ee0b9ca8240d5802603ac7f586471fd23b0c25580a302f23f9c0138fd71be24fbc45b8fe52196436c5258f2a804f03640248177061e0ccc25e40138146004c25a84c3097a11d40658027002612d425e847508b6130c1c082ed291203ac8f082b107aa4dbc082809d0f3a1e8c114803b04a6097c13680d503060d3416f86870a5a14cc08c810884db00ec15883d5020a193c13d94a9261e173c088842f0492220c446853f13de202487d8fba84bf13e424242539f663f147fc8245831608c44314229896a12f423a845b1e5a3c942f394ca820b193c9be85bf020904d635d8100823b01cc2f540278026009c053c4b5014b028c5204093aa5e032a036c47904bd009e00980eb00da047401394890076014c0498ff51ffa3ebc231849f0bce28740fc91d9110604a47e080cd13ae10b2049c053014e3ea409a818b216e175c23181f91116220c2ea8fbb109e432c8638227012602947ec818585120d1a09acfa91fe23fe4934915e804f004c08e806d01d60ac41ea8381026203648f080271fea28740fc81291f82510c135402781d60ac41ea8381026212d42a9819701b2029c01381f9075a10247dd873d097a14a4a2141318aa6478425a846b0261009e7f88ff90bae009a098c515297246742d594610c0e44fa08ec06d05620f5400980eb0146) (ReplayFast.packedGroup 6 0x2a7c2da845b132a02a40498fe51026203c359803b1192252434892f500f617ec7ca82270976478403a82e0833b06741ef83891fc906767e48fcb030b118c4ca4135826a13f47dc89ff1e4a004c7e18463291226547dd41359f7e004c7e1813528de5224792844b1f7504d60098fc3000e3ef40518fb506161d8c7dc880f112652240d68fba82031174300822281db3f542de8fc7072a10440b98c7c81d304bc07640e78c8a1ab4432408987ca4ac4156406f8d5616ac032c5510e7e0922014c45d076e44aa013c7911af1001e003946f00ca02240148027000e004c0378ff71fa64a94493900480df009c32284a500ca022420c800700de4a94426850701ce27e47e740e7804e1ab4252806512560222037c0270d5a129403280890bae00a407340658052009c00380131e7e01942e78ff7094a1ab403780e782023f2a044c029000e004c7f28fed254a21347f485070b722274a378fc88053009c014808901ce01bc4da8fc881cf022424f83c1004d022600380130112401418c801300523fb401385d7093e04d47e940898052004c7f6802700de249c7e9406fa8de001a014c05b000e004c02591cb09ae00a47ce84fd2aca4012014c3fd004f009c014900300de13f47f5406f804e001c0149003254a3fd402d8013201206b413d91e311323e6c7e08815293a2c247e84029804e001c014946f1fa100a601380070b72004c8048763113a203c2838893109a3fd402d912b1fd6012c8e58f9b09ae5592003c00701ce03a432284a500de014c01480891fd215040c28821101a443a0c2c029000e02247f480e901ce1ab42dc8ad48113001c07380e90c8a129403780530112106485b85d708c607e400588830baa1d443ac90cb10de089c8038fdd015206147df400781ce03a4322806f0052022415889b70026156c25481c51106001c2a9819d0d5a42dc7f2860108c20e0c432419d8aa612a423585152a9a0c5c2d5819d0675001e0e2888301d201bc07390b7000d0716037847f01d301bc01480e700263fb485b88832196292c80284a901d2127c6cc8ff681d3004c073806f00523fb485b88832196292c80284a9218e118c8ca8a7d03123ec4aa685531bda3fda005c00b222642da003c0e70052001c7d3406f80523cac74c80131e6a022415889b701ce175c0e284a903ce14fc2a18f2300de03a446a888f035a3cb42358515233a230ca5c406f83ce14fc0e280e700523cac2eb802700263cd44cc864501120ac44db82290016250c46a8f21111e06b479688510f3601ba114c5431e463cac2eb855b0eb215842b1855f1e52398c6528e6f02ee1d6a0f3c1c501ce00a4795802700263cd44cc84190c8a129421388211e5a2034471846b0e461d1c49941c581ce00a479580131e6a19147988541084e0356a448f2c8113039c0148027002607140448f351e4e3cac4cc8f31094a248a044c053038a039c04480d5038a039c01484f2838b071423584a70026156c0518515233a032c18b86d709821b6450285ab00de0d0a0e2c0e70052009c0c581c5038e3f920e2c0270052039c0c58013038a17b490089f0838b07147f680911f91071624f91a30875062e0098f351e5a3c9c7958999094a19144c38295235d03a679a8e271e6d039e01480271e663fac01380e71fea11ac253841900a6004c80484a51dae118c94a8f9b01d2400c28a83170db2192403789cb0aa63eba074c027002608a480440e788be009c0098995201100a60138013009600a48048f331f36039c1c089d281cf009c014804b04be400a014c02900263cd427e801300963e7437f9004805313f401440ad87fa3cb2023cff91e6e4a3c7cf4029809600a47988f99251e283a014c04b002615040238f2128ea245428380291f29011e3a288b7106a06442dc8645094a11c4025817123d2071426b812901ce45ec29e8537009a0c742838a232595009e0098027008e03a40568a0f02f30dcc7e740e9815a0292049cfef20ba3fe2047d4891f95011e2dc8027014602b4154808f052e011c7e4804b1f1e1bfc7938f3f00ca206c7e586011bb9011e01380a3015a0aa4049808f0a8212943b180e903222034408882b1096231c2ce878f02f2490402581911d6e3edc7c68eb5071e1bfc0238f2482f349047dc4093811e02b414b84a501461cbc7e4876301d206444088fd7118e09f41a58fef0ef22dfc8c58092811f02b40bc84190a8212943248191049a0ddc965808f1e4d05e620c8541094a48843b14027815a028c7e981e70e5e3fb40bc9005094615042dc8191004e3cd423a82a9051e4b7c406881115522ac446393df1c22166c7ce8fe10a0e528442681a51fee117466f402782f240140c885b903ce02b47e980a300e61bfc52580cb1f3a2044154828f15622d0470881a5004e3f820bcc1e70e5e3fb40568fd3014612a44ff80cb1e6a12fc11a803b1fee05e4286818b0aa63ec20f3c0ad1fa63f0c0f3822b200a095479a92a51e7e3fdc4bd8fec84ab183443f422b815a3f4c14780a3055216e411580cb16fd08ae0568fd3051e4b7c7e18265101a20fc0e681e71e7e438c7f641e79f8609547f680410832173c0568ee11dba3f4c1478265039a0bbc21784332352116c26e84d9153e401425185410b72064496f91b7101a2044326864b107e2ac447792d503ce384442f822b06090bbe0e682652535)) (q (ReplayFast.packedGroup 6 0x52247f8800f28de3cbc009928f1ffd011e322804680c3003c030946f29124dbc0478037249a04bc406880f110a25244498077003e42dc43482311fca02968c08fba811f007c007806128de52240564061a8de004c79a80372912094c7fb40478c02261c347400f801e3e4c0238060801f003c0524061803e004c7ce80a51f1e01847c99181086e3e3436a8f2080c33e3c00f80131f3a029403083f107f222c40478f90814b001c7cb4061800e3e5c0078f93083202940308f8e814b003c7c980479426011ca378f20808f064400f804725ae177c7c6400f803e004c7ce9181086e3e340078f2080eb151445840618322007c0098f9d000e3e5c45a806100ea151413a8f9f1f1648f47c8408f9f3e151491e8f8a80c3007c35895070b2e214a023c01f000e3e5c8c08f93008e03245018f20808f001c7cb91811f26007c0098f9d097e3e5430086ad129900f60bc82df0491007e00f80132012001c7fe8061008e3f4435a94891fea08147f5804b086e3e6c799803d28a5011e00f8a1f003e004c804806128de4aa4799401f800e011c00f808f014351bc797408f808e001c04784bf1fe2004c7ff92a900c1023e0038047003e032479780131ffe0184a4492a91fe1011e009801f00c251bca44808f2a2215340238f351fee3e7401c80a109522a7c22d89708143004c79a812f200a118487c4047811e1534a88801f291251bc0098061014213f423884f516c210d4974877d1036011c05292a908da3cc2052c46d1fe50286047854d0142007c15889b7014a12a44c5831312f902960479511003e5224a378061014a3fcc7968fe5142600e44fb40a5811e4de4a88801f28de01849548f291e4204f4795408f803e5224a37801300c2023c22d80b300c2076400f80a5056226dc05593a90d3a2292059cf351fee3ec401c82448157023c22d948900c207644ca80a309de07da047c01f291251bc0098061153e12f42438489229a02ac27c817f011e1604a8689e901ca02cc95483488157007c25e8489229a121ca378a9f014a5224009806111d24ba40b080e30155039605181a51e623cdc4d181ea81c702cc7958f2d1346180450340b3a5523fcc7ec88a31ff102ae79a90051fc2228c80640a5846e012c23884f5097a038c47488a502fd023e7f08f351f3a3ec40a39004803f0294083801f002602ac7e78191011e10441ca8fd50b761e446758c471c45023e03080a3000e3f341858fc90082064400f8fc71d721ddc1cd82d5011e29042e784d709f2462c7c7826302de0bf495b880d010220fc05940ab820e007c03080ab026a3f7203ac763052a01d2055c107002601840ec827107e202ac07290070d6e541c4b5885481cb02ac76880071ff6041c03080a329120e6c16a8ff30b9e135c27c8b0901ca3e62055c3f100c209c400f801303b202aa083d48900263f4c00f8fe107fe3fda055c19101460aa413f828f1996456c6c1401f8026018400380a301563ffc185834726f23fb47ce8fb10082007c7fb81cd23ad007e00980071ffe4de47d883471f3a03443a98fd308d6007c9a690048157001c05180ab1d763ae47e6834726f23e3c7d181431f9606147e784a9020d061606881631461050e21f808e8157522403080070156050c7f840ab852a12940309379014a268c0fd80aa826b07ec3b1406180c204d20bcc3fb0c4d043e4f9842113e619044bf40938ca61dac33d40898eee0e6c33d840110ee264203ac6b700e9018603080132012001c7fe94891fea460482e8fea80eb20444638813119212943c885bb032212048c64061800e1cbc03a8fe700263ffc14b80611f9a004c0038fff07be3cbc23a8a9f1ff64b7c4078893035a28a2030c00700ea004c7ff82971d9e09e40448f2f0482525406480608113004c0038fff2912043c7f840758e5e0224049807508ea05e47e49489153e3f2c14b8fcf29a24b7a0bcc18501120a5403a847501261cbc00980a32a5e2a7c24482a91612204c46486b5038a0674300869502f1071621f91fd103621c20cecb09101e224c0d68fee830b022435a8089052a01d423a80930026028ca448a9f141e0aa40c892df19c2204c0d2885b26f250547ec40a98dbe1b2c2f1867c80eb024c03a8f270e5e3cac04494890759024e04480750e5e0ac413c89b728de52242da8f2b1e5a090c79b408980ea004c79a946f002601d479a8fd301121ddca44952f1fee462c1ff827d1fc1022600980751e6a11d43978fed0146403404980a9200a02242dd8191082207fc3d695410fbe09f42e986fd148a25fa054c0131fa63b8c76f80a30952151c1bf8ab705520a3c7fb84ed08ba0b7c50082488127004c80680751e6a11d43c18411153e02267e983f9014640142dd819104b602241478dd880eb004c03a80a901263f4a054c01300ea3b7c13c85b500ea004c7718edf114a3f8480680a90922194432989f325ee15f40b0877d1146135491840a9802601d48068ee31dbe22947f082790cf219ec2f185e9241a1dac08886e502c2189c451900481271cbc00980751fda118c01d8053002608d403d87ff21960a3c48487111fee0dfc80240758e5e01d404983df07122892049cfc9030a023a03ac075052e192439782b104f226dc31a85b52912014c507829b1ff101d614b8649094a014c39780130952151c1c28a8906fe06741588279136e) (q (ReplayFast.packedGroup 6 0xe2400f403d81461cbc05980a101be011423a8013003e1ad4a4480e90c021174074801f0d02028c14882230552041c6ed827d29d5008e06580e700460644467803f0146032c07391810166028406f80e52912118c08880e9135609e430080e30d66192421e88650c7a02943c781a90952151c01e41918196039c447819101ca522443480e88323032c073802388ea008a01fc0a30196039c8c080b3083202b432286ad291203a424e860108ba4804881804701ca098c3c7804508ea53ac723803f111e1fc4919853f0b16141c6a580a4807f028c06580e7230202cc056948901d24804072845d0d5a175c44188cf085e10ac8c3803f09ae1c8427580068223007c06580e729120e2407440cba91227f425580a32302130c05980e901ca016423080a101be032c08880a5032202b485b86470349064632789ab13ea4df2088c9fd0956028c26180cb0142037c0c880e3033a02b4171811126f9067606f80a1291227f425580a32302130c065819101c60394059803b01d2016423085d7216e0ba444681071012065c97a80068323151c4c981a3043a09aa051d48901d2067407280a3032202cc025800708e204bc472934301cd06760ce946f003d06760ce80e7291203a438680a2833b064401780b283230644051948901d2067406481df01c906760ce952901cd0696441888d273a202409292f52a22001a0cec19128de0394a4480e92552028a0c8c01f014652244bd80e88317059c9418003266106163a885bd0d7a199465283bf1cf105763248924828f02a48bc87610bd20b820a1c1890b2104f604f8390800f001c7b94137800e3bba09ac0071dd504960038f74820f001c7bd40e9800e3dfa073c0071f0d03960038f1e81c7001c7c440df800e3aaa059c0071ef902b60038f84814b001c7c140a3800e3dda050c0071d51026e0038ef0812308bc35a82cc811f1b34264831501bd021635d884480eb1e4425085bb298901be3c7849680c3066caa8405b806e03a2011c4c5019201bc0118007097a1314064806f00c212248fe855b00b611a43408f7f08ee180422e93d88047001c54f805b00461a047c483f90f2216ec40540618ab6016c030802280df001c54f8f8280c3001c25e8487093211a454f806100de15f426b8f8500ea13e432284771ee600fc9b98a8d1c921fc42c6858919e651247204075800e3dfc22e847680df001c234857b0ef6472c7c28f7f09ee440c7be406188d216042bf877b0ece01bc3408075010a018463f408580ea06cc0de808522b64c244de8c04810b33b45eb85830a4a341c2c78cf480eb38742c1915b050a511c2cc406f800e0fc47bd40618b06456c2c98cba80b71ad4011d4c1003f001c7bc401388ea0324a4e8aa50482011413c802305ca026c915400f9e5e5304005cf81000f016c005800f003e004c0038ffb1ffe01bc952806080df016c003800f1ff6007c0098fff00163cbc04885fb071601864da8ff080b7002c00f801300c2016c03a808526de01bc4e48f34810b01d400582b101462842037c00b00ea0ac404280750016007c03784a900c2016c158865b123a117c0c5407588ea2a7c037c01f00c2016c005800f0026401425286b112550186005800f003e004c21b84fd200a3cc48c086d51f7d016e00582b1001e007c00980a31fda3fa402d80cb254a26d47f2405b8016003c7f484a90a8e007c0098fed272212fc22d89971fc9014e03782488017003c0058fcf00a63f2c2359345097d014e0058053001e3f3c27e8fc9003e018402d80748017003c0058a0f00b6003c005805300c2007c0478fe923022732047d05d00c1002e0298061003e004c18c837f26de002c047807588ba01d2047c00b00a613f4030801f00263cac2f680e7137210c203ad1a1134e2242005c01f0026014c1bf84fd0a8e01847968fe508c6269c00588010e9626bc4d48f9480c3014c00780131fa64014030837f1fed018600f8013001e401427e8fed06323cd485b94a51105014e00980071ffe001c7e6800700a63cbc00f829700ea01847f84075803e001c356829700a63cbc0078ffb0c8a12941c585fb250e42ca029c007001e0c647fd400f801e023c050807500a6007c003804b1fce54447d38a4b1022231c3988fef26ea09747eb40a18026012c7f6408f832201d4456880d110a42dc00f407580ea001c04780a11f99023e007804b00ea007c0099511011e3cac79a8f2308321914a44936f25b1023e0079511009603842c3801f0026028c8a781a501920e8c7e48fd30a8a10641b68815130101d6007804b0562003c00f8013011e54440528f2b1e6a01d479140a5801e0ac404795110946007c00980070322029420f8fb108320572052c2b1011e003c09c8475255a06442c3801f052a4aac40988c92a6e17ec72b812524960292055c03f0f4d029600f86b1052a128c3b1881310b623248a989c70c023f62042c01f0cb63cb40e38fe50daa0292030c4612335003ea448061011e007c009800f1fa63fdc14792df04d2191c042880d1f86235c8c091091fd9003e00f800f00c2522405586b1011e0a5c05180130552128c2c3865b03224b7c40988c9138e266c05688b10166032c5a08137122e520c8c08b1f025e3caa059c013086e187a056c58b1bbd02ae00f83fd1f95023e0038a29003e004c0038fff136a3f32030c061000e) (ReplayFast.packedGroup 6 0xe1c0d1418ba71e000a072c0e503163cd40c7819da71e03920c7c9891e4d062e9c78040829f000c0b8819d1e41027e13e89891ead010679380e52a5206b479780411e6e0fe42de86bf029e062c0d5809f0956193c33b948905cd062e79380e5035a01040a78f370d7e3cbca94864f05da103c3328f2308260e4c946816706be083a0a7c2f1013e005c255864f26b24be49da82db0e06036427e8a9f02a63cac22d85f281b3027c00b935905ce219c303933b004901060d68f2f01ca3c9c178853f002e12ac32793590f6212f4a44802f08b63cb479581a51e5205cc1f8804125f24ed473f85cf07321d2c79882110fba1f6c17f8a27093616e426e8e1d1c3e22dc45c861d111e095c2214041835a3cbc0728f27095612f422d802f1e56069479481732912005c327826300820bb40f9841d1e4619dc144874b0d820f42020c2631e4e3ca41f88f2f02e6193c47982f10a7e12ac9ac8f31155a16e40208c7d0306053c2ab855519d609fc0c781d90c8219dc70c874b0bb60d3c4cf88b880833cc45568f210b723ca40b9853f013e298c569828508161ca4268851f0a72135c27f818b25423c8c01a80410aae03649088f2528a219041eb41ad81ca54a4178809f002e12ac32793591e4e36eca4482e30d263cc4791818d035a0e6c3bb8b59073a0e648ba80a7036603c40e28585279613e42e180e9125107164608b5883671ddc255864f0fda14cc4aa85c30d4e02d46618cc103822f3a0d6cf310956193c1738f3721e219dc1fc86bf0b7606ae1c98e1c83530b6c87e41a598e609f42f941a3813e12b4124419d82c2059c5458f22832304943bb945e82f3137c795416b82e225cc7ca41378006324c0b5872f1fca05ac0018c9302f2094425d938f298225dc3f0879f026e027c0648017096e118c7fb8fcb0d6a4a5c7ca806123c23ea432086e509fe031c9f188f91fb105e6001938f19263f2c09b8003192605ac3978fe508c6027c0648017096e4a5c7658ff71f2a1ad403091e11f52190410093e31fb105ae0018c931f76000c649938f026e05ac27e8fcb00064e3c37488ed1312423a0b5c231046a414209bc0032982324c79641358a8e12a4544927709964a62092c385002e12a42a3824902f20e5a08dc7730679044637d8784820f2f7c0838be30fa61f645f285a717b9041e5f387cd17c5041630886a48047008c3e887c51afd026e04d8eb121e103a679181631e41039e19b80670acd038e0bd837481bf027c19e8199217a085c352879d01ad031e01681d115860cf2051cc730d3643c200bc01709fa028ca44832d064212a426180c7049e3ae43708611153e116c7618ec91d2a00ec9b6823500b2514c76b8edf0c9e553c2ea879d053e1b4a063c2b1018e0f5409a40a393fe005a04dd36305e1005e00194c105ea026c001832d0642026406f82b109561b8417b8e95049e028c0178ec3240a3b5c32794892a520bc4308954f0d4e02c401980e30fb607d400b40e38dc21b3c9b1930f03fa17d200bc6e10d9e22ac3f680170be9028e74a8235065a0c84158824f0dba0cac3d5829f0826028c77240df9d72026c11f83d5026a031ca94409b813608fc4db409b9dbe0cb4158832b054e1b5c04d82b106561b743d7832d0642385412780e301ce037c15c8de30d0a3772073cd611abe1a146b340e39da2026c70a86e3065e1b5c0eb851f06561b743d7832d06420ac412786b505f608d474a409b85620cac36e87af065a0cbc09b809b055a06ac36b80e30d6a16e41808ce11a021a3468340e385620cac19682ad01361b5c35a80df9ce639ec3468dde81970f9c03140c9896e0eba059d3ad06f60f8406140ad8d6602966bc8d750f6635da051c6bf07e5028611a87bb1a2a0b0469b4099813e000a028c45f000d008e6a187b71a8100162318004803f16e45ef4013923242da005c05900760fc4401807a800f01642ea4003800e0394a37801f0026039c00180ad0d62002c00380e508ea522407480a308ba02cc8b885cf051a4f4486c400b800e039423a801301ce5224074849d0046002c00180ad0146026400f8aa50192014401487f301661504aa580a481335224074801301ce000c37880ac800f5224074801301ce0264059804b251e001a04cd48901d2004c0738003240202b201ece5d01323942009d343002611c40594013802627f40724013aa7a03a4231803b0046002c00180ad0146028406f85d7216e4d0c4458883111a16cc4049151003e191c334892501c602943ce8993002650bc131826f020e101c08287e913a2049453884910a7e032c0e981f32a0a001a009c003015a008c005874b0eb21fa420381068007028c08880a101be000c00980e48007000c01e80e70956028c088920901be02849be8279104a0494011800b02ce150c92180b30c9e00ec23188470b7a52240f980e2800700f407384ab0146044490480df01424df413c8825024a008c00581670a86490c059874b0c9e02942dc8a27116e431ca139261020e000c30c869b108e436c23180e4822300f408d80e6819705ac17f403fa3aa077433b403d807a5224074403d81461cbc059803d01ca118c01d80230016106434080a101be10fc24e860100b221a413d8891000e2214024840d085a173c26b803f04f253ac33c867f0c8607bc97185410aba049405294e7246239b437d8e74807f))))) (q (q (q (ReplayFast.packedGroup 6 0x3a32042c7570f2901d603a8c1117c61894606407580ea2f8430e8be480eb188431b8c0e80df000c2ab809e80bb0ea4486405785022334612404d964a2c8c1618b1c80974b9400140478e162e5a01ec0990006154c14c819b096e015c16b92e511c20b7432a93bd01c604d201acff91f8a2394806402f8006026409e8651096e0ebc2a38a89002e0642014c00329820002012c97722320c32008c78701de0dc40de81bf17a5003e24384910a05002620b88548003000c0008f31007a3cdc01a800f1e5e0094790923d1e461d0c41885b300123ccc0c58f2704d249fc795802f0051003e0128f2100123ccc0c58f2704d20004798800f0a8216e403780471e6a128414880111306215479582c708e245ec02680a6808f003c01781791cc500f60128f2100123ccc323818b1e4e09a40008f31007a3cbc3a891c911b644040b88ac8807b0094007803d02c226fc074403d806a0094790818b1e4e0004798803d1e461d0c0c690c7106a4fc201ec00f0a9a05ec2bf4035807a00d4791818b001200947908f330c8e3c9c13484ad001e0eac5b087391b3e3cac258941911ba116c9a18f2d0cb253fa01ecf290316002414180251e663c9c13480011e623cbc0c385b90e6500d6794818b00120a0c0128f211e663c9c13480011e6212b40a0854501a20da40b4814b1062213c3198f350eca05fc6224025804a00f4797402580123ccc0258f2b0832191c0c58f2704d20004798800f2a223c8c0128f350d621284148897912d24c02012d5111e460024799804b1e5600d4323818b1e4e00047988e9924fe2354863939d1e5a11ac01285131c0603eca138f28807b0024799804b1e561064323818b1e4e0004798927f11aa236ca16892522023cd4796846b00ba000479880091e66062c79382691e56175c79b87fd0ea21aec023855b001e00f421480851e4a45949b2851c80bb11ac70180250a2600047988e9500123ccc0c98df11e5100d60048f3303163c9c01a8049010a3c92014cf2303163c9c0008f31001e002479a86450d6212840148831105a16cc42d88431192017423391eb08ca056c2e7804d272e17ec2f886710d221a3c3a5807505121e3c79b90ad0fce048c4c6405d83163c9c79a86b100023cc47498e97084a156c0078f2d00ba01d42389181086a3c94053824b03b602442e7881b058e180411983ed0ce20a4c6aa8493063d00a679180010e863cc2007c0a901823cac007804b1e41003e0148f3509ae003c0048f33017e000479885b90a82000c0608f2b02e215bc45f88b71192226c23880dd02ba3cb206ec4a103ae241c2fd8289138d03060148f3500123ccc0008f310942003c2a080bf0d6250e205fc18b1e4d02ae35e93d6805300a40178f2a815300a427a8f2a8053062c79380091e661aec014404780123ccc0c58f2700023cc479b88790ea2229a014c0011e6200a4797854100123ccc212841903163c9c00185d70b7239bc384895d03ae19ac796402980123ccc0c58f2709ae13e425889348003000c74c8e9500023cbc09e8029003a19544f9806f01ca02a40008f2f156e1d2c93b816103163c9c0148269000604f4321866d11b6237c43a885d008e3ca41f883d122a60e7ca2c8f22808f0004797818b1e4e000c05485f70962324c46e8f2c8053062c7938f35052202a413480290d62000c0008f2f027a190c74a8e99008e50940248f2327c63ca40be81e3061e29442e285cb040e1d2c11380dd0cd9011e27e8f21000602a40c58f271e6a3cac64980ab1e5900a6072818b1e4e02a47928acd1e6900060018c931e5a02fc79a849d00de011c20d818b1e4e02a430080011e5611c421a917b0b9e206c02680c11e4a029c12582731aaa157427d4001893a1e9c0008028817f02a40c58f27029e02fc79b806f0b7a049205fc00319263cb40c58f2701521e7401793431e56116c3238269230a442455f800111aa0a2444788f50d4a141c2fd844880df062c79386bb0151011e26b814f0152062c79380471e6e1d44453929e808f000c0238f352686148405f92eb016a23d2023c4fd1e56000c6498f2d015212740378f2309d21e3c023406f89ae02a40c58f270006324c796849d0c8a106c0a7854325c6120c46888e30e9601bc27e8f2b0006324c79680a90fc61c842eb845d230d04960c2887c8183062c053824b1abd02fe054954b1e56000c6498f2d03163c9c74a8e99095202fc2eb845d24fe237455f90f511b212c41448f25110e0304541842b24ea008426b8ac2821f067c350410182be00848e340e589fa3caa06ac4a903421e842d840a980123cca04fc653034501060cd84e9161a257a004c0e503163c9c02080a901aa1ad41488649013e003c39781371e56106c24e8601051a11740808af125a2238c79480090a7e150c425888504c23c8c8fc836729b63c8206ac18b00823cd2054c18b00823cd4054872f1e5502a60c58f270c92027c00784191e621504250881711920a3406a409f833a3c9c02081a501ca04941fc83791d4a3a9c7b8809f0f0602a4049810e824b06940728147000612b479b80411e6a3a6404c81251e621d042dd87911c4619846e24147800612b40d28e951d320264793804101ca098c1338f29028e3c8479b8f351d32026409293791e6201d479140e581ca3c920d2c0e51e4a3a543bb840110ee1ddc200818f8006) (ReplayFast.packedGroup 6 0x76c03981eb00da0274441820c813b02740e6854303d6089c0ef8169002e508c0bd80a70c8e24940be91e10f3a03e432a873d14e21c943f1409da7c2029a036c06102d201640c3845f0076009403d8227055604a40f3817900f2076c12a806d081a2224880915f039a05dc9f0809c80db076c0c385cf0bbe064418793e1270e061426b88bc80c3061c0f3817900f2018410681eb026a095c0ed888b1106222442790c7220237c40be823f00da0732030c079026a095c0b48187004a0aac094805908be00ec03d81db03ce05e40ef8073002e01842e7840d110622244479101011e05f424d85b92542529c6f5844509ae09542838539014e1c9489586210bc605ec652873504b5023e0ef801723c2032432080a680c301e409a816900b2061c22f803b004a01ec11382ab0252076c0f3817903be01cc0ad8017049205f48f0812700c2029c0e68183011e150c076923103de03e40bd4249830e117c01d849b049222dc45d888f110e2762124c541144e1d2c97d81ef02f500960b48059030e01e40ed81e702f200ec40087ff15522214447840d237e173c26b802502fa126c2dc824904ae04d46f88a2703d61d2c97d912b02f509260be85410b9e061c12481eb049617740c8424b830e10644ac827d26ca05844ba81cc84930a740c3402583ce05e40b48079004a09243ff888f047e061c01d8801110a46fc26b840d0b9e016489591e502f606444f28958804b01e40ed816903ce05e43ff888f047e061c01d8801110a46fc26b805903be01cc0ad818301da092489591e502f606443ce864f01f2088401242498492200211fc15b00c101e60b481e7030e00ec039815b084a005c22f80590496200441b889100f201ec094822702f2077ca8884f904c205f42a3813d0bee08fc8f08127156e09cc283939f02f640ac15680a7011f023ca2142738b56288429c4261aa22073402c818700e6005c0c680a7225637a40bd825702ca1a2412a9427050a20b4443820c8497079c0bc824b02fa005c11f8248849754440e6882b04920d1ca13825684932214106818683cf079c124816903b601640c3845f25ea05f44008885030e00bc106424982d2079c02c818708be076c97a928f100205ec41588850e86083414181cc83cf551c0c3c0e503cd00be124802e81f307f40ad88f103e61e740e280f92a9d06160ed81670399053e4509176828b1ad40a740f7830e060c024842281cf056c0738185054e092c1398339064a051407b82608047008c37a42ad8b8a0f4a0c5c47d1f8505ae7c68f9525523e7201ac035025e3e7a02bc18b00ad011e0c58046804b062c012409981321d52001c16b00050aa604c8700810f062c04340df81be000a065c0990195046e08d8002854f062c2b3800283af075c00141a38346000a087c10f000506ce0d98002816702cc00140d981b2000a06ac0d5000501060208002827b04f400141a9813206a2064c0990192000a030c0610005019604c806481db062c07642a5a9be000a04ec18b013908360c5820c823b062c08e42a381322702150c09905cd0a7e0c589c484170264105429b8566000a14cc09913090a5e04c8740852b062c239429383161d22123c24700050a3e9fc8002851b11440014287a7e6000a07cc0f900050a161ce800285071a4c001428183160e5213fc09906a1018e04c806283d307a400140838316020a13dc18b121d02360c5808c84f3062c1674275831615da139c18b21ad007600e800283ff062c0ff427181320d02137c18b119906660cc800284d7062c87042678132189a130c099062103c60c580f0814f062c053425f83160a9212ec099060d096e178800284af062c7e3425583163f52129c18b20e9093e6dd8002849b550c001424baa02000a124c09905c50916a6e80028487026429142419c0e000a11fcae1000508ee93d8002846f139c0014195832a000a119d3bd0005049e0938002846342b4001422ba38e000a114c09905b9088e0c5928c842f062c41c421181320b6a102c09905a107f6479800283f7443400141f9a162000a061c0c3000502c6058800280d301a4001406780ce000a0fbc4b9000507ae0c58fd083cf062c7e441df83163aea0edc18b1f9903ce04c80f283a7062c15341cd83163e8a0e3c2a3000507161508002817302e400141ad8316102a0d5c18b082106960c584128343062c141419f831609fa0cec18b050d066e0c5824e818b0314001405f80be000a0c9c18b049506460c58fb48067026401940bd817a000a0c2ca83000505fe0cd8002815f02bc00140b5816a000a05bc0b7000505f60c58fce82f7062c7e9417983163e3a0b4c18b1f95057e25b800282bb12cc001415b895a000a035c06b0005053e11a863f10d1052e80683891ff1051e2ec82731a2d0516001818b040e497c0e8856681cf000c0c580e680e30264001807123de123a09ac18b0dee3f32092c5b91fb503061ec83dd01821412091c18b0289026e001818b0135041636c86572a9d0406878864f077a19da07dcd151a3e1f2468e40ef83163f3c80289891f7d03a61a293cd2491039600184711b75038e0c5828081bb062c11d405380060264256854700a5030632a8104806300c400140bf864e498a054c0990f5e1cfc21c409f8006154c0cd83e302023d4a048c75f0f1a02443e887c91c5902463c68e2f0fae)) (q (ReplayFast.packedGroup 6 0x3fa0a5c00b2015024e0688093005200ec05384630492175c35d88d3023b01fc7fc40938052024c0689375291209247ec83f1059103460478028812700a40478029012604bc00940938052022612486bb01a23e5203fc5fb03ad01ee0728fea806b00a40058013200500be7f294e51fd9002e005878301ca4de440f9489049e00bc014845b006a3f947d38f931fd2029c02c8743006e432403d4035801600a4127845b291200943c1881f012600ec04481d9045a04740778035025e09cc03f85cf100220fc38a411d804a08b4987819b25f502260058029005e093ca448783103e4de400b8089261e4bec0cf827d012a04747d08f8d1f7e04bc1e7818d07d606ca044c029291202240c58fba811300a4a448093001609f4044814a81df3e540e68f9c815b300c60482c317bd024e3d8800b0f06093c04993a7031e14b404840938f6200bc0ad800b0f0652240cf8297049e00a400b80930e3214b437e90c50afa174c01188770239024e3d8802f02b6002c3c19489033e0a5c0b4824f0052005c0488123104e03bc13e85e30126077c05380ad1dc503be077811d0b760e320c7c00b0f0619dc33f849104461602054c1ff05b22634061400b805e002c054818f049e078c29685a90dfa4e9a0f1c169018a02a40d580e500160244a448fef1ff200ec112900d033f193c15092fa831f0ca400b800b031e078c9da418f8652005c0c740a9802e056c00582210fc6247c054930f050a067a110c00b01ca08841278017080221dc3934221852a067c37e823c83c721dc0cf41df90ee517a005c1df005e52243bb82810016078c2dd8ff28017077c0149489004a00bc07287770ed60a040f185bb1fba3fa401d86bf014e0894005900504c6193c12d82b921e1078e0ef8029291200943bb81ab0bfd077e127845b005e00a4a4480e50eee401c7f78ff90076081c24d8059044a1ffc806888f04b6483c43341c9842a064a02fc06900be4c7c87b83550325069e2a38d4a827f029c011413183223ff207fc19120050306098825a817b191c110409790aa063407f404781820f6c147404586420cac0d2403d81ca020c01e80971ffa3b6c00b804704de098c02280a708c602f4a448ff5252e073402c805104f6402414e85cf061e049c26b9505263e0a1c06340bd812e039404181eb007a3ff480180bd201604fc80485b70d7e150413780171db6011423180a7007610641fc811b1fea075c235860b1a8e38240a1c35b0325046e053849b040e2004403882110b6123205ec03d012e3ff4801854101ca020c13780171db6011423180a7007610640238263017a11ac7fa81cd00b2126c8049297040e014414e827b1002173c26b830f104254141018a390c86084c0fe925c817b1ec404b900301ca020c13780171db6011423180a7007a3ff40ec815b008e16e494b8d4704f60c3c6fa86ed1c960d8c0c98069066e0cc408d81d1034d025e13481df002e0394041826f032201160ad805f018a07ec1678045012e02f2068c2df03ad00f60a180e5010600a401d801303d600f480180d12012092c35a82250942201c7fa88c927b6075a0a1c029008e09bc094812f1bd209ea068c03d20063b6c00b81eb01ca020c02382ad1f5e00a401d80d120164d0c9ba846b04f63fd43a190c9040d03460728083008e09bc0c683f9120a09ec6f48129049620ec0e4403d9db6005c0f580e50106011c137813d05c2029c23182e3007a090c32a8faf2016078c1fc827b025e058c068824b131e201426b8ab1156e070c3c0814285c7039404182e100764024112837f1fe90b86062887a85bf17ec10642a9855202ca16ec2c103720ad467042db8326031216bc21906c6064a16acd3d0fa235da0e8c62327c2074492e42d197e62fbc1618bda83a70c9419181d283f7056c02f80c503f50b2605390b726a609b204bc0970a5600020cdc5cf0ddd01ce358829104d20b22027c073009d064e039819a812b01cc0c94001812a000204bc09700010b3e23a8000827304e4000404380860002062c0c500010116022800080bf017c00041b3836654a206cc1f701b1062e08e818a8573121c281414b8296023a005c45f00150a860fb82a0856707dc4ef42b18cea2092156c1f707e901c638e8070818f0bd4063422f802e517a044c017011105f64ad817c81830cc40604147845e051a002c005011d056617981588557195c2df42a783ee553a14cc1f705310a768f6808e8027004c047428382c62c62082c1f7020909ce00b839a84c309940c342579392023a125d177011d09269b6808e844b029c23e4221a592023a106c0a711f5081e05390e683df19cc156409f813e27a2087c15f021d079e0fb850483b707dc11041cd8712023a0aec15d20d50646902808e82f701a4112417983ee1a9a0b4c15b0985025602f8094812f017c04b406582be019209ac15f151103b60bf9322814f08d404740a380d6057422c409d803637ba047d489004901e6103830f034101b6296853316510186248921d246100960f38187007605a40bc845f00b20094155807b02520184036807904aa089c0f3817902d201cc0c38425014e080413e808f02fa028c21e817a80f3089c0c3803b00e61de4053820104fa4f842e7808f0cf60734206817d0c864e74441406d80c205a402c818708be00ec012807b055604a40f3817900f2) (q (ReplayFast.packedGroup 6 0x1a5c52f8521021601d406a40b782f224e433b925f007a038c05b40d58302083a05ec7b102b60f74063826b0d3e08a4068802b0052011c3d880bd276a088c03a820e817b1ec40d5802b01a200a4023803d00ea083c1dd80b7846a035203ac6bf014e01d40d78cc6814b01ac14c8230810f00ac04380b70f621eb4014804702d20b641188055046a029205bc0290f6202dc0b440878052023c3d8808704b616bc0238029046a1afc052408780160394014808702623f9a043c029010e039407f8fe8810f021c01e83eb0052023c0728541017a01ac07a8feb1fea106401d86bf023503d601480f510aa029c05540f58ea21af420b40bd87d600ac01487b1035600f40ad804500be030c1268289017a1af43a88009152102f601e8047017a038c7e0822d01f502f60728feb09c6215442c8aa915624f7c7cd81d10a5e3eba043c169005600a43d88087016f009416c8230810f021c35e86b72011021e01480470f621eb405380a4805705a405a802b03f501967f5845f1fe900ae053800b0f620f6c023808700560a7c1ae835302d202dc07281a3018e1954327803d01f6088c071820f00c601941d280ed0206042488d84d2808f011c07a8169018a029c16a8d60810b0a3401580c2801f03d40074047810a1ec405e815b008d03d635f80d081ab345468d87cd1a3d021606a81690f62021416c83dd07b608c40b480c5004a08d402a8d791aee1edc6b0405582d20154062408581aa05a406280f5010a0fa41f3823100a903d600580d502d203140ad87b1001e093c14b83e907ce08ac29682310042005401285330a4e0464085804b0302040c3b440858eba021206ac169018a1ec405e815b018e04fa065c00b1ffd031e03180650f5102f61af81a48133193c13f82bf0b8643c204bc2611f71024e05380878f720e3203dc04901c501de1de81aa80030b3c000404380161b1c3688784800304e4021800080e736943df405f86520cd40d2400f801e02143e887c51d21014e3e28d3c806b35e46b087c50bc1003e0428e310f6e38ba005c029011e01cc072800b007a014c007803500be01ec7f48fed09421e44148849711d6217454840738d7e00d202fd489006a002c01483f9007a003c02f80bd0315017e005800f1fea3fdc02f93d500e5017e0058053001e00d47fa8ff71fe60a4416940558d7e0092029c00f006a1ec42a3815f00520394a4480530346093c290852725ee2adc10881ef00321c5ca9287a906620c8c40c801d832622aa00cc3bf0355003e01a87b10052002c01e8055291200940078019055e00742d389b300bd007600b800b007a00d41578719055a1ec408c824f0a5a5224082857d09220a9c0ba86cb275a174c1e54019801e015400b81f7006a1ec438d82ad2176006400e8063008e1ed4048401d827a151c00e8655045d006638d800f005252240128055002e03940fb82110f0201dc09e8655205607bc49089f324160efc1e28019005a082404a805e80ef07dc108800f0052522401280350f62018c07a83310646064c02fc00b007a00d40148023846a0482007d48900aa005c0fb80350f6200a400580e300461c6c00783c70786248432a813d05665084065809900c618240fc83230326497a007d489049e07dc01a87b10052017c048852d02322adc2be80cb0132152c007886703f20b5c92f405f83ee00d43d883bb008e29440314023805205a412780550016039401a87b100ee4da440f805f04a6282c05380230776048c4138c38804700d401487170126008a02fc077006a1ec4014805f04461c5c043809386c60b5c0e486a480bf00a402a881f26d2017ca448025049e002c01a87b10b021614433852d0bf60dac04986bd0419021e01a813f005101de02a805f0016093c00b80350f620f1c04387170e3214cc49682ad017e004202fc017027a151c09a801d034e144432a876f045d015600581a1006a1ec40d5803d01ca01546d08da30fa61f343e095091b4e28846d44055806a00a40058217032209e201ac035028e076402f818d012e031c072815b030e00a40538ec11d8a3e4c7f48037025e01547d3923d07563f5c1f8826d02de215c42c89491562081c0e18fe50312075c34c823080ab04bc01b83cf0e8620a41f683f707e220b44a4881d00ee0a0c37c8054818f039401a8fee812f063402f80e5006a3fbc9ba951101ca061c01480a71fae3fa47d383f104da059404b405f81ca00d40a3814b1fde039409e8547135e07bca5784f90bee04d4087800b01aa031c0d0805f0409052e07280351fde151c09a9489027a005c0728029043a1cf4017414782c6151c09a9489001600a401a80e5012a052c0a38197002e3fbc121802e82c7002c014803501ca183c04a814b028e061c11a8163031a3fbc7dc94ed1fd248f40f28fa6831b039401a800b1fd5051e20a8187033a3f7c0a3905682c7039401a8fef01ca4dd47c9414b801603941be8535033a052c7f586bb030d052e0c38029046a025468d407b801601ea049cf9b02c63eba01ad4890126002c0a5900b001600d47fa818b801600a401d8225201100d6005802908c6005c0ad803b1f363b6c7fa812f0486081c01a88010ffe126c415888f26561d0c2838faf296215341d5821d2055052e01480930016005c01d951102964dd47ef8edb1f5e3fd41128207201220044158243284e) (ReplayFast.packedGroup 6 0x1c6c4f48f53009601d487b815304e10056001827d001e1dfc3b687b104b6193c878801726b6054c06c4003801e00a40018015004200641e38095014e30fc61c87c31855006600a802700aa0062010c027002a006432782bf001e03944f081008033003c00180d10052025411a803f00320f1c1fc8c2a8033003c0018029012a034411a803f007a048200ac00301a200a400787b1002a038c04a823500ae006401140158016009c00180d1002a05a43d8800f274602d40e382ed038a1c6c00b8029012a029c0108019078e0604050925d020e0fe40db8cc0804330cc61c87d90fa630ac0788c3a802b0054001801701ca009c01481f7001e1ec401a825b010a00840338069008e4c74191802b078e014a023c00b0c9e05e43bf825b01ca013c38d801705da153c04585a103ba170c9838101012a011a02ec00b076608cc0c04035800600a40078095046a00d401fc3bf00ad0056068800b001e1ec400a89eb002e02f439687370f0a1c1c01f80030052025401a403f801e1ec41df83dd04d6042201ac769078e00f4016c08d012623fa00ac003002e0394013802903ee003c3d8825b0c9e05e4042806b004200540338069004a00b44f089e2805b37bc015c71b067a244c1ee8768800705a4013802903ee003c3d88161000601dc1d8802b04b600d40168085011e008400a80af012a055c023402d8016009c00780030056039412d805d099a193c01f877f26b6005c3b686e5006a19d40b087b127461a7c09385cd047600b404e4035806a00a202ec0270056000c00786750efe0ec41e18169002e00a402e8099006b025404780a70d7e00d204cc00b04b605840fb800f0f6202149d1869f05da022c08194710b9901760058161004200540578157115100ae0718003805600f4005802b02c205a40728027005207dc00787b104b643c4327877f26b6173c12f8097011e059c02e8003010a05e401080af0b8605641328fa08007003c01481690f6202d49d180a50006018e053805080bb009c02ac0e5001e1dfc00b809900a500ae01387b100560174031807300aa43c4327948907de0afa02ac00b00aa009a031c00b00ba0394013800f0f621cdc3c2806300a5024e161836e811b346c68482bb1a1d018e12d80290b4a0294012809500c50176005802b02c205a40138029001e1ec436487050e0e1bec3bf83c900ba01cc2fc82a5048205fc01080dd03f20714008808d004501ce0398da91ba61f546e8405d801605840fb8103013e02ca015c00b02c2009c00783b90056040c049805d0e0a04241ae8091013f008400a810c81271ec401380290c9e079c0d2835b011e018e05385fc80bb002c02ac7b103ee0a8c007402b8016003c01380e50f620ea40b080ed00a607dc01582a280a743c44f0899c8057002c3d880e5001e548c1d4816101da07d40a0812300be0ee400b802906fa1c140158195067e0d6c1ae8053014e3482029c05300aa2fc46cb80e91b650156318885f10da49240538d0c80a7029c685402b801e0ea40b080ed03ea05041dc802706fa1ec402e8021049a0244135833f0056014c5f581af1999014e0298bf1035e334a029c63110be21b49248ccf035e2fb2015ccdb035e2fd2013c169018a023c0158063014e1afc029800f00aa027c1fc8093059a21540518027109605f2051c0e508c63fb204fc6bf014e00ac0318053113e09940138fbe812734d41de8d1080ab00ac031808f046a00d42358054806b00d4007409182d2056c04940538016014c3d880e5001e548c0159489004a015411a8d6b02a216f46b0405380c6031c04f801702be003c3b6877f016e09c42a786e50b86014c03580fb0145014e00780b70cea00ac031808f046a027c02a80911af20d7c02980a0816f003c0158063013e0c9405b835906be0d9404782352912184c02a81d301aa0f1c3b48be3037a527a06ac00b046a087c1fc85bd1a46350c69c8d291a76343c34681e120c502de05b800f0efe018c063809f064a005c07a80d481f7168c0e980c281eb19e491794810a36028a06ac02b013e0c9430988aa818f1ec438c805f0e2d02de3d8800f00ee02da049c7b1012502f6005800f0f62258205bc0630e2d027e00787b1125a52240484093853e047c061409180c600ac0128055046a35d46bc87bd1ac1018e015800f0f6227a439b8f53089a027c2c1822b2a4a01ac0108015004a011c10f8b3300aa08d44a282dd1a79011e00583c3078e1da412783330205008e01e802280570254014400f8056003c1ad87b1034a01d4014400f82d203140238025001e16f41fc85fe801f003c023c169018a00ac023809080970a5c11580c6808f0b5c0eb400f801605a4062806300561ec401283f90122024c29681190a66149c00780470e56012c2c386e721760f340c080e10d7e384c602812d1c2d024e0b480c5004a0fe404986bf1c19024e0728169018a002c5068fe680c7002c03187b103060d341408c7d19061f3463f408783260cc40cc406380160104007802b02d21ec40ad80c500c601d619883230325011e1b1872b03261b2419887aa805705a4062802b008e029c03a80871af61f546bb40878f961f3c6ba4075808e34fc6a087c71a7900ae02380290126021c54f800b0f620f7413581ff024607b4068808702b600ac01481ab008e031c05280bd03f2008400a8247016e)))) (q (q (ReplayFast.packedGroup 6 0xfc02181bf1bbe0ad46df404398c20ad4628403f85820aec62081bf1b0900ce01982bb004e00dc6f081bf18c500ce01980371bf606fc637403780061bb40ec8094806b0fac006801900460004a35801702b6021a019ccb7037e39da013cdd5037e3162011c1c900010066007800d0002522401283eb28d6005c00c87eb00260f9c00d81bf037207040118027016a02e4019804c804f06fc0dc8023001a005c1f583a7004e02c4019c0f304364972016c823003d008e1f585e5016a307c1618c12802700340009489004a0fc41f58012803f0f1c0114019801e00340009489004a0fc41f5801f002700640df81b90ed2044c0a68023078e00b415e80128047002c0c18245024a3f7200fc00d0002522401283eb0066008c0e081b5003d00ce0068001291200941f58033003e06d401580ac806702d4006800129120094013802b8a66093a013c1c1037200aa007c00d00025224012800f03920fac3f483e70fda51ac006801707ee0fc400d81bf0372070401180b1016a009c015cbd705862f3a013c00301c24974298821b04ba03cc60c8c15184215942674023898a14cc0264001818a000200dc01b003f007c1618021975a02d467b401f998602d45ad401b801a005c1f581b5036202b492e8069043603cc61982c31949003e1f587e9291207ec012800f07d201d408981b90033006416182bb1a4900666ef82b71ac1003ea4481fb004a0faca35800d002e056c0cc800f056a0af41608b810026377c0578193037e0704109801598c203cc5fc400f801e056c00b83eb28d606640c4948903f61fb439287e9001a00540c9809500d20cdc10980490c4600cc06f828b01b61e6c2d286e50976068c321800d012a012401980cd0c4603940058019105a006c6f98fe71ffa09d4885401b9f5e25bc7d44019910e00647fa90b71fc900664498949040e21a48aa4015801e0fac3f687250fd251ac0068017002a47843cd81e90dca07540bd4015801e0fac3f687250fd251ac0068017002a093c11c852700c2068c0bc91f6802b0faca4481fb004a00b41ab800f02b6005ca358199002a08dc071401582b6005c1f5946b0332003406b948903f600941ab80af005a1fb4a5e80150036093c00583eb0472122c0364015801a01ec019400f82b6005c1f5946b033252240fd80250fda0b5c2e48019001e0cdc49c8613046a4bec0098015005900661f587ed0e4a1fa4a35800d002e47843cd85a50dca171c0d14015801a038c0248078801f003c1f5946b002e0cf40ad8199291207ec01287ed05ae0d5c05785c90e4a1fa400680310c4608d4009802d01c6093c03782392612270c30486e480270ad41608d26801f0fac3f68527049d00360058029001e03941f58013030e0fdc1f880a71fce3e4c7eb812f001a3faca448779049e00bc97d930f0fda193c0f9827d0a663fa404a801e801b522400581870d76196c0728f93006e04bc7f380a702563f9420d820700b2118440088070ffe235c040885b002a003403e805b0df2136c00c81d90bb2025420a8d6a8033002c7608ec51fce061c18187fb1d36073c3a786c4802b002c0c386bb0cb63b047628fe701060b1c3238e9b21b21fbc287874f0ba2034c0678116802700a4007808f014e0fc40098015025e3e44a4487791f2a03bc02885cf25f500560098463011e00ec1258801110a005494b814f085e3e447c685cf02290056005883f014e00ec7ed80151ffe0894514401580161de463992fb04c609f42e792d51f79004e0058463002a004c7fe92971f350056047812f01123e6a007c02900063e7c00480030016551c8004009800603947f740038016003c3d880030f161f940b4815b018a029c04781ab04221afc3fc87890df6002438b8e251a7a185c82f89510266096c03580848013000c3d882808007000c0078021078e00640048169018a023c1fc86bd18fd00260058003001e005401083c7003207ac7fe83f90b7a31f2001c00b001e1ec400a80230f0a1c1400180091ffa059c0b88faf26ca3e6a004c6b9001600540018021001e1ec401187850e061c141e382630e96009c2b59365044e061400480aa804f002c0728169018a0644095402382b6084400740218016005400787b100421c1c3c287390e76068a010c00300424c7c00787b1004e00ac01189e88057002c00a803d02b6006400787b10055009e0058015007a056c00c87b1001e009c015c211022201ca013c00b002a05a4062801702b6000c010931f003202f43d8800f13d61cdc396822b0f52080c013819306c228e401583c9002205fc85d402b801601740c085530451009e101931f04260854a82829b00ba0aa41e44023851a4c32010c015001e02f407283d28033002c00a80bd0f62003c02189eb00060ee41de815b002e00640d4931f040602ec06140198016005c0ad800f077a0ee400a80bd0f62010c4f58003053e0d6c0d48202802b003c00a83b9000609f400c8309263e024200cc0150f62048c022805f0006003c1dc827d0efe1db40b486730c8200640ad80c504ce0ac405481432291006612d80c101b1005600a800304fa003c3d8815b002e008401180190e32431408c892d0562054c8a481d3017e030a00cc0190e2d008e010849115ea000a010c00304fa005400c815b001e1dfc3d882710f4a1c5a00cc169018a005c0ad800f0f62) (ReplayFast.packedGroup 6 0x19444b93fb1c22010c87d84d705f20d9c022803f031204a4013800b0f250046002849b00b216e400780a7049e116c01d85d50022081a00ac005014e5224012801f0b72003c35a801b1fee00ec24d820700a200463ff8615111e10ea007c007014e004c001804b1ac20d6c04a8075022a06b2003c005014e093c22d9489004a173c00884190076001c00f8051085e3fdc44588830d6a21bc42d88d30d1600d2003c0110b9e029c127845b29120094007800701d5003e00180130c9e52241cc879904b64d6c002802500ce003c2aa8015005a3ea40a48fd8802b00442e780628023173c00280130006093c22d9489004a005402a8021028a006c12d864f07321e640088067001e155400c8149007d004600294890042126c02c80550b72029c127845b004a025401380891ac200e41da9534800b004c001824f08b6522401280050b9e005c0108023028a004400d4017800a173c053824f08b6522400b80071fe5005e2e780a70026000c127845b2912004400f8007026d004632781f2800b004c0019489004a0014008801725f6003c3a5802f007600ac016804f007a081c0208801003a015a017c0050006004c0088017001e01bc8788263049e116ca4480210046006402280590082107497a803f05120962015c0030026001400b92fb0e960044007824f08b65224012803b252e3e547cc8f91040e01044008f8b003b21cc1e84017849e116ca44802f003e4a5c07740118026000c127845b2912026c017801f252e05aa002c01d014e05a4009800329120094002825b0c9e07f487892fb0136021413180490022008c7f9807700760164103829d100e135c42d8ac3006e01c414481788023193c0fe824f291208fc3ce841d01f2020c0ed80b5104e01e40084005803a007c0028016803b1c7419483390e32007200bd4890046401400b8ff2803f522402a802d0196005e01d8224800b004c09b8005001b073400d4005802604dc02c8003047e478406480a7049e116ca44803b0baa089414e85dd0102135c7e1800504a212ec02680170e4a1c3a002cfb104023f8404380612aa5000e004803b00d2004c0299547008e022c006801f044a1ad4018846b03ae05742fd8903005623e40018004801b022c0299547008e029c01d80690026096c32790f125f61cec1319489006201641038051053a201c2ee84d710b600ac01b8049001a0a2403d806d02f2254447e408b814e173c0289489006102260728096805f0394017400b801603da00bc01702d901c600b80708003000445c404180160102043c15b041502160ad82aa8107002c4f240818016210203ec0e5010501ee00587e48007000c1494079802e497203bc00b0c5101ce000834e80df002c220406d8016286a035c0e50a6901a6001825480cf005c320406580020e7a030c00b0305017e00083a080bb000470c405b800234f202bc00b1f55015600580e51fcd014e00580032001013e0058ffa809b005c372404b80023872023c0031f3d01160728f92808700040e5403f81ca3e9a01ec00b1fb500de00082c4806b0004165403380020b32018c0031ff100b60058ff08057000c7e2402781ca3ee2011c0e51fd100860728fe4803f000c806401b81ca3fb200cc0e51fad00560728ec6802703940f58feb29123fd403280a700a200f400180e500023fac01d900b00b2029c1038225100e1ffc804885b111e0b341628615087611241448602801f09f4639400d84fa0c3c02480170412080498f8959147243c4109836105b6039a000d4890016000c006800f05020054009800101ca3fbc800900b1ff200ec22f827d040e20044048885081a50442e7817713ca3ecc13b900c802b0034007800300023f1400180e51fde1c4c12a40138006003400782550002039435d8fef04920474106400f801a000407083eb29120094007813b0e521fb400a82bb0032004c1aa801b0382378401b8dd480372fec01b8bf6803300340009489004a005416182c107d6003c39487ed02760fc4a3580e10032006c0df81b90042007c5e3802d05a1007e1aa8037003d00865ec80b5164d007e5e880b51641006e00c800d02760c8c00080e10036302c1aa803717fd0066191800d000203840e081b500360d5400c80b519f200dc6724019975e00dc5c44015801a003c09d8015003207040da80208033302459281b9016a2f5a00ac3eb001e1ca43f6800d02760004a44802501c2004c02183550382300401b8c10801f002c0068001291200941f5946b002e056c00780190046007c3f582d700ea064c04a8069066e084c31180310b0e009c00a82b5005600cc0e081bb1b7e1d346524033806630240df8bcc8067002c0798183078e2fca00acddf037e070400a402783b20fb41f883f701c20b0415d8033037e070401a8027007e03cc5f44027857607641f683f107ee03840f8804505d6009c0798bf6808b000c42f89110d6a1e5a01acc6701e62ff2019c0031bc636146ee81f10d0a100c6ea401f801a0064011800f0002522401283f101c21f6c01a8033008a0b0415d801f1bc2361401b81f11ba9007e006800101c2070400f8d8917d200dc07e8d80808b0034070800100660fc402181c1003e011415a8de717f200dc07e8dd6808b03846e68bf3006e03f46c8401f829a007a021ce771bbe00dc15a8dfb03e236fa019c03303e2)) (q (ReplayFast.packedGroup 3 0x402a803b000600b405386bb0bae118c03f88d28007015402c82570003004ca448025014e001400380150c9e43c4131800100aa00b401d849b040e201c3ff885b111e00dc21d82890bf605e2000c0130006001c00a92fb0ef21d2c878826304b614fc002824f08b652242dc800f00423f6401d929702e6364c03980011f2a489426b82f902521774084800b1f75003e00980050b0e001c00a864f25f616e40078017049e116c02c849b0022111a00bc5fb0c2a0afc0fa805c8023004c0018007002a4bec3bc8011003205cc02c80050b721d2c8788263049e116ca4480251122225444c8aa910e62ac4404857500be) (q (ReplayFast.packedGroup 2 0x249433680230e96232a005c003000e029ca44802500021aec005865b00fa003c3238021080a064c0e4821900661a94429879d124a008a007cd611a36016c1de83bb1aee15a461c400b8002196c003806b0032522401280052912009400086bb0006055442a400783220002002c001014e1aec0194003811e) (ReplayFast.packedGroup 1 0x1480032912000400482490061000ea44800700420034a4480250002001c32d807d0c8e002c0029489004a000400386bb0042000c42a885311ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33315 : (runProg 6 (evenMask 217) (s33315,get4 s33315 0) p33315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h38 h52 h70 h80 h85 h102 h104 h108 h112 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R (R Z7026 u6 6) u70 70),(R u1 Z3 1)⟩,⟨Z930,Z4382,Z930,Z930⟩,⟨Z1641,(R Z4987 u120 120),Z1641,Z1641⟩,⟨(R u52 Z2600 52),(R Z5656 u112 112),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3620,Z7691,(R Z167 u8 8)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4554,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1885 37),Z5145,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,(R Z5852 u112 112),Z2806,Z2806⟩⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,⟨Z1328,Z4704,Z1328,Z1328⟩,⟨Z2161,(R Z5303 u120 120),Z2161,Z2161⟩,⟨(R u121 Z2976 121),Z6472,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4156,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1502,(R (R Z4822 u8 8) u120 120),Z1502,Z1502⟩,⟨(R (R Z2379 u102 102) u112 112),Z5418,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3203,(R (R Z6895 u6 6) u70 70),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3425,Z7139,(R u65 Z25 65)⟩,⟨(R u91 Z980 91),(R Z4442 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5071,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2654 52),(R Z5736 u112 112),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3666,Z7784,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1193,Z4600,Z1193,Z1193⟩,⟨(R u37 Z1972 37),Z5171,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2852,Z5986,Z2852,Z2852⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4022 u8 8) u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),(R Z4738 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2251 108),Z5326,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3052,(R (R Z6714 u6 6) u70 70),Z3052,Z3052⟩⟩,⟨⟨Z770,Z4222,Z770,Z770⟩,⟨Z1526,(R (R Z4869 u8 8) u112 112),Z1526,Z1526⟩,⟨Z2420,(R Z5457 u112 112),Z2420,Z2420⟩,⟨Z3247,(R (R Z6918 u6 6) u70 70),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,Z7284,(R u1 Z45 1)⟩,⟨Z1027,Z4474,Z1027,Z1027⟩,⟨Z1773,Z5088,Z1773,Z1773⟩,⟨(R u52 Z2672 52),(R Z5764 u120 120),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z350,Z3749,Z350,Z350⟩,⟨Z1216,(R Z4636 u120 120),Z1216,Z1216⟩,⟨(R (R u104 (R Z2060 u102 102) 104) u120 120),Z5197,(R (R u104 (R Z2060 u102 102) 104) u120 120),(R (R u104 (R Z2060 u102 102) 104) u120 120)⟩,⟨(R u57 Z2915 57),(R (R Z6061 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z618,Z4082,Z618,Z618⟩,⟨(R u27 Z1395 27),(R Z4770 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2278 37),Z5371,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3143 121),Z6750,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z796 16),Z4272,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1543,(R (R Z4898 u8 8) u120 120),Z1543,Z1543⟩,⟨(R u57 Z2493 57),(R Z5491 u112 112),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3272,(R (R Z6956 u6 6) u70 70),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,Z7528,(R u65 Z116 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4520,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u52 Z1828 52),(R Z5111 u120 120),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2764,(R Z5796 u112 112),Z2764,Z2764⟩⟩,⟨⟨Z459,Z3818,Z459,Z459⟩,⟨Z1244,(R Z4670 u112 112),Z1244,Z1244⟩,⟨Z2136,(R Z5231 u120 120),Z2136,Z2136⟩,⟨(R u121 Z2943 121),(R (R Z6095 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z671,Z4118,Z671,Z671⟩,⟨(R u91 Z1428 91),(R (R Z4795 u8 8) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2335,(R (R Z5399 u112 112) u120 120),Z2335,Z2335⟩,⟨Z3183,Z6843,Z3183,Z3183⟩⟩,⟨⟨Z901,Z4324,Z901,Z901⟩,⟨(R u91 Z1591 91),Z4947,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2573,(R Z5569 u112 112),Z2573,Z2573⟩,⟨Z3303,(R (R Z6990 u6 6) u70 70),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3359,(R (R Z7034 u6 6) u70 70),(R u1 Z10 1)⟩,⟨Z934,Z4404,Z934,Z934⟩,⟨Z1650,(R (R Z5038 u112 112) u120 120),Z1650,Z1650⟩,⟨Z2633,(R Z5710 u112 112),Z2633,Z2633⟩⟩,⟨⟨Z178,Z3637,Z7735,Z178⟩,⟨Z1148,Z4570,Z1148,Z1148⟩,⟨(R u101 Z1896 101),Z5151,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2815,(R Z5863 u120 120),Z2815,Z2815⟩⟩,⟨⟨Z508,Z3875,Z508,Z508⟩,⟨Z1344,(R Z4714 u120 120),Z1344,Z1344⟩,⟨Z2181,Z5313,Z2181,Z2181⟩,⟨(R u121 Z2980 121),Z6534,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z724,Z4168,Z724,Z724⟩,⟨Z1506,(R (R Z4831 u8 8) u112 112),Z1506,Z1506⟩,⟨Z2383,Z5428,Z2383,Z2383⟩,⟨Z3207,(R (R Z6900 u6 6) u70 70),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3441,Z7205,(R u65 Z29 65)⟩,⟨(R u52 Z999 52),Z4448,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1727,Z5076,Z1727,Z1727⟩,⟨(R u52 Z2658 52),(R Z5743 u120 120),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3708,Z7841,(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1197 u85 85),Z4610,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5176 u112 112),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z2856 u120 120),(R (R Z6030 u6 6) u70 70),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z565,(R (R Z4034 u8 8) u120 120),Z565,Z565⟩,⟨(R u91 Z1382 91),(R Z4752 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2258 108),Z5341,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u108 Z3097 108),(R (R Z6720 u6 6) u70 70),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z774 u80 80),Z4230,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1530,(R Z4882 u8 8),Z1530,Z1530⟩,⟨Z2427,Z5463,Z2427,Z2427⟩,⟨Z3259,(R (R Z6923 u6 6) u70 70),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,Z7352,(R u65 Z69 65)⟩,⟨(R Z1037 u116 116),(R Z4488 u112 112),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1789,Z5092,Z1789,Z1789⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z5770 u112 112) u120 120),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u104 Z398 104),Z3756,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1225 u8 8),Z4646,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u57 Z2067 57),Z5205,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R (R Z6066 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4094 u112 112),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1399 27),(R Z4778 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),Z5376,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3155,Z6759,Z3155,Z3155⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4290,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1547,Z4910,Z1547,Z1547⟩,⟨(R u121 Z2529 121),Z5497,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3276,(R (R Z6972 u6 6) u70 70),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,Z7633,(R u65 Z126 65)⟩,⟨(R u21 Z1099 21),(R Z4528 u112 112),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1848,Z5115,Z1848,Z1848⟩,⟨(R Z2774 u38 38),(R Z5807 u120 120),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z478,Z3824,Z478,Z478⟩,⟨(R Z1253 u120 120),(R Z4678 u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2141 u44 44),Z5259,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2947 57),Z6106,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z677,Z4126,Z677,Z677⟩,⟨(R u21 Z1455 21),(R Z4799 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2345,Z5403,Z2345,Z2345⟩,⟨Z3188,Z6850,Z3188,Z3188⟩⟩,⟨⟨Z909,(R Z4342 u112 112),Z909,Z909⟩,⟨(R u91 Z1598 91),Z4952,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2585,Z5587,Z2585,Z2585⟩,⟨(R (R Z3314 u112 112) u120 120),(R (R Z6996 u6 6) u70 70),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3386,Z7051,(R u1 Z17 1)⟩,⟨(R u27 Z945 27),Z4416,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1656 u80 80),(R Z5051 u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2644 u116 116),(R Z5718 u112 112),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z186,Z3644,Z7740,Z186⟩,⟨(R u21 Z1152 21),Z4578,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1901 101),Z5155,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2829,(R Z5871 u120 120),Z2829,Z2829⟩⟩,⟨⟨(R u27 Z518 27),Z3880,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1351,Z4722,Z1351,Z1351⟩,⟨(R u108 Z2197 108),Z5317,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6552,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z733 16),Z4178,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1510,(R Z4847 u8 8),Z1510,Z1510⟩,⟨Z2389,(R Z5439 u120 120),Z2389,Z2389⟩,⟨Z3219,(R (R Z6906 u6 6) u70 70),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3447,Z7248,(R u65 Z33 65)⟩,⟨(R u52 Z1005 52),Z4458,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1736,Z5080,Z1736,Z1736⟩,⟨(R u52 Z2662 52),(R Z5749 u120 120),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z332,Z3716,Z332,Z332⟩,⟨Z1201,Z4618,Z1201,Z1201⟩,⟨(R u101 Z1996 101),Z5181,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2863,(R (R Z6038 u6 6) u70 70),Z2863,Z2863⟩⟩,⟨⟨(R u16 Z582 16),Z4052,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1387 91),(R Z4759 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2265 108),(R Z5359 u120 120),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3110 57),(R (R Z6726 u6 6) u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z780 16),Z4246,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1535,(R (R Z4887 u8 8) u112 112),Z1535,Z1535⟩,⟨(R Z2432 u112 112),(R Z5474 u112 112),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3264,(R (R Z6930 u6 6) u70 70),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z7503,Z88⟩,⟨(R Z1041 u116 116),(R Z4498 u120 120),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1801,(R Z5098 u120 120),Z1801,Z1801⟩,⟨(R u101 Z2732 101),(R Z5775 u120 120),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3794,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1229,(R Z4656 u112 112),Z1229,Z1229⟩,⟨(R u121 Z2102 121),Z5212,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),(R (R Z6082 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z656,Z4102,Z656,Z656⟩,⟨(R u27 Z1404 27),(R Z4783 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),Z5381,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3172,Z6795,Z3172,Z3172⟩⟩,⟨⟨(R u65 Z859 65),(R Z4298 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),Z4924,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2542 52),(R Z5505 u120 120),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3280,(R (R Z6979 u6 6) u70 70),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z139,Z3598,Z7649,Z139⟩,⟨Z1106,(R Z4538 u120 120),Z1106,Z1106⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5124,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R Z2779 u38 38),(R Z5841 u112 112),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z485,Z3835,Z485,Z485⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4686,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2147 108),Z5266,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2952 57),Z6162,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z684 16),Z4140,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1483,(R Z4805 u8 8),Z1483,Z1483⟩,⟨(R Z2353 u38 38),Z5409,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3195,Z6883,Z3195,Z3195⟩⟩,⟨⟨Z920,Z4352,Z920,Z920⟩,⟨(R u16 Z1620 16),Z4957,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2589 u116 116),Z5605,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3319,(R (R Z7003 u6 6) u70 70),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7131,(R u65 Z21 65)⟩,⟨(R u91 Z971 91),Z4428,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5064,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2650 52),(R Z5732 u112 112),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z191,Z3651,Z7761,Z191⟩,⟨Z1180,Z4592,Z1180,Z1180⟩,⟨Z1958,Z5162,Z1958,Z1958⟩,⟨Z2845,(R (R Z5956 u6 6) u70 70),Z2845,Z2845⟩⟩,⟨⟨(R u91 Z541 91),(R Z3978 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1355,Z4730,Z1355,Z1355⟩,⟨(R u108 Z2205 108),Z5322,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6564,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z764,Z4192,Z764,Z764⟩,⟨Z1514,(R Z4863 u8 8),Z1514,Z1514⟩,⟨Z2401,(R Z5447 u112 112),Z2401,Z2401⟩,⟨Z3239,(R (R Z6912 u6 6) u70 70),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3471,Z7259,(R u1 Z38 1)⟩,⟨Z1016,Z4466,Z1016,Z1016⟩,⟨(R Z1761 u102 102),(R Z5084 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2666 52),(R Z5754 u112 112),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z343,Z3743,Z343,Z343⟩,⟨Z1208,Z4628,Z1208,Z1208⟩,⟨(R u101 Z2000 101),(R Z5188 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u52 Z2870 52),(R (R Z6054 u6 6) u70 70),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u108 Z606 108),Z4062,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1391 91),(R Z4765 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u108 Z2272 108) u112 112),Z5367,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u121 Z3136 121),Z6731,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4260,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1539,(R Z4891 u8 8),Z1539,Z1539⟩,⟨(R u16 Z2439 16),Z5482,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3268,(R (R Z6949 u6 6) u70 70),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3548,Z7513,(R u1 Z92 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4512,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1817,Z5102,Z1817,Z1817⟩,⟨(R Z2748 u85 85),Z5782,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u65 Z437 65),Z3813,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1235,(R Z4662 u112 112),Z1235,Z1235⟩,⟨Z2122,Z5216,Z2122,Z2122⟩,⟨(R u121 Z2939 121),(R (R Z6091 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z666,Z4110,Z666,Z666⟩,⟨(R u91 Z1424 91),(R Z4788 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,Z5388,Z2325,Z2325⟩,⟨Z3178,Z6823,Z3178,Z3178⟩⟩,⟨⟨Z883,Z4306,Z883,Z883⟩,⟨(R u91 Z1584 91),Z4934,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2554 52),(R Z5535 u112 112),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3284,(R (R Z6983 u6 6) u70 70),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3613,Z7675,(R Z163 u8 8)⟩,⟨Z1134,Z4546,Z1134,Z1134⟩,⟨(R u37 Z1879 37),Z5135,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z5848 u112 112) u120 120),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z495,Z3860,Z495,Z495⟩,⟨Z1307,(R Z4694 u120 120),Z1307,Z1307⟩,⟨(R u108 Z2156 108),(R Z5295 u112 112),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2956 57),Z6276,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z704,Z4148,Z704,Z704⟩,⟨(R Z1498 u85 85),(R Z4811 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2365,(R Z5414 u120 120),Z2365,Z2365⟩,⟨Z3199,(R (R Z6889 u6 6) u70 70),Z3199,Z3199⟩⟩,⟨⟨Z925,Z4360,Z925,Z925⟩,⟨(R u16 Z1626 16),(R Z4975 u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2593 u116 116),(R Z5613 u120 120),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3337,(R (R Z7008 u6 6) u70 70),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R (R Z7028 u6 6) u70 70),(R u1 Z5 1)⟩,⟨Z931,Z4388,Z931,Z931⟩,⟨Z1643,(R Z5005 u112 112),Z1643,Z1643⟩,⟨(R u52 Z2601 52),(R Z5659 u120 120),(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨Z172,Z3632,Z7695,Z172⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z4562 u112 112),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5146,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2808,(R Z5853 u120 120),Z2808,Z2808⟩⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,⟨Z1329,Z4708,Z1329,Z1329⟩,⟨Z2162,Z5304,Z2162,Z2162⟩,⟨(R u121 Z2977 121),Z6494,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z4162 u112 112),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1503,(R Z4823 u8 8),Z1503,Z1503⟩,⟨(R Z2380 u102 102),Z5420,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3204,(R (R Z6896 u6 6) u70 70),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3432,Z7161,(R u65 Z26 65)⟩,⟨(R u91 Z982 91),(R Z4443 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5072,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2655 52),(R Z5737 u112 112),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z300,Z3668,Z7785,Z300⟩,⟨Z1194,Z4604,Z1194,Z1194⟩,⟨(R u37 Z1973 37),(R Z5172 u112 112),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2853 u120 120),Z5990,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4024 u8 8) u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),(R Z4740 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2252 108),Z5329,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3075 u44 44),(R (R Z6715 u6 6) u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z771 u80 80),Z4224,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1527,(R Z4874 u8 8),Z1527,Z1527⟩,⟨Z2421,(R Z5460 u120 120),Z2421,Z2421⟩,⟨Z3251,(R (R Z6920 u6 6) u70 70),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,Z7285,(R u65 Z63 65)⟩,⟨Z1029,Z4480,Z1029,Z1029⟩,⟨Z1786,Z5089,Z1786,Z1786⟩,⟨Z2700,Z5767,Z2700,Z2700⟩⟩,⟨⟨Z352,Z3750,Z352,Z352⟩,⟨Z1219,Z4638,Z1219,Z1219⟩,⟨(R (R (R u104 (R Z2061 u102 102) 104) u112 112) u120 120),(R Z5201 u112 112),(R (R (R u104 (R Z2061 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2061 u102 102) 104) u112 112) u120 120)⟩,⟨(R u57 Z2924 57),(R (R Z6062 u6 6) u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z621,Z4086,Z621,Z621⟩,⟨(R u27 Z1396 27),(R Z4773 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2285 37),Z5372,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3144 121),Z6754,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4284,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1544,(R Z4902 u8 8),Z1544,Z1544⟩,⟨(R u121 Z2516 121),(R Z5492 u112 112),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3273,(R (R Z6957 u6 6) u70 70),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,Z7555,(R u65 Z117 65)⟩,⟨Z1095,Z4522,Z1095,Z1095⟩,⟨(R u52 Z1834 52),Z5112,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2766,(R (R Z5798 u112 112) u120 120),Z2766,Z2766⟩⟩,⟨⟨Z471,Z3820,Z471,Z471⟩,⟨(R Z1249 u120 120),(R Z4672 u112 112),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2137,Z5236,Z2137,Z2137⟩,⟨(R u121 Z2944 121),(R (R Z6096 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4120,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1429 91),(R Z4796 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2339,(R Z5400 u112 112),Z2339,Z2339⟩,⟨Z3184,Z6845,Z3184,Z3184⟩⟩,⟨⟨Z905,Z4326,Z905,Z905⟩,⟨(R u91 Z1592 91),(R Z4948 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2574,(R Z5571 u112 112),Z2574,Z2574⟩,⟨(R (R Z3311 u112 112) u120 120),(R (R Z6991 u6 6) u70 70),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3382,(R (R Z7035 u6 6) u70 70),(R u1 Z11 1)⟩,⟨Z935,(R Z4406 u120 120),Z935,Z935⟩,⟨(R Z1653 u80 80),(R Z5039 u112 112),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2639,Z5712,Z2639,Z2639⟩⟩,⟨⟨Z182,Z3639,Z7736,Z182⟩,⟨(R u21 Z1149 21),(R Z4574 u120 120),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1897 101),Z5152,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2819,(R Z5865 u120 120),Z2819,Z2819⟩⟩,⟨⟨Z509,Z3876,Z509,Z509⟩,⟨Z1345,(R Z4716 u120 120),Z1345,Z1345⟩,⟨Z2188,Z5314,Z2188,Z2188⟩,⟨(R u121 Z2981 121),Z6536,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4172,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1507,(R Z4840 u8 8),Z1507,Z1507⟩,⟨Z2385,Z5431,Z2385,Z2385⟩,⟨Z3208,(R (R Z6901 u6 6) u70 70),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3443,Z7209,(R u65 Z30 65)⟩,⟨Z1000,Z4452,Z1000,Z1000⟩,⟨(R Z1733 u38 38),Z5077,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2659 52),Z5744,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3710,Z7846,(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1198 u85 85),Z4612,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5177 u112 112),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2857 u120 120),(R (R Z6032 u6 6) u70 70),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4036 u8 8) u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1383 91),(R Z4753 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2259 108),Z5342,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3100 u116 116),(R (R Z6721 u6 6) u70 70),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z775 u80 80),Z4234,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1531,(R (R Z4883 u8 8) u112 112),Z1531,Z1531⟩,⟨(R Z2429 u112 112),Z5468,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3260,(R (R Z6926 u6 6) u70 70),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,Z7365,(R u65 Z70 65)⟩,⟨(R Z1038 u116 116),Z4490,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1796,Z5093,Z1796,Z1796⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z5771 u112 112),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3757,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1226 u8 8),Z4648,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u121 Z2093 121),Z5208,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),(R (R Z6068 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4096 u112 112),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1400 27),(R (R Z4780 u8 8) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),Z5377,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3158,Z6762,Z3158,Z3158⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4292,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1548,(R Z4914 u112 112),Z1548,Z1548⟩,⟨(R u121 Z2532 121),(R Z5499 u120 120),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3277,(R (R Z6973 u6 6) u70 70),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,Z7640,(R u65 Z127 65)⟩,⟨(R u21 Z1100 21),Z4530,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5116,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2776 u38 38),(R (R Z5819 u112 112) u120 120),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z480,Z3825,Z480,Z480⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4680 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2143 u44 44),(R Z5261 u112 112),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2949 57),Z6130,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z678,Z4128,Z678,Z678⟩,⟨(R u21 Z1461 21),(R Z4801 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2348,(R Z5404 u120 120),Z2348,Z2348⟩,⟨Z3192,Z6855,Z3192,Z3192⟩⟩,⟨⟨Z911,(R Z4344 u112 112),Z911,Z911⟩,⟨Z1606,Z4953,Z1606,Z1606⟩,⟨Z2586,(R Z5591 u112 112),Z2586,Z2586⟩,⟨(R (R Z3315 u112 112) u120 120),(R (R Z6998 u6 6) u70 70),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3388,Z7108,(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z964 91),Z4420,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1657 u80 80),Z5057,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2645 u116 116),(R Z5721 u120 120),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z187,Z3645,Z7754,Z187⟩,⟨Z1155,Z4582,Z1155,Z1155⟩,⟨(R u101 Z1902 101),(R Z5158 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2830,(R (R Z5953 u6 6) u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1352,Z4724,Z1352,Z1352⟩,⟨(R u108 Z2198 108),Z5318,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6558,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z739,Z4180,Z739,Z739⟩,⟨Z1511,(R (R Z4855 u8 8) u120 120),Z1511,Z1511⟩,⟨Z2392,Z5440,Z2392,Z2392⟩,⟨Z3233,(R (R Z6907 u6 6) u70 70),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3449,Z7251,(R u65 Z34 65)⟩,⟨(R u52 Z1007 52),Z4460,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R Z1737 u38 38),(R Z5081 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2663 52),Z5750,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z333,Z3718,Z333,Z333⟩,⟨Z1202,(R Z4622 u112 112),Z1202,Z1202⟩,⟨(R u101 Z1997 101),(R Z5183 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u52 Z2864 52),(R (R Z6040 u6 6) u70 70),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R Z589 u44 44),Z4054,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1388 91),(R (R Z4761 u8 8) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2269 108),Z5361,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3112 57),(R (R Z6728 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z781 16),Z4250,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1536,(R (R Z4888 u8 8) u112 112),Z1536,Z1536⟩,⟨(R Z2433 u112 112),Z5475,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3265,(R (R Z6931 u6 6) u70 70),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,Z7506,(R u1 Z89 1)⟩,⟨(R u21 Z1044 21),(R Z4500 u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1812,Z5099,Z1812,Z1812⟩,⟨(R u101 Z2734 101),Z5776,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u1 Z415 1),Z3799,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1230,(R (R Z4658 u112 112) u120 120),Z1230,Z1230⟩,⟨(R u121 Z2106 121),Z5213,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),(R (R Z6084 u6 6) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z657,Z4104,Z657,Z657⟩,⟨(R u91 Z1421 91),(R Z4784 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R Z5383 u112 112),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3173,Z6796,Z3173,Z3173⟩⟩,⟨⟨(R u65 Z866 65),(R Z4300 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),Z4926,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2544 52),Z5507,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3281,(R (R Z6980 u6 6) u70 70),Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z141,Z3599,Z7650,Z141⟩,⟨Z1108,(R Z4540 u120 120),Z1108,Z1108⟩,⟨(R u108 Z1859 108),Z5127,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2784,(R (R Z5843 u112 112) u120 120),Z2784,Z2784⟩⟩,⟨⟨Z486,Z3841,Z486,Z486⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4688,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2150,(R Z5273 u120 120),Z2150,Z2150⟩,⟨(R u57 Z2953 57),Z6194,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z687 16),Z4142,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R Z1494 u85 85),(R (R Z4806 u8 8) u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2354 u38 38),Z5411,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3196,(R (R Z6884 u6 6) u70 70),Z3196,Z3196⟩⟩,⟨⟨Z922,(R Z4354 u120 120),Z922,Z922⟩,⟨Z1621,(R Z4962 u120 120),Z1621,Z1621⟩,⟨(R Z2590 u116 116),Z5607,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3326,(R (R Z7004 u6 6) u70 70),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7132,(R u65 Z22 65)⟩,⟨(R u91 Z973 91),Z4430,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5065,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2651 52),(R Z5733 u112 112),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z192,Z3661,Z7766,Z192⟩,⟨Z1181,(R Z4594 u112 112),Z1181,Z1181⟩,⟨(R u37 Z1969 37),Z5163,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2847,Z5963,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z544 91),(R Z3980 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1356,Z4732,Z1356,Z1356⟩,⟨Z2207,(R Z5323 u120 120),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6654,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z765,Z4202,Z765,Z765⟩,⟨Z1517,(R (R Z4864 u8 8) u120 120),Z1517,Z1517⟩,⟨Z2404,Z5448,Z2404,Z2404⟩,⟨Z3240,(R (R Z6914 u6 6) u70 70),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3472,Z7260,(R u1 Z39 1)⟩,⟨Z1018,Z4468,Z1018,Z1018⟩,⟨Z1762,Z5085,Z1762,Z1762⟩,⟨(R u52 Z2667 52),Z5756,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z347,Z3745,Z347,Z347⟩,⟨Z1210,Z4630,Z1210,Z1210⟩,⟨(R u104 Z2044 104),(R Z5189 u120 120),(R u104 Z2044 104),(R u104 Z2044 104)⟩,⟨(R u52 Z2872 52),(R (R Z6056 u6 6) u70 70),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u108 Z607 108),Z4070,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1392 91),(R Z4766 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u108 Z2274 108) u112 112),Z5368,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u121 Z3137 121),Z6742,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4264,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1540,(R Z4892 u8 8),Z1540,Z1540⟩,⟨(R u16 Z2445 16),Z5487,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3269,(R (R Z6950 u6 6) u70 70),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3550,Z7516,(R u1 Z101 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4514,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1818,Z5104,Z1818,Z1818⟩,⟨Z2753,(R Z5783 u120 120),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z441 65),Z3814,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1238,(R Z4664 u112 112),Z1238,Z1238⟩,⟨Z2124,Z5221,Z2124,Z2124⟩,⟨(R u121 Z2940 121),(R (R Z6092 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z668,Z4112,Z668,Z668⟩,⟨(R u91 Z1425 91),(R (R Z4792 u8 8) u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,Z5392,Z2329,Z2329⟩,⟨Z3180,Z6830,Z3180,Z3180⟩⟩,⟨⟨Z894,Z4308,Z894,Z894⟩,⟨(R u91 Z1585 91),Z4937,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2555 52),Z5546,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3291,(R (R Z6986 u6 6) u70 70),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3614,Z7676,(R Z164 u8 8)⟩,⟨Z1136,Z4548,Z1136,Z1136⟩,⟨(R u37 Z1880 37),Z5136,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z5849 u112 112) u120 120),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z496,Z3861,Z496,Z496⟩,⟨Z1323,(R Z4696 u120 120),Z1323,Z1323⟩,⟨(R u108 Z2157 108),(R Z5296 u112 112),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2973 121),Z6362,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z707,Z4150,Z707,Z707⟩,⟨(R Z1499 u85 85),(R Z4812 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2374,Z5415,Z2374,Z2374⟩,⟨Z3200,(R (R Z6890 u6 6) u70 70),Z3200,Z3200⟩⟩,⟨⟨Z927,Z4362,Z927,Z927⟩,⟨Z1628,Z4976,Z1628,Z1628⟩,⟨Z2594,(R (R Z5634 u112 112) u120 120),Z2594,Z2594⟩,⟨Z3339,(R (R Z7022 u6 6) u70 70),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3355,(R (R Z7029 u6 6) u70 70),(R u1 Z6 1)⟩,⟨Z932,Z4390,Z932,Z932⟩,⟨Z1645,(R Z5008 u120 120),Z1645,Z1645⟩,⟨(R u52 Z2604 52),Z5660,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z175,Z3633,Z7696,Z175⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z4564 u112 112),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1894 101),Z5148,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2811,Z5854,Z2811,Z2811⟩⟩,⟨⟨Z506,Z3873,Z506,Z506⟩,⟨Z1330,(R Z4710 u120 120),Z1330,Z1330⟩,⟨Z2168,(R Z5307 u120 120),Z2168,Z2168⟩,⟨(R u121 Z2978 121),Z6496,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4164 u112 112),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1504,(R Z4824 u8 8),Z1504,Z1504⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z5424 u112 112),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3205,(R (R Z6898 u6 6) u70 70),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3433,Z7182,(R u65 Z27 65)⟩,⟨Z985,(R Z4444 u112 112),Z985,Z985⟩,⟨Z1712,Z5073,Z1712,Z1712⟩,⟨(R u52 Z2656 52),(R Z5739 u120 120),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3670,Z7835,(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),(R Z4606 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1974 37),(R (R Z5174 u112 112) u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2854 u120 120),Z6026,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4026 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),(R (R Z4747 u8 8) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2253 108),(R Z5333 u112 112),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3090 108),(R (R Z6717 u6 6) u70 70),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4226 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1528,(R Z4875 u8 8),Z1528,Z1528⟩,⟨Z2424,Z5461,Z2424,Z2424⟩,⟨Z3257,(R (R Z6921 u6 6) u70 70),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,Z7309,(R u65 Z64 65)⟩,⟨Z1032,Z4482,Z1032,Z1032⟩,⟨Z1787,Z5090,Z1787,Z1787⟩,⟨(R u37 Z2703 37),(R Z5768 u112 112),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u104 Z386 104),Z3752,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1222 u8 8),Z4642,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R (R u104 (R Z2063 u102 102) 104) u112 112) u120 120),Z5203,(R (R (R u104 (R Z2063 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2063 u102 102) 104) u112 112) u120 120)⟩,⟨(R u57 Z2929 57),(R (R Z6063 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4088,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1397 27),(R Z4776 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),Z5373,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3149 121),Z6755,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4286 u112 112),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1545,Z4904,Z1545,Z1545⟩,⟨(R u121 Z2519 121),(R Z5493 u112 112),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3274,(R (R Z6958 u6 6) u70 70),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,Z7556,(R u65 Z118 65)⟩,⟨(R u21 Z1096 21),Z4524,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u104 Z1845 104),Z5113,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2768,(R Z5803 u120 120),Z2768,Z2768⟩⟩,⟨⟨Z472,Z3821,Z472,Z472⟩,⟨(R Z1250 u120 120),Z4674,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2138 u44 44),(R Z5240 u112 112),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2945 121),(R (R Z6098 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4122,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1430 91),(R Z4797 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,(R Z5401 u112 112),Z2341,Z2341⟩,⟨Z3186,Z6846,Z3186,Z3186⟩⟩,⟨⟨Z906,Z4328,Z906,Z906⟩,⟨(R u91 Z1596 91),Z4949,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2577,(R Z5577 u120 120),Z2577,Z2577⟩,⟨(R Z3312 u120 120),(R (R Z6992 u6 6) u70 70),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R (R Z7036 u6 6) u70 70),(R u1 Z15 1)⟩,⟨Z936,(R Z4408 u120 120),Z936,Z936⟩,⟨Z1654,(R Z5047 u120 120),Z1654,Z1654⟩,⟨(R Z2641 u116 116),(R Z5713 u120 120),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z184,Z3641,Z7738,Z184⟩,⟨(R u21 Z1150 21),(R Z4575 u120 120),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1898 101),(R Z5153 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,(R Z5869 u120 120),Z2824,Z2824⟩⟩,⟨⟨Z510,Z3878,Z510,Z510⟩,⟨Z1347,(R Z4718 u120 120),Z1347,Z1347⟩,⟨(R Z2191 u44 44),Z5315,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2982 121),Z6545,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z728 16),(R Z4174 u120 120),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1508,(R (R Z4842 u8 8) u112 112),Z1508,Z1508⟩,⟨Z2386,Z5432,Z2386,Z2386⟩,⟨Z3210,(R (R Z6903 u6 6) u70 70),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3445,Z7212,(R u65 Z31 65)⟩,⟨Z1001,(R Z4454 u120 120),Z1001,Z1001⟩,⟨(R Z1734 u38 38),Z5078,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2660 52),(R Z5747 u120 120),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3713,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1199,Z4614,Z1199,Z1199⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5179 u120 120),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u52 Z2860 52),(R (R Z6034 u6 6) u70 70),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4038 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1384 91),(R Z4754 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2263 108),Z5347,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3105,(R (R Z6722 u6 6) u70 70),Z3105,Z3105⟩⟩,⟨⟨Z776,(R Z4238 u120 120),Z776,Z776⟩,⟨Z1533,(R (R (R Z4885 u8 8) u112 112) u120 120),Z1533,Z1533⟩,⟨(R Z2430 u112 112),(R Z5469 u120 120),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3262,(R (R Z6927 u6 6) u70 70),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,Z7383,(R u65 Z71 65)⟩,⟨(R Z1039 u116 116),Z4492,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1797,Z5094,Z1797,Z1797⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z5772 u112 112),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,⟨(R Z1227 u8 8),(R Z4650 u112 112),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2096 121),Z5209,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),(R (R Z6078 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z647,Z4098,Z647,Z647⟩,⟨(R u27 Z1401 27),(R Z4781 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),(R Z5378 u120 120),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3161,Z6769,Z3161,Z3161⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4294,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1549,(R Z4917 u120 120),Z1549,Z1549⟩,⟨Z2537,(R Z5503 u120 120),Z2537,Z2537⟩,⟨Z3278,(R (R Z6976 u6 6) u70 70),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z7643,(R u65 Z129 65)⟩,⟨(R u21 Z1102 21),Z4532,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u104 Z1851 104),(R Z5120 u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2777 u38 38),(R Z5838 u112 112),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z481,Z3830,Z481,Z481⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4682,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2144 108),(R Z5264 u120 120),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2950 57),Z6146,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z681,Z4130,Z681,Z681⟩,⟨(R u21 Z1467 21),(R Z4803 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2350 u38 38),Z5405,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3193,Z6871,Z3193,Z3193⟩⟩,⟨⟨Z914,Z4346,Z914,Z914⟩,⟨(R u16 Z1614 16),Z4954,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2587,Z5595,Z2587,Z2587⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z6999 u6 6) u70 70),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,Z7123,(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z4424,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1658 u80 80),Z5060,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2648 52),(R Z5725 u112 112),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z189,Z3647,Z7756,Z189⟩,⟨Z1158,Z4584,Z1158,Z1158⟩,⟨(R u101 Z1903 101),Z5159,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2831,(R (R Z5954 u6 6) u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u27 Z531 27),Z3882,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1353,Z4726,Z1353,Z1353⟩,⟨(R u108 Z2201 108),(R Z5320 u112 112),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6561,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z761,Z4182,Z761,Z761⟩,⟨Z1512,(R (R Z4861 u8 8) u112 112),Z1512,Z1512⟩,⟨Z2395,Z5443,Z2395,Z2395⟩,⟨Z3234,(R (R Z6908 u6 6) u70 70),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z35,Z3469,Z7252,Z35⟩,⟨(R u52 Z1008 52),Z4462,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1759 u102 102),Z5082,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u52 Z2664 52),Z5751,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z334,Z3724,Z334,Z334⟩,⟨Z1203,(R Z4624 u112 112),Z1203,Z1203⟩,⟨(R u101 Z1998 101),Z5184,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u52 Z2866 52),(R (R Z6046 u6 6) u70 70),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u108 Z595 108),Z4058,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1389 91),(R Z4762 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u108 Z2270 108) u112 112),Z5363,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u57 Z3118 57),(R (R Z6729 u6 6) u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z783 16),Z4252,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1537,(R Z4889 u8 8),Z1537,Z1537⟩,⟨Z2434,Z5479,Z2434,Z2434⟩,⟨Z3266,(R (R Z6947 u6 6) u70 70),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,Z7509,(R u1 Z90 1)⟩,⟨(R u21 Z1046 21),Z4502,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1813,Z5100,Z1813,Z1813⟩,⟨(R u101 Z2738 101),(R Z5779 u120 120),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z429,Z3810,Z429,Z429⟩,⟨Z1232,(R (R Z4659 u112 112) u120 120),Z1232,Z1232⟩,⟨Z2112,Z5214,Z2112,Z2112⟩,⟨(R u121 Z2937 121),(R (R Z6089 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z660,(R Z4106 u120 120),Z660,Z660⟩,⟨(R u91 Z1422 91),(R Z4785 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),Z5385,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3174,Z6800,Z3174,Z3174⟩⟩,⟨⟨(R u65 Z872 65),Z4302,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1566 27),(R Z4930 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2552 52),(R Z5514 u112 112),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3282,(R (R Z6981 u6 6) u70 70),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z161,Z3602,Z7651,Z161⟩,⟨Z1110,Z4542,Z1110,Z1110⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5128,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2797,(R Z5844 u112 112),Z2797,Z2797⟩⟩,⟨⟨Z488,Z3854,Z488,Z488⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4690,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2154 108),(R Z5288 u120 120),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2954 57),Z6254,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z690,Z4144,Z690,Z690⟩,⟨(R Z1495 u85 85),(R Z4807 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2355 u38 38),(R Z5412 u120 120),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3197,(R (R Z6885 u6 6) u70 70),Z3197,Z3197⟩⟩,⟨⟨Z923,(R Z4356 u120 120),Z923,Z923⟩,⟨(R u16 Z1622 16),Z4965,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2591 u116 116),(R Z5610 u112 112),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3331,(R (R Z7006 u6 6) u70 70),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,Z7135,(R u65 Z23 65)⟩,⟨(R u91 Z977 91),Z4436,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5066 u112 112),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2652 52),(R (R Z5734 u112 112) u120 120),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z193,Z3663,Z7767,Z193⟩,⟨Z1183,(R Z4596 u112 112),Z1183,Z1183⟩,⟨(R u37 Z1970 37),(R Z5165 u112 112),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2849,Z5966,Z2849,Z2849⟩⟩,⟨⟨(R u91 Z548 91),(R Z3992 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1357,(R Z4735 u8 8),Z1357,Z1357⟩,⟨Z2214,Z5324,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6688,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z766,Z4210,Z766,Z766⟩,⟨Z1520,(R Z4865 u8 8),Z1520,Z1520⟩,⟨Z2406,(R Z5450 u120 120),Z2406,Z2406⟩,⟨Z3245,(R (R Z6915 u6 6) u70 70),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z7280,(R u1 Z43 1)⟩,⟨Z1021,Z4470,Z1021,Z1021⟩,⟨(R Z1763 u102 102),Z5086,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u52 Z2668 52),(R Z5757 u120 120),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z348,Z3746,Z348,Z348⟩,⟨Z1212,Z4632,Z1212,Z1212⟩,⟨(R (R (R u104 (R Z2058 u102 102) 104) u112 112) u120 120),Z5190,(R (R (R u104 (R Z2058 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2058 u102 102) 104) u112 112) u120 120)⟩,⟨Z2874,(R (R Z6058 u6 6) u70 70),Z2874,Z2874⟩⟩,⟨⟨(R u108 Z611 108),Z4072,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1393 91),(R Z4768 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z5369 u120 120),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u121 Z3138 121),Z6746,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z790 16),Z4268,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1541,(R (R Z4894 u8 8) u120 120),Z1541,Z1541⟩,⟨(R u16 Z2451 16),(R Z5488 u112 112),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3270,(R (R Z6953 u6 6) u70 70),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3551,Z7520,(R u1 Z103 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4516,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u52 Z1821 52),Z5105,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2755,(R Z5784 u120 120),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1239,(R Z4666 u112 112),Z1239,Z1239⟩,⟨Z2134,Z5224,Z2134,Z2134⟩,⟨(R u121 Z2941 121),(R (R Z6093 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z669,Z4114,Z669,Z669⟩,⟨(R u91 Z1426 91),(R Z4793 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2330,(R Z5393 u120 120),Z2330,Z2330⟩,⟨Z3181,Z6839,Z3181,Z3181⟩⟩,⟨⟨Z896,Z4312,Z896,Z896⟩,⟨(R u91 Z1586 91),Z4941,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2557 52),(R Z5567 u112 112),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3294,(R (R Z6987 u6 6) u70 70),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z165,Z3615,Z7680,Z165⟩,⟨Z1139,Z4550,Z1139,Z1139⟩,⟨(R u37 Z1882 37),(R Z5141 u112 112),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2804 u102 102),(R Z5850 u112 112),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z497,Z3862,Z497,Z497⟩,⟨Z1324,Z4698,Z1324,Z1324⟩,⟨(R u108 Z2158 108),(R Z5297 u112 112),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2974 121),Z6454,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z716,Z4152,Z716,Z716⟩,⟨Z1500,(R Z4815 u8 8),Z1500,Z1500⟩,⟨(R (R Z2376 u102 102) u112 112),Z5416,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3201,(R (R Z6891 u6 6) u70 70),Z3201,Z3201⟩⟩,⟨⟨Z928,Z4364,Z928,Z928⟩,⟨Z1634,Z4978,Z1634,Z1634⟩,⟨(R u52 Z2595 52),(R Z5643 u120 120),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3341,(R (R Z7024 u6 6) u70 70),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R (R Z7030 u6 6) u70 70),(R u1 Z9 1)⟩,⟨Z933,Z4398,Z933,Z933⟩,⟨Z1647,(R Z5036 u112 112),Z1647,Z1647⟩,⟨Z2632,(R Z5704 u120 120),Z2632,Z2632⟩⟩,⟨⟨Z176,Z3635,Z7703,Z176⟩,⟨(R Z1147 u70 70),Z4566,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u101 Z1895 101),(R Z5150 u112 112),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2813,(R Z5857 u120 120),Z2813,Z2813⟩⟩,⟨⟨Z507,Z3874,Z507,Z507⟩,⟨Z1331,(R Z4712 u120 120),Z1331,Z1331⟩,⟨Z2170,(R Z5309 u120 120),Z2170,Z2170⟩,⟨(R u121 Z2979 121),Z6533,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4166,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1505,(R Z4825 u8 8),Z1505,Z1505⟩,⟨Z2382,(R Z5427 u120 120),Z2382,Z2382⟩,⟨Z3206,(R (R Z6899 u6 6) u70 70),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,Z7185,(R u65 Z28 65)⟩,⟨Z989,Z4446,Z989,Z989⟩,⟨Z1726,Z5074,Z1726,Z1726⟩,⟨(R u52 Z2657 52),Z5740,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3707,Z7840,(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1196 u85 85),(R Z4608 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5175 u112 112),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z2855 u120 120),Z6028,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z560,(R Z4028 u8 8),Z560,Z560⟩,⟨(R u91 Z1381 91),(R Z4748 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2257 108),(R Z5336 u120 120),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u108 Z3094 108),(R (R Z6719 u6 6) u70 70),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4228 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1529,(R (R Z4876 u8 8) u112 112),Z1529,Z1529⟩,⟨Z2426,Z5462,Z2426,Z2426⟩,⟨Z3258,(R (R Z6922 u6 6) u70 70),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,Z7314,(R u65 Z65 65)⟩,⟨Z1036,(R Z4486 u112 112),Z1036,Z1036⟩,⟨Z1788,Z5091,Z1788,Z1788⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z5769 u112 112),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u104 Z389 104),Z3754,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1224 u8 8),Z4644,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2064,(R Z5204 u120 120),Z2064,Z2064⟩,⟨(R u121 Z2930 121),(R (R Z6064 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4090,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1398 27),(R (R Z4777 u8 8) u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),(R Z5375 u112 112),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3150 121),Z6758,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4288 u112 112),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1546,Z4905,Z1546,Z1546⟩,⟨(R u121 Z2525 121),Z5496,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3275,(R (R Z6971 u6 6) u70 70),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,Z7565,(R u65 Z125 65)⟩,⟨(R u21 Z1097 21),(R Z4526 u112 112),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u108 Z1846 108),Z5114,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2771,Z5805,Z2771,Z2771⟩⟩,⟨⟨Z475,Z3823,Z475,Z475⟩,⟨(R Z1252 u120 120),Z4676,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2140 u44 44),Z5247,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2946,(R (R Z6100 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z675 16),Z4124,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1447,(R Z4798 u8 8),Z1447,Z1447⟩,⟨Z2342,(R Z5402 u112 112),Z2342,Z2342⟩,⟨Z3187,Z6847,Z3187,Z3187⟩⟩,⟨⟨Z908,Z4336,Z908,Z908⟩,⟨(R u91 Z1597 91),Z4950,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2584,(R Z5581 u120 120),Z2584,Z2584⟩,⟨(R Z3313 u112 112),(R (R Z6995 u6 6) u70 70),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,Z7044,(R u1 Z16 1)⟩,⟨(R u27 Z941 27),Z4412,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1655 u80 80),Z5048,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2642 u116 116),Z5714,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z185,Z3642,Z7739,Z185⟩,⟨(R u21 Z1151 21),(R Z4576 u120 120),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1899 101),Z5154,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2827,(R Z5870 u120 120),Z2827,Z2827⟩⟩,⟨⟨Z511,Z3879,Z511,Z511⟩,⟨Z1350,(R Z4720 u120 120),Z1350,Z1350⟩,⟨(R Z2193 u44 44),Z5316,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,Z6546,Z2998,Z2998⟩⟩,⟨⟨(R u16 Z731 16),(R Z4176 u120 120),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1509,(R Z4846 u8 8),Z1509,Z1509⟩,⟨Z2388,(R Z5436 u112 112),Z2388,Z2388⟩,⟨Z3211,(R (R Z6905 u6 6) u70 70),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3446,Z7245,(R u65 Z32 65)⟩,⟨(R u52 Z1002 52),(R Z4456 u120 120),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1735 u38 38),Z5079,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2661 52),(R Z5748 u120 120),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z331,Z3715,Z331,Z331⟩,⟨(R Z1200 u85 85),Z4616,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1995 101),Z5180,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2861,(R (R Z6036 u6 6) u70 70),Z2861,Z2861⟩⟩,⟨⟨(R u16 Z576 16),(R Z4044 u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1385 91),(R Z4757 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2264 108),(R Z5348 u120 120),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3106 57),(R (R Z6725 u6 6) u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z778 16),Z4242,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1534,(R (R Z4886 u8 8) u112 112),Z1534,Z1534⟩,⟨(R Z2431 u112 112),Z5473,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3263,(R (R Z6929 u6 6) u70 70),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3524,Z7502,(R Z87 u70 70)⟩,⟨(R Z1040 u116 116),Z4496,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1799,(R Z5095 u112 112),Z1799,Z1799⟩,⟨(R u101 Z2729 101),Z5774,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u1 Z408 1),Z3793,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1228,(R Z4652 u112 112),Z1228,Z1228⟩,⟨(R u121 Z2100 121),Z5210,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),(R (R Z6080 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z648,Z4100,Z648,Z648⟩,⟨(R u27 Z1403 27),(R Z4782 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2313 101),Z5379,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3166,Z6770,Z3166,Z3166⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4296,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1551,Z4921,Z1551,Z1551⟩,⟨Z2541,(R Z5504 u120 120),Z2541,Z2541⟩,⟨Z3279,(R (R Z6977 u6 6) u70 70),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z7646,(R u65 Z130 65)⟩,⟨(R u21 Z1104 21),Z4536,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z1853 108),(R Z5123 u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2778 u38 38),(R (R Z5839 u112 112) u120 120),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z484,Z3833,Z484,Z484⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4684,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2145 108),Z5265,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2951 57),Z6150,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z683 16),Z4134,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1470,(R Z4804 u8 8),Z1470,Z1470⟩,⟨(R Z2351 u38 38),(R Z5408 u120 120),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,Z6872,Z3194,Z3194⟩⟩,⟨⟨Z918,Z4348,Z918,Z918⟩,⟨(R u16 Z1616 16),Z4955,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2588 u116 116),(R Z5601 u112 112),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3317,(R (R Z7000 u6 6) u70 70),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3410,Z7127,(R u65 Z20 65)⟩,⟨(R u91 Z970 91),Z4426,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1659,Z5062,Z1659,Z1659⟩,⟨(R u52 Z2649 52),(R Z5728 u120 120),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z190,Z3649,Z7757,Z190⟩,⟨(R u21 Z1164 21),Z4586,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5161 u120 120),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2843,(R (R Z5955 u6 6) u70 70),Z2843,Z2843⟩⟩,⟨⟨Z534,Z3883,Z534,Z534⟩,⟨Z1354,Z4728,Z1354,Z1354⟩,⟨(R u108 Z2203 108),Z5321,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6562,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z763,Z4184,Z763,Z763⟩,⟨Z1513,(R Z4862 u8 8),Z1513,Z1513⟩,⟨Z2398,Z5445,Z2398,Z2398⟩,⟨Z3236,(R (R Z6911 u6 6) u70 70),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3470,Z7255,(R u1 Z37 1)⟩,⟨Z1010,Z4464,Z1010,Z1010⟩,⟨(R Z1760 u102 102),Z5083,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u52 Z2665 52),Z5752,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z335,Z3742,Z335,Z335⟩,⟨Z1206,Z4626,Z1206,Z1206⟩,⟨(R u101 Z1999 101),(R Z5187 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2868,(R (R Z6048 u6 6) u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u108 Z600 108),Z4060,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1390 91),(R (R Z4764 u8 8) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z5366 u112 112),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u121 Z3132 121),(R (R Z6730 u6 6) u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4256,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1538,(R (R Z4890 u8 8) u120 120),Z1538,Z1538⟩,⟨Z2438,(R Z5481 u112 112),Z2438,Z2438⟩,⟨Z3267,(R (R Z6948 u6 6) u70 70),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,Z7512,(R u1 Z91 1)⟩,⟨(R u21 Z1051 21),Z4504,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1814,Z5101,Z1814,Z1814⟩,⟨(R u101 Z2740 101),Z5780,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3811,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1233,(R (R Z4660 u112 112) u120 120),Z1233,Z1233⟩,⟨Z2117,(R Z5215 u112 112),Z2117,Z2117⟩,⟨(R u121 Z2938 121),(R (R Z6090 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z665,(R Z4108 u120 120),Z665,Z665⟩,⟨(R u91 Z1423 91),(R Z4787 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),(R Z5386 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3175,Z6805,Z3175,Z3175⟩⟩,⟨⟨(R Z878 u85 85),Z4304,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1580 91),(R Z4933 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2553 52),(R Z5517 u120 120),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3283,(R (R Z6982 u6 6) u70 70),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3604,Z7654,(R Z162 u8 8)⟩,⟨Z1132,Z4544,Z1132,Z1132⟩,⟨(R u37 Z1878 37),(R Z5134 u120 120),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z5847 u112 112) u120 120),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z491,Z3859,Z491,Z491⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4692,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2155 108),(R (R Z5294 u112 112) u120 120),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2955 57),Z6274,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z703,Z4146,Z703,Z703⟩,⟨Z1496,(R Z4810 u8 8),Z1496,Z1496⟩,⟨Z2361,(R Z5413 u120 120),Z2361,Z2361⟩,⟨Z3198,(R (R Z6887 u6 6) u70 70),Z3198,Z3198⟩⟩,⟨⟨Z924,Z4358,Z924,Z924⟩,⟨(R u16 Z1623 16),Z4966,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2592,Z5612,Z2592,Z2592⟩,⟨Z3333,(R (R Z7007 u6 6) u70 70),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z7136,(R u65 Z24 65)⟩,⟨(R u91 Z979 91),Z4438,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5069 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2653 52),(R Z5735 u112 112),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3665,Z7782,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1184,Z4598,Z1184,Z1184⟩,⟨(R u37 Z1971 37),(R Z5168 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2850,Z5974,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z550 91),(R Z3996 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),(R Z4737 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2222,Z5325,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6713 u6 6) u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z768,Z4218,Z768,Z768⟩,⟨Z1524,(R Z4866 u8 8),Z1524,Z1524⟩,⟨Z2408,Z5451,Z2408,Z2408⟩,⟨Z3246,(R (R Z6916 u6 6) u70 70),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z7281,(R u1 Z44 1)⟩,⟨Z1026,Z4472,Z1026,Z1026⟩,⟨Z1765,Z5087,Z1765,Z1765⟩,⟨(R u52 Z2670 52),Z5759,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z349,Z3747,Z349,Z349⟩,⟨Z1214,(R Z4634 u120 120),Z1214,Z1214⟩,⟨(R (R u104 (R Z2059 u102 102) 104) u112 112),Z5194,(R (R u104 (R Z2059 u102 102) 104) u112 112),(R (R u104 (R Z2059 u102 102) 104) u112 112)⟩,⟨(R u52 Z2877 52),(R (R Z6060 u6 6) u70 70),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R Z612 u80 80),Z4078,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1394,(R Z4769 u8 8),Z1394,Z1394⟩,⟨Z2276,Z5370,Z2276,Z2276⟩,⟨(R u121 Z3142 121),Z6748,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z793 16),Z4270,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1542,(R Z4895 u8 8),Z1542,Z1542⟩,⟨(R u57 Z2490 57),(R (R Z5490 u112 112) u120 120),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3271,(R (R Z6954 u6 6) u70 70),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,Z7525,(R u65 Z115 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4518,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1822,Z5110,Z1822,Z1822⟩,⟨Z2758,(R Z5785 u120 120),Z2758,Z2758⟩⟩,⟨⟨Z455,Z3817,Z455,Z455⟩,⟨Z1241,(R Z4668 u112 112),Z1241,Z1241⟩,⟨Z2135,Z5225,Z2135,Z2135⟩,⟨(R u121 Z2942 121),(R (R Z6094 u6 6) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z670,Z4116,Z670,Z670⟩,⟨(R u91 Z1427 91),(R Z4794 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2332,(R Z5398 u112 112),Z2332,Z2332⟩,⟨Z3182,Z6842,Z3182,Z3182⟩⟩,⟨⟨Z898,Z4320,Z898,Z898⟩,⟨(R u91 Z1590 91),(R Z4945 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2560,(R (R Z5568 u112 112) u120 120),Z2560,Z2560⟩,⟨Z3297,(R (R Z6989 u6 6) u70 70),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3616,Z7688,(R Z166 u8 8)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4552,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1883 37),(R Z5144 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z5851 u112 112),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z499,Z3863,Z499,Z499⟩,⟨Z1327,Z4700,Z1327,Z1327⟩,⟨(R u108 Z2159 108),(R Z5299 u120 120),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2975 121),Z6456,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4154,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1501,(R (R Z4819 u8 8) u112 112),Z1501,Z1501⟩,⟨(R (R Z2377 u102 102) u112 112),Z5417,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3202,(R (R Z6892 u6 6) u70 70),Z3202,Z3202⟩⟩,⟨⟨Z929,Z4368,Z929,Z929⟩,⟨Z1636,(R Z4984 u112 112),Z1636,Z1636⟩,⟨(R u52 Z2597 52),(R Z5649 u120 120),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3351,(R (R Z7025 u6 6) u70 70),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33315 ok33315)
