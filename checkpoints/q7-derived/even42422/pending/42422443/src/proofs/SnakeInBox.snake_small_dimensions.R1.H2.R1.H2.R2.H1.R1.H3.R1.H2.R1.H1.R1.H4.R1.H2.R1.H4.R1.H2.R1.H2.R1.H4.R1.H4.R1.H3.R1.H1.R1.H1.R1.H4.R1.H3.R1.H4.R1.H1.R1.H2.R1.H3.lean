import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s30253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 10920724715757726105608) (lf 9298275991627431346204) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1695949) (lf 98418102894640) (lf 1695949) (lf 1695949)) (lf 111830139851395718072385586)) (node (node (lf 684626317392527492) (lf 878307491996762156) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452239) (lf 864786790799114286) (lf 16040452239) (lf 16040452239)) (node (lf 14430134471) (lf 8191047997842755108872) (lf 14430134471) (lf 14430134471)) (lf 17114816731)) (node (node (lf 14429659287) (lf 125357412712548) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 9298185957018279116896) (lf 1466519) (lf 1466519)) (node (lf 8265145767599913156766) (lf 8707745985290935238668) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244301)) (node (node (lf 6509813789) (lf 138548129792112) (lf 6509813789) (lf 6509813789)) (node (lf 1564735) (lf 76974404853772) (lf 1564735) (lf 1564735)) (node (lf 16644866216) (lf 8707755000186771390490) (lf 16644866216) (lf 16644866216)) (lf 3162439))) (node (node (node (lf 1597575) (lf 13087408200) (lf 1597575) (lf 1597575)) (node (lf 15772000419) (lf 86868935376926) (lf 15772000419) (lf 15772000419)) (node (lf 15906480269) (lf 999907975236206643) (lf 15906480269) (lf 15906480269)) (lf 8121131109)) (node (node (lf 918828892453732493) (lf 963877534721294388) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11216124826914795126824) (lf 1135006070466281524) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136354475983060) (lf 792708309798223880) (lf 136354475983060) (lf 136354475983060)) (lf 115457138711704186634616894)) (node (node (lf 12416393353) (lf 810731505474502680) (lf 12416393353) (lf 12416393353)) (node (lf 3825541145) (lf 806222407751811080) (lf 3825541145) (lf 3825541145)) (node (lf 15504023779) (lf 7305604285601620901902) (lf 15504023779) (lf 15504023779)) (lf 3162395)) (node (node (lf 1351843) (lf 9297942723055982067736) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 98415821193230) (lf 17114325179) (lf 17114325179)) (node (lf 62129722712165) (lf 8707745998485074772004) (lf 62129722712165) (lf 62129722712165)) (lf 3408215))) (node (node (node (lf 1155205) (lf 1116999920173121560) (lf 1155205) (lf 1155205)) (node (lf 1417381) (lf 8265006128515753967656) (lf 1417381) (lf 1417381)) (node (lf 16040714383) (lf 122057804218462) (lf 16040714383) (lf 16040714383)) (lf 16443547861)) (node (node (lf 97316511015053) (lf 1026927930309902400) (lf 97316511015053) (lf 97316511015053)) (node (lf 864788446778294416) (lf 9298167925027583557696) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14698569883) (lf 5682236762817187397644) (lf 14698569883) (lf 14698569883)) (lf 70927023808577)) (node (node (lf 1946378253) (lf 774711504548495400) (lf 1946378253) (lf 1946378253)) (node (lf 11585104751532957909018) (lf 999873892053663752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906676933) (lf 8707745986390446866446) (lf 15906676933) (lf 15906676933)) (lf 3457321)) (node (node (lf 95119098552483) (lf 9298275989428408090648) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630403) (lf 1112519960179884058) (lf 1630403) (lf 1630403)) (node (lf 1135037413930598604) (lf 882802292578353200) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 878304192522305566) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 1144006672785473576) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 8190984947447971807240) (lf 1744981) (lf 1744981)) (lf 2040053)) (node (node (lf 10537345171) (lf 139651063988296) (lf 10537345171) (lf 10537345171)) (node (lf 1515701) (lf 1144039658134208584) (lf 1515701) (lf 1515701)) (node (lf 1826911) (lf 693631317019148300) (lf 1826911) (lf 1826911)) (lf 116061638501487749844697152)) (node (node (lf 6375858207) (lf 1026926277821235264) (lf 6375858207) (lf 6375858207)) (node (lf 16980074669) (lf 806234502648332300) (lf 16980074669) (lf 16980074669)) (node (lf 15504007335) (lf 8191093043734633545754) (lf 15504007335) (lf 15504007335)) (lf 3473719)) (node (node (lf 6912598055) (lf 7084333436405832597532) (lf 6912598055) (lf 6912598055)) (node (lf 98531217785703672605851654) (lf 90168544387108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361578709332567638062) (lf 8781650085962545086532) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3285391)))) (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (node (lf 11879653543) (lf 8264898036627138740254) (lf 11879653543) (lf 11879653543)) (node (lf 1695939) (lf 999906875724562483) (lf 1695939) (lf 1695939)) (lf 2007251)) (node (node (lf 756688309946753156) (lf 107213927350316) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1450033) (lf 1035923578652524590) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 6493992579054663139336) (lf 122609976533143) (lf 122609976533143)) (lf 8658067579)) (node (node (lf 14429708439) (lf 126456924340326) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 9298276029010826690656) (lf 1368215) (lf 1368215)) (node (lf 9371950412022486253726) (lf 8707754992490189996044) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162383)) (node (node (lf 4362313753) (lf 1144052853481914492) (lf 4362313753) (lf 4362313753)) (node (lf 4228341807) (lf 882803942785318926) (lf 4228341807) (lf 4228341807)) (node (lf 7449960547) (lf 8781650062872800903194) (lf 7449960547) (lf 7449960547)) (lf 3293511))) (node (node (node (lf 873787397950718084) (lf 125357412974692) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128655344124076) (lf 1116979577060458526) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449862223) (lf 1062958371697426502) (lf 7449862223) (lf 7449862223)) (lf 8389566549)) (node (node (lf 9961593097067773902854) (lf 107214464221236) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751783085) (lf 1008911876090298432) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354475983000) (lf 8781532959386884407304) (lf 136354475983000) (lf 136354475983000)) (lf 140203773386943)) (node (node (lf 85231410240267290920763402) (lf 1143997877900525592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622761) (lf 806234502379896840) (lf 12416622761) (lf 12416622761)) (node (lf 59930162520101) (lf 693632416530776078) (lf 59930162520101) (lf 59930162520101)) (lf 3178785)) (node (node (lf 1351717) (lf 864774698855563288) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 792718200235491354) (lf 1581121) (lf 1581121)) (node (lf 62129722662957) (lf 8781541981979301953572) (lf 62129722662957) (lf 62129722662957)) (lf 3178845))) (node (node (node (lf 1613957) (lf 878296495806578716) (lf 1613957) (lf 1613957)) (node (lf 1941677) (lf 9298023796645367906344) (lf 1941677) (lf 1941677)) (node (lf 123159128408208) (lf 1112519965682810988) (lf 123159128408208) (lf 123159128408208)) (lf 991351)) (node (node (lf 9731940489) (lf 1135014321366990912) (lf 9731940489) (lf 9731940489)) (node (lf 417827) (lf 1116998268758130752) (lf 417827) (lf 417827)) (node (lf 8389402715) (lf 7305550241306580729868) (lf 8389402715) (lf 8389402715)) (lf 70926889590897)) (node (node (lf 1286299) (lf 1116985076229275688) (lf 1286299) (lf 1286299)) (node (lf 2056379) (lf 1062924286836965384) (lf 2056379) (lf 2056379)) (node (lf 15369543845) (lf 8707754993589701623822) (lf 15369543845) (lf 15369543845)) (lf 3211569)) (node (node (lf 125905692598437) (lf 8264852999531353325596) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042054213) (lf 806241101328810020) (lf 55531042054213) (lf 55531042054213)) (node (lf 9298226494919463764140) (lf 891809491833110576) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408231))) (node (node (node (lf 13356032135) (lf 878296496611885096) (lf 13356032135) (lf 13356032135)) (node (lf 11879702695) (lf 783720897994670124) (lf 11879702695) (lf 11879702695)) (node (lf 14295916741) (lf 5682236760618164142088) (lf 14295916741) (lf 14295916741)) (lf 2056315)) (node (node (lf 810733705035399300) (lf 1135023667417153620) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16443154597) (lf 138546787516488) (lf 16443154597) (lf 16443154597)) (node (lf 105784551419033653416149022) (lf 8191093036038052151308) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3416479)) (node (node (lf 105014032031887) (lf 1144019868133081152) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980123829) (lf 1112496869495832588) (lf 16980123829) (lf 16980123829)) (node (lf 131407143526599) (lf 7231916395095520575514) (lf 131407143526599) (lf 131407143526599)) (lf 3391803)) (node (node (lf 15503532199) (lf 864776895194464284) (lf 15503532199) (lf 15503532199)) (node (lf 963883583311200390) (lf 882802291974373424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 140203773255855) (lf 1071964472044535876) (lf 140203773255855) (lf 140203773255855)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 101716168319113) (lf 810734799177547806) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 1062957276212330564) (lf 1925315) (lf 1925315)) (lf 2023603)) (node (node (lf 1155085) (lf 954870335063883822) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 1144009971320029230) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150809) (lf 8707601867903835865096) (lf 14430150809) (lf 14430150809)) (lf 14020102025499227619436)) (node (node (lf 1677910025) (lf 138551552344176) (lf 1677910025) (lf 1677910025)) (node (lf 1515577) (lf 1144050653250650224) (lf 1515577) (lf 1515577)) (node (lf 8657838175) (lf 8781650055176219508748) (lf 8657838175) (lf 8657838175)) (lf 3293455)) (node (node (lf 1297071879068287000) (lf 7084261376612771282968) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8523341871) (lf 1112511163281424398) (lf 8523341871) (lf 8523341871)) (node (lf 16846266603) (lf 1071941382300352538) (lf 16846266603) (lf 16846266603)) (lf 3490121))) (node (node (node (lf 4630585349) (lf 138551552508028) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 774711499716657192) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827023) (lf 108863664685126) (lf 1827023) (lf 1827023)) (lf 7852433461)) (node (node (lf 87420906365063) (lf 1035935129162006586) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766697) (lf 1116998268757803072) (lf 106114751766697) (lf 106114751766697)) (node (lf 745555) (lf 8781541966586139164680) (lf 745555) (lf 745555)) (lf 1148553160883421374)) (node (node (lf 85232590957989897410068490) (lf 85771571232796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 806241099449761800) (lf 16711688377) (lf 16711688377)) (node (lf 64328208785445) (lf 738668412804562958) (lf 64328208785445) (lf 64328208785445)) (lf 3178789)) (node (node (lf 55528894308389) (lf 83570400493592) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806492703664705568816) (lf 999883785980239898) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13429734148749317144620) (lf 999889285820432420) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293533))) (node (node (node (lf 1543577607) (lf 963877533110681628) (lf 1543577607) (lf 1543577607)) (node (lf 15906250925) (lf 1134999473396187176) (lf 15906250925) (lf 15906250925)) (node (lf 15034056848) (lf 135805524770924) (lf 15034056848) (lf 15034056848)) (lf 2040055)) (node (node (lf 1204243) (lf 123158389325896) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 9372062987713613070400) (lf 1466531) (lf 1466531)) (node (lf 6510256157) (lf 639588121490604044) (lf 6510256157) (lf 6510256157)) (lf 70926889525313)) (node (node (lf 2080595991) (lf 94567664255020) (lf 2080595991) (lf 2080595991)) (node (lf 12953542837) (lf 1112519958971924488) (lf 12953542837) (lf 12953542837)) (node (lf 1892455) (lf 8781650056275731136526) (lf 1892455) (lf 1892455)) (lf 3326257)) (node (node (lf 8412490009117514285188) (lf 6420223628153316507676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276964839618) (lf 999889283538378788) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826572574827) (lf 8781713125362212110384) (lf 69826572574827) (lf 69826572574827)) (lf 3195245))) (node (node (node (lf 40134926082057) (lf 954870334661230632) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403519221927) (lf 1008900880974020652) (lf 131403519221927) (lf 131403519221927)) (node (lf 1745093) (lf 8190993954647226564616) (lf 1745093) (lf 1745093)) (lf 8389615675)) (node (node (lf 954862087519223940) (lf 1135024766928781398) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 93696104730989123072213014) (lf 1144052852273938504) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025195735) (lf 7231916387398939181068) (lf 123710025195735) (lf 123710025195735)) (lf 3178761)) (node (node (lf 122608365592719) (lf 136349106503752) (lf 122608365592719) (lf 122608365592719)) (node (lf 12148121757) (lf 1112511163147206668) (lf 12148121757) (lf 12148121757)) (node (lf 15504023721) (lf 8781442897289941483546) (lf 15504023721) (lf 15504023721)) (lf 3440961)) (node (node (lf 15503581351) (lf 1008892084880998428) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 999895880608145456) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696787118) (lf 8781713137456840015942) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3473779)))) (node (node (node (node (lf 1335429) (lf 3277185) (lf 1335429) (lf 1335429)) (node (lf 11879653513) (lf 8265006123018195828766) (lf 11879653513) (lf 11879653513)) (node (lf 1941709) (lf 107760730013747) (lf 1941709) (lf 1941709)) (lf 1859763)) (node (node (lf 9887652997285959254020) (lf 1135014320159031342) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62125695672361) (lf 1008905279020531764) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711950549) (lf 7305703361494888349704) (lf 16711950549) (lf 16711950549)) (lf 2089087)) (node (node (lf 1253527) (lf 1144052852273938443) (lf 1253527) (lf 1253527)) (node (lf 8120639541) (lf 135802974158899) (lf 8120639541) (lf 8120639541)) (node (lf 6913040483) (lf 1071933685718958092) (lf 6913040483) (lf 6913040483)) (lf 3375385)) (node (node (lf 1297089473536032792) (lf 774702703623634968) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953575583) (lf 1112518859862933518) (lf 12953575583) (lf 12953575583)) (node (lf 1958123) (lf 8781442902787499622436) (lf 1958123) (lf 1958123)) (lf 3293515))) (node (node (node (lf 9463472261) (lf 878307490654584856) (lf 9463472261) (lf 9463472261)) (node (lf 11879686309) (lf 8264925063722461151272) (lf 11879686309) (lf 11879686309)) (node (lf 16040714439) (lf 1071978764487606323) (lf 16040714439) (lf 16040714439)) (lf 16712114357)) (node (node (lf 927828394321764486) (lf 107215269199936) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 864788446912544936) (lf 963875880890449984) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087579) (lf 999873892657643528) (lf 6376087579) (lf 6376087579)) (lf 70927023841377)) (node (node (lf 981871590655615122) (lf 1144000076923781148) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9150449853405299277976) (lf 891787497708085256) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15369789637) (lf 8707655914397899292686) (lf 15369789637) (lf 15369789637)) (lf 3309863)) (node (node (lf 88255274378863047984037892) (lf 9298167903037351002136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 1062947928685772826) (lf 565315) (lf 565315)) (node (lf 139104127639781) (lf 7305793455477668479024) (lf 139104127639781) (lf 139104127639781)) (lf 3277151))) (node (node (node (lf 9597689991) (lf 1116999920441557020) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 9298167911833444024360) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698586323) (lf 6051162634893771505672) (lf 14698586323) (lf 14698586323)) (lf 2039929)) (node (node (lf 1237139) (lf 136352529055816) (lf 1237139) (lf 1237139)) (node (lf 11363716797751741530148) (lf 1117015860944044104) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1567305452923551772) (lf 7305604284502109274124) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70926620958785)) (node (node (lf 2080563215) (lf 1135001673762045996) (lf 2080563215) (lf 2080563215)) (node (lf 12550840493) (lf 806222408020246540) (lf 12550840493) (lf 12550840493)) (node (lf 13208400238163494748198) (lf 1071934785230585870) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3522869)) (node (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 1062939679999754276) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324271) (lf 8707755023276515573828) (lf 69826438324271) (lf 69826438324271)) (lf 3342701))) (node (node (node (lf 9740205152083657170950) (lf 1135014319756378152) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745419407) (lf 1008900882047959084) (lf 11745419407) (lf 11745419407)) (node (lf 12618104422856248672278) (lf 6051225685288554807304) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980599019)) (node (node (lf 5838725143) (lf 1117015865977405536) (lf 5838725143) (lf 5838725143)) (node (lf 1515671) (lf 9298185950421209350228) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 8781442889593360089100) (lf 140202833862815) (lf 140202833862815)) (lf 3293449)) (node (node (lf 999903581552459918) (lf 123154966904928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1135012671697354924) (lf 1071955127001006092) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 136354878750888) (lf 8707745992987516633114) (lf 136354878750888) (lf 136354878750888)) (lf 3227973)) (node (node (lf 22542605918217) (lf 9150593952646429409308) (lf 22542605918217) (lf 22542605918217)) (node (lf 876623) (lf 1112518862144634928) (lf 876623) (lf 876623)) (node (lf 62129856946225) (lf 1062971566440939614) (lf 62129856946225) (lf 62129856946225)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 10920724719606218145800) (lf 9372062967922403770396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1679555) (lf 96765614153776) (lf 1679555) (lf 1679555)) (lf 2023669)) (node (node (lf 756683911430455428) (lf 107213927022636) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 864786793483468846) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967038151) (lf 8707556831907562078216) (lf 14967038151) (lf 14967038151)) (lf 17114816699)) (node (node (lf 10671546515) (lf 1117018065000661092) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 1117015860944175200) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194654) (lf 8781532961585907662860) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260685)) (node (node (lf 4362330137) (lf 139647641436272) (lf 4362330137) (lf 4362330137)) (node (lf 4362592315) (lf 135799082319884) (lf 4362592315) (lf 4362592315)) (node (lf 1925227) (lf 8781541976481743814682) (lf 1925227) (lf 1925227)) (lf 3211591))) (node (node (node (lf 1335443) (lf 116561319952468) (lf 1335443) (lf 1335443)) (node (lf 15772115119) (lf 1116979577060130846) (lf 15772115119) (lf 15772115119)) (node (lf 6375989319) (lf 999907980940656710) (lf 6375989319) (lf 6375989319)) (lf 8121131093)) (node (node (lf 918828892453707908) (lf 1008913530995081268) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11216124835161333678124) (lf 1144016568389795898) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123159665344664) (lf 7305793433487435923464) (lf 123159665344664) (lf 123159665344664)) (lf 115457138711701987074490430)) (node (node (lf 1269787) (lf 864774701003046936) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 693629112828510216) (lf 8120639529) (lf 8120639529)) (node (lf 8634112179769926238370) (lf 8191048001141289992206) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195163)) (node (node (lf 15235063971) (lf 9371729699350954491928) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 78073916481550) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930667) (lf 882795695508586532) (lf 68727060930667) (lf 68727060930667)) (lf 3424599))) (node (node (node (lf 11074117765) (lf 1135014318682636312) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 8412580081105698816040) (lf 11611185293) (lf 11611185293)) (node (lf 15101190289) (lf 135804585246814) (lf 15101190289) (lf 15101190289)) (lf 16443547829)) (node (node (lf 9731956877) (lf 1035935129564659776) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 9371954901322555981888) (lf 1466419) (lf 1466419)) (node (lf 16846119067) (lf 6051171644292049518604) (lf 16846119067) (lf 16846119067)) (lf 70927023743073)) (node (node (lf 237595) (lf 864783497096069160) (lf 237595) (lf 237595)) (node (lf 1564859) (lf 1112511162878771208) (lf 1564859) (lf 1564859)) (node (lf 15906676901) (lf 8781532962685419290638) (lf 15906676901) (lf 15906676901)) (lf 3359023)) (node (node (lf 125906229436579) (lf 6641539521041959993372) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 98416626499610) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598572) (lf 8191246178216592326704) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3391845))) (node (node (node (lf 11208351879) (lf 878307491057238046) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585039) (lf 9298275998224501112872) (lf 61027123585039) (lf 61027123585039)) (node (lf 5704933445) (lf 8707493781512778776584) (lf 5704933445) (lf 5704933445)) (lf 16712114361)) (node (node (lf 10537345157) (lf 1008922877850550356) (lf 10537345157) (lf 10537345157)) (node (lf 12416622757) (lf 126451354222664) (lf 12416622757) (lf 12416622757)) (node (lf 69825364451359) (lf 6493992581253686394892) (lf 69825364451359) (lf 69825364451359)) (lf 3162371)) (node (node (lf 52228882915343) (lf 105562780860480) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980074653) (lf 806241099718197260) (lf 16980074653) (lf 16980074653)) (node (lf 16040911047) (lf 8707601877799440515098) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 88859811084653856798556166) (lf 783712101901647900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 135800692932644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110621361578709332299202606) (lf 999906878006476868) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3309935)))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 11342766217) (lf 774706002158518302) (lf 11342766217) (lf 11342766217)) (node (lf 1794255) (lf 999906881429028932) (lf 1794255) (lf 1794255)) (lf 2007219)) (node (node (lf 106507) (lf 1116999921515298860) (lf 106507) (lf 106507)) (node (lf 26941189365801) (lf 95665028399150) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 7231862342004387381256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615725)) (node (node (lf 14429642887) (lf 1135033563021803622) (lf 14429642887) (lf 14429642887)) (node (lf 2023591) (lf 9372063005305799114848) (lf 2023591) (lf 2023591)) (node (lf 1843297) (lf 8781541968785162420236) (lf 1843297) (lf 1843297)) (lf 3211535)) (node (node (lf 6509797401) (lf 5829873772398985314328) (lf 6509797401) (lf 6509797401)) (node (lf 4228341791) (lf 1112496869630050318) (lf 4228341791) (lf 4228341791)) (node (lf 8255299691) (lf 999883788262293530) (lf 8255299691) (lf 8255299691)) (lf 3342663))) (node (node (node (lf 1089541) (lf 126456924602470) (lf 1089541) (lf 1089541)) (node (lf 128655344107682) (lf 1144001175227334686) (lf 128655344107682) (lf 128655344107682)) (node (lf 6375989263) (lf 1071965570347876403) (lf 6375989263) (lf 6375989263)) (lf 8389566517)) (node (node (lf 9961593105863866925062) (lf 1116999922052169780) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751783081) (lf 1026926274868215872) (lf 106114751783081) (lf 106114751783081)) (node (lf 136354475966616) (lf 882780302345797640) (lf 136354475966616) (lf 136354475966616)) (lf 1148555360443678942)) (node (node (lf 85232590831888008332066826) (lf 774704907478728732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 738665113665699848) (lf 16711622837) (lf 16711622837)) (node (lf 55531981545509) (lf 7231862345302922264590) (lf 55531981545509) (lf 55531981545509)) (lf 3211553)) (node (node (lf 55528088969251) (lf 9298023787849274884120) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592305) (lf 806241100657721370) (lf 4362592305) (lf 4362592305)) (node (lf 68727060930605) (lf 891802894763343908) (lf 68727060930605) (lf 68727060930605)) (lf 3195229))) (node (node (node (lf 13221798021) (lf 878297595318222876) (lf 13221798021) (lf 13221798021)) (node (lf 15906218125) (lf 9371810772940340330536) (lf 15906218125) (lf 15906218125)) (node (lf 13826097296) (lf 129750962896947) (lf 13826097296) (lf 13826097296)) (lf 1040503)) (node (node (lf 11879456909) (lf 1144021520621748288) (lf 11879456909) (lf 11879456909)) (node (lf 417811) (lf 1135012667536048192) (lf 417811) (lf 417811)) (node (lf 8389353557) (lf 8190993956846249820172) (lf 8389353557) (lf 8389353557)) (lf 70926889590881)) (node (node (lf 10537361549) (lf 1134999474738790440) (lf 10537361549) (lf 10537361549)) (node (lf 16845856923) (lf 1112518859460280328) (lf 16845856923) (lf 16845856923)) (node (lf 134706081079461) (lf 8781541969884674048014) (lf 134706081079461) (lf 134706081079461)) (lf 3244337)) (node (node (lf 125906229436549) (lf 9150296715071022415900) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953868501719538221060) (lf 882803944261713956) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1135037413527748780) (lf 8707863098672456384560) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 878300894658461736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819243183) (lf 6862999537914772619308) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 6051171642093026263048) (lf 1745107) (lf 1745107)) (lf 8523849851)) (node (node (lf 954848893111255172) (lf 1144030862041055243) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 2007221) (lf 139646433361992) (lf 2007221) (lf 2007221)) (node (lf 105785658228184424664186910) (lf 8707601870102859120652) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3514795)) (node (node (lf 122606218076303) (lf 123154966773832) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953428125) (lf 891811141905858572) (lf 12953428125) (lf 12953428125)) (node (lf 131407143297191) (lf 7305703371390492999706) (lf 131407143297191) (lf 131407143297191)) (lf 3440955)) (node (node (lf 11745419427) (lf 8265006121918684200988) (lf 11745419427) (lf 11745419427)) (node (lf 1035941177349128326) (lf 1112496871911751728) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1144045712696983758) (lf 8707863110767084290118) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 810734801861902366) (lf 12416524453) (lf 12416524453)) (node (lf 1925339) (lf 1112518863486812228) (lf 1925339) (lf 1925339)) (lf 2056419)) (node (node (lf 1206980094170578948) (lf 1026927929101942830) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62125695688745) (lf 1008901981559586862) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711950551) (lf 8781388844198808289288) (lf 16711950551) (lf 16711950551)) (lf 16980599021)) (node (node (lf 3825410057) (lf 139651063988336) (lf 3825410057) (lf 3825410057)) (node (lf 4362543157) (lf 1144052852273938544) (lf 4362543157) (lf 4362543157)) (node (lf 1056865) (lf 999876091680899084) (lf 1056865) (lf 1056865)) (lf 3326223)) (node (node (lf 1297089471254331416) (lf 711652308840333336) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8523341855) (lf 1062927584633184270) (lf 8523341855) (lf 8523341855)) (node (lf 1941739) (lf 7231916400593078714404) (lf 1941739) (lf 1941739)) (lf 3162443))) (node (node (node (lf 2483134469) (lf 139651064135806) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 9150359772062875484200) (lf 59926672416805) (lf 59926672416805)) (node (lf 1958095) (lf 135802974634054) (lf 1958095) (lf 1958095)) (lf 16980582645)) (node (node (lf 96216999387271) (lf 107214866874426) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318390276241) (lf 1135012667535720512) (lf 97318390276241) (lf 97318390276241)) (node (lf 1007707) (lf 891787501600555016) (lf 1007707) (lf 1007707)) (lf 9408965512754617893054)) (node (node (lf 102815008792731) (lf 1008892088102420508) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 1112485874110955528) (lf 12416524441) (lf 12416524441)) (node (lf 13134604257418382426148) (lf 7231916388498450808846) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3227941)) (node (node (lf 55528894341157) (lf 1143997876692123672) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575601) (lf 999897533902471194) (lf 12953575601) (lf 12953575601)) (node (lf 13429788193594314407980) (lf 8781713118765142343716) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342685))) (node (node (node (lf 4764803079) (lf 1008913529384468508) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 1144006672785145896) (lf 15906218149) (lf 15906218149)) (node (lf 5839167571) (lf 130853897240686) (lf 5839167571) (lf 5839167571)) (lf 2089207)) (node (node (lf 1812127763) (lf 125357412614216) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 9372081002112122585152) (lf 1466515) (lf 1466515)) (node (lf 8389402653) (lf 6051225687487578062860) (lf 8389402653) (lf 8389402653)) (lf 70926889394241)) (node (node (lf 2080595983) (lf 1026915282704957484) (lf 2080595983) (lf 2080595983)) (node (lf 12953542829) (lf 74775381041160) (lf 12953542829) (lf 12953542829)) (node (lf 61029808365639) (lf 999877191192526862) (lf 61029808365639) (lf 61029808365639)) (lf 3375413)) (node (node (lf 8412526037914533249156) (lf 7084306414808068325404) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 954875284410613892) (lf 999897534573559844) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929839) (lf 1062946277673500720) (lf 62129856929839) (lf 62129856929839)) (lf 3244397))) (node (node (node (lf 9740061028098481635332) (lf 1026927928699289640) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105015240155279) (lf 94565516771372) (lf 105015240155279) (lf 105015240155279)) (node (lf 2007253) (lf 8707502788712033533960) (lf 2007253) (lf 2007253)) (lf 8523833403)) (node (node (lf 954862087519273092) (lf 1144031966183538774) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1515699) (lf 8412724220483030745172) (lf 1515699) (lf 1515699)) (node (lf 140202833862875) (lf 7305703363693911605260) (lf 140202833862875) (lf 140202833862875)) (lf 3211529)) (node (node (lf 855771350710796430) (lf 138548129792072) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980025517) (lf 1062947927746248716) (lf 16980025517) (lf 16980025517)) (node (lf 16711999657) (lf 792718205402873882) (lf 16711999657) (lf 16711999657)) (lf 3547567)) (node (node (lf 15503515783) (lf 85769423749148) (lf 15503515783) (lf 15503515783)) (node (lf 180324806475844) (lf 999897535378866224) (lf 180324806475844) (lf 180324806475844)) (node (lf 1144045712428351662) (lf 1062958372301406278) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 3309953) (lf 1597573) (lf 1597573)) (node (lf 12416524425) (lf 864777997390446622) (lf 12416524425) (lf 12416524425)) (node (lf 1679501) (lf 107764153057348) (lf 1679501) (lf 1679501)) (lf 1728691)) (node (node (lf 95118293082253) (lf 878307492533633076) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 98963563282484) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101239449) (lf 8191147077034557440008) (lf 15101239449) (lf 15101239449)) (lf 70927023726687)) (node (node (lf 12416393353) (lf 1144052856904466556) (lf 12416393353) (lf 12416393353)) (node (lf 4362543145) (lf 135805658841139) (lf 4362543145) (lf 4362543145)) (node (lf 7181475939) (lf 6051225688587089690638) (lf 7181475939) (lf 7181475939)) (lf 3408153)) (node (node (lf 1335331) (lf 774702706307989528) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 1071955127135223822) (lf 17114341567) (lf 17114341567)) (node (lf 1925347) (lf 792723702961012772) (lf 1925347) (lf 1925347)) (lf 3342667))) (node (node (node (lf 1122437) (lf 107212584845336) (lf 1122437) (lf 1122437)) (node (lf 1450157) (lf 810740296735686696) (lf 1450157) (lf 1450157)) (node (lf 13893165199) (lf 1071978769118249054) (lf 13893165199) (lf 13893165199)) (lf 16980549861)) (node (node (lf 927837190414786694) (lf 954870336271843392) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 797232803100295312) (lf 8412724209487914467392) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14967070931) (lf 8781713103371979554824) (lf 14967070931) (lf 14967070931)) (lf 70927023841345)) (node (node (lf 981886983818403986) (lf 810734804009386014) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 891811141637423112) (lf 1531963) (lf 1531963)) (node (lf 15369789605) (lf 8781442890692871716878) (lf 15369789605) (lf 15369789605)) (lf 3375401)) (node (node (lf 88255274414891845003001860) (lf 1116976278525575192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 1062934182441615386) (lf 581699) (lf 581699)) (node (lf 139104127639725) (lf 8191237171017337569328) (lf 139104127639725) (lf 139104127639725)) (lf 3293535))) (node (node (node (lf 10134560903) (lf 1135014318951071772) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 9371954888128416448552) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698602707) (lf 6493884492663606050824) (lf 14698602707) (lf 14698602707)) (lf 1693423836756623476)) (node (node (lf 1269907) (lf 138546787188747) (lf 1269907) (lf 1269907)) (node (lf 1387172460663054386) (lf 1135030259721961544) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1567320846489042972) (lf 8191048000041778364428) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 70926084087873)) (node (node (lf 6375596055) (lf 1144008873016803372) (lf 6375596055) (lf 6375596055)) (node (lf 12550840477) (lf 1112467182681440268) (lf 12550840477) (lf 12550840477)) (node (lf 13208400242012120989734) (lf 6493992588950267789338) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359031)) (node (node (lf 2751782947) (lf 6862963500321660567580) (lf 2751782947) (lf 2751782947)) (node (lf 56630687899719) (lf 1112518861339328548) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291503) (lf 8781541999571487998020) (lf 69826438291503) (lf 69826438291503)) (lf 3162479))) (node (node (node (lf 9740205152083657170948) (lf 1144021519011135528) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040452263) (lf 1026915280557473836) (lf 16040452263) (lf 16040452263)) (node (lf 12618104419007622332438) (lf 6493947543058389352456) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980599003)) (node (node (lf 10268893331) (lf 1135030264486920288) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 1135023662652325972) (lf 2023609) (lf 2023609)) (node (lf 140202699612319) (lf 792710508821479436) (lf 140202699612319) (lf 140202699612319)) (lf 3326217)) (node (node (lf 999903581552427150) (lf 1135030261064368224) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1135012671697354908) (lf 1112519959240359948) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15436906664) (lf 8781532969282489057306) (lf 15436906664) (lf 15436906664)) (lf 3260741)) (node (node (lf 26940786663433) (lf 1116978477548830748) (lf 26940786663433) (lf 26940786663433)) (node (lf 745539) (lf 1071953475719815216) (lf 745539) (lf 745539)) (node (lf 70926084202545) (lf 1071978765695696990) (lf 70926084202545) (lf 70926084202545)) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 9372080982320913285148) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794253) (lf 135801498239024) (lf 1794253) (lf 1794253)) (lf 2056437)) (node (node (lf 756688309476966532) (lf 954870334929666092) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131404458745999) (lf 1008901980485648430) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038103) (lf 8781343808202534502408) (lf 14967038103) (lf 14967038103)) (lf 9372081034554964132026)) (node (node (lf 14429642899) (lf 1135032463510175844) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 1135030259722092640) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161129118) (lf 882782501369053196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293453)) (node (node (lf 6509813785) (lf 1135043455203901560) (lf 6509813785) (lf 6509813785)) (node (lf 4362592303) (lf 693632411363393550) (lf 4362592303) (lf 4362592303)) (node (lf 7449976939) (lf 891797397205205018) (lf 7449976939) (lf 7449976939)) (lf 3227975))) (node (node (node (lf 1597587) (lf 117660831580246) (lf 1597587) (lf 1597587)) (node (lf 102266259734690) (lf 1144001175227007006) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449731143) (lf 999907976914124870) (lf 7449731143) (lf 7449731143)) (lf 8121131061)) (node (node (lf 1171471) (lf 1026927929504596020) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678120) (lf 9298167921729048674362) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1117015867253227672) (lf 8191237149027105013768) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140204578824415)) (node (node (lf 32437673631771) (lf 1116976280136253464) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 806229004821676040) (lf 8120639513) (lf 8120639513)) (node (lf 1876069) (lf 8707556835206096961550) (lf 1876069) (lf 1876069)) (lf 3277083)) (node (node (lf 1368227) (lf 864774696171208728) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 135799216537614) (lf 17114325167) (lf 17114325167)) (node (lf 68726792478821) (lf 8191246171619522560036) (lf 68726792478821) (lf 68726792478821)) (lf 3473751))) (node (node (node (lf 13221601413) (lf 1144021517937393688) (lf 13221601413) (lf 13221601413)) (node (lf 15906218149) (lf 864783494948585512) (lf 15906218149) (lf 15906218149)) (node (lf 15101173905) (lf 1071986461069115443) (lf 15101173905) (lf 15101173905)) (lf 16443416757)) (node (node (lf 9731956873) (lf 107215269527616) (lf 9731956873) (lf 9731956873)) (node (lf 434227) (lf 1026926275673751616) (lf 434227) (lf 434227)) (node (lf 1126021967331868826) (lf 6493893502061884063756) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 70927023743041)) (node (node (lf 1946378253) (lf 92368640999464) (lf 1946378253) (lf 1946378253)) (node (lf 12819325083) (lf 1062924286098300936) (lf 12819325083) (lf 12819325083)) (node (lf 16443547845) (lf 882783600880680974) (lf 16443547845) (lf 16443547845)) (lf 3522863)) (node (node (lf 99517413531813) (lf 7084261378811794538524) (lf 99517413531813) (lf 99517413531813)) (node (lf 1859779) (lf 135800021843994) (lf 1859779) (lf 1859779)) (node (lf 1067481769849749676) (lf 8707755012281399296048) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3457381))) (node (node (node (lf 13355835527) (lf 963877533244899358) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567662002214) (lf 9372062974519473537064) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7852433477) (lf 8781280757807751200776) (lf 7852433477) (lf 7852433477)) (lf 16712114361)) (node (node (lf 12147990681) (lf 116561319690324) (lf 12147990681) (lf 12147990681)) (node (lf 134702591025317) (lf 1144040757645852744) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825364418591) (lf 7231862344203410636812) (lf 69825364418591) (lf 69825364418591)) (lf 3227907)) (node (node (lf 87421577519247) (lf 1116998270368809024) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953493677) (lf 1112485874379390988) (lf 12953493677) (lf 12953493677)) (node (lf 16040911015) (lf 8781388854094412939290) (lf 16040911015) (lf 16040911015)) (lf 3522871)) (node (node (lf 11342766243) (lf 783712104586002460) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768159698950) (lf 882802288551682096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773485231) (lf 8781713136357328388164) (lf 140203773485231) (lf 140203773485231)) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 97318121808009) (lf 8412490003615593103390) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925327) (lf 999906877402497092) (lf 1925327) (lf 1925327)) (lf 2056439)) (node (node (lf 122891) (lf 1135014320024813612) (lf 122891) (lf 122891)) (node (lf 35737416622125) (lf 1116988373153153070) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255893) (lf 7305649318299359805448) (lf 15101255893) (lf 15101255893)) (lf 8658067565)) (node (node (lf 7895918115861830975622) (lf 1144040762276560998) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 9372081019704308629600) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 891789700623810572) (lf 8657838175) (lf 8657838175)) (lf 3244303)) (node (node (lf 6510092317) (lf 7084252369413516525592) (lf 6510092317) (lf 6510092317)) (node (lf 8523341883) (lf 891811142040076302) (lf 8523341883) (lf 8523341883)) (node (lf 16040960235) (lf 8781713113267584204826) (lf 16040960235) (lf 16040960235)) (lf 3375433))) (node (node (node (lf 872488965) (lf 13087408240) (lf 872488965) (lf 872488965)) (node (lf 128655344124066) (lf 9372062969021915398174) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449731087) (lf 1071965574978715718) (lf 7449731087) (lf 7449731087)) (lf 7852564565)) (node (node (lf 9961593105864873598986) (lf 1135014320561684532) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524493969) (lf 1035933474257174592) (lf 97318524493969) (lf 97318524493969)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (lf 1148555360443678910)) (node (node (lf 85232590957989897477251082) (lf 837755302262030364) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526441) (lf 1112479277041090568) (lf 12953526441) (lf 12953526441)) (node (lf 64328745918533) (lf 7305649321597894688782) (lf 64328745918533) (lf 64328745918533)) (lf 3277089)) (node (node (lf 29140078370853) (lf 9371810764144247308312) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362543153) (lf 882803943590625306) (lf 4362543153) (lf 4362543153)) (node (lf 68726792429613) (lf 8707863092075386617892) (lf 68726792429613) (lf 68726792429613)) (lf 3244381))) (node (node (node (lf 1105927) (lf 878307490923020316) (lf 1105927) (lf 1105927)) (node (lf 11879686309) (lf 1008898681950765096) (lf 11879686309) (lf 11879686309)) (node (lf 123159128408208) (lf 129754385612908) (lf 123159128408208) (lf 123159128408208)) (lf 974951)) (node (node (lf 11879456905) (lf 117660831105096) (lf 11879456905) (lf 11879456905)) (node (lf 1482931) (lf 1144019866925006912) (lf 1482931) (lf 1482931)) (node (lf 8389353501) (lf 8707502790911056789516) (lf 8389353501) (lf 8389353501)) (lf 70926889590849)) (node (node (lf 1286285) (lf 1144006673993547816) (lf 1286285) (lf 1286285)) (node (lf 12819325083) (lf 1071931485487259656) (lf 12819325083) (lf 12819325083)) (node (lf 134705543946405) (lf 891790800135438350) (lf 134705543946405) (lf 134705543946405)) (lf 3260721)) (node (node (lf 6641602578041397330052) (lf 9371657643955939688476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 1112496871106445348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 8781650074967428808752) (lf 1957999) (lf 1957999)) (lf 3539303))) (node (node (node (lf 1122313) (lf 878307491728326696) (lf 1122313) (lf 1122313)) (node (lf 11879702671) (lf 864785691287486508) (lf 11879702671) (lf 11879702671)) (node (lf 14295916741) (lf 6493893499862860808200) (lf 14295916741) (lf 14295916741)) (lf 8389615723)) (node (node (lf 954862087519273106) (lf 1144030866671910996) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16443154597) (lf 1135043453861691464) (lf 16443154597) (lf 16443154597)) (node (lf 105785658228184424664121374) (lf 8781388846397831544844) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3547567)) (node (node (lf 122608365592731) (lf 125353990062152) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980123821) (lf 1112497969007476748) (lf 16980123821) (lf 16980123821)) (node (lf 9076870067985174806694) (lf 8191147086930162090010) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 15503515811) (lf 864776897878818844) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575395639430) (lf 891811144321777712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1144045712696983726) (lf 8781650087062056714310) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 11342749833) (lf 837756396941819934) (lf 11342749833) (lf 11342749833)) (node (lf 1053962173398220994) (lf 1071964470836232243) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2056403)) (node (node (lf 1206988890263601156) (lf 107214061568046) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62126769446959) (lf 864790089333997620) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101255833) (lf 738665114269679624) (lf 15101255833) (lf 15101255833)) (lf 16980549869)) (node (node (lf 1261038683667218440) (lf 1135043458626453624) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825639465) (lf 9372081032898448162936) (lf 3825639465) (lf 3825639465)) (node (lf 1843423) (lf 8781713105571002810380) (lf 1843423) (lf 1843423)) (lf 3391763)) (node (node (lf 1297089473536049180) (lf 8264852997332330070040) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12953575611) (lf 1062947927880466446) (lf 12953575611) (lf 12953575611)) (node (lf 16040943843) (lf 7305703376888051138596) (lf 16040943843) (lf 16040943843)) (lf 3195211))) (node (node (node (lf 4630618117) (lf 878287699444989976) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 9371720700947792756776) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695887) (lf 1062971569863491678) (lf 1695887) (lf 1695887)) (lf 16712114405)) (node (node (lf 96217938927759) (lf 1135014320964337722) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751766673) (lf 1144019866924679232) (lf 106114751766673) (lf 106114751766673)) (node (lf 745499) (lf 8707863076682223829000) (lf 745499) (lf 745499)) (lf 70927023841401)) (node (node (lf 120409073901723) (lf 1116978479159509020) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 882803942382665736) (lf 16711622825) (lf 16711622825)) (node (lf 13134604253569890156580) (lf 7305703364793423233038) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3309861)) (node (node (lf 88253503491431971867082756) (lf 1008889886931681304) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624272048) (lf 1112511164086730778) (lf 106115624272048) (lf 106115624272048)) (node (lf 13429788191944845590572) (lf 1062939680603734052) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162463))) (node (node (node (lf 1543626759) (lf 1035935127148740636) (lf 1543626759) (lf 1543626759)) (node (lf 15906218125) (lf 1008898683024703528) (lf 15906218125) (lf 15906218125)) (node (lf 5704933395) (lf 5239505895649074839560) (lf 5704933395) (lf 5704933395)) (lf 2023655)) (node (node (lf 5570256915) (lf 126456924258376) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 1144030862041055304) (lf 1482805) (lf 1482805)) (node (lf 8389304349) (lf 6493947545257412608012) (lf 8389304349) (lf 8389304349)) (lf 70926621089889)) (node (node (lf 4228112411) (lf 94567664582700) (lf 4228112411) (lf 4228112411)) (node (lf 12953542813) (lf 98415418540040) (lf 12953542813) (lf 12953542813)) (node (lf 61029808136231) (lf 8781713106670514438158) (lf 61029808136231) (lf 61029808136231)) (lf 3391797)) (node (node (lf 8412526040113556504708) (lf 756690504137375772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 1062939679261089828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826572574823) (lf 1071953476928258096) (lf 69826572574823) (lf 69826572574823)) (lf 3260781))) (node (node (node (lf 9740205143286557491204) (lf 107213658914856) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131404458762415) (lf 1135001672419442732) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 8781289765007005958152) (lf 1761367) (lf 1761367)) (lf 8255266875)) (node (node (lf 2080579607) (lf 1026943873429831776) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 1008922872280514644) (lf 1564857) (lf 1564857)) (node (lf 123710025195679) (lf 8191147079233580695564) (lf 123710025195679) (lf 123710025195679)) (lf 3227913)) (node (node (lf 999886538786652302) (lf 139647641436232) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980025501) (lf 1112518859728715788) (lf 16980025501) (lf 16980025501)) (node (lf 16711983273) (lf 7305793443383040573466) (lf 16711983273) (lf 16711983273)) (lf 3178821)) (node (node (lf 8486285992611741450374) (lf 1144000075715379228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 180324806475784) (lf 1112511165563125808) (lf 180324806475784) (lf 180324806475784)) (node (lf 9372022478413690945710) (lf 1071965571556163654) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 107212853870620) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 9150449838557864919070) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906480325) (lf 107760730431556) (lf 15906480325) (lf 15906480325)) (lf 9224480056518695862450)) (node (node (lf 918820095555379332) (lf 107214463893556) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 62126769446953) (lf 1144013269854912564) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711852185) (lf 8707655911099364409352) (lf 16711852185) (lf 16711852185)) (lf 69826438225983)) (node (node (lf 1253513) (lf 756688309945958424) (lf 1253513) (lf 1253513)) (node (lf 4362543129) (lf 806221308240166920) (lf 4362543129) (lf 4362543129)) (node (lf 6778806307) (lf 6493947546356924235790) (lf 6778806307) (lf 6778806307)) (lf 3424537)) (node (node (lf 2617548835) (lf 783709905562746904) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 1112519959374577678) (lf 12819325103) (lf 12819325103)) (node (lf 2056427) (lf 7305793448880598712356) (lf 2056427) (lf 2056427)) (lf 3391829))) (node (node (node (lf 11074084997) (lf 1008913529116033048) (lf 11074084997) (lf 11074084997)) (node (lf 11879686285) (lf 864783492264230952) (lf 11879686285) (lf 11879686285)) (node (lf 16040845519) (lf 1071978765091717214) (lf 16040845519) (lf 16040845519)) (lf 16980549845)) (node (node (lf 927837191354318991) (lf 963877535526600768) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 864788446912544912) (lf 1008911877164236864) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16846151899) (lf 1062924287440945160) (lf 16846151899) (lf 16846151899)) (lf 70927023808625)) (node (node (lf 981886983952621714) (lf 86871082860574) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1414197357364863026) (lf 999873890375589896) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 125909316706469) (lf 792711608333107214) (lf 125909316706469) (lf 125909316706469)) (lf 3408169)) (node (node (lf 88255274414894044026257412) (lf 1134990677303492632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 1071941381091909658) (lf 680003) (lf 680003)) (node (lf 139104127590605) (lf 8707746005082144538672) (lf 139104127590605) (lf 139104127590605)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 1144021518205829148) (lf 11208302727) (lf 11208302727)) (node (lf 61027123601455) (lf 1116985074618597416) (lf 61027123601455) (lf 61027123601455)) (node (lf 14430134419) (lf 7231754255613330292744) (lf 14430134419) (lf 14430134419)) (lf 13872528070710259515448)) (node (node (lf 1728659) (lf 138551552344136) (lf 1728659) (lf 1728659)) (node (lf 11363716797751741530148) (lf 1144037459110920264) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1567320846086340636) (lf 8707556834106585333772) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 116061638510497148122693696)) (node (node (lf 4228112399) (lf 105562780532800) (lf 4228112399) (lf 4228112399)) (node (lf 16980074677) (lf 806229005090111500) (lf 16980074677) (lf 16980074677)) (node (lf 16040911075) (lf 7231862351899992031258) (lf 16040911075) (lf 16040911075)) (lf 3408183)) (node (node (lf 3154452519) (lf 774704902646890524) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768226848834) (lf 1071946878650048548) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110621361578709332567834702) (lf 891820486949388356) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3211631))) (node (node (node (lf 92918464454791) (lf 878297596391964716) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819226767) (lf 810743595270570030) (lf 12819226767) (lf 12819226767)) (node (lf 12618104422856248573974) (lf 7231817306008113594376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980598971)) (node (node (lf 10671562903) (lf 1144037459110920203) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 1144030862041284692) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 7305793435686459179020) (lf 140202699579551) (lf 140202699579551)) (lf 3178765)) (node (node (lf 2080612377) (lf 1035953268285292644) (lf 2080612377) (lf 2080612377)) (node (lf 1135012671697289372) (lf 76974404296716) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 136354878750888) (lf 882790197950447642) (lf 136354878750888) (lf 136354878750888)) (lf 3293509)) (node (node (lf 26940786647049) (lf 1134992876326748188) (lf 26940786647049) (lf 26940786647049)) (node (lf 876635) (lf 1071955129416925232) (lf 876635) (lf 876635)) (node (lf 70926084186161) (lf 1071986462277091436) (lf 70926084186161) (lf 70926084186161)) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 11342766245) (lf 756691603649003550) (lf 11342766245) (lf 11342766245)) (node (lf 1925325) (lf 891820490371940420) (lf 1925325) (lf 1925325)) (lf 2007267)) (node (node (lf 756688309946753158) (lf 1026927928967725100) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8781505959783715618958) (lf 1026916379263565870) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430036119) (lf 693629117995892744) (lf 14430036119) (lf 14430036119)) (lf 2072701)) (node (node (lf 10671546503) (lf 1144039662764933220) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 1144037459111051360) (lf 2023615) (lf 2023615)) (node (lf 9371954918370892693662) (lf 8191246158425383026700) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326221)) (node (node (lf 6510092319) (lf 1144050654458658936) (lf 6510092319) (lf 6510092319)) (node (lf 8523358271) (lf 806241099852414990) (lf 8523358271) (lf 8523358271)) (node (lf 8255283307) (lf 8707863086577828479002) (lf 8255283307) (lf 8255283307)) (lf 3260743))) (node (node (node (lf 1597603) (lf 123154966773827) (lf 1597603) (lf 1597603)) (node (lf 128654538801314) (lf 1008893185466564638) (lf 128654538801314) (lf 128654538801314)) (node (lf 5302181903) (lf 1062958375723958342) (lf 5302181903) (lf 5302181903)) (lf 8389566565)) (node (node (lf 9961448981879698046982) (lf 1035935128759353396) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11216124835161333661736) (lf 954868679756546112) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 136353804877976) (lf 8707745983091911983112) (lf 136353804877976) (lf 136353804877976)) (lf 140204578693311)) (node (node (lf 32437673615379) (lf 1134990678645768216) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953526453) (lf 738665109102297096) (lf 12953526453) (lf 12953526453)) (node (lf 59930162520133) (lf 8781343811501069385742) (lf 59930162520133) (lf 59930162520133)) (lf 3326235)) (node (node (lf 1859747) (lf 8265006119719660945432) (lf 1859747) (lf 1859747)) (node (lf 17114325151) (lf 738675004706947098) (lf 17114325151) (lf 17114325151)) (node (lf 68727060930661) (lf 8707755005684329529380) (lf 68727060930661) (lf 68727060930661)) (lf 3490135))) (node (node (node (lf 1351813) (lf 878288799225069596) (lf 1351813) (lf 1351813)) (node (lf 1417357) (lf 9150449844055423057960) (lf 1417357) (lf 1417357)) (node (lf 15034073292) (lf 1071986465699643500) (lf 15034073292) (lf 15034073292)) (lf 9298276040562678857908)) (node (node (lf 11879456911) (lf 1116999922857476160) (lf 11879456911) (lf 11879456911)) (node (lf 483379) (lf 1035933474928508992) (lf 483379) (lf 483379)) (node (lf 6510305365) (lf 7231763265011608305676) (lf 6510305365) (lf 6510305365)) (lf 70927023611969)) (node (node (lf 237581) (lf 1008898685172187176) (lf 237581) (lf 237581)) (node (lf 1532059) (lf 1062947927477813256) (lf 1532059) (lf 1532059)) (node (lf 16443547813) (lf 8191246159524894654478) (lf 16443547813) (lf 16443547813)) (lf 3178801)) (node (node (lf 95119098552453) (lf 711654507863588892) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 792723697793630244) (lf 1613893) (lf 1613893)) (node (lf 1135037413930401964) (lf 8781541988576371720240) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3359079))) (node (node (node (lf 13355901063) (lf 1135014319085289502) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 9372080988917983051816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1531287650685304900) (lf 630578723212591112) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 2039993)) (node (node (lf 14295474329) (lf 1117009268907638868) (lf 14295474329) (lf 14295474329)) (node (lf 1482917) (lf 136347495825480) (lf 1482917) (lf 1482917)) (node (lf 105785658228184424664186958) (lf 7305649320498383061004) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3252619)) (node (node (lf 122606218076311) (lf 1135012668878323776) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953493661) (lf 882803942651101196) (lf 12953493661) (lf 12953493661)) (node (lf 15503777959) (lf 738675009874329626) (lf 15503777959) (lf 15503777959)) (lf 3359035)) (node (node (lf 11745435815) (lf 6862999529118679597084) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575865442498) (lf 882803945067020336) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 140203773452463) (lf 1062957272789778500) (lf 140203773452463) (lf 140203773452463)) (lf 3441009)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 7084360459103108497438) (lf 11879653541) (lf 11879653541)) (node (lf 1794243) (lf 1112511166905303108) (lf 1794243) (lf 1794243)) (lf 2023651)) (node (node (lf 221195) (lf 107214061240366) (lf 221195) (lf 221195)) (node (lf 62125695688749) (lf 1135002771931070510) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711868629) (lf 8191093033839028895752) (lf 16711868629) (lf 16711868629)) (lf 8389566573)) (node (node (lf 1253401) (lf 136352529055856) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 1135043453861691504) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 794719) (lf 8707863078881247084556) (lf 794719) (lf 794719)) (lf 3260687)) (node (node (lf 6510092313) (lf 8264843990133075312664) (lf 6510092313) (lf 6510092313)) (node (lf 4228243487) (lf 999897533097164814) (lf 4228243487) (lf 4228243487)) (node (lf 15906726115) (lf 1062934183045595162) (lf 15906726115) (lf 15906726115)) (lf 3457353))) (node (node (node (lf 2483101701) (lf 136352529252472) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 7084324435803647606824) (lf 1417261) (lf 1417261)) (node (lf 1695943) (lf 1112519963132674118) (lf 1695943) (lf 1695943)) (lf 7852564533)) (node (node (lf 81605370723245044522893318) (lf 1144021519816441908) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 106114751783057) (lf 105560633049152) (lf 106114751783057) (lf 106114751783057)) (node (lf 778331) (lf 8707754990291166740488) (lf 778331) (lf 778331)) (lf 1148555360443547838)) (node (node (lf 85232590957988797898440714) (lf 864776900026302492) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526425) (lf 792708304630841352) (lf 12953526425) (lf 12953526425)) (node (lf 59930162274341) (lf 8707601871202370748430) (lf 59930162274341) (lf 59930162274341)) (lf 3326241)) (node (node (lf 55528357437477) (lf 1008889885857742872) (lf 55528357437477) (lf 55528357437477)) (node (lf 8657575985) (lf 891797393312735258) (lf 8657575985) (lf 8657575985)) (node (lf 13429788193594314408036) (lf 8781650068370359042084) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277149))) (node (node (node (lf 1006706695) (lf 107212853280796) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577765) (lf 92366493515816) (lf 130304007577765) (lf 130304007577765)) (node (lf 15034073232) (lf 129750962987116) (lf 15034073232) (lf 15034073232)) (lf 974935)) (node (node (lf 792713258540826760) (lf 123151745351691) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1532083) (lf 9298276011418640646208) (lf 1532083) (lf 1532083)) (node (lf 8389402709) (lf 8781289767206029213708) (lf 8389402709) (lf 8389402709)) (lf 70926889525345)) (node (node (lf 1302559) (lf 864785696119324716) (lf 1302559) (lf 1302559)) (node (lf 16845856923) (lf 1071955126732570632) (lf 16845856923) (lf 16845856923)) (node (lf 9003074083391570215076) (lf 8707863079980758712334) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309873)) (node (node (lf 8412526040113757855906) (lf 6346436651858344083484) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910645915652) (lf 891802890870874148) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856929895) (lf 999895882890199088) (lf 62129856929895) (lf 62129856929895)) (lf 3178861))) (node (node (node (lf 40134925950983) (lf 107213658587176) (lf 40134925950983) (lf 40134925950983)) (node (lf 16040468655) (lf 864785693971841068) (lf 16040468655) (lf 16040468655)) (node (lf 16443416773) (lf 7231763262812585050120) (lf 16443416773) (lf 16443416773)) (lf 8389615707)) (node (node (lf 954862087250788484) (lf 117660831318102) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 516135) (lf 1144050653250650184) (lf 516135) (lf 516135)) (node (lf 105785658228184424395685918) (lf 738667313292935180) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3383707)) (node (node (lf 122606218043535) (lf 9664593992) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980123805) (lf 999897532962947084) (lf 16980123805) (lf 16980123805)) (node (lf 16711999717) (lf 8707655920994969059354) (lf 16711999717) (lf 16711999717)) (lf 3350935)) (node (node (lf 11745419399) (lf 9150449837458353291292) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489704943750) (lf 1112497971423395888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1076488969238724782) (lf 999907977518104646) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3178881) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 864777994706092062) (lf 12416589993) (lf 12416589993)) (node (lf 1679557) (lf 1071964475467087940) (lf 1679557) (lf 1679557)) (lf 2056371)) (node (node (lf 1206988891270258698) (lf 1116999921649516590) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35737416605737) (lf 864790092018352180) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711868569) (lf 7231916385199915925512) (lf 16711868569) (lf 16711868569)) (lf 139105000128748)) (node (node (lf 10268893321) (lf 1144050657881211000) (lf 10268893321) (lf 10268893321)) (node (lf 3825639449) (lf 135799215906830) (lf 3825639449) (lf 3825639449)) (node (lf 1859683) (lf 1062926486464200716) (lf 1859683) (lf 1859683)) (lf 3490067)) (node (node (lf 1297089473536049176) (lf 8264898033328603856920) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12953575599) (lf 1062927585371848718) (lf 12953575599) (lf 12953575599)) (node (lf 16846282987) (lf 8191147092427720228900) (lf 16846282987) (lf 16846282987)) (lf 3260747))) (node (node (node (lf 4630814725) (lf 878300893584719896) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 783718698971414568) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 1062971565836959838) (lf 14966972615) (lf 14966972615)) (lf 16712114389)) (node (node (lf 113810124972175) (lf 1144021520219095098) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751733905) (lf 954868681635692608) (lf 106114751733905) (lf 106114751733905)) (node (lf 8255168603) (lf 8781650052977196253192) (lf 8255168603) (lf 8255168603)) (lf 70927023841393)) (node (node (lf 837756402579759250) (lf 1134992877669023772) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 1112496869227397128) (lf 16711622809) (lf 16711622809)) (node (lf 15906676963) (lf 8191147080333092323342) (lf 15906676963) (lf 15906676963)) (lf 3326245)) (node (node (lf 88255274414894044227608610) (lf 9150593950447406153752) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1597507) (lf 1062934181702950938) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314358828) (lf 1071946879858491428) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211615))) (node (node (node (lf 4764852231) (lf 107212853608476) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 9150593959243499175976) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 5682227753418909384712) (lf 14430150867) (lf 14430150867)) (lf 2023639)) (node (node (lf 10109185075051814371347) (lf 13087146056) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1387139475112869924) (lf 123152819290184) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1567320846489043028) (lf 7231817308207136849932) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70926621089857)) (node (node (lf 6375596059) (lf 1116987275252531244) (lf 6375596059) (lf 6375596059)) (node (lf 16980123835) (lf 135798813884424) (lf 16980123835) (lf 16980123835)) (node (lf 13208400242012121219110) (lf 1062927585975828494) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473717)) (node (node (lf 8412526040113757855876) (lf 756690506821730332) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 1062947929356861476) (lf 1630279) (lf 1630279)) (node (lf 62129856897071) (lf 8191246189211708604484) (lf 62129856897071) (lf 62129856897071)) (lf 3309933))) (node (node (node (lf 9740205152082650513412) (lf 1116999921246863400) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221903) (lf 1144008871808401452) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 639585922467348488) (lf 52232641372183) (lf 52232641372183)) (lf 17114833147)) (node (node (lf 5838675991) (lf 123158389456992) (lf 5838675991) (lf 5838675991)) (node (lf 1515687) (lf 9298167936022699835476) (lf 1515687) (lf 1515687)) (node (lf 140202833862871) (lf 8707655913298387664908) (lf 140202833862871) (lf 140202833862871)) (lf 3260681)) (node (node (lf 999903581552459926) (lf 1026938372449140822) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16979959965) (lf 1071933684510515212) (lf 16979959965) (lf 16979959965)) (node (lf 16644882660) (lf 8191237158922709663770) (lf 16644882660) (lf 16644882660)) (lf 3195205)) (node (node (lf 1384489) (lf 1008892085954936860) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 1062947930162167856) (lf 745551) (lf 745551)) (node (lf 70926084202605) (lf 8781713150650979549278) (lf 70926084202605) (lf 70926084202605)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 107213927612460) (lf 1335431) (lf 1335431)) (node (lf 12550774947) (lf 1008893184392626206) (lf 12550774947) (lf 12550774947)) (node (lf 13758931085) (lf 135802840416324) (lf 13758931085) (lf 13758931085)) (lf 8389599349)) (node (node (lf 918828891648401540) (lf 954870335466537012) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11215908654132681343016) (lf 1008905280094470196) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711950489) (lf 8781442887394336833544) (lf 16711950489) (lf 16711950489)) (lf 115457138711704186634747966)) (node (node (lf 1515673) (lf 774702708455473176) (lf 1515673) (lf 1515673)) (node (lf 8120705081) (lf 1112466082901360648) (lf 8120705081) (lf 8120705081)) (node (lf 7181492323) (lf 7231817309306648477710) (lf 7181492323) (lf 7181492323)) (lf 3490073)) (node (node (lf 11208532131) (lf 9150368770466037219352) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 78073915924494) (lf 12819325087) (lf 12819325087)) (node (lf 1941613) (lf 8191237164420267802660) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 107212585173016) (lf 13221568645) (lf 13221568645)) (node (lf 15906250925) (lf 7822284270745919422504) (lf 15906250925) (lf 15906250925)) (node (lf 14966972559) (lf 1112519964743286878) (lf 14966972559) (lf 14966972559)) (lf 16980549813)) (node (node (lf 927837191354310790) (lf 1008913531800387648) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 864788446912512144) (lf 9150593972437638709312) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14967070875) (lf 1071931486695702536) (lf 14967070875) (lf 14967070875)) (lf 70927023808609)) (node (node (lf 1286173) (lf 1116979578671136798) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957909018) (lf 999897532694511624) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443613413) (lf 8191237152325639897102) (lf 16443613413) (lf 16443613413)) (lf 3424553)) (node (node (lf 88255274414894044227608580) (lf 1143997876692451352) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1614019) (lf 1071955127940530202) (lf 1614019) (lf 1614019)) (node (lf 139104127590573) (lf 8781532981377116962864) (lf 139104127590573) (lf 139104127590573)) (lf 3342687))) (node (node (node (lf 13355786375) (lf 878300893987373086) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 1134999473396514856) (lf 61026184060943) (lf 61026184060943)) (node (lf 8043744303020015894674) (lf 7305541231908302716936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693419988264583224)) (node (node (lf 14161240211) (lf 139646433034251) (lf 14161240211) (lf 14161240211)) (node (lf 12416622757) (lf 1135032458745249864) (lf 12416622757) (lf 12416622757)) (node (lf 1567320846488993820) (lf 8781343810401557757964) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 116061638510494949099438144)) (node (node (lf 6375596047) (lf 1008911879311720512) (lf 6375596047) (lf 6375596047)) (node (lf 12550774941) (lf 1112473779751305228) (lf 12550774941) (lf 12550774941)) (node (lf 15504007367) (lf 7305649328194964455450) (lf 15504007367) (lf 15504007367)) (lf 3424567)) (node (node (lf 6912548903) (lf 8412490002516081475612) (lf 6912548903) (lf 6912548903)) (node (lf 98530627489893313900199942) (lf 98417297588260) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 8707863109667572662340) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260783))) (node (node (node (lf 92919001391241) (lf 878300894926897196) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040583343) (lf 837765193034842158) (lf 16040583343) (lf 16040583343)) (node (lf 14967038163) (lf 7305604282303086018568) (lf 14967038163) (lf 14967038163)) (lf 17114816747)) (node (node (lf 10268893319) (lf 1144037463741677664) (lf 10268893319) (lf 10268893319)) (node (lf 1466535) (lf 1026943867859796064) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194702) (lf 8191237151226128269324) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195149)) (node (node (lf 4362330141) (lf 136349106503792) (lf 4362330141) (lf 4362330141)) (node (lf 1135009372759752860) (lf 98415686975500) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 16644882600) (lf 8191246166121964421146) (lf 16644882600) (lf 16644882600)) (lf 3342661)) (node (node (lf 10920724719606218145828) (lf 1144000075715706908) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12175328519692063621130) (lf 96765613596720) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1657395039200706608) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p30253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122e32b848a9e5710d47954e79848a39e27c4c065087638f23efc7df0f731f843dc4f87847239da7c2c7770de53e0e11c81d09dcf083c0e84ea7807a3b9a3f1c4371d4d15163de87e28a7314e42a2861c9f031a6c2f04ee188823b827bfc04703a13df601a82370a5e1b9a7bdc67d04553dd602d8f749ef314940fb8f778aa215ea7bac05d061d3dce2c285e09c573b7c03a83211c5539fe73f81fe9ee3398c2d846fb8ede1bea044c475021e128a043c087002a02227b7c59904de089a7b6c0531dbd38c617886011c621d720ebc213061d073e0eb8019039d3dae19780e89ed30ca40744f6788b213127b2c165061d086e10d830e8ecb0bc43b987648e47201c3914f63804603ba7b0c4730c393c062cd8f009d330c3c0318279017d1eae74c87aa9ebf16042bf85210ad93d761df841707a53d6e37986ff900e1bfa7acc3af0d1a259a7abc3af0d1a2b2a7aac515088d3d4e23084aa9ea30efc02583d48f5f1ebc3f0877a9e9f007405c4f4d8d021aba7a5ca6314b21afc5334f4984fa0c3a7a3c2811c153d1628984da9e870a042cc82269e830b540774f3f8b3a187279ec1a104553cee2cc82288ea31dbc3a84f3988ae18723f6c7ed0c013cde00f81d09e6b007c0e64f23850216647914ef38d4a187203dc16b1de501e603d800100f13cce381872d03313cc606484489e5f030c22447a38ffe1e8a796c3c50b361052794c59d1e513cae02c80c501713ca62cd861c9e4f0a0477e472f8ede1cba792c5970b2a1872791c22d003e02fa790c33b04593c7e1df803f07a93c7600f822c8f3b0a8c0ca8257029e02fa38dc71b0f393c6e01284149e03069c116404380863c0278cc3c50c393c5e0d082249e2b06840e64f138a1a136a788c0ef1e1f0b540df4f0d85c603ba785c017027539a61218e689e1312fc09e4f0788c203ba782c059018a383a383c76f0e0d3c0e00f80ba9e03090c051472d8fc21cb277fc8070f553bf62cc85f09df7166420a4ef98502166473b4ef786763bd62cc822c9de7036c778c4bf02713bbe01680948a13195c32985089ddb10142008eeb8cae194c27f4ee982e20e9405f4ee7834200a2772c40708023b8e2b185ee9dc309dc05d46638cc6187276fc02d00ed3b76075836701dd1c963f087249db706841164ed9848206840e84ed79d9e025276ac5070f613b4e2018ed185a60b440144ecf9c2a16ca766c1fd03693b2e2b183ea9d930a0405d474f8f7a1d3a75dc0351d7537fe10d811b01091f5e0ef8dfe8a0f1ef43eb45038a0e102c2814e918ca60e8474846af8ca61aba384c709100a1bc23cdc79b07fd1bd63fb86f48fa31c2c19fc8070fa104961638125067d3b1e17c82f502e5203e408880e9d8b12e40b1812a9d870c141da4ec19d72025275fc70b0eef201c3bb4ebd8e421bf275dc09307963ae6383876f0efd3ade1b480e89d6b0c240b94eb38f0a1fdc3864eb18c9a37fa3b3c11d01011d5640887668dd31ba43aa82da9d5f14dc30e4ead81f2114c23d4eab9d3e0b6a754c3770b893a9e24185009d470e641da42d98c920c6416c479f874a17ba23cc6490c4611e432f8ea30f3d38ae0ff875985e238ac39d46ed8dda1d6216dc2c505b53a9632986770d553a8675081149d4720443fc48018646192440047418fd21d023b8c7710ffb1ffc3fe4ea18dd6200a400c2030cbe1d043f4880085b3197c16c8e9f9d261fea0bcc3a702e505d60ba830502f13a760c98e9b8dfe3a66403872a9d2f184c34b47eb87360ed238ec7ff0e391f2e3f487ca8e37202c38d46ef8dde1fac3004e959cfa1c62749c80b0ea93a4634186ae8eb71bbc3ad82f08e7f1ffc39f47c790221f1a747c2f11c561c62746c617061d3a2e33b861c9d131594187471f839a153a375c6eb0e3d3a1e16786530d061872742c11d01093a0e1c48e818ce20cf6163833c9cff1f1c408873a9cfb20443cf4e7b8cee1ab273cc5931cef06841134e75833e07d2739ca4b14821afc5234e7195862c1c36b8b0a9cdf2b2458786bb162139b606d81389cd70e6c3574e698086384a733c0410139399624183e89cc71f4c3bcc7f70ef111f6327847c87d70f041f54e61806608c404a8e5f8542397637f88070e91396e13785ee8dcf025438086e70ef20f3272cc7031caf1f843d74e55877214bc1e64e53877214bc01b83cc9ca318ec30e4e4f8b261052726c58d0829392e0d3861c8e6b1ef439a4e4989761872723c58d0b89391612f80aa9c8710d42254e118066384404ac08b012938fe0658e3e9c8300dc0fe83f100a601da055c08d015538fe11e8e129c7b09b405d4e3b803e006471cc219010538de26585b49c6b0cd410e4e33865e0ed2718c80b0fd91e0640287809c5f17e42d84e2d85e21d4c715c8110eb538a610680829c2f009c00c8e169c4f015c0554e25842a020a711c4191c4310cc2254e1f874e19dc0714e1d8dfa386e40287088e4320143904e198e46201c3854e17882e0f5270ac7d70f7a1c12709c41b013d38460dc87010e671fdc3994e0f886a02ea228c407081a1122227c44f0802114223cc45308f1038e32984f90d5d038607080e30051383632a81e9061d382e22080be9c13194c2f38e0783e215b2702c48b020212aa701c5190a6538061898217858a06cc16c4209842e08241874dff8a32155a0e3c1c1038e00a232dc6490cb5) (ReplayFast.packedGroup 6 0x740425089897e05ea3a8c7d30fb21bd4399875103720a9c004818900e5421e2c685f0a10b1c4c3cd50838062109c1f88ea71d7e0f327f1c5991fc5414e2169052a103047c0754f8587e200c47c2507f8d0e172283ec10f01dd41ee119858520e2410283ac0c1047a41d283cc6fb00ed41de0b780b8a0eb09b404f80bb080e007c1134f859c8214bc7c250738a421872823c4bd208d107e020841f1f3d41c6283875ea0df00dc29783cea0db015c21380a8a0d7121c1f450698f7e1c4c80a506789d2419623a83e8a0c7097c056506180be4152722c42d1c89417e346851309bd417618c8648a0b702bc12b8228a0b31e5c3d4505780ca41561e0865c87431a0c1d086aca0a7053c7535051873e04ea827c59d1f6d407e0af850f203d413672b83fea0973ed480a90498e261eca823c59d082941162ef85450e21410e0a98ea6a08314bc7175019829e39b2717c5851c5d086e105821a8243048480c503f88521d7281ec3c9118140ee1418285061d3d2613c8f48a07305bc0b8830e9f6b143c7da50378de61bfc7624f11821e01c478841c3838600a23b6c76d0c0140d617a8176a067055c25c812a9e1b047c786503180c2018c1874f6582d23d9273fc1df1cfe1f027d4c41d1f5140be20e8f9ea05b0d34187502b896a054c392812aa053046c7ba5027803e074a812c34d20470d3c3565021823e0464187501fa02a40760c9872d0e1d406e2a083d09d0b00ec7425019822e0c3a80bc069061d4056215815f0151404e23f845ea023015c2138153201f0504806c0a92017387404950098b0a175c2d84f8383423e0a803c04f00e940167f880929d670f8475980a8a007089c11581e720030e7414344218a1a135a125c42104953ffe2b1857a8497092c0514ffd8ace0fb27fdc23101293fe60d385229fdf3fbc713426984d2089a7fbc0e90c8a03aa764c4411d913fd606d87f69fe702547f8ceb907993fbe38586ff01293fb62c88feb8b1e18727f4c3e104ae3f9e2a885ee9e1f11841e48f0f01d93f962c8858f1f6d3f8e140822c9fc31d843db4fdf89860d3c09d4fdd847e17127dcc41d1f713f2e2158fca9fb712047ecc0dd08bd03ce1f08eb31c4d03b6079801701d93f5e11881fd1dde3d6c76f4fd583423dfa7e9c593047e089a7e8c4c10c393f3e3e487bd0a653f361188e411eb63bba7d7c70b0e1a1bfc3bb86f51f5e3bba7e5c16301513f262c985c49f8f09142e24fc58b2608fc0834fc38e161bfc04b4fc18cee1aca7dfc3a10d061aca757c53f1d5d3ef629987c50ec53eee200840d0b891ce63e587389f731504238c47107a114ee216853a9f6f11a4237861c825f12d40974fb5895e13627d9c77f1f631c1c0494faf806a0fc47b681af07993eb62a181d09f57150c2e24fa9807e3e7a7d3c6ff0125041e20e85410b89040e1878103020e00a27d2ce1b01511c96392870f01513e8e34685fd0b6d3e862b183e69f3f11c41e94f9d80be00a27cdc68d0bfa16ca7ccc48307cd3e167c283cc9f2f0fc41e5453b809e39120d1c1a30a753e5613785f09f271f0c3e44f9188ea0f927c7c26d01793e36257879a9f1712d409648158eda20527bec5650bdd3c9e1fe84da8a9b0064113453d8a7a153430e4f238ade17ba771c721096a04ac008875c8f13177c2a287889d97154434c85dc9d8b00b40494ebb8b323ab621c8ee29d4f013c0544e65846a3bba29dc53b0aba148a715c04f0155381620682269bff10ec03280be90370c3c0fac56503e9206610a80849023097c713480b82c61f5c403c007015120162c2825f0bc11ffe21d806501711fde02f83c11d4d1fd62208f228fe700b471547f181163aea373c0350dcd1fbe32b8e0485b3189416c47ed87723df23f4c03b1bfd1f863278eac8faf023c76247c18c9a1f5a32ec4371cc9156632685588ab719342ad45578c9a155a1e5c3b907950f3e1dc83ce879b0ee41e64341858e0d02324c6490cb9197e324865e88f7193c23d46a18c961a82351c64b0d451a7e325869e87cb0eec1f24131811e04c2094c08f025104be047812e825b023c09643dd87760f721f1c3bb07c50f861dd83e08257023c09540ad811a02b216bc2c505ad0b7616282dc814f023405340af811a02ba054c08d01510f7e1dd83de8127022c04940978116025a04cc08b01311e4e2208f268ee710e4765476d8ee61db23a2c7730e891dbe3ff87928e2f1ffc38b47378ede1cda393c76f0e4d1c4e3b787128ec3201c3b040d78f82035a3d3c7c10f4d1e463e087908f8b1fa43e2478f8fd21e3a3e1c80b0fd91b9640586e48f7b202c3e1476990161da23a1c8110e85078e3de81e28fb71ef440d47b58fc22062009c7f700251e163fb87848ebb20143ae46e3900a1b8a3ccc8050fb51e5e40287b48c031fd430047958fe618023c9c7ef0c011d8e3f8860087ff1e5c1ff47618f2a0ffa3afc79907fd1d763c983fe85e31d8c17847398ec20bc238bc75f05e11c563ae82f083c71ce40f140d78e2e035a372c71501ad004e37280128dc71b8c0094e27884e02347134e7b8ca639ea735c6531cd50fbe1e083ee87cf0f041f346ab8ca61aaa359c6530d651ab632986ac88bf0f0c22f43d3877e0f4a358c6530d61381e32a8e068adb19542b64e018c5e38021f6c3c107d90fa61e083e88a470f1429143d1877e0f421eac3bf07a9)) (q (ReplayFast.packedGroup 6 0x105c8eac42f0895474e24683e6a3a312341f451cf877612bc211875c87a314941e8501b883a406a8e6c593044d472e2159066a31b08bc113517582be10ac28784af22e945c6282902521e3036c09e50798906128a81fd0790efd3e96257903e902b03248c6469f80b23cac87891708be70e34339833d102a1a7a2f6c5f3081a17b274fcfa51d3e41728e4c0db026d17a624285008bcb17942f48414a19309bc86442db8c5e0b6a10bc62f042d471e0f085d71d613a063aa8e80a38b01c410151c383ba07fa8e0c62b05b53e9631282dc8d430e94358466b8d7619ac3504ec59f4a3b128b7c14322dd178621685e0a16b00d485a8eb920dd46fe0098094a37b0e9485c5163896a458c75e8096a06f00b4027903700ed46ee2929004a36f46dc095454d884e1532747ce8f022946e635785eaa36f0fdc05451b5901e1cea8d9c6f500e543c61d190f0a363104c86951af800604aa8d6c03b0ecd1f7e2f187df09cd45d68ba84e8a3571c4c3df51a9828e025a8d3c153028202b438586ff0e46024c001812885bf00f416f821103994696150831b0545468e0198ffaa34301c40c28aa8a33f0c3c7a48343044946760fe8231054d466e1a381368c630b6c318862b09b9434e0a490d280a30144039519980ca00a28cbc53b04be42428cac4831f41424684882a09cd3030c73445f5882217d28c9c3330439464621d80650ffe0fa40a7847509d1463e184821ca31b106c85f46e98e2a18bc374518b8b3217d28c4c4371f3117862f080aaa30f0d341125185880e08aa11ec2772185030611e80c082b301540ac80a8a307047404351818d3625d2277c42d02be1a6c27790149e6f005479b45e18e2215142f0517f884a0f823c4c4250f120f828bec03d1f0545ee21680aaa2f310bc8bbc05f07d545d63df8713015145ce25a8153025945c602c8e0e89df1c4438785450f7213b427783fd08ea17742a883e6a2df054c0ca872b0e521c8c70d80ad014e0fdc8b6c007025545ae17381cc9cef090473b516980ca1dca8b3c14900f54596102819f0399458e0a2812aa2c3094c2c99156a1531014854515f858e0e2c3b2455983be14642ac515d82be428a0aec15d1d4d44c61a382289e37130c1a58f1aa1d3109c87450758832112a7f4c7010dea1bf43c08053084a01d404483de9ea3091479e4e05882e3d422a6c0571c361e047f480aa81830304136854d013e005400c8e05017515361368401080e153483a50bf8a2a44c2798c039019210bc85f8f30a2b712d40a1812a9c2700e41238e12a2b300d41e54f93882e0f422c3c5190b0e3e4c7585067895e1e5c70d850f202a057c0269066a1d31e0470d805721d202a423a90fea2af06841a3822a87c3014c1f05155846a02528a9c2370b6145462a185c29e63106c798514f828e3ec626d8fb10f65037e06f845ea29b43ec04c514b9d7a024a8a4c147228f43ec04b4ffd80d23ff280bc067202d451634d85dca28710cc2235141823a12aa3f7c7ef094144fe02983f100e944f610781cea277008c00c80ee9ec7011c7b181d4a27306840ea51378906128289ac431088d44ce032843b07d13e8621c8fa09e373c6c09d513188621122897c04701de008c0e9512d88ea44ae21390e8a25310bc22351278c7a1a5a892c4f922470e9c35850a3809e428c03b40fb81fe03ec0145121806201d288fc0350129447613d827f061d202e3908e1b0856202a252c6570ca2129288dc04f00ae317a802c035200904160828028a233013c053439f87460e7c77a51178dda180288ac057084e02ba82ec62520b9444e01a8ec107954446209840b221f195432985eaa21b013c03b510b882610140519109803208aa883c06707d5386602380e88dcf0ee437347d79c321f5a882cb951c4e309a881cf75010919761e090610cba01940674fa5809e3e9437e5101846a17e42d950ff829e1402403c807025543f60a284b5025543ee72c84d884cb07fc13287430e7543e602b83e0a1ef050411a8096826b104c09a822ca1eb106c22550f3806a4292878c0810106079c09050ef8f52136a876c435089143ae34d84ec9d9f3b3c04c50e980ae0f7a873c59304554396016804f1c5602a476f8075071e03d414581dd0fe5438e08d90e185c203a286fc7050e22025400080a8a1bb101c20283470276436e011822aa1b3014c1ef50d7828a435601a8092a1a7036c1a3813aa1a3007c115465b810a125c1f4462183be08022e5c6210cb5170e2e184070b9520060388800a19f13dc73550cd80523b440f5830e8cf719e433d8414a197017c3b950c98b323e1a863c6770d2d4316312865ea187019421d80baa18319ac34f50bf80be0fa424a8080a17b105c78f50bb8b1a171a85cc6770d5d3c4e20c84469cff12bc7894e558e021bfc3bc8e551cfe0f327d7cfaf1c5542de01990b5846e0252859c001012542c622f8feaa15f160c34385c69cff014c379878300ea01dc1f083211cfd42b62c685c0a1571d043ab5051a0a239b2299c1ff0f7a14ca854c4130b891ef63de873ca14f00b4852c1470125428e7d286f0a143051425a84d8a13f0ffc84ece5709ad426e32885789fd7172c2e286791fd5004e0098700a133054c05447378e6e1f62372c6e50e29425e21f8500a12b12d43b050939fee1872848ce1b0e8d423e215815f0159423670d906ca117) (ReplayFast.packedGroup 6 0x43625d4c4b90eb92e9e08781f700f12cbe25c815702592c6e16982cf02752c5e227849f010d276e2c985c08417082c2f842c3829e082e34c84ec80df0924105806f0585276629285c283771454282406f93b2149458b806f188a45940a382c70292164c1a39131167202d4496406f85920b1401a83b901162ea40a390f301b6052400990050e0a1c0439a8779079e118403781bb13b62f1a037c04d03ee01bc7428b2e93b327645e88b1b170a2e9a5e8c9d921e61c0c72b814722c22f425f8c14920312f4620c814900f62f44257850f09b61a1c89c4a6b81b605244edc04705ce03c24eccbf1058e0b1411885c3028e27641b1837514d5276616382c513b20d744ed5163818a45ca5f8cb17175243cc0a3814900f61c0c5f88e57095e143c8b184da9fa3130c7e851659636150c5d34b398b262ce25d4cb1b175144e62c985c8970b011c1739138962f459410582c3962e0b0c58d8b851fbf052486e8fdea3f7120430e51ed8036009c0e651a18cae0424187509b8caa426a8b2c59304da089c00f80c7017610048b24f8188523e028b9c43520e93f7e06d81490b263f7a8b2c59304da171c11483570579458e34385c2a2bb060c8d04faf884e3eba815c14320553b8e0478ee2a2af05148b1513788564572402c5f910093b360178ecc9d3f0c6474f50f9828645ca875c515226d438e01d90e281af0b2c06b42d9858a0b62870c24923f5436e01e91648cd70e1c33550c5884e43e2809c24122ad384e0648e129ff30c648624f718976404a7a8cf7107993ba621f8ee88b37164c7a845958b363fe20d1c5950345311601a8c449313261c4b486cd1311196e2bd85810cb615b2816c0fd02f53fee02f8e849feb03342274f69886247b275ec42f20e9393e06690749c730c9c1da4e298bf2177a622cffb04621c1439a92069843164c2e34c158e0e43525dec215010d2ec625784e8975f033471d49e7878210bc20c8e4e8417082c094842d077202344f384af1829279e58d8baf1762279c08e803b0772023487981470e0a1bf40098735009a015c7428081184207dc066842f1fea2fc45de823124012ebe4f38b1b0772023483081470026015c5d78c39897e434a60ad0f30a1e057c37e8e1b0f2e1d745a9c0ad0bb213b259cc34721b604da591c5d30159279e1dc808d1872279c60a8b3893cf2c8c5a2841913cd2c8e58d8b23041604a421683b9011a16140a490d3068e12b425f91c90ec22cf40a78b530f6e2f3e28690ea93cf10bc1058129085a111c28a8b3d21e6419c37e47e9819e112a105c08d179e305458d84330772051c00990d5009a1c0c72b90cb175e1fa410589e69633033471c49e7a1962c640a48c4513cd082e1058e84988b036c01d81171c5203ac086846102ce31124f3c1490586279c18785950aba1e7a714c0db020204240758e6d08c212fc622cfb51841279e06d803b05860b1c16290e3061e0d1409d89e709861304175861c982b0ee40468c14979f0ee40468bcf182b015c60a4bcf877202345e78b391873013c60ac14700252f3e0468773179e10cc1dc82c3003a00540268013027e305480b8fa10ac61e7c2038447091a12540754c2b823e438260ac5630cce15fc1998f68979f195c7d04bbd979e41848e58bd096ef00f47144b1b828a435c75e8b1a969b09bc8984b1b85960b1c097401385960b2401a801321a91e7e3cf85ea8fef1dd41e64129a40a2ddc16582c71f3e305490490d50dfa1c843fb8bbd02a604a23fbcf9f182a0ee49028b77006a023416582c92412435437e86e3009a015c615804f169a10bc1f4917907822c6c161803b01b600a40f687e90fee053c0af8c39097e1224816813c97f714fc30e47f79f3e30541dc920516ee00d404682cb0592482486a86fd0dc6015c615842f009e2d34026803b01b60fa4381872d17f605243fb8c451e26142c0c9810f091a03aa3fbc2c70fee0d1c4ed5209a40a051c5bb4f9f8092105c7cf4bdd81b6466a3fbc2370fee2f727efd0d3068e171c2e28fdf098208ac31d8e4aa2d7011c8b5520785920b1401981bc8fe30ee43f8520597f6480e02091ff829a46fe20d80a297f746fc11d8bfaa37f091c1178b77237e2d348ff87051ddd47fe016822f0e6a47fc766c2c9058a3b328dfd1bf16ed480616482c5006606d28dfc22f237e47fe1208bdca37f023416582c9006647fc61583bb00ae46fa8ffc03305920b1402f842f07d247fc01f8c15012a1c1439a81bd036a149429781f7188a3c4c2498580a3ff017c21783e900660b2416280950e0a1cd40de81b50a4a07dc85e8085182a14bc62284951e2541061199040a3fb08ec1a1826b044947ee2c991f9868608a234fc0c50d3d38a60668e288ecf00ec06280590ecd3e462a88f910a0147de12f8e60a307033410c9182a3eb181c31a856d0af547ce0908084a3e310bc1f451ef8be613b28f6c419089947ae7ad8078a3d3013c80a51e7828e40127bfc5251efd479638390a6a3c7383c05e82bb057a01841cc8208a3c309142a18fc988323f227d5c4af09b5093e20c824f0b263eaa8efc0c71f113c661e18f189e5f106c21a8f2ea3bb030c21a90f4a0ff136c2c1907ea3b701cc00481b89f33025437e8e1b20293b2e21b84831f323b2c28151d9a02a1c2c827c6ff214d3cb61df84151e5a413a72dc5991cb515262a48e04a3af))) (q (q (ReplayFast.packedGroup 6 0x4a9c802415982b2099401a826116563b047294b2b84ca2ca45968159018e09b4707801f00c208ec8fe8b2784120aea131c23b2595098621a80c7045e08dc5968b2923c505660ac8265006a051c04c86fd0e021de47298c6b04c60984219928d0b321534646426384ca00d404c87010ef2394c11d8a730bee3252130c7ed192505661328035045e08dc5958b2718d6051c04990050e0a1bf42d485ad0a8a386c7bf89f315d20d8c1148599192610b40ac89f315d22a2c1ba836f04c2098c54d8aaf1c020c4c7164f7f84ae09bc6498585085a177c71380ab0aa232340268e55885e0faa1c7c515089d09961c782652591346e2d3897294eb145483c438f806a099404a87010dea444c23086e70a4a0e3c063843504da383c05e801d002a013403180611dbe01d40fb810f21360afc1cc80ef059a49921c7c265047600d404a81470dfa386c373838f253e40dc0fb89dd14e6169c53a836f14da0ae40c1928e871f00d404a87031cae1fb468d8f451a610996132820f034208bc0a38f7f200909961178265086a031c1368e0f003e089c203844a84cb4a14144838f009e08bc3f68035028e40dc04986fd0e02395470d87210dea4054803811304ca4b4496590d304de12fc6d752d19aca4a346af4265a086054c1fb812d223207741c48264871f051c2c2804f0fda00d404583b90026024c80285a9071d4a163f68035028e024c3818e571a364a1c698438f8e0a15141c7842d2509478e13691e2a59f07dc0e74efd84de3bf2966c35501d14b2610792c90dcd4b2e869841322613dbe11d8f6ea593149494e4e7580c639d2963c6b51d3d2f0616782d104592efe5df8bc1061d4b16215875ca56f10a495b52c38d1a4a82960c7071ddd4af62b1877308723e847ff857f0902151c3338f2525794afe12682b8a57b1e7c80b52bb8a9e15f295cc3ff1cae137295bc68d0b0a022c1dc850d095e427e7d2909f0f9e4ad61e492aea567185434b517d841a45f2958c38f01254abe2c285f70b5d4ab632985ec9a3712b486984b51a354aae107921aa553008c00c80f0a1cb1bcc38590e4a54f14947ea52a5881610142254e55806a3952915c52f2456394a951c2e3202d4a862fb85b29f0714947c14e55884e395294fceef1eb6401a94ec24d1fa93fce2928ff2871f10b402786fd0e02386c37a80a901560e3c03a529ba02e4152266c08b0efa1dd43bf85070eba1c1c2da84cd01314a667e8813ca52f15ec2a890c4a52b4a4431d8580a527132c3ae52918b0215fc290854ea51f095c88c438f81ea0e3c13087f2a51b10e42b18e5aa5171024201844ca513047c23984aaa50f051c7a2507d8282055c9084f458d1a3d12819d03302ae41f2942c64b0c9a1772941c03b0d3d4a061f78065078200ec768869e9c330b9c70c4f3f845a3c0479f52398a4a48e28f5c1fd23d6468a93fc42909d1117e22f8f24a4fb101c2f8527b828e3eae2878faaa4830364920527986b203a293bc68d1d9d49d61f88f6c9e1b011c78652739eca37fa8a5c141229640ca0ccc3af0331162e28883af032d12de2c584b70eb940ce0a09032a4e3174427351538a5e454a937c63b0a9d397e72f9154a4db15742bf4ba789562e9c2c0526b9df23222934c2311b4d499e2ce8226a4cb0c9c18752638a4a1b9a712c03d1c49498633384a8975310a45d445798c3a151c2bc525f8cce15fa92ec47305da03ba2dbced50b6d496e23a814f1761198e3b087dc8af30c3c0eb86630af1496621d83eaa4af199c18752558ca212a2929c5851f4949462c284250eb9493e2c284250ec149360fb921aa497258c4c1924987361ac2923c07500ee043c0fb912e9ee311ac7b8523f8bfa144c91f524588fe1872921c157097213b22cac5950c39490606d81769ee303747b8523f875e1a3437042c388820a043c982c3017d48f61b980eca477050c819523988c244ba91bc3af0d361b722d9c5850b6548d63528684a467074c01180f09f9f14647e78556a46314945c247c18f861f243e0507d8326034483e518b8882194c32a828123153d462c285f91ea104c601180d1026148be04784b91fc213a2916c37103a5206601e8818a4571df428385b69ea300dc29782331ea148a616982cd01dd489e001915a84230844102830ea44b03447835223829204ea910c0fd061d486e0d0921aa43f0854742521d805203647a44117822e0364086521b848245aa90cc2411df13d3e01181cc970b09045c243ef88760fba77bc43f02d63d3c09e41319dee04c2909c4b5242543762fe83af21ba3e8a90bc7990bb9485631d8e970a9d476e39a86f523b5484e0a184d883eb06940fa507b877241ea908c3af0a220652907c0db029203aa0ebc20703ad4836230810f094d1cde01b852f20821cdc0dc510b8482089273ac5651ce913a60ab84b909d1437690682a69e17091c1a3814b21ba442c78580a2a41b0cfc3a4520b8d362b3270cc0db029238625d4c08f175143c625f90f0a41314bc11985b0a40f1a6c68b5205873e05da15ec3af054d09ce02c803d1da1072e13980bd07320af20e1c1cb0385480601a814522ca396404c507780c241da8b2c4b5028a136a89cc4050826171a1f7c6550cae01941f74eb981323ae41e550d9896a12bc6404fdd8b263f7280cc06102de121406c81190219311632a83ee97a3051c7da4bc7884a) (ReplayFast.packedGroup 6 0xcc04a531da1d21bf298dc36b06aa08aa916d22d03a14c661d286ac89cb13946d25317a62239bc58ad31116294c4e98b8e6f26224c4a98bc6bd0d8a1adc567531587460a1a58ac6d116294c4636b86c126214c4e35e86b515954c463668b128f231e444015097806a425c04c530f846e08d46c94fb3806a3ecc1e75091a12202aa986cbd1028e412c3d9800126171c1c852434b89860d2a984c04104954c1e70d8e44a60b00d41dc808b096a1d7437e92f49ccf0534733530382d614127cdc23523521c1438185071cae3e6c1fe92869f7b146c2d2866d1f794c060a9906c9e4f025c38287030a0e395c79385b4a43b068490e52ff8d9a3a7a3e0c64d0a321f02585d2ff26022afc3628b0aa6031b0c36d8ad0a5ff1b5c36a86bd15854bf602382e703a903fe07e80ff01714bee35a89668a47163c29152f98d1a3b5a97bc0bb074602e2813c03d204e0212339c67306794bd60a280928333144c0cc525980ca4962979c543039d4bc62b1857ea5df2ff49738b86a3330b4416983c123314bae17f82fd25d54b9612b825f25c94bb620287e2a5d7164c1438bc0a5d307f47b652e785a20b3c7f152e585a20b3c77a8c46a1132d640a99088a5c738242bf441d883a15042e052e1845e439a96fc24921cf0b4416790e6a5bb02d4116424384864b6e17f82fd05a20b3c112822b0b320a1a4c6c98d030a05f44f5498d934e06044c64045877e011476852d99c3a435296bc149163542260a782cf05a62d645ae815f027a12fc5b74b1b85fa0c0416782d3026e422458d508da11a1bf296ac56f094d2eb616782d3029e054c0af8bad1e12302a95dd2bb167d4b4e16882cf047e439a8adc239041a456a968c2d105a6012401452cb8d0e136a7cec2d105a60f047ce52c987820b44169803b1f393bde25f8ef6a3cf01648f352bb829e3c22958c03b023a48a2953c0b517814a7e02f91aca4471ca40c9434b81b60d2c911528f9f4a1bf293bc6430c390b961728547039d43ae72c84de9927083c6495097a1d61c027f2c5f724ed1ff625f816b212d041e80d8fe5020d172e3fe85ca9e070d1c8988225081a3c0a942c0db2445499625a81431e893e3e0b58f8ea4c71a3495751fd864607fa8f8c7a91f5503060608c5ca3cf0efc01f8ed0a3c721fc0d88886a30f1a6427f5077887e41da5afcb5f16ba0c3a8bec26d1fa5456e01e8c92a1d71de41e750e5988e312418750d181fa05da866c35d06c603a2858c00f037942a632886550c06183c95d50658476089a746c60d1d1940de25f8bd920aa05b480b5029a11204ea7f9c37101dd3fae2a88e5a9eef09ac8c34da786aa04f261bc05f23e130a686681ef061d2cae217906483b70d1c09e41ab8356076a4eac4b309b505764ea80351fe614cc0ae4a759fd6037483c49f1847e171a4eec2510b861a547f547f388621454789453388323f7228ec2710bdd0b062928f7682bb460c0ae41db83b61474299415d82ba083c02389d5058105764ea89dd02ba056401a809522261bf42308e1b0fe632d4215901500ae32bc21790668fe72d1c5a584310a2a111c20290e9195e43ac82a848317b2199c59546e59016320a0aec159006a0ee40458289253e3bbc027810f0dfa1c0438191131c361e0437a87791cae118488683cd03ee0c842928111202a051c009857b0aa24314231815d07ee10b43728da71be637ac0d885130a2a136c4f88a9906ce2942372cfff14ea37da0aece1b009e4054886808b208602ac054815d03ba053c3f981ab0dc61b945dd8c37097e30a45ecc5150fc51fce5ec87f28dcb410c0ae86e49c5b069411649dd93aa05640a3823b13b9294656b86d11551277601a80990e06395c39689dd14e6355c2898a710a2a353c7d586d1032a05240ab8d248b57443c2d549d5a30629444ea81f7045e056401a8e2d2052051c81b90a91906052496582ad126142a604986fd2022202c6578cb5085e3d5281bc14701261bf43908405080e434c6419011101643e46578cb50676434482a502993aa07dc7168147206d38b60ac803518e6051c04986fd0e021e5c37a80771eda01346a4842f251a41541f48d571aaa353c23a84290a1e2f562578e2c93ab2754528c147205127564ea929d147714948f349d582b22f546488147200a06bc0d98a4f1476275465e837506ce29443688a3c97ab0a240ac90a9006a0ee4045804f028e004c8028093206e149437f81af17aa2f6495884271b663ffc6d350a982b200d46398147200a024c2928701253a1bd469781af00ee3db402680071a9241544ea8d4f0292452c692509b88d639b2849c1a701fa424a83cd0a9216140a620c91bb1fb93e0e0a9915a9eff09ac8704bd597b22f548728c909cdb164c076835d0456008c00c80ea9c5b1a6c2734c8d82be41b2596c03b010640a404345ab861e09c415f82bb873617c20acc2bb02b238b42d542c19f061b9a15dc1590b5600f410c822f192603345d78b1905760b0470082df072e3dd22d5c5ab02b208642cf83c7019a3232138c271165938b6931917c9a3705247364c8d889e021c6468d1a9c031954328857e9a371b9c68d896e99270b3416881cc8b570564066859f078e0864043844f0b56323624f92948b5725bc2d58972965b09d41874b2ba02e09961d384fe84c3389c2eb90c482b30984964815884c3051c0ac820f045e)) (q (ReplayFast.packedGroup 6 0xbcc10e8b310c32182c1808b87009e13bc2b6806b0af601142a744ef885e44a428a804917e617dc2774a7ba1ce0b4416792db044a08ac21a8411080e29ec5f3844b01664b4253dcbf726ca4d4c5fe81a90c32182c1e3852f0a9e29ec2fb8048a6cb0b3c168822b080e4b6c11b8b6326c7030c7335361808e07329afc02d1dad39ce1d78e72a6bb143c5d8535b882e11c29abc02d26ae02529acc6ad0a0938567778e151c5d424612f842d21214d5e7ad9274a6ab101c5e05353a5ce4b6a9a8ce2717d9115e27e83a702121abc30a848a87ab1dcc00a8fa1080e165c1e983d508ae14e2760c0351d820f3a9a7c4bf25094d3635a894ca6970efc20185c70a9d280e35b8a02a6930e5c15783b4a6170e2419e5309a37e033a724c6811c9133ee67d868d19ed081601e82048143106c05052979fa24a12706c5811c1a15da580c2e3076908161028a048b93100c20885c887170c0c1da412587160492427c84f005117d620485f495e7488c89a4935926e24e435a893489a72bcc26884d315f12bce57984d51601488e20084050a0944de1cc817693ff27f436486b513fd28160cf81d0940308242c049fd93fa280435e8a0494b71ad452d5029a05204da87fc411004e08b27e7c5d71f9d43060a9880b2445419e19d8f3e9fe34c2c3d94fe98436440a7f3d1cf0b463eaa7dcc68d1cfd3e66289868d15b53cce34d850d15b93cc602791749d3b023470d875d015212b487f4e4d8e2647a2718c0351f3137562e783e09ba71e7c85c4dcf80623fc477740f380ae109c0794dc9a14e051c7994dc182be418a6cdc26f1e7535ce33f86aa9a7b14bc9a54ca183ce0a1a602c4411c9906fe2c98228836f00bc0394005837e00140db4c038c0a184c2a74c0189f205da5ffc3c1085e10525fdc1531b1111b61ed8cb085db053498442e386060bd410e411388363d52024c1131b9e1454024841b022644d46e740498226373c0248dc90cba044c1c78dce8093044c6e7851508da34f467d81470092370401a80930226373c80c8f710e021de437a86fd0f0210c467d80491b8200d46008c050fe61d9c6e98ca100a60fc476f80750fda0f341e581f7021e366c2928461225e128c7f482e305da11d46ea903b1e4a3f9c1f1446d8226373c2188cfb0092370401a842700ae11b437e8e1b0f0214548088e2720da35cc12b814f097e43c4282850108ea40941f285991fcd11b667d8147009243546e040498226373c6008c05077e012421884171eba0f54236934884970d742e44113822637242178c01180a092c650805f25063cc41f48d3d19f6204e23a876f8856051c833424b9f3e37041dc81131b92092c6e9876f1a7a4cbc67d808b214e1bf48b4934c8edf3e7c6e083b9022637241258dd3085e12bc046842b009e057c75391750e1611d43b083e70b0a158c6ea44e9a3961bf4853424b82263724217907509d234f4125803b0082033a274c1131b9210bc7898fb91b820ee42859075083212bc1e08c01180a4a0c061916924b244cc6508cfb1baa157c23a84810116051c85384290dfa1c0c3cb875d1cae13a42c18fab1ae6105434384c317f61702125c1131b923ee46e0842f23961bf48798cfb029a092a23bc14110161bf486b441f82ae050474e90d68227044c67d8477083e370223bc76f08ee34f402b811319f60324650815f202a00c41f8913721061c340fb85250f0a4a5a3b7c11319f6030c23bc11319f6058620d8e6682273e7c6e080350116108c6018bff028e43cc37e87010e06386c3c08797239e1bd43968e571f562f44314866d08c611dc0a7815f02c2056c69e8f2b1942014c1f883e124ea01d4089851f03be38c223bc66d0a1e12bc2118c0317fe41b45d884ed0326065469e84770d320e1c18e934f0f2a1dbc3e186eb10261c5408a90c107e215541f0534f8b121e4c6ea41db829e076a92ec41924b94d369298dd4a69708dc84b4e0b850a382a9a4d0470a714d1e00f8e911de93f061d28fc0961b1b145865345886a111a755c34f1e7d1dc63128eab20b90ec61d8877120b94c4636086c514b939be9448e6f26222b3299cc03f2663017c042532f88364ce2989c41b265d4a2634c9312a4bb10cc2264e75840e39d2332c665251109ee023925c83eb09ec0fa4b3984922ce2402c42d1009414621993309e23036c8284673871a19ca172c21305c9045e02d8116969b16645a64587805e3c42296c52d0b0d3c3e01b8f0e8fbf10a43ef53438cfe10529a0d1250d4202f25eac42917a929462898a5115b54cfe54986a1160d4cf6066838e9eab10c47aa51d9809e4762277c51109dd4cee2328fcea67310bc8d9c0c3089542ce0fe802d2346384438080092365419e83391750dfa42ca079c5f10bd6095c2a880f29d77095c75d53378856023470d875d0016405299ac3bb24a14cce0a2842d02a63b8c37e90a50002000c8155331877e105c77d434d82da0d348784b27879a1ebc26d41cb9dc2018413b81cb164d41c62c290711c5d4cbe064844aa65b17ac3cf8f4c9eaf17f47ab532b818641d2994c48d226544062c29100a64f10342e0525f87e21532156c7730ac63ab403382ad24be09c271fc0411c7d4be611b85f70b0a4be2992c0491eb9418e2169062a647031c7074b4d84762d32934c23524d13cf61208f3c9d1b3a3435753219a2e33ec2fc8d18a63f) (ReplayFast.packedGroup 6 0x84690d80d90421309e2ce83491e792ff621884bb08292c5e20c853f162e171a5fbc3470456069c94b4bf38c4e3ef2021c14d008507ae0f582868bc710ac12f869b0bc52fb697b817697a71064723456b80d215ac1f54bc9899244025dcc1c90aed1c26027910d0e1239125d9d1430ac6474a5d5c4af1f461a34286909d0fa92e1e2fc919696c7106c7104b618882072a5afc2371ddd2cee00a91d09663017c01d8b18965310641394b25842a486a58bc6930c392bee04692c495f3011c90e4af785ce011c91941038746040a56fc3a32441042e31582dc820b042c08247c58f8a1d5a506c0f70229277e07b845308f63a5408a497d9ae63a942e3496d85ce03ba4a9c6871f611fa61f8815c8487109498240cb87e20f82054c2430152011417e8301059e0b3406580c7086a09cc83a838f089e4a9420d8c350a162dcc0a390a70dfa1c0c390872d1cae2f44230928502ee2ee405c80152065032e12180a9008a0bf418087e9086210bc0bd92d3184e2e5461a83f102be057449e80cb16e51fa612180a9008a1fa49698c2707e2057471f8b728fd30bfc17e82f306024b4c5ca87e916e613a48538c350dfa46542418f550a2a386c872840520a614023f4c0cb08364752121c0a90c3601149698b468193472c37e40a9815238fc02240a98c3601143f480c902b22c74018895312da0f343ba8e1b0152283489940a996b2422402791e901522dbc216824292db0b34292852f227a2d824a9c0450192056430d8b1d0fd20b345b5895316b242244be90830a4a44f24a9c435008a031c22587e905a20b3c8c240c98fd2186c02282d1059e03244a9896d1676277c8c2827293bf00d417e8301059e0b4c590901100ae2c94814813f21aa1bf470d9015257641b24b6c3f113be031c4b68a7ba3ca1eca4efcb8d05a20b3c85386fd1c3647a461191851ea9254e58e83f116d503261dc861b008a0bfc17e82f306020b34169842f12a62c744ef8461141a44cc1f48fa116b2422400a8b79011a03c42c2842d1d4e1c2c0a480c90ec1283623a848316de3cc48ef8b5893bf186c58e842f0fd201144ef8a0d08ea120c2468b6f089e3cc40638b58941b44cc1f48fa116b2422400a8b79192610b45b08ea71d7e41ba4efcf9f13be167c30b860b16fe1a5c289868d15ee2bec24a85f71f422de24efc59f0c32185c30582cd05a603bc0238b7f0d2e153c5b0868d0a5e2be24a9c42f0c2e0bf44a9919509063d5428a84050d5a13fa4a9c7e90b3e011417e8301059a29ec0a38adf227a2f4c297823712a6277c063817b171e28340a9814917652b7e7cf80450c32182c16882cd15bd29ee3f4859f1f3e011430c860b05a20b3453d8adf8a9e083c9b04a7b806a1fa430d8045059a44f453d8b29028e12bc11b80990e06395c9438b5494f700d42178147214e12bc28784e90e063ec439686870d1a0b3c1668379075206545d0814f018e1ffa4becb1d16c22dac5ac852f2112420a4bbc585085a1e6a4b6c15907e20e3c0a38c311f72308a3f4c23b0089186e3f4804525a6186a3f4d15b0089186e7cf860b008a033410c8b172521134e0a78eca84e7031c7214243a32a2de2064c4b516bd011617f82fd05a20b3c022840d086a10cc143822c808b0114139844a808b090c5988045179200f47ce8bed09a62f9c17e8301059e0b4c06480c516c62e1c01a901100ae2eac30d90290e1604fc7d3427384862cc40228bc9007a3e745f684d317ce100c20d8ed304e62d8c0268b87028e00d4805861a848701145e4804709a62f9c3f48bed04862d8c1f88053006201145e482cd21e6051c38090050fe21bd42928461248d1fa6036824316c610bc8cc8b87019e13a41c78bf2848701145e48243008a39a45e444d3808a15245e44045808a4b245f680450fd21c2c2698be723ce25da269c4d314f6167c3f4870b17da0bfc30c856d008a06a430583c70a5e153c4b68977970e015c30d496d818a113c4be857712da0f6c249897694f7134c0228bf722c64baa3f4cadf170e10d437f8a7b045e1fa256fc6ff09a629ec11782ff05fa0b4416780a5050e08b420687e9a63e2d8c98980448c37109c16782d3202a02a498087e889a7011430d91e7170e00fc2698b63006629ec11782d1059e025437e8e1b1dea3e7412b93508c37134c5b18be70066011453d822f059e0b4c219861b0832112c0628095170e1bf470d90cb17da015c808906d1c621fa65d5814f1e122fca30dc2cf05a2134c77a82570b9a4bbc5fb8b63008a42dc37e8e1b1c4e4b245f644d3808a10cc9894045a5be0bfc0d482f3043a2cc430c860b008a1734269841708364d545f3854f16c6095c7ff92ef1f5e2fb2269cbf7008a10cc17f81a905e6087459886190c2e182c22380490d2e145434684d31f422fb47cf8be70a9e14bc1f88ade89df4a2498b8ad289a7186c180849325e2122a022cbf7166200bc53d822f03522ff42c284d3008a2d8c024868d0bee3b5a269c4ef17ee2ff42c28b31005e0bfc0d482f3043a29ec11786190c2e182c20b841b17ce153c9488b630a5e123c24980490d2e134c7f244ef85fe06a4179821d0c32182c17e84ef082e4d542a782870af644cc2b644ef97ee2ff42c28b3103520bfc17e804516c613bc1438bc1081a1fa2277c08b22664d145f6851517e6429c8e786fc808b4d8c5fe8bf705fe)))) (q (q (q (ReplayFast.packedGroup 6 0x6c8a1850b0a2a378c239903288af0efc7e780971a090f6684881da82ab42441df840f004a04e44238d7d02ae380c6f14151a1220efc1e08ddd004210242a6823b03b6351476c8d7d02a2207442a885102aa02fc42381571bc60f646f4845710ba175442b4457874a13dc4298185030e20d4719884c87b30efc40e83c11bba21440aa80211e8d055642a83bf078202d422b884b10ba17d42ed8de882a30efc84881db1a8a15341e08ddd08060f0c1af815102aa0f6c87f80b5104a042485f848a82ab05441af83bf2122076c6a28411004e4b74415415186be0dac1b88377047601240a888c3114e22c448583ab075a4c7a0a8c3bf0a9a08ec024909103b6351476c8d7d096a08bc7e78d0523521c1c0108409017e095c1b8808b0782377460e8c19076e0f641ed81550f3621940a888a082ab15341e083bf1bba0f64010823b009242440ed8d45081202fc12b835f06d60dc41bb8ed91afa3f3c682808b183a306411783b7235212d437e875d0a3e18ac0a8889b0306061c41b8495114505460a881550a3e46a4382874f0c620a8c14f85cf03be0c5439c85568c6305440aa91a90e06395c382874f096a0eb40c38631228e45943a986ed0c5219b43ad880d03be1a442d182a08c57217c431886110ce455c189862b238219d406a91169db30efc84883c11db23772428c85507b6214276cc40f07860f040a48d1b22ce21540b283db091621420edc3c1077e377402b84271f9e341420780250482368c0199011201a076c6be454d8a9a08ec024454d877e3b646f490911f9e34141e08ddd045e008404b86fd0e021bd41208da325d232ac2a68d45018a3b222a6c3bf0782377420884090a9942461df8fcf028e341276cc3bf1db209246f34ed9877e4da4655823b0092307c60d801b1db21a7c6a24ed98bf20efc7e78d0507823774117801b00ae42443ec881103ee14943858ed90dfe468c6d15369877e3f3c682823b00920f046ee808b005a014c9b486fd0e021bd497480751b46043c70c82531afa379c25a9334a6d30efc7e78d05045e3bba9b3ceaf0b814d9602b8e3084c33f3c20884091c361e042a682611a314d8628a9142a607100c204844aa36f46dc063882ca51707a42b651c3878a008420483c1236e031c70780b91dc24a2c70391251bea20ce41585d5106546de1e08403081235348af80cd0895457e1e0840319663d548f48deea1cb0d8c115503da15e0732580c32d16013f3e00d824723fd3b0e6d583f119293a866f983f11979397e81e88ba9c07100c7aa409f8806006c04f836b01392b962e285c71ef63aba570c01b004a11841e490e48b93150c2e4424b8822100c013801b0496075256fc411080609448294ad58806450a4fac00f00121c8470d89f495470be47614a9d804a04e41af813c94ef1634529c4330be127d60a991b68eaf12bc3ab49b3896a3ec23abc50d1f611c6e0a18ce08c471104140903089ab17e411a909104be000472f427f84fe16641a1822c839710cc06381ca89a30ccc56f42df8342090416f4467864a3a8415442d7897e10fc98142b187320e5c05e42a98c46197a10bc453141a1c6c23341258662085c0928a91072e0aa41da4125842e13444d983310562294c57581dd05260c841b6836b06a60d9457889f515462a749a987530eae1d543a0812503fe28941cc89751c060ed2158c21709a226cc19882b10aea15cc57583b515c22b941a98365073219340f091c715462a7451287cd062e457a10bc4d113660cc453b82d70aea15cc5758ae115ca0aac54891c709aa1f245788e9306d22a7418b821685570e5c15583b489ab189c2d481e1238e3f3c3e481b30ed22a74741936085af25d426889b314a60c841988a7726922a4416b8af121562a741b389f503162b7424c84d515a942ae31581ad21560b7216bc32106d22a740d682d7215742ac8e1536186a22a8a9aac1e11f9d134624f8add093a2b5426889f5099e0dbc5784e03856e0ad452981ad14ed1f1616e87c51c05470e14591c29d033a049a95031a06202fa9a9c3172381457e07a915ea6a3009400d80e8a63f4704740ce810ea54c5e32a81f1061d4bbe2f581f10be14bae8d584eca5b716342f552458956128c3309244a5a337bc23b8d84a5930d7c11650458a76097c216904483eb07d48f952c5862e1ce201fc03f1eb9495632b9254a577102c202844895bf079c56f52478492171a919c03522a9427617392a9213943360118019219948865818b050d9a2af28e6c2492399487670d85850eba002c72251fd8cae19541f351e7885e3c4a8efd1551c3a39128eac2312165474620c85c4a3330be417a817a8b7b16e42de84149fe73fcc0755197872a0e5c77a5163872e08b28adc41108060954829513d9f5e1702872c0ef05aa0012857c35b045517267d782530b91427612992fc8ee30c643b850539f5e171a805c5430b813f9635b88c49f7b104420185c69f5f1a4c34a8f18884312bc34684209f4f069413c91cc964f171c2e286870a4a2c9a7cec1dd052647f2784c1e10bb63ac2769c1dd052207fa300c6270cda146c3004ecb9dfe1d8485784da8b6f1a342db8fb89d7f105c13943d188c20f423ecc2351c5e1f3c3ec8e1b0e0e391400091549d2b12bc7d84e6989da095c34c85f0970f08cc0fe8b86824b19c40924e4388ea0f9a649c4691eb9) (ReplayFast.packedGroup 6 0xeda125c04903b60efc0458235049632ac73290910dfa0f640fa815108060efc4448f550b42473c6f143d9877e07d40ed8cab1cca1c1428386fd046a022c0a884031c5e37a48a1850b0a2a22246f18f270b46473a125c1db02a2012411a808b03ea100c01a809504961c1437e870307e2141c72b83d90a4a38bc65f91430a2a222465c81471fcd0f660ed81f507e22d545ab83c102a2009c00d88870a5e0f24761888503aa19141dbcc271e31092e024823502a2220a0fac3c1077e37747e78d0d0496447c37e8e1b02a2207c0fa804903b6031c8af8d4c849707d402483c11f9e34341258df3046e4aac6d5424b87820eda0fac3c118663f3c6868c3103ea08c411a8dab0b9237ca0fac3c1186630c40a88411078a0f0c0fa8df3162e47420fac3c1077e37740a8802703ea149429792fd1b5507d61e08fcf1a1a076c65983bf1bba3bbc381872d0dfa1c8438287350a0e054400d80251b9e3b0471784611bea2b5428585151bde051c42481491b0a107c819858705ce36aa0edc1511f9e0f141df83c103b634346ee81f50092092c6d5823107b237cc29788870a9e190c31a887f0ee2222a1ecc3c103b60ede6198c3102a21044201905284970544013821522d507d61e081db03ea37cc7e78d0d02a200840668b77103e08dc6d541f58812393a0edc1db0042006c58c41db83b6054420883bf004e089c1158257067607d41258d45084e0d1c8d38d7c849710440138151044e08ac19d82cf04ae01242018349068e0edc78c824b1a52050486b86fd0e422cbc7aa8d52849700d40a890111fde08c411a8d671b1e152c12543b7806a2e948088bc484ff0bac07741f5804203148d641db9f9e006c5c18b7f0d3e33440a88411004e089c11582570676389c38583470e4643e46704155865a0aaa0a8c1db003600947f9810f1f9e07d40aa81db02a20f04686801b004a3fcc13f811d0e36319c01883f1227e1bcc3bb83cb099e009c00d8021004a213c1bb88dc82ab05440fa8fcf078234340aa83b71a26145441e811d18ce0fc446843b782aa076c0fa8fcf078234345c18b7f02a2006c1db8cd10d3e319c018913f0dee1cb413f8ce10e36055c0c943b783ea3f3c1e08d0d00ae407c13f871a82ab076c00d802502a9076e7e781f503b633841db8c6717062dfc00d869f19a2054c1ec41db83ea3f3c1db8c6703b6053c1ecc11d03ea3f3c1db8c6708c205441e08d0d17062dfc20884030036008434f8cd120da20643858cef0eee00dc83783cf1a2e149489e43b788c205440fa8fcf0782343401883f107961dfc37d83b719c20f64207801b004a043c942814924f10ede0fa8fcf078234340a8803108c20fc41e5877f0df61dec72b87750e422e0c5bf8411081e0edc204808f028612d47da84d909ba344c285868708e63c641ec81851f160cec34286a51a3249447898d1687b30f047e781f51a1a014c0a883f1224107d61ec81f508c209fe207801b004a4a140a4835901e107d613f81f507b2147c1178151223e1c0c72b801b17a23104621869e84ff09fc0fa83d90a3e08bc0a8911f0e06395c65c8bd103ea0f6428f827f1972076c0a7822f02a2447c381872d0036009423081470a1e05540c9427f84fe08bc0a8911f0e021bd401a801b004a0fc489f9113021e115e2308ff287b309fc0fa8151045e006c1ec84570a9a444c06284610a12321a2a6c3d904fe07d40a8801b08ae2082284c27f045e054488f87010dea00d400d802502aa44fa22bcbc517860fc434f8c8687b30f64230822f02a2447c0a081f50e06395c25a84d90a16100c9a243d9803600947f9811d02a208bc88f87030e5a07d413f80350e021bd4087913f08ae142c204840f0282143c1ec8eeb0dfa1c8420880270042046408f8509017e053c7908f8a8a132d547a444578282043c20780210812064c20f814f017e0f64284811d16aa046408f8f4887b3047465c427f845e054400d802507820f642a6846107923fcc087811d196609fc02490b308ad15361e0814702a208bc88f87031cae2f446f787f31be634f422b451f82d6076a1ecc3c104fe01240a88035045e447c3808779079a14948898461186630c40fa86f5004e006c0128ff32506043c659807923d607dc6d5922d15ed07d61e081f51a9a08bc0a8911f0e021bd401a801b004a0f6488984611fe6043c08e90071965115e1208daa87b30f040fa822f02a2447c37e8e1b1a9a457c036879708060fd47aa878d1bde39f4718842b02be4c34231805508f64d7213fc22f02a2447c37e8e1b238646da0fac23b00920f645d28ba1045e054488f87010ef21c1439a85070806009c00d8021081209241208d571a621fb47e6904120de31dc6ac844b04fe07d40fb807f15c10f661178151223e1bf470d80350806015c718901120da20440a781db1b164d846c841db881e2a720aac10f1fe5054684883bf02a2076c6a2415182aa054420183c507820f6470380b51c410f66117909108ae1c0c39687050a0e1bf40aa814f0822009c010932300924b2484883bf1f9e341404583c11bba100c1db840910960f6428591431e2637a46f38bc924a10f660ca829510ad05560a89091077e307c1e08c1b045e104420783c500421024012815506ee0dc41af813d07b2351405f8e070bce1a1478c84570dfa1c0c390872d077e35f47e78d050806)) (q (ReplayFast.packedGroup 6 0x1b4440f88f7120222a424988ef036220cc43a48358d1a3682419c57311ae0f6c484481b877e0f043468dd8872f054436881ad106618e440f88891202206c2d68397115120ce2088027003640f42088027003618e42ba90af03a918e60a886870c7107fe20881ff04aa20c61bb802721c907fe0ff81510c73028c0fa41ff8c7207fc0a8801b004a244436d88fb093e12647f9481f878a0efc40f479b91f61b6c48841ff8c7206b41df8027003622343cd81ff120a07441078911053616a46de41ff835222340a883c5078615d42b7863510f2242c226891106360a5c0ef864d1d0e1b6c0ff88b511f61cec1638383093e124c3ad884301ee23c23cdc255035a0f141df881b0f36207e31a854e9037104401390ae8f3718e4482888d035a0efc45681b31b4216a4488463984aa06b420880270c661a5c33e837704550e5e1df8da10366222212ac0a3035a0544426825510b20e5c36986c710b621742d0c633218d0e5e12a885910a6098624f8025003612640754255814621340a886d710ad072e48789130d6a2442051c411004e072c11380a3103e0abc41641cb8146168440f40a38f36028c19382cd103e10442078403004e008420480250396194431c8f1926063d54223827326920adc1d9835106ce127c249813b0d0a05d4415810d1035072e0518327103e104401382610395028e12a80a285770e5c15d4261856a0982415cf552491028e0a8935100360094078849d07b2153204ec4030036027415a80a2903f006c012881f06d60d941a9882b1ed60ed2415c411004e458a40fc411004e207c1da8397044d207e193832f0822009c00d8025259a08aa40ec88b0d922222376c4f91d210f6600d802501d2126c0784261a692089a12ac411004e4c6a0d6c4110806491c13081f71056207437683d906d2095413083bf103e222445481ad17962f347d7481f85320a4c43e9349103d20ae1b683d984920f64440826104aa0a64462481d804e006c7d6450983ea054212ac411080609542e083bf0a122fac5f38fae8b0f478c0d681af114909561df850917d62f9c208802707863abc12a85bf1ef509561df850917ce2fac1e18eaf078236e41ec858704aa2036464815103ea23142b786cf1186191645f83db092622f212ac3bf0a122fac5f38411081e100c01285c722b60dac1a98cf102761a146b4839b02820ed442b833104a9161e0a883d90a120efc45c8be717d60f0c75784110806006c01285c711ae152c12a8499093e0dac07542558a1205442088403077e10241b582551e3633c46b481410b0e216a1ecc509077e2034322826103ee054400d8021103a021464b824b0da20f6446b424b8496237240ec1510c8a0ea40fa8409093e3c4a406c3af02a119162848151077e19147d783af17cd19161d78bea84c32074130851f8ca24b7c7d742618c8a0f141e0882b04c238242bb426184c2203428f81509057098440681510a3e20742df853f08220f1401383c31d0e08aa130c80d10da05441df8409078223144158261119615cc36188b925b6230c45f85d50926376c1ed88bc9057207432283a50fe642e240ec82b02a2203440e81f4905720340a8886d10f21b4443a4825874e39ea40ec411080615d42e0480d8f3609247de479b8822009c1ab871b86da08aa376c2fb05e63eba34fc3310fd518c633a863110f119d643a832d1189191620880270492089a318c6c910ed18ae28a86ae8beb194c33b8f1882170c4c08545cf8aea07322e4c895112e1b2444c450982a2142496f8ade8a13104420182510b8e194432985090b470984489890f0d822312284c3570a11168615a882c83eb07d4488890f0d9a23122a6c54d11f223ec36488f68b0f1b2442c454d8a9a244436a89148a9b1b3c365890e8a97234446e86cf11ad147e13089130d82243a284c411004e08fc115426184c21b1436b8916889b113436286d11235113648986bb12210f66038883e84c3232c35e88c6849701c442141f583ea232436488c683eb1b5c368891483b71b5c47c41cb82a220bc364883082a3104420183bf004e0f0c0a8824b0396306c60f8ae51bcd072e12581f503b6054401383c107b2142465e8ea1039601247e68db525fa45ac1738575113a1dc446c41cb87b2076c125850918a231341e08ea102a2100c1e28021081205740639323039611344168261017114261ec803503ea076c0a8841108060f141e185c50a4a14243808779079a0fc45ab8b55162d14261ec8509009210440a884030b8a150c2e391a317be2f8c7d7450987b207d4013851f07e2142228fc289015210440a884030b8e076c5ab8fae8a1345f40ae43d9849605447e784110806009c1e18b7f17062b9468b42619c0e37f48928832849707d40ed83bf07b232ac0298261005a092c20182731eaa35146f18147084e0ba21ecc261049607d40ed8403006a05641f882731eaa31dc65c83b7828e109c02b82e982be4032130c24b02a23f3c1df80270036341413085250a5e3b9c6774261877e3f3c68281f503b6319c1f88031079a092c3ba83bf1f9e34140fa81db18ce0fc4201827311ae0984668424b83ea076c0a88fcf077e009c024824b1a0a319c01883f100a63e1467782e90a4a0f343bf86fb00ee07dc8b542e99f9e092c0fa804903b6319c1df8d051f0a33bc5c18b7f02a2009c00d81d505d2) (ReplayFast.packedGroup 6 0x238404d849911ba127c33843818c8a15cc46a864d066a235c981809b11ba127c41d81510aea124c36288d3119a22e407b82b702aa0da41da888f113a0e040f08f09058a4b12322c64501362372322c64511b2235c9818411004e127c0a884990ce2238436288b906624d241ab822c8ce318cc00d92290be9191632c858111ae054404d86d70d7a237445c88e10c760e6c2fa863985e618de0548289076918d647388d90792240a318cea907b10ec618f83b0872f0b3431f861c870f0e1c1c188b683b7076c45f88c70daa23120d6c1ad072e22fa2e7c63d0be9161e1e283c3059a49da2b5c39d0b350cf633883830679156e0f393148a970be48c741f583ea026c46441cb8136072c48d41ad8a1606b2296c14113e91426018913e896f0f0c5fe449d86363b4a226c6531c910d463628b14864700d41e642a9864a0aa218bc4331e250a0e1418e74862b10e42b5409b8d0e026a188c14120650aae70092bc84ab161429640138772004a125ce011ebd080e21484b683670eec927409f84661cda04dc09b062e072c0fa8151078a0f04125839b0366236412a83b5065a0cbc318884100e2027c9718896813f026c18b81510396092c1cd83b5064e22ac197884103ea0cb43188311121e0a4c0ee8203013e1cf212ac09b03660c5c201840904aa21dc15b844a84ab026c0d981510396092c18b8411004e07dc12a82ab05e30ad411342ab813620ba12ac3c507824b8a0d9c31702a2072c04d824b078a0f0430f86c90366095443a83230cbe1fe43aa82ab25c61722155c151105a0ad440e90ab1d0622a41a888b284ab0c5c0a881cb0136092c0fa861f0d92235c0d9828904aa104401382ab20c909561e283c1065e19d441f880103ba077c2e48e09121106ce0a886c9062e072c04d824b07360ed41978327107e22a40d98ff88497245c364891283671fec04fce9326a502762c3887310d606cc434409b8496126418b81cb0146026c178812504c223b445785750ade124c24f887b121a23cc42283150c71026e1258499062e0cc432880a30fd60a240548adf093a095404e809f01360d9c9a485cf103e113212ac31704960cc43f5849d0ca2028c14480a915be104420184090896031c9a482b510563c8c24c80a30036009412a801b004e07442ad444d8a12152c1e48883111e21bc226889c8ab714242a583c911ae220c0ae886f0b4e06bc675454b912621cc443844d114914264388891110a113444f449d8932028c2ba82b7105220841e488228497054418b81cb0496142424e86370a960f0c1e28e870822009c00d802501d20dac115454b87860f1431b8e870822009c1b2822a8a1305442a583170662072c12587eb0ca2028c14480a915be009c284881f049a15d48b54509814605440e986cf03ff07fc471444d862a42aa18bc50903ea028c0a888c50d9e22fc24c8493093e22ec45e883911720f2422980f7118215d42b7880d10da230c23d832103be1e943e587410ab617ec8e2424b92261b3c47f41cb82a21a6412581cb0d7a1adc48a424b82a2092c22684990c6a0bc432288ad0146124c24f88f111ba210c1e48317120a15d42b788790c72242a178c49905e119160a886b7089a126431a80a31152124c24f88ef11ae20fc0e983170aea15bc43a89090c7301c41ed89de8c6b23a435b88e4889b113435b86b911ed113648886c311f50bc600d802504ab127c1b380ea849707d40a88fe5119107d60a881f50d3211320fac151075207d412a891b02a20f141e182f10aea18d42b788791d0e242c31c891106360a740ef88b50c9a124c24f82c7070623c442180f70eb61cec125820285e309540518151120a18e446e83c9093223a212ac1510c72095424c82f102a21b4432280a285e3054436883c5078615d431a856f093e11344728875107e24242498e87063619340ef88ef1166114c07b82c707060bc43d3847b07b6235a322c1d311ad09864708907079223b212ac151075207d2071c3a701c507fe1e488f483a724041e488e4835b0e5c0ff40a383a6104401380a306ba20ca051c151035a11340d680a302a2232c46486b904c222fa0d6c0a302a206b432288c904c222fc36788c483a709540e9813f0ddb006c01280f1093a03a20d6c255035a1682322c15104c218e63cd86d10da623da130c25503a604fc13042558146054412a81f4881f103c012813b0dda04e212ac64504aa0d7440d425583a604fc00d802501e218f405181ad02a21a5c1ec86770c72095445f481b8822009c419464582a2074c05188c70c8a04fc0d68411004e206c893867d10660f6240dc1d30822009c40d867d106220ce1b9822a906304fc00d802501e1206e0d681d3027e006c01286970c7e03c2322c64511f10e5e1cb86db0d8a23fa2e7c0270036173c0ea41db8c8a076c47b46458db61b6448746398c7223fc36088f88c731b643638916872f244c36388f684ab1afc46541ff91961b0c46241d384aa07fc20880a303a620c446441d3877e05440d681d3106a206c0518639103e2304322886d036206bc1cb46458ae6231446188b90d9e19121cbc88106e2226a0e9c1510d0e028c0fa8151035a206c34380a30822009c46286cf117e124c45e81d306e242ba0e9c0a31172009c00d880d07b6074c2b988c283ff09540ff839706e218e412083bf02a206b441a881b0da6))) (q (q (ReplayFast.packedGroup 6 0x3d2c52d8a5690670e9c0514831806a3ae2417c4bd246920b64b886b512e920ae23980ec9053195c622482392c6259435e896890430e9c1d185f0903f18f4745481d9fa204e2277cb0b1ce22c0c3608abc86a34a242778e6f06a21b24568481b95b61b2456c42b984ea421c1cd82b8901b10e42c6856326590b6e88b82da900f11d427348038ee6019c80b82090cce4bc2400c04f00411fae5f680b88fbf3ea46dc47d78e561ca43918e1b100d1f2e003900c8f4f00ec2cd47a588ee35aa0dec033212e06f42308f408beb095c2fa479d81d63c3c0fb85868a3f092428f479b98aa05746374759896a05148a647559d221e4a174c42700ae0ba23a0c4930aed1cfe36a89ee82f305e427f46898a261a2426d473d8f820f8a39dc50d00911cde1d7851303291c962b2925685d3054c174467ba1a62fdc1a584bf08e619ea38fc3af0a262af2376c2530dd91c6e1d7879c8ddb0b9c7b146eb88b60f12341c3730b81037606e80db098919ee30482eb098a19c606d814901e1166e06d802885bf00c481f83cc848b094c72342118cc2160207bc0f70ad904360d0802882070b9c02381a10b32090479e82df1cee436c1a1911d02063dd410880fb020a0432079c6a501e508161228e790b360814800465f8b26197a334c79f014617aa32fc2492261193e1178eca8c9711cc94b4641874e382a31cc461094118de7c885ee8c6b1a1c875463187761d743c08dd48c5740ec8184539880a12ec29c8f1e8c4b3edc80d46218d5217c22fac33b037d0e0602b83808bcb432463a45d584a63f521cecf11061d075602381a10b3639e412281d5073a074419481d700c210522e7c6bb1305127625781b286370c6c3ac849c87bb193432783dc8b7b10f48888eea8b470d7c15c4587802e422a2a6c08f21290afe13a9197057d147e1a4822a89f70d2411444f788061312248c5f1016a488a23ec11d1c31006e00d85bc8207006c0814479803630a2082c01b020903ee00d80fa88db006c602441580362be20e1c01b0385104600d85e4881f006c77d440980363b42201c01b0cf50f6600d9046878b006c20a40e1803603820e3c01b038d00a600d802887870d0c13e8228878313ec05143bf897e369c778439784a645421c3c77706450e063eb8fca86333b2c38542f187463ad414342e98e4a3e2a0f5c22b074607aa165cee1003e3dba164cdd325b50b1e32a92ac856f4b043d942b58ae245aa0fac4ab03ea12a2157c5e71f8109862a8869b0bf611d43ef422785920b2c37141ff874a179c73d416382c610ac807417f931a061c0c1817f131d07d63208f3883e730dc8bc90bd007e15c4248933883b700c41e741d38d761b044c241cb8b0a17e482241ad80ae109c8158003202105461e4815881ef006c0f681f30051028e00d8f4d26861aba04ec1772061026e0a08fc32601009e27d8f4c804b08b41ac82268043051c174401b814600840fa82f10036126404d401b804a4c0c2088027055e0e6c719801a804b00840e5401b8036009476e4021813600841b7836903a5008631981ff218e076c0ff84110036008420483c102a206b424f849909260e0404e856f0aea207c2f580850352098407b886d1072231445e88c300e2175423640f78c961b141c388b3107e23bc4848875058e03da130c8cb116e23cc422887b121a0e1c163864f01ef01c418e80f703be1d6431041ff8a3e026a0edc2cf0cfa19443198f1883a71bb404d409d8702397c0e986c504c1026e04e809b26060f141df801b004210240a881cb0c76168c0be81db056e055419683b5060e0e641b7836d1f5e02fc98482150a9d076e04d81510b4605f404e81510b46072c700863b078a0efc013801b06da0da47d7871e82fb0bcc17e863681f3097c071c0351fdd027604e809b08061024223801b004a05440e585a309360dbc75b409d8c6a0e0404d82610ce2074a04dc09b013a160498181f501c60e6c15b83b481c707d41968580813b026c3298411080619dc0be80e3013a18c4893409d82a2027404d838103a61b5c31a40e3813a0ea40ed8150813b194c33b817d01c6027444d81ff01f205420ffc6530cee05f41b783d882fb0f141e1839681f322a436a88a281c7026c31a88c70b9e0e6c31c409d8cee026c1c080e30b9e074c72f839b02a21b540ff90cf26060b542538e3306da0adc04e82d881c70c6431282cf0702104401381510e36038a04dc09b0bea19dc17e8403081218ac22340e385fa19dc0ed86af1c3e13dc2708863117a03e432f84790ff2200c45d8e7d0dd611f424d83f1022a20e204dc5870a9a026c0fa407f80fe464a04dc09b122a026c1cd82d50822100c0be85c7081e39ac07182b510cd103e1df8c0323da084c10783b4856b0c6420883c509c213dc47880f905b211e40d488e90c824d2a0bec09b26060e6c15a836b1c662a8c42d840f108605f460088668a9b15340a845878136161a2e4c2f70652092a2c3c8ad03ea0c9c1cd86530b0e1a0c45a86690c862454488930308220f141e081510e6e38242e483b506ca0adc9a58879261606a43b5873f1f391cde1939303076a0adc2bf4675a0de398c904464581fa12a22fac63b0be90e061c082f18806102422342af855e0bc21c0c8d70702236432288e10ce31af40a8464591ae19141c088d92606054436b88b9056e0cb43f543818702) (ReplayFast.packedGroup 6 0x83676a905e8237016c10c40f38b2e03ca02dc20d019a10cc7128bbd1c42017402d811b080e16aa10cc0cd043238ec85482bf165904e609c813d077e168a4cdce5923510fb612492df0b26017c61b83ed13ce116c42d41eb8b2609241a3865f03d62ce244ac4af1129263e7ba87a690fb10b40af887d1b8113c627889e6931b091c8df498981b605241a38b1b252e0c34183902891df10c4477498781522cd24c2c02d009e3a9c806870b02821bfc5af8d5c84c708ec1a390d30292104c58d822b003208ec06d90d304c60d2c0a48347082613041359029239208ac186909289f708ec27d49819fa22ffa463c4190a66006c46848b1995a4044640459b84a222c229ec53d1c0908e6023823903423c54463859a92ff14bc931497d9d5e2772057c72122da02ba1ecc43107b125de2a6870b213125ce6068c0900aa36ea4b8c5430b263f1a4b6c5851c51239625b885a8e73143c47242c7858e1ce2271c42d09c512462208490913b052444e496580664be2480c51112011a262098688857310cc15c4269834a09a2122c4190489246e21992da922f106485d40df8982037a236c41908d907d692a81f490b7216c8e849018bf648da42cc3bb10b212b4480491588061a5a266c3b90066161411b852f0999244e202844692233abc8e845f584662eaa057ce1b0e4202bc2fa812c8edb1db41a0490f819e41d21f5c42f07d6474c00a8f5c921b21c4575490b81522d9a484ca8b146e0a74540490782be054c66d490590e226fa33ac5f90ce9240e24f824a904b209428049018bf2161412f80571022178438686990f0a44b427f4825904a13fa472c3b9011643cc47286fc87df0fbc5b648ff869a086a47dc667049523e62428167022d23de8718fe887270e4c6e148f5a4263372479c23b0686366a15ac2b525f923c60b8827d1bfd138e70d84e291df12fc1e248ed94e601c44cd410d809a043245ad0d702a622d2474c593049219ea457c1a1115e486a473c1e7206123963cb84af24e23e92469d0550906234a33dc67b068e4422471ceff096a41fc2a648e1827e050c03d8cd885cb0684613824105ca467a46ed0c91915195e0a9901d20850fb632b83ec91b301c452a48d78c0e3a5a46ac6ff0e46489c85248d3809a3a72468c59313e1233634c8efc87ab10e48fe856307aa1e7c40148cb8876019424384830fd52326257933685cb0b9430e48c79eee4a8a0dfc23f037d231624a9132918746c4809489d913a346a460c68d0091037626280dd08b203aa45fc4b5028a43ec86b44cd899a41ba45ec4df117730543d948b9846a3b0245bd0e90ee9015611a8055012922d670e906280ab1c1402a86fc916714947d948b18d26171a327c64f0e1522be2c98249200522b61a58696915741846e247cb828a455c00187ca9153085481348a787762162415c2eb1055229625a84af1afd228e72e829e9143423404b4669846e19a48ab43ed8caa0fb202ac74f0a8a386c02a489f846608d4672489b807a226a44ecf11205a386244dc215266119d62c2867491330c0417f806b0811225e9ab829301c521ee1dc887b0a7522561dc887b1b81224e38580ac90b321ec40844e389c62162448c36f026d2006016880089c720142719062911f036c6c1488da266496c6ff488b9e52400a444d11d0bdd221e2c2928e910b12bc0a3850f228d220e2bb928b0b012206016914e90ff0a049a3487da3562ec239cc5ef10423a22334c00f1c2115662cc86688727432c6e64055846a17e42c2825f085a1f6426a8e45100a204483191a50bbe077c2ac805507261ce243dc71310a518962c785910c4920be4178b0d158121e68fe8c2e90ef10b48214875a0fa3a6c86b4873806a453a438cd730d561a041e24105a532008c082486f847e25f2436cfbf0d4206fa423c9ad00e2292a35fca4526222982277cb0b09de1afc36c86c716211afe2778b0b159a1afc56448299052211a435c48107cd21a656b8aa90d8a2b72433caaf15ce1b0457548658b26402a431cae715d61ad457448618ad6328242fcaaf0da62ba242ec401264d188622082850c41071e0eb8061038d215636b8ad890730fbc93943c188160f02344c40b26591856259868885d3050c1744539897a14e22e4c32b0b91041630a8854802f005c08246c38d9e1b0a417c6d11071207e329881e848b150c1224623a5ce188a009c08b002516762cb882e8a3f167428f44a5894a491242dc537162d2166046921c90af011c4b647c58c5e1f1242ac60d1d55095632682548c47462c31145e38bf6178a429c08d12ed214632c89fe85931634164445d88d63f62193c6d51561021601e9103010a0c9c79a410588ba04120e7c327039d20b622d8104891720b44b94105820a122a323c6950c8d213e4278d3f02a635da427c15f02ae347a421c6cf108521368fe884690973d2c35c86cb14c91cfe425873f13f61b644f6473f8db61cfa425c9f913ee1b5c4f54849960e2c1435d8abc908f405c835830e8b9f258c2e78980908b005c7a748239046211436b86c5130d21164bf86c11305210e36a86db159d210657686d515d120fe41f89ed13ae0a444f2483f907e0a5414989d2907f274414e89e0907b488441d8b090dae2b0241dc6d10d9e1b2455f46c38db61b0c56948398d6e1b3c56141d39312074c97d8964906f252c9a68948906b)) (q (ReplayFast.packedGroup 6 0x244a06ec0dd0fe6037407982e9014a1c3640a8ac08d9b412493242e981e6037436691950b2a337467b8d09096a050c0a9842705d116560528ac10b2a1c3421e45958c362d745bf90890b5510f608e803b071e4d8435484050a2a16f47b8843d0b460be42429103095213fc33085730aea1a942ca470d814a2b0421e87aa88f323e49b08479071d1b3605280dd097e03cc21e851515824d841c785bd02ce11e620386a908f1168e08e803b0436440c3338665252111e601d84bf01b610f49a781491a36438c1678479058d03ce71f80f28ad31454227912920aa1aa4202806702e62f6213fc4bf0a2a3dc421e8483206e462427f86650ad23bca079c0dd04fe0a2405485a3232a03cc6848cdd02a613ea079d361071e1aa420384050a2a16f47b8843d0e1a0fc407984fb0d9a053c0a985250a5e17a45618cd28e1b46542de8f71087a343466c851302a6050c93287a90f66386c39791190326095c08785f10bde1a942ae8f610949168e06e9361071e1aa420291950a2a16f413f8289015210f40b382090e4a149436685a31a111b3601883f10c6e1fda2d1c5150b7a0a24054838f087a4d8420281670d52082439282ad0a4a101c8ca80310b460f343ba86371f3234322d1d1950b7a0a24054843d07e23434289868d0d9a485452c8e5b00e215942d146cd8b7a3dc421e81a3062e22b430e8a590d4a01c497785a3a04226e218bc47314d50ab631d88ac84ff03748ca828901520afc08d8c6318be315c31b8c670f52499206ec27f05da09fc06e84330b1a443c03680a51c46033c14480a9055a0844483831709f6341a18bc0a5062e142c0368e23019e023421591e90e161c343c284190772094448b82c90aa2032c66c88a502863b2a108ce23083210cc2c6910f078a1304261868912223abc2ae82b3042109fe0a6827e89f70fc421380311d4e420c851870d0a4a07dc3c28abf0af509be77e826f11e613ec357427f81ba168c48386cd1a1e336c5b78b710fa61c2c88c930104ae341c7568ee51f42450c1df8773092a120400e801504fe3c923e9ceff24ca344a366c5a3120e0374366806d014a033c4838175127a0fc479884751f4233cc66c8d090b5634323cec3b91f191b368f4870f0f7210ac21984af0a1e23322d1c0dd057e01b4052845d819e168a10cc1491636104c68d8f1102f640b418681091056117479240dd84320bb410c80dd18c2057c21583b90d9a315c25c81430f3a316c3eb89f518cd1e76287842b083210cc2c6808d04a23b2c38587b714311b3658e84330b1a1064052834b078a13044ee8ad281bb0c5c28584331c9e047436683170a160294399890701ba336c6898143096a1cdc3958eff15be136a06ec0a50e66241c18b850b0866047401d84190b1a12bc05687a913ae1a1c7d5813f0d2603741e24733823a00ec219858d221e106406d8149078a3fdc0748b1b0d123f44290868317a51b3620c84330b1a029467a804902be12bc1e280ad0d121ca43d4873302ea33540a184db032a1a1c36686d10b8215bc5144733815200ec219858d221e036c0a48ff70aba3f4210cc14d014a2b8410c8c6318b627442cc8c5b019e318c0a49013068e31648e4852f23323a8c63383af1eb248544b04731846614bc01d868d0bfa3e8c5d585b724561f4c230813f0e661e721c0c11d029220ac1d142198c1e241c10c8cf719ba343c257814308560ba63eb87371a2d086630789070432336c67a85ab1a250866307843315ca1eac48390cb095e143c2158af70a5e00dc1198af9028616ac860880b0fae086439887a9032a0ba41c08fab07563a048584af999b2338483687d11f452bde66985ab19dd1eae2cc910f0f552b9666a814310161ea493280488c1f036c08e803b014a05243074ae188660ee45708c6318c2057c28784af15ca1ea415f8c5724ca319a572c42b0f2e2bec27685830d323e52570c2890152046a56fc68713ad2b7628792ea95ab2fcc7d54ad3819e388a568c1530e6d2b3e656880b18fd222621e84ab094a199c2ae88889587068c0eb8211842218723d7c7af07951c962c087250af5059e0b385e895830e3c9b0841b019d233646684ec957f15440654abd9f3632e254ec41b26c129967488eda94b736e47cd8ddc946f3e6c6f14a198856057c28784af1cd2423a31bc51508663d54202840700ae109c70d878120da389c0a782570c6d27fe10a803d0af616042b286671eea47ca4fccd9708ee356a4fac15f242127c62868cbc8f5f1ebc82f49ef8d7a2ac2164c433059127b630492b293d735fc6f788a5028a1a347d84579834615e24f2cdeb1f9a36b218ac3150ac63ffc71a857693a7274c68c49e18866106420749d78492245a4e2c4190b1a2f4c1bb85c0931705fc4c589d7138913de27b83c493bf4c346f640ad8856386c3cb80ad09da095c34c8a7693bb1634219910f083209444ee8689122e18ec839498f8286051c66f4989885e472a307cff70747036c0a490e316360d1c4c491c90c1e069c78083a3131d275e087818f0b2d274e6c88dfb08ee37a24c6c15302be3622354c6a9080e10cc2228821244505360a680411319274662b8c671393054c2d549ad9b0e06b46f54995835a35e23d5c5991e7a0b3c08145ab828649943d587368b474a948694597932a28640c489c8877f10cc5d942bf814a098a10cd0cb1a19) (q (ReplayFast.packedGroup 6 0x9fc17483b3019e388c06483a304aa051c86a86fd0e06386c39691e905a50e8e052809108b9032665a80c921e509fe21c91fd071e197414480a904fe15a2174c06b015a0d1421c83b3087a43cc37e87031cae0e8c87986fd1c3647a417481531d7644621d1c14723960e8a21ec345014a02b404883b308b90efe55e8c9a876701ac14480a904eb10e48fe87730ac63e84401801d002a21ac13a879f1dca3c948a183bf0cc212542bb864301dd0e8e65c90d91e890e4e87987031cae051c7a283f7095a2fc47624345a19601aa169cd8715a237e212ccf9b195509566b784771b95038e02b8427006a0ee4046823522aa444c37380e30dfa18b429382590f02089c1ee912b218a114c75882550f923b5c3ae866f0f850ae6652850f028e015c21383bb011a057c25790150c9e2282126cdcb100232720e1c68d0a263c9a099c42700ae3aca035c0ad0122029403584190fe610cc8a18e210a1604cc16982cd0386033c01d811d2562103c07492e108c212b409f914683870a248c180a9181610ac0e6413380d6106471080a5015a024409980cf0b1a10cc88787f3048a093415c884f03861f7c6eb8d9d1aea10ac1a241c3815a106405284330fe61634887824d028e09147108091019e070c16486fd0e52025c1188da313ea367a164c1ad1ad10ae6035843308321fcc2c680a5015a024409983c50d1212b471080cf023a00d415c870321490ae672b81470832450c28592cb007610642c689170b8214942b88fb30b0e115a138c0350dfa42920e1c057084e029421987f308321634887824d023a00ec70d87811c4e095c53b85ef0aa215741f284750386161c1e28681098a3d9c3048ff325aa41e20e1c5730ae2129c2e0846b103d04ce03584190b1a10cc88787f30b3609445e9891712220b2423585710ade0ae40e186eb094d046e3038473094901f611a82371b2901ae08d838f26c21aa42028515086602b4052806b0602182c13881730a0204cc560803b023a4ac4204848f00fa4a440cf839282670a240a380a9175a04ca138c0a525ad04ce144933d130e02a47628427180d01ae08d838f26c21aa428a85bd1ee202940358133158200ec08e843d034608544ff85472206187476386a515e504ce052811b00d60e3c9b086a9080e101428a85bd1ee210cc0e18133090a13fc25486a50cc218742ae8e5a8387046408f902104e23df2099c38f26c21aa420385150b7a10cc0b9820915e61c9435283a324da07d2035c06b158211f421e406b886614549b0840502ce036c1c786a9080e16f499e82090e4a0ab41d1857f0aca1574810806b03ea300c352859d008e070c579813301d10e8e333856f0a390d1611887ca843342d43f681fd1e1d046e08d8433015a029410c830105fa05ec96b834507272eb41d94345814a4b5c02286170c160b3c1668433012217340be869706f208bc88f86fd1c360e8c1c980cf089e3884285840706890e8e05292e522090866056811b074610cc052821902ea213c1d9c3b3132a37621d9c091014a296c23c80cf076606a4173893b24362e1416c8575127d11e6836870b0dfe42dc3d5930f013635721d1c4330122029423c80cf089e38842858219080e05d41a283a3135a057c49e4345806a43cc37e87031c36395c29089eb23d20d12290d25f068911e621985cd014a08641c9814721aa1bf470d89ad02be202c8368d80872711e49688f9b0f4a0e4a23cc057084e00d4808802105d3362c7cd8d6c833f00ec17382151152161c29280e905d2215a08dc0ad0512046c8c18479084e07340cf449b9bbe200465341cd930e2004605419f8866029410c80ad0236460c23c8995014a213c056918308f20ecc0e68461033d11e66eb91d919450ece213906d0e161bfc85b89851915067e1078e01033d07360e6930d1bad0736052884f00ae41b438586ff214e32940a3904a823702b414480a9023602940ae8433039a08641d1c14721aa1bf470d83a30dca32d21d1d1e907e237aa0e6c1cd051202a421980a50746086610c910f04990e8e01a83a3046e429437e87031c36395c1d991e907e236921d9d0d9250e32521d1c4330746142c8a1840704dd0e8e88f87031cae1bf470d8035068a47a41f889ea868b386c0a390d909b62b3c346842700ae4264643424d81b608641a58149026e1abc2f592ef0aba4084415881d0c3a46648d0846b01bd04de1a28821026d073614480a9041e4a747008525033e11840a38fb2833f09341738047039a067c4228f0d10ae0464810827107664afa174c13f08c23eca06ec3f10bfa2ba2056c2e90fe60ba417683a305d203746788cff02be12bc28780ad0e5211e466b814313ea341223cc3a305d202943998ad2874703741748e3f19fe10ac5b384330b1a443c20c859b04a22f4c48b850f0c760b2429083c50c3a3f44235845b19ae050c96a810f023a195c62e42e9814a0ba41d1870d07460ba406e8d010b2a037417483a3014a2b045b484788747053406e8cff02be0ba46788d010746335c2d58d0487470ba40528149068e4724869821908662084816882b0746033c95242e981ba0ba471f8d01014a0afc66b856919fa18dc3d492651a090ba606e8e3f19fe057c2158d010b9a0afc66b84b905d231748f4870b0e1e3bfc39187b90a1e49948f790f885d338fc5b3811a81e73864535889d0936) (ReplayFast.packedGroup 6 0x25c7fd80011b720e041644001812e3a140268093000201b4722870b0e221bfc19f874f0a8a00a404d87f3042d026e12f842d09aa08d42fc90b7220225b40ef91a5040246d421c4029812e3a1402680931c8a1c2c37f811d0b0e00ec0008029042e08d48d44029839a02948d180291b3d025e04981cd000202940fb80ad0a2a36ec6078de3012e026c2fd81291bbe47dc1028d9e815b02b410b841900023d5478991291bae102c0d690d31aed085e0008ddf1eaa41842028dd9035a434c6bc40ad823a495404dc1f7012613540008dbb20c236e430d82c911f223fa04bc5151816303c6eb82e9035a377c4748d7681273e7c0498419039a00047aa8de08127073400080a51f3e37846df8de520c208d404d8dda80030734036809302be3e7c6df8147261a143c32b834f00021ca43d49175203e085c0ca409389c2024c0e68f9f043237947cf81cd012e08c40564097828e057c04b88a10dfa26246ed42199b821c2c37f8f9f02be46a41178219182630440f788d51af1086637f91a30159064673c802910c2161a056cf9f039a02941f688af070236746ae84b90159024e215802100da024c11a815f21be141c3a785450322097c2fc84d50fb24404271896d234a189c37e81df0a3242dc10087bd0a6906467cf81cd0322376c2178813186d06460e680a50137026c1c08d7a82533fec2b89178812707347cf80931b7e16149994093839a3e7c6b48dbf0cae4c34019846114d6364a010c129004200b47cf8093049a06448ec8972832300848ec83b9049a04a4049858504320644010842d011a35b487981470dfa3b143ae814f095a346a126c02123b20644052824d0252024c4b28191057e4aac6b0424d84c6362a049c093043204a4216824d0042024c0c882bf23b2361a0bdc1491a363c448cc817b06122132049cf9f01260fe41c98389043202a45fa88e887f3024c15f839384320644010839323b235b21c9c219015210640c88021005a04a4216825107122ed485286fd1c3638ac12b85931efe23440df8fd304d240848664389a3b20082049c1910042024c8ec8d76812700840168129085a0e2404986fd1c36149c7154389827e04a42e680a503d7098c0f542198322008401681290b9a0294144853b0e161bfc10c83890726024c09f81ea872714ec38586ff014a3e7c14485cd234622bc6ae4389809e00b48ef83891f3e35e21c4c53b0e161bfc027802d23be3e7c6098c111dde08bc0f742b9845e2f6c5eb81efa36219ea014ce79034215ac01481ef050d08660948021057214ea0c8c0210252064437e8e1b10ed0646853802080ab12bc5e740218252064402a8219167e2d0c65a80211936164c124867b116a3202010c055043232d420c8021195a064401a91290a160c6e0a389e7047e114a02ac1290b0a064401a80a504322cf45a0805519364ccc1318c80843304a40c880350cad06460948f9f194a32ac34d842d02be1444257865709da000483440218322008410c8f9f194d08660108057025202347cf8ca5202a12743854021814a086401a83d70042098c4584021806a015c094842d0041086601a819100ae04a42168219004232d210cc129006a015c1dd842d011a16148ef8c9b202a12bc84241918322086415cc70b0dfe43ca10ccf9f08320ae20c8cf9f00ae064480a8ca4832304a4646803500ae0f5c21688b10a4e02aa094c65d005a013c094842b0041058e11a8218825304a47cf865d039a36246f08c3b187e058c4748df682c70e4c6fd41299f3e19740e6802d009e058c0a292f5096a37843818e57035a37b40948461117e137428591e71bee1a346fd41298cba0734016804f02c63e7c6f081ad1bda10bc0a292f50e061cb437e87211c361c142838123012202940948daf131a3a9c87c852d014e0fe419d8257032237dc83a81bf019d064611b852f1a7a1fb470885b500e2133c0c94129805a013c0b18c3d25ea1c0c39686fd0e42386c0a2866b0352048c094804f131a3e0c87c80a701a2034c1c481dd10ae043c18d81908cd700b402792f50e021bd437e872100e6043c42b80d11f0519760e68cb71f3e32a401a842b214a008437e8057131232c232bd0a5069e1bf2327c9f91b8222d46b04643896212cc3b14637940e29340c38a3c8c130dac1aa82248ba740bc59d901a8b3b24140388a608b2b053c2b4c4bf22e10d3e3cb8e1b085a0d3a29ec4171ea9149e12b865e8a433e6c6f4451d9f3637ea01fcf2d007d13a682f90b51b55134e6c687f3131913162fb8f80869f143c257815f16a62322135c26b23f104163028613069e041224dc04b192614f223cc42d0b0a134c762445d839a32ea22bd2d91021114e2568953227110f63538684887317e4151866b1ee50ece14f85d3054d0e8e1d7869084df166413743498856057c56e91e8868b08d411b8c8885a73bd41a483471ecd02b60a980ac800712d40a385130d1a4a1c7d887a900061c847c141cd9f3e01aa064c08d085639343ce40ada0da1c2c3919011028246ba035c06b232a02b41a280c9012202940e680cf1c460b4c6ef842b09350b4e05680c9039a01ac1a280a50122033c169843909d20ba651b8dba85a7325c711827f84b2329a0e6c0c900d607346058274839b02b403580c9068a0a2421581cd04e9085e7d5831d0c52085a064c34500d610e40568091014a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c0a48c2b0739049e19d812720b5008621b91fd2535000e027825f0bc1000600180010fe60082086c515086247f403780cf2575000e00180010042024405280cf071d03e603784051ea9000e07c8003021a16142168001004210c428a81291f3e4ccc63e83b921e61c1437e85071c361e0409c8c7f00ae389c74e82571eaa11d420383e51f0e175c8a98c788273000c216800111a60082094c00118720082086c003085a00040108b4b168e3e7c6538035021a053c09c84bf028e403402b8128827300047cf8ca7006a008428a8431168e2d2c641844720221014094c06f195d0436000810d190600047cf8ca7006a008428a8431088e40442028bd9195d043600080210a2a10c400185cd0ad103e6000802101f200b4001842d014a04a43f4810d028e429476286fd029e386c43b85151b024bb47aa41299f3e00040108515086203e4001842d0b9a051c762814f02a615a46bc40f9805a043485287031cae1c1428386fd028e000401085150862000c2c2804f085a023405281290772057498287e90eba3a7424192ab1abe03e411b8e37099904a60018147005a429437e8e1b0e0a15142838f9f0002008428a81390252498c4b285f70a4a2e1423c8d9c827308ec001842d1c3638ac3c08001004210c42c2802d009e02341dd93351d3a12d423a92ab07ca35742eb82371dae132453c4129800621dc6be410d8002008428a8431000610b42e684bf069a051c762814f21e2408c28240f9879213a2001c1cd0005038e853809b9d361cda035c20f0471000e05280910002000c067838f0041000e000802100d614f414480ad086221e47aa840500de37d4071806b0002008429e8289015a10c443c8f55080a01bc6ed90f30e06395c37e8e1b028e1fcc6f885150136000c9438d83111e0fdc0b38ec51c5608240a782570271038e0358001004210c429e8289015a21e47aa840500de1fcc6f88df500060d346c1406f8a2a10c42418bd904ca01ba056c0a9182d01ae00080210a7a00040108515013600b48088427009e10c4052806b0fd235ec06d84bf028e40340a780ad027901ae04d80f901c601ac29040e38002008428a809b005a40442188d711b7e12fc1f880e281f33e7c000802101f21fcc6f240f98002008428a809b005a40441f88427009e0004010843121e6051c37e900d21d212fc269409b8002008404d87f308b9038e98e90f2813700040718cb1028e026a071c001004214545a88b4f00de0bd481b8c85000632fa037c4831ffa01ba04dc0011f3e32a486a86fd1c3600d40108515086240448368595190901f682a8069086247f42418515225210145ec84ff074e01be94d902124c101ae1f880e3046a225a000d183000100a682c805480030004014807d07da1fcc04d8593083201bc01a806d014e118487987010e061de472b83cf22b214941fa85c10f1e1a1c01a83c700d6277c0a3865709ba3694612852b0a62190a053c4190b26047412485c71cda0dd41b1913b0455026e02b802900020f1c03580a50fe6026c1c082711c3641b4408901517f5026e01487f3000200d40529011076e0e046b64097812e3fb430e86930b81025e17586468127150c10a803d1e6e28148e88fbb0b1e196a03ec03d005200041e3806b014a04740c84029964a02940498029070208dc04b8001006a356c80889f920c201f2014c0970052000401a83c700d6026c32b90f31b961bf48308e1b1b8a41b40a781048137025c00080351ade095480888aa812f024c014811d000208c411a88b5012e358c5c281470252115c6c040979c320ae2049c0290002024c12f80f9223e1c1437e874f1c363914831804d1d0a07dc26a82a10bf637cc74281f709aa0294830838102be22d46c340938052000401a80970126371483086571b95024e04b8001223e1bf470d8bf90c3600d41e3806b20224d94713906d1ade372c12b8092812f00a42c2842d023a00041dc808d014a447c38286fd0a0e386c3ae84ad012e418444d809b0c9e14bc71b90b4813710bc830861b02f5025e0148001223e1bf470d842d0b0a0ee430787050a0e1e0408e8035012e015c80893651c4e35b40cf84310a2a3a746ad84750a5e40241f24097a60a35aa014c11d00020f1c0358029012e374411b819f1b31025e01a83c700d608c411a8db311862e146c68129202237c2014c029007600041e3806b012e026c0538df70a3a3732053c001078e01ac0148097223e1bf43908e1b023a3dc428a9255021a30b46d4921f003a007c026827b035a360c0a081532132029c1fb825720ce04b20d6c097005200041e3806b021a11f46d4410d800200d480883c700d600a45928c391ac9041628a80eb886215a2056d0250a09026e1e3806b08ee4d94718888f021a36a204bc00100520f1c035811d186e11d4217906111361dbc6d7402980020f1c03580290a5e025c6f89061085e30dc4098df6812f447c37e8e1b078e01ac6248c47006a389c808936520da095c6c68df70127053c08284310a2a12fc1a693588053047401d8001078e01ac014911f1d82384438286fd08c214b439a800505aa03bc06d8d8d1ae23e6c6c8402983ee3fec08e803b00020f1c035911f1d821c1437e84610e6a386c7428587003e013407580ef1c6204fc0de852d0052389c12b8ff306b60892014cded1872360a000cf9f014a) (ReplayFast.packedGroup 6 0x10c428a8f55080a04b408280a502a6072c0cb848302f21f8a0e5c1530a2a04a40828f9f0002072c6708cd70bee144c1f88ad68397002c08241978002002c66c41538a2a000c7aa8eed025200047cf8289121607346818cdf02a613ec07c8d0a825b121432285e8825300047cf8003020a015c0e68c6518ba04b40948c60825b00047cf8c5d077204140e68c650b0a10b404684af02be1d843db805518cd04a60058c571eaa101428a843118ca319c2fb868d0a262c1456b88250252149429783c918b22bd4107848f0b0104a6633868d160a0ab457f4003800610bc08281cd000202940948c6518b6161412f85f9025a318428a90550906033c02692bb230e1782096c0011f3e31741dc8105039a31942c2842d011a12bc1ff875f0f7215141028c668253000c0828f9f039a00040948d0319e216140e585f90aa246240968cfe82530414000808d077204a40cb842d0b0a072c0fc8cf5095e1d7c2a280490bee45120fcc1050252065c0e580450402000a0cbc003039a00040528b79021a065a033c2f9060a019c414406980d2159c72a4197809e07340008d11039a000467c8003085e04148ba850f02be472c68c84750e521ea440b923f075e065c2108659241904a6001842f020a0734000855123120f9c23a81291e623442094c551085e0f9c23a91890772013c000808d085a16140948cf5095e1e741ff87130f7245ec2ed873b09cd04a62a88e5500d200542179107231247f4000887b095a12d42578b6f0252336a001c105039a00040fc80030aa208246328c5f18b610b42c285f904be177c3f28713102108260fc80030aa204140e682090002342c0e58cf2841307e401880030aa2041421383f101961e0c3c587770df61c4c7298217221a08247134217820a0734000808d19f2012410b849d19e908260fb825f043107e600081051f3e07340528d0318ba33c467e8b87114e339425a84af19ae33fc28a80cf08a2404a001c0012236000c12687cf0002316c0e68c65020a17e42c292090472149412a40038002446c082803103f21bc43ba82250a4a15ec0fb800307e201da001c775044a07340008d0b1a1a33cc2fb800283f3073470d820907e20ee408281cd000202940fc8cf91a3217f4067896e844b00c40008224847304140e68001047209343e7422582ba089467941f99c360414000808d0b0a07e429d8fa5042e33d2104c0011a1614ec67940038b0a1dd43a3825f0412000c36082a484ab00045c28c58849b00040e68c65260e316a11ccc6524c6319a112c1cd000200c40ae8d0b1a1a14ec3e89262842f029410b42198002073490d8cec842f1454067851312d5082600080310a761c443ed820907960fc491f8d0c841314ec38887db0e160cfc43d84af006200041e484cb098e1c242d982970dc2344c68684310a2a2162102c4af085e10b434d85e30a1a154472184e6820b015c0008c631f3e04146804201814a0432082c00100ae2dcc5ba81051a1203e40008057039a345468784af240e0d22082c00100ae073427d814f02be054c687810519b907e60008c670a7601220d6c7a90f9e498c1e88420815712d4826926480af07340558001014a06b402b87f316de2dc467a825f03f2033c227850b1a260ebc8b7820083f3000402b87f31a26029c230805700021fcc0558cf5035a07e468388110e163bfc5b88b6f0a26484c100c8e919b507e605580a51d7a479c0678c37091a029a0f1c0011a1a33cc66c8513075e097c8b741db9e26150c7dd412d8002341462e869b0005049e270869b0a1a17ec99f405782be143c25781ad085a02ac00080a525be015c0248b8316fa2e0412f8dc110fa23a438587110e1e338439187b902863e0c096916f218213b4007800701a60354339838d075a22bc3b58cef0e3a1e8c38b8a0d08f607e42aa81e280af4b7c124815f0b2612bc0d6842d0156000434d805506921edc3df87230e2637045b28c5b11d20fb466a8cf302863e0c0968057024d06fe2fd920a835b00043f98d1102be06fc63281ad20da0fb468541bfa3d206b600080ab16f62de467c870f0e5a23a44c789f51a3105ee2a1885d1e2504ee45b815c815700040e680ab230631947cf8d0307722dec5bc8419011a1fcc688842b095e143c8f48f3101921c2c23a85830eee09442cd91d11d96263c2928eaf03b6118406f40af90d60f9c7578740815710644688687047e164c299863b25a602ac0d681bf0456095c0d380af004612bc216850f02be04ec0bd805482771064000808d170626047e88d0d02760eec88a813f063102be257842d0002057c0bd805519c2050c05791f082f705ec3df41ad88322344299867d06c60d0c1a380a525a608fc3f981750156057c2e6886d0b2609a40008541035a335c68281430d3627320d6c001035a2e0c7579021213506b61dc84af085a023402a869b0f6e1efc51587610e262c8a055c23f083223443f98687085a0004689851301560d1c4838cdb096a050c05790ee815700041278ce90a66150467f80370a6e2dc420c88d10c76149411f859325a606fc1158257003e2ebc630804f01561c2c3bb815d1a0e10bc4f383e91302116c27b41918b0a1312005c1ad001610b40c881ad896a1614216897710a6001c3938f82827304e40058191802240aa0bdc713211d05761f883cc8273054c2a688928253)) (q (ReplayFast.packedGroup 6 0x4b52008c41700be10bc0b6809f07aa111c17880110ba60a1a008c1f305d10036008800d24a507ce20b842f088e3d542fb8585082e09c41f58429035a1a6c2a89216813f033c8eb405f80be10bc8bb820100762c642b181f305920bc41568ffb080207dc3d3819b013e0fb2200c38d011e418413884b9253e03341648f9f055a4184138842f22ee08042b182f1085241ec1f6c3ed050d059e34685130bfa1c7c4fb836f1609051611a90d306e904a620b841b080a0ab4094814521a60e4a094c4170252144c12a4129882e10641ff849d08fa105c21c83b708360ab420c83ff088a101c202840108f208ec067802d214e3ec438184b5095e395c1c9821f09be059c23084ab0cce04a223cc47904a91276346825488fb043c20b841b055a10641ff8405028e095434684790a2608ec01690a71f621c0c25a872d07262fc40c94479819a3e6c11c43fb9fe22f42106c20d258504ae00883fb02550006000879a88ef00042f2445d80022e5a22bc001172511460008b94887b00045cc443980022e2a21bc001171d10b60008d28885700046394427800231d2133c00104cd102e0008d4887ff00046a043f9800234e21e8c00118d90ede0008b88873b00046a543938002347a1c6c00119810e260008d2686eb000468e435b800231a21acc0011a410d3e0008d22869b0004664434980022e3219cc0011a550c660008c6a85e3000466742eb80023152174c00119a10b260008cc4857f00045ad42b980023492156c001198d0a1e0008ccc84e30004665426980023542132c0011a75097e0008d5884ab00046a2424d8002350a11dc00118dd08e60008d32845700046a34225800234da110c00118e1087e0008d3e843700046a742198002354a10bc0011a6908260008d4c840b00046aa42018002330a0fcc0011a5d078e0008d3083ab000469641cd800231da0e5c001164106ce0008ba2832f00045ce417980022e420b9c001174905b60008b5882bf00045d0415380022e7a09dc001173504e6124865f167202d4495413385c23d24012412d884a41c2094c23b04d209ac187411ba3164b9c7b2862281d3007400a80e8822f150c0ea410588c6119437740a5803e3f8a046c8cb226501f64de86b5137501760008d5680af031c227404f818a113a021c41b236500fe34d83f112e9008621791fc80030534000400b897a19fc1e240038836010a000c0210006015c0e68001011a002c7cf8d031a02341467f842d0a261a6c257815f09da1edc3dd81b30a8a33f44028b3119e1002e001843100420734000800b16f22dec6818539082e00fa005c003267a002a010c021039a0004027805d1a22015c0e6800119f234545bc80031a32272466f88f900f9017602780210006015c00080a5085a01746878cf50b0a097c09c838119b50176001800b839a029428a80c900160c0417e861702e61ab4579400b814a000c21885150192047492a906100ae0734000810500ba0c242428287022e128c0a784611eaa078c202840720da13fc38583a11dfe0cfc114822f0016144c96188f48017015c000800a820b000c08e851501d649547b8811b025a04141a18f290455041608d812d0006047428a80eb014a032492a8f7100760734094858701d20d640824129868604a2096c003023a145407592551ee200ec011801f01d23a14099821f06e604ea08dc003023a145407592551ee2046c0968133043e0ddc09dc221034e187425e843c8267145492a81cd014a0d0c79481a7045218741d2855b24460f62096c51524aa0734052812d1115002e68b800b19c104b61af81299e7e0e942ad8af2823704fc001811d0a2a03ac0528431019249547b890610076015c0e68001011a3a142c3801f03c60d0c7948f3f0456095c1d282f11fe6389c28284610e1612b477f81b309b2144c68b4105839a029479f83a505e22bca075c60502350176001803b023a0734052821b1d0a161c881801f00ba438c33382e1050e182419c40c9823a495401d80db11f20d3496b814911ed01f628a834d023a4954830803b0436440c17b88fa809f460c00140218006460c0af8003039a0004052802119f2013c3948381131e1cdc68c404f82be10ac0e680011c361e5c80a906d26ba01345958d0a8043057c21580570002008467b8dc10e1e1ee402a8d168043057c257842b077202342c288950ec21edc02a80488007008415f800280430084094804f020a3e7c0e6800100fa34444e98cdf0d9a405203ec021026604142c28129000203240058cda8043000c09480011f3e0a24485810500ae10c428a8f55080a01f4333866101d6054c099812d032e120c3f18265004104ce0828f9f0002002c66b40eb80fa198433380030a2a3d547768405025200047cf82891216041402b81cd206e03ac09d812d0266343209dcd05026717dc3468513115a2c12096c42d0862023401883f121d21bc43ba910d02ba0f2c0fb85250af6154406581330f06053c0d98af30996131c8638ada81d7340c68c8d0b07e21a3428988ad15b501f600185151eaa3bb42028431025200047cf828912160734096817900fa03ac50081cb0a4a340c685803107e204ea075c51502da03aa0e5c1cd1f3e000c0008289121605e403e84310a2a3d54202812d1dda28042928595085a04a40828f9f00023a9c385833f24c6341427d8d0c82f3) (ReplayFast.packedGroup 6 0x114054861b0d36031c59a84af21ea2d9c0a3802d04023ec449c868d06d6439c6084201828e00b47d889690da2260a0f5c50b05fe0bf41798301059a0a241d783b5037e305c25781eb25622d3c8ee8b7910ea37245df810f00bd07ae60b850b0c2e12641a88687224e21cc1768b7883af3e7c17e86170d66186417f8c0b18763104054817d0bf60ebc0eb8ab7091a12648998ab910ce15b461183db158d075e7cf8c0b02fa31040548c3b0bf60ebc28582fd0c2e1acc23092b1167e258c55780c307e20f245b78c23158a3724899925900e2124c2b886be80d702a40be83af00d506b63b98fa1002a06b42468495245106b62b1861705fa10bc2238407237106160eb82aa821b043410d4175886a10c4289821882db10d421885130a1e0862090c4230852371a084c3a5014503ce1d280bc80fb01f44df40cd94c2297435a8a5e815f07dc979409f9f3e0932042c9a51552061450b406f87e2016a035c5fb159900be0fe802f046617e43a88e2e80b7014c16f401180b60e34461801080b701ac1a6805b05e2042414384250776161404780ab05d101ae008806b0a920ab2035c05b05e201bc2418271085211d41dc8109050e1614008816d057e0214287922f00d60e32037c06f085e0f9c2a8809f04e205b415f80f8813f042414382e90d1a016c17885f70772161400884af08521a6c2ee87dd0a9a1d841c688db062e22b2037c42f015e0f9c2a88109050e016c178858505d217dc34680cd082e0ab4037827108521a6c2ee809f0fb901be066840502da0afc03740cd85d210bc05783e70aa203347aa8270819b0424143868d00b60bc42fb858508521a6c2ee87dd0f323bfc19f81ad08424abc1e482ac815f02bc2a48010815f120c1388475015e143417440af80b60bc40848287055a09c417480a7885212bc346869b09ce1edc04fceff067e4ad421040858a1e016c1788429095e042414382c905d21a3434d890109ce1e5c40b405b810a3e7c1568109050e0ba43468433002205b415f80af00b619842498667093e3e841a683f105d600f410a8819177a440c00f80cd088a0b2448a83af0bfa465c565405b814e03cc084828705d21a3400881a900b60b242fe82e705b22a8202dc0af1f3e0ab4008816d00b609d404f82ea814f03cc084828705d21a3400880a7161d03ce00881a3010a145413882e908660424143816d024203cc1c681750286055c51489cb0bfa0dbc1648a1d041e09d495f86c50afe38245164121802206a416c80850a2a09c41748433002203cc173838d02ea050c0ab89c314260dbc36b8a0e815f021428a8271086600440d480af01e60b9c1c6817502ae288c16c8a10815f0214084828705d21a34219801102da0afc3308499093e02bc0538ae8815f27b48638f2505ce17ac076913b0ade0ddc97e40a78bfa02ba042c0a705d607ac7fa82c92286101c008821508660424143816d057e0ba428985fd0e3e2c141b683690576021486d812083d70424143868d05d1029e0368011014e113a0d8c63d122904268f08010815f432416440a7a192033a04fc3f1069900460088f9f0559004605382f1013e080401b8011069a02bc06682eb07e20424143858d083210cc0b687f31e2609c4108850b095e0e340a18251164d0426008834d015e027c06682eb07e2014c05382f10866080401b816d057e394c3ba877f0f021bec03a810f1dfa396c2a8855d0196108c13885151ee203ac77940af813e02bc04f80a705e210cc008834d04020fc41c782710846388c1438e530eea1e047f583e0814f027c05380afa3060baa053c011069a08041f880a70a2a0ba405782871ca6398c4bf40af84e202bc08441af95d618c43ba410985d2027c008834d04e20fc420c869b0b9a21bc4ba40af840200dc04f8011069a0fc420c84af0a1605b415f84431fba164c463823f0a7e14dc7e88b2702860e32053c011069a08041f88053084a00dc053828708321fcc7898271081a143c25788cf15ae18c4378877500ee05740d881af0a4a2a643418a70814f00441a6820107e214bc729877d0a0e498c174409f80220d340578419013e0b2417580cf07e238844b782f10bf60ba204fc0af0fe609c42878419040200dc0b682bf014e118408484330b1a15642ae846b08e6187420185c10a4a0f3c3bd8e570696027a084c0af0fe609c4100803703d6164c17887f304e2106416487b10f5a1f6c3bc8109079d07ae2878fb5242604fc0f5838c84d7103c08e803b0d1215c42b78e85094e007c41640a7814e02ba084c52504d61702057c2c900220d341dd8201050e02bc1788f51208216141f887cf05d604241388ba907020e32135c68712020ba2084c2870592080405782f120821f543da8011069a3d441f882eb0cea118428a914105d2196491f40af84020b2414382330a5e10cc135827115820e3c9b084050d520424057877c8213145414383c7040205b415f906f08c204742d184a3021217a2135c2010a5e0b2401b8011069a09ac3be815d05d6047439882e884d70b2411980af8a0e3e8c174409fa4260e3202fc14901d9004600882ad00be0bac100809f050e14bc17480af059207f40f9c23321b902be297928d05e2498c3ea8e5724ca098c1c6409f885e41d406791e700d21064217816d057e279c2c988d10a6608fc201891104d602bc22c845b2042))) (q (q (ReplayFast.packedGroup 6 0x1ec62b42c98fe6326c1648c7b02ae053462d841907a210d42c983c50092144415d8c9f08521a6c92188d50f6d0b265998249008a07ba15fc4df02a216d215dc7930502092487083c11e86007c7a342ad828e2382155c12922690a1e346825e842300d4016821084ff0ee438087790dfa00b4045842525263e5a138c8e7061d09ae01883f1178e0f8c7b683cb079a077c99d42598c661a5a11fc1cd04421a6c2134159850216645328792822f08646218c41022e4a0c65c411784b2344c08b8df9047e37bc7cf8de307e205640248e65046a3f3438093572226373c6d886f503ee11842928509021e0986173912e84b3477410c4117843210d49958f9f1bc631046218219250632e411f8def1a2609640248fcd022e36c212cc41904e6086211fc21900ca1dcc11f82591b6108fe6fd8219250232e411f80c31a26429c3828507018e012411882611bf238bc820852526b6378a130c23f0432030c68984190b26279c256826104d611c46f1426b8832479c2e0850b0d0e21ca130c23f0432031c02480c31a264a0465c81fd0462310c62085251c22066c89984810a3e3aba12ccdfb04324a0465c823f0186344c85387051886310408b85070432030c68980c7009237e411a92311c5d08fe10c823f1f12012211fc219250232e49978d13214e1c14283843500ca4bdc6209133090e430c92c9317023e232c7cf8de322d23af46fd8df9208238646d841eb829224c20a9c1531f3e09520a9c515043212bc1768011028e142c04584190b3e054c0d9803521e621cc37e87010e061a1c3bc8e5709b2118411f820903d6473c12f85830b8214940ae826b039908fe28582ed0022145410c84af10e61a1c20c823f039a45e47fd857113b508fe176806d121d08ee257821484470bb4008859f02a606cc217843102da08240f58218842b254c46841eb828e12bc23284630772022c43990d50dfa473c10185890dde202434841ada4323162095c35b0256477462b412b9f3e03041ad8435025631ec0639075190605641c78c8719024adc1658c8482573e7c060814721aa1c0c72b872d0dfa1e5c382835b190e0ebc7cd85130e6e066464180f5021e10643f98c8121b22f447d5846108ce1a1c1cb8c79046204ac2fd86b7190a1634236880d0b821a2463f856f0846201c253412b8fb61d3c15186df04ae1a6434d8a771909030610880c1195208ec2368b37166a06b4260812a835b08ec1088b29192e0bb462e81eb194a06b463e4211847647746538c5d042a03046548235046e084210acc5d03d63294287821518fa05040ab84b9018232a411d879324321a64645803301321bf43cb84ed084645a46514215994e03046548b4d1e16325c12c8c5c8423237464b41eb995608ec0608ca90402030465481eb194e325c7cd8a9d18b9080606382ca83d7030465484190b1a12dc59b8b3502571634093c24910b503060608c970476049c0618c5d04fe32ac11d81270186317409591a90e061cb4382874f03d6051c0608c97086a17ec38d801f01664732095c4190476049c0618c5d0182325c1188c8b0b26458479e8865195604ac1ab85fb0e3d07ae2898caa824f049c8b9823a8397095c13041278182325c6538127194a07ac62e8201046a022c28781ca8403030464b82350116329425784290b0a08ec28591a90dfa1e5c8e79191194507ae11d843508361124785812a824f08ec21a81eb18ba106c093812b089107ae060827f192d072e8d48827110d030611d80c71f12328c21283bb0476173406380c10396075c63e808f19563da465385850155075e77b83a105ad072e11d8435018e03047c7812a818308ec06384351c7a08ec06081cb194e022c11d806519460eec6528cab095e494c3d492868397007c8be823a8257145463e84b5039631740a0808f0a1632942148157035a325c65580550f6e3bfc39192870256329c20c82511d95072e20d9363047506b60a0815711aa1cac39b8caa82fb10649a2844f05da033a0afc2ed05d5049e20d843502d63bdc4778223017903ce1408ec9017a007c030839f026a05da06ec6ad02e203ca056cfe109cd01ae21a9341088a21c202bd1a91cb23eaa027cf5b21e5010e0208f550832010c020853d0c2e182c1c7804f008a1a5c02b919500d64b9c0e583b70692057c34680dc80d7015c20c82d1059e3f8c2284057808214f41c7804f080a010c218861705fa1ab40dd841b019e101c953404f8512031c05483b68087010428a84310c3620540278f13002211447cd815e8083010c219806b035a015c00893130082226202bc06b00ae057c7cd92df08a101ae973804280af010c219861705fa3e7c02280a9076e031c13b8e210d5e49f2021c04300d63e7c02280a900ae0eda035c04305fa185c359806b086a3cbc7898447080e105c056817d186a2f0412b8127189905f62fc817d16de143c583869b16fd05f60be8f9b183505f611a83b9223e1bf404592531f363102056cb79188e3e6c629406b82be0bf409d84370086185c359869b0bf61434583404385fa185c3598043086e04ec0af869b00d63e7c1db40438a160bf430b86b3086a3e7c0eb80ad183612bc0be887300862dfa0becf9f05fa185c35981d7015a306c629842902fa0b3c166868725be31342c2837b06f204fc1238b7f01164354383879c815b10d428581eb015a) (ReplayFast.packedGroup 6 0x322404a852f0a1e2304793411b895e00dc7cf82110182041403d823501321bf4390815b0b320a04287813102560d1c0a480db1fc61fd47168019210205a408d4131850216640ab8b2f083e04c419d810f1fc608a400c8ff281e70a0476480f3017a007c03090d32409056e08280371f3e084411a80990e06395c7dc8cbe825b3e7c060810500f6011400092190342090453582b5170a436492c8525025604b464f8f9b197d04b61dc808b008a00040ad8c9b195a08d4096415b8b0a10a49824115a0a20a042cc8417086a0f4c2f880150c823d32082c20b008a00dc65a8115195e108c0828cbb095e43cc37e850f0f2e1e4c43f82c2822b00dc0829169197504161058045006e32d42578b49168a000464e808b0772051c287887321aa1c1437e87030fb63e94101872d1cae16245e8810508ca1c64404869107461cdc34d85fb0332056c36f8325022906b67a183611fc5069e2149259111a154412b896c80f7082c03d81ad08c2011401b814d034e32ec65b8c65046a22120d3c037029a069c6318147029a00dc0d38c63035a11840e68231192222cc5c241cd808a00dc0d38cb5095e0534631803508c202643818e5713e213620d3c58508c206b433a814d034e3164022814d18c210a41dc850f041a07320d3c221035a118433a8045046a069c84b9231191d08860d684610cea05340a38c59028607364618c56835b01ec2308045000200dc0a68c9b18b6327464f8f9f0182051c0d3c4af0852161404583b9006a1e7492992b90e0e1dd404c85ad079d02560008037045e02542158c9d1df208c46484095845e000411a823724d60f4203dc07b012a05660e68037085600047cd83d0818f17f415e4095850216648c58043086601ec2308045006e031c060821102b206b400f81a71e8e1e4c41086af1d2218141149297045e051c09580950e06395c1108d3d17a2323a110c045000200dc64e8cb510ea32f20d6c7551fc505660228158818f414420b82810b3210cc169801f1e8e20cc2f8407b88c201140a68011163e2c7406380c1082e11a42378c671e4a01ec16f85251c2e0a0416940c7808a053401b8c6300221184063852f02b23162063c14d18ce01ee0a6800118b60114630803718c600442fa81ac808b01140a6851500f6000462d80c702ce319a106c08f096a413490941f59266257c1b7897a834705bc2f440458002031c0d18235008a0f448b3812b046e32241178ef9193e16146138b3320ae126c64c82430181068e063800103460f447cd81cc8347031c0008f55082e03040d180490d1a144c90091670255068e7aa84170182101c063820d1f36101c20b80c1028e14541c784910d4a14545aa8431221e18840638f712032068c64a8d3d08c20a0444485ef0aca40820d1c283034615e456190210ade07d2106c0c724661c1428386fd01163e6c65f9041041a088425a933520ae32ca110d013025504f609e801d1dd108360638f9b1929082e7cf80c0818f00dc06385131979080617b832d0495031e7aa84070a2a00dc0a68c63028e031c65d8001193a32f42fd82c90e3e27dc53c835504623cf464840c7871e000401b8c9d029a318c5a58b47085610c40a38cbd018e144c29e85151eaa030420284070d5243cc24887030d4a1cb472b81990e6e043c0a785e90a0211fc10086670c55080625584611f66137c292883b15862c042c040c7806e05346318147071e000464e8cbd0a2614547aa89f70e3e0b243548367076a29e454f866704620b645814001806e000421580c704020e3c65a4201806e0004215826d006e00040a68c630856031c0a38201197632f421a844b080e10a475f8211264602f400f814f00aa1edc37f918d0131080601b8001095e0534631842b1d7e084421a80c716962d1c13b823d16c202f4657822f028e143c0a7842301321bf42258797080e082a000c00102fb031c1398407086a09b471e801f20c900ae0a38e94800300ac110814d002205f40608001039a4adc213843304dd05f60a68011028e00ac1108549063208dc01980990e06395c7dc81cc805705f41008427039a17dc2c2814d00221a34289802b046e0c6410692310b5d08360a680110faa395c8b28263025500ae346814d0022051c2fb8585006e0834767846100563d741084201818e0e3a055c08f015505f6100817d0b9a05340088f55082e03043468513028e11dc18c82370a5e3c9a0bec201039900de0be824f006d057e2c882de806f00dc1758318806f0bac17880c102fa1fcc11080370832143c0af814704750bc67e2817c85d72ca40be42e988520152164c71f0a260dac4fb407b829a01ec00842a9828e266c26d423f880639420bec17d23ce142c75e842f07ae1064164814d0fe6174c067913322d2124c24a848d10e20ba46308c6718ca17ec34d8aeb16222bf44df83f50f220aa20bec7f3029a05f40088419086a010c11f814d00220aec236423f8592053463383af18c200441658c6510e206fc551859312e209245808fa70786495c125417d85961fcc164817d0a1608fc16882e98182164c01a814708320f141248452847f10cc21a8443084e08fc0e685fb075e492a16fc43507890b460a38043205e406c312802b08c2107431a90a4859f164c25b42cd84923f22165c30d05f60c1c18586110ca238047068543043901ee0a6813f0286)) (q (ReplayFast.packedGroup 6 0x19c8c18049029a004408e90b51172078c29282e71151019e08a84070002167c0a680111f3e095403382090fd20fc40298049046a39946e786fd0e024d5c88985250f021bd40fb84610a1215ec087855101960f8c21184750132128a033c0090866443c7cf804300d2465413a856300ce17ac3cf81850d5e300c18a4115801200040a680111f3e010c7108255019e1fa413a8208821b0a8c15381dd04ba0c847474107828e1d5a022cf9f0089041671f80fb828e0042054c98b02fe165c0c5818d1321014656080088097028c1a8404584aa3e6c1ff40418522293a004c04b0012010402480412556078a020c045008200040a68011005a1a3402890a5028e144c38287031f62141c72b84ad096a498c82f814508c214940a880a91f260ce2054c20f2539014602280410bee1a342c28001029a4d7c008404b808a01040a6801112ca053400880090096000402880a9022e01240b987e901f20822028c04b00a1034e2278129088d014602880998a2a0862028c2190556113a004c045008216140a68011000200b40458e65046a17e476b87050dfa1c04347868b0d1a141c3a787350dea16c404c80d320823b348ce81fd0a520a8412e81b301f606d40048edf00e60c74028807b0eb61f0c3c684b1266a0fca07dc02d0626014437440d3808201142fc814d002208d42c28001005a3b5c34681e3002200047328705046a17e42c28507246216c2060c4b1077a00b404580730dc6063c22a91488133096c0fd82a080f70eb438a805182220142025c001008a05340088041214e004402580111f3e09543818e57028e3ee2025c4290b0a022c8f2879c808301ec0258001029a004420c80950082112c06080ce80830534025807b095e025420c8011000200b404c8040818312bc0168099828e0852020c001008a0534008804b00f612bc270804101320304217840d012a1064214802d01160b2c1248fbb0b8e14942a180d30d261aac06a82230d3603ec10b815d07e206ba07dc5fb1306110c58340d5847208c419c40d38832103412485c70d0e3eec29f8525085e02542708041005a3bbc38087030ef2395c8b280d303de0e4a069c15d17ee0d62060c40d012a106401680c10b8e1a1c53d84d6818308bc0a3914c8133025400880010a82406c230809910ba3eec343822f056e135a04cd01b0a821064789844b0932033c2c085770566195408340958a1605b4789407b809605340088045000201ec04a8425013205e401690a50dfa1c043c086f50ef20b4410f927501963de40ae40998a1605d478940958fe6012a03dc7f30456479c2858ebd00020534008802d0636033a025c07b07f205340228001012a086c21484af08ba115c008802d011642940a3850f0dfa1c0c3838fb10f2e1cb472b8bd108c218a4025840b01320ffc1dc879d08c6080c2c487c30f4203043f0847b0222064a060c21b0852139c34d805c813310bc2148f5d00ba005434d880707d1012e3f4804a812b01ec1fc8001029a004404a853d07fd025621e84510fd203e4205407b88a20534008804500020a2403d81f9012a3e7c1ff810d012a468c380842f0dea1bf43cb87050e9e1c1c0fe8231011612bc214879d0766143c04c847507d201340db809f030613b204fc5d90ba2398204cc50f0852468c383808b0f3a12bc37e87970132139c2ec8e60813310a439c409588163f34025407b848200042a483ff034201ec20583f125fa486c29281f700b501ee21781a1051210f422892fd24360ad42a3900307ce1204794404b9f3e0ffa022c045029a0042022c09f008a0994000804b00f6081420c8269005a065c09d87e9073a479c28584af214a051c7d887030d0e395c1288bd10b8e44e423085911fb625f203dc269005a12bc2878147050e3ec2025c04504ca00040cb813b1f3e09343f480f907390116022826900961fcc102404b9f36097a022c25f008a3e6c102404584be027c0cb813b10ea23a41c44001800205340ac8010801b3e6c287815721ee0aa446a91570dfa1cac3db80d301aa1c840068195165e0cf42f9876b248613ac3d1842308f5000603d814d012a2c7c58e804b027e000400c814318ae0d1c86991c9082605a40b28135026609e401bd02101d9000604a814d0096000420290d30286315a000c095029a01ec58f8b1d009604fc04c8c59264a030401b8c630a5e000462d8233008a318421a8c6702861a347d18c570faa0d1c06d90d3241e1ed48e490810826046448088331e9217c463240998342090490d82e7008e084c10380ed01f6467a025c045029a0254630809918ca000462d803718c617e403d81150182105c7c983d30a4a012c62c8233020904560a68001012a316c01b8c63013231942fc8585008a318403d83b9022a309c63386ab0d1a3ee434d87b10f52141c92985af11d60f2446f4115808a0534630800118b600dc63185f918b208cc29781058b6e319a04cc14d012a000462d804518c200dc631807b243231641198115018214bc63385fd0b6d02560a38105025a046c7cf80c1077200dc108808b008a026437e80950256323a04ac131020a00dc7cf8211025a046c04c87050a0e030482080948263041401b8f9f042204b408d80990dfa03041dc808b008a000464d812ba4a6025208dc00106890256082804500020efc0968f9f01820414000811b193e) (ReplayFast.packedGroup 6 0x1c0c396819923d6051429783c9012637cc3f98dee823f49940244119823e046409940e184a2140a058c0b101c1031e15d89e080d7399472e80c6801301ac00442ad855a0022079c0f30011075e0eb800881bb037400440fb81f60b2a0d3c1a7001109c6138800885bf0b7c00441a383460022052c0a500110aee15d8008835b06b4004412181f60482172d283001104e609c800885c703ec75142d791e20022169c3ef00110b46172800885933f8c00442c39072002215fc4910011071e0e38008857b188400442b98c82002215bc7eb00110ace90c800885630f0c004407f81f601fa155c2d700110aa674c80088513188c00442879e8e0022142c0fb15450a0e7d38008850340c4004427d8562002213cc0fb1c6509de07d869e84eb03ec580427381f633ea137d32f001109b607d82e2809303ec0244269a68a0022132c7fd001103fe07f800884c74964004425fa5ee002212ec4150011096e83b800884ab3c0c0044251a0720022127d1330011093682b800884873b24004423da032002211dcdff001108e67748008846f1d9c004422b9e0a0022114d0ed001108968618008844745a40044221a33e002210fc7ff001108763c9800884371fd400442199e56002205dc0bb0011085e07d8dd0817f02fc00440b381660022031c063001101860308008842b1104004421181f635aa107c0fb19ed083607d8dbc841703ec6e2420981f6372a103c0fb19e1081607d8b64840703ec5f541fb81f637320fcc0fb1b75078e07d8be483bb03ec5f441d581f636fa0e6c0fb1ad1070e07d8d6e837b03ec66a41b3850a00220d7c2790011067e1408008832f03ec1da419384fa00220c5c0fb1b8d061607d8dc282ff03ec6dc417d81f62fba0bdc0fb04390316062800880b30164004417981f6338a0bac0fb1b2d05ce07d8d98817b02f400440b9817200220b8ce0f001105ae0b5800882df05c4004416d82de0022058c0b1001102d605a8008816f02dc004416981f633d20b2c0fb19f1057e07d8cf28187030c004415b887e00220acc43b0011054e21a800880cb0194004415181f6152a0a2c70523b61c0209ec0fb1b3233e411b8147038504ee491895d00e2250a099cf49001104c6004806303ce383a096c0fb05ee0e2a095c0091066042405e412999ce22146d2411b9e86002208ac0fb06fa38e41bf410d801202d48cd410781f64c82082c4290d361444921410390a227f450189fa811b023400440fb82fa002207ccd9f0a22368a04ec09d001103d6462800881ab0be481a40d3895e2202068d3290011033e00484bf02d60e8409e8e7a8193218c0648af10d7a2bb2064c6b70d922bba04cc83d1086026436986cb159102664218acb0db22c3a049c02d07f5019e417884880bb0b8402f4051801214540eb404580121064261815e805310a40148e7e806b0d5c448402b884a02aa00bca0b14da060c4cc4011846a3852004c01700ba00ac3468051040a01140a680110012460c1fc8f9f07fe4354381872d0e6e053c01a843d0a26047402185990702040c15c80d110ea1d6410d84610a2a2bcc25186a5090a2222028c05d008a0534008802b0d1a00248c1801707f23e7c1ff90d50e061cb40cc873701ea1c143a783af08ba115c08e806d0bf604340cf80d0802f00ac343841913b610640158687184214943f98045029a00447cf822f00a2087c00b909680a308bc3f984af00a2005e230801680a30174289814d2292004200bc009023a00ec7f980230b0e15c42ba9179002e129a015c14d0022051c028800900ce024c28a80c900a200ac02e814d0022026415c8513096a21ca04cc009029a004401580352306017404c83750a2626ca04cc14d00223e6c02e40938012460c02e814d0022086c7cd822480cf0534008802b006a1d5c02e4051805605340088045117601443f98045012a01740a680111cfe45941a740518056011404a814d0022002408e803b241e118445e4045829a03ea015c009230605340088f9f047201140a387f3043e015c11780d5048a024a004c05d029a00447cf8001001200b401587f31c46033c0a390a50e06395c02880991cfe1fa410f4051801200ac711814d019e1a1c1288916805705340088001005a0174033868d01a6033c028844f0a1603e4015822481f301740a680671f360042069c05d0d1a0024219814d002200040168f9f01f2041406985130a2a3ec4257821e81f301743468009029a0044000802d00861fa404c85150b7a03e40a390d50a261c143818fb10a0e395c1fe90c9057e08dc0ea4099829a0044000802d001201740218275020e08aa033c009000205340088f9f00860ffc03387e904ea102a033c001029a004485387030e5a051c02e80cf00a20fe4952821b0e6e41f40a78d1b057101760338099022a106402e40d187f208c40fc4099a3060534008804901a2078c118809881a305340088f9f04aa00d4033805d012a051c3f98117095e3ec4343854302f621740a9409983c605340088f9f04aa00d4033805d012a051c3f98117095e3ec434383fb08c243cc3828735023a00ec907842d229603440078ff313b206f2033c14d00223e7c021859f00ce460c01d811d02e60954024814721e608d43828507023611840cf81e32082097c907842d096a003408b809926c20e3c25186a9090a168a08dcf9f04aa)))) (q (q (q (ReplayFast.packedGroup 6 0x47c0b48429095e1a6c0568583024d047e00481531e26093c24984810832051c06b810d80920024131855f083200840a980430a7e08fc7f6835102060dac42d4105868e036c0a490d3021a104c11682c301e7006461540dd80120234131822503e2010c032815304be00841278487061e0d1c2af90210c96017206cc051042e05cc297813c8053012401482e904e6413c3db405b803a036415b4009829a002202ac00b01b9004e27984f9082202f2004c01300aa00240a980f28027004c028815f00aa05a41f8800902a6059402480ab23010156004838e8027015402d801281af164c12485c480b7002411b40558012054c02a90750415015685387031cae167c02d400980aa002400990a70e06395c02dc147041601249328fb9042230e40c2401380a601441f8808b00620ee485381470dfa1c0438180130fe240143c087970dea395c231846524ea1424190811100b6108c28791cf1f560f74065851b0b4a19b430081df0f8206ac3ca87650d3a1b8c92180d680b7014485387010dea1424087927503ee0fc40a390050a4a1fc4232846308c2014c009805b04121fb4130817480b7043c85387031cae1bf43c0814700a601441f885150946012423a8615178e1cf2025d0a70e06395c37e808b15aa473a004c00900a207dc02a90a70e021bd493a817d0e06395c37e87970092051c20c806d02a6010c3f981851f561a1c1cb826d02a209d4051804b0cce15cc138891b029e0ba40c5400980aa014408283f10012016c2929357045e3f22082c41900aa429c0a387031cae1fcc0c28fab01f71a1c06fc593248d033e2c085c10cc2124c04ec4131fb23fb2004c06d01f61fcc0248055008600240c290a70dfa1e5c04e818b020a23a4108409d895e054c789850b00aa014401881471f621a1c85387010ef201b407d84190086278485685250a6e14fc1918fd100e2107c108400982a63c4c02a805107e20024067810f093e14242c086f30a4a0e1a004c05107e201b407d81531e261fcc02480550012027406f8a3b0af5037e33081531e26124c24c805107e201b407d87f30832015402185510ade29d4117911f0dfa1e041f0917f024207ea04ec153008615fc125858101920c2417b830303e2158429f801b1fa20272067c1531e261fcc20c805113c21a240678a3b0b01033e24c856f138a42b491e8bd280ab030c028803102a6010c0af820507e2014c067850900ee043c0fb80df08321fcc0b48f130846047c2bd85810aa212642498661019629d43c387b900aa271491e90ac823f1fcc0b4842302a63c4c0fb805107e200c4292815d0eea1e043cb83e10aa215fc02a868913c101560b4804902ca002402a869b024a060c55a40df8186083c061815f00a601441f88031019e01dc0fb8509021e054c02480df02ba1df43bd85071cae498c9328165037a036c0a490d3068e087410d8599026e009a06fc0510a4a14bc0bc82e71c3244bc12884610f5d033e061815f00a20fc4018806d0de61bc43bb878102ba3e5c23080cf02d2108c28783e10aa205a429287970eee08140a9804301be083c20c811f0af615dc024826d02a2199c05182711236053c1748164823f106402883b9213a094c535813f11c606f206fc0511ca62e140bc40cf8de63bfc0618c39037a1fcc08f820e8157448c35080bc80a33e7c0bf80df02fe0144055814f02d607340478143096a05840ea8425266a083420c80cf09ea0b7c2c18ee2819f01440bf80ab02d6073404784b502c2075499a820d0832033c114416182fe033c10180430a2a0b9492e8001009208340bf816b039a12d406785130d1a22040b040ab819e054c05e819f02fe14541dd80cf02a607542129075041a01240eb8585015607320bfc1f902fe081c20d80cf1ccd05fe0ee817f0001077610c814f00a21e5c02482e9045607520bfc147214e1c0c72b817f059608320bfc0cf046d037e126817e819f037c16985850b9a030c10380c50002429c3818e570e0a1f6c2838147011601443c081dd03c60bac0bf933500a610948e784b3096212d40fc8515039a099415584750d320f942a98049019e0e84289905f0d1a17dc9318aa50dba18b41c1876c85d7037c0618207018a000485387031cae051c12682cb03f10b4e0ea82d3044605fa169c1d501be030c10380c50002429c3818e5700a21e040a9805305a607e428a93610092101c943926507ee0734132847507ca15440cf85ee85a7051c165cfb90091037e10682cb03aa037c3f981f881bf012428984190186081c0628001214e1c0c72b8147011601443cb8203008612bc214869b020a2f447d584e7039a11843438475008a093c06f817f239e160c9b342cb841a0aee20c80c680a31bf402880c3018a081c853800080a3012415d87a9046e083493281cd00a207e4257928702c3058410342bb8dfa08ac00090a716c6081a128c147028606f20ccc4190b260b7a019c0330332016401d84091c260b4c1724199829a00040fe80331f3e33f40cc8d090a5e07cc6864199806607f43f98d0d04a206dc00382cb0e5606640a182bb19b10b2e0198d070e460b2c91d8cd8859700cc15dcb6b05a623a2128cd070dee1cb40cc858b027e050c0a78b3919b108de0a990748457067c11540338066051611b800080673e7c85381470e061cb40cc8ddd03fa08c48538033028e) (ReplayFast.packedGroup 6 0x120412741c580ce2b3435c8aca82ff01440bf8d01046236820e0c55f04c506be0d4821c835715b40d5854f0af506a64198e910435069606e80ad03020cc41b2836d123a2494490892703fa4b1a0c6c9a7136a0a744cb41878d9226da0c0c27d032d02b613e80ac8223494c7dc8db682171a3428684af077210a4799869b0b0a23f484f41019a2a342411282630396093a073c1f7021e48e2072c0252226373c2308525174e199c13b82e3244502ce03181af02e102a617982fd032d021609d894d0d761b044a589490107100c12c403d82a60164062817b007a020c05c402f952e0b645644025804a1114062802f15ae2abc0c3818f031a28844d889f3016a01045458009070a093c24b8ae70db203941d88a9a805f11140128085005e01242898868805f0314004824f088a00bc27e83a70152294402440a9818a002433b82230d6500be062800904c6093c0108043088a101411d802f03e20e94080830f066e07ec3f182ae810b010405a8637005e0a7414c8aa9142e29b40c089e906ee2acc26780e7154d00be01780851326061c4d7402f821e02140c78183143d00960598f9f0186031420c8445004a02d401781f702160444054810f00f21bcc37f81a51bce345c01890a4834b08041938aa88223106405980c5004a079c19a8259184e01b2085c0b3018a101c20c8445004a02d401781f7022215cc2d0826302be00242fe810a822307dc0628445004a02d401780b301520ccc08880090092098c0ff84ee8223031408780790de61ddc37f844501863e7c2fe8e65021634145c18b7f223a00c41e581010c7102a6054808506ee080400b829b009102ce7cf80c30832111401280b5005e07dc52880b3066a0ccc0fd80a9010a04fc14d81111bce345c7a988308167031401281e700da11145288419016a02cc01781a503aa313412e41a583ee04460cf810b809217e420c80c501863e7c0838de9046a3bbc6e793570e06169c6fa8e57049a49ec08b40b186520714036402f95ae2abc0c38a20804b111420c8407018a030c7cf81a515ae2abc5458025005e02c41468048816329cc0c6837713e500be36c86c715ce16845754025955e2a2c1c28ad7004a2b9c19a857304c62b8c004864d03c20a34539802f00da04f41af818d13e500be5748aaf035207140e08a9b058a0c4c08587530eb604440c3818d1362288405889f2804b2ba456b81e315162abc32c861f03f60a345398205039207940f481d915160a34539831f0cb20e142bb86490a4a1fe43fd813d004a1d0c749835f15360b74133802f13e507265748aaf039201fc0fc41c98352071497f8a9a834b07dc2228419080e03140618f9f034a2aa4540820315621b540e481fb15660a3c10285a70bf22aac2b8820782c2098c0838de926ae37d2102cde71a2e133c88941c9888a06945548f9f01860314203841904062ac436a8a8103922ab42b88aab040a29b414785a90bfe172c3f34205834a030c062840708321114554820315621b541b98771152907262a885d703c2098c004828f14da0dcc54a905d0ff21f1c8e385571556145c0e4926e84072a042b98161155a175c0f082031566168455a8205238e15d4555420587221f343a28266840715cc1318009051e29b455685d7040606a40e281c9152a2aac31785a726a9080e19a806d027a0d7c1a3898f13d106962228419080e03141018a85040a098c5448009053629a40d28335040e01b409e835f031a278a103c29b14d21b6c0d481c5039229f454383130c5e1f1416e85a70bf21d4c54787c7101e16847588a9105de143c35141a584c6002414d8a69150a1b6c5dc826302c2081c53e80250b92069403642078ee22a32102c44504062a1436d80c503d215cc546820500da0ca43b88a7c840b012414d8a690352071474f8a7c8407111406282950012098c2b9804904031b6c42a41fb813201220fccaaf031e26c2020c90903f2010455741f985260a5451e41e390be1b6c3678ab283bf26ac0388a4883bb29143698a5e83af23644da41d58ca2194c1a88c50839b002468b8de71be63f346da417b82a6016406280ba8107020c2688000810309040d082b480db01b40bd400181020002041c0830001021e0438000823b047400040398072000201dc03b000103160628000807b00f4000405980b200020a0cfcd04d5012e0a3804a801b050400641bd93ca00220ddc215058d06ae8fa824a814f143405340eb8c1603aa0acc1591051068e198820080af051c02b418b880e0afa02dc0db00b5015602a88708027056c009418582b606ea0bfc89f00a105f60ad81a282f308549774173842a1e7a0b2c1531e25058610a85ee82bf08542f5408180b20202041c059010505460ad85008017056c005413d835e38b209bc19f1e7504960c990e082430084619411f82360d4c164410d873602b61968196811f429c3818e570dfa1e5c0a38009049e121c240824d04c6157c2b3847500ca1dcc0478021008602b45ea820912ca0b440ba40ad842e3ee40fd408f81ba030c004802100ca054c0218419011e1dcc7898165049e098c0a3855f049a1204068849310e2043404b408f8012054c789824f09e20024127841901ba030c0108043090202b4045808f037a011475780d6815b00241278475012a054c2e6841900a2037406180210772010c240804910e2)) (q (ReplayFast.packedGroup 6 0x22059c00101863e7c2fe805d016302ac056cd0107e23422055c14701c5028600084451ea9016e01380550072016c03880c880b70154171832f000202d403e805b0526002428a82e3065e0e64142817700bb034402e405b933e268435a89a280ab000405b84f9088a20ca013c2e3065e00e4013805500e2016c046c8410d9e1b2c573405b85c60cbc02a807115b60b8c197805500e22b6436482e3065e01540388ad680ab01544dc89b70d9226d202ac05513821b544de40558d9e1b2c4dd40278072016c1cc802705c60cbc142805502d63a449424055895213f40bb403f86620b8a01cc0390002010c02a803f066209dc00982e326920e5491185031e020f64050403f807e0234143801f0236018410d859900aa010c0a98651057a0aa419b832b06be03a201fc039007e0e840468055008609a4202840702fa054409e847f0ca2199c330830f02663cfc00f82388143123c24b84a4811b01541268039000202d40b7808d1f3e054c01f800b0d5a0e8420384190c263b6c04dc13d0355023602a816d000202d402185990cce06ea02ac0390002030c06280431f3e054c05080130156166410e81a91d223d3420c8025043604dc79e813d045e019c33382231d1a468407e84a308c202b404685fd00aa3404442809a815b01c40fe818d02520fc407c40ab8142004c01c86b1007d02960d082410441028e0d488708143064c18180391f3e0594134840701423a441d38f0104363cf411d81aa8143064c17a8303043a00fc17183951cee08ec78081aa807f00fc0e24039800202842bd844502a6199c28a8493035e093c01c812d00264d242b683431e01028600084451f3e054c2b782630cce14540d78039025a004c17193490686049405f8f01003e442c0d540858086054c28a84990d12028c1e282b9003a0212046c1dd14a9021e15c8027017d021620986510cc2124c22f4055800203141d780c307e23424289805480cf00040628223001101560468dc922ba290201cc001018a054c28a849f092621c401c403f8d86019a01dc001018603147cf803b0d363724681403b9b9233fa01cc24f001200e401d803d0d761674575403d937a2ba40388a5e80771b4414e86c514cd00e600080c5005600e442386b703bd00e655986b7156900ae55789a900e22912005c0a300161ab2009c331032d000602a822f000202840a58055007a08bc00080a102a647fc00a80b90226021c01c80dd04be106c00982ed01660354868806d02760a5c042400180aa00ac11780a5000200ec09f8055007a0474077822f03b2054c06e83af0a2600fc055851512be07d4056868d128e07f467540ab80aa08bc0ec80ef023a00fc12d803d01ba144c1d7804302a608c404682351b92053c5ed8d63021e02e405e8133117e007400a82e11e0d00fe02a803d01ba00fc11882351b5a21d46b1403f807a015406e8131096a00fc11985ab02ae33a201fc153015603742898d151a1e00fc080403b823a015411781d9007a054c05880ab0002037401d8147028502c608e80ef016200f40a981150172053c0008055007a03740468143828604c666e823319a50456032805901ba051c156814319ba3e1466940b180aa08bc08a801f016200ea08ac055045e07640158153022900ee01581530075045612f8115074200ee49a81fb0075047602a822f005609541a3819302920452077c03d1f3e01540bf802b045e029620c8c20807b029402a822f0056054c01e80ef003202c40e98181015a073a077c03d014a0154117802b02a6068405881d1015a074a01ec055045e00ac02181530ca207ec0d080b1007a03740f4829b0b9d029602a822f014a03bc0d080b10056010c4118651007a078406e40a581de015411781a101620292077c153015a486a058c1d900260e848c2402b8086015411780b3005606840588305060e0bd411040b180aa08bc0ec8e7b0056054c90d8b85015a02962ba882281373e7c0cc8dde8057015411792030d0e01547cf802b0002037411a83af046e05fc04d81470a26053c44081f5043e12bc28a81bc813701547cf817f011b43cc0a3809a805701547cf802b046e05fa015c055045e0764052802b19da08cc11b8d14805708dc0008055045e0294021811d03de01541d783b9011a02c4119858519a600ac67340b199ba34240a183f112ba0dbc49840a581ba000202dc84b1069004e0a9801280ab069402a849f089d01560a9800101ba06940fd80a5071e016c02a844f093202c407680ef002a011c05c837700be02cc0f080d500d902c600080dd00aa0dcc0f08131016102961c78153014906960a981a5071e02920d2c055034a0db441141a58002015402181530916074c13e812d039602b4810883700e2069449441e183c2078a0fdc331030107e6098800300d907a60f0896683c7173c4a5829d12cd07862e786d10d6e25a2095ca470d7e1af4525411d8c06183434b40a581563a44052403b927224bc35d89368003047401d8000810f0a140a5913680ab021c4ad8055129e1b144aa405582a606040568054810f054c0438013802604aa043c9550832021c4a786d70da2255c2d08958810f054c086818100ab0cbc48f894112a201c4043401382a60154009822883b3046c00f8242814b029412141d59e3a02fa0e5c2fb060e065a0e2c1c500ce1b4c3638b128393) (ReplayFast.packedGroup 6 0x199c028813305623cfc1b9837725510146032866702b100a6013801f003600a47cf800b242a0154028805b02a6245431981b113da38043f7804300b208ec0a780aa80b3093c243813280533e7c005921500aa014402d8153122a18cc0d889ed0002380402180590fde1284243806903fa01941878e73073200a2028c0010186014406c8513011e083c085816880b73e7c005921502a6245402a866480b300040618f9f19ca33ac674810b19d901560a9800b00021114041858080373e7c005801b004e380402a9215049a01ac17b856d0cce15f200dc00b059a16fc0138e010d26010c2dc815b003612ec488403d808600f202ac02700163e7c021805506c2016431987f3049a27b40358f2901350166005805506da007c02d405580863e7c00f802700160154011801900ba485402c806100d615f400c802301ee07b416b830e80d7235c005406180160964309824d01ee15ea02ec05500161a4c34a80431c961064167405982da002c02e805904b101767cf800b242a010c28a815b02da018405f83090016488c0708915091215f43038e0680b312f40c2405580b20154005805d1ef6096202ecf9f00160154013929480b30154013800b0cf2096402c405b8a2a13ba02ccf9f252a002a02ac5930832010c4724029a69202fa00fc00b0cee0e8498c8f010ca6002c7528e7b05fa08e400a801d0cee007c1b98377005227b401cc81f01e100a634a84190b7612dc30e401f801639ec1818ea50472194c18282fd05ea007c11040278016009c7528e7b04720c0c17a806d00b1009e0148329066a0bcc17d81f700aa009c00580390d261a5401e800905f60bcc00586930d2a059401e850b00aa016c2fd886700d60fc402e800101863e7c1d787f3037e33fa035c001018601ac1d787f3037e341a035c5fb00bb429c382874f075e4674017405b8002030c02a800b0d0e016c6858881015612b4257814f030a37b202dc00101863e7c02a805b1a060ebc1f88aaf13de2ad202dcf9f00aa002c343804f110202ac25684af029e06146f0404f809e49d201ec1c123f6093a01cc02906520cd40fb80270072095c01e80010186015402d805d0002030c7cf8f9b1a0633b429781f280bb015468a8db3075e429c11888a280b700040618f9f00161a1c2fd805b075e0a943a4874b0e9a1bfc37a87b5214e24046758d011a1e39041268d0880b717ec0058687075e0a943a4833f254208cc017403d8002030c02a805100120364127847509de142c222808f041e17dc7aa8867014e05a201cc00b004e0004014833502a60ccc19482f7007213bc22281b1122a181c2b6824f0476120c02f80d480733e7c00592150aed00a602a806d03ca079c185830305fe3e7c184800b005209241b089ed242a3cfc3198e0c8053002c18182ff1f3e0c241419267242a09647064027865a04b403680548017002c0e5812d004e0cb414280a900aa0294036400b80d600a401c80df001500a600080c500ba3d5c004400b80160004062805d00120ebc0618f9f015a34542fd8aae80170004062805d00120ebc01381f7007a429c38287010e9e1bd402d927500d6002c6f885fb054e0a94117926904ae3c5c5c283a10aea0d42005c06b007200040628153004e00a41a8800b06060bd41cb806c80d700e40a98f55035d016e00080c500ba0024055814f004e07dc01e80391f3e01ac2ba8573011a42b47aa8ddf0d12055c68d805a811b0004062802700d615cc32c90a70e0a1f6c3a7805d001207dc01e83af0a263e7c0148de50bf60a9436f85db158d00a60138575066a194400080c5214e1c143a7805d001202ac0a781f7075e010c0a985c3045e094c14f806d04ae00a2035c3510072054c7aa80a280bb00e40a9802700ca01741a8822310e208e4005405d8ae6098a01ec23500d500e600080c5004e111404c857304c600247cf80c3004a106401c803d0bfa1c7a01ec147015900e600080c5004e111404c857304c600242ba833508320094203840501863e7c1d78039016202b40a7803d0bf6144c55d805d1bca05cc144405d87e20f2445f8d1b1b0100f600080c50e3e002201cc001018a009c22280990ae6098c0b3800880530c0c1404027804e00e404c8515004e0004222803906a2054c0514027807a00a4013851515e500f60138055007200041cd827900ba111401e80a1011a02dc038881a816f00e452c86c914ad02360c389b8807b00e4046803d0daa1b3c5318071138100f601c808d007a1b2c52e8071137502860eb8ad680bb0e6c0a9805d001500a6014807d8832037a014c02700520176143801f023d016e6c08bbb176e35e4025d0a70e021de4049802d08c63f34025815c805300e4013924900b6015400080090476017409f82570186486c0a480d900a20ee4014807d02d225940ba407d8d1a161434d8429032212bc48c86628053070c10481570051017600080c302062f74128405ba49200040618f9f0072016c2fe85fb1bee379468a8875028e36340a4810280b7016c013805500724924066800102a6101c064807100fa0cbc13c9349072a075202dc055249204b401c80cd04d2032412580f500e201f202ac0c50001009e00080b502f600e4013805500b60334171832f0732000405a814f050a02a40e580c9014205dc02e8a77008a02ce2c081a303923aba02ec0b300ba))) (q (q (ReplayFast.packedGroup 6 0x368c6f38231083200640638de88033000401690a50dfa1e5c287814724fe35f40a48138801b00040a2824d022e143c25788810d0e00b485286fd0f2e093c23a83d7001a36d41118db724fe359c1248018801b00041dc824d022e093c23a8049028a07f40068223000201f46fe400d8f2e12bc0458fa50852027c2734007828a00a40038011004e008c1318563000b000412681170092051473286fd0f2e1c142a28735046a00b47cf850f095e0fec0d384611b6e37a429791d5000a003408782d500be3642011c001028a00a40038011004e012473287050e6a08d47cf8ddd1b5600cc29790b5021e060c002866908c20b5402f8d84802f000428783fb08c219c41888d8480230004024814505662e14040852504c600446fa40078002001c0248145005239943818e570e021bd437e8721005a3e7c02983f1002e368c00f924d00e5007e00082e7008e3e7c087818f030638646be90fd244a428200bc00100523e7c0a2800707e2051c60e83bb005a012473286fd0116014c11387031cae1c0437a87210e0a1cd411a83ab075a07f40db818f0306007c00b800f0336067487e807b1afa1da40a490d3068e47241a08135016a24b200bc02d018206e40da862f0a520b6a003c001009205140148e650e021bd411a802d02a60ea4011802f00ee01e402680070312005c0b880bf004a3d5408b8833229600d414a8036806b000453989f306e2052401a82631b0900de0008a8b14d2278c54885f906be17cc53f401780020ea40a28049004600bc0148e650e021bd403c8183006e0624087802d00ee013409087050e9e08d4021815304ae079c15085f9002e113c4a881eb127a097c28a80d52482071c03640178002054c1d48025016a3d5400b89c702120d7c51285f3142900de0208945016a281a017c0230052051401382e7005d009e000804903fa39943818e570dfa022c7cf8dab1b46093411183b9028e044408b4023800201240a280291cca1c0437a86fd005a022c7cf83bb00a63db411380751fae07dc0c781830046145401381171b462f8402540278002051401480491cca1c0437a924d1ed9008e0138022805f0004024829d03ee0ea401b8040805300047cf814d0b3e01240a28d05005634347c28cef00520acc0834029800205340a28f9f1a0a01240158d0d1f0a33bc17383f1075200bc014803780020ea44b78a9b016a00943b88a2104d22b9c0c1849f136100a6000814d028a3e7c68280491f0a33bc17383f1006e05842f68a9b080e00a4134808515cd00de000814d028a3e7c68283f102a634644b78ae3151600942ed8f55121900be000814d028a3e7c6828049005634347c28cef05ce0fc41d4802f006b010454d857300522b9a017c0010aa205140a68f9f1a0a00ac68683f11706010c12b81f1005e34640d9896f204202d44d88183144100be2c28788805700040a68f9f1a0a0ee45c1804302a60194127824d0382088c0348475022e34642878585085248bc6708149068e041494b80bb023220aa014c0010ee1009e013829d12f202d45134027941202d44a3402380460a7414a8a3880472a4c1488a54803f1a2c4ea401b8fe6045a00cc0010242010c7ef40138002045a005c0490003002c5c280008017004c000800b0c76309c34b401380161a4c34a80130002150c12991d10b1e09140ed88830932127c3764013804200f2000c001043a004a000c013033e004c033800b003e27b4021806b103e19dc34b863f004e168400c8013042a008c00d800b00021cfc0768e1f00fe018c05f402780160dbc1cd827901d9008e41f801b86ee0d8c09b40198086004c005801913c2163434986952222009c22c861d003615740b0401b8026002c00d801913c2009c22c86952222010c349861d005216fc09f91bd0bce08f4291911d004603ca014c58d0aba057a013c01300322784888801b001616fc34a858d06e6010c013802914ee05e40d9813f008600da014c9e1027e08540058087237a179c22692a90a45009e09f801d002a03c200cc00b00360dcc09f8043002627b403581ad043a008c00c80388037010c009800b003e27b40358137043a0d7440f801a803f0aec009401b827e4aa40d6401380020314013800b1c0200a43498695002600f40044013804e00ac00d8e010052002c3498043075e04945228197002602ca00dc02b0052106400586950d26009c00f80011c02030c7cf801b0d0e17ec0b2850b005e00d401e8d0b01ae14940378d02806b08c40698dae805f00040b285fb01863e7c0058687075e00bc01a8d0300ae378201ac00b0d2a1a4c00080c307e200ec5178a3506de1af44e78a33131e00fc0918035007a223a01dc00b06da16fc0958a4309320f2451f402f947a0db4518402b801600a434a8693004e000470080c300361a1c01e800903fa00ac2fd829919da015c6d7402b804e007c700802900161a4c34a803d001207f400d8165075e0144038803b051600ac1b6812d120623b2015c00b14de00ac1b9849f005d00ee00483af0002142c02a8a83159a00ac05a803b092a286c1f884e515710156000812d0346092c9a4849f13390146000800b155e0db40d18a7326920a2c545402980d63e7c0059215004e38040218029080e15ec94a82590cfa014409e856c80a3002c94a82590cfa18cc90a857b13da159c127848f090e) (ReplayFast.packedGroup 5 0x4c02f927b239e055c343858300960b7c2e08045098201b200fc081001a009485387030e5a051c02a800b00360934009850f00d6017c087814f02ae08ec0258257008a036c01b802f04f600f2006c0810036007c014803b0046150c00640238036020400f8165005200ec1278493090203440e08023083201e2014c0490036020400f87f30026008c018800b0832014c1f8842300de01dc29286f30df21bc43bb874f0f023e5c06583df08c2154423a85770cc2010c03282df045e1a24020803f0bae00a2024c01b0102007c00581f703fa00d42a185d4803f007c018801b0fe6004c21190f3009e1bf438081f70f021de406582c102b900de0fe823123463974020401f806e002c00d90f30e0a1c0c3a7872d1cae01f404a87f3028e01ac02f8013021e053c0ab809324f601242308687003e01fc020825700ba0054907407f801608bc11891510071007e0a3801b02ca10640fb801f237601fa03ec01b21e61c0c12680131cae49ec343807c81030bb400d4007800e04ea000c0011f3e081a021c043013901fe02180ce80f7000408340798086025a03ac04305a101c60a982b680db010c757406b800e3722033c15301fd01960218a7480c7001c8ce406180863c9202fc007032901760a980be80b7001c53740598086187202bc0011f3e377202ac0011f3e307a028c0011be901367cf80011bd1012e0008f9f1af901260008d84808f001c1514041800e0a7a01fc007054d00ee0008d0c807300046d540378002048201ac00119dd00ce0008db6805f3e7c0008da28053000468c40259f3e0004682402380022e0a00fc00700e202546e4401b804a000401183d70012007c00d8c4b189e012c08b40258036008c1eb8009003e0fc4029851521e6051c37e87010fe21e0437a877908c214240448140804700046f982630102003200fc0011f3e379a00dc14d0002345a00cd11f0e021de437a802d07e214249ab8f9701ce373a00bc0570b4a473a003c019000e02041314007800200641738007029a05147cf80171a0a345c686803107e2094c00d86f30eee48c40ae401b80a602bc03b4017800200641738007028a3e7c01690a50dfa1c0438187210dea1de472b801700a6008c00f8de70a8601cc12992ce802f00040a2802d214a1c0c39686fd0e420b9c0238df3002e006a011c02d009e057428480e71f2d00660008019028a00b485287031cae001c0a68f9f001a073420c87f3022e03ec93d40198002001c0a2814d1f3e00340e68419009234146778d0d03fa01bc29280d6801b00040a680430042093c240800d1a2e164c093400d8002093408b824f08ea01240a28f9f001a)) (q (ReplayFast.packedGroup 4 0x2473286fd000600bc0fe81470e0a1d3c03185f9009a1c8411a8e11001e066c164833b068e04bc025400b800a002400680071cca1c1439a8507046a000c0058039004e14bc70891d52082066c087805102360b241af81628017001c00680050012399438087790dea08d401680031f9a0fc4005815d002200ca003c003000a00240068007006a00947c2803a800f030c1238f0b022647fc00a807105f2019c14281f9000d004600b80130a2a0e3c072936080070b9c00d8005001200340018235002200640028009001a0acc120804d0bf2016a008c0110019006e00182e7000a002400682350022014c00c921b03960014004800d0006399438086f50e0a1d3c11a802d03ee084c0aa810d007e01cc17185f9021e0174026801d14a6215c13d846b00c1000e00180050076009490d81f7246201ba00bc0050012003473286fd046a022c00b400b800a00240068e650e0a141c2c2827f22010016005800d000a1cac37f8e6500350016002800d046608d403481c1049e1204243802100ea09bc01a4005800a006e015800c800b0934002800d1cca051c382874f008e095c11d814f00be143c0094005801a167c111814d00f6088c1eb800d0022009c002400d8102006c20c800d004a015404590a7028e1bf4381872d1cae007c02b87f3012a) (q (ReplayFast.packedGroup 1 0x2c02a8057005e014c0fe803700c606dc12b85f9021e01340078017002614547b8838f1eaa03ac203818b00021a942ae8058801f003400380050016) (ReplayFast.packedGroup 0 0x145001a167c00280090006001c0488e65046a1c14380874f0dea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30253 : (runProg 6 (evenMask 217) (s30253,get4 s30253 0) p30253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h46 h74 h80 h85 h94 h104 h108 h110 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s30253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1013 u52 52),Z5190,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1889 101),(R Z6490 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z189 u100 100),Z4328,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u85 Z1190 85),(R Z5532 u100 100),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2198 108),Z6774,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z548 91),(R Z4680 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),Z5841,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2430,Z6998,Z2430,Z2430⟩,Z3375⟩,⟨⟨(R u16 Z781 16),(R (R Z4899 u8 8) u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1553,(R Z6099 u128 128),Z1553,Z1553⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z7367,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4012 u8 8) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1075 85),(R (R Z5273 u100 100) u120 120),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u101 Z1941 101),Z6581,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z297 u69 69),Z4440,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1224 u8 8),(R Z5648 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z6828 u128 128),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3234⟩,⟨⟨(R u108 Z611 108),(R Z4738 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1402 27),Z5958,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2516 121),Z7059,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3441⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4977,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1592 91),(R Z6166 u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2754,Z7528,Z2754,Z2754⟩,Z3718⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4112,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z5366,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 Z2000 101),(R Z6686 u128 128),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z382,Z4532,Z382,Z382⟩,⟨(R Z1253 u120 120),Z5736,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u101 Z2320 101),Z6885,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3271⟩,⟨⟨(R u16 Z673 16),(R Z4784 u8 8),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1473 u21 21),Z6011,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u116 Z2579 116),Z7134,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3512⟩,⟨⟨Z910,Z5054,Z910,Z910⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6288,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2800 u120 120),(R Z7651 u128 128),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4208,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R Z5414 u120 120),Z1167,Z1167⟩,⟨Z2117,Z6726,Z2117,Z2117⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u74 Z486 74),(R Z4588 u100 100),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u94 (R u74 Z1345 74) 94),(R Z5778 u100 100),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2382,(R Z6931 u128 128),Z2382,Z2382⟩,Z3290⟩,⟨⟨(R u16 Z734 16),(R Z4853 u8 8),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u94 Z1535 94),Z6046,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u116 Z2624 116),Z7315,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3577⟩,⟨⟨(R u27 Z954 27),Z5104,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1788,(R Z6399 u128 128),Z1788,Z1788⟩,⟨Z2830,Z7761,Z2830,Z2830⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1022 116),Z5201,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1894 101),Z6549,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z193 u100 100),(R Z4356 u120 120),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1201,(R Z5546 u100 100),Z1201,Z1201⟩,⟨Z2214,Z6794,Z2214,Z2214⟩,(R u46 Z3161 46)⟩,⟨⟨(R u91 Z557 91),(R Z4696 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z5850,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2434,Z7006,Z2434,Z2434⟩,Z3382⟩,⟨⟨(R u16 Z789 16),(R Z4903 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1564 27),Z6130,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2712 37),Z7390,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3649⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4028 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5307 u120 120),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z6591,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z322 u8 8),(R Z4456 u120 120),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1229,(R Z5710 u100 100),Z1229,Z1229⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6846,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3257⟩,⟨⟨Z639,(R Z4750 u8 8),Z639,Z639⟩,⟨(R u91 Z1422 91),Z5974,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2548,(R Z7067 u128 128),Z2548,Z2548⟩,Z3469⟩,⟨⟨Z883,(R Z5008 u120 120),Z883,Z883⟩,⟨Z1606,Z6245,Z1606,Z1606⟩,⟨Z2766,Z7537,Z2766,Z2766⟩,Z3742⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4132,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z5371,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u104 (R Z2059 u100 100) 104),Z6704,(R u104 (R Z2059 u100 100) 104),(R u104 (R Z2059 u100 100) 104)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u104 Z392 104),Z4548,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5747 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 Z2332 46),Z6892,(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3275⟩,⟨⟨(R u94 (R u74 Z703 74) 94),(R Z4796 u8 8),(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z6019,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u116 Z2583 116),Z7142,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3546⟩,⟨⟨Z922,Z5066,Z922,Z922⟩,⟨Z1726,Z6354,Z1726,Z1726⟩,⟨Z2804,(R Z7659 u128 128),Z2804,Z2804⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4256,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1175 85),(R Z5421 u100 100),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2145 108),Z6732,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3105⟩,⟨⟨(R u74 Z506 74),Z4616,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u94 Z1351 94),(R (R Z5784 u100 100) u120 120),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2404,Z6954,Z2404,Z2404⟩,Z3331⟩,⟨⟨Z764,(R Z4858 u8 8),Z764,Z764⟩,⟨(R u94 Z1539 94),Z6064,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2632,Z7333,Z2632,Z2632⟩,Z3591⟩,⟨⟨(R u91 Z971 91),(R Z5138 u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1813 u100 100),Z6455,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2852,(R Z7768 u128 128),Z2852,Z2852⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1029,(R Z5237 u100 100),Z1029,Z1029⟩,⟨(R u101 Z1899 101),Z6558,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2938 121)⟩,⟨⟨Z247,Z4388,Z247,Z247⟩,⟨Z1206,(R Z5550 u100 100),Z1206,Z1206⟩,⟨(R u108 Z2253 108),Z6803,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3180 u30 30)⟩,⟨⟨(R u16 Z570 16),(R Z4716 u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1394,(R Z5870 u120 120),Z1394,Z1394⟩,⟨(R u16 Z2445 16),Z7029,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3388⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4926,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1571 27),Z6152,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2734 101),(R Z7397 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4044 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,(R Z5317 u100 100),Z1107,Z1107⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6598 u128 128),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u57 Z2956 57)⟩,⟨⟨Z331,Z4496,Z331,Z331⟩,⟨Z1238,(R Z5714 u100 100),Z1238,Z1238⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6854,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R Z3262 u128 128)⟩,⟨⟨Z644,(R (R Z4758 u8 8) u100 100),Z644,Z644⟩,⟨(R u91 Z1427 91),Z5982,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2561,(R Z7094 u128 128),Z2561,Z2561⟩,Z3488⟩,⟨⟨Z898,(R (R Z5017 u100 100) u120 120),Z898,Z898⟩,⟨(R Z1628 u30 30),Z6273,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2776 u38 38),(R Z7560 u128 128),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4160,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 Z1136 94),(R Z5380 u100 100),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R u104 (R Z2063 u100 100) 104) u120 120),(R Z6708 u128 128),(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R u104 (R Z2063 u100 100) 104) u120 120)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z406,(R Z4564 u100 100),Z406,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5751,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2342 46),(R Z6900 u128 128),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3279⟩,⟨⟨(R u16 Z725 16),(R (R Z4803 u8 8) u100 100),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u94 Z1527 94),Z6024,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2594,Z7165,Z2594,Z2594⟩,Z3551⟩,⟨⟨Z932,Z5074,Z932,Z932⟩,⟨(R Z1759 u100 100),Z6381,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2808,Z7685,Z2808,Z2808⟩,Z3811⟩⟩,⟨⟨⟨Z161,Z4280,Z161,Z161⟩,⟨Z1181,(R Z5466 u100 100),Z1181,Z1181⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6743,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z510 74),Z4644,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1377 27),(R Z5788 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2409,Z6972,Z2409,Z2409⟩,Z3351⟩,⟨⟨Z770,(R (R Z4865 u8 8) u100 100),Z770,Z770⟩,⟨(R u94 Z1543 94),Z6084,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u116 Z2677 116),Z7341,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3616⟩,⟨⟨(R u91 Z980 91),(R Z5150 u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1822,Z6473,Z1822,Z1822⟩,⟨(R Z2856 u120 120),Z7794,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3890,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1034 116),Z5261,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z6565 u128 128),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z272 u38 38),Z4416,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1214,(R Z5610 u100 100),Z1214,Z1214⟩,⟨(R u108 Z2261 108),Z6820,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3211⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4729,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1398 27),Z5918,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u57 Z2490 57),(R Z7036 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3432⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4956 u100 100),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1585 91),Z6160,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7510,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4080,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1122 85),Z5333,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1996 101),Z6681,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z348 u69 69),(R Z4516 u100 100),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1249 u120 120),(R Z5728 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2291 37),(R Z6877 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3267⟩,⟨⟨(R Z666 u69 69),(R Z4767 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1446,Z5993,Z1446,Z1446⟩,⟨(R u116 Z2570 116),Z7115,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3505⟩,⟨⟨Z906,Z5040,Z906,Z906⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6282,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2784,Z7643,Z2784,Z2784⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4180,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z5401,Z1154,Z1154⟩,⟨(R u121 Z2096 121),Z6717,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3052⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4580 u100 100),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1329 u30 30),(R Z5771 u100 100),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6923,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3283⟩,⟨⟨(R u16 Z729 16),(R Z4811 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u94 Z1531 94),Z6030,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R Z2618 u52 52),(R Z7172 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3570⟩,⟨⟨Z936,Z5089,Z936,Z936⟩,⟨Z1771,Z6391,Z1771,Z1771⟩,⟨Z2821,Z7738,Z2821,Z2821⟩,Z3817⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4308,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1186 85),(R Z5490 u120 120),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2193 u44 44),Z6765,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u27 Z531 27),Z4664,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),Z5805,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,Z6980,Z2418,Z2418⟩,Z3357⟩,⟨⟨(R Z774 u80 80),(R (R Z4885 u8 8) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u94 Z1548 94),Z6094,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R (R u116 Z2695 116) u120 120),Z7359,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3635⟩,⟨⟨Z992,Z5175,Z992,Z992⟩,⟨(R u37 Z1880 37),Z6484,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2863,(R Z7847 u128 128),Z2863,Z2863⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1014 u52 52),Z5191,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1890 101),(R Z6491 u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z190 u100 100),(R Z4332 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1193,(R Z5538 u120 120),Z1193,Z1193⟩,⟨(R u108 Z2201 108),Z6776,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z550 91),Z4684,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),(R Z5847 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2431,Z6999,Z2431,Z2431⟩,Z3376⟩,⟨⟨(R u16 Z783 16),(R (R Z4900 u8 8) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1554 27),(R Z6100 u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2700,Z7368,Z2700,Z2700⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4016 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1083 85),(R Z5274 u100 100),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1969 37),Z6582,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z298 u69 69),Z4444,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1225 u8 8),(R Z5671 u100 100),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6839,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3236⟩,⟨⟨Z618,(R Z4740 u8 8),Z618,Z618⟩,⟨(R u27 Z1403 27),Z5965,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2537,Z7063,Z2537,Z2537⟩,Z3443⟩,⟨⟨(R u65 Z866 65),Z4978,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),(R Z6167 u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2755,(R Z7530 u128 128),Z2755,Z2755⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1127 85),Z5367,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 Z2046 104),(R Z6688 u128 128),(R u104 Z2046 104),(R u104 Z2046 104)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u104 Z383 104),Z4536,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1254,Z5737,Z1254,Z1254⟩,⟨(R u101 Z2322 101),Z6887,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3272⟩,⟨⟨(R u46 (R u16 Z675 16) 46),(R Z4788 u8 8),(R u46 (R u16 Z675 16) 46),(R u46 (R u16 Z675 16) 46)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z6012,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u116 Z2580 116),Z7135,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3536⟩,⟨⟨Z918,Z5060,Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6290 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2801 u120 120),Z7655,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4212,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,Z5415,Z1168,Z1168⟩,⟨(R u46 Z2122 46),Z6728,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u74 Z496 74),Z4596,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u74 Z1347 74),(R (R Z5779 u100 100) u120 120),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2398,Z6947,Z2398,Z2398⟩,Z3317⟩,⟨⟨Z739,(R (R Z4855 u8 8) u120 120),Z739,Z739⟩,⟨(R u94 Z1536 94),Z6054,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u116 Z2626 116),Z7317,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3578⟩,⟨⟨Z959,(R Z5105 u100 100),Z959,Z959⟩,⟨Z1789,(R Z6400 u128 128),Z1789,Z1789⟩,⟨Z2831,(R Z7762 u128 128),Z2831,Z2831⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1025 116),(R Z5212 u100 100),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1895 101),Z6550,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4360,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1202,(R (R Z5547 u100 100) u120 120),Z1202,Z1202⟩,⟨Z2222,Z6796,Z2222,Z2222⟩,(R u46 Z3166 46)⟩,⟨⟨(R u91 Z558 91),Z4704,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),Z5851,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2435,Z7007,Z2435,Z2435⟩,Z3384⟩,⟨⟨(R u16 Z790 16),Z4904,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1565 27),Z6132,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2714 37),(R Z7391 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3651⟩⟩,⟨⟨⟨Z35,(R Z4032 u8 8),Z35,Z35⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5309 u120 120),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1973 37),Z6593,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z323 u8 8),Z4460,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1232,(R Z5711 u100 100),Z1232,Z1232⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z6847 u128 128),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,(R Z3258 u128 128)⟩,⟨⟨Z640,(R Z4753 u8 8),Z640,Z640⟩,⟨(R u91 Z1424 91),Z5975,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2551,Z7085,Z2551,Z2551⟩,Z3470⟩,⟨⟨Z887,Z5010,Z887,Z887⟩,⟨(R u16 Z1614 16),Z6246,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2768,(R Z7538 u128 128),Z2768,Z2768⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1131 85),Z5372,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u104 (R Z2060 u100 100) 104) u120 120),(R Z6705 u128 128),(R (R u104 (R Z2060 u100 100) 104) u120 120),(R (R u104 (R Z2060 u100 100) 104) u120 120)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u104 Z395 104),Z4552,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5748 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 Z2335 46),Z6896,(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3276⟩,⟨⟨(R u94 Z705 94),(R Z4797 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1483 94),Z6020,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2585,Z7143,Z2585,Z2585⟩,Z3547⟩,⟨⟨Z929,Z5070,Z929,Z929⟩,⟨(R Z1734 u38 38),Z6362,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2805 u120 120),Z7679,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3789⟩⟩,⟨⟨⟨Z139,Z4264,Z139,Z139⟩,⟨(R u85 Z1176 85),Z5431,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6734,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z507 74),Z4617,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R (R Z5785 u100 100) u120 120),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨Z2405,Z6956,Z2405,Z2405⟩,Z3337⟩,⟨⟨Z765,(R (R Z4861 u8 8) u100 100),Z765,Z765⟩,⟨(R u94 Z1540 94),Z6066,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2639,Z7334,Z2639,Z2639⟩,Z3593⟩,⟨⟨(R u91 Z973 91),Z5141,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1814 u100 100),Z6456,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2853 u120 120),Z7788,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1030 116),(R Z5243 u120 120),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1901 101),Z6560,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4400,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1208,(R Z5568 u120 120),Z1208,Z1208⟩,⟨(R u108 Z2255 108),Z6804,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u94 Z3193 94)⟩,⟨⟨(R u16 Z582 16),(R Z4720 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1395 27),(R Z5871 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R u16 Z2451 16) 46),(R Z7030 u128 128),(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,Z3390⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4927 u100 100),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1572 27),Z6157,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7502,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4048 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z5324,Z1108,Z1108⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6600 u128 128),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2973 121)⟩,⟨⟨Z332,(R Z4500 u120 120),Z332,Z332⟩,⟨Z1239,(R Z5715 u100 100),Z1239,Z1239⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z6855 u128 128),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3263⟩,⟨⟨Z647,(R Z4761 u8 8),Z647,Z647⟩,⟨(R u91 Z1428 91),Z5984,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2563 u52 52),Z7108,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3491⟩,⟨⟨Z901,(R Z5020 u100 100),Z901,Z901⟩,⟨(R u94 Z1634 94),Z6274,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2777 u38 38),Z7564,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4164,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1139 94),(R Z5381 u100 100),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u57 Z2067 57),(R Z6710 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u1 Z417 1),(R Z4568 u100 100),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5752,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 Z2345 46),Z6918,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3280⟩,⟨⟨(R u16 Z726 16),(R Z4807 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u94 Z1528 94),(R Z6025 u128 128),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2606,(R Z7166 u128 128),Z2606,Z2606⟩,Z3563⟩,⟨⟨Z933,Z5077,Z933,Z933⟩,⟨(R Z1760 u100 100),Z6382,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2810,(R Z7686 u128 128),Z2810,Z2810⟩,Z3813⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4292,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1182,(R (R Z5469 u100 100) u120 120),Z1182,Z1182⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6745,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z511 74),Z4648,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1378 91),Z5796,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2411,Z6973,Z2411,Z2411⟩,Z3352⟩,⟨⟨(R Z771 u80 80),(R (R Z4866 u8 8) u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u94 Z1544 94),Z6090,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u116 Z2682 116),(R Z7342 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3620⟩,⟨⟨(R u91 Z982 91),(R (R Z5153 u100 100) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6474,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R Z2857 u120 120),(R Z7795 u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3891,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1035 116),(R Z5264 u120 120),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z6566 u128 128),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R u121 Z2944 121)⟩,⟨⟨Z287,Z4428,Z287,Z287⟩,⟨Z1216,(R (R Z5613 u100 100) u120 120),Z1216,Z1216⟩,⟨(R u108 Z2262 108),Z6824,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3219⟩,⟨⟨(R u74 Z605 74),Z4732,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1399 27),Z5946,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u57 Z2493 57),Z7054,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3433⟩,⟨⟨Z830,(R Z4962 u120 120),Z830,Z830⟩,⟨(R u91 Z1586 91),Z6162,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7511 u128 128),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3670⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4084 u100 100),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z5342 u100 100),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 Z1997 101),Z6682,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z349 u69 69),Z4520,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1250 u120 120),Z5732,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u101 Z2313 101),Z6881,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3268⟩,⟨⟨(R Z669 u69 69),(R Z4771 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1447,Z5994,Z1447,Z1447⟩,⟨(R u116 Z2571 116),Z7116,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3508⟩,⟨⟨Z907,(R Z5051 u120 120),Z907,Z907⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6283,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2788,Z7647,Z2788,Z2788⟩,Z3755⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4184,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,Z5402,Z1155,Z1155⟩,⟨(R u121 Z2102 121),Z6719,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4581 u100 100),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z5772 u100 100),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6927,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3284⟩,⟨⟨(R u16 Z731 16),(R Z4812 u8 8),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u94 Z1532 94),Z6032,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2619 u52 52),Z7308,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3572⟩,⟨⟨(R u27 Z938 27),Z5090,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1773,Z6392,Z1773,Z1773⟩,⟨Z2824,Z7739,Z2824,Z2824⟩,Z3818⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4312,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1187 85),(R Z5495 u120 120),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2194 u44 44),Z6767,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z541 91),Z4668,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),(R Z5812 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2424,(R Z6981 u128 128),Z2424,Z2424⟩,Z3359⟩,⟨⟨(R Z775 u80 80),(R Z4887 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u94 Z1549 94),Z6096,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z7360,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,Z3637⟩,⟨⟨Z995,(R Z5187 u120 120),Z995,Z995⟩,⟨(R u37 Z1882 37),Z6485,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2868,(R Z7848 u128 128),Z2868,Z2868⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1018,Z5192,Z1018,Z1018⟩,⟨(R u101 Z1891 101),(R Z6492 u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z191 u100 100),Z4336,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1194,(R Z5544 u100 100),Z1194,Z1194⟩,⟨(R u108 Z2203 108),Z6777,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3155⟩,⟨⟨(R u91 Z554 91),Z4688,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),(R Z5848 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2432,(R Z7000 u128 128),Z2432,Z2432⟩,Z3378⟩,⟨⟨(R u16 Z784 16),(R Z4901 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1558 27),Z6105,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2703 37),(R Z7369 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4020 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5276 u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1970 37),Z6583,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z300,Z4448,Z300,Z300⟩,⟨(R Z1226 u8 8),Z5691,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2272 108),Z6843,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3251⟩,⟨⟨Z621,(R Z4748 u8 8),Z621,Z621⟩,⟨(R u27 Z1404 27),Z5966,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2541,Z7065,Z2541,Z2541⟩,Z3446⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5002 u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1597 91),(R Z6168 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2758,Z7534,Z2758,Z2758⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4120,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1128 85),(R Z5369 u120 120),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 Z2052 104),Z6701,(R u104 Z2052 104),(R u104 Z2052 104)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u104 Z386 104),(R Z4540 u120 120),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5739 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2325 u110 110),Z6889,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3273⟩,⟨⟨(R u46 Z680 46),(R (R Z4789 u8 8) u100 100),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u94 Z1476 94),Z6017,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u116 Z2581 116),(R Z7136 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3543⟩,⟨⟨Z920,Z5062,Z920,Z920⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6292 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2802 u120 120),Z7657,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4224,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1170 u21 21),Z5416,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u46 Z2134 46),Z6729,(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u74 Z497 74),(R Z4608 u120 120),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1348,(R Z5782 u100 100),Z1348,Z1348⟩,⟨Z2401,Z6949,Z2401,Z2401⟩,Z3321⟩,⟨⟨Z761,(R Z4856 u8 8),Z761,Z761⟩,⟨(R u94 Z1537 94),Z6056,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u116 Z2627 116),Z7318,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3579⟩,⟨⟨(R u91 Z964 91),(R Z5111 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1791,Z6453,Z1791,Z1791⟩,⟨Z2847,Z7766,Z2847,Z2847⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1027,Z5216,Z1027,Z1027⟩,⟨(R u101 Z1896 101),Z6551,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4364,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1203,(R Z5548 u100 100),Z1203,Z1203⟩,⟨(R u108 Z2250 108),Z6797,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u46 Z3172 46)⟩,⟨⟨Z560,Z4708,Z560,Z560⟩,⟨(R u91 Z1392 91),Z5852,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2438 46),(R Z7008 u128 128),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3385⟩,⟨⟨(R u16 Z793 16),Z4910,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1566 27),Z6134,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2729 101),Z7395,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4036 u8 8) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5311,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1974 37),Z6594,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z324 u8 8),Z4464,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1233,(R Z5712 u100 100),Z1233,Z1233⟩,⟨Z2276,Z6851,Z2276,Z2276⟩,(R Z3259 u128 128)⟩,⟨⟨Z642,(R Z4756 u8 8),Z642,Z642⟩,⟨(R u91 Z1425 91),Z5976,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2558,Z7086,Z2558,Z2558⟩,Z3472⟩,⟨⟨Z894,Z5011,Z894,Z894⟩,⟨(R u16 Z1623 16),Z6254,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2771,Z7558,Z2771,Z2771⟩,Z3745⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,⟨(R u94 Z1132 94),(R Z5375 u100 100),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R (R u104 Z2061 104) u120 120),(R Z6706 u128 128),(R (R u104 Z2061 104) u120 120),(R (R u104 Z2061 104) u120 120)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u104 Z398 104),(R Z4560 u100 100),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5749 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 Z2339 46),Z6898,(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3277⟩,⟨⟨(R u94 (R u74 Z714 74) 94),(R Z4798 u8 8),(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u85 Z1487 85),Z6021,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2587,(R Z7144 u128 128),Z2587,Z2587⟩,Z3548⟩,⟨⟨Z930,Z5072,Z930,Z930⟩,⟨(R Z1735 u38 38),Z6364,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2806,Z7680,Z2806,Z2806⟩,Z3792⟩⟩,⟨⟨⟨Z141,Z4272,Z141,Z141⟩,⟨(R u85 Z1177 85),(R Z5454 u100 100),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u74 Z2152 74),Z6736,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u74 Z508 74),Z4620,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u74 Z1353 74),(R Z5786 u100 100),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2406,Z6957,Z2406,Z2406⟩,Z3339⟩,⟨⟨Z766,(R (R Z4862 u8 8) u100 100),Z766,Z766⟩,⟨(R u94 Z1541 94),Z6068,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2646,Z7338,Z2646,Z2646⟩,Z3596⟩,⟨⟨(R u91 Z977 91),(R Z5144 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1815 u100 100),Z6458,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2854 u120 120),Z7789,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1031 116),(R Z5248 u100 100),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6561,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4408 u120 120),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1210,(R Z5598 u100 100),Z1210,Z1210⟩,⟨(R u108 Z2256 108),(R Z6805 u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u94 Z3202 94)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4724,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1396 27),Z5872,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7034,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3403⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4930,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1580 91),Z6158,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2738 101),Z7503,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4052,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,Z5326,Z1111,Z1111⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6678,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z2974 121)⟩,⟨⟨Z334,Z4508,Z334,Z334⟩,⟨Z1241,(R Z5716 u100 100),Z1241,Z1241⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6875,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3265⟩,⟨⟨Z660,(R Z4765 u8 8),Z660,Z660⟩,⟨(R u91 Z1429 91),Z5990,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2565 u52 52),Z7109,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3495⟩,⟨⟨Z904,(R Z5038 u120 120),Z904,Z904⟩,⟨(R (R Z1657 u80 80) u128 128),Z6276,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2778 u38 38),(R Z7565 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4172,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u94 Z1141 94),(R Z5399 u120 120),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u57 Z2074 57),Z6713,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u1 Z424 1),(R Z4572 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1307,(R Z5760 u100 100),Z1307,Z1307⟩,⟨(R u46 Z2348 46),Z6920,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3281⟩,⟨⟨(R u16 Z727 16),(R (R Z4809 u8 8) u120 120),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u94 Z1529 94),(R Z6026 u128 128),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2613,Z7170,Z2613,Z2613⟩,Z3564⟩,⟨⟨Z934,(R Z5078 u100 100),Z934,Z934⟩,⟨(R Z1761 u100 100),Z6389,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2811,(R Z7687 u128 128),Z2811,Z2811⟩,Z3814⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4300 u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1183,(R Z5471 u100 100),Z1183,Z1183⟩,⟨Z2170,Z6746,Z2170,Z2170⟩,(R u57 Z3123 57)⟩,⟨⟨(R u27 Z518 27),Z4652,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),(R Z5798 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2412,Z6977,Z2412,Z2412⟩,Z3353⟩,⟨⟨(R Z772 u80 80),(R (R Z4867 u8 8) u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u94 Z1545 94),Z6092,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u116 Z2688 116),Z7353,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3632⟩,⟨⟨Z985,(R Z5156 u100 100),Z985,Z985⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z6476,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2858,(R Z7796 u128 128),Z2858,Z2858⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3980 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1036,Z5265,Z1036,Z1036⟩,⟨(R u101 Z1937 101),(R Z6567 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z295 u69 69),(R Z4432 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1219,(R Z5616 u100 100),Z1219,Z1219⟩,⟨(R u108 Z2265 108),Z6826,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3231⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4735 u8 8),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1400 27),Z5954,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2497 57),Z7056,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3434⟩,⟨⟨(R u1 Z833 1),(R Z4975 u120 120),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1590 91),Z6164,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7522,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1124 85),(R Z5363 u100 100),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1998 101),Z6683,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z350 u69 69),Z4524,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1251 u120 120),(R Z5734 u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u101 Z2316 101),(R Z6882 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3269⟩,⟨⟨(R Z670 u69 69),(R (R Z4774 u8 8) u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1469 u21 21) u30 30),Z6009,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2577,(R Z7117 u128 128),Z2577,Z2577⟩,Z3509⟩,⟨⟨Z908,(R Z5052 u120 120),Z908,Z908⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6285,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2796,Z7649,Z2796,Z2796⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4188,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1157,(R Z5412 u120 120),Z1157,Z1157⟩,⟨(R u121 Z2106 121),Z6721,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4584 u100 100),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1331 u10 10),(R Z5773 u100 100),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6929,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3288⟩,⟨⟨(R u16 Z732 16),(R (R Z4849 u8 8) u100 100),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u94 Z1533 94),Z6038,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u116 Z2621 116),Z7310,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3574⟩,⟨⟨(R u27 Z941 27),(R Z5092 u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1786,Z6393,Z1786,Z1786⟩,⟨Z2827,(R Z7740 u128 128),Z2827,Z2827⟩,Z3820⟩⟩,⟨⟨⟨Z173,Z4316,Z173,Z173⟩,⟨(R u85 Z1188 85),(R Z5511 u100 100),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2195 u44 44),Z6769,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z544 91),Z4669,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),(R Z5813 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,Z6992,Z2427,Z2427⟩,Z3372⟩,⟨⟨(R u16 Z778 16),(R Z4889 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u94 Z1550 94),(R Z6097 u128 128),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7361 u128 128),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3639⟩,⟨⟨Z1001,(R Z5188 u120 120),Z1001,Z1001⟩,⟨(R u37 Z1885 37),Z6486,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2874,(R Z7852 u128 128),Z2874,Z2874⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1019 116),(R Z5198 u100 100),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1892 101),Z6534,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z192 u100 100),Z4348,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1199,(R Z5545 u100 100),Z1199,Z1199⟩,⟨(R u108 Z2205 108),(R Z6778 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3158⟩,⟨⟨(R u91 Z555 91),Z4692,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),(R Z5849 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2433,Z7004,Z2433,Z2433⟩,Z3380⟩,⟨⟨(R u16 Z787 16),(R Z4902 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1560 27),Z6122,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2708 37),Z7389,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4023 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5294 u120 120),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1971 37),Z6590,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z321 u8 8),Z4452,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1227 u8 8),(R Z5708 u100 100),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6845,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3253⟩,⟨⟨Z630,(R Z4749 u8 8),Z630,Z630⟩,⟨(R u91 Z1421 91),Z5973,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2547,Z7066,Z2547,Z2547⟩,Z3449⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5005,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1598 91),Z6237,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2764,Z7536,Z2764,Z2764⟩,Z3722⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4124,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z5370,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u120 120),Z6702,(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120)⟩,Z2998⟩,⟨⟨(R u104 Z389 104),Z4544,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5743 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2330 46),Z6891,(R u46 Z2330 46),(R u46 Z2330 46)⟩,Z3274⟩,⟨⟨(R u46 (R u16 Z686 16) 46),(R Z4792 u8 8),(R u46 (R u16 Z686 16) 46),(R u46 (R u16 Z686 16) 46)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z6018,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u116 Z2582 116),Z7140,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3545⟩,⟨⟨Z921,(R Z5063 u100 100),Z921,Z921⟩,⟨Z1712,Z6353,Z1712,Z1712⟩,⟨(R Z2803 u120 120),Z7658,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4248,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1174 u21 21),Z5417,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6730 u128 128),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u74 Z498 74),Z4612,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u94 (R u74 Z1350 74) 94),(R (R Z5783 u100 100) u120 120),(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2403,Z6950,Z2403,Z2403⟩,Z3322⟩,⟨⟨Z763,(R Z4857 u8 8),Z763,Z763⟩,⟨(R u94 Z1538 94),Z6062,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2630 116),(R Z7319 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3589⟩,⟨⟨(R u91 Z967 91),Z5115,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1812 u100 100),Z6454,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2850,(R Z7767 u128 128),Z2850,Z2850⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1028 116),Z5236,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1898 101),Z6552,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4384 u100 100),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1205,(R Z5549 u100 100),Z1205,Z1205⟩,⟨(R u108 Z2252 108),Z6801,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u46 Z3175 46)⟩,⟨⟨Z565,(R Z4712 u120 120),Z565,Z565⟩,⟨(R u91 Z1393 91),(R Z5869 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 (R u16 Z2439 16) 46),Z7028,(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,Z3386⟩,⟨⟨(R u16 Z796 16),Z4914,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1570 27),Z6150,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2732 101),(R Z7396 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4040 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5316,Z1095,Z1095⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6596,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u57 Z2955 57)⟩,⟨⟨Z326,Z4468,Z326,Z326⟩,⟨Z1235,(R (R Z5713 u100 100) u120 120),Z1235,Z1235⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6853,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R Z3260 u128 128)⟩,⟨⟨Z643,(R Z4757 u8 8),Z643,Z643⟩,⟨(R u91 Z1426 91),Z5981,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2560,Z7092,Z2560,Z2560⟩,Z3475⟩,⟨⟨Z896,(R Z5014 u100 100),Z896,Z896⟩,⟨(R u16 Z1626 16),Z6257,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2774 u38 38),Z7559,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4152 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1134,(R (R Z5378 u100 100) u120 120),Z1134,Z1134⟩,⟨(R (R u104 (R Z2062 u100 100) 104) u120 120),(R Z6707 u128 128),(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R u104 (R Z2062 u100 100) 104) u120 120)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z400 u80 80),(R Z4561 u100 100),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5750,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2341 46),Z6899,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3278⟩,⟨⟨Z724,(R Z4802 u8 8),Z724,Z724⟩,⟨(R u85 Z1493 85),Z6022,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2592,Z7164,Z2592,Z2592⟩,Z3550⟩,⟨⟨Z931,Z5073,Z931,Z931⟩,⟨(R Z1737 u38 38),Z6365,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2807,(R Z7681 u128 128),Z2807,Z2807⟩,Z3810⟩⟩,⟨⟨⟨Z151,(R Z4276 u100 100),Z151,Z151⟩,⟨(R u85 Z1178 85),(R Z5460 u120 120),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2157 108),Z6738,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u74 Z509 74),(R Z4636 u120 120),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1371 27),(R Z5787 u100 100),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2407,(R Z6958 u128 128),Z2407,Z2407⟩,Z3341⟩,⟨⟨Z768,(R (R (R Z4864 u8 8) u100 100) u120 120),Z768,Z768⟩,⟨(R u94 Z1542 94),Z6082,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u116 Z2675 116),Z7340,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3613⟩,⟨⟨(R u91 Z979 91),Z5145,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1817,Z6460,Z1817,Z1817⟩,⟨(R Z2855 u120 120),(R Z7790 u128 128),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3887,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1033 116),(R Z5258 u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z6562,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4412,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1212,(R Z5604 u120 120),Z1212,Z1212⟩,⟨(R u108 Z2259 108),Z6819,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u74 Z593 74),Z4728,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1397 27),Z5882,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2488,(R Z7035 u128 128),Z2488,Z2488⟩,Z3408⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4945,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1584 91),Z6159,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2740 101),Z7507,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5330 u100 100),Z1114,Z1114⟩,⟨(R u101 Z1995 101),Z6679,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z335,Z4512,Z335,Z335⟩,⟨Z1244,(R Z5721 u120 120),Z1244,Z1244⟩,⟨(R u37 Z2290 37),Z6876,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3266⟩,⟨⟨(R Z665 u69 69),(R Z4766 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1430 91),Z5992,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u116 Z2568 116),Z7113,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3496⟩,⟨⟨Z905,Z5039,Z905,Z905⟩,⟨Z1659,Z6281,Z1659,Z1659⟩,⟨(R Z2779 u38 38),(R Z7566 u128 128),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4176 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z5400,Z1148,Z1148⟩,⟨(R u121 Z2093 121),Z6715,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z429 u10 10),(R (R Z4576 u100 100) u120 120),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R Z1328 u10 10) u30 30),(R (R Z5770 u100 100) u120 120),(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6922,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3282⟩,⟨⟨(R u16 Z728 16),(R Z4810 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u94 Z1530 94),(R Z6028 u128 128),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2616 u52 52),(R Z7171 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3568⟩,⟨⟨Z935,(R Z5084 u120 120),Z935,Z935⟩,⟨Z1765,Z6390,Z1765,Z1765⟩,⟨Z2813,Z7736,Z2813,Z2813⟩,Z3816⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4304,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1184,(R Z5472 u100 100),Z1184,Z1184⟩,⟨Z2188,(R Z6747 u128 128),Z2188,Z2188⟩,(R u121 Z3132 121)⟩,⟨⟨(R u27 Z522 27),(R Z4660 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),Z5800,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2414,Z6979,Z2414,Z2414⟩,Z3355⟩,⟨⟨(R Z773 u80 80),(R Z4877 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u94 Z1546 94),Z6093,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z7357,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,Z3633⟩,⟨⟨Z989,(R Z5174 u120 120),Z989,Z989⟩,⟨(R u37 Z1879 37),Z6482,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2861,Z7846,Z2861,Z2861⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3992 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1073 85),(R Z5270 u100 100),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1938 101),(R Z6568 u128 128),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z296 u69 69),Z4436,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1222 u8 8),(R Z5634 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2268 108),Z6827,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3233⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4736 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1401 27),Z5956,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2499 57),Z7058,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3437⟩,⟨⟨(R u65 Z859 65),Z4976,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),(R Z6165 u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2753,Z7526,Z2753,Z2753⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4108 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1125 85),Z5364,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1999 101),Z6684,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z352 u69 69),Z4528,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1252 u120 120),Z5735,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u101 Z2317 101),(R Z6883 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3270⟩,⟨⟨Z671,(R Z4781 u8 8),Z671,Z671⟩,⟨(R Z1470 u30 30),Z6010,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2578 116),Z7132,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3510⟩,⟨⟨Z909,(R Z5053 u120 120),Z909,Z909⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6286,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2797,Z7650,Z2797,Z2797⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4204,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,(R Z5413 u120 120),Z1158,Z1158⟩,⟨Z2112,Z6722,Z2112,Z2112⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u65 Z450 65),(R Z4585 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1344 94),(R Z5777 u100 100),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6930,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3289⟩,⟨⟨(R u16 Z733 16),(R Z4852 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u94 Z1534 94),Z6040,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u116 Z2623 116),Z7311,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3575⟩,⟨⟨(R u27 Z945 27),Z5096,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1787,(R Z6398 u128 128),Z1787,Z1787⟩,⟨Z2829,Z7760,Z2829,Z2829⟩,Z3822⟩⟩,⟨⟨⟨Z184,Z4320,Z184,Z184⟩,⟨(R u85 Z1189 85),(R Z5522 u100 100),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2197 108),Z6770,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z546 91),Z4672,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),(R Z5839 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,Z6996,Z2429,Z2429⟩,Z3373⟩,⟨⟨(R u16 Z780 16),(R (R Z4898 u8 8) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u94 Z1551 94),(R Z6098 u128 128),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z7365,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,Z3641⟩,⟨⟨(R Z1011 u52 52),(R Z5189 u120 120),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6489 u128 128),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R (R Z2885 u40 40) u52 52),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30253 ok30253)
