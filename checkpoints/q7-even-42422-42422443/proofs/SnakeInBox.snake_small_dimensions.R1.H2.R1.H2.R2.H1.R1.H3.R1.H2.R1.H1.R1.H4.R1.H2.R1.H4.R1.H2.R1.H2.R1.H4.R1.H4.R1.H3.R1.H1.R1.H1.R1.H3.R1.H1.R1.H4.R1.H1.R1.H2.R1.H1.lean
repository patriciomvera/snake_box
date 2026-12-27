import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s39519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358887647) (lf 8560181040999756775438) (lf 57349)) (node (lf 55528894341157) (lf 1144021518205829148) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171377) (lf 8412580074508629049372) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076773038304280612) (lf 1153057303689166860) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 110511187370119) (lf 3326221) (lf 990876586591158298) (lf 110511187370119)) (node (lf 12685025453) (lf 1135014320561684532) (lf 12685025453) (lf 12685025453)) (node (lf 13490495625) (lf 900812291967615016) (lf 13490495625) (lf 13490495625)) (node (lf 128108474212521) (lf 122057602818142) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136348821) (lf 3178821) (lf 891820490170613828) (lf 117110136348821)) (node (lf 93696104730989123072213014) (lf 139651063988336) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134705007206597) (lf 9150593962542034059310) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577380161132323242088) (lf 693629111821877256) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6241624093) (lf 3408241) (lf 122059079008326) (lf 6241624093)) (node (lf 68723839311917) (lf 7822131141761518780444) (lf 68723839311917) (lf 68723839311917)) (node (lf 1008927827197329564) (lf 8412724220483030745172) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153058410315284664) (lf 103363488743436) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1335431) (lf 70927023808625) (lf 7305604288900155785236) (lf 1335431)) (node (lf 15503515811) (lf 878297596123529256) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 963856089681149980) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 135799618437140) (lf 1892455) (lf 1892455))) (node (node (lf 10537246853) (lf 3195163) (lf 8560172040397571784730) (lf 10537246853)) (node (lf 12819243183) (lf 1008913531800387648) (lf 12819243183) (lf 12819243183)) (node (lf 1925339) (lf 9372062974519473537064) (lf 1925339) (lf 1925339)) (node (lf 16040943843) (lf 16577495108) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546503) (lf 3244363) (lf 17181311104) (lf 10671546503)) (node (lf 1515577) (lf 9297861658262689251352) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 8265006138411358617658) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 9445615746041636225032) (lf 2023603) (lf 2023603))) (node (node (lf 990878240020267148) (lf 3506553) (lf 130856782774366) (lf 990878240020267148)) (node (lf 139100906021037) (lf 8486258964412544385052) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862871) (lf 1117018059967430756) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 8707863078881247084556) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630814725) (lf 141304359002361) (lf 11812372500) (lf 4630814725)) (node (lf 128104984289447) (lf 878304193461829676) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026937276495052932) (lf 1144000075715706908) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 10335182874) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879440521) (lf 3522857) (lf 120958090969124) (lf 11879440521)) (node (lf 106114751766697) (lf 963886881576763476) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040845519) (lf 9371783753541599313964) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590573) (lf 14898937907) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101165338624136) (lf 3244381) (lf 9445615774628938547260) (lf 101165338624136)) (node (lf 12953526425) (lf 9150341748868272947224) (lf 12953526425) (lf 12953526425)) (node (lf 16846135515) (lf 9150539929242110165056) (lf 16846135515) (lf 16846135515)) (node (lf 7852564565) (lf 792714907673067532) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365592719) (lf 878287699444989976) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808193998979228) (lf 9297933718055750565916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338141) (lf 882803942382665736) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792889672121417788) (lf 7305604285601620901902) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 8117459186528457113620) (lf 11208302727)) (node (lf 12550791331) (lf 1008913530592428078) (lf 12550791331) (lf 12550791331)) (node (lf 8486466157489704943750) (lf 9372080983420424912926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 974884) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7748434236364146507923) (lf 3522871) (lf 1062958370958917668) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 123158389456992) (lf 64325255864341) (lf 64325255864341)) (node (lf 14698602707) (lf 1008900882047959084) (lf 14698602707) (lf 14698602707)) (node (lf 69826438291503) (lf 1112516666208354398) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981886983952621714) (lf 3359079) (lf 8707755023276515573828) (lf 981886983952621714)) (node (lf 9224227824150620029082) (lf 1008889886931681304) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 8265096218100487585864) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974951) (lf 8707556834106585333772) (lf 974951) (lf 974951))) (node (node (lf 1297071879068287000) (lf 878296495806578716) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12819325103) (lf 8264952078723155656732) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 98415686221836) (lf 15369789603) (lf 15369789603)) (node (lf 139104664527037) (lf 11812323342) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 155655) (lf 140204578824383) (lf 122055320911886) (lf 155655)) (node (lf 88255274414894044026257412) (lf 878304192522305566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 8265042150715703230492) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474425541) (lf 9529876494) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 13490135177) (lf 3260687) (lf 891809493577941018) (lf 13490135177)) (node (lf 15906218125) (lf 954870335869190202) (lf 15906218125) (lf 15906218125)) (node (lf 745551) (lf 9150593959243499175976) (lf 745551) (lf 745551)) (node (lf 1049465172316979368) (lf 882808893070671932) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822230218758660702340) (lf 3293509) (lf 1062957276011003972) (lf 7822230218758660702340)) (node (lf 1515671) (lf 1144052856904466556) (lf 1515671) (lf 1515671)) (node (lf 1098999269653364932) (lf 9297996781644673400884) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1007733) (lf 8707556831907562078216) (lf 1007733) (lf 1007733))) (node (node (lf 51131384569869) (lf 3359091) (lf 140750776959046) (lf 51131384569869)) (node (lf 68723570810909) (lf 711654510547943452) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 1135023662652325972) (lf 1826911) (lf 1826911)) (node (lf 8523849851) (lf 107761535320076) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597603) (lf 70927023743041) (lf 8707556838504631844884) (lf 1597603)) (node (lf 8486285992611741450374) (lf 900827139132686376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 1008892085954936860) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 882803943187972116) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961448981879698046982) (lf 3326235) (lf 122056126218266) (lf 9961448981879698046982)) (node (lf 131404458762415) (lf 1116999922857476160) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 6862999537914772619308) (lf 7449731143) (lf 7449731143)) (node (lf 2056427) (lf 1071964475467087940) (lf 2056427) (lf 2056427))) (node (node (lf 1253401) (lf 3391829) (lf 1071977669405294684) (lf 1253401)) (node (lf 8120639541) (lf 7895918115857467949080) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568553853078) (lf 954865383100809274) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859795) (lf 9445624753240890982408) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 3375485) (lf 140753058660456) (lf 1302559)) (node (lf 139101174472885) (lf 9371702679952213475356) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699612375) (lf 1144050653250650224) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072701) (lf 5682263785514463297550) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 141304358969537) (lf 1071953478270435348) (lf 13221601413)) (node (lf 828759099802173576) (lf 1008913530458210348) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 56629748359175) (lf 6346436652957855711262) (lf 56629748359175) (lf 56629748359175)) (node (lf 66527500755045) (lf 990890334647713818) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1450125) (lf 3457327) (lf 882808885621522468) (lf 1450125)) (node (lf 864788446912544936) (lf 116561319690324) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1695945) (lf 9298023798844391161900) (lf 1695945) (lf 1695945)) (node (lf 1135037413930598572) (lf 16577790056) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 85232590831888008332066826) (lf 3162463) (lf 127555966140476) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 7084360455804573614104) (lf 16711622809) (lf 16711622809)) (node (lf 14967070875) (lf 1008911877164236864) (lf 14967070875) (lf 14967070875)) (node (lf 16712114405) (lf 81373255860236) (lf 16712114405) (lf 16712114405))) (node (node (lf 999903581552459918) (lf 878307490654584856) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 7895990175650529263644) (lf 4362592287) (lf 4362592287)) (node (lf 15101321437) (lf 12013600776) (lf 15101321437) (lf 15101321437)) (node (lf 141304224768221) (lf 96766552997902) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 127553281785876) (lf 13355835527)) (node (lf 102266259734690) (lf 1116999921649516590) (lf 102266259734690) (lf 102266259734690)) (node (lf 57729259986953) (lf 774711502401011752) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 129749620252708) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801155093) (lf 3473723) (lf 15838576676) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 1144037463741677664) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995625029) (lf 8486529189186280128556) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773452463) (lf 792710509358055432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4093878299) (lf 3539303) (lf 129755526299716) (lf 4093878299)) (node (lf 35738222026781) (lf 1026904285441196056) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438441811996) (lf 9371954905720602493000) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023655) (lf 1044912086343516172) (lf 2023655) (lf 2023655))) (node (node (lf 1335331) (lf 878307490923020316) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 7084387479601361141788) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 891811141905858572) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131196) (lf 7305757407988951777294) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 548883) (lf 9445881521099733975230) (lf 140747018862606) (lf 548883)) (node (lf 3154452519) (lf 1008913529518686238) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231119024) (lf 9298059818845317169180) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 134705812644037) (lf 990890333842407438) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 106507) (lf 3522835) (lf 1071953478673088538) (lf 106507)) (node (lf 1062952877965025420) (lf 1035935129162006586) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876611) (lf 1026913081534218280) (lf 876611) (lf 876611)) (node (lf 1925227) (lf 12617932860) (lf 1925227) (lf 1925227))) (node (node (lf 5838675991) (lf 3227975) (lf 999907980739330118) (lf 5838675991)) (node (lf 1466519) (lf 6420169582758764707864) (lf 1466519) (lf 1466519)) (node (lf 9003002017000365523092) (lf 9150449850652492824628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023669) (lf 1062924286098178056) (lf 2023669) (lf 2023669))) (node (node (lf 103914386186381) (lf 3506547) (lf 9445777909713082318918) (lf 103914386186381)) (node (lf 106115557187765) (lf 6346436651858344083484) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701855) (lf 1117015860944175200) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833403) (lf 108861046964236) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409359877) (lf 70926889590849) (lf 882786895388770324) (lf 1409359877)) (node (lf 57727112241161) (lf 1026927928699289640) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 1026906484464451612) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777063) (lf 9933086740) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044522893318) (lf 3178789) (lf 140747824168986) (lf 81605370723245044522893318)) (node (lf 16040583343) (lf 963880284506996808) (lf 16040583343) (lf 16040583343)) (node (lf 7449731087) (lf 9297969755648862617644) (lf 7449731087) (lf 7449731087)) (node (lf 68727060930605) (lf 13288128563) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3825410057) (lf 3359063) (lf 1062977067220303976) (lf 3825410057)) (node (lf 3825541145) (lf 9371657641756916432920) (lf 3825541145) (lf 3825541145)) (node (lf 6241869907) (lf 8412616123096857378880) (lf 6241869907) (lf 6241869907)) (node (lf 2007157) (lf 129751499767816) (lf 2007157) (lf 2007157))) (node (node (lf 2080563215) (lf 3539325) (lf 8707908158857985982556) (lf 2080563215)) (node (lf 103915996946589) (lf 7084324429206577840156) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194702) (lf 806221308240166920) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889492573) (lf 7305577264003856629774) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1006706695) (lf 141304224555201) (lf 8560136008302017871892) (lf 1006706695)) (node (lf 8560118009301034123400) (lf 107213927350316) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 98531217821735768159698950) (lf 9297942726354516951070) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243913) (lf 11811577892) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812111379) (lf 3473717) (lf 999902477677985828) (lf 1812111379)) (node (lf 417827) (lf 1008923977362178134) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 7896161321232462676012) (lf 1728595) (lf 1728595)) (node (lf 62129856929839) (lf 15972810803) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 102815008792731) (lf 3342687) (lf 8560280145480326545468) (lf 102815008792731)) (node (lf 11585104751532957909018) (lf 864774698855563288) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 9150611986836148224064) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 9445399575458545303564) (lf 16980549845) (lf 16980549845))) (node (node (lf 6509813789) (lf 1026927927625547800) (lf 6509813789) (lf 6509813789)) (node (lf 8523341883) (lf 783712104586002460) (lf 8523341883) (lf 8523341883)) (node (lf 140752589668572) (lf 990890333439754248) (lf 140752589668572) (lf 140752589668572)) (node (lf 139105067049149) (lf 9529753614) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1122313) (lf 3227913) (lf 8560280123490093989908) (lf 1122313)) (node (lf 128655344124066) (lf 878307492533633076) (lf 128655344124066) (lf 128655344124066)) (node (lf 1477237857281671176) (lf 7822284270745919422504) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136904835916005) (lf 135802840809540) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83418980840616371656237074) (lf 3309885) (lf 1071977664975962148) (lf 83418980840616371656237074)) (node (lf 134702859460757) (lf 1135032463510175844) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327672045589) (lf 1116987273641852972) (lf 64327672045589) (lf 64327672045589)) (node (lf 1076488969238724782) (lf 78074452492296) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 51129237069845) (lf 3244397) (lf 8707854102468317904964) (lf 51129237069845)) (node (lf 68723570860085) (lf 1134990677303492632) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766869) (lf 1035937872975020104) (lf 139103053766869) (lf 139103053766869)) (node (lf 113643749955258445950943288) (lf 11812306956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1859747) (lf 1008913529384468508) (lf 1859747) (lf 1859747)) (node (lf 4362592317) (lf 8486340029205837201436) (lf 4362592317) (lf 4362592317)) (node (lf 64328745951333) (lf 16577036300) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445872510601273245884) (lf 8707709957593427836942) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1204357) (lf 70927023841401) (lf 693635708891643924) (lf 1204357)) (node (lf 11745435815) (lf 1116999920575774750) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 954848890426392604) (lf 581699) (lf 581699)) (node (lf 1062977070778040516) (lf 806229005626982420) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1206980094170578948) (lf 3277077) (lf 8560136011600552755226) (lf 1206980094170578948)) (node (lf 1360147564766552102) (lf 1144021520219095098) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 1794255) (lf 1116985074618597416) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 1112516663926652988) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 3424585) (lf 14899609694) (lf 10671562903)) (node (lf 1368215) (lf 8264843990133075312664) (lf 1368215) (lf 1368215)) (node (lf 52232641372183) (lf 9150593965840568942644) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 103363220307976) (lf 2007219) (lf 2007219))) (node (node (lf 121506572181645) (lf 3408249) (lf 130856648556636) (lf 121506572181645)) (node (lf 103916399665325) (lf 7379454319987958022172) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664121374) (lf 9372063005305799114848) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980599003) (lf 129751768203276) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483134469) (lf 70926621089889) (lf 1062930883167944724) (lf 2483134469)) (node (lf 10920724715757726105608) (lf 1135014319756378152) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1026937276696404162) (lf 1035913683719208988) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407143297191) (lf 96767358427162) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13892837519) (lf 3326245) (lf 103365904662564) (lf 13892837519)) (node (lf 11879702701) (lf 109964249923656) (lf 11879702701) (lf 11879702701)) (node (lf 1695887) (lf 8264979109117012951084) (lf 1695887) (lf 1695887)) (node (lf 13429788193594314407980) (lf 14764703795) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 828746454143238280) (lf 3539287) (lf 8117450201319434911804) (lf 828746454143238280)) (node (lf 12416622761) (lf 8264898033328603856920) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 9371846814931498893376) (lf 6376087579) (lf 6376087579)) (node (lf 8121131061) (lf 8707908112678497615880) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882915343) (lf 3441023) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 8264916049926136627228) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918370892693662) (lf 1112473779482869768) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68727329366077) (lf 8707529813608332689422) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1543626759) (lf 1157564759124213952) (lf 8560172037099036901396) (lf 1543626759)) (node (lf 15772016813) (lf 878300895061114926) (lf 15772016813) (lf 15772016813)) (node (lf 8486466157489772093634) (lf 1008893185466564638) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731273269289) (lf 135802839924772) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10403094675) (lf 3408183) (lf 990899676335603748) (lf 10403094675)) (node (lf 1466531) (lf 1135024766928781398) (lf 1466531) (lf 1466531)) (node (lf 102157552558725185994768402) (lf 9371900847131911159852) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826572574767) (lf 17181892736) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 837756402579759250) (lf 3342691) (lf 8707908141265799938108) (lf 837756402579759250)) (node (lf 16845873339) (lf 8486457120597125791768) (lf 16845873339) (lf 16845873339)) (node (lf 68725987057749) (lf 1144019866925006912) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443416757) (lf 84671790792716) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362313753) (lf 1135014318682636312) (lf 4362313753) (lf 4362313753)) (node (lf 12953575611) (lf 6862999529118679597084) (lf 12953575611) (lf 12953575611)) (node (lf 6778806307) (lf 1152996279987888136) (lf 6778806307) (lf 6778806307)) (node (lf 141304224653533) (lf 1062927584633061390) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9740205152082650513412) (lf 3195149) (lf 96767358304282) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 1026927929504596020) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012103) (lf 9298023796645367906344) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 1441911) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516339658901) (lf 3440961) (lf 1071986461069115428) (lf 99516339658901)) (node (lf 1098979476296319124) (lf 1135033563021803622) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12544308438262509764628) (lf 9372062976718496792620) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129856946281) (lf 7305577260705321746440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 4093878293) (lf 3211631) (lf 9445777908613570691140) (lf 4093878293)) (node (lf 35738221977645) (lf 6198817663272125448220) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890928797) (lf 1144024264971518024) (lf 123709890928797) (lf 123709890928797)) (node (lf 136905641238713) (lf 1062946278478807052) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 29140078370853) (lf 1116978477548142603) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806492703664705601592) (lf 9371783744745506291740) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 64328745918533) (lf 1044933529236733964) (lf 64328745918533) (lf 64328745918533)) (node (lf 115457138711704186634747966) (lf 8707745986390446866446) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))) (node (node (node (node (node (lf 155653) (lf 141304358887615) (lf 8707754993589701623822) (lf 155653)) (node (lf 88253503491431971867082756) (lf 878294296917508126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197728441) (lf 864776897878818844) (lf 141300197728441) (lf 141300197728441)) (node (lf 107598678058756990325784612) (lf 806229005224329230) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10268778629) (lf 3162383) (lf 1062934181702828058) (lf 10268778629)) (node (lf 15906250925) (lf 1144021519816441908) (lf 15906250925) (lf 15906250925)) (node (lf 128106595131529) (lf 9150485872852442087464) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 127555160834099) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 6641530511650192507012) (lf 3195205) (lf 13154779204) (lf 6641530511650192507012)) (node (lf 1515699) (lf 1135043458626453624) (lf 1515699) (lf 1515699)) (node (lf 121510330671253) (lf 7084387492795500675124) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577380161132323242088) (lf 6936669400828223897608) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 33537050976269) (lf 3441009) (lf 127556637229126) (lf 33537050976269)) (node (lf 68723839311901) (lf 7895918118056491204636) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520860) (lf 1008922872280514644) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1121531563521933496) (lf 8117414146134136815628) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597575) (lf 70927023808609) (lf 84672327663636) (lf 1597575)) (node (lf 11745419399) (lf 878300894658461736) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 9371909845535072895004) (lf 1728707) (lf 1728707)) (node (lf 61029942616135) (lf 846775146168942612) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11611119757) (lf 3244315) (lf 8707745992987516633114) (lf 11611119757)) (node (lf 11879702671) (lf 1026927930309902400) (lf 11879702671) (lf 11879702671)) (node (lf 128657491869890) (lf 9372080988917983051816) (lf 128657491869890) (lf 128657491869890)) (node (lf 16846282987) (lf 1112511166905303108) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429708439) (lf 3260747) (lf 999920075367235676) (lf 14429708439)) (node (lf 4362543157) (lf 9371648634557661675544) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951430) (lf 864793390553235514) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056419) (lf 108860778528776) (lf 2056419) (lf 2056419))) (node (node (lf 990895282651873428) (lf 3539321) (lf 140752387571806) (lf 990895282651873428)) (node (lf 139100906021021) (lf 756690506821730332) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025162911) (lf 1117019159479058534) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846250171) (lf 8707908114877520871436) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 141304359002337) (lf 990888684977618964) (lf 10000343173)) (node (lf 128105521225897) (lf 878307491996762156) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630279) (lf 9298275991627431346204) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 12013748250) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171593) (lf 3457325) (lf 122057602613284) (lf 1171593)) (node (lf 11879686313) (lf 1008922877850550356) (lf 11879686313) (lf 11879686313)) (node (lf 14966972559) (lf 8265006130714777223212) (lf 14966972559) (lf 14966972559)) (node (lf 138554371817700) (lf 14899634270) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1269787) (lf 3277149) (lf 108864268189756) (lf 1269787)) (node (lf 16711688377) (lf 8264916047727113371672) (lf 16711688377) (lf 16711688377)) (node (lf 14832853147) (lf 8265105220901695832128) (lf 14832853147) (lf 14832853147)) (node (lf 7852564533) (lf 6936642381429482881036) (lf 7852564533) (lf 7852564533))) (node (node (lf 855771350710796430) (lf 878296495538143256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 9371720694350722990108) (lf 1564735) (lf 1564735)) (node (lf 8657838175) (lf 891787497708085256) (lf 8657838175) (lf 8657838175)) (node (lf 114852565098911132447113276) (lf 84671925010446) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 8560181044298291658772) (lf 13355786375)) (node (lf 15772016803) (lf 1026927929101942830) (lf 15772016803) (lf 15772016803)) (node (lf 1646665) (lf 6862963506918730334248) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 120952453488676) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1220629) (lf 3359035) (lf 14764703780) (lf 1220629)) (node (lf 33538661720085) (lf 1117015865977405536) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 9150593961442522431532) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567834702) (lf 1062971569863491678) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1286173) (lf 3408231) (lf 120959433146436) (lf 1286173)) (node (lf 1548349) (lf 9150593950447406153752) (lf 1548349) (lf 1548349)) (node (lf 12839366271999406669852) (lf 9298113886230101524552) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974935) (lf 96766418780172) (lf 974935) (lf 974935))) (node (node (lf 1297089471254331416) (lf 878297595318222876) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12819325087) (lf 8412526031313100505116) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 135799081566220) (lf 15772475619) (lf 15772475619)) (node (lf 139104664395965) (lf 999895883829723150) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 286727) (lf 140203773386943) (lf 127552879132686) (lf 286727)) (node (lf 88255274414894044227608580) (lf 900827138461597726) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9445602264933595545776) (lf 8412616103305648078876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307497681093) (lf 12013649934) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 13490266249) (lf 3293455) (lf 11812421658) (lf 13490266249)) (node (lf 103915728511117) (lf 963877535123947578) (lf 103915728511117) (lf 103915728511117)) (node (lf 876623) (lf 9298167911833444024360) (lf 876623) (lf 876623)) (node (lf 9150634525732254580904) (lf 1112496872717058108) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7822230220957683957892) (lf 3342661) (lf 1071964475265761348) (lf 7822230220957683957892)) (node (lf 2023609) (lf 5829873772398985314328) (lf 2023609) (lf 2023609)) (node (lf 990909030104334484) (lf 7379562419573154644020) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958563) (lf 846751500763168776) (lf 958563) (lf 958563))) (node (node (lf 86322065875085) (lf 3391859) (lf 8781641079862801956934) (lf 86322065875085)) (node (lf 95509714830349899919622172) (lf 9150296715071022415900) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690034775) (lf 1008923971792142422) (lf 53332690034775) (lf 53332690034775)) (node (lf 8389615723) (lf 8117450174931155845132) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 873787397950718084) (lf 70927023611969) (lf 9445426601454356086804) (lf 873787397950718084)) (node (lf 1384489) (lf 954870334661230632) (lf 1384489) (lf 1384489)) (node (lf 11953868501719538221060) (lf 9150593952646429409308) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777123) (lf 1112496870032703508) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9961593097067773902854) (lf 3178785) (lf 127553684439066) (lf 9961593097067773902854)) (node (lf 11745419407) (lf 1135014321366990912) (lf 11745419407) (lf 11745419407)) (node (lf 5302181903) (lf 7084360466799689891884) (lf 5302181903) (lf 5302181903)) (node (lf 1941613) (lf 1112519962998456388) (lf 1941613) (lf 1941613))) (node (node (lf 1677910025) (lf 3424597) (lf 1044957171152650334) (lf 1677910025)) (node (lf 4362543145) (lf 8264852997332330070040) (lf 4362543145) (lf 4362543145)) (node (lf 9076798001593970114710) (lf 1008908578629353530) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 120955406614536) (lf 1859763) (lf 1859763))) (node (node (lf 2080595983) (lf 3391869) (lf 130857722298476) (lf 2080595983)) (node (lf 106115557073053) (lf 6420241642551826022428) (lf 106115557073053) (lf 106115557073053)) (node (lf 122610245099679) (lf 1144052852273938544) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889607277) (lf 666610812592488462) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 13221666949) (lf 141304358772929) (lf 7231970434992514236436) (lf 13221666949)) (node (lf 1044936280432255142) (lf 1026927928967725100) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 98530627489893313900199942) (lf 7822194193255813709854) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 999897533902471194) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1450121) (lf 3375413) (lf 891816085010481188) (lf 1450121)) (node (lf 1466419) (lf 1117009268907638868) (lf 1466419) (lf 1466419)) (node (lf 1843407) (lf 8412616112101741101100) (lf 1843407) (lf 1843407)) (node (lf 138554371768492) (lf 15839158380) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 85232590957989897477251082) (lf 3211615) (lf 129754989428796) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 8264952076524132401176) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 9150593972437638709312) (lf 14698569883) (lf 14698569883)) (node (lf 16712114389) (lf 8117234002149041668108) (lf 16712114389) (lf 16712114389))) (node (node (lf 999903581552427150) (lf 900827138058944536) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523358271) (lf 8264925057125391384604) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490653) (lf 9127780360) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224768189) (lf 846754799298052110) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 129752305074196) (lf 13355901063)) (node (lf 128654538801314) (lf 1135014320159031342) (lf 128654538801314) (lf 128654538801314)) (node (lf 57729259970569) (lf 9297933724652820332584) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 129750358917156) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801187861) (lf 3522875) (lf 15972810788) (lf 46732801187861)) (node (lf 93091568007182266614972436) (lf 1035953271707844708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 51132995624981) (lf 9150611975841031946284) (lf 51132995624981) (lf 51132995624981)) (node (lf 140203773255855) (lf 7305541231908302716936) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6241361947) (lf 3309929) (lf 130855037943876) (lf 6241361947)) (node (lf 68723839311931) (lf 9150611964845915668504) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890978005) (lf 8486529204579442917448) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023639) (lf 1062926485121433612) (lf 2023639) (lf 2023639))) (node (node (lf 6644080675) (lf 900827138327379996) (lf 6644080675) (lf 6644080675)) (node (lf 17114325151) (lf 7379535384781250838556) (lf 17114325151) (lf 17114325151)) (node (lf 59930162520133) (lf 9395658764) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445872513900345000124) (lf 103363622961166) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 548899) (lf 9445881518900173848766) (lf 8707863079980758712334) (lf 548899)) (node (lf 6912548903) (lf 1026927928028200990) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620096901296) (lf 9371846795140289593372) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 134706081079493) (lf 1112510063769780238) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 122891) (lf 3178773) (lf 7231970438291049119770) (lf 122891)) (node (lf 1433647) (lf 107214866874426) (lf 1433647) (lf 1433647)) (node (lf 876635) (lf 9150611973642008690728) (lf 876635) (lf 876635)) (node (lf 7449976939) (lf 16577429564) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080563219) (lf 3293511) (lf 1044943977013116998) (lf 2080563219)) (node (lf 1564839) (lf 6641530511643681980440) (lf 1564839) (lf 1564839)) (node (lf 1098999269653250196) (lf 9298023803242437673012) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056437) (lf 11812274184) (lf 2056437) (lf 2056437))) (node (node (lf 121506572230797) (lf 3539315) (lf 122060555403356) (lf 121506572230797)) (node (lf 106115557187757) (lf 6420223628153316507676) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364418591) (lf 1135030259722092640) (lf 69825364418591) (lf 69825364418591)) (node (lf 8255266875) (lf 120955675049996) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483101701) (lf 70926889525345) (lf 891794094777729044) (lf 2483101701)) (node (lf 31338833158153) (lf 1035935127954047016) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111478853765) (lf 9150611967044938924060) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608413863) (lf 16577101844) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10671480967) (lf 3195173) (lf 8560280126788628873242) (lf 10671480967)) (node (lf 16040452239) (lf 1008916280780783688) (lf 16040452239) (lf 16040452239)) (node (lf 1695943) (lf 7084387488397454164012) (lf 1695943) (lf 1695943)) (node (lf 68726792429613) (lf 13289021510) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10330428896601853558792) (lf 3408215) (lf 1071984266475061352) (lf 10330428896601853558792)) (node (lf 8120639529) (lf 6420223625954293252120) (lf 8120639529) (lf 8120639529)) (node (lf 8255152219) (lf 900825486107148352) (lf 8255152219) (lf 8255152219)) (node (lf 8389599349) (lf 130851011411976) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228112399) (lf 3359103) (lf 4228112399) (lf 4228112399)) (node (lf 139100905971885) (lf 7379472334386467536924) (lf 139100905971885) (lf 139100905971885)) (node (lf 8265145767599913156766) (lf 806222407751811080) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492541) (lf 81373390077966) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1543577607) (lf 141303956119745) (lf 8707709960891962720276) (lf 1543577607)) (node (lf 1044936280432255112) (lf 1116999921515298860) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 127008023060679) (lf 7084360459103108497438) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243881) (lf 103366105989156) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5570207763) (lf 3506485) (lf 1071960072789655588) (lf 5570207763)) (node (lf 417811) (lf 1026938375871692886) (lf 417811) (lf 417811)) (node (lf 5839167571) (lf 8265096202707324796972) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 15973376110) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 102814874558611) (lf 3440993) (lf 8707854098070271393852) (lf 102814874558611)) (node (lf 12819341499) (lf 9298023787849274884120) (lf 12819341499) (lf 12819341499)) (node (lf 53332555817045) (lf 9298185939426093072448) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549813) (lf 792718206208000012) (lf 16980549813) (lf 16980549813))) (node (node (lf 4362330137) (lf 1035935126880305176) (lf 4362330137) (lf 4362330137)) (node (lf 4228243487) (lf 9150368772665060474908) (lf 4228243487) (lf 4228243487)) (node (lf 1859683) (lf 1112510063367127048) (lf 1859683) (lf 1859683)) (node (lf 141304224719085) (lf 990869989521391630) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 40134926082057) (lf 3260681) (lf 8707854076080038838292) (lf 40134926082057)) (node (lf 1417261) (lf 900827139937992756) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 8265006128515753967656) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659657) (lf 135802975027270) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 83418980840616371454885892) (lf 3350935) (lf 1062971565098647588) (lf 83418980840616371454885892)) (node (lf 846777897163571348) (lf 1144039662764933220) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12544308438262509879364) (lf 1135001672419770412) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1144045712696787118) (lf 9445372551661757775880) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 33537051025421) (lf 3260781) (lf 8707863109667572662340) (lf 33537051025421)) (node (lf 33539064438813) (lf 1143997876692451352) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733455517) (lf 9150620998433449492552) (lf 121510733455517) (lf 121510733455517)) (node (lf 13872528070710259515448) (lf 990888684440748044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 24741763391523) (lf 1026927927893983260) (lf 24741763391523) (lf 24741763391523)) (node (lf 8657575999) (lf 837755300114546716) (lf 8657575999) (lf 8657575999)) (node (lf 59930430971973) (lf 990890333708189708) (lf 59930430971973) (lf 59930430971973)) (node (lf 2089087) (lf 7305793436785970806798) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 70927023841393) (lf 792718206744870932) (lf 1335429)) (node (lf 11342766215) (lf 1135014319085289502) (lf 11342766215) (lf 11342766215)) (node (lf 680003) (lf 9150539909450900865052) (lf 680003) (lf 680003)) (node (lf 1099005867797004484) (lf 81367283302420) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1206988890263601156) (lf 3326229) (lf 8707709964190497603610) (lf 1206988890263601156)) (node (lf 1360147564766552078) (lf 900827140743299136) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 1925327) (lf 1134999473396514856) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 13153894451) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3457353) (lf 15570698344) (lf 14429659287)) (node (lf 2023591) (lf 8412417942723020161048) (lf 2023591) (lf 2023591)) (node (lf 12618104422856248672278) (lf 1116991671688364084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 8117414143935113560072) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730837) (lf 3424633) (lf 140752253354076) (lf 121508719730837)) (node (lf 103916399665309) (lf 7822176177757792567324) (lf 103916399665309) (lf 103916399665309)) (node (lf 105785658228184424395685918) (lf 9372081019704308629600) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980598971) (lf 130851279847436) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630618117) (lf 70926621089857) (lf 1071938082556903444) (lf 4630618117)) (node (lf 10920940896786378440740) (lf 1144021519011135528) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 954873085387358340) (lf 9150620974244193681436) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266394310) (lf 96767358984218) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 927837191354310790) (lf 3375401) (lf 107763951239204) (lf 927837191354310790)) (node (lf 106114751783081) (lf 1117002671837872200) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972615) (lf 837764096207568940) (lf 14966972615) (lf 14966972615)) (node (lf 13429788191944845590572) (lf 14765416540) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 84122707067016) (lf 3490139) (lf 8560172059089269456956) (lf 84122707067016)) (node (lf 12416622745) (lf 8412471985918548705304) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961242) (lf 8265096213702441074752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566565) (lf 9445777875628221857800) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218076303) (lf 3473791) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697948) (lf 8412490002516081475612) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371950412022486253726) (lf 74770213535752) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 68726792364093) (lf 693632410356760590) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4764852231) (lf 1157564758855778496) (lf 8707745989688981749780) (lf 4764852231)) (node (lf 12550774947) (lf 878304193596047406) (lf 12550774947) (lf 12550774947)) (node (lf 7896134315035445444742) (lf 1026907583976079390) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 108856349188132) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161191059) (lf 3424567) (lf 999906875724562468) (lf 14161191059)) (node (lf 1466515) (lf 1144031966183538774) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 963864885774172204) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 999920075568562268) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 981871590655615122) (lf 3375461) (lf 8781695117560772362300) (lf 981871590655615122)) (node (lf 138001394393243) (lf 963853890657894424) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555767837) (lf 9298276011418640646208) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298276040562678857908) (lf 8117261023746805940236) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6509797401) (lf 1144021517937393688) (lf 6509797401) (lf 6509797401)) (node (lf 12953575599) (lf 7084360458003596869660) (lf 12953575599) (lf 12953575599)) (node (lf 106993846205060452603936802) (lf 1152996279988445192) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304224653501) (lf 1152999578522648590) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9740205152083657170950) (lf 3244301) (lf 846761396367818778) (lf 9740205152083657170950)) (node (lf 59927477723149) (lf 1035935128759353396) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512009) (lf 9371810772940340330536) (lf 13490512009) (lf 13490512009)) (node (lf 128108608430249) (lf 2023600) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108525703317) (lf 3473729) (lf 882808892869345340) (lf 117108525703317)) (node (lf 1098981675319574676) (lf 1144040762276560998) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510330785989) (lf 9372080991117006307372) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926084202605) (lf 81372987424776) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6241361941) (lf 3285391) (lf 9445795923012080205892) (lf 6241361941)) (node (lf 35738221977629) (lf 6346391615862070296604) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218653) (lf 9298276015816687157320) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956185273) (lf 1071953477733564428) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 24741763391493) (lf 1116978477548462108) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115691421873) (lf 7379562406379015110684) (lf 106115691421873) (lf 106115691421873)) (node (lf 64328745918501) (lf 1112518859728715788) (lf 64328745918501) (lf 64328745918501)) (node (lf 115457138711704186634616894) (lf 9445615749340171108366) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))) (node (node (node (node (node (lf 286725) (lf 141304358756543) (lf 9445624756539425865742) (lf 286725)) (node (lf 88255274414894044227608610) (lf 878296495940796446) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197728433) (lf 9150449837458353291292) (lf 141300197728433) (lf 141300197728433)) (node (lf 107598678076773038304034852) (lf 891811142040076302) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 11342520453) (lf 3211535) (lf 1071941381091786778) (lf 11342520453)) (node (lf 12684992653) (lf 878307492936286266) (lf 12684992653) (lf 12684992653)) (node (lf 15638012041) (lf 8265096200508301541416) (lf 15638012041) (lf 15638012041)) (node (lf 1117020816129425608) (lf 135805256728680) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7822122132367603810436) (lf 3227973) (lf 990899681972944964) (lf 7822122132367603810436)) (node (lf 1564857) (lf 1144050657881211000) (lf 1564857) (lf 1564857)) (node (lf 134705007206549) (lf 8264979113515059462196) (lf 134705007206549) (lf 134705007206549)) (node (lf 1657395039200723048) (lf 84671522357256) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 51129237020685) (lf 3457393) (lf 129755660517446) (lf 51129237020685)) (node (lf 33538661785629) (lf 8264852999531353325596) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135028616763703452) (lf 9298167936022699835476) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153058410315186360) (lf 8560136003903971360780) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1335443) (lf 70927023808577) (lf 8117261028144852451348) (lf 1335443)) (node (lf 15503581351) (lf 878304193193394216) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 8412724189696705167388) (lf 1859779) (lf 1859779)) (node (lf 61029808365639) (lf 846758101792555028) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 94568470126724) (lf 3277083) (lf 108861986488346) (lf 94568470126724)) (node (lf 16040468655) (lf 1035935129564659776) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 8264925065921484406828) (lf 1695823) (lf 1695823)) (node (lf 1958123) (lf 1044942877702815812) (lf 1958123) (lf 1958123))) (node (node (lf 14429642887) (lf 3342667) (lf 1044956071641022556) (lf 14429642887)) (node (lf 3825639465) (lf 6862900447727854010392) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553951382) (lf 9150449853951027707962) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056403) (lf 8117459179931387346952) (lf 2056403) (lf 2056403))) (node (node (lf 990895282651873420) (lf 3187075) (lf 129757942218856) (lf 990895282651873420)) (node (lf 106115557138605) (lf 9150341751067296202780) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862863) (lf 1144040757645934694) (lf 140202833862863) (lf 140202833862863)) (node (lf 16846119099) (lf 9445777877827245113356) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221568645) (lf 141304359002305) (lf 999895884232376340) (lf 13221568645)) (node (lf 128104984289417) (lf 900827139401121836) (lf 128104984289417) (lf 128104984289417)) (node (lf 56630687899719) (lf 9372062967922403770396) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 10335739930) (lf 1908841) (lf 1908841))) (node (node (lf 1450127) (lf 3359023) (lf 129754184122404) (lf 1450127)) (node (lf 12953460909) (lf 1026937276360065108) (lf 12953460909) (lf 12953460909)) (node (lf 16040714383) (lf 864785693971841068) (lf 16040714383) (lf 16040714383)) (node (lf 130307833233580) (lf 16577708126) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 32437673631771) (lf 3293533) (lf 120958896275516) (lf 32437673631771)) (node (lf 12416524441) (lf 7895990173451506008088) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 8412724209487914467392) (lf 14967070931) (lf 14967070931)) (node (lf 7852433461) (lf 7231790286609372577804) (lf 7852433461) (lf 7852433461))) (node (node (lf 999886538786652302) (lf 878300893584719896) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592315) (lf 7379481341585722294300) (lf 4362592315) (lf 4362592315)) (node (lf 8657838173) (lf 891811141637423112) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792886373586534460) (lf 8117261024846317568014) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 120956211920916) (lf 10134610055)) (node (lf 15772115119) (lf 1035935128356700206) (lf 15772115119) (lf 15772115119)) (node (lf 57729259987013) (lf 7822194198753371848744) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 120954265763876) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 29139004497941) (lf 3391803) (lf 14898937892) (lf 29139004497941)) (node (lf 64324987297813) (lf 1135030264486920288) (lf 64324987297813) (lf 64324987297813)) (node (lf 8043744303020015894674) (lf 9298167914032467279916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332567638062) (lf 1112518865902731368) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1946378261) (lf 3424615) (lf 122058944790596) (lf 1946378261)) (node (lf 35738222026805) (lf 9298167903037351002136) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861148) (lf 9150593976835685220424) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2040055) (lf 882782497342259212) (lf 2040055) (lf 2040055))) (node (node (lf 1297089473536049180) (lf 878300893853155356) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114325179) (lf 810733702350274588) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 1112492471449255948) (lf 15504007331) (lf 15504007331)) (node (lf 139104127525053) (lf 1044931880103510030) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 548871) (lf 9445881521099734106334) (lf 129751902421006) (lf 548871)) (node (lf 1368103) (lf 954870333990141982) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 900805694897848348) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134706081112293) (lf 9530433550) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 110512261243017) (lf 3326223) (lf 990888685380272154) (lf 110512261243017)) (node (lf 130304812916909) (lf 1008913531397734458) (lf 130304812916909) (lf 130304812916909)) (node (lf 647179) (lf 9371954888128416448552) (lf 647179) (lf 647179)) (node (lf 1117020816129196200) (lf 891816085010481203) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7822230220957885309060) (lf 3162439) (lf 13288996934) (lf 7822230220957885309060)) (node (lf 1564851) (lf 6198808653873847435288) (lf 1564851) (lf 1564851)) (node (lf 1098999269653364884) (lf 7822284277342989189172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007699) (lf 9127100424) (lf 1007699) (lf 1007699))) (node (node (lf 103914386186389) (lf 3424627) (lf 8781650087062056714310) (lf 103914386186389)) (node (lf 95509714816837451367415836) (lf 9297870667660967264284) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825498701911) (lf 9150612004428334268512) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615707) (lf 8560172032700990390284) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1089541) (lf 70926889590897) (lf 96766955651092) (lf 1089541)) (node (lf 22542605918217) (lf 963877533915988008) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940559313576148996) (lf 9298167905236374257692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608643271) (lf 9932529684) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9961593105863866925062) (lf 3211553) (lf 129752707727386) (lf 9961593105863866925062)) (node (lf 16040452263) (lf 1144021520621748288) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 8264952087519248678956) (lf 7449862223) (lf 7449862223)) (node (lf 68727060930661) (lf 1153029268759904324) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1677893641) (lf 3490133) (lf 1062971569662165086) (lf 1677893641)) (node (lf 4362543129) (lf 8486213926217247342616) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 1144016568390123578) (lf 1794139) (lf 1794139)) (node (lf 1728691) (lf 122054918258696) (lf 1728691) (lf 1728691))) (node (node (lf 4228112411) (lf 3416479) (lf 140753327095916) (lf 4228112411)) (node (lf 139101174472877) (lf 6641602571436743295004) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699612319) (lf 9372081032898448162936) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889607261) (lf 792714907807285262) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 882786900221427845) (lf 141304224751841) (lf 103364025614356) (lf 882786900221427845)) (node (lf 1044931881915957384) (lf 1035935128222482476) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 98531217785703672605851654) (lf 774706004842872862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 1062947928685772826) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96766553849992) (lf 3391797) (lf 12616957988) (lf 96766553849992)) (node (lf 434227) (lf 1135023667417153620) (lf 434227) (lf 434227)) (node (lf 1843401) (lf 900814490990870572) (lf 1843401) (lf 1843401)) (node (lf 1957999) (lf 15838666860) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957988797898440714) (lf 3277151) (lf 130854501072956) (lf 85232590957988797898440714)) (node (lf 11585104751533025091634) (lf 7822284261949826400280) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846119067) (lf 9298167925027583557696) (lf 16846119067) (lf 16846119067)) (node (lf 16712114357) (lf 8559955859918876213260) (lf 16712114357) (lf 16712114357))) (node (node (lf 2080612377) (lf 954870333587488792) (lf 2080612377) (lf 2080612377)) (node (lf 4228341807) (lf 8412499009715336232988) (lf 4228341807) (lf 4228341807)) (node (lf 17248821471) (lf 16577003528) (lf 17248821471) (lf 17248821471)) (node (lf 139105067180253) (lf 882783596853886990) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 130851816718356) (lf 13356032135)) (node (lf 128655344124076) (lf 1144021519413788718) (lf 128655344124076) (lf 128655344124076)) (node (lf 1477237857281687620) (lf 9371720700947792756776) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 66527500509225) (lf 107764153450564) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83417800140907063963435012) (lf 3195197) (lf 17180917796) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 125357412712548) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672045637) (lf 9298185928430976794668) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144045712696983758) (lf 76974940848136) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 15944730714125) (lf 3178861) (lf 140750642741316) (lf 15944730714125)) (node (lf 33539064504365) (lf 1035911484695953432) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218715) (lf 1026930673720262728) (lf 139103322218715) (lf 139103322218715)) (node (lf 2039929) (lf 1152998479011020812) (lf 2039929) (lf 2039929))) (node (node (lf 1368227) (lf 954870333855924252) (lf 1368227) (lf 1368227)) (node (lf 9371810785588751483038) (lf 7822257242551085383708) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930162520101) (lf 12013633548) (lf 59930162520101) (lf 59930162520101)) (node (lf 9445872513899808129212) (lf 8117414147233648443406) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9408965512754617893054) (lf 8707908115977032499214) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 1035935127282958366) (lf 6912598055) (lf 6912598055)) (node (lf 1597507) (lf 8265096193911231774748) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 999897533097164814) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 221195) (lf 3195157) (lf 103364428267546) (lf 221195)) (node (lf 61026049777679) (lf 1116999922454822970) (lf 61026049777679) (lf 61026049777679)) (node (lf 12175328519692063621130) (lf 1035920280788975656) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7449960547) (lf 1112510066856788028) (lf 7449960547) (lf 7449960547))) (node (node (lf 5838725143) (lf 3375433) (lf 1071965574777389126) (lf 5838725143)) (node (lf 1564823) (lf 7084252369413516525592) (lf 1564823) (lf 1564823)) (node (lf 1761367) (lf 9371810779537410097204) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 990888684172312584) (lf 2007267) (lf 2007267))) (node (node (lf 121508719730843) (lf 3252619) (lf 127558113624156) (lf 121508719730843)) (node (lf 106115557187741) (lf 6641584557038233780252) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664186958) (lf 1144037459111051360) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114833147) (lf 122055186694156) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630585349) (lf 70926889525313) (lf 9932406804) (lf 4630585349)) (node (lf 57728185999397) (lf 107213658914856) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907571875973) (lf 9298185919634883772444) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 990890334245060628) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11745222791) (lf 3227941) (lf 8707854079378573721626) (lf 11745222791)) (node (lf 131404458745999) (lf 1026930679290298440) (lf 131404458745999) (lf 131404458745999)) (node (lf 1827023) (lf 7822257251347178405932) (lf 1827023) (lf 1827023)) (node (lf 13429788193594314408036) (lf 16577511494) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 84122774184073) (lf 3473751) (lf 1071986465498316908) (lf 84122774184073)) (node (lf 8120639513) (lf 7084306412609045069848) (lf 8120639513) (lf 8120639513)) (node (lf 6241869851) (lf 9150485886046581620800) (lf 6241869851) (lf 6241869851)) (node (lf 8121131109) (lf 140746616209416) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375596047) (lf 3383707) (lf 6375596047) (lf 6375596047)) (node (lf 139100905906333) (lf 7822194192156302082076) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161194654) (lf 693629112828510216) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889361469) (lf 8117234003248553295886) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 2617319431) (lf 1157564759124410592) (lf 107762072190996) (lf 2617319431)) (node (lf 11745468579) (lf 1135014320024813612) (lf 11745468579) (lf 11745468579)) (node (lf 118210990497927) (lf 8265006123018195828766) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500755017) (lf 135802302988324) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 82814444134824463330082835) (lf 3522869) (lf 891820483057057828) (lf 82814444134824463330082835)) (node (lf 1482931) (lf 1035945575126450262) (lf 1482931) (lf 1482931)) (node (lf 6107603027) (lf 9150539918246993887276) (lf 6107603027) (lf 6107603027)) (node (lf 62129856897071) (lf 16577839214) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 120409073885339) (lf 3490145) (lf 8560289152679581302844) (lf 120409073885339)) (node (lf 105016045559963) (lf 9371810764144247308312) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057755) (lf 1116998268758130752) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547861) (lf 6936669403027247153164) (lf 16443547861) (lf 16443547861))) (node (node (lf 6509813785) (lf 107212585173016) (lf 6509813785) (lf 6509813785)) (node (lf 8523341871) (lf 9297942725255005323292) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 999897532694511624) (lf 6913040483) (lf 6913040483)) (node (lf 141304224719069) (lf 999877188910350350) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9740061028098481635332) (lf 3326217) (lf 8707863083279293595668) (lf 9740061028098481635332)) (node (lf 33538124849165) (lf 954870335466537012) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147973) (lf 8412580081105698816040) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608659625) (lf 1441843) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83418980840616371656237060) (lf 3375425) (lf 1071978764487606308) (lf 83418980840616371656237060)) (node (lf 1098981675520925874) (lf 126456924340326) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12544308438262509879316) (lf 1144008871808729132) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1144045712428351662) (lf 666607514057605128) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 51129237069837) (lf 3309933) (lf 8707908145663846449220) (lf 51129237069837)) (node (lf 68723570860077) (lf 9298275989428408090648) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766813) (lf 1117002666804641864) (lf 139103053766813) (lf 139103053766813)) (node (lf 13872496543863466164280) (lf 999895883695505420) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29139809902627) (lf 1035935127148740636) (lf 29139809902627) (lf 29139809902627)) (node (lf 4362575929) (lf 9150422815860589019164) (lf 4362575929) (lf 4362575929)) (node (lf 59930430971941) (lf 1112510063635562508) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023726687) (lf 107761669537806) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1597573) (lf 70927023841377) (lf 6936669407425293664276) (lf 1597573)) (node (lf 15503532199) (lf 1144021518340046878) (lf 15503532199) (lf 15503532199)) (node (lf 811075) (lf 9298113862040845713436) (lf 811075) (lf 811075)) (node (lf 1099008066820260036) (lf 98416223092756) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1206988891270258698) (lf 3375385) (lf 107762474844186) (lf 1206988891270258698)) (node (lf 11142328850567594819598) (lf 954870336271843392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794243) (lf 1144006672785473576) (lf 1794243) (lf 1794243)) (node (lf 16846266603) (lf 13154803780) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3162443) (lf 15839133804) (lf 10671546515)) (node (lf 2023575) (lf 702645112269930520) (lf 2023575) (lf 2023575)) (node (lf 12618104419007622332438) (lf 1135006070466281524) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 8560136001704948105224) (lf 2023651) (lf 2023651))) (node (node (lf 121508719730829) (lf 3449251) (lf 127558247841886) (lf 121508719730829)) (node (lf 139100906021045) (lf 8264898035527627112476) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025195735) (lf 1035953266137808996) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816747) (lf 140746884644876) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483200005) (lf 70926620958785) (lf 882802293920530452) (lf 2483200005)) (node (lf 10920940896786378440712) (lf 878297596391964716) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1026930679425286276) (lf 1116978477548830748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 882803943590625306) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879440525) (lf 3408169) (lf 108863462883364) (lf 11879440525)) (node (lf 11879702697) (lf 1135017070347386952) (lf 11879702697) (lf 11879702697)) (node (lf 16040714439) (lf 9150422824656682041388) (lf 16040714439) (lf 16040714439)) (node (lf 13429788193594314358828) (lf 14764925020) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 101165338640532) (lf 3178845) (lf 8707746011679214305340) (lf 101165338640532)) (node (lf 16711622837) (lf 8486258962213521129496) (lf 16711622837) (lf 16711622837)) (node (lf 14967087323) (lf 8412670166292385923136) (lf 14967087323) (lf 14967087323)) (node (lf 8389566549) (lf 78074720927756) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365592731) (lf 3506559) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401632412) (lf 774704905331245084) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843297) (lf 846775145363636232) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419772) (lf 792718206342217742) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9597689991) (lf 1157563659344150720) (lf 9445615752638705991700) (lf 9597689991)) (node (lf 15772000419) (lf 900827139535339566) (lf 15772000419) (lf 15772000419)) (node (lf 8486430125394151096454) (lf 9298194927933650157598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 417828) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403111059) (lf 3473719) (lf 1062957271447273508) (lf 10403111059)) (node (lf 1482805) (lf 1026943873429831776) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 9150548925446248644652) (lf 14698586323) (lf 14698586323)) (node (lf 61030076833839) (lf 1062970470351863900) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 981886983952629915) (lf 3391845) (lf 108864805060676) (lf 981886983952629915)) (node (lf 12819325083) (lf 9371909843336049639448) (lf 12819325083) (lf 12819325083)) (node (lf 68725987057693) (lf 9372062987713613070400) (lf 68725987057693) (lf 68725987057693)) (node (lf 991351) (lf 8191048000041778364428) (lf 991351) (lf 991351))) (node (node (lf 6510092317) (lf 878288799225069596) (lf 6510092317) (lf 6510092317)) (node (lf 12953575583) (lf 7379508363183486566428) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 806222408020246540) (lf 15504023779) (lf 15504023779)) (node (lf 141304224522429) (lf 882802293517877262) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9740205152083657170948) (lf 3260685) (lf 891797393312612378) (lf 9740205152083657170948)) (node (lf 1351139265865949220) (lf 107214464221236) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 128106595147913) (lf 8412616109902717845544) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 120958090969139) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 99516071190661) (lf 3522881) (lf 12617908284) (lf 99516071190661)) (node (lf 516153) (lf 136352529055856) (lf 516153) (lf 516153)) (node (lf 121510330785941) (lf 8265006131814288850990) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084202601) (lf 8117233999950018412552) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 4093878285) (lf 3309935) (lf 9445804930211334963268) (lf 4093878285)) (node (lf 68723839311925) (lf 6420178592157042720796) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053717661) (lf 9372062992111659581512) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284712) (lf 1153018271026380812) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 55528357437477) (lf 1116999920441557020) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744829) (lf 7822284264148849655836) (lf 141300197744829) (lf 141300197744829)) (node (lf 59930162274341) (lf 1071955127001006092) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358985967) (lf 108861181181966) (lf 141304358985967) (lf 141304358985967)))))) (node (node (node (node (node (lf 548869) (lf 140204578824415) (lf 120955809267726) (lf 548869)) (node (lf 88255274378863047984037892) (lf 878300893987373086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197695665) (lf 7822320292945868685340) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132963) (lf 1112497969141694478) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 11342651529) (lf 3244303) (lf 882802294323183642) (lf 11342651529)) (node (lf 15906349229) (lf 900827140340645946) (lf 15906349229) (lf 15906349229)) (node (lf 1044945627757707400) (lf 9298113868637915480104) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129425576) (lf 135805659381870) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7822230220957885309074) (lf 3260741) (lf 1044942877501489220) (lf 7822230220957885309074)) (node (lf 1515687) (lf 1144052852273938443) (lf 1515687) (lf 1515687)) (node (lf 134704470204565) (lf 9150422829054728552500) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657395039200706664) (lf 8117261021547782684680) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 51131384569877) (lf 3482023) (lf 130855172161606) (lf 51131384569877)) (node (lf 68723570810925) (lf 8412426952121298173980) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232471708) (lf 9298185950421209350228) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056315) (lf 8707709956493916209164) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 70927023743073) (lf 8559982885914686996500) (lf 1597587)) (node (lf 15503515783) (lf 878307491728326696) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 8486511165991677591580) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1112492471986126868) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1171471) (lf 3293467) (lf 120956614574106) (lf 1171471)) (node (lf 131403519221927) (lf 107215269527616) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989319) (lf 9150368781461153497132) (lf 6375989319) (lf 6375989319)) (node (lf 1925347) (lf 1112516664463523908) (lf 1925347) (lf 1925347))) (node (node (lf 7895918115861830975622) (lf 3342675) (lf 1062970470150537308) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 7084261376612771282968) (lf 3825639449) (lf 3825639449)) (node (lf 1108003719927611542) (lf 9298023806540972556346) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056371) (lf 8781541966586139164680) (lf 2056371) (lf 2056371))) (node (node (lf 990895282651824268) (lf 3219847) (lf 130857453863016) (lf 990895282651824268)) (node (lf 106115557138589) (lf 9297915703657241051164) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862815) (lf 1135043453861691504) (lf 140202833862815) (lf 140202833862815)) (node (lf 9372081034554964132026) (lf 9445795892225754628108) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 10000375941) (lf 141304358969569) (lf 1062946279015677972) (lf 10000375941)) (node (lf 128105521160329) (lf 954870334929666092) (lf 128105521160329) (lf 128105521160329)) (node (lf 47833655336967) (lf 9372080982320913285148) (lf 47833655336967) (lf 47833655336967)) (node (lf 62129454243941) (lf 16577151002) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155209) (lf 3440943) (lf 130853695766564) (lf 1155209)) (node (lf 12953460905) (lf 1035944475614822484) (lf 12953460905) (lf 12953460905)) (node (lf 15101190345) (lf 9150449846254446313516) (lf 15101190345) (lf 15101190345)) (node (lf 138554371817644) (lf 15570722920) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 85231410240267290920763402) (lf 3342685) (lf 122058407919676) (lf 85231410240267290920763402)) (node (lf 16711622825) (lf 8264925054926368129048) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 8486511185782886891584) (lf 16846151899) (lf 16846151899)) (node (lf 16980582645) (lf 7305577262904345001996) (lf 16980582645) (lf 16980582645))) (node (node (lf 999903581552459926) (lf 878304192119652376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 7822203199355556839452) (lf 4362592303) (lf 4362592303)) (node (lf 1585337444088922204) (lf 9127223304) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224768237) (lf 8707556835206096961550) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11208351879) (lf 3326211) (lf 122055723565076) (lf 11208351879)) (node (lf 15772115107) (lf 107214061568046) (lf 15772115107) (lf 15772115107)) (node (lf 40136939708425) (lf 8264916056523206393896) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 135804450734116) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46731190542357) (lf 3440955) (lf 15570108452) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 1144037459110920203) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 9371954890327439704108) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 1112519965414375528) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1946378253) (lf 3457383) (lf 127556503011396) (lf 1946378253)) (node (lf 35738222026797) (lf 8486529178191163850776) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492372788973043740) (lf 9298167929425630068808) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2089207) (lf 9395535884) (lf 2089207) (lf 2089207))) (node (node (lf 1297089473536032792) (lf 878304192388087836) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12819226783) (lf 9150395794262824747036) (lf 12819226783) (lf 12819226783)) (node (lf 8634112179769926238370) (lf 1112496869495832588) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513900345131228) (lf 1071953477867782158) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 286739) (lf 9445881521099734106302) (lf 130851414065166) (lf 286739)) (node (lf 2751782947) (lf 963877533244899358) (lf 2751782947) (lf 2751782947)) (node (lf 1153027620231151792) (lf 9150485866255372320796) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 130307766132933) (lf 16577052686) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7379454317793297612932) (lf 3391763) (lf 1062946279418331162) (lf 7379454317793297612932)) (node (lf 130304812884109) (lf 1026927929907249210) (lf 130304812884109) (lf 130304812884109)) (node (lf 745539) (lf 8486529186987256873000) (lf 745539) (lf 745539)) (node (lf 1117020815994978472) (lf 12616958003) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2080579607) (lf 3211591) (lf 990900781484572742) (lf 2080579607)) (node (lf 1466535) (lf 6346382606463792283672) (lf 1466535) (lf 1466535)) (node (lf 1098995421161226388) (lf 8265006135112823734324) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 111830139851395718072385586) (lf 990866690986508296) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506572230805) (lf 3473779) (lf 8781695123058330501190) (lf 121506572230805)) (node (lf 95509714830349899516968988) (lf 9371657643955939688476) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690001951) (lf 9298185957018279116896) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615675) (lf 8707745985290935238668) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 872488965) (lf 70926889590881) (lf 846758097832935444) (lf 872488965)) (node (lf 57727112241189) (lf 1008913530189774888) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940565910645915652) (lf 9371954881531346681884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777095) (lf 12013699092) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9961593105864873598986) (lf 3277089) (lf 130852219371546) (lf 9961593105864873598986)) (node (lf 12819226767) (lf 954873085252239432) (lf 12819226767) (lf 12819226767)) (node (lf 6375989263) (lf 9150395803058917769260) (lf 6375989263) (lf 6375989263)) (node (lf 62129722662957) (lf 1153057307447263300) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 3825410069) (lf 3539285) (lf 1071978768916922462) (lf 3825410069)) (node (lf 8120705081) (lf 711652311524687896) (lf 8120705081) (lf 8120705081)) (node (lf 6376104027) (lf 8265042170506912530496) (lf 6376104027) (lf 6376104027)) (node (lf 9224480056518695862450) (lf 127552476479496) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375596059) (lf 3441021) (lf 140753461313646) (lf 6375596059)) (node (lf 139101174472861) (lf 6862963500321660567580) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699579551) (lf 2023475) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727732019293) (lf 6936642382528994508814) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1105927) (lf 141304224751809) (lf 8117414150532183326740) (lf 1105927)) (node (lf 1044936279962468488) (lf 94565516730412) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 98531217821732469624815622) (lf 9150359766565317345310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 1153019921233346586) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 3424565) (lf 990895278289027108) (lf 1204243)) (node (lf 483379) (lf 1144030866671910996) (lf 483379) (lf 483379)) (node (lf 15034073288) (lf 9150485875051465343020) (lf 15034073288) (lf 15034073288)) (node (lf 62129856929895) (lf 16577822828) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85232590957989897410068490) (lf 3318163) (lf 140750105870396) (lf 85232590957989897410068490)) (node (lf 94905178124558541550665754) (lf 8265006119719660945432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 9371954901322555981888) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549861) (lf 8707529812508821061644) (lf 16980549861) (lf 16980549861))) (node (node (lf 4362330141) (lf 1008913529116033048) (lf 4362330141) (lf 4362330141)) (node (lf 4228341791) (lf 8486285986010308657180) (lf 4228341791) (lf 4228341791)) (node (lf 17248821469) (lf 990866690986631176) (lf 17248821469) (lf 17248821469)) (node (lf 139105067180221) (lf 891790796242845710) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7305658333200028598407) (lf 3211529) (lf 140747421515796) (lf 7305658333200028598407)) (node (lf 128655344107682) (lf 878304193998700596) (lf 128655344107682) (lf 128655344107682)) (node (lf 1477237857281687560) (lf 7379562412976084877352) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 108807456308923179341512744) (lf 107763951657028) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83418980732527781374738436) (lf 3277117) (lf 1062970465587003428) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 1117018065000661092) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995510293) (lf 9150620983040286703660) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144045712696983726) (lf 9445363544462503018504) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 33537051025429) (lf 3195245) (lf 8560280149878373056580) (lf 33537051025429)) (node (lf 33539064504349) (lf 1116976278525575192) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890977949) (lf 9150611991234194735176) (lf 123709890977949) (lf 123709890977949)) (node (lf 13872528070710259515496) (lf 846773496364630028) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15235080355) (lf 963877533110681628) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 8412553052910864777244) (lf 1581121) (lf 1581121)) (node (lf 55531981545509) (lf 9396215820) (lf 55531981545509) (lf 55531981545509)) (node (lf 9335178535360133824700) (lf 8560136005003482988558) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1106053) (lf 2105473) (lf 9445795893325266255886) (lf 1106053)) (node (lf 11342766243) (lf 107212987826206) (lf 11342766243) (lf 11342766243)) (node (lf 565315) (lf 8412670146501176623132) (lf 565315) (lf 565315)) (node (lf 1099008067021611234) (lf 1112511163281424398) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1155085) (lf 3227925) (lf 8117414153830718210074) (lf 1155085)) (node (lf 61027123585039) (lf 1135014320964337722) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695939) (lf 9150620980841263448104) (lf 1695939) (lf 1695939)) (node (lf 8255299691) (lf 1044938475629772860) (lf 8255299691) (lf 8255299691))) (node (node (lf 10268893331) (lf 3408201) (lf 14765391964) (lf 10268893331)) (node (lf 2023615) (lf 7822122132363240767512) (lf 2023615) (lf 2023615)) (node (lf 52232641470535) (lf 1008905280094470196) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 7305757404690416893960) (lf 2007251) (lf 2007251))) (node (node (lf 103914386137229) (lf 3375481) (lf 129757136912476) (lf 103914386137229)) (node (lf 139101174472891) (lf 6862945485923151052828) (lf 139101174472891) (lf 139101174472891)) (node (lf 105784551419033653416149022) (lf 9298276029010826690656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599019) (lf 127552744914956) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 70926889394241) (lf 990873288056274964) (lf 1409392645)) (node (lf 57727112224777) (lf 1116999921246863400) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377182341) (lf 9371972895929856196636) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 84665818185754) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11745353871) (lf 3309861) (lf 8707908122574102265882) (lf 11745353871)) (node (lf 8781505959783715618958) (lf 1035937878545055816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1958095) (lf 7896044227642150830124) (lf 1958095) (lf 1958095)) (node (lf 13429734148749317144620) (lf 1112516664597741638) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 101715094446217) (lf 3490135) (lf 107764756545596) (lf 101715094446217)) (node (lf 12953526453) (lf 7379454317788934766616) (lf 12953526453) (lf 12953526453)) (node (lf 8255168603) (lf 9298059838636526469184) (lf 8255168603) (lf 8255168603)) (node (lf 8121131093) (lf 8707854069482969071624) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882915351) (lf 3408255) (lf 52228882915351) (lf 52228882915351)) (node (lf 7084401006900703232156) (lf 7895981168451274506268) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918371161129118) (lf 806229004821676040) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 68727329366109) (lf 8191020979543525720078) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4764803079) (lf 1157564759124410560) (lf 8117450179329202356244) (lf 4764803079)) (node (lf 12550791341) (lf 1144021519279570988) (lf 12550791341) (lf 12550791341)) (node (lf 127008023044231) (lf 9150449838557864919070) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500754985) (lf 107764152565796) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10134659219) (lf 3359031) (lf 13153894436) (lf 10134659219)) (node (lf 1532083) (lf 117660831318102) (lf 1532083) (lf 1532083)) (node (lf 6107619411) (lf 9298113870836938735660) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574799) (lf 17181335680) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 120409073901723) (lf 3514795) (lf 8707863105269526151228) (lf 120409073901723)) (node (lf 12685107355) (lf 900803495874592792) (lf 12685107355) (lf 12685107355)) (node (lf 68725718605909) (lf 1135012667536048192) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443547829) (lf 7231817308207136849932) (lf 16443547829) (lf 16443547829))) (node (node (lf 6510092319) (lf 1116999920173121560) (lf 6510092319) (lf 6510092319)) (node (lf 8523341855) (lf 9371729701549977747484) (lf 8523341855) (lf 8523341855)) (node (lf 7181475939) (lf 1112516660436992008) (lf 7181475939) (lf 7181475939)) (node (lf 141304224719037) (lf 1044913185855143950) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9740205143286557491204) (lf 3178765) (lf 9445732846229017837588) (lf 9740205143286557491204)) (node (lf 59927477723173) (lf 1008913530995081268) (lf 59927477723173) (lf 59927477723173)) (node (lf 110514274869385) (lf 864783494948585512) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 1466544) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516071190675) (lf 3408193) (lf 1062977062656868388) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 1117019164512288870) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 9298276000423524368428) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372022478413690945710) (lf 6936642379230459625480) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1946329101) (lf 3342701) (lf 8781695121958818873412) (lf 1946329101)) (node (lf 68723570860061) (lf 9372080980121890029592) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218709) (lf 1135017065582559304) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956283625) (lf 1044931879969292300) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 55528088969251) (lf 107212853608476) (lf 55528088969251) (lf 55528088969251)) (node (lf 8657575997) (lf 9297996768450533867548) (lf 8657575997) (lf 8657575997)) (node (lf 57731139018789) (lf 999897532962947084) (lf 57731139018789) (lf 57731139018789)) (node (lf 115457138711704186634747998) (lf 8560172033800502018062) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1204359) (lf 70927023841345) (lf 7231817312605183361044) (lf 1204359)) (node (lf 11745419427) (lf 878296496611885096) (lf 11745419427) (lf 11745419427)) (node (lf 1614019) (lf 8265105201110486532124) (lf 1614019) (lf 1614019)) (node (lf 1099008067021611204) (lf 81371846705172) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 9887652997285959254020) (lf 3162395) (lf 8117450182627737239578) (lf 9887652997285959254020)) (node (lf 11879702695) (lf 963877535526600768) (lf 11879702695) (lf 11879702695)) (node (lf 1925315) (lf 9298275998224501112872) (lf 1925315) (lf 1925315)) (node (lf 1941739) (lf 13154312260) (lf 1941739) (lf 1941739))) (node (node (lf 14429642899) (lf 3195211) (lf 15973351534) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 9150287705672744402968) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122609976631495) (lf 1144013269855240244) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 107761266884616) (lf 2023635) (lf 2023635))) (node (node (lf 846763051944411276) (lf 3473785) (lf 129757271130206) (lf 846763051944411276)) (node (lf 103916399599773) (lf 8412471988117571960860) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862875) (lf 9150621013826612281444) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816731) (lf 8560280119092047478796) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4630683653) (lf 70926084087873) (lf 891809493175287828) (lf 4630683653)) (node (lf 10920940896786378424328) (lf 878300894926897196) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8412670170696942895236) (lf 1134992876326748188) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076843046387410583718) (lf 891797393312735258) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1171597) (lf 3457321) (lf 1441828) (lf 1171597)) (node (lf 12953460911) (lf 1144024269602144328) (lf 12953460911) (lf 12953460911)) (node (lf 13893165199) (lf 9297996777246626889772) (lf 13893165199) (lf 13893165199)) (node (lf 139104127639781) (lf 16577691740) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 101165338640520) (lf 3195229) (lf 8781532987974186729532) (lf 101165338640520)) (node (lf 12953526441) (lf 756688307798474776) (lf 12953526441) (lf 12953526441)) (node (lf 14832853203) (lf 954868681635692608) (lf 14832853203) (lf 14832853203)) (node (lf 8389566517) (lf 9445372553860781031436) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218043535) (lf 139651063988235) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298010295745849426076) (lf 9150359765465805717532) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329693) (lf 1112492471180820488) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658288700) (lf 6936669404126758780942) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10134560903) (lf 3162371) (lf 108861583835156) (lf 10134560903)) (node (lf 15772115117) (lf 954870335063883822) (lf 15772115117) (lf 15772115117)) (node (lf 8486466154191170060422) (lf 1134993975838375966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 1466404) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14161240211) (lf 3506487) (lf 13288128548) (lf 14161240211)) (node (lf 33538930286629) (lf 1035951072684589152) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916691) (lf 8412724198492798189612) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324271) (lf 1112518865097424988) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 981886983818403986) (lf 3457381) (lf 8117459212916736180292) (lf 981886983818403986)) (node (lf 16845856923) (lf 8412724187497681911832) (lf 16845856923) (lf 16845856923)) (node (lf 68725718556701) (lf 9372081002112122585152) (lf 68725718556701) (lf 68725718556701)) (node (lf 1040503) (lf 8559982881516640485388) (lf 1040503) (lf 1040503))) (node (node (lf 6510092313) (lf 878294296783290396) (lf 6510092313) (lf 6510092313)) (node (lf 17114341567) (lf 7822230220953321111580) (lf 17114341567) (lf 17114341567)) (node (lf 15772459235) (lf 806229005090111500) (lf 15772459235) (lf 15772459235)) (node (lf 139104664527069) (lf 891809492772634638) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10268778631) (lf 3293453) (lf 10335059994) (lf 10268778631)) (node (lf 1351139265865949196) (lf 1116999922052169780) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 15638012101) (lf 8486403086197690269736) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899561) (lf 122057602613299) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136316053) (lf 3547567) (lf 1062952877964492860) (lf 117110136316053)) (node (lf 516135) (lf 138551552344176) (lf 516135) (lf 516135)) (node (lf 117112149942421) (lf 1008901981559586862) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084186217) (lf 8559955857719852957704) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6241361933) (lf 3342703) (lf 120959567364166) (lf 6241361933)) (node (lf 35738221912093) (lf 7084261378811794538524) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232520916) (lf 9372081006510169096264) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445854497302812360888) (lf 7231970430594467725324) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 55528894308389) (lf 1135014318951071772) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744817) (lf 8265006121918684200988) (lf 141300197744817) (lf 141300197744817)) (node (lf 64328208785445) (lf 1153019920293822476) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304358985951) (lf 8191246159524894654478) (lf 141304358985951) (lf 141304358985951)))))))
set_option maxRecDepth 524288 in
private def p39519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x109435384a2a66f1aa4353872ea66b0784999c89f134a22aa998c02104d14cbe1599304a65b4cac25152a58ed64a92995c6a30d421cba994c271004202ea993c33708114c9606880eca5ff14f497f92830b6d4c8e2a386a309454c8601384a2a63f04a4082415d8a92057298ec1f104e14c6e40086f2a6331d1c3f75317884a1cba476c9a711d94c561a08408a55f16fc2b2440b867e102a246c48d09124aba989c01902bd4c4620f848125a54c3e2a4816091df25ec477488191e62202986c7fd0de54c2e4bd88aea6131a94983c29104d924fe4d3893ea60b1a943795303a43a1592980c6a509454bfe29e88010b9616da97ec0d90fe14bee1a592f98d4a09c297bc0d925eb15240ad52f3805e026a978c76b0ece16c2977c1c107d202ea976c30f0e5618f2975c02f00f14ba61ab815ca5cf04141d38108a5cb059c96880d1255122964bd88a48f971f2c3eb872ea5c717d486b52e1a5b6026a96fc7bb04f6062435c91df01394b7616d82d900554b6e8ef86b8a5b3100c18f52d78c5e11d422e52a380764a8a96ac247026e023a969c04b0a0610ea968c091006e05dc04c52cf842646ca966c037013e4b2e8ef86b692eb253c4ba45b9868a04fa2dac5b9093216d2964c49b094216ca963c11f0a4949a63b383e524d120463b38810a58b0d1c12852c38f121d7c40d86d90ff1220e44189a510d924964928494a5830f7c20552358eca48d2945c87b00f221c64ca88708f0b1d943c249b3a51626ca4b7c9a712dd47fe3b291fea4d749ac17452bf869247fa95ec58d223142360bf908c869f0b3c0a2834ea5770b3c1a752b986120c140e152b7936a26ca95ac765068e1dfa959c53903720522958c31508214abe0688148a55b4a8404d52ab910a240e4d38902a5530524953d1e310ed4a8e9518098a46b1a0c91a52a589b6149a951c42b25432204479890aa53f24444ca888691fb23f447f89b0919f2674467529d81d20ba2471c9b511c54a6e0ba901ea533087431f52978c0e1cba94ac1c905d14a4e3b2867f0efd499e3b29266a5230f7420851f187d21bc2498c75d0e6e476c3ba928b1261235611d830123e222ea434c86911a90ba616682e8a51f1d9c3ca880c925326b4494528d85aa0ea419b875305ed4a2e4da8996a5030ccc3ae9280917f261c45f528991f2266e4ce899aa50f0de493d52858e9e1faa17dc2d505f54a0e3ca87e8a50308f43ba927f917e261c4cf527d85aa0cdc17b501d82ce407293dc3330eba0b3439c81f90eea0b9c0e4c8cd133107160e28315039149e60f1927790f2269c45652758e461f9a939c86911f949c61ef841092cf42cc0b38f9e926b24d44c38966a4df1d943a4926d060e1dfa4c4c7650e9a0cf43bf486b90d62624387489da4b62272936c5dd0c7d49ae47b88cd935a2332934c7a1102108c619282cd046e08c48f982ea91af21ac46b830092c326d44b051f7a3ee476a933c7470efd26164c38984a4cb1e5439752638eae0be2930c2d70ece1e8439742f585aa0bd217cc2d505f1441688487b12209497e1e6878f069b0b3c1a6525d92c226d445d525b936a24c292cc795101d22664bd88988fe3150c0ad42f385aa0bca3f6c7f10e261fb292bc76b0236136c29252558eca1d2491952538e46185a927c765249d49463a887eea45b0c048f888f48c3f1d9491646198ed208842f2863c88271c4c392850c8283186438a861e82770504184813a881f104c182840ea49f0d1c3a58782a49b353c6ca883b1b31492e6aa8da7103e36a2924c0d902b5491e3aa861492d7212c1ef8810880f0d1412843ff880e0ffc18f486590ca25aa922c971120b2654482524386861e12920c04908790a7614e8301118e267446d445d8842117291fc765246b0d1c3c24513a46a0c54409450b8a161c5c289523d8e261c9428448c9930e232291dc3452473046c09f52379002173437984a10b6148d63b385250e4a2032129c21d0c810936126830704a548ce1a38782a46303fc287522f86921e12916c3490f0548ae11285dd0c7948a63a4877ca40311a49005227854a1bc2912c4170be600d42164863813621ec43189050859488e2f986b6a4430cdc206521f90fa48764bd8942a437105c2fe842ca433105c2fe80410859485e3a7872ea42b00cc11b8078a4271a7c25152118d32128a907c1f10e5d48360208417085a082448488b7929e22da905c5450e5d482634c86c4a40f152425152058f761aea04dc0910135480e2f486c4a403015c03c51ff8e8e1e02056c093015947f62ab86baa3f70d1c12451f9868210428fbc70f126647d64d6898a921b269448651f38602232c8f8c9b511ad47be2339188a3db04b40f151eb8052006c21e51e980b602b28ecc3eb0f2a47628f3c87723cb269444151e3934a227a8f0c8a1134e22128efc975129e21fa8eec87b116b265445a495592ae25528edc4d30a3547663b385a7108620428ebc4c10de947563b4821d063d474e1f287a106c1474626280baa39f0d0409f51cd8ece1ba48e5c2250c85472636a82150531471e8e38da30cbe325a8e3c6470c9a32628e2c6470c9635d28e1c21d0c79470610e867b08a618fa8dfc6470baa18028dec0a3034d46ee16191b981460a428dbc323059a08041bc82e68487046c29242418486090418f51b586460d941fc51b38baa18a23b7c75d0edd) (ReplayFast.packedGroup 6 0x136c29248a5914a12520a6c53502994f8e2978562a7c3242c9efc88101314f7643b8098a7b317dc23293d8a7b717dc235842ca7b310b43118901121a11329ebc3e126c54f560aa854b0a9a483c13753d38c261b243a88440a7a3243c43c8098a79f1d443f553cd921a21b29e5c60f0d894f26023810aa78f20042d853c581a205c40a453c38f4a0d82090c11d024200aa9e0d1e501554efe452888901554ef60688148a7771d5430e53b98e5218729dbc62f08b1481e2609206a76b4d8c98e53b3852602b29d8c7550c2d4ebe19d82f4a75b24f42b153ab913625da9d4c4a10dd94e9e32e865f00f14e962978924a74714d40a553a189fe1cba9cfc185006e027a9cec04b08814e6e2498564a72313bc217534f801e081a997d1e30a6a052400888daa653188c226531b805e0262986c04b0a06110297fc539134d4bde02880aaa5cb12f422d52d780a202b296ac8fd0f7d4b3e25f806901754b3629688dca56706e44c692a9801202aa951c62f08b948de03488fea463014443b91e50159476e49684f2a38b131499448d5805e23528dac2d7269d46ce26092fe936b024495149ad812a4b924d5c0912599218e01d8862934f00dc95449a5882e4bda4cec4c1246d265620b939093271a8c986499180864b524c7c4c12635263604a92b293171d8496749878eb248c2289c7670a25257e3b091b28c531d84314442b882e10aa217c417085d10b620b842c86a30b3c1a8451b8ec6146a4aec76323b51dce3ae87728ee31d743b847758eba1dd228ec7630a391fee3af87fa8fef1d7c3fb47f98ebe1fe2228c41908a1053e04a814e828f02540a3414d812a05320a5c0950295113e20c844e889b106422649598c9247120a4c095029102be04980ae85cf0b3417342eb859a0baa054c093015102c604980b08157024c055444b8832112a4abc3c5236902660488098813b024404e409f8122027a495c4c5265d23fe25e92d681ab23fc06a48eb91fe23aa460c8ff1181247e4ce891e9123267444848f3933a24aa00ac8f3002922e647988b8915323cc454489b91e6226a446c8f3111923764d388dc9167269c459453b92ae14ea49bc957126d24b64ab892c929f261c4af48c3930e230a48dc987123525264d6898a90cf26b4433493b935a26aa493c9ad12b923964d688e4918b26d446248f1929e23c2430c99510c124464ca891091b7269446d485f934a217a491c9a512911c3e4c9870e92432644387491f931a1c3a48ec98f0e1d176e4ac85da8a7724ec29d44d9924e136224ac9230929237e490849491bb247c24a48db923a1252180c8df0601236646e83009123236c180488f91b20c0206ac89101a9219e44780d4802b219c00a486190c2005242fc85f002947a6255809323d14bb6022843ca57f1d9495f52c387aa4b0a94cc76925314b1e27192c6a4b31d9c92c5293868e4a4a937c67124dd49b63b4926c92d71d9c4b5522f8eca48ba914c7652451490e3b29242a4671d94919522b8ed248aa129c76904a54896235922488c31084230445988421162406c767101920563b38814901f1d9c40744e5884613923c1c7650f051dfe3b2877e8efb1d943be48138ece204a070c2db01c11e063b2878085ef0b5417b463f8ed218fa8e5c7692395190e3b486428c771da431d51b78e8646da8e1c769238518f63b4863c8c831da4320445f8842117a22dc42108b5179e21285e68873107c21c4441883e110221fc41f087d10f620f843ca3831dac8e042438ed6090a291c76b0a4514ae3b5852a8a4b1dac29245298ed614a2390c72125d94b4e20f92d2a4ab19fc92a5241883e49024bdc4e70b0125364bd894ca55302440b680d12552027a12dc02504b6057a9ccc90310dd4e5e25e84a2a6f715049bd497d929e25f29cac6090c221cba372c7f50dc94e4e0fa80eca72300ec13c85fd10c54e3e3cd826ea71b017c030831e91ab4bac03b833111a9231e18088db133a231c14c525da4ba08ea9c5d2450d6d21d64798874a7131d3c3f453878d4a0a9413553858f7615929c1c05725d547d6180870f23ea23629c0c74f0fdd4dfe19b834102054df626e854ea6f714fc3975319a6561bb2470c30111fe2382457c8592632216a450c9a7114121ce43988aea6f30cfc204531d8d4e4c7284bc68f0d1a1774321443b883e10ea7aad0971eaa05ac7c1509782ce05fc84b537790de21e64d38878a6eb108c2515141a2721ec48a051d385ae474a9b9caa1155a208c5544943928625ec48353718a7a16029b7c79f1021327e64f8c8b1046328a9b6c2af063d4d3e2c185810f361d449a7535f87ba4d7c0e5436185ae0f8c1b0536b88120c240e34f5b82fa05a40c08f5aa6d30acc8e853678f6a465a9b2c5c50ac94d8e16b8360a6c30acc352826aa6bf0c2420445278ed6149a9aec72f26561094251489f913e03bc4d28892a6b71aa43974965933a25929acc6a504d94d5e26d872e9317262c3875355808e062c9a9c0d902154d4605d801f02c14ca615986a526514d3e27e934da6721cba439c97b10e54bde01d85f310c534ce2668d32912b06ec97b407d934e225203dc07d000201ea9a5c47f099d4d2618a8408a68f118c26753458a0213ec99553438232473a9a0c87d2616079a99fc33f049524664ce8918a67b03cc44bc995112d254e4cd8952a677227c4d28900a673)) (q (ReplayFast.packedGroup 6 0x26aacbc4b7099d4f0602893c110ed56560d485b2ab274aa40a45591830a55ccac7d21f0ac5563611d8299118a22eaac5c05b089952c60b294b082af12840ab8270ab130d741af880eab0f00eca9055858fea16624bfc88112fd4b6e96d809eab07016c22555818f76159a9e2c535278955fe144957d8d3e09baabdc9430acd55e64548946a5d700bc02892d701564bac03b83d3021e084446a5577826e0bb40815575804a09baab9c037030a0262ab8c057089555be0ba956d80760262a59c12d02ca0344077889323ca478ca59556b81b255a61ab815eaacf204c40683052acb1c4c3c052338d0648caab1c7350edd5586039866d250125ae2d0896b0e4a090a10fc02b25ba087c18f555f8f2e1e64251555d816e072aaadc47d00c64a8aaacc85b10b21d1c9195509807217d4a8455578f2a210c3f355558e721dd2aa9c791257555461ec9362aa9f1cf42af87beaa9b1e243fc554b8e7a0cb41be929caa931c4c38b85a10a4a0c54408471f8e221c7c287436182a20d82aa3c6990d8d53d63ca8810a55f14bc957525d812606e429c94f50155486e43d8879120a486c92e842caa8b14f426084a2aa8700e4a6fc2790135475e000809892271064a6f48659002475a337c66f10ca244aaa0c3eb102954fe348953d8f521b1aa9dc4e5286d54e624d92c90b620fac407525d80ae21bc487807700f21134198925caa6f1a64361553583fe0b9c11d9533917e2342a63d4c7249154ae11d952b0c0154c625086c4aa5f150c2c0552d8fb22172a95c927117954a62508580aa4f1dc494483f88b97172c9e35525808e066405254578062515a9d0c5072741548e017952182fe0262a8fc54302bd4f1e26093c68ac34f044364495892a48742b0551d8eca1a1aa8dc86110f554663079208aa2f128436155158d3a1a6ca89c50109f61cba4bbc1ab015522e645c8976a9bf4ca434994deaa2324cc28d486790ce223aa87c057280b00bca02550d898616caa85c02f2a131adc8ef809aaa0f14d446e5505a8821cbaa81c3e70395540621085e10bba00ac22f845d09764b1aa7fc4af036a02baa7ec4bb08b953ee8f294e0a9f315240e554f792024c7aa7ac88d124953ce01a84ab08ce4bdc955842ca9e31d5c17a54278d4a509aa77c42d1212242c45b8875040e002c03c54ed8f364d8aa75c87500f153a62ee872ea96b151ca5a54e78a8e1514a5d54e5808217f421754e180b65382a71c4b10155538625580aaa9bf244446f531f806a10ac03b84e7263d523621784e7291951162419444a9bb165c28a845aa9b713bc9f9894327c553663d885c50ad1535e1948770a9ab248c49e54cf920e242c44c8875299e03baa69c7f5164553462c185810ea21e5c39754cf801201daa66c0d1290d532e3d083e5101d4e66028803f28ae4e649f954c98396531e1f1815ea7e700fc9f954c592761ef2916d22d07f1530e26d850c90e721cc0f154c1836a1704a3b54bf8a9a52f62a594bb8c16184c39754b980ae00c42349329279a515aa5bd3e328d622344a354b58d52128aa59c05128dd52c6018805128ae21bc43688a123ca51baa57c1ab25ed52b60918528a95721e496854a98e9e185aa53c53d2425529625688daa9470cec17b489b9136251aa50c4291545527e0a882708a3314648fa549d89fa50da9b6c2ab26d9526e0df81c1063d52662718526a7c717049f15497831e525606c815ea92714f42bf549190de21e498d548f81b6147c272548d819e003c08582dd0411522e09481e2a9130c140e35487835e14e40a4548587de0b229c9d39310bd50160bb940528ad01960328067063d4ca62549328a90724b44905481a86e128a92ec21324ba262aa3fc4d30a3613d44948932a8fb14d40d581492666078aa3dc53503564efc0a4547991ae22ec11e539788424e5aa3bd46b28eb078ca39d30b111151c6036831ea8d712bca35546f8356123624680aaa8db0344077546b836a02aaa0ec69f283951a62329458a8cf016c25581ab02ce519605591e70131518e34986d50d6d51863ef85050b09481e34c9206a8bf08dc900545d867604faa2dc05100ed516601d85f3287b50f404c5457825a01daa2ac44d253e02aaa29c6a5240d4a8e25e92a2a8a318bc344544f85120292a26d2a12721512e44c887ca89318cc22f544783e2179aa0dc74d2835511630792eca8870a7c135544182061d64082543f813650f6950842ca8772214a1cc879013550de34e869b0e5d50d608181050eb20bd2a19c75705f505b6068816d131950c60f8861aa85f1134149942d8c421bc2a15d37b0e5e1a7425154298cc22e92a13c2b304e150962f4842ca847107c25153d989524f62a10c54d06be057aa0fc46b2821507614186c4a80312bca00541b867a1e02a0cc0db09c94e5e34c9396821b113494f91e8820f043400c8106a82f4bcc9bb92eaa82b1a7c141826aa82709cc04d5411805e08dc9ed939925d5503e305861308624dec2c2940d8d7e128aa05c54b0e5d50269bb809aa80f1b0c9bac7df0f9a4dec9ba872ea80b4ddc04c5403830a13bc4da5401837202aa9ffc69f05064f2a9fec4ef01dd4fee23293f4a7f31f4c39753f78fb21b0a9fac5f708594fce277842aa7e3221443c809ca7df13842d48524a7db1ea436153eb90ee027a9f4c3e50f42205294bc60d252d4f9e2ee863ca7cb) (q (ReplayFast.packedGroup 6 0x198c0ff823b162349fc3ba460596be2d8c5a58605169e20ec5b046058652103caf182bf058e2d0c5a38b3903f208443318b488143058c09486050142064c0c78f4f07ee079c45688792ada416c2209039005a576a050cb11025202840cf930d1f1e058c30283f703ce22b443c809d04ea4372050c0a10332110482d4b11825218140b183f703ce22b443c956d16222c7e0648f989623103c6878d4b1a9220846a791d31a420db466180a31ef118160b19053261a06640c7913d1f0e426cab6887d2616078c87f81ab018a3fc21b9c0832bb21d4c3ef87510e9e1f543f18551163e160429e854316224c34638837322ae426c2e18d0b02ce18121c2c0bf03890dce3a987510e9e1d1c3898be517c62f9c1c28bfd1a1e578caa88cad06e634125fec83b1a2d0e16389837b06de0e145fe8d3b1a8a348421493631a5e0c541828c01811204fa5fed5e32aa232e25f3cd1906f60e146a595e319c52f8e3a987470e262f8c5f38bfd1a2220fc68d4bfdabc6554465783731a0d2f9e1bd836f070a2f9caf1955119792f9e69293c303a2315a5f1c7530e2620f4411883917ce0dbc5f18d5924d2348a5f1cbe32aa20f7c6964be797ce2f8c1ef8d1e97cf3454a7a83eb03a2314a5f2c7530e8e342c5fe8be710722f925fec7510e9e1d1c5fe8c01107e20f461e4c018e8e1d3c61087130e62300460295e32aa22efc1b68bf498030ca441c82eb1802198c601840f058e2e8a5fecbfd184330cc41c8c3097fb0b7c39887170bee0804610824317f930865df95e307ee30125fec83d10721dd44cc8929184234345fe95e31769343626984f49a171d4c3a8874f0e8e1cc438b8c2b184a30545f083290486307c26984f5125e24a4434899905d617dcaaa4c71a27a45cc8518c7107ee170c0d78bff170a0f745f14b4d83f243725a4c23b2a660baa58dc2bf04d52c4682983f70a7a150c83a90290b8605a40d78bff170a0f740e383090819020eaec87530fbe1d443ea87e30af6020c5888b1b163f041c8354b1b8196103c58f90fe822f577c08b80e716352c7e0bc83f72bbd2c463a88753010657643ef874f0faa1f8c3a38b10963703946864117822e2c52588c57b16212c4e1718b129623041c5a4906b169a2c7c8a58b1306522c6c1fb82e3162a103c15f82c716222c3433182112aaa49fc11d4b4d825a3cc25a4c10720d605e40bb86059f0e032487f4117969203ac5a640838af657643a987df0ea21d3c3ea87e30e8e1ea439880830c0a045c8b44c7182fa05a47c793552145045e266811698df059cab64bfb80d212fc22d4927897a4eda08bc1170e8e1f8c3a787df2bb22fec1fb892697f71f8c3ea87310f521d1c3a787510fbe1d4caec857b010616e45f181170276038c5fd8d311a6a57546858c6f066607fc63a4bfb97f6343469e8d4118e20c940ff866518eb0bac600c8cd133255525fdc42918ea3544336868f23492f8e1a0840c97bf046c29345b9862a0c1409f41178e621ea43a387e30faa1d3c3a887df0ea657642bd856d010604ec38983450b720c5418c8119022e056c08593630036092416182bd04d12f76265845a91db12acacd4605a61a04ea041c08925da020c04381290b7a23b430289278d1e56748ac48ed924e23b40638f86924f05f40b48179018e3d3c9a98f6091db05dc0b3905326a6426a302c3f703ce22b443c88ed0c0a2e645cf8b9b174a10a4330868f22e918163028be31802578c5dd81f917bd1816af38bdd064a2f7caf18bfb180a2ff4214866d0c0a1dd4493899897bf02947b5956d21b92f765ef8bdd08524372af3c1fd03fe0e3a990d32102bd57960e482eaabc70b1420755e18956560aaefcb1517b603a45fe55dd83724bdaaedc275013d57663ef87d5235956e60cd8106a9fb1cdc3b94ff78aee1d443f34fd78b4e0fac4094ccf999e3f347eb85f31fb1333e66785f70bfa4052667cff90bea3fda654c19d01492ec629394fd0a490216030849d042e02121bfc37f070a0dcc6814bad995232ac5d68365176132ae654836906de32aa641d5b91906193c63f4ccd80a2158403c4cb3999a332c32d8cce99532ebc654837b196533268628f78996357646648cb106ca32faaecd5d919660dc465555d986d60df465455d7a2d246142338f3091f7232447d55d59a6a34c43318c6eab8b03fcae255d38076026a9e4c2d505b64f22156c2ad05620c7aae8c6090c56511a7c6c5fd0bea3e32959d1e323ca12bc95955cf81160932ae6c60726f53bae028805b1dd550f601d943cab97047c01555c98a4a1162ae3c2d903e24deaad5c7690ece1bda7b7d5ab1edd42e613d82792171431687f827521890216042802aab8b1d6417c4f699ed217f47d155c38faa1d542c355c180a202a2adfc74b0f05567e3c4954d0f7e24ec4db559dab3e5672a6bc73929ad56f64cd89829873195c61c55bb91c626a2adcc6690ca635ca64bc6510cce19ac64b55b780764ab421555b589421264ad9c7690ece1bb2ad8c05100f156be25080a5003609baad6c173013956ae13b8f62ab5301ac22e4863882e218aad3c49d0622569603792dcab4719dc3c1498da3c22632ad0c67324d9567eacf95a10cd6197464955a1ab3e32643328da0ab3f199c336866119215676ace959f1ada198c6ba559f8cbe19a46b7559d9902320c32d8c7cab37129c809559990ee) (ReplayFast.packedGroup 6 0x292b35c12d01d959a60c792fcaccf11dc976566589024bb2b31c5cf099d598642692bea0a712cc82954db82f6536ab2fc28106a60a84134565d8d3e0d4c136565b8b8259662979590acaf251c4409572a36b12d42e491b4acab1c543a486430d11594e1a48780aca312cc22d564f805209aab26c4bb0945592ea7291fd11b9538e02894e2ac9303dc01556478ada128ab22c69f0d89590e028946aac83506c347563f8a5e159298bc423262d53360b294ccac7b04b4a36c16528d958ee3a5877cac73577c436563780ea002c103532d883e13ec2b5932ca44f1a9491356358b4e2042489c469122558ce2f48438ac6311fc307843cac5f1a7c135562d895e3442b15c4b3242558a602284770875560e23395828b2f06d425785c10a5e165ab13c4af0155589602380a4a9d753ac48555c9ab525722b11c4db0a45529629794a4ac4311a4994561f8d261be435b54778a96090a37ac1b528ed1bbe37a849b0ddd5826b0481c929ad587606c81588dd71b9c37584a2ac371e3c3df4f5b8e761e3c35687bc9eab3d6c7aa54a38eb203fca515619842a1b544af56178e6a198cb0ac3330ee153f619a94fcac271aec8ef809caa4f0cac33487391076549a919c74b2465584639986690ee1583e108823aac1b1cfc174560b91fa1ef2b04c73905cd581e19b96058ea60bd2b01c84f068647fab00c0f9033d314e39c8c52a7831d1c3be47fb8f121fea98dd3c1263557fe47a92b70ff157f633b86ecabf724ec4cc54df8076537c95094e4a3bb477410455f9aa36026aafbc3e929e957d63c887faabe706d48545491805e0144a488078abe30ce493155ef8bd250f2af6c65f287957ae23c92a2abd31d34af442f7867a0bdaaf4c33d0f05577e2558d24a4fb1d64080927cabbb059c0bf90a6abb3059c0bb9022abab1f6c363559b90e201d2ac7c1ab035e4022ac4c7e50d8d55460b88f5891bf241446f552f8842108c5ef4455824a115495254dd908247fa960c34310924b02a38c0030291517e3a5861ea53f089415b4ff1a53e4ca22cbcff10b2d25464468950a8930eac207542f82fe0272a08c1ab02ce02bc4428879114202640018146a7bf0a1465453cd8a8655a29e1c7e30e5d4c8629e84b526414ba62a1819525d14ede18f936d06a609a29a9c35702b101560c6956a80a7014c02a53318b06160425187e30fa213f498b53218b9216da8f6c4af2bb9470614280a4a2e705ec8f65159868a0922439c17b10e601d2651c31904910bce19d82f28def1a9437b4b77994601cc5bb5157ab12058289ec05b265143fe24f802a80b301640d880aa8ac3158403b50f38042186422e50a38066517a84dc4a91a0d41d6259847b20a7018c22e50298bba18ea7f8c951111a02aa7c3c269004a057a7b0c161004a09a27a7c05708d248049e693289aa300240a44d4780d24a8a44ac18d1129351690f809c9a8712cc2434d418f761a4c96d4d3d875a1fb269dc1b5199934d60d992f69a630d5c1364d2f8a9a0d6c9904d0f8956343a696c479099e16844934d2580b64794486942f0159348e29a816b029134860c085c10a5e4e1268fc17d013d346e01d842a9a2b11cc21c4d118a5e248c8f285c128d606d402794dc9a1f24348f2805b2b0602ac28a95949a1711ac02894109a0f015c226497b82c625ea682c90912ea1ad267ec4db198f048c2924cc588e610ea661c17f197315949ef8946995f17342674cadab1e027a652c7510a1931ce953809898e305fc633d58f0139315e08a895c8fef1e243fb4c5386521dca610c06d28913016035947097fb1d3419e82f497cf064ca974be5810e0d1409c4be3a56621da050c1bb02c1020e3ef8be3010602843ef80c5019240347cc8b5f80a25012041c74f0ea21f7c0418b5f17c7032c7984b5f80e2118c21c8b4b899e12ccaeb4b47a4ee4b42302c0890275102e163840a89f305cc959437380921102050c7df06e6028483581991f3102863a787df014241ac9869168814313e41b987470fc61f7caec80a122961f5430280c50252058cab6887d26160fdc0f0906b201a063c0d590ac8c0b18148a54b4380ae119c03b4605812e0fdc20790c50522181202ac05511ad18166638839198913e61b987e30fbe576404180a109f21ea40b1914b234a0fdc2e1919f096a133cab6887b10e221fc4788463090a11e4a1e8f31230a4e0caf390e889f30dcc3ef95d9014215d438a864502c655b443d8905007643a42e185f727b64fec8cf943d1e62461425a84630842018c22e906b00864c048e1808e854712a422540a18fbe1f8c8a587470fc61f543a787510fbe1d4caec808306e6028439885510c0a0fdc151840f1a1e352c69d8d45064e13e41758b4b2372330a27cc7150e62234c466892d133213e468695550852350c33186491a5e31cc8e08d4685471d1c3f1874f0ea21f7c3a995d901060dcc3ea80a107ee1cc430282a32bc60b0c15c8d0f1a9635146398cfd064e2d0a151c7470fc61d3c3a887df0ea6576404183730faa15d405083f70e6218143898b4705462d7c13a903896bf03247a742a382c64c340cc818f05462d245a582bf2aa209a25a5cd0f040235125a4c02500360422151cf6b21064374ab6887d261607940d481af035643cc7ec84c3054616dc05d91d326612d1e6618cad19c6337c15f82c7064e32946338b438422)))) (q (q (ReplayFast.packedGroup 6 0x5822b5dc6e90d0d55e6b5b957927895ae64809218ad6f14d427781710ac55ad690c8f0cad671dac3b385b492f323744bc56b1908a4962b57c3c104ae0eeab56c21904955aa601a812d05c605e4b54920ca64b05a409682e32649491621692450d755aae34994a4ad53003c0765335835e4cd4a6656a78eaa1422b52c6930952236aa67c035025a4fcc277817b299d24861ef88128a7714ec49056a385261bbab50c1af0a72166291cc8610216041419d9238a907134ca418d0c8d731a4c35c569f8dd21182a4ac18b2929258e4a4896313154c7e0b1931e8def13143b3876905661bda0a7c025019e053ab4ec3dd07561022b4dc37d28255a6606e802aad2f17f485f5695833a4332b49c0031a454fd602093f481af010c09a80d702095a4618981c6ad1f06340af568d826a035c093568b83361602b3dc4bf2cf54ff60b58035025a03449fe53bd90c200aa97dc1652779053e97d814eab5f14d4ad748a7825a533445388a32c6f22dc4389636ab5f05ac2b153ad8a5e17040bd84ef27594d3e0c985430b09227e09694cd02ca034444f531392ea1aea0c8c28506ae0644ad79313014922d64b6897123c622d49a78d22ad13239444753e382f613bc9f15609812a5822ad3c5492b4d5a1e1ee8408a92f150ca4b56858b8a5a0e1fb81e4ad0301740348486a04b05dc0b3817f204940760be8177203959fe0d395a7034959f625086c6acf71da43b5806908c159e604f92a108554cee9f9933b278959de75d84ef1c5d59be1468daeacbb1da4230562b851a5622b0cc17f27c558462549570ac1314e446d56078a7206bc0a543bf85aa0b5c1df55f985b60b5c0af55f58d3e1b0aae8c54300a957163aa850eab5b1534a054085810a39d29ebc26f27ae09aa042c085018a3822ad3c0d902c1568e38987230c35562e3b58123063d560e1dc8151078155de3ed94f4aa3b1da4a8e556b8d3e50c413746e5895a1b92aaec465085955563fa8cf4aaa7188c37e87f51b4954263a7861aaa0317a43d486ca9a8309ec6a04d2d896634b2a3ec71d2a014976257925ca8df0594a37547b82d651ea9eac4a127a94cbe0b5947c9a7702549974cab895e34ea1bfc37f195552ce13c9508a7b301049ec52df81224b7aa3bc03f2cdd511e2559582a8270ca4b045403905a584268fc02f1a3d4fee01894b2a7b709ecad64c83992e320a9c8c30f2b4d4e2e1f3955ca65301049fd52fd80664f6a977c4172805176e20e85da81ab0b4c06a44d988361362963c03f27214a9e143965ca54b191cb0c52938956562a93ec3d12be9480e25a8caea0a71d2cad14e8f8d4e5742746c3292aa939f61e89552931719344c54e5ba71610b2728c4c325dd39061d3927c9c6f0ea4b034e2d809210ea6e7c6a7288d36ee19d95c49b6b046c95248618ed64b1a1aac74925250b2e24d86c6829b0a1c3f2814c810b0214143869f2b123a32042c0851d1e414c01d841701260b4c16888611c820b2c139809b06aa21dc210885f00a236d42a1962a8597390434f82cb1d1e00ec20b809305a60b446e7809b10fe21dc45b885f00a236ec901933c9b9f09d4728486190c2021616580851cf9370e21084a29163119499448619d1e414c01d841701260b4c168805b0956217c430951b10ee221c0b18183013602ac716827503524bf471b42cb85060b2a1aac03b082e024c16982d11b86396c02882752bf10b2e7478e4111620d54829869f0d8a17a41658e371cb6150c76048b1810a00ec20b809305a60b446e7805110be21dc04d82751cc50b2e01d82750596026a1aac03b082e024c16982d100b6217c43b94131d1e00ec20b809305a60b4402d885f120222c4065869f00760b4416686c50bd210b423383551b75414e16982cf02ce06acab692a7028d3ac625d8421294d3a360428eb89c83032c73a459b8b861fd42cd4e3f87b60ada6d7c69f1a371f9436442cb90fe22dc99e414d8d3e1b1a042ce8d082e024c0bf951b00b636bc0a68e410126105c0bf951b00b63ac468d80d91c7e14bc2968093082e05fca8d804f1d1a010c04284210966414c22d802b0ed243cc1108991019651dc0b082cb06ba0c7c2908e7ea8ef0b2c091831f037a39fa760c4212c5538fe049841702fe546c02d958710ee053474680851da212c446d86911c823ac421084b308f638fc25185491d811b7e36f85989a37346c7164e838b7e561271fd5871a2221da042c0851d1a38fc741955b1d613a0e0658e829c7f105c049805b1c7d3a3620b80931b8e014471fc17f2a3536be23d8eb0810b05fc0429677287902160bf956d10fe22dc0428e5d00760b4416685f706ab09d4104408582fe024c20b951b00a2371c231817f0126105ca8d805b009e19140a68d1b096e0b2c7168085026e04d46d78eb11c823a3c829845b01b2063431c831f06aa58740af81bd28ed0216021808f0196021482986391c8259e47474085808638fc74680d9031a55dcab58085049559e606c818d2aee092ab3bc5f71cb959d63ab8614a9ef21b4a7b414d82ea55bc953814cace70a94698414d85a60b3c0a6551b85a60b4401d951b2ad947c68f886ecace3177433a91c2a6a703649a94d1b80760b4c166957309de346aa26c03b289a55ca99ec2d1059a00e41044d1b830a4cf443d497b9a3625ecab649b5882e26d2b37c2d3059a13bc079566d8092) (q (ReplayFast.packedGroup 6 0x4e1c4d294911e6e2352735ce6b1c263f4c6e9d4e302c6059c0bf93cd1e0e374c6e880d928413f4ea71803b04e63b7634f941d0d8e17a421689011216479443a903305263f4c1644e139c26538a735c9a51e6226949c3803b082e02440288f3711aa546ca1e8099292217a443c81fd25d639acb8584ab21f2514487048d584e626940b1816702fe42d476e8edf2cbe235279bd5d1215a059ca1e949103fa43a2734c5c926e1235679b803b00aa5b6c43b887b23ca478c43889052b62516c216813103fa39ac73490ef210623540bf90f0adb700ecac380992d97059c85a56bfa4061faa79dcf3b2b615ad621685e92839597eb99835701b212842a5854d0a920a84b0e826f0396006ca82c1f102325412a10d42100a9538eaf7941ca8435084a71941c9e7721bc79d941cab1b06ac69155858a920152a7bc9a52295384e13981630d3e58ac7094fc582ce05fc78495d11e6d384e0b3817f1f8a384c708805501b25084a9894e38a964a5aa1cc7c70e5d4f3634f962aa5d739ac73492eb1e214e1e4d2900ca63f0144ae08079052608ac16452cd934a43a290dc4b10a7206e4ac250d387be1bca868c03b287140ee1f181ca854f0a9c81d50cb85b65b2a842c18d249141f63b487650d1941ee1499190934b032c4d2503b85520c7a7e9c39704d93c6e0bb817d1ded3c3e0ca93cc9e1747a436a9292934f06ac4d34f0182fe05dc77e4e6582fa05fc78d4e1dacc61e0434749a5818a2692692c2812e65269670e89a50076349404f887b120a5ad2692c9a502fa265478582811a4938764d296f29a4b059c0bf81771c3a3c04ae88f0e934b34940629225121621d444089010be651644d2827304f626548f28fd325a239940b38995219a5ccc83f4fd3932a00ec14992d120663f4c7d5503380a2516c0e680a89fa726547e99704a03310942f184a29f9747fc3c0874b0b09395623c84b32cc534964ca90e7018a3492710c2d52d7d349601d8d25013621dc48688630bd2265404884171c425ba402894912a3608ac72a86890c424a4c73090df11aa5b9c8754e63854a4be272ac03b08f2398486f88d52435388601d809b10ee47940b1817d02ce05fc0bb8e2105023f2c72a8e63205d38860bb817d1c42399670e902e9c4305fc0b3817d02c600ec04d887723ca38847e58e551cc741ec86780510a86525ca3591b521a1388601d809b10ee47947e996f71cca0734a714e1f896a387a692c0c5132a34948734e1f8b92386e23c84ce9a4b09ec1398995007634947e88051280a40bc70d8e1f1c3a0264b85921b20765b9c8194e1d9c4238740b1816702fe406481b835725d2150c0af802501ba037cb2f826f03961a9c2e494d09a4b09ec139899500765ba40288e6320fa434c25b96e70d4a4e1c8658025003612ac90d8d25013221b4480931ea0fb398c0288273132a00ec7329491013221dc43d921b23ca478c438946b28b604c4878907d2e660154152854921e941f684296e720f943c6a5781ab0912052cae08211079a5632732c16302ce05fc73297332ba20a948784e6580a2421425b96e70d4a4e1c83e8025003612ac69294f69cc709ec4ca86931cca398c8664e658d2601444ca803b0122105ca8d8099287a1abcb6d4e638962024420b816702fe5ce47318e6521024bac9668054ae73574483f4fd382ce05fc7dd95d11fa55b6e43f897d11aa12c4b6d573790024c161529304ae6b243443b573380aa1284698542583c649dc04c5191880a0b2279dc90328493ca68c88f3b08ca3ca28c8c46b23215cc616b82d904e1396e34985f30df2396a35cc7b30d715cbe796846723015cb62fe9244ae573cac233917eae530c4c321519188ce4642b93c6f923514e7e8d4846b1e6947be8f78f34a5434e7c95092c6ae4b4654232917eae4711ac8ca5721ae425c8c2328f22ae473cbcb90c46b08ce460ab8fc62f124e56a437691f10a4a1c94408571d895e236ab8dc7b10d715c66152828105915c5e1409386ae2b1874345571380c6117a24ad4a5092a25b42149708ae231c943f3570f873a09bab86c7b122895c2e46a80988d7b1bfc35e57098d261bec35a456180a21582b83c5fd0be6439ab82c99510c609ec7e55703804a006c08552eb90de2214975570184f609e486656ff85aa0b5c1db56fda5e63c32b7dc99521d9514623c9450a43700ec90d56f98a7a343a96dc6fb0d261ecc0c192da8d731bec35c521b8956486ab7bd2f326ee516aa1fc5e9287d5bd63b2876710b52356258805110ee21ec8f28871015602b446a8076addb12f431796ed2b52200c12056f384f23c32b78d5ad02c135060c48d40addf5bac3a7868eaddb12f431792a30d1a56a4036877b063e200e15488030ddd5bae347868d0bba187246ac10f07a60a5446a56e9932a3f42b73c4bd0c5e489ab72c5fd0d755b8e43c890312f55b862e79596adbf01a422d56dd82fe4d963d89364acf300ec2bf858309ce058cb3c56db8ebe1d8437156d98a8606542c1535b84e24c749ad54938b92524ab6bc5f728795b568e991c4ac7f1704b1f52c584324b12b69d1a52da317dc874555d807617ccaae558189de14bcac056c588ce4e0ab04c4a72c1131ce0b38c732d895b3e2f996cd88ca218ab65c2d502115b263318c30ad8f150c0b056c582ce521ab61c74f0c395b06354826aad7f0cdc18f56bd895a) (ReplayFast.packedGroup 6 0x14c47a574d8d225cc2ba5c60f08ea10f216cc2d905ae509a6efcddd0356377aba4c60f0d855d1e139957cae8b0a1cabec2d905ae55f25ffc6c10c392d3e187830d05b20b5c134826f0d4a0ada58acb1503aa07345ff4b15969e074458a557f85b20b5cabf53c98a064f22ba1c2d705b65b1a726c2d705b639349878ee2ae7b17f472f515b807a456a731c2d905ae398a6fbd7411ced0efe0cd83be9bbf06a416b82db1bba377c0da81610a9237daa7cc30d06220b5c16d815929f257e2a7dd4fb10ed3756b9e8dd4ae830b6416b82832af95cfe0968e2e877f1f941df53c983324f22935c32306ca49ac4ab573d83524c3ab84c1952e115cee1818311027d5c5609f8102ae170344a3d57098a8657e2b82c1050676042ab7cc60d28555b7e183831308194ef603484bf08424ef2a43c167290d4ef6b6f90f327795af643b9586a90f478cb5e8011290d5a3e06c835b2d1d5bde13c971aade71be496f56e984f64b82402c85d10b21dec402831e8d7309ec35c56db84f21aeab6cd3e50b095b4648d891cad971d5c39756b582f63e2a7c3c2811f0d573630695ccad531894387566f83361f941df841f03361f949698503261a503c24c8584914b14e44529606acbf139c7165051a0a221eaa86c54903765432b28c7a90ad1588602b9620a1e306bca66853921e157be43c9522abc31a7ca1155db86960582a7bc4672a1d538e2a481bb02b5515e0199456a8b70364b4749138a6a05ac9b245db83d6176a254c0570952244aa2bc2371e9d3b763d98edca1371ec4b844d31850234c2337c6230df211a411b85f50cde426aa10c8a527894f361ab81a6a7870ccc11d4899a432241c44c85fd04ee5aa27c3c543032a3e1a9c3c8e7257522e645c86b6a6e300e4aed46e38b1a1b8a98fcd3b12794bae51f81ff14954b3639287e89fdf17d47f752ab823614a2954c39302bd477638b96eaa2b70b8c1045155807200dc818515383060b8c8ee809ea1f33e442328f96a1ef109424f86c72a121b12878c8a112961662828c905085d40ce0d3815aa05f05a47c2502782fe5b2a810c119286940562d185249fdf09e434986f913553fb63ee96d88fa31f449e14fd38eca1da4388871d2e293f160bb816720413ed6140826a9e3705fc0be8fec9903320c6ba8d710cae3202780c7550a121ca430d4ef7a30a519c8564ef580a2515a76ec3f707153a66a7c815e9cd70ec40844e2383e6388c4d2803b013621ec48293f521d1389e27791969c47388c0f989a51c4e5b44a1e497b9e6e172443b890112f5389e4d2817720d5348e0d592a91a4538960be817f22a5388e7e989a503e64e1c06590e91a1617dc7e2943c8bb30e540b041f39cd607cc2ec803b1d32109c139941d0bd250f40bb817d02ce41446e1902689a3018c23d965083e7032c0f9421f843e088c18f41f39cd6176477b81f309a22d7c71144d19cd600ec74c81f31cd617642688e23a83a17a4780943c89a309cc0f98ef71cd6176401d84d10bd210b4a1e890b10ea56c41158e2302fa05fc8274e2380763b72268d41d1cd507ce0f98ef71cd617645af941d0bd250f49e68f1a83e739ac01d8e991cd617640f993cd1de907ce01d85d91cd650742f4842d121621d4a1e8ef72b62516c9e6817d04e6507434f86c70f9a0cc4028803b0bd210b448091e5121618343038085082e02447138e251c4640bc397937b262e07cc11684d12426005409584a51e0d3bde73585d900763a6477b941d0bd250f47da92ef200d3ed60bf8fb49def3fbca0e85e902ee50f277acef704ea3bd26e9c6cb2cfa374c2c14fefa79a3ebc13a8faa9cd7032c7354fd3934a3f4a7c3c3571f0d3f4e8a58f3b84ea43a2735c9a51e6217649c38051280a39aa107c1f7041d39ae4d2906a9b871a7c73548d5a71e4f5a2ecc8d5007650fca0e85d89a87350c6e184869e732ff40844f37896a1724b7c4f1d85061b1a78bc17f29c53c0e7028e070e5d3a6604d887b120a5ad274bc4a10b0917660658e96841f083c2ec952a9d2f26948d288d5270e3a5c07189a50076105c04896f725e6014443b887b2b6e21c448295b1085a0cc474c812b1e06546c2f4822b23ca014401d8417012243a47669197045a07dc274885f1e0e12ac258918528a246aa783d4af1a6a219a781c17f232d3a6601d96f72b6e4bcc43b91e5121a21ec482842d0e8201440718551025651aca3f95e1233e387c8c24e97934a3cc26dec1ed04e1235646a8dbd02fa538a732c7b50ad136f646a82752599235646a8f071b7a3fbc73280cb1e39399674b8273010a00ec0288e65287a52442f481fd24125c2c8ad4e659d3200ec0b1816702fe42648a894970a8650748da85e922aa10b4955946a9b7b032c78388d529c636f47f54dbf8c861a1a6dec27302ce00ec34f941d0d8e17a4303860d085a240448591e510ea3cdc6de8dbf1cca3c0c9bd87cd2cd24c5c0d4921329c212cc78b4f3782c6516c8198129039a0a4c98f962f1c6e009400d81029e0f2354a7b4e13895e158246ac0cb11a9374e0b195ee91ab23546e994e3084e058c0b3817f04e6384c859869f283a39ae1ab86c70fc255aa709c7e52cde58acb3e869b28c2186a6e9c8d5134a3ce480a89a51ba65244a1e81fd21ed374e4d2816702fe42dcae891b091ab39ac11588d51c26374c01d8f3a91ab26947988e6b0456))) (q (ReplayFast.packedGroup 6 0x251ebc18946a96f05eca5b583f8b9a4d2a6b4c7f50b7e35a2acac09323ca236c055852d2b2960f644696429c2706d4709583ba3ce51aaa1dc03b287651aa4bdc53d12f5043602d84ab021960e63be92290e8e1b0a9a0d52302fe4d02c1bc2a526b160d610b802ab0671cd432d8770b06352b4430852309c20582c17c79d101941462fe9050ab2313bcac8582d88e63c8aaf9c46b134948462629210ab1f563caf98fc2b05749a41f581c503964dbc08e815eb0531ce4a6b94c5a98a2662a1cc69f04d9082e10594370fa61834365420b8d8a1b1c3068607287108160198074800b082c0028204a7af1e949eb4f15a182449411b8f14b04f17f42fa916eb04b108420f8486a5c74b8c8b352538e26494a6a9c3f71aa5608e39487230a9d4e6e49f896f27355cb62e285c323254c0e90c972d120e124c981572d80825cb2630c7130e461872628cc5f18a21b6463058218232607e2d381c69927194c649581b8842606a648d81f304232443248c94b043198c32b8d9c91fb23f43b8581f8cd2193c32d8c8eb03b1e443fc581b8966128ac0cc6792531605e36989bab02b5c848b3445790c200ac22b81250a51604e36c89bb8ff21c144b2c98513751c2e36a8705130625944cd86290e161dc2c08c665301f07fc8735625832e5892c06c313060a0922c05c2892a49520620f94e7290154c6a739530b01308dca4853d1805e4f4494958078d321304a1158058096107c25a84812cca10ec3aa94e709fe5202c01c6f30dda089431f58018a2a3446257817f1a215ffe02594bb08795d2e025974aaffb59a4a4b818f01ba40eabfdc167256621dc63757f9835e059c93c8c6ea81f1264a0751e191c65a320b6c16d23c247b2bfbc5c92feb12d4267559bab3621ea828c27920a15fce277965aa3a310740f5885e856b0ad48e857f18a9a152c9ca575b89be13740af5625851e58925f1d75b02ea2f8aaded5b110de240c97e4f5b92ca260a47ed5bd0e091f1641a836b07f223f47ad47c186725812384c7c10e121f12bf7c67127cd5fb61ee81caae1b21049474d9b9052366a9b3d3672e1a452a9b3c7b326cd340e1c383751a055fae25c84ceafd30d7c9ad57e78e724a54a6b57e587f24a24a6b4d0986ce0e041bc8d08af1f3664925d79124965e3c6ac57e3860e0c6409f57e1883e182ca1557df808a11dc031808eafab05fc0bb904eaf231fccbc850f7883e43dab04c4192c11227e018889eaebf12dcbea54c781b2531ab46c3d12ebd523e2a2948ea2ab00ec8aa567380be5a32a4cc6a52ce5500e1999402a71704649c5411f823e5262998c19b26614e4e01e9392a36b14f48da540f883e503aa68c4a129a15f763ce84a2afb721dcab65277a4ee55b28ebc4ff27293446688859710ee475abecc7fd0dd95f5e3aa850c821b1bcc37682930c420432b52c4af0126479446d800d28d534ee20c96a4800305d425881ab1a7621dca908001000651eabeac41f26015f4e0de835d2b4d5be630396f8afa310b44a18564af9f11d4b7657cd8e52185abe5c6ed23e24dbabe4c4672c715f1e0249630af8b119caef57c38e521c54286576384f21bec3499762af8311fcacb57bf8a065ef60258cc4af7711e4acb47f188fe4b4a06ec06b01ba116c09187f0af731164ad493e4ace70a04b3957b78f76453abdac279217d5ecea0d8102af6306249b857af8072026abd6cd0f10ed5eae3f98594af530eacbd3c39504dd5e967fe846520155e8e1f4880eaf431d3c93a861ca18b42e486252a18bfa4a82bcfc72d0a4d5e76b8396d2af3703a482a43e187c209babccd16904f2435abcbd78f24965e4ebc79792af235e5c925978f2f215e5e41088291036356abcac3e7056d5e4e41a8dacaf1f20ec412978eaf23208440c8d56af1f20c46d5578da206445c2779040af170c443968524a0a300ec8284f6999d23da2828d051013d4f8613c90ba99d700ec9f0842e99d317cc2fb8f6a999733a4665865519d55e260bd94c0a95752ac44257878a86063c2c05785ac3205fca5b894700025e0e4409520ad1f1534b475581830e5602bc0c3732cda1b042c2577f8512551abb2c46325a559fe34e849b00c658a4bb284db08b50576b3f815caefb118c901564d8a921084b264ca9851e32a2bbdc047289d5de6a1791df2e355dde01d8417012214d4bbb568b8b925a2abbbc8db10ee5d6abbac01700da4f9c21e57738d3e1a9c30b573789825cdaa74c5450a8e128426088012a8e1b1437687d329d14d169a29760aee3477ca17576f8b9a565ab4fd667276258a22d4c5a92d3d5db6017809e8bcb08842f2863eaed706aca70569b813a21fc43e8975243a4e6e9cd86baa9871d2ca614fa9844200aa5f4c3430e92214c3c04bdb90625a6a4b1c7610baa258a5ecc72d0e3214225d6c17303063ea21bfcbad06fe2fa45ec836717b52fa61bc836d17d13666bb5976d1a9620a46cc576d904e20fc6ae576b907620e44108d4e8d371a6c2f34c058d0a47c41a38c04aed307ccbb3cd0b21995d96a5d9666aec71ec49705761883e55127cfd7611f3e05dc838576182f605fc7a6575f8f220d322d2c5a50b3e128abaec7d92a8d5d6e0ba8098aeb301440d5947b00061582b13c0512c4d5d5e3a58780aeab0f7c1ec87a6aea701a425f845c829322840a457518a1e15fa5cac0e917295d3e34c954480a7) (q (ReplayFast.packedGroup 6 0x10420f7cbc901fe06dc1d383a903de0f7c42585c926de16120f7c1b7067607bc178813c83df06dc1d483a701fe517474b83a507220cec16a8bd105f203f40f78bef87b609b20f7c42505aa38849c681ef00552f469bd8da0979b60342084bc9836e0e9c1d48dbb0b0d1b2e0db83a9074a1b2a07fc33b01fe04f25e3c41107b64a9a4b3c96702d642aa5d4cee91eee08dc7b14b7d9e9255447c949b9830a55cca2580f4848b30d460b8559184906de122833b036e26ce1898408869f0f3c1a7496586ee586a12ec9e713da28044f889fd0e6e26ca0dbc1b70c8a57a40db824504ba191419d824a8ca327cc01543c393d600aa12ec25d0ca26144b0081b717421914c268245306a0cec17a87150c7a18fc61c9308836f0cecb028bfd1b3e06dc1228855081d06de19d94f10ca26144b00825d21320f741e1984d1b3e0914c1a94a3081e205c42989b9036e2f1c5be8bd717a62f345e8874119962e4cb0a8997256e1fecaa685890b261b343698bc9179e090c955872908a61a3c31e41b78676528c1e194f1137206dc61b8c17186230cc961835117dd06de19d83c329e226e439d8965187a2fcc5c48c41036e332c5d141b78f1e0b3c0db496586760f0ca7889b90e760cec4b28c4519962ea410883332c2a267c45f823d1b1f01c409f4ccb810e60324b2c6ad0db2259496149b997ee311c5ea8c35187e310c3c886d90ff226e44cd956299671ab44b2c9650e0526ce41189b29817021c09f43518e6e1cf462141b784221d7c1999615132e238c95b88d706a206dc3fd4bf190a61a3a5f7c9b913361dba32ec65d17de1994a144bef986619b45cf4651ad8e19424d9c76f136649f232ecccb18151946c1a909907ba32ca12ed09907ba60d40b18cb304b90bce32e865084bb2fbc122840f10a2058cc26983529460cec6c79081093e097405280170036612a12ed4a317de0914207885102c6420474b849f06764264a7882f317e20974b244bf1881e214c5f8807f301a613a840c33b048a2fbc207885110a6426484094f10d86452c2dc8d6f010e1a3cace8169216d4206c1a984d04da0ceca519835048a61345f7840f10a2363c42985cf0676528c89c909f29e209cc16e827103d243f49068181210148362fe920d08c6613c06382489b1f058c7aa8e97260e53c49fb4bef82c642641ee983529460cec6b6961d30a22fbc7aa4d87b0a606048a54d819b02156c2ae8d869b0336042af8d8eb0a7452c0b490b4a10342040b490cea27353c41b9509fa27206040b4909ea27344e40b59092b0a30cec063813eb09f56743478c80990b32142af8c8aa1330cec84c584d86760f6c84cd0991c41612eb2482f2b0930f740e358479c420a7c0f690ff04e16116641882d10323102c21c82f187d30264168c08b0833fec0f98f3eaf07323c6cf5713aa3a3b22b63c0f905e5426638882f49bcb12742c042459ade0912659d61d05e52fbeb028586848b32ccc1a94a306764ebc3a9874d0eae0bcc07e80f9087e3794a4b9099048a0b14163868f17de439a122cf5f0d1e091409f553b8b26315a84cc2c52a4937969d7875729460bcc07e843f01f203dc3a68753196660d416382c5057e1a3c8738bef1902057c250826c97df1b2c84c915118622eec5f78de5186945468a88bc1176a2ef435690b2a2a307f45d18b9b0d5e42ce2149174a1332e6460581fd176540beb89845b097a18627afd099205e3d7a84cc16702fa42626b9c7650ece215264acc952282452a64ac7b50f6645c2641cc3f188620846234c09988620e46164c07980e30442ac8c089903320484c816b22a132060c08169216530ee6b98c81190619543368c94987318e434c84bd1b3e1bca5d0cc3b18722e843278ba2987319a461c4c3b974a30f43298c3aa38f1b1cb3e953a9b470f744ac4bf1810204fa5f5cbeb0caa2fc26d0c4e50f4e1cba6cfc76707be38826cec3db0ed208947104d739902320c6d186591931256674c81c28cbb256432e8d730cb635c26b7c089239d324e2f491c7192535b619d813c9ad7069cb63819e991b20646464ccb9732198c6074cb386760bd438a871117fa53c432298352f0638846598273058e3244c1b863c8ca3332c3288d9d0cce367a328c6550ca23682665cd6f1ad6193c6b6465d8cba19846d14cb387be0cec17a871517fa53c432298430582093c0468cb33082332c4ac866119dd61068e198410c7d610e1ef833b05ea1c545fe94f10c8a324431f863d308312f4982578386760bcc07b80fd17fa53c4c1a98412f06323c6484e999d3205625f7cc3517de0dd45dd4c8f8442323ac20c029093e610415d8270b0833244112849f005209c28e3c6630cb628d2649ca3715fa197c5774c919922471c6d08c931b3d60d61ec833b08120f6419d82f50e2238840f6829f05e60b5409f938d2c92127c981c2c504d53a562af855d1585323e113964898ff060413b87bb260531f663f8c7d0ca619ac6b54c7d98fe31f43288c8e98ff191c32f865d18fd3796358914a984709ec3dd969a971f2e3c6fa81811bc92e3e0bf817d1d292e0e5c18b8f183e164c6174b8f8b22163c6114b83970a2e0c2c68b8eaf2b114c2934bb997722f042ac8bb4ac9303f4b245783843660d2b2fc219016e5e52651c34517ca021c65152c988c6597a687cd0f10d91b9e25085bb25921b9c1f485cd101d) (ReplayFast.packedGroup 6 0x1cf42af81b7074a0d8c47288f3112a33d2479c8eb1362259440c8cf491cb321c0db83a5067631ac62648958f1e2064aa789a9256e30e4626465d990e03fc60381b7074a0e441b18c6519aa32d4199878f112a336440c865d0aa223940b58e7c91cb23944db927d0b12174244ac0ff036e0e441d28cb5059e301c66a875d190e0d8c19d8d9f12d631ac1068cd118960f3c1a781152d11197607f81b707220e9465a878f180e33543998c87074e0d8c19d89651352238c1a7813d027e312c07b8bd1179222546d144f7990e03fc60381b7074a0e9c1c883630676314464784f718ca335465a94030e6620b42e9d5fb12c913de19d81b706c60e441d383a5180e03fc6438c51191e01fc39e865d12d631ac27b882d0ba6500c4cc89291276259465b926301c634322e9cc6319a6312227bc73d180e01fc0db83a507220d8c19d8cbd19ba0b3c3c7876309a6313c1a788e711d623cc48f89b10ba61f0c35592630eae038c27b84270c3931ae1ef85a717a22044c24968f0271197639e8c07036e0e941c883630cba32f467c881b07a2567c36c86d319151976416865d135e26a44cd88e3256e500c6368c630f1230e41a78c4898a303fc60381b7074a0e441d48c6b19ee335c65f83330cd21cdc6608cfb104231444cb8770998306dc1d480ff074a335c6038cf70e6e19a419d8d9f041a329e6c79280991f157c6328cd5196a500c416878f132e238c95b834f18960f742088c3919b2169c062982a990f06dc1fe8405190e39ec7104c87867604f40db83a50722323a628c8e3256e314262fc7370e6636225fcc78f0d621ef41a8873318352fb65df940317812fae5d78bf317ee2fe45f68bf50d621e241a887bd135e266ca018b9723aa321c5f5876e98bb0f341a64c51836e0ea41b183d10f220d3c73e927d0ff2050c2c4984918a2317c6ce86d318b9321e046813e987339f493e81430b12612232ec73d0cb930de21d861a977754bc5dd4c318676302a603c1b71ada03dc07e8765074a0e4461b941a97e35894b36861c97cb0f7c4084bbb883e10948e3861c977302940664bb587be2124208421b84365ad47a24b7da04a2df2449c79f24151b2e7ab8f8b02e23d122aecf7d0f623de203fcdbb00fd10fe8f28892848b05ac0bd901e83df1574603407fb0a22ed46b78d6d036e01fc0f786cb074a0e9c1d4833b05aa302c21f82451772506c5f88bbb2b3a3e8a5ddcc0b17760afcace97331f4a259c3d88c34977756747bb4bb9848a10141fe88532b3a305c7bb443f867635b407e81b718162ed46b7843f00fe1b2c1d283a707522ee47b28f8f17ca3e325dcc6cb00fe06dc6b68d6f01fa10fc5dd833b01ee302c5da8f6918622fc42fe83a5074e0ea45dc86b318723db42e28d670852361261cc3a5072230de1fe8ca698631b2c0db807f1ed235bc19d8c0b176a0e941d383a91ed62f965f28bf197e259025f2cbb903fa30e25ddcdfb1bc617f46f34bb580fe07bc5da80c701963dca5dac07f03de2ed405f80c51ee52ed60db8d6d01ee03f403f81ef074a0e44c288df5186203322aec55d0abe156c6b3455d9ac615746b0465d92ca553c3c48cc080ff0cec03f813c843705fc0bb905680ff086c03f8d6f03de1b2c0db83a5074e0e4419d80fd01ee302c5f2868f087e19746d090268cbb2ecc5dd8bb50cba42ca5f2cd6f01fa10fc0db821b00fe025c0f786cb074a0e9c1d4833b05aa2f941fd82bf182e5674873973312ce2ecc8a88bba97cb35bc0db821b00fe07bc1d283a707522f940bf8c370d1e449261bcd6f00fe56725f2cbbb17821ab45de421b80fe35bc36581b7074a0e9c1c8833b19ca2f946b680fd01ee10fc10d865d190e09e48738c370d163f4c9f08d9d044655b4b998e2110fa41e41fe921d0a6a4d94890421b810e0b1c10d4c87874e1974643868f2261321e1d2839105aa0fec60b8ee5194d26e601b89b8986f0b547334be59ade01fc67281ef0d9606dc1d3833b05aa321c5f2865d19de09e461b8e6787f6305c8734cef874e197434791b0990f07bc36581b7072203f407b8e6721de449c67783fb0042321a733c3a5072209e47334ce583de1b2c0db83a507220cec16a817f19ca09e476f80fd01ee399e8608e6718613b7e04b8be5186e0fec60b959d1f3d3686b0e945b1b46128405b826c9b0309e49504ce583de1b2c0db83a7072233940b3817707ba42d4b0e907299df0e941c882791dbe449c13483fb053e3882672c1ef0d9606dc1d283911dbe38840bb9073191f03f46474cd38f1e0d3cadd896480ff01fc8e745ed8bda21aa618c3fb194d01fe3a68d6f036e0cecaf48781027a0ff4424808700fe30c43444ca784463882647c0f70445322e6538d9d19dd321e64382791dbe611a643ce67308d30de8938279218109166c082448447323c0f6822304d1086e124821b191d2ee65dc8c87186e3392643c55f0aba334a61ccc87187215742ac8b9a990f321c645855b174d332ea2d968f2815323e0f68c85a1fe09ba61ccc85173930de2ad8cd6986306dc17880f701fa0e441d482d50ed238841108c3121fe1e9c98b8c8e986312740154c178d1e47543424bc987ba2f240e141ef836e0e9407f83a9074e3a5c1c8957503dd2f461ee97ed1793030420841ef979206dc1d383a903de172412184e12db107bea2e8bc9067607bc18b85cf0196))))) (q (q (q (ReplayFast.packedGroup 6 0x432c08185090af2133a4b7c24f0e321cb44b797f70a1125be4b7831111e60c0c09f88e905aa0b6c0848107002e058cab692a310fe25d44fd85c91d76397c76996f71dad27ee25984ce92df12cc65748e99bda3b1c73b89a511e611ac6e4472b858a217204dc24f0e561c64355861d013609cc73b896f006a27ec6fc846b1cb623a24fdd5f31d8d25be4798dc8813709cc4798e77018a0b0c15c809b12de2694231830f0e561a24731864292df36c46f08de91bba17f46ef94f2813723cc38c8303096611e4a288e1d12de5d34705973d0076026c43f89751102024420b83fb0d763aec2ab8ed313f31a4c258892492df105c6d88de11be637746fe85fd1bbe024c34984b125ee22144b789032c9523fe2338eb291e7032c73b424f9cee032c72f8dc92e7639dc479824f018a3b1c23f8b2506220c3447f81cb13f627e2592c16302fe05dc0b394f91c924b4c70c49fb862239dc12780c5061a23cc76388ff039611fc16b82db0b7a133c252849902c227eca9185c110ee385472591e5295d27ee73b824f1d8e11fc2de84cf083e03141878311096601bc96e804b05b60b5c18688f311fe072c24c81610e4e565c40a872b0c8627ec5a78b77164a2cbc5968b3107a21e444139816969f3b6c7088e3502da39224fcc03913f22d3c75d8b7788fe4b4cb9f4b4fa84a27ee4fd81b5035e3844ba18e0293f7385476d81ab2e86392a4fcd52310ee47944dbcec32c86382a47fc47f061e0c0c18884b52fee133c2de85cd027e27e4037871906061e0420f8e0b1d7626dc47f973e93f31c6418187810b7a0b5416d8e0b1d763b5c0bf9523136e21f4b9f921d00965d2c0848ecb09ce53624dbc0510b120b5c16d817f2a4621ec43e8871261608140f1822b035206ac34785e90c1e393413c969b0f624c3c72740a185ae0b6c2a480a092d7479cb13496580e60012461c801115d093e73b896b0c8a093c7318720849f1c6418186450f060c3c4618473049d230e38c83030c8a1e0c461831112c9230e322830f0606230c127c24f187525ae0628e7692cb107c18795a49187120423f830f060610d412788c291ff012c96e48f3819237b2475d4b125924fea474ce631bf9239e37f912091cb2ddc6bf48c9af225e5c6af48c38c8a1cac38c830f060611cc3c1863f1921225691892f28f8711ac71146db8a4e16d227bc4732ea5120e017809b26ee5b121e9c7190a1906de16c8b4e821f195457740ff91fe005c23a89270d4610ec21e84db272903de1e9810f11ad0206309948080c301848e7407f80fe2e94607866b187901fe03f8b990cce2e8a03fc66d0cd23032030c1b7010203fc603807f0eae0e941d480fd01ee01846cf885481fb109424f820c81ef01fc19d926301ee03f401585e11b7602043ab8c0b011230dc07f8c07036e0ea442a97830d190fee01d92ad085d0f3e211841f0b0614421a8c35118563024614435186a2310c4198c3c86a320e4c2140c18f4e4c5a040c33b00fe498c07b80fd1b76021c07f8c070eae06dc1d2839107520b541e783fb01020304346907d1c422eec9c68fa881831214040c1b707220e9c19d807f24c603dc16a83a9074a1d5c60380ff010e36ec07e83cf0182368c1a880810906178430b97730d8d120e1d2839119090d461fd92630eae0d44030865d186e17742f0822886a31d5c1d283a707220ea46cf8e210ed61da4b598351170630ec77043cf88220c5c1ed8bbb079e5dcc5f743cf89ee0204241802b0bc20f3a27bc68d0bba1b6c16584ce879f4a9c30e40ff986203fa0fdc313049504f62a4945a81ff0cec09e807f0eae06dc1d283a9067603fc09f81fb090a12040a041fb8d8e121424085df0c3503fe07e8c8701fe01fc3ab833b079e10441ed81fb0bba13dc36dc43b0c3913de19d8c87036e0f3c5e343518ed21c7483e8c3b17e20d4430b43cf8676032c09f420d883e1b1c30e41fb83f603fc603807f036e0e941d3839107520cec3468c3b027a1d5c1068351263a185a1a8d67d28b6259c13fce972b110836b369625028107ee0fd833b190e19720fdc1b7074e07ec5c9820d1ade2f12106c1b7074e301c5e983a917aa1ccc3368c870676329c1d483a717aa08341098d9f179e2f5c3b488191c420fec89041fb879e321c07f8c07036e0e941d3839107520cec16a81fb08220f7c13f8c3d308a448213fd121308a320c13ec81b188907ee6b7836307f6239c0fd8c4317ee30745d38351042209f4608899711c909f61e688e3118a3174b4682990f0e13dc62341fb8d62225460d89fb13f22fd45d283510f1e0f3492f821111d223ac46488c313620a6413e827f0f861b6c36881fb0aae236c9ee4895905a22545cb925f2b762fe244ac8952805239e61e8c3f1746317c60688e5112b1ccc4cb899f1332238c4c2893b24be2fcc41686690d622fac3de87030f0e13de366880e879f321c60381b7074a0e9c1c883a906760f3c5df8bc1175e2e443ae83330cba2eac5de8bed09ee265a32ec3db057e104227bd2b7059e4b0c1e682111786235c4b58c6b176e04545bd43cf836e0e941d484f719e613dc60381b7074a33c427b81b7074a0e4465d865d09ee06dc1d28c690f1e0b3c3ae873d0abe06dc1d28363066622541e7834f11ce23ac4d88965103223cc6cf896b041a224408a8cda91e706dc1d28cf491cb0ccc3368774912b) (q (ReplayFast.packedGroup 6 0x36ce05f8b7c9b6357647c44da5804a4be26d1c73901ca4a547464da18ed2089418f4d9fa5725a1a6cec6ed044a1bca6c2c17b03023d0a6b6d4b5269935ae2f2863f084a00aa6b1c9510b3135861e38211065651e267dc6990dd933e61cf827099ef17147324cf589fa14149ae4cf1a2e2609c86c4cef8f8e1b0a672d2cb2a853376022843a99b7323c908437f8c8a5fdc062837e99b30a1c363427f8fca09fa5f9d2a3124e005c91c427fab122fcc13f4cd79b22364c4188d4899ab1f7403f49fb89ce27ea669c6a5050e5622668c4671c45331e3b5876908b133062598e1a997f14fc2a093950872140424c84a126f618b42f3802108b932f69bd84fb2656508a65dc309060a072a1c2c193070932de07582e8996b0c141848151038d329e7358104991f14fc24c96f899171f6c1439546990f539cc034c85af4e0292636c3d918d70f6c1384c6998a21b1a1cdc39b04dd319619497e698c71d442844c5f84ae1e9a62ec7c70fa64c5a628c7cf0fc24c5a627c03529dd31360f682ab2c5d3126c069378988b1b1c36287a90bd25f4261cc03b0fca56243618273287d16ae2d58cc6978b08449e1495f842a1b844af4bc38d3260e246ac93f11ba54fc2b247998a5e2ef203fc07f226e03247c08799018a388c0658f1908ce450c259914b2be645247f5805108c62f0c267887710fa479490e9643228e5fdc2e69145229e2354b6e914d091218bc69696a30159235603f91370f32452cac3887f12ea22040bf8091082e1a4c4fc90cd0bfa09e48fe90508f332f1446a8799188a3c6261bc87725a11e663cc846300fe44dc05397688f3301fc89b80c51fd6032c78c9767229207cc3cc846722851e6661b80c51fd601fc89b90cd1872450c21084b30196133c78c8d0b05062f0c8a48877283a1a7c8f2860d09461b1cb21856d0f325afc8a34c399fd601fc89b90cd00b64f640f98467187101fe03f8c3981963c6203fc07f11ab03147f5407f91aa453403f8bc491ab23545e2c0c91f01235686688d522961a4c624827917a217a443b950b23ca1bec37c914f229211fcb219203228d2356366841f1d263a449ff941d0d3e0a0c8a486c728ae450c259847321e6606caaf94bd11a92f0eab681f308ce450c25981672b0e4b4484a9145209a5fdcbfe407f978601fc8664bc3978a45240658f1908e6450c5e190cd22962f4e13c8bd2978711cc8a18463178a45240658f19005e12dc06286991fd6433411b8bc280ff2f148a480cb1e3208dc01780c51fd60144626914b00fe451cb218cab110a221c234887910e2450ca908205228a5efc61c407f8d3212dc26785bd178a45240658f19005e025c20f92072ede5fdc84a81a51eaa60e48a2853500fe32e4161953c989b032c78c80c51fd6014425b84cf04f25ebc43b91e528d6451cbaf859f26092f160658f1908fe565c86680c50b7a2f147f5914b00a22f4413c887710fa479490e946b228e5dbcbfb914f228a4d9c0bf94d92d36312e27396329893599478c809700a212c46249149178211fc8668019009609e4bd7887723ca02ac0d481b50356451c84a97f70a9240ca624d0cd283a452c5e3c693178d311e0c785432cd2531c0e54c45819643f2621c59905261fcc379447d80c611f40474c39825a413261bd6e7229930c646a86c69853062cbbd434f8f1e0d3a60ec33f0432092260dc0b7019930461d5840c981326348f64c07a3da06e429c80d1029305244424bf9832a547a5fbc4b50a8a128a5dfc60d177e1b1a5fac51f0ba12fce250946129392fc626e942297d700ec5f54bef89f65f825f6c06d0c7211725f5d5df2b312f5e31797b897ab1a64b154bd3807250248514bd184f24bca5e7c50126592f26b3285dd2d3d2f1e37c94b2978b133434c84b7083e4f2c3079749051a0ae416184390d1e557cb2386f310824f3a5e1c0572c7201e25e0c47f08792efe3e7872e977b024cb8e4bbb859a0f248f98b98976f0f64428839708192ebe1f4879529ea49643f5974f0fd12eae1a1877e974f0d0c429975697331cfc1be82e6972f1d2cb2949bd8b260f5ca9d87fb126e26f217bc74d05ed2e4e0a880b703892e063a6833d05f1049609295ca913b253c46841338222134c074851d113a04ca4d8c3a329d924b639e82e911a621a449689b109ea1c343df4b77b05e4a3c36346598c8a1b3440b86fd0fea4a3c6bc8da50caa19646d492b519392d3e259847b099d2cb6127809b1d392c963d48cb88137026c6fb8eca93f717a41fd49b788ce07ca4b7c5790a1123fe2bb850891d3119c68343b981a24cba1bfc46303e5026e04d80c91ced026e73b809b134a37b204dc8f31cee026c1bf88ff1b8a031401d830d06220b5c16d8db328ce016c6db8e9902c655b443b91e528d63754a70437f9b62119c6f4409b9bda118c73b896f01360314bfb967706fe058ca7c8b7c86ff414472f409b849e1c64396846312de143c18888f3096623a404d86ab061a0b5c16d978b17f6072c1bf96770772058c0d0956d02c221dc43e852d23ca487426789b70b7a158c6e843b986220c340e594f916fa563c5c0437f86220c340e5824f1cee1c641819663099e1e041dc89fb05ae0b541bf96ff1d210ee61278e770e320b5c16a82db1ad615ec1dc89fb858e5baa4b7c31111e60c0c09f84b3049e1c6439682d505b625bcbc5845b002e) (ReplayFast.packedGroup 6 0xadc135532f820636c4831532d8ea21442849c14521254bae97581f903fa29e2991caab0472108c2108f29154e49bc419881b154a2a845568445241a2a7a6f3cde725d94c3e794867d15713cfe79f8abca6134c24584882b15c94c2641b881f15d14a269448b03107a2b92777c49f084a107c77786c2a60f0eccb8752ed883e440a96ac44522b94b361a391fe91ff1d4447f52cb960a207c58152c99f1e2a9a95ac82516014ac61f59258a1f70fdc87d52ad893e1b1a955c3ad04dd4a861a18bb4a4fb4a6c93e8a38a53728d419f8aa6a52b20bc5505289906220dc571528187b209c293ec82d146d49462128421154a4a6451352398cca19b45775231884a10845759299146148362d085229de72bdc32d8aea8caf3bcc32b8afca417191c3268a34a3e71d9c8bec795262d2e661918b98821f45f40878ab4a2fb192c8be503181d240c28f7c55913e1442e20f84212216188c88051d5884a107c777517d8c922aea6f3cde7050643da32bc65714693fee5338a69105a29aa6f3c2391bce3fecba28c689ff7127c14686c70eca1d9c7fd917b9f1e2c0457e8825154d3fee1cb8ffaa2f328d40ff8a7ca2e306a4a325139893e12741a1975508193ca67948aff15fa20c45535081a02a2b8c572882d15c1418e4ff89f7105a27f280ad01515fe20e45815015906620bc57e4ab395662af44198ab89bff29dc4158a829bcf08e46f397411bfd379e064841f0eca1d9c6f38e591d1609d41418a5714a220845294ffb893e00a4141826e9f1f3e3c414883b160937fe1418dfe9f4f3e9c414883516113e9e580881f15fd3e3e556882115513cfe03989d89e533c2c555882d15513c2e41d883516053ab641d8ae29bff127c0148423210108e624f841f0052108c11c8f3f1bfe3ab4757917b2102107c6ff8f3f1f1e45ea6ffd1211e5237fc3228f0b084203148f781f29bff3ca479f82392272127c01484231bfe38048408fa69e5344e47948f3f1f1e3e9a794d12108423c2c7948f8f1fb703147114f8f847243da7a0c1b528c93cfe8b8841f22da3c2c21091ef2df53c2e065912093d727c426689ea847344e47ce8f0b04713c86b5b946d03aa4f1211cc421231240441398f8f2ba621dc8f2803b0472519ca7081a9216212747a04f0b818a44826ecc9f5088a27ba11cd12101964484062823922e2376480a914f04e6107c79f84631fb63c847fd917d1a3e21dc8f2890d1e153f6e2319171224207cc32298249e7f448406291711bb209cc21082c31f1e574c43d890523de00ec0f99063145108e620f916d202a44848b88f3f1fb60ae4062849f092e1bc42128421253218fc1838313081a45e4065846514522a6c11c8a5ca2f3032cc124fdb9e7e45c4890841f22f2108406281f301963ca279fcf3f22e2448480a914f04e644e420f84210c8a032c0628fdb23de45b2819c05b28753f6ec2081f325263c8448788791a3d3cfe890849f092e188415c86f09de7193c3298a369ddf1d2430d4ddba6ee4e0a6ecd0152272448406295e305860ae40658aa7146a299c7c782391e7e3bbc255803508ce2ae42668ae103ae077c2b04239a02a453c13995d310f6241443b91e504220f1c195912102fa3f6c6ed8dd91de612ac02c88d71ac222ec99482389fb709ccae9887b120a119c0f9903326523f6a8e3c66b2bd946fe10e8642a2e344e47ce5151874609ba5e6c33f179944e60649120a1ff29c41b88a84a19b528454e50b78af203ec28550b595da28c43348aeea167028c137509fa13e290c1b68a70a13f0d9c1b28a3e9e87127c7a14375a13e28fc540837514dd427e84f8a41070e2a5a84fc36d06e2295284cc01d2381420636286c7271e4a5a831c65f085940cea4893d10c9a50f2812c00f04054056210918898d3127c1468c689fa72aac5408365152d1dbe39b876e9f53118cacb4fa5813e487c2b34fa38e9e18527c7c41f22d93e3626193229f1708dc23595bc9f0b0c249584f83808a151497697d708753df6873827904ee3e127b6c3e507d209c27b4c18326e13d962a193969ec714f420f850109f635b27adc71725993d0e014826e9e83009c0ad839f02c13bfe34c84b70de53ba62bf81010b053b960bb929b20ad3b8676f863a9b0b36140be818102f23d2a76fc4b71db7367493686ec98771da43b28c3a9daf188c9e84e93acae159a748d43d1f2d190677f846720c5178e31f86410bc6202c26086f29cfb04246538bfc9cd71314159806485630ac4352827104d60d4c1484e67b0764b42732c475124d397e19592d51bf5396e3ca874710821fa23fbc305060e02dc65d82b70b121b343fb4e4f81d237126fec8331bf9393640c87892a9d392e9448dde9c930f6c15f93149c6b1e6c3f74e219e8205ec7b94d85afaa36147c1405f80be5a6270dc4dd0a110aee1ed82bb0821386639f81f905ce54ccb074e0386c62ff260ec2bb18392276173889d237d37f62ac87089bf720d41fc4df9824640526fbc3ab2bc537563238dd49beb01fc87e4df38d824e026f4c57d24a105460a883e31361378e1d987c09bc31cd43b842c1867e0b042044ddf878e0fe26eec66918eb07e4a094b11866e0e94204423f83fe198c39a833318ea2c4411f4c75825a31d26eac6d5254a3d6c3824dd18222235a032c06501753716193960c9b7703ac07389c49b6f277c4f281ff13e5))) (q (ReplayFast.packedGroup 6 0x2a4a818cacf01d62a0a756c425083e108c71594089bff0e6c0b18c6b0472109420f801d0846009c5548bfd1bfe15dc56580e714fe042c1bd80eb1c5638a486440e784720e6c6358aa917fa15dc5658de7084a107c21182d51f9a2a541b48ead2062275c0738e2b21931f4482550318ea60cec17c4ead82c600740138ead02093f363a9879b073a1fa2756c33b0ea60bd617a8e7d893e00a46784dff883e108c6318de70fda08e41cd8c6b15522ff40b1849d083e00740138afd1f1e555c8ec875302b6042c12286cb07420292678c3b304dd09165658163003a009c53f810b01d6107c82b8163093a009c0af824497fb33c457146b381d6415a279c425083e59d21d8cdff107e20a4574439b87624784279839b17fa066c5c0439b89e61acc1d891e11bce08e41cd94a10af61d4c94188688737127c014839a89e731ac11c84f31e5213cc35983b123c208e42bd8e5799e23ab45704cf1907e20f457e486990d22ba44128ae290d320f44158b0489e713cc43491e1076215ec3598239259a33c26ffcb0110562b82678ca35107e28ba497c7d111a70c0c8ff486989e61d1c8f083b10af633c42f486b31bce08e420f88690e4e395c3f483b525d521a63a38765084a107c21187d1262e396c3cd8dff03fe43241b28a8d10562a62279ccf10d660ec48f08de70472107c4698a8109e628e40ff90dd083e108451c81ff21aa2bfc41f86af15ca42ec52a80c50af240c42e48fcd0252436c02d86f489e71d0c3598323076215448f08239084a108c8a88579159a3e9c9068ad909a613cc4978869236e295473e965324c2276454b83652539454611c90d995ca20fc57f48d399e21acc1d891e10472436439d8837106a15447d38a7d15c248340ff857915ae2e6456484d323b6234a86cccf10e761acc11c8837106a0ec42a891e1083e10847d38a7d15c228d4906857915ae2b2426984f3125e21a4aa589d5245e547c8ae4cf18d660ec48f08de7047233c4212841f0af64364b618add107a2bba86cd4a315ba20fc5764cf18d6608e46788af1106a2bb2678cc6b1bce08e4a518f288d6731ac6f38239084a107c359861d29461d3c79446b398d62a8c1d891e118d6379c11c841f08422a9c3598aab1e521ab48b090dd19e2289c0ff81fd14e252f45214cf198d608e496a923e8d67127c2128029084615ec550882710722ab455487471cb64984a3c43b1a3c21acc24f8c6b0762454455543b198d6379c11c841f076205045518cf10f6245a21d8c41f0472379c86c915f192a31aca4094a315464b5451381ff03fa0ec296ac6790d062a9c5528a9b1066206c2228aa1155a483454f43b194860ec4538439b87620e6a359d1e1083e08e46f392d5192a1acc1d89481083e08e46f390d922be20dc41a87a9084a1084a518fa715c22bb453e920d15ae07fc51a92352a3e2ae494c946ca1b343743d890d8aa3f48d433c8ab928db111457a515f883e10848b087b122bd4836211842124191ace11c88351bce5204a518a5115da1acca36548184721ea4a4052d5893e4b548f091519bce1fb41da802922a14b5696a94a0a9df109420f81f903fa2a0457894ed8eae1872a50c239290331ac79452d5a3c25204a5092d5297b0ec45fe52d5950252f41a387811cfb107c00e80270e962b3496a89d91cfa5e6a96ac347083e108c210878517be48d433c8ad9157a4b5457c54bd9502379ca518af1083e28e40ff90d6a9671d2c284503193b2107c00e8027159a39f481854a3884a107ca5954a1a3c2379c212841f29465284a59c7490c39528e24f802907362ff2a50d48115e229546f3841f1502080486e86af15fd52068f08de7093e00a43f687470fce1e6ca3cc3b504dd51b620f9168a8c3109420f861ca3c331ac6f3823913d25184a3689fd23c220dc41589ff14021d1c3ca87e6a3c347844f2946d283627f28f0c9f128da27f4a308c6b13d2379c20f801d0846009c16e832328f22704081948113fe1fb43a383630a221f9caab89ed0f3628043a2929d13ce4784465548185ba51b44fe946118d627a46f38239084a107c21187a9103e325450083bb22d249843d8874b20ae03a44f65479a8da27f463589e9047259844ff883513ed51b663589e928da08e2a30cc6b13d208e4a3089fd28db20ec4fb546198d627a411c946113e220fc4fb546198d627a4a2e9661138215dc4f68027003a041420f941b2f362792a2ec239093a107c00e8423004e27fc2c2883113fa2e5ca0d874b287f040c287542995fa2c0440c8afea84b208c57e54138ea2143aa05c49d0e960f3aa04ce290fa131ae24f8029281209ac15f8c6aa8130b14635522187524882997c49f092e434e1ed90d2a07b0d0c1ef9565101d32163568a4a98d708e424e841f003a009c2078c8528920e941c983ad02be31ac20883430682418c081908702ca40f2635c49f005231aa642c49f0052321420883db04d532162078c85093e00a49c04c85881e0074014833706820d0c11c849f190a127c20f8029003a009c137839506ae4cba9f0ca5527b3294c4168a5094c329245178a6114ee386457249db9402276c0e68a1ca78b127cb27538d8b4e49a29c1ca39157a2bc4c088a80a16b2bb43598afe9927324c85a4ee5883e0502365cee50d954e061cb826ea6f3127c01497a8a6e3127c014828704dd4d761c8826ea69b) (q (ReplayFast.packedGroup 6 0x594c7d38ac9146a275457a920d24c21cf4195876104262b5c54984d302220b3c1e2836b11ae0c044658937253a147453e8445261e2622418c0e7073608e4418892f10d23e9c11c8835017a127c24b84211fae13345fe8c63a4de1bc25fec64115712eee55f8af308522b3a497c245047120c611c8831048921a620f84230e960f04a2e85089063039c1cd8239106a27dc7d38a67142e0f049068ac915ae1d8c08a883115da1d24b2981d313a920c611c8835017a10a455c9235146a506c195821114fa07fc5dd43c1883e108c2bc94b2876f298c2148a5e8763284c2148a0c81cf08e41f780e71e52058c00e802707622e5ca0d810a8763058c00e80272f650e0e1f5982085170facb1a40e781ce0e6a0a2d09916f9039e0a28163047220d414580e728360edc1c183b10cfa1a0c5768ac914fa28d40ff855f206d0ec60b1828b01ce08e441a80bd078210845648ab90abe0ec483043c182c60a2c0738239106a031c1e08f4a8d9710a456e464195da10a45644383876e051405e84210706133436588311e9a031c320483188ca11ac7a380c71df10e0ea0d81630516039c1c18239106e0fbc74a904f20e20eec05e8239084a108c98492610e922b742fb90368d9748bc0ec89ca876f0514a0d81630516039c1c18239106a0edc1e0c55f15910ede0b1828b07de02f42109061209e0f041db8efd0196410a1dbc46720860a344d290728763119c77e4145828a506c1cdc23907de3ca219dc7590a2105160b1823907de05141458f28828b08e441a80e70289086e6dd8a7501ca27320a2cac901d629f2073c41f0a1502f611c821b017a3e9c1cd816301ce02f419d828b028a31ac6f38239083e2aac53891690f62415c07280eb13922e5c54e40bd843631ac11c80bd0d960dbe1d88aad104e2a9a05ec36f01ce1d942128423125e0dbc2bb80e72cc21d1c19d81450736058c6358de70472127420f80270fd21e6c0af8831076e02f48ff43b7a09605a480f40bd82c6009c24e815f083e045c1db90fb017a4ae2418c83102ee3dfc0b78f569063412c80f81731e891b2e10d8c6b04721ace1d88aa0876f058c013849d02b6107c08b90c9212629bc07289c686df039c3a3833b028a0e6c0b18c6b1bce127c20f84970fda1f9c697879b076e0a14365433b828a039c1cd8163003a009c19d421b828a039c1cd8163003a009c10d833b82162e5c081421b98d60cec10d8a711556039c1cd81631bce08e4212841f08460a2c64a83bb24c21d2c54e855f0d650cee073839b02c6379c24e87470f2a47cc3f383031f95086e073839b02c6379c24e841f003a009c0a2833b172e1614085821b0736058c00e8145004e039c19d8b97021612742c2841f15022b341bd80eb2096415c2ad8ae519e2435219dc33b0736058c0738145003a009c081828b1bce107c10dc21b22d10a2e24e841f084616143a5850e843708e41cd8383028a058c6358de7083e45041e0821b0516441219dc39b03b2276217acae503a2286a122d0d9106a20dc5704145a836039e63582391e520cec1cd883105ea2a541b48c63004e058c24e815f0472107c5fe886923b228640a28e3d23e6039c3a9824485eb0cec63194a105ea3ab416a875323e50cee63582391e5231ac5548c6306762cb48f9874f0ea62a8c1b786630c92494217acc630736058c20f801d004e0bd408587511d3a47ca631c23918d63e3c553823918d63e3c95a823918d63e3c57e4245883e108c631824481cf0e6c0b18425083e0074211802701ce15dc3e88a7f02162b2c0758e2a90d30e6c0b18de7083e007401387ed01ce15dc53f810b159603ac82548318736058c6358de7047200740138dff1f1e21a473e88310f363f347fb810b1d5a2bf273ec23918d637fc964486990d24dca6ffcc6b0472109421192611bfe39f49448aa9252a2aaa73ec39b02c6379c24e841f003a009c7e68751021616043f683a1014a086a6ffc423084a49843d0839b02c6379c20f801d004e33c48e994a1073a3fdc3f183a1021602943654db19e5208e219dcc6b04720cec7944cf1893a009c0af938d02b520c69658831104a2c2219dc6451bfe0dbc17a87530736058c00e833b014a0ecc17d433b804e0e6c0b1849d1bce3f340af841f1b610bd66f38fcd073631ac11c82f51cfa1fb217ac2d50ea647cc0138163093e00a400e82f5155a208c5508577020a33c49d742f585aa1d4c8f9802702c600744348577020a0cec17a436f8736058c6358239003a009c1b7810b0ea245442bb915f107a20ec570515f883e2a844118e9d1d4245f455651518736058c00e8027021640c63a8841f084614221b7c39b18d6379c20f84231d5a29c4194873906de1fb41b18e8d1332233465b932d15390dbe11c8c6b07362cb41b78aad10462a842bb8a9d01d6107c82a436f8f2a1d9c0b1849d084a107c21180270fa24c5c3a88a9d0b0203ac8ec904b02b60dbc8e98a849d5b08e420f8423104a20eca098ead1bce1fb41cd8163083e00748188de70fda0e6c0b190db893a009cab450d5883e058c00e9031a3821b2a756c39b02c608e424e841f0b023ab481883f7209540c60b1849d083e009c81891d902b6474c864909314de03ac544509386d2424a864ca0701d62832756c49d02c61604212841f0846009c3f18ead20621d9c8ec92610fa2056c71e8a17028a) (ReplayFast.packedGroup 6 0x2a549358a7e847b08f493f94029bff0cac1e2836b1bf532ce3228133102e109421091cb0ce21b3455a8cb30ff1379e1e2836b07f1370e1e598169b77118c7114db195da194c57542bb8576195c3348af4949327f433489f687ab0f54c09403d807a2922697c4a12a7103061ef80c086df16f41b74b43806a2d0a677c69d19dd343639b8d0c996f1d1465b4bf788462fda681c32b2c1d2f163348bc498370afc60d4cdd851a575264ac3272539224e3b3889298d7018c8174c69890260b2631c3811a053046414979297fb14f4b454937806e24da5f6c4b5307d0dde01d842c869f0ddc1a74be9857a597a5dac48119b916ae27085aa973312f45f641b79cc606da5cbc3df2d612b0e04d8e6c82671ea40994ab385a63c1a402d6f51009229e01888a6914b02544524a99850e370a530c4bd2e3d292613a91529393105ca8d4987a0fa425a4adc0312cd524de13d92da925f00cc99248d182ca4cd245ec1812d0921a609980e715560afc11c813315ca039c555901515fe127c24b84210de249bc578833b1472197c1628a5503fa439c33b9596867710942109818826708e419d813321011ece0af8b7c8577109421086450cae18fc57b4133899a0cec09982e701ce02f411c8425003a008c21087b307be0aec55d8afd11a2104419f834124fa275c047866b00e621a453491cd0d1a5c82434c33b026608e417387b307be104419b8a7f0682275c073833f24fa0c8420783630422386411e93e1117a5124466886913f923460998775893e00a4300c2bf26050aee099823905ce0cec3d983df01ce1ccc4168ab911a224bc2068363057628d4199866d0eea265c47186010cba3fea300c239058a4f6470c925f14fa180454942bb826608e4173833b0f660f7c0738733105a2ae4468892f081a127c01482bb1f6924be212842106824a6c4ea95610422084c7fd91cd15e9234611c882d02660b9c19d87b307be039c207841106c60d0419b929b13aa29f4336927b1d1a4f844cc83ab119a418c434c0e51b891ece582882d16010cee19d830102660d0c3b282e7017a109421087b322721034186831307be0f64997931728362a0c54c86430e621d241b88bbb246a21a23d9c33b099a1eca44ed2eb1462288c1008a1e90d32c0451d8afb15e62a0c356832503fe22723d9c33b060204cc17380bd0f662fa45dd47b382660d0c5da80c902660cec1a18bb5058e1d9405e809b18d20d8c24f84970842031432e82c52486191481e8c63060202f4a0d87b310d210a455c8a451c4628a435681fd1ed521a65318a3114960d5453c47b39456297c5238a7506ab0c9470c433b82660d0c17382390f662ed4163813311a21d2c5d58645172e0cec1a1823905ce1ecc5da876507be103405e809b18d20d8c2128421125e0d544ad940b182221a4a308689239a24dc41989d5146a299c1938e1892b708e409982e70f660d0c1ef840d11a22e5c3a5892f08461094930849f005200740138103182209ba49bc9cf064e2982497c423084a1d2c930849f00520e9413748d184720cec559813306860b9c3d98bb50eca0f7c20680bd013631a4a5180bd0472190441986cb8d962b0a19dc0bd02660d0c11c82e70f662ed404d83df0eca127c24e8423092e108419d924317be1e0433b871317ca203c2d986f102320a9a19dc13306865d5c11c82e70f660f7c206801d004e0cec1aa83a7020a2e021aaca77106629f219dc2dd02660d0c11c82e70f662ed43b283df081a02f404d8c69093a0074013857f02120cec56189cf15c203a41aa8e950f6227c46088869294640e41008adc86ab41cc35686ff15ba19f4838433b85ba0074013810910662b2446889d48267039c11c8133154220cc55341339b62039c19d8a710266133454d413381ce0b9c556920d153e0c0454e80bd08522a8c1aa87492646289cb298325139201cc099433ba83636c2080c41f084604042bc833a91a31564074906490d329244198a508f672c044198ae88ebf15442884601866e0f641c8840c8183127c24e831707b2030228ec41f0846261a173c23905ce1fcca14882110362c0a173c0bd0472147443483010c02506c3af8a810e8a490c5f4864515e210a41738abc8ebf08e443483010c021cf440d851d017a490c5f486450c822ae4173d2350cee0b9a300cacd10362b22173c7f3092e127c376823905ce2bc457f8a8114722be40ff86d321d50b9e3af881b0f1229f45768a3515ea0b3419281ff0baa2344a978ad709a621ac465895b05ce1ecc30048d194fa139c00e802702122754074903490d321a440d881d15c121a657f882715c920c622291868f571114569451d81ce08e4555881b154d039e11c80e70fe63e9a1e0cacd08522bc2073c23907de039c794439baa5e2b62167d261152d09163aa861a81cf039c5848239084a108c210839b06aa1d249378a3924c22be41228aff0656084c54b87610ca64834b2982cf078a2b644ec811111ae22ec11e84cd1e7d0e6e07380bd04722bc41228301159a10a42668abc8603107c00e8423004e2e5c3a5975707820cf4a1f40e78472091441880e7073621a41808239106a02f421284211f4e2b245768641241a473439e8ab915ae2bd491a876309a6482c2ea8a35283629f416681ff1732232c468886b129e1eac3004301847220d41f78425084610841aa874924de)))) (q (q (ReplayFast.packedGroup 6 0x1fdc5148abb093e109424b842101fa021c3819299080e2adc10c864f0de2297436a91328e071fdc07e8a2915762ae4659884b15360cbc4218abd0e66205c21284230c8a1dc44d192730e06329c30692611bce2a1a653cab90fee28a455d8cb310862af44258a9b0e660cbc40b86450ee2266446687032072328c53980e306fa0ba2381cabb0e660cbc3228771133e26143818ab881fb28a455d8ab90fee32cc4258a9b065e210c55e8733102e272c07e8aaf194e19143b8899f130a380c381cab50d5a1c0a701ca2915762ae43fb8cb310862af4399884b15360cbc40b86450ee2266449d899711c616f421284230eaa4984543878f06d6586c1e292bb0f7a074cabc86ab20723ab2653cabd0e662ae4212841f08424a6455b864f0ee2265c4b08ca7048a2ad2653c421084a4a6455b92a52d5a297207ec9cb15362af440b8abb1572127c27394fd133e26644c288cd2a9629cc07e8ab50d861ab4381865b23491c0e55c86450d0a40bc366870281fb007401387572be253c465380fc996708e441d8a9b058e0cfc9384a2994522afc423813325b62af2514c7f7068e28a455e8bb7909a47fa514c497093e1fdc19d87f30dda2ae455b86d30f5219fc55a86c30d5a46aa3fbcab914521fdc55d8bb7157a04cc40b8853108e2a6c55f8789079632cc91f8ab70ca6605a659c7f715762edc55e813310a62a6c4238abf07961e245148ab90656205c7018dfb11ea4adc96187f914ba1b4c6598ab69c072ae45148bb7157a1fdc55d813310a62a6c4238abf0f120f2c3bb8e351c0629ca71ac32b0266205c20f84230e7e0df46fd8e5f11f21544467850905d213bc5574bb78fee2aec55c849f0052213411c92db157e20a454d83430cba2edc13847f794522ae43b686690fee1a3c55a8e35157a457c11c883b10422a6c55f83df2442603c539515f9572205c4219617157e48fc4cb915f156d38d655a8ab90cd220b4a0186ad133e261438347f794522ae49848e350fee2a6c4c188511336500c55e5309957208e40998821157a2afc954c74f0ff7026c8f947f7957228a4334849d0846009c21088171c6a2a6c428884b157a2afca018997256e4b0c52e82bf07b617342918ab11dce29143fd8a0b016e1fdc0e284092d3a4aa23fdc3d70b261fea773c6b10e0d38d640b8a2906662ae433484250846026c9848abd0e9e210c55f83cb11fe268c93983f91dce317439787c91c6a40e45394ee79572127c24b87692b6641f477386d3156d38d61b1874f06ca0de45438a450d8238d247fc7710e6e23fc557530987de205c199876d15721094014801d0846008c01387a928063be442b8999134623349398dff150e1e8493090370eaa29cc557837d2a4e377465b83c9148a0f0c505839f06c125be20f84230eaa25ba981cacb157610a457752db8e8e4b568f992cd8606537233dc425084219ea965c30b2c094b2616a87530e5d29061bc8a40a56b2bccc0e8a8ea53b163456b4e5784ae2a4a359ce5715422aa441c8aa686df0dbc3595289884a108c3e592890e5d192639a86490ee14a6e00e802726fd48362128423081e4a2494a872f0606483294ac30b062e1022944c49d004e1e6c3e4815f1ea94a0e941882710422b8a941d42515c123fe20f842311fd14463a885108afb1d448f94511883e108c2be8510a4d729f40fc8a50a4bf1094211909719261da491f874f24c94946410883915d148fe212842120c218ea73ed23f1cfa2c0291fc6d90dc22bd24acc3dd02322562906c30d081147868738f9f25d60eac6db51dba2065a5c88e517da1ce43ac31190de8a5716242c8858d143614ac56c515f92c21b4c4c55153883e108c3ac8508a2a32b343568ac8a28314245605139a07a27fa882c49f29e21b0a3afc133102e127c20f84230d561b0c306875f0e1143fe5528a7b15ea0df46fd50fb8e0e23f435586cd18c220527fdc7391ff543660858b7ca1ab0eac7834a499492277a85acaff14fa0df455350978cae28cc57a866915ed3f4e71e8fd285770aec32b8a32a12741cc0ff8a7d0d5a2a02839ca390d5a28d2831c6ad15d5418624f801d0046125c0138421209f36746b586eca09719f48ea503d8052007401180270ca21ab44fb5039884a107ca765037884a108c16a96ca996b169c65a4f4d94860df451f4e3d9c7a43fa77cc7650ece215a779cef315fa3bcc57a864915d92f6e77c8af5154e2bf45768bdb14f93be67798ef91e993bce77986470c9e2bba33fc67f23a940be2128421237d19ee10e867b0c7d407e20f84210caa46748b39183232a605422284490b2e030cbd25015893a108c24b84210a46149c09185b69ff70ca4af28c528a57108c21081230a553fde24e80272d0e05827ebc425083e1cc4399873b0c2a2bba7e6c73f0e6629fa7d3c071090d2f6e3248bda9f1f15648c94f7f821e48c455b866115ed38fe10c8e3e9eaf00a400e8023004e2bbc53c865118ca038c5be434d8f1e0f141b5834c9bc32c0c6f08af09e9b2bc45518aef17b629e27a5c0e702662aaa173c13305ce2c22046c08d304932167a38a55190a29427a3d0b51e8b1ac43578af09e7f1c4c4074f07893e107c77ec6c702813be635691a49d5b04cc40b8abb150e29cc1b88c64940f28241b88a069d1b163c56d423d866608f273ec6d515f539b63698a649c7b0df41b58a6e9c33) (q (ReplayFast.packedGroup 6 0x454794828b06c60d841be832929ae31944cc89a3127649cc1cd8ddf06990e6e1b185e9093e107c0a086ab0d8e0a3c384944d1f2d0d36a6b89991276265c4718c6501c60b74212841f08420e6c30e875514be473434682bd1946273410d81d313da28342d38b93069a2a221cdc42508461aac306875f0e0649843c78a8886fb109420f8aab154e2a74333875529ae31944cc80e3127618743af861a86c30a2c1b18061047a03f408a8f290e8a0d841be8aa9154e199c6298c65133213bc075893b2c361c244f48a850d620e7c521437d80c208f407e811505160d843a283631e52107c191837d15fa314c4cc88cd12760ba464a8cb701c613bc4ea89f72c361c2454986ab073e05045288645250e28d420683cf19450df611e832300c203f408a828b06c20d8c79482dd0736199cbf2840d18a631941e483c5133213bc07480eb12761c24358837d0e1a0f0c1cf96af13c50f0e52d83c314111c3651e83c314090e6e191874506c60e6c4eb870d11f223dc467893b05d232dc27789fd2c361c2454a839f0a391c366ef83f914d20f2450c83c38b4e4e2a1cdc3230e8a0b74aa580e9119a24b470c88f70abe074c6ef89fd143229a42d38b928707021c8ac437d938627041cf89c686c30d8c7948aff1606199c3b78c65134603a4075927313b227fc1948aab06c60b74bf2895707922a5c50d839f2b060e0a145c061047a03f408a8f291e9617a4212842305160df457f8b031556199c1e194d706ca0dec4cb8a9713fe231492d87a124c2095c1b0875514d6286c56683c703a627643868c5707351c362c481b527d21b3414d437d822a3ca43868aa906fa37d23dfc41f08465a9a386cf4b05ba17a4212842307860df41c48e3d154e27a493086670eaa535c54e899f1332261449484230842173c2e68523237a4fa454f80e30d9a34343dd87008787173c2109143228a119c2328f1918ca031ca268f808517018411e80fd022a127c363828b09ea452c1e1851d95fa1ac452944f585ba0e1c7a643c380c208f407e81150516127c3638f29084a107c0148421078605043468407a39a09aa1e1c42508420f0c32286550cce0f9694c8af48787127c363914b084a535c6328999119a08343aa83c30d622a9c20690fd079f0af453343c381c61cfc24f8029148e32544e18ca305ff0af4135428b9e522bfc5818aab14aa0cbc33383791bba5f9487e8a39078e0af45354115909604cc581884b0266127c0e686c705fe2f94145811514350bfe20f8c60822b0ca457f8667093e10942c485a115b204544988acd0eaa08320e6c84b02660f7c162944923f23e144ff8cf113b20734c0f8a1a853312741e1423d892e101c09983cf080e04cc3b3823d05320bfc5384299847a101c1f28a7f080e08f41f28a7d00c2199c14c43e582661d9c17fc425083e108481b87570ffa53c430d83070672261a14cc4070266205c19787330ee2267c4c2823d10ba018420f8a7d05fe0a6427a8e3d07ca173487d44f58f7e0b0c87e42ff94fa127c3638a3f0d620e048a542998266205c19787330ee217a421082730532288c16190e7049a01040028087116e271443f81d9013e279405190f8853329f44d19273132e231421284211bfe29bc12b8a5904220f1c14c91c90d9a18ec87f423d880e04cc40b806108420d8c28e8a7d1f9a29c453f8667065e1dc44d192730e1a13d45118f071bf6103417f8a59047a0ae4233911289eb04cc40b8a7d0cce0cbc3b88999127624a44cb88e3084a108c3e0878f14de49843aa8a7509ea0d8c0998817093e1c242af89e5073e1b1c8d2470d8266205c53e806114fe199c7e6832f0ee2266449d8929133e26144cb88e306c6109421187bf0f821e3c53792610eaa1c1c27aca750f1e29bc38686b10f5e28fc27a82c3073e038c4f28ca304351f061b18133102e109420f87030d561ac451f861d0eaa29d4aa789e5073e0d3453747bf94fe04cc40b842508421a348e6840d14b114763b390370f421472381c733065e53143b8440d8e660cbc7258770880f1d9c54090370f42101c206851da6e240e2206c757084a107c20694f10c360ce4346440d8ece40dc7a587fd084a1084321830729e1101e19b83df0eae127c2128407081a0e941064407892e0f3e42584ce87871d541e74345951210a4547433593da10a44f941718e9e47ca07ec497099d018624b84cf15721fdc5148abb01fa2afc410823902e20cbc19a83291536272c53988510a3a018455e8aaf0236046455889bd141505c655d8ab9157e208411c8407005200740118027068a2a6c1638851067e2af439987890ee2265c4cc88e3256e24ec9618a5d07b610241b187bf0f7a1ac45228b1107260eac5438ead07860f440b892ba868b2aec55c8abf104208e420383ef10ae23fc4cb89a312c249cc1a283630e061f0453947038e062a1c3cd8363157e127c014801d0046125c013837b06f20f0c522857b04ae37cc3798a5d156a40bc4af8ab68e070d941b38a731bc629121a2c3cb10420fe207ecab90fee28a455d84070052007401180271966205c421884b157a2a6c399832f0ee2265c4cc89a311c62334939870301fa0c241828339068a29cc4e5837d1b8a074c0728a0b0786169c65a81c7150e050c3c783c525751c0e16182bd148a29741c08dde880f109421086450c9e4a6455b40fd9572) (ReplayFast.packedGroup 6 0x2c441a78393004e12740af84030846191494b831d1816040c0a2841f0e3d0d3e1c98027093a0eac0af8425083e18740a087550c8a05161a781448cab215c202849f083e125c36381410cea1bb49e285919c7e030c60e451d8a3a2c0a106c10f01ce045442a88570202018424f84250caa164438c820d06c30b5440b849d075657e41b0814506fa0d3e1a787330e6e2b3232ac425083e1c4483e861a8b23043c073811510ae10141fe88170202018424f849d084a108c013859107562c441c9815f0f4e1cbc2e9c7310eaa05141be834e828b0074013810b093a16140a289fc869f0e4c1d5834f14ea2a0453789e50ede157c2e9434f87560074013810b093a16141c9815f06c63194a6b8329132e266447188cd1276195465b821b1b662a245668959069e432232ac9e713da27fc277961a8b23043c073811510ae0d8c40b8101093e1274212801d0846009c783820b0c8a40e410687551e860e542c2810b014a15e486d8b7d13ee27f44ef8ddd13c915e65238a53147e27840758c64873728e451d8a1f144628d43c486b130510a2e210823da21a119c7894115821e0404212841f0e9e08f2087c10101ce109420f823905ce1d3c8bd809b022a0b1c19f8411081e0c5c087411581ce026c08082e70e9e109420f861b047245ec173849f092e108483e8115081e0afc37996df130d04563a78425083e043e628861c8203039c0808579073615e414580c70186032c030810f0202039c20f801d0846008c24b80270842133c2e6903106c2142c284962310ae164434781151322021c9978c1728821024b39818d0389164624f90310d86139c21090f9234a3d1cb8383fa8af3040407384970af10a2e08080e7092e0a2c2bcc4cf081b15dc2e782e687cb1084b9043d79d6e119c6eb428b8202039c1cd828b0202039c030842120625c8442b868f0d0a0cfc10e824885170404073839b20620a2c42b43cf913a439a1cdd03105cd0d169418b0524a22c0219ac6b310b608e2087c4250842191491c810f1efe48c494c8661146d0bf617e8ae91d1a287217ec2fd1422163450742fd8b22164c56842f3946e3194511428b893e1b0c16382c519261a3c64291a4826b127424b90150b6104060738bbb2606018424f84970c820df44108101026a433419783cb05161b34ad986f305e610a4c19899713324adc46687f90f0e1e441e1834514ea095c8db8a4685e70f2c1978821158a1dbc4cb92b70ff24ad43c382570786292c53c83792fc90a2e0738bbb260601843208821047204d442d837d0846108408a923f0b9e1734291828b0852407c575428b88422b1c56086d3088a463a09ac10101ce2eec98180610c82208411c849710a2133a08ac68f205e1a12080c0e717764c0c030864106fa127c24b86c3078204043768685234a1ab457586d3234d0406981806107821ccc0738bbb0f121904410823910ae48fc347833f058e40bc366932f08120d8c0808ac50d5a1ef44d789a913364adcc1982fd2a9904061e087330f121904410837d0ede265c4cc92b7127655343de8e4d07ae321419a969d0761039e030811505160404320930301fa04d41e08133105a212c866839b065e039c17986408737190424f86c30cce3c2c19783cf134649cc4cf8985093e1b0c8d28641190a1ab46f3839b068a095c53143cf9bc23f5c3b8439b8e0e1c1436a906315f10bce04d86670ece109421184210c761b343fe82f2826b03f408a810126060184320866705161d9c21284230d1e1a1481786cd026a205c42587fd219a0cbc04d82f38e5e1cc447e41359e9604d41ef82c70821040624b8101099d049e56e81d114250406145811502023d2c1ef8135024e104209acf4b02660cfc19b868f2705040624f8029024e3db40804127822a127c14586c300c2107c21080cb2e421a3c1618c852bad040608a828b093e1b0c0308425083e00a421081012e42575c3478685024e32148e68cf923750406080841f003a008c09a808f216e049a09ac115093e0a2c36180610456091cbce92310b9e173480f8aee82030404093c817022a107c00e8423004e173c2e691530a1248f428588152882049c34786850c620e0a093c115093e0a2c3618061093a009c21097252e42031c0618087026a324c0e591a527065c1c0ad87bb1ead04064258061022a0a2c04d85bd09ce127c3618425083e0074011842102c6040485b8579247a1734b118815024e5c94b9080c7011e43e494c956d05e621f48d2921d20a22f6c2b44127822a1094011802708421a3c3428c170c6247340938249093e00a4061949f03890d8638c841f08460b762e785088517107c07e82dd051615f216ec0fd108608e416e811500c2190441d930285bb1d9c3ca83c3022a01841b082dd14f229c42148a75079e21141cd8238879f15f420f828a8787109421192c8873729f441c8a7686c30454981809b0af90b7616e8795022a018424e801d004e026c2be8641219a21145f2823910721b2c8ec97f7069a0e5c1d783ad02c2042c0528b7d06690d3624f95e30d8a1fb208ad2a902290a2e2bb8bd8847b1f6c30e411580c21094211823d05ba03f408a828b06c20d34565875524c225bc1dd434d86c20a2c1b18061047a03f408a8f29083e108c1be8c65069a038cae28acc86fb109421086450cda195433383e514690d36030823d01fa))) (q (ReplayFast.packedGroup 6 0x127424b90150b6228044f589ef0b1a3b0c76293170f361f24818825c83f7045407384cd093a020c4228497202a16c4231830103f63f6c1a28a0113d627dc4f7943d0d5e16348cf4345812e483424e8027072e1f740af95dc83f7025c08a80e7090a19140418845102e133423195b709ce379438881fb25122e3c1b183a9075a15e20fdc11501ce1334231849d0106211424b90150b6228044f589ef13c2163416291188107045407384cd04720d143fd81fb022a039c04184cd04721acc1a2879517ca0f7c18087e30816103c20180c906fe1b2c7b341fb822a039c26682390d660c0424f802903f5020e08a80e7099a08e43598301093e00a40a2808303f71fb469e9380828b109420f8fa28107045407384cd04721acc1a2879507be0c042128423028a0b5c930839726c615f4041840b17ce497cb8384031efa292a0a2c11501ce133411c86b30602127c01492ab04720d143ca86b307be1fa420587190ea2497c6f282470d96439a08ad6030e8e4b540a28425022a1d9421187470f020c0c3e8903104720c041b784cd03f5051608a87470eca10942118497109a1f743e584cf0606118c38f8782822b051442681150602396c1cd83d121fa1274013870302be125c26790150b62118c2068a0113d64af44f7440d830205a485343d1822a1c0c1bec301093e00a41be826e87371d1c1808145109a125c2678615022a1c0c3b287c909ea0f0c18187830d060e6c1be889d07ae394a1cdc747028a213424b84cf0f9213d400e83030f061214188849d083e108c01385810a1e04fca1a41458602528c0a2434d8436408c0b4904c828b1d1ca0d92bf06021fb411c8e5b028a15ec3334145883e007421180270206143c6f284cd0289045608a91ff0602026c27a81150f0e03140648e5b0e061d1c24e8497102e21343e484cf08c6388c3c190150c8a19dc2d8839b069a2b845468adf07a2605a1cdc49d092e40542d88ae9069b3e4c2e08f94822b032c1808e5b069a08e43f68115081a0dba1a6c49f093a107c24b884d0ef6350c26741158602396c11c836f06021fb411c802706920cf400e8109018a032c72d849f092e108426685c90af601840a2972f19760454937821b0dda276c3fa906c8603127c014834d099a039c3a3884d0e0608e4180839b23e61c241a181450d8209ba384c34d099a2edc073439b869a1334073884d11a50d363848795069a4b3427a434d873608e43848767093e109424b86b3013605c49ba8c5106990e6e384876707351c2638487c70fa61c3427a83030f061c243e3870d09ea125c26784630fb21c7e2428711893a125c80a85b120620c0c188801d027e432c75d8ec329b638ba386c4970e121f6c24e8335202a16c404d8c5d063a3b1417e9295018a5fb2384c239068a199c11c4615884a107c33e8614848f127c014824706f91c0e16b879b09e91b2e1c08e371139199eb01836e8cab27c44e781d91541174e16482a52395164664989e513ee27f44ef8db713c6535c93f8bc489eb1d943a3931688070eb4af143d7a13e2a145208a6e810708e43f686b30106103a1c0c425083e5b0a1bec3b523710de610d904d030241921b4c37913ca0da4537437986f60d944f34367864e368a1b0d17915d90d3e24e84970ffe16c2145c0e700c21d1c3a483c084af28bc516858f1405091e15c8270841b083455584f514e108361068a8106f22952106c3811e9907eea51814580c243343208829177504564fb89e910522802087c6ad158a157c88b410186f632da073c10f01ce018400e8023022a083412b81010d1a051442b81fb011e0a2a0a2c257020241f40a2810f083e0d3cb77410184ae083408a810f02020184212841f0cea0d8412394f106ce1d3c30e87d90f7e0df41cdc09b18b90df6043801d004e04243ec876b0842031c0d38b8f1bb239ca1b3c10104ae125c24f80e70cea1bb41068145021e00a442b859104d50d86106828b00c1030618680c084af0514080849f083e095c77e434faafa317212bc41f084a5424080420d821e026c0a2849f041a1b1c62e802905fe01842108c3b20fa032c1eb420d841a039c080810f069e026c0a2881700c2127c2128423092e095c50f8a37147628d43ab84f320fa1a34397836110ae28e415f86b10de6288436c91aa86c31e1c1be8a35102e1e6c5128361057e0f54510436187a2287c21284210592289c8e5832f06ce1b34aff83f8869f109420f82c72d86215a12bc41f143e28dc511814106fa5bbc51c8387073508360a2810f0202039c24f841f005208ac0a096ef1636215a0a2c101084a107c0a2874f17fd051608a810f01ce127c0148857028a31b41604145822a039c087885710aa0b1410681450202018424f849d003a008c24b802708421a340fd808f130e1bcc9978b11069e04241b0858504ae100c49585cd2e56563c50689dd0abe286a201c0b71b3d095e24e802704ae057a1b0c5cf23790d3e162840906064a5424f849d084a108c3aa8c5f0e5d083618389b283f7127c21284970842392498a86f32e510516073810f10ae0b1408a806107ca051419f81fb0581051642b82c5093e00a400e8023011e39249409314822b043c40b810101ce018424f849d084a107c013811510ae21541fe8405041a19541d58b1107260d840af87a7028a174c30d41458756007440b840507fa) (q (ReplayFast.packedGroup 6 0xde417b436f93da086c4e080e913c90bde3ba8083093a15fc88b41c982a20f7c3ba839b05fa020c24e857f093e00a41c897a701f20aec0738775010612742bf815107be0e6c17e839108120cdc19f84850106127c363849d0afe039c231836f05ee07248cb914520ca226479542f794aa53bc51c41c98106127c3639081093a15fc0e48ac9148e1ac488e41c985ee1eec0e4439b8eea05441ef849f00520074013931507360e9c1d4935d02150ea63ba849f02a20f7c98a839b074e00a4bd343a7803a009c58883ab02150e6e15d860501cd0e461d591bc869b275435689d0862b00a458d42bb82a2127c0148601254103e624f80290c0203e418a815107be020c24e801d0046009c21092c1081e4c54204884b05fa0c1c19b833f0afe35ac15d81fb237a1274212841f0846009c0a090e70eb636dc930815f190107ee20f8141079d03e60a8841f08420d340fd80f9026621240738089090d03e61a6849f0052007401380f92f52042a07cc34d03f60c54041849d003a03e41d2839109e6161405289ff28b62bc46428967204e33a21a6c151069a212c9218300869b4de41a641c98ab213bc5718a7718a60ca40e4960c869b020c1a6837986f22b344ff855b15c90d360a88315069a2124041849d0afe107c1cd814101060454578970723610e6e0a88315069a2124041849d0afe0e6c772903d022a46c21cdc315083e05040a8834d1092020c24e857f022a42647cf43799d2a47bc4f6434d87be020c11c908125422eac4348f3e862b020c18a8327893e0b14363431582a2020c24f92a101ce573c18a82890d8d0c560a892a101ce118c1ef8083093e127400e80270d861b1c58881cd0afe0b9c18a81090216435498a43158bd23e7c74842e796221274212801d004e108484b863f060e102486a839302161ecc524415181060b9c0a888530603133407342fd803a009c08481fb264d0bde713906a82a3125c0a884ce84bb0c249a441a39b6228c20a8c15101060b9c42a849d0afe068c0fd8343093e107c12e95e90f06350c91f8eef0e92022c063979d15da28c4575865323c109760418463034607ec1a1876505ce19f424286830eee0be40fd825d0106127c24e836f113a36dc1c9821b0f4e38bc98b425d874e0eac44e836e83f7007401392e683471d94173849f093a107c00e80270842022409d8d6f090e0c443bb93170f4e0e441ca810a82a3020c24e846305ce215424f841f0846008c24b842102a202245ef85b91c924d0c24385b105fa4c5405d86450cfa0b1406481f30d9232147d04151810612742bf846305ce21541a1815103f6069c0d180c91fee0f6420441fb803a009c79c415181060b9c42a8343093e0074013810505ee05441ee8409058e0b1406486c7294622747ed8c851ed50546013801d020a12740ad815105ee0d320a8c9dd138207544f54115884a108477992991925020e01381fb0ea61d4400e8421084605445ef8109022a039c26690150106148c400852702460c6418a88450faa1f5c24f802904ba069c05f80c901464d3212ec027003a04241bc89dd0caa07544e04151822a039c0fd875101061f543eb875308c6107c00e8027084205440848327018e121c322830101460de44f589fd13de27044f2825d13d90c0619380c7004e07ec3a98751003a0544084811501ce020c3ea846306020dbe7869035299e438a180c01d03f61d3c3a983270192031c013875102a2042408a80e7099a020c3eb8301113a0dbc624837d0bfa0dfe798812d20d50df656e81df15450dbe4e289c304022742193c02703f61d4c3a8801d02a2042408a80e701061f543eb874f08c600a401181a71b0a27b44f589f713fa27bc32889c113ca196c12ec111064e03a449885c120c9054608a80e703f61d4404187530e9e118c180849f084a107c24b842102520224243836f02a25f8c12e80c51fb60b0c7c88eed1e7a1a1c5a197c90c8509763eb829082a30dfc00e81fb0ea61d4404187d7022a039c04484cd04ba0dbc19a87d50e26008c013813b0b72042c0d280cd2a1a20541be815126d10dfe0fd874f0ea60c043a880830fae0454073808906de118c7ed807f1f323bb47b392eb04ee17f4627436f893e00a400e8027027616e49aa810b136242ca0fdc11501ce13340fd87fb06690d16210830f003a008c01381451ad63bcc76341fb8106045407384cd0602127c24e8425083e108c24b8845202a16c40fd923f1a86051477980c30116032c895971305fa3b1c3e5935e83f7045407384cd0106211480a84630602127c2128497084212140fd8163075e0dbc1a28fdb287a17a41bf82fd18365a1c3798307067e36fa1bfc11501ce118c1808fdb099a12740418845092e40542d8911886df127424b90150b6202fc064935f05fa44621a2c11501ce13340418845202a07ec242849d092e16c424f80291f2a0bf40a88c1b04e1097608a80e7099a12740418845092e40542d8846306020d049a185b908120bf40648fdb1f2907ee08a80e7090a19142668083108a118c0fd825d022a039c266849d0106211424b90150b620d1417e934306de1f2404d9317063a37c405f97ec86df020c422811501ce13342318425003a108c01390310e220414946821b1c661f2c1bc4345893a109421180271d863e5476280bf01921f2c98b935f228e1f240ad840c84bb) (ReplayFast.packedGroup 6 0x467c0b081af2159046628a84e70352043c04180f91e96054424f81c90d86127424b88470b76467c2c984cd177504468cf81b52019043e11f808301f23d2c0a8877b022203ec08c810f22a210a46008060821f0464088823f010603e47a581510ef6043c60080fc821f072407c8aed022203ec210823f01063d2c0a8842317be2b4c578811902521ddc3bd8497099a018470e813f0196030c2e69117223244347f0810f088e530208cc11101f6108411f808301f23d2c0a8842317be1ddc77c81c9102e0c4408c931703a22bc45698a13158a08f42668847137a2eea11ec1c9158a2b4c0418af101f23d2c24e8add069e15fc2c78f8e81f708fc04180f91e9605443bb849d083e108c284850f01f6173c2c141d18bfa020c07c8f4b047e05443bb8ef906224c5c08881190842108c5ef81290392321424e8425004e45442148061099a21641a7857f24c205840e882bb0146438c7b390e520fe1704bfc41d18106074417a4111810608fc07c8f4b02a21ddc77c842308420444291852706224c5c3ff85cd10b104460e48083190a08fc07c8f4b02a21ddc322829d155628e44ec8af115b20cac2fe8763022208f411d88bf058e397446c42c7884a108c1e583c5059e2c2211ec0831472054411f8211042629ac57c82b90cee08f214ec1c901060d3414e90730bfa1ab456b876302220b1a175c42508460f2c1e28b0124c22a4a163c0f9154e0cc40e48083190a08fc32282c714ce08441e38d031176397446b42c781f22a9c198823f02a2191415c8e75047a19dc57a8213047622ec46b83c51cad0a760e480831e8e321407c8aa315a61d8c088829d14c60ae411e846310c63dc405181d913e508f600e802308420184047823c853b020c07c8f4b047e05443bb8ef903922bb45188aa301364c5c322849708420a4c4c9829d0daa1b645758af30cee211c07e429d878e084419591871da2358414e81d329e50aee0e480832271068e0d1920b15ea197c519423f847e0a2e24f849d083e01846a18089099a072404186c32f3a072407c837d13a108fe0e4808301f23d2c40b801d0846008c210846301ce03f442385cd07ca48fc291808f0c3e517c14582bb0c82433411c8bbb0f1219ac6e1423983922b1c2148aea839308e40e4808301f23d2c24b87bf02a219f4b3142398392020c07c8f4b093e108c24b842102a219f4338806101fa211c2e686ed0a4608e456c8af915fe08fc58442bb893e125c3768421146a28ec5168a33047f1b4c4184239893e07240a88671092e020c07c8f4b0cfa03f442386ed0b9a598c03087771df2191440b823905ae4c5c3c3823f05762a745638dc3159d0aee1a584230842148c04180f91e96205c15d8afb154a2b541e589bb137a285416386d914c90b1e07c8aa527162e4c4e981d913e90aee21184210a46020c07c8f4b102e0aec54f8dc315b50aee20a8421088a461c8bf91810da612b4367855f0aae13bc4df8a0111b6229482f8877214a561c0c58f90847f108c2108523093e125c3768ac916022b5c57a8445137a461c8bf8a171cfa157c5338b9313ed08e624f81c902a2020c07c8f4b0cfa03f442387771df212743d3809b262d054604180f902a23d2a0e6c0f901063f4a0e4c08301f23d2c8ea815181ce04ce266885c824f07e453d40f981060734099815101fa08e442a83df08c603e424e841f003a125c0138421039208fc38987550576160c2858103253636d404497e32686121c2d98815058e0b1498a839305d640f409381d18d5a2b840e88a1685d70d8c24e802702b60074081812901c6160c24f86c30266215412486cd0c8a3f3409988170046125c21096bb05e602ec17583610e02260c4c0899b1276500c3de878f15290bae87090ef1e22420c7ec88ed2eb10b1e24e802702b6127c361801d0046125c64282c707062ee4b5d80ba858f205c16382bf2322361c2c842bb893e020c07c823f0eaa1b0c0a881c9039a04cc11c885507be00a415d8c85163600a415d849f2f4e102419f889d21d10aee16283ab237108fe04180f902a207240e6813301fa08e442a83df0ece118c273849d084a107c21192610a12143ca4b8583033606640b1809b136a4c5c3ff8f811f2a3d641ba81af058a4dac503423982a203e4041849f093a107c01484230e960d0c06085090a1e160c0cd8601081107360a880f90106127c24e849715ca0734581874b06862bfc07e975720a648cc424878303922be451c9015161216c4376867d150214ac3698af103fe43d20e6c0830eda0544840823910aa0f7c57f80f9093e107c00e802703922a0439c8329039a142c3df80e30d862bc4c19865b13323194466836305d607fc1008a3914aa0b1c19f91bb262a50d20e6c08301f20544572876d210207245408423084215440e68ad90a46162462989530b8d073607c84e70eda039c231849d02a2020c2c18163136a1544572908103922a0419487390ee626844aa85c70b12163c50d8385039a28e41638f70839b020c07c815103922a04194876d21021ce43b9899f130a22fc0738aff08c619a47cb848518363bb49a18a6b006a27645e2823f0e0e1c140fc86d12489072624e8e410b06454a0a8c0f9174e0c0207cc3ef010605441ef80f90c8a0aec3ba81c910960734208840f047204cc52a8337067e49f41b18b0324f62a020e4c0830392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40416e82f522750b7608082dd058e0834355862101fa018405e849f083e125c2668aed05ee211437682f522ed0bde57e82f30106294403080bd102e2a9c19a832f0f2a19241e1899714fa25841bd898b13ee46ec51a410185ba0b1c10686ab0106188403080bd102e107c57e8aed14a2175439a81010d0e28d475281c92c2e267c4a7860306c238dc3a991f3066904063668061017a205c24f8de314fa0ca4a6b8999119a46ec4fb82f701f25cc45cb857d154e040456442f781fa022c60e8be9154e073c50b42dd8d56018420f82f70da61b54881820d0c420d3415c82c50586298c53682dd0d0e28843ca83c3301e29621a6c20d0106188452b8a3d0ece1e5415e83c30d0e07ea17bc20d0d56188403080bd093e107c24b82f305ee45dc83087fd0de20f0c18082bd057207ea0e8c0fd093e127420f81d08603018420f910685ff0ae488342f78c420bd63438061093e107c24b916b0de20af488142cf80c2107c74e42c7859e0b1a179c061093e107c24b95b31d550b3e03080bd084a108c167840505ba2cb43e542dd81fa018405e84cd2de90b3e03080bd084a107c2118e7115861f2a163c621041a018405e849d083e009c64282c7059e072442e83ab02be160c850916f02d644e2167c0fd00c20b3c05e42c7990a03f403080bd058e0b3e1c98132858f1a1c07e808b093e00a41458c1d04e10a2e07e8061026602f2075c0fd00c202f41d28132810709cc04180eb05163d1c15dc41f00c245a2145c083041a09cc075862102e21a1c145827300c2127c20f802905fe4422145c273093e00a414582d704dd0a2e139849f00520bfc145429da71e0f0a145c061017a109420f84231ce242ec3e5823984ee43f2106c6211de505c603080bd084a107c2118ea71d4a45d43e5913b04ee439a075c49f0d89020e139849f01d61b1c075808300c202f43ed87c704e6127c20f8423092e43dcba3929702e20c2cad98eab1cb258140fc926b0da62a0a075c2730472020c1098061017a205c24f8425083e00a41c0861d20721cc414e9615133e22fc075820d04d60afc030841f278609dc88440eb853a0a2c075429d84e6018420f851d169a29fa145c061017a205c6ee96151502267c4c28ee681d7018405e881715fa31d453e4083810603f420f80eb047f1a040a040eb81060e0411f80fd00c202f440b8425083e28d451c8a370d620a2c8a5861d20721d5451182f3145660a4075878f13be2894266839510b90a2e1c08a39070e40e45114083847e09cc07e8061017a127c20f86c701061a047528ea718b9020e24f82730d8e5d1c51a862100c202f424f841f092e05c462e86ed010628ea12bc061017a1f6c20f8e891d16317211fc273047208f632290f68473191477241d18116350a07ec0fd0393018405e841f084245742e785cd22c6459425381c91e3e015c88180c9018a3e247fa802f039b05fc7a041c980c2107c087c0cb220503ee30e868881f339f45338e7d1cda29b2073c34d13b1020e3698eaa80c3107c211808301f23d2c07d810f0116039c07e85cf2966127c07d810f0116039c19d8497010603e47a580fd108e1bb42e785cd00c207240618421047219045dd86d3230e46848cc900f088a11242cb410f81f6127c0e480830d8603e47a5841f0846125c210810f00c2039c07e83e50676211c2e685cf0eee1bb4aeb85230a1208e432083c117761b4c35687ab230d043e266810e82a32be436a8a6a82330af4962410f81f6020c07c8f4b01fa21742318683051503ee11f80fb01fa1214212808301f23d2c0a88777084621649308119021e127c0e486c31df2127421091851d963cc498b81cd006a015c3ff857f233e465c253837903a24034062911c83a3058c24f802928ca42cc7cc41cd884a020c07c8f4b047e05443bb842301f62164930810f093e07243618ef9093a107c24b85090a1e3ba499881cd229503ee11e80fb03a108f604180f91e9605444238119047e19140e4881703a213340308bbb076219041e085cd0f120f549c583b683a3043c041849f03921b0c20f801d004610842668061011e575a08cc10f047e020c07c8f4b02a21ddc24f81c90d863be424e8425083e108c24b8421035204640e8885924c208f4291829d057628e4512825714560dac77185090a1e4cc48a5429d853a08f40e8810f010603e424f81c90d862a842c7919e85770cac212808301f23d2c11f81510eee108c0e8885924c2043c77c881701364c5c3c382bb058e0dac1678de70e76582a167c1c903ae2b72163c08303ae2b9215dc1d715190a7611f808301f23d2c0a88423084208f429184250eee074442c926103922b5c54f8ad9145a2b4c54583c906561f1211ec0f901063d2c0e88859035208fc0a887771df212742118497084216cc3ff852706224c5a0e8c08301f23d2c0a88847023206a4087823f0eee127c0e486c3093a107c211849703a214542dd919f0b260b7456741d1847e020c07c8f4b02a21ddc20f8423084217342e785232281046604180f91e9607242118421023207442e684cd0a4601842148ad283a304642738083093a15fc07c8f4b10b2043c11f81510eee127c0e486c31df2108c21091971d964c5c3ff852315b2156456841198352043c11f808301f23d2c0a88777093e0724361849d084a108c24b80270a2a046442c85b324c2) (ReplayFast.packedGroup 6 0x7407e8061093e107c33e86830d8628c4839916881cf00740738127abd2288a073c01d01fa018424f841f011a19fc16180e70d864422080c01d0e8e045408c878280530fbc00e80fd00c202f420f80291082022408a8119247e41840938ea502023aa2093c029084600743b28061017a10943e58c5d022a0464381841f2bd244dc12383688233018405e801d108203f424f841f092e19dc376916b01f20ae48814115803a1c0c7a14101834603e40458118811300743a387030eca03f403080bd0c2a1f1c12b86c107860f5a014c02905aa00743b2874d262e03f403080bd093e127420f8421011219f433b86c322ba3a6c74f9169004e32148b580eb020245943ff8c5f01f1040621184210b12148c08040eb80c2107c075910305720542080c2d5003a1d943a693170f0e2bd41758ad70c4e189428b851881d7018420f86ad22062bac15c86d514c503065708ae50d5a2b72044d5e9003900a601480228107068c8b34029803a1d9407e8061017a127c20f867d0d061ddc33b86c31d3a45a486b9317190a0d84849802715d645ac36a91030572298a013c061017a127c24b97d8804703f4030849f093a107c0878d42803b008c00e828a80470074014808304ae008c552802705aa0b5c53d83651521009e041802303922b7c0148061017a1f4c24e841f092e31748f9876b25e22bec56a858d1d45008e0148061004602f200ec02900c202f400e802700471da4011402780c202f400e88450052009c15f80f9059e0bcc62e402780c202f400e80290fb64a54011c2cf18b9007601480fd093e0c9c06086c301d6040408a801d2b9e425a00ec0c1093e00a403080bd0d8603ac08086c707be212c3b383270d5603f424e8425083e00740118027084218ec6b587fd06320c3c1839317058e15fc0938379047e415c10d808902710456060849f0052018405e86c301d6040436383df10961d9c193849d084a107c2108ea5022a18ec3fe9317058e15fc8b78379024f435498a82c0822b00a403080bd018203ac24f86c707be212c1938083084a108c57c8a7b022a0d8c1c48371262a27d45489261058e0b0208ac08315ee018405e8817005203040758a7b29ae266449d88cd06522be4399884b15be2bd424f86c302021b1c355841f1bfa44ec1748ac70756038c14c410180521aac04180fd00c202f440b842508461914306867324c22bdc57c8a7b15221e3c1b8982881d70cdc24f86c7074a4412060c0fd00c202f426688548053020c07e80eb018200a4340867b15ea293457586af057500a606080eb010603f4014867315ea28cc52681010d620e0457c410181fa19cc5268061083e40e409390dc8053030407580fd08c6018424f8425083e125c2108687020232148b08029278a472c08682b31ff100a624f842500521084203410181d60304a8e8029093e0a74075889d01821a1c21284210202174c075849f06290406030841f217503060758061017a109420f842103a23b9464980c102023a9c0fd8c850c7648fc3fe83c28203020c0758a4d15ea045406081711e8903ae07e8061017a1274212841f099a03ac0458485018e032c0808133028a491c42a857f07be0b9c8b3413381d603f4242808b00c2107c6499166820303ac06580fd090a022c2668061017a21741a2925f060103ae030841f220609cc04180c9018a03f42318061083e10848ae8f1f1f123fd4979973525250306030841f022a45d2041c1010182127c36380fd0182018405e808301d6441419b813281d7020c07580c181060b5403080bd02021f6c9658c5c8107040404181c90c42018405e849f083e125c3e987db059e31748f995b31d565bd407c82bf2529020e106820b0202020c07e849f084a107c00e80270d86030416e8089048a042216ec41f0842121c07e40c1893e1b0c07e8061017a0074013860d05ba0424266885d064e0eac060931485bb127c361896f00c202f420f885d064e440a11ec02f25165db2105d2ad0201020e080823d041a03f403080bd083e108c0418e2920b238ac62e820b099a127c361860d00c202f424e841f08462174ba88390810704041068061017a127c24e841f0846020c36186c7039221741c895c50afd020e10685110202018405e87db0fb2020c07e81a7014628fc52380e90c0a270a080c061083e04048b4420d820208fc106423d8c8a03f411e86570586573a11fc0fd00c2107c00e8027021613348b48061017a127420f8423058e14243ec8582841b040403080bd093e107c16e8e291c56416c62e823f04190b7620f810100c245a420f8423047e086c28782c7893e1d443aa86c28437086c1b7423f8c0a03f2106c20d0d85040608086ab010603f403080bd102e109420f82c715fa294481c8a7d047e195ca6b8999119a0e0430e8aff0eaa2b2416e8e4f18ca2754071860485bb2bfc53e8363216a0e2416291b913ed08fe07e841f047d0b1e08080fd083e108416386810116121a163c1010d560e0432b808301fa018405e8817058e133442e82bf058a294c50f8a3d0666084c38542c780c24bb2160c49d0afe0bf41c8420d81fa1334030849d083e0074013858302060a641bc91628203188410682c702020b0434382dc8583321407e8061017a022c161980d099a0b0442e42dd990a018405e841f220e07243954101858e08343108061083e)) (q (ReplayFast.packedGroup 6 0x18c443243d58d3a0f52295c4e10a45147613988d48a3317a41bb42b587d60ad20a4c14929c1145e747872e8a23150416744f5a156467427a91488a131d8c22844f58a920e12279c385034d0f0e1e1964489470b8c0c180f0893f5b54495449d8f8e215a24bd6510d85124641a81e688af131419c4449a5ea111e9e68160885f1a644c744258d4a263a211c5772e91054e0a9802a884304b40188e12883f21b45a144158a7a13049789344881b00d47c5440b8d3e562412b4407869a230a1f2c34b28710a7602d829c87af14b416743d58a8e0b3a1e8c2bf10b50f3e26282f4879704b47a4421b898a1a64ad9821a8787573416843c18a860b421dbc69f050e346a1d8c12d1f650eb62a182f48757130429e92f105ce1a8c0cc8cf52a510ea634c93f6874f14f417a439b8d4a0b9a1ccc4fd0a0a4cda10ac21512ba24d43144395a2420fdc87e438984ee1eec0c0939a870b0a041ab8f60870336940b0437d801e456a1bdc4c12b6a4bc21bcc12d1c250dd61cf82c886e304b4832436fa52e4fb21b5c18119ed0da601a80411e190d86a3988bc869f0a2446a4095812a541a1a6c4c105b90d16140919084db0d64136433d8ed21d9434541c983921bc219dc6110c120ce69bd82f4803b00747c64335803a5032199c01d1ad90cbe00e9646843f007410f4125803a0492194c01d175d0c9e00e9210862b007422b4301803a481a17fc01d0b490bf600e942a85f3007437542f7803a529a17ac01d26010bce00e945285d7007496e42e9803a557a173c01d2a890b7600e94b485a3007490942cf803a128a015c01d00550b1e2a485d925e907a60f4803c8437007434c92110436323c38a862b2b8e179a160c01d2e9d0aee073863e853b2634a0042078a0218441b940138026124445c8206853313bc2b1428ba7ae09ba12dd3bf2745095e34f8c30848f474cc1b4245803a0834a2991d282df05bc603423f87be2114a7a42358a7a172a117d2d30a060664986940f2f01089e0c493848437007434c84c519b6501a106c4c12609082e00e80d9009600aa0fdc69f04e1074616882d310bd073e3ac833905f1072610e867524d9068e0dc84af02ea51920b8d11702a303247c94145962a075c0e981cf163104f63aa93568273134483a9665176a59c492b97de826b14d44d640f5833254942a180f4824f00d42174121902e174207ac01d01b2011c0ad94c70396096c09040f181ea000c078411980b612aca3d800328cd045623b967f2c99040665d9021039503f6192865f2a6903e640b91fe81cf00741108227005503064209258817b00749b797dd1021020e0e3806480bf020c02f82811e25017e14082851ee2134405e828104e6030c073810100be03e424080fd01823f247de8fad2a86059c7f788771fce478cbaf94cd1fc614f47c140c1818241e40b38118818308d411780392a86519c43b8e391c76406c8f281771fde030207ed0bd1fbe40fc8448fc51fde269c88a852d2ebd03e607c85f52a8603f443f8167022a25d47ef903f2202269c8e384932445017e14080c304e6049c02f80f9046a08bc2fa954310fe21dc43d8975116e4794482933d2aba3f74737961f0181017e00e8357050239dc1439665008a2ed43aa93b10e3a1ca40f8931d00be04d4be1950325d104d600e84b50a9235b2099c01d096a1724251933925e25342093c281221904060738281017a13440618273008604041ab80d91e1e06340ac813d0352049c85e8fdf221e4444aa1817f0b825e1443e84e72616522c08241279fc2538444288792a8650bc860410189a204045da850301d6422c8868fe102334fc4bb5410189a203e401c85f501fa040404f910d022b21ec482887723ca5574bb58fdc820313440b380fda10e5b3484440f9a17a5b3c85d40eb82ce4232073c281050e4472060c4ab00b253848f481b3118d02f6140911a811b16b49b74089896611cc22d977508b1020e140911b050200a2030ce69096a3d8a014c237217d009e89582372185008ea18826a803b008c398801d01fa018420f80270d5618540448029022a046491f906101062bb45798aeb0da645dc0d182c32215020e044802900c2045408c9061247e009c011841f0be245dc17f80f88053008c39880fd003a009c3558615093a107c21180290a1e14240468083099a3ba2046c0230e6203f400e80270d5618540148c8501121d94030849f093a107c24b873b0e7e1ee45768af314f20b5419e931720a61e9c3768aeb07321b4c89f408980461cc407e801d004e1aac30a8061017a127420f8423108e2104014850f0a123ba4041873b0e7e29e2014c02300522bc43a08acc8053008c39e80288107008c5788743150100a639d8ac4804f007407e8061017a127c24b802701122104afe9060804f0184212841f084200a40448115023218ec0138082811300a424f86c3057500a607e904b0039009e00e80fd083e10840458683090d008e00e8061017a107c01480231082213c0448115155a2a9c5518119247e418455286d30c8e45da011c029003a1d9407e8061017a127c20f80230cfa1ddc33b86c31d3a45a498b8c85004e45ac0758aa710a621240608135202a2c0494e91648053007407e8061093e107c014832106560cb419181010266039c093833b011a19fc3638c8513aa27444e9864722e9049e093801c8267) (q (ReplayFast.packedGroup 6 0x3e447c48f372d7125be7768f971ece515c7c8496b81963dc24b0c4d120ea331cbc5862d12bf1a7c16895cd280d255625984d120ea11ec879895481af150c06b495d88fe5fdc09c49599dda3e242338f9092af12cc024808908e6331487984fb024a5fdc29249559d620c524a9cf8908d63bb237bc7f50ded254673484fd0265253e25d853d059d04f6be1813c928714f425a82d09277032c88b45e78506179a49ac8772a410a7e0f6829e81db060c007403d83565192007c2e3007603c40768429001e00f2498d0d7178e459a29dc78d0a750a7e319829f0451200e13b84ef030e21023e4c2a90bc6200a202c93f26c90d4e1408353306d0d6e3e48405032a0d6a496c3d52ffd24a630c944327cd24263aa833291ff070415792ce91fb0a4c212420b8a0e082c0f895ac8b53152416744539002263c37784a108a64f1a17cc5a905f1137e31784de91db18bc25e89272b521492471cf4909de3e4a469c4c10a3e18bc98c48d1859e14fc28787150eaa501a45cc27b2ba51dbe0248ca90d3e0a2445c82d127a6571c145470788ea331c383876e919f4eac07848cd8fb21e92464ceb122c9231e0f893068e6b4bcc0968734918b0c64b484209916e082208ed2e91e1e0a8408e476b84f209ec867445f8ed6117a0e5d4c308b5047608e81ca9187140cbc348b98092513c144869f05a24f4c9ea48ab8e2a49d2452c8610a4a152c0ad489d90f22284b499520913706ac09a47a58d3e3c723c8c04b273a5c143c847a38f461e92431c61310c5226627f852490d31c8c9da486783e209aa432c4ff291d218ea1b85848f5b1fcc98240ff81fe12f423a8cc70f5903fe26084751cca18bc66385210a3e03fc37691f1100e09049ca86888f5b11d4be787ac8f4309ec3d048518a920b42427c52f2d49212e34f964c908f0a0ca1c47a58f4a0b3a422c041291921063dd85fd29ca2104484849326252106abd94e482bb15240ae483f89760b7241dd2df09261e82418c2e3030603b228ec51d1109209668292c690474fe43614813882e55bc29a88810e09137e35286ec88ef0114a2284772c52599c30984df0a192036a7d809c81af063c06b47ff908224aa3fdd33322e51fe69d386ba8fef3c4c3ebc12d2081117e3b4845e8fab1be46a047c588d255c23e0c12d20a91efe89b84f910ee4f6a06bd249298e035c0e5406f86220c3c03782ea8f7b56044a193f289c721741ef885482bf1384271815e8f6b12bc314c02f0c511eb607f8a6089bf018c26f84db18d600aa3d5c12d11a11e9e037802a8eff21843bf810a8f4306246a282268f371c5cbe64791a9e2042a3c7c52f02fe1704633478782f22c4a3bfd25702051dd634291bf0d1d1dce0178cc2827b104c09e447d8cea11f23b8c4fb266d1dbe99b94228edb43cc18a47678c261b0a37bc8171b2a248494786f6873b1d4c1ce46f78dee1ac233ec67d1b3635323b1c4b1295d1d7e0b5829911364ff22f3c17f2b0e487c2f3475b8076330a3abd82f101a1e7c167474dade20094357473b851a09fa39cc63102fa49da39bc29329091cd6a2584a28e6725ac97943c385060f0a368c7b50da11cae5aa807318f51c7e8f68951243519a66cc86690e3e20f44158da88e3f19a46cc8d59104635521cec79b073a1faa301cc3d0c06300a384cd751af220646bb46f79026203418287130efd174e24c97ca877f14cc2e940fd8e8603f2099c53d026509fe1df827e8d5f1c9438446ad90661aba33ec8350d590e1e3b3867c827b1dac09e428b89420a2a16cc2d90ded0d561c383548e3b02444e4471b8c0e2efa388c03f1e411c363b194828cb3162432c42d385a6219a385c5dd1dc109fe0cd827e8e131c6cbf445e38626178a37bc6f71cd51c1e23a8cbe8e0b024c4fc4703979241d2380c76d30891b9e24d86e68dd75c1c97146d98e2e149a368c18919711b266c886c91b251ace41986b28d9f327c40e882f19411b2e6ca8d93103e3522364c8191b291ace41c883f1ab51ac666b86b11b2e20ec6a646b1906a20cc4168d4a8d5f20fc4138d5e8d5b206c4198d4e8d17327c6468c888d070fac05e46818ed6597224ec49d27f2215a33ec75124c919a66cc924d1b2220946a4457d8afa19f433496c88cfb30f432f8c3286db19f46588c631a260db4693467faf2223249258c11105a357233ec3ef1a1232c2117d3c9045d19ee02884af2b62220c0564667825a0144bc446579706468a32ac3eb29e9194602881a28c931ed445e83f70352576c1c54641a6f60b42318c1b502fa0b6a314c0510399189e45688ab11424794ac9461f8a0232f230ac5c5035655e22f3c4ef0bce5132306c7490f050f9614983e481e70b8c0c180f28c0b09d487e424b9732495cbef824b061214921ddc177175a3eba1adc35b077505d629a81751959180e4128c408c03150c19340f3a04a03ca2f8c53312c5179ea80856885b7170cb41429d853a4acc00193ea85ab0b6c16a831106065c52147c28f2b11102e144944f0036102a2ecc6c313f615fa2e9c5c50f5a15922e5c5e927d9171e23292ee8b4b14bc2e085988b2f568cc11854f0e2e186a2c9c8070ffa17422c8c79510861faa2c7d665176a12dc34c861317e214322c6cd91099a35d22c2d4bf059d15f65d18b9f0cb62e922bdc03529d610b22bcc31324da47c22afc0e70c851416282949c8ab7) (ReplayFast.packedGroup 6 0x11c8e04339808612dc83a84d108f61da431a97f703361dfcbc582f1067126ce08597052c0907665958c5503b22e12469c5c9169d201e2e489b28f9317241d5415f896e11e4476892701ba057c81d88a4846b11e45f984b708f22f5a0e1c53d0b9212dc281930d11861fc45fe94930e9e46cc0e182350b62201c9c441c38246070c29387c91eb51de62ce82f48d1b0a943528fb50bca489a26fcd2d09bd0aa635186a12742110210fd2a3002e007c49385210c5e34b446986ef05520af410f87790d1926fe025847f1782475c21d40ff88e65ef402584ff01fe10f21d6c4b7075926f6aad8702937716f49a340ff8eaa12dc267824f01fe331c9d8932b0bba1bb414f85a108b126ce24295968923124435d4619a4f202721c2c4b506ba15241ab82dd070a058408f86e686eb012c08040ff849e03fa163c0cf02b60584163837488bf15440bf8e2087c30a1cba2869f20ea11ec03184d108be3b0427086c50c3258bc1f0929e9363268426849af82c625424d4c485099d257602284d112ba04f24d3c52d1d81268e02596309343167476045a981b206341ab94f919960c7418b8e9886bb12d42d44101aba259a4a4b80d9031e0d744a88100933f152448448cf89ce39a20c3d0fd04721eec0c382e3119e1aea4cdc09b1b8109be140835700aa063425094f904de006c1504999896a15244c44133832a3c3c08e80df0265047608e8f86824b093c25984730112331466390f3087a049426d8755266e1494c0d859d2fe90a8614080d900aa3494b47818d06ae12842a582a11d325874137831d2a0909b6140826c89e74bd42a484f2932f02748ef961e932305dc37a498dab5a606a4c4d41d066a1e9221bd1e72a850ffe23984b3198e10e4a8a856b3035090632284372f86530c8e1959c827b11cc662813d087901b62d98521048201b418f83ff0ef65bbc40245a7a8ea4bda15fcbed0a9212cc2678cc7050225f41ab9339125a18449ca87e70a3e037c610845908b65bc4bf780210b4e09a415f867e930b15440d38d850fda2c7459086fb2f6d26065ab84cd16c102c68f18d510161214625a885092fb12d416e4977896a2fdc04048df82d606ac98f95ae812b02544428976840305ec34986fb0f6253644a2894112ea225cb8d86b5040203c2079c27501e52126ba088de908300e4bb1476faafe1dba3afc27710810f0eba083c28e4f14d43af437da45e0df214fc473109101b6036829e8ba712842e946af8e4e1aba38dc4b719f519260c0864881e700dc07946c58e361b12388c4ef0e21256e17487e692ab34c425083848947105c25880930d26128a496c4b308fe2f0421c91eb002e012c134845b29860af434749298d3e5074141892891bf12d4a0e869f05ba2fdc94b4899aeb60d5c6c2483fa9ce5782418c2792c3d1e1e94b86c48eb31a4c13c86fb19c9004e0928898800f001c009475388e6219449644758c26141c9ce43e58b164f2cba48413051a4f3a0a5c475009610ec21e883f23ad02c68f291e301620f940a544a391be539221fc04312a90df64c4963b020d0bee13a8f6910fe21ec45b88970946312c17d43658df61fd422242fb86fa0bea0c1c93721f9003e0c181f31ed2512c00742fb807220c20f0c27b013d01f60bc80c700fa064c2a187530192051c0c8819305f604ec3fb90410f0e37d20a3c0c9217d01f6063895700fa03243f890bf01920664789908b220601443b18417110a240cbbd911d0d265394273925d03c101f603e8147033a03248208f13211603440b293fb1812139c0f0ce692231051e06490411e26422c6fa892f087e1d8a03ed07f206a3c340d58763025a03449fd8165110a222460484e700fa228498590e512b6051c0f08e6906ca5a523a9c0f5292a12d42e492f123690bee17d87530eb24d3a4abc0c91fc20324063911b12ae42fc4b7d103081a3c4a4abc6cd018e255c88d90bf1e26515c88648dda0d642b48b48f3108d652c20bcc1791f251db623d84d10eda41d2445d44501992126259845d2f72005c662471f899a35e2371c3190c7a56a236ac67f06da453a369c5cf1fd90d6e0da835a82f325ac06681791e79162e23f860f087105e60bc8ded1be23d9c2c584b30da60f0c7cb46d39dda00cc02882371d623e54b218cab110e254c43897bf079601d22c5ceed1f2225bc4a18f9527fe3e240da941d0bd253ca1adc1ab1eb905e679e86cd130205e4259835b08f2133cb3185bd1dda3e647ca8f9d0e3e1bec3fa8f592ffa1d5c09d8f49025a2dca222c75716e50d6e4c08eed1f2e3d9c7ca8051046e00ccb218cab110e118c4a9887125a60f2c1024179930225bc7768f671f323e54b218885120605e44ac92191f1105e67768f952c86221c4888871111625f444281b51ece3bac23f87f102763d240968ef5040a08ac0bc8f9d0b861bec3fa86f5165e2dcc0b1982a82f322847ca8f49299a3d642a18f91036a106434984b10b9e11140bc86f50b163e4436684510da60d6c5948b3127d260c21adcf9108a21884346877b295a0d6a0bcc16302f233542c1458b8d2612c4049858b11b90d6e36684510c421b5436986890d1a2d145ae92632e1a212415c93e92a820d6c1b68f80888b2d844c284450dc526165ad94ad165d26064c08e1f13063bb47cb8f67081a3e224c1c5c908e65fd24c0c96f2fee118c23f8f671f32)))) (q (q (ReplayFast.packedGroup 6 0xbd44a689c30b32417c3f9846702191eb63d6859882bf22940af892709de537c872492782be04448c948ed88d6533a452c15f13fa446220fd7c5083d057e0af8a0701d1057e08880e902be199c3dec0c9222d057e3de811101d23e4c7b88f9708d6057a3dec0e90222199c452415f8f7a057c03f94991eb122964529643110a2284a6690a6914b00d45048a01096e133c2de8051014e45fc096862f2bd623b449386f52b52007c270816329922292504c46306f1057e0dc933a822304440af90672ff60eb4811415f822203a40288a0902be2834af9919c941b44ac505c46b2809057e0288071014e4464711812d02ee4b44231972f10ee21f4b70959723ca478c98591a30b7a51bc0f390a907ee057c0ca807e941303a40888a0780a2399a501c0710327029c066411181d204444ff8a0322323dc48868035014e590c1bc888508d6228488d94cd2116064c0af4a0588d60de2501c9fd019212bc25b8035014e3e4409681b52c860de4442846308d622842678f97299a16f47ac85a702c6057a088c0e9022227fe82080c91e9104464ff811122312806233837893ff04444fec0c91f290446233803506f103a608880e91e3d27eebd692d093f33c8c77d805b100f399c79640e9822203a479181111df6201c08889f91e56016c255970b05e63c124fcc39b100f04440748f2302223bec02d8111100e27de7958f2d09de52da403c05b02223cb4a358885114253341d68f04829303440b281ab029104460658111220512160638f88822304441c0c0cb20810d6e25781b50b8214bc62194fe822303a41ad8111230a05dc1c0917f09de414486f4381896e0e041d3918087035fec1d690a482230d6c968887d243a21dc8f280cb0076029ca3391e929c20a4c0d48485022242b42a483810d4a0eb48a5898f232e389c1b591ac890b05dca3489f7223600eca3392d110fa48740bb8807090a27e4277905129b25dbc87649f985e6429a4fbc17725a221dc8f2805b1cce5384053958f075a464c277905121c927d627794d893e7467c483c2f321590d6e07480c71e920d6c7c98f911f32238c02d817b296e3e544f592c71202241c8f2921d23d2536414984251f3927ae2fe8f6686b7031c7a480c7096e1a941d682f505ce14b47c8835b29c2221445092fb1eb1239e049853503565082074c8e71e3e239c0748f3093ab17dca2640e993e603a447382088c3317a44ea970684133bec7868d811e5503a64738f1f11ce3cc44f988e722aa12f477d8f0d1e2617f413c80a71c46118cbfb84cf1e5a16f49688177036a50eca6f861910fe002c074820891cf043c065911d2ab627cc065814113d6234caad911b2ab65c1c23d96e1014e0eb4ac781c511ce316a4f9c9ef13da27c60648f1293df3bb44f6c0c712d527ae820911b2f1a05dc2f98cea93d358b49d64013809611cc25997bd011243cc00947958e461e54c0149e7896e1a6430789e48ea31d4470d46ed896e1a6437691f12aed279676d85790179258e166896293c7006409e811e93c31c5cb8849df8c5e0a7a4eed37d1989276eb1d92291a29276609e84d0844f5ec490f822693af1c5c9dc49d588f22e64317945123f61a124a7c6a5129d274e9d097bc87cb268c1f249d18f52272614695468d4711fcacb84b7137e1a8c2c986f2938712dc317847908b21bb4ad493ee8ff311e4b7697bb043e174235ac7b10dfe1ad23e4c02f0f761fe496f438186ae0e0216ac199008e1f2406382d48817028c20544f984ea13e49f5485b86ee09cc4e448598a860b3a2c8c0af10ed153e34f83d6857b12dc17a41c9857a07221dac3b5034908be25b8699059e56cc117982308ea5f1cb12854f30061644bbf40e781ce56822a7c699096e56cc11785d1059e5ef427f854f0f8e5dfa3bcc32f0d85160ea2296650902160c36dc6db2b2d1c2e2ce93968db712dc34c82ff1db5160e25b84d10ef22d3a1dac69924120ed4361450f8fb2173c2c1850f2a2d19ce02480c70d3212dc16795b30a7a10bc1b98cc52722321a217c4dd0ecd028e34c84b7059e15d40519546857312dc34c842f2406200423980cd0dda1c2c15c920887cb12dc34c847f2a32183c445934b2e920b0c347884d07c918360a28b0b13862dfa1e8c4b70d3210bc90185cd10021bb430689a90cee0f44066460da4061734400860d0fb61f4c25b86990dda10bc33980cd090e0ae431a861b241119ce40085cd096e2d3c0659803080e1ca442d878306124ae436d460d896e1a6437686c310b2215433983430c19108e25b86990b16108c9a549cf9db615e4a7a48d188f22982125cbb50902032c12584d08ba7174c76d4117833e1a6425b95b32ab6134423d9075169e5e2cb7086351786103c1ca82cf065e2344a03853f26f650cc1219549022e19fc82e8f5120565fec83b450f8b06161cae184dd0a1d174e40885d3062649b24e6c4af1e4e18a48c548638096268c25984732f7a331c044843d09fe5e2c43149cba31a5e148c54767994a1d9c28649c98bd24822057c4af23ca248c057859905261fcc77f4267acca2ed4309850c831f063c4a8415384ce054a4e3c4e717692716b328bb50eaa14341ab975a938704a40ef81d8880f12dc207825d1b3e20042e6976f0b6a16dc270979527510eae02385cd080e066416a83aa93831734203477f978256d49ca4197832e) (q (ReplayFast.packedGroup 6 0x48644dd96a08463548c43e921d10f621c443b91e510fe23c44ba817f005e014413d87bb0f92122c249931b1a6a01643d0856703ae07541c780750e8a08c21adc41706b5143e235850e898305f476e4497a6ca124c35a43b98b820ee2242c4b70d3213021dcc17f00b612ac20c8093036a14bca35851d10190d6eb5e892323ca1e64348835a872b1ec42e2969a870312ac02d945486a7590c1ad8f2484db3dbc664416d82165c144d994f11869052631595ac826b4c14152835304da2042078c417274903a629785c10f5902be90492852a8d028e07480a3060202bc84e905501e21a6417391630f8252c424b83b8814703c405780e90d3212dc82a9165014605b484e88590269028e057916520aa03c405181358cce458a08bc12d005e01441bc84970de903c607480f1060202bc84e90551e3e06ac08b8037026a519c8b188d322b9045e05784851e3d03c60578f1f015e031c7c4916520aa03a40da811701e2458a08bc0af018e459482a80e9096e1a6442c909d0a720524065811722b903c629780f12ae505462e08d62815f02bc2c88097072a03a41c08301204600d434c80a72bb20f440d5815120de4c6c83285c5091232e436887a9209a27248204591872a27fa287c8771202216c979439581d202bc1c08301096e1a6416082cf072a52c4a6790a6872b1a64231846b08ce565c2de8395138642ac3939194872b45fc39390a4870302bc07484b70d320e041ca9067095e18a4bfd906510b2408a1cac9ff070302bc07483950701123668590e2870312dc34c8380872b02bc1ca805101d212dc34c885902ee55b443b91e523c6107e053958f28d612348544395815e03a425b869901460e061678699025a0e0414789c3072a464c476919c872b00d4333972306f10a3e8c0866722fd028e05380e9096e1a6442c958f038a01c409d841f1406028c147850f081e04b41ca8b26883f12dc34c88592c5601fc0648f9502de3d621c0c4b70d32107a057c0af07023bea260cbeb2bbe09cc48085192411102e29780f18b821642057c0e90d3202bc18080f102ee054420544978b7a3ea2205c30125a221dc43d887d23c6225c90e840b1e561c44782440b88164b4443e921d10f6225c43b91e3060212dc34c893b25de1c4423190a5059e565c2ce84d088174b4443b91e5096e1a64aef91e908c60a4cacb819f85fe3bfa0a8c0972fee118c61c89b5033e233a078c0e9015e0c040788151018e3cac782861503564cecbbe8f3482a30c040538f9307a23d6430a8f9c81e30b0407440af81d2130420580af096e171c34c92d102ee21dc43e921d01e2464c8c084ef289a2d3c2f485bd092d03c649191e5096e1a640a8835b169e45fa057c6991e5a3cac0da85c102f614bc05780f08b8f031c7ca8f931f2211ec4f4440b898203a425b869910b2102c2e38f2d0b975fec78245c7812e03a425b869910b2032c08b8599a3025fec852440b81d212dc34c88590b32102c776459981d212dc34c8859018e3e44065811799a6045a260c0e900b613042cc880700b612dc34c8e6725a2464c43b85c7289a47948ce85e923d226a436182930ba2210c77f459980b627dc02d80c71f2a238ca5b8f928983016c255803f096e1a6405388592b1e13040bb94648983029c25b869910b2563ca7088851142130406382cf1e0a14b40a444c19f2a53347ac41518b7a12dc34c81b507ae02ba078c4ef120224f496385cb0ad103a6078905501d2054426080f100a21f04a0292d108c621dcbfb91e523c6458ca37976f213a45b42e2910326820fdca4c91368ac3343c77a44df82f604b4018805126ca25144a0897510e21ad477a866500e91306078905501e203a40288151074f399c8b2415181e23e24088c0c9220503c60788151022203a403891a505e62372078c11120d619140a8811101d200d40288071074e3e641bf813b280a05dc96884632bae21ecbfb862f10e2225c482850b232e389c5ac807501e24b1c2ea81ff04260c943a1952a874f04440af4151822241ac0a8811101d200d48cf8a0523490546088906b096e044420b80e900e2057c0a88ecb233e3b3c0b690ad075a465cab9944d25de14bc43b85e908c6575c5de862f2bd651443488c0482bf032488e41519f32044608880e902a23d240af90692be641020afc071014e03347a480a71c46119cb73905e82a30324820411181d2057c0a8811100a2282c028940502ee4b44231887d2fee48748ca976f09de53648d4415f82a203a40af83a708d64e621d3cf970192446a0afc151022203a40af922508d6242c43a8ef482bf13041d3919482a3044426080e900e2029c0a8809702be1584ab9944d25de21f42f48463243a5dbc26f862f198e514434283470f021c6410fc21f0199137e0c284ef29b246220afc0a708ce25ec9778e23222d05460a88645022213042c480e902be137c886456181d2044432284c10ac2137c08884c1074e45fa2b0c58902bf1b340af421580e203320a8c11101d20544064809b00e237c49cc8463043e25620a8c11101d2054432285890d9a172406497bb1f22057e23384ab006a04b477a856110de21b40d8890323ca2434216842b23d2511c47485eb042904460af906702be0444074803500a212bc2cc89ff039a41c4af990428b33057c08880e920ca14bc25784b70b82590c0da88890d4a) (ReplayFast.packedGroup 6 0x1a64c1c8301012e029c06695dd2ada21f4985803b012e0a9c1b082e708d650f4a4885e904560ed42be42e79e0a0b9c79a4361a15646a4173c5350356171465c88bd0f52272403f42a79e5612348ca41378c5e04da047c10d03c20d6c04b808f013a029c7658ecf1e620a748d2846b05cd0a763fc82a683c30ab404e847b09a20784047829c86b70ab44a7809c85cf029c711911c855b023c08682ad05ce0d3c1b7809d0d324e5c4e1835b06c246721adc09d097a590c1ad91e50a1e46521b7c09d097a3cb41ad8f2a869f3cc48cf87b5232d0b9e04e808f021a028c1d682c50d320b9c156836f10ee47941a797fb233a3cb41b0cd0b21c90d3e85496431e090b9e23c96e111a10b168cf97fb21590ab604e808f09a2145423d810d097a0a7406591192ff634448458f65222d0a76065911c83c31c2cacb41379a5a1c6a047c10d0076025c04e80a3014e026c35281e105ce0a7473d911702fe548443f887b10fa25d4482921d054e446c2f99459244a125c2318f1322422e64021806309a2109440085cd0a420ab409b808f267e5562153d55b01990a7635281e105ce026c08686ab013a12f405180a71c465cdc06596e7260a489cad98463273e1bac0a0880b0c720a7413797172bba008467592e509ce148418f840105da5c6491d8b48853b1aac6fa87ed26ce09ec67682c51aa50786086809d097a078488c97fb21160eb41ad911683c3043404b86ab013a12f40538e232dce1bac0a080cb053a0714ac782a703c25774bed42a798b6118c35296e105ea133c9cf81350ade1bfc7af8b86853b043404e84bd01965b9c1d6949903c237d443b88b883c31aac0538e2308c647940de95f32c8646720decf2b2c5a3cb20cfc4bd08f2331c3fc410d813a12f44f6810d0d4a0bd44e190bf12de446a086c0c9021a3bb2091c5cd08a65dba086c09d2dce3e5c2068f6681eb024c257983d01e103a60d1917e8153537c86f409d814e03a404b809d01ea02a4086915d230a429401d83d10356059c637918910fa4c2c4a1917f0a6a171445e8cb9221a27448a1410d821a45a484e81191286458a086c03b28ce42b434c848508c6565cbfb95dd2ada21dc8f291e90526067a054c0f5013a03a4086915d214a06ac637887710fa47948f1921d073645fc489958d2312002447e80a8821b0e6c086916302324272086c6ab0076519c84580a71c46032c2338f0481eb0274074830101ea44748b480a71c46032caeb40f581460eb404e854901b20c0407484b701ea457475a917f1d66561c43f887d11e24c2cac2914304f619248c485cd10024f1c2db81230a4e06f438b87250fde22bc42a83432b1610243c182a70ab503d607480a3075a02742a4810d22c6015489b87bb04f644dc07480a3075a458c0bf809d0a92036418080f5285e06a443f887d2b4e23c4985834b0c920e2c8b683ef138104361d680a30a9200ec02a805b09560c046fa817d04f60784a32887f10ee21f40d488f123ca243490e95a7015a0d2c260810d0f760e2c0eb8c23107615a46ea84292525043605391172336388c231976e813b027407480a7021a563c1a794e1110a21e414e95dd2ada0d8214ec0a72b1e5384444930b110a21e4051836f22d23a848b2909d02ce0a74139827f2eba44dc318916c86df31bcab695d3215a391c0be827304fe4252086c09d01d212dc1d6810d096e0d8401d81990d321214ad982cf08c61194296854d0a96565c2de83b906b61d6c761836f23390ee68c98ebb2e4a40cc139878686c345a48b283b922c5066602d84ab233e07348cb409d814e0274ac780e9096e06641a7c59922b90666a70888510f2550c17a852d20fe538444288a128ce059ca38410da2ba46041ad917e81eb2034a70817f110a43448b1409d81d21aac1d680f51bea05f413d809d10ee21f48f2921d021a06d46908171a9c245fa086c0a722ca446471180cb2e5d03d607494992232440c88690bf04f240ca074c0e903320d3405182d5019205c408684b7014e065c20382f5069e02bc07a9184815f1a94abf82892b6602ba07ad0ad229627040d580f523590d3e8cb8ebb1d7e0a24057d4e9015d06660b8810d01d2024c0538f891f223e647ac841709560f440d5976b1f3a22141608f930a6a05ac07a85c51f0223541468f7082e30bcc074410d81d2043417980c90d56440c886908b0356031c28e410d821a3dc20b4c4632fe904367c880e907363e4c0868f592ed614d40b58885127e4d94b9b8f9c821b03a41cd8f931f125cdca4c8f671f3a3e0406585c512b231fa07ac36129c103a607480f5021a05a40518093223a440c88c910d02e230a420b84af036a538429785c1211622140b5834e82d3028cc05911c81eb03a488680e9021a03d4051805b032e1aac88c81711bea42fc8ed946b0b820e2444240f5a206028ca928273018e029c07a8199008e16447919181214a590c44288b31206065c8a190df02d217f44228c088b23029c05180f52b1e031c355851d9e26476ca79410d9ee203a625b80c91f2a3e440748f990b221a6402d81b5095e51ac086888511121fcc450894d0a3a16947c945918196256228ec3c117aa3d647c081692c0e0d2c152884681d303247ca81b51f22538406481b5095e12dc444894d0a3a03a47c9451d91122534442890301923e2425784b7075a3d649828f670fe6))) (q (ReplayFast.packedGroup 6 0x4b4443b80a904124794a7081a9006e519c25a853d0b9225ec99085b308c6422c08f966322ad10ae2358ef4841302a4968887b120a21dc8f280a70856437c10481f308c6032c79197f72c864602104c64504124fd2215c0a925a221ec4828877121a109c047805b29ee10ac458932921d510ae05381f308c65fdc0b8420981965c820b8c0cb100d02a60538171015253dc2158e2301c6032c21382092bad10ae88b8171084e476ca2640a982e245fc27780a923090d6621585eb0bf214c429996d082e305c4a7b8359222e149e0658f2a86b351342f48359283a4bbc2319203096a44842e2854f2b210d66a2685e909de50741ac417182e245fca26889b0bd2149ca0e91108a4f5074428908882e34b4443e921d10ee47940da93e302e114263b085088a3b118cbfb442b885633ac2f9846e8a2f1bec372450faada519443b81a923ca4ecc4aa44c1896252ac96b44bd8b8214bc0da884f0dbe53fa171c177006e00f2079c29312a9001643d889710e221fc45b823704ea0b8c90a80f3000a118c625435f8e261c8c1af874c892f1c4c35740ed85c648642fe896501d91236233897a890b12dc04e8699059e1614217843888a7027488e908b2206445c409911e886f4bdcb1384b123411096b1090a48847250c88e44218faa3b5c8c2440d88e644320c2c1851d25102e2318b4a880f14b4592967c880b5f8c1c1435386a6438a1bfc197069e3c347968f2b007206d4205952081cf039c04e80cb06fe108c09a437f832e02748cf8f3121d20144017946b110e21c420291a5046e485403a846325a60dfa202c1971e62014404e97c10fe216f41bf899120d5039e07380cb075603240b740e78196039a1e8c197163d0eae0648eec86c312dc06488590d323e621adc423163d091685f8f13221a2f4c88d41a3a1ca068c83f4197813a053c04b80a7032e08e4066814f013a065c11c86a52ec20d7435589bd076908e625b86a5054a1bc437982ff2f82133c239868d0bca091497c4197829e025c0538197047203321a9d0e50f6a3c3211cc239029e065c04e8bb5055b139c1ac42398472053c0cb80970d56027405383ad038a563c15680cc868b42fc789823722350ab61d6975f012e26f42408bb5262214acb7082ad0ad615c4b1d85732bb20ac45c58b85171a4dbc41786568473053c0cb809d2ebe025c05397c1019a2ed4273856b06b1065e04e975f0a5a12dc0a786a50196489c3108197026a0834113807f04f61e841b085bd10ee133c8f2890d1246118c239929306a64602113c1352ebe12dc982879f2e2e5264346801b13b9083679590e3086e081a09ac4b7260a489c35282a52b56398c1d6813523a64c746de92f90c3e18fc00d8cc4826b12dc352868d026a11ccb704197813a5d7c25b93050f3e053c06586a5054a56ac731852d08fe5f044ef89bf0b7a27e4028819700fe09ec1b0887723ca0d6c1068227040d083629f8bcf272a10e2103d6432325065e23f84b7244e0a943529717026a0d1433a91ea829f081c06490bf13da3c4c352814f013a2fdc4be80492ebe093c3bf911b046e17d4019835d21165d8488b86ab014e23ac0d59041032e101c6fa823907561eec45a86bd2241081e4f68193029e0274352835d1eb25d847c9975f2e6e3e7410685c50356167c2d697c118b21bfc7cb414f93da053c1e8820688031aac9b397b723350f46064911722323c4c1dcd6430cce2214820893f032e34846fa4207829e27b4776819302df3e4c7ca809d2ebe14b425b86a5054a1bcc3f98151895e06d40a89642829f27b4073809d2ebe150429f83ad049e3dc485f91191cf63c4c845804927be081c0198df5223608dc0dc84af013a05bc66697652081039e1d6809d2ebe14b425b80a7054a0324ac78f951eb23bb49139627110a2284a66814f1e92012cbdf930d01ce4b4a103c2070a2d0ed688b910d0232422a1b7cf1322321ed488b4361aa865bf21add46b21c90d6688b978522310d3627f843a86733bec4fd8f2285cf410488c84211e250b562349808854f1a9415342ada3d607c49d842a784d64be4148835906ae4df214ec90d0f89000e29a817f0b8a1ec4b6e8cb9127a000c8f1958c83c3093c0eb828d2411075e34c95b30b0904de09691730b4e22b4244840482470d2c0eb838a8223059c98d40a39106081204ec123011e02740538111060242740d580a3012e059c1e8916d1d62458c29a889d0b8a22b445e9103226e032c1468f1f2a8e00bc59240a3811e02740918111097a028c7c482d52c4a4e5c057c34d015d0446047809d097a45940888f89026e458c3da8f1f08f660042684137811e04447c49165036a12bc1d6909d02ce14e4959862710ee440c0918699011e032cb158f1f226e5db431882732eba45b2091c08f22d2027409b81111f12078478f802f053a42740b381ab01324c6c43b887d0912479490e95c105260a9c8b196dd024645b2153c09d129e04da14ec08f22d204dc0888f8903c23c7c7508e9f1d3a027405180e3014e0eb48b1829d22ce08c4ac2913683c3023c0874137811e459425781b502223e2409b8f1f0f6a4c6c8b18167075a427209bc08f22d204447c49165013a12f4051847b09a214546889163075a427419c87be8223023c088410d9e5e467485586512329023e04e80a7021a025c156835b03c2023c18083d1026e) (q (ReplayFast.packedGroup 6 0x4bc0879118825f12c40da859b22410456065911e821f018c46980a881a724c48b440638152038c097806301a6043c4ae8bb50e5a0f4a069c93b25a221ec4828897110221dc20b864502ee02a4268851500e2110ca3b92ef289a11bc48b891b022a034c8748e610e0a17ac2fc817081a713bc20b84b1012653942f785ff1d9a05c446d86971292034c26c41718a6214cc48e4115815233042de89a72b21018e05484d10a2a11ec25980631276226c688944d2f3a04548ce884b215504564ea907f10964392031c0e3015204540319162822b11dc3814063815241d4390812f09a2145425980630d0211ec44d8d11030605c48b3919d022a42aa0c1d0750e4212cc031868121ae41fc8728115822a1c0a0b8c0a901c62f1c0b8870322d105c60658477220504be05484d10a2a11ec25980e321d608248cc8d112342147c09791a713aa45ac1338702825f02a423d84b309a2145468891a10a9200dca90887b120a3b4c87580e312ba45ac27794e51d8246aa08bc11716d619945a041178cc219b459d40f78cd619b45b740f380e6327206fc0f325ad02a60c180a901be016c12f40df830602a406f8170815304b402880df0152045c258818306f2093c0bb80a7280a4c6c73384632b1e04cc6fa82fb21c9037e054851d16be02a40c180cb0b9214f425a80e32fee118c19c40a9830602a429381170962014406f94ab0159037e08b80a903320de40c180df297245fa06fc293096201441718177006e038c04b9171049e03bc00c8025214e3afc8ca80df092e4e545e040ef89e6429a054c1990b12045c2588379015205dc01b80932a4221dc43d888123ca2434438889700b207a420c805b23d207442848295052e0a8c07b8469025a01d407785310a6604bc4dc832511c2236449c88bf0a3608ec22882e52d5104be2998531025a1424278855326820cac47089390e1e146c312845081df0a5c14a84b100b6142420c8093124a1a5c34a86dd08a203bc27584f123ed03be01b89b901de061419280d30e7e47d207bc589054600dca90887723ca47a414b8295121a12c402d8509012610640e894e100b221f490e817705c204bc0ea80f711c2245449c84710c46114428d8c5709ae158a170c0372a4221dc4868385012621fc4ba8881113612d4258824f05c2139c5da84390bd20ed4249852d0aae0b3c34f8f312db63c321dac419096a34ec492869106ba2fdc7848db901010b862c482a3006e548443b890d0962016c2848093083207448f291e900b221f4985887b112e220425a8177137203bc06982e1030a24943c5873f0d2a1b744a4951108a10b868f291e9052e0a5448684b100b6142420c80590b12124c29982e108a2145428d9595127216f4470832303cd0b86311862508e2245446b82e110d50a8e01b952110ee47948f48297052a2434258805b0a12024c20c81d100b2220415192930dba189449285310a66146c49989391292153c470438588c6120423f913d2a1e3cba0f4c18303d2014412fc0cb1e4507a601b889b0332045c2588379030605dca3281a9019612d40bb80e3012e3c8c852813b025a15241c2835d2bc2069c6fa815d04be461413d8b0e8333045c01b819903d2548443b9181074f248c8f284b1097907a68bf8199822e0de40c1805b0332399c8c94199806e519c02d84b102ee038c04b80932a420734a32887f10ee42a40d4897523ca47a41498955034e37d40f481991a760a3c3ea852d0bd246740ad82c780322f020f4d41d282a43942f481e8851f1a4c13d9204822f060c1bc8037074e0b1c14784ab00b6045c16ad199039a468208bc177006e025c053819701960dfc0cc8353022e0f9416a919c851f0b1c1d3837903060ed4065828f06fd0b1e1d3837903060b1c8c38197230a45fc180889b21490b1e11c803723320824a90887710f621c444b82c701963cca163d1e523d20a4c01b81770956016ca3281a90a921064049812d2a1e01d4231822b21d60bec9c982c722990e9e1bc8037074e15cc25a853d0b921644a3385991e6614742b045998b9214f425a81972fee118c2b08f3106023c122c8c53d230e065cc0391848ae70e9c0c1817701ce15cc8c68f27095e163e0da931a8ae7039c02d856f9cce46821d3c0cb03050de6054809d22d6060c06580a91e3e00dc2b7946700b612ac0c180a902ee038c04b812d29720de484e8ea122ce458c09d9521039a4c6c43b91650352479425a854923d20a4c4aa8849034e45a497a8985023e17342d943798ade02a401b83a708c63bd41bc886d1e6e45921d3c56f00b602a4bfb83a68adf02a48ae454f825e13c417089b8876b46344e589c7139908268cc889b215d060e2a78209030600dc88f910d222e0ed4258805b039a156e42891188a9f08240c180a902ee00dc881911f223a443488b84b100b654840e6887f223225d42a7911b17da4484bda971a8a9f3fbc85f4209830600dc0cb8209230a519c48381988413060c0718097013a163c0c94183806e060c25b82090d3221648869467211508260c18197006e4614a3383ad215905a62e481691e6d060e104854f224202a401b911f221a440ca33908b0b9214f425a92f11cee5784030911d032a060a2a7c0a9221a082488f910317da446ca5c8f130a9712049014209a21a016c733911881530824886820900b6399c88c8427011e) (ReplayFast.packedGroup 6 0x48c2b440a9806e12c400280a70152419c88c80dd19a2388c8c0846309665ff4854958f02210376054803722323b1400290670962029c39d914702fa4c6c0d496692b1d02a60da80370962001498d80a9208203740be904c81bb029c08e95d8815300dc258931b02fa37d406e873304e609fc05440dd814e0c7462397fb1c8d02a6258931b02c61ccc05380a919a2388c23180e7058a461462384b301b9039e399841700a21a4c13c925d2e7102a6bda911c806f001401b80a920da468407680e7229a03dc399827521d503de0d481b92cd242ba073c0370152039c8b591a101ee5fec85740f7806e02a407680052ba241b2076d1a1095e00bc02882d481cf00dc054802f00a2001483691a1095e039c07690af05aa4b4c26388c281db039c8d0800520da00bc5f1919909924b4a073d1a101ce46ac07690af23da221443c8bd121d503b6769800520da029c0768375233103b63da91a081cf4684257800520da00bc02889a3234e004c8c3846901ce42bc1e082d481cf001483689a3234e12bc01781b9199a08dc87540d39346162c65297488153065c054834f01ce4472054c0a7012e033434c809d096e02a4167852d014e025c03183e500a200140f0824f06a637d40eb86c30f52034c43b887b10fa4794438921d040e06242b285670b7a139cacb939d08c6485483440d384ea347a054c0a7013a025c03183e50d3212dc017810d2b1e07140518353046e02a41468cdd2a8e48242e889cf08e6565a054d5dd012e37d40d2827516f20b0c5bd40a3814e025c0664063814e043a01bc097014e3ccc087837e801f54841d38876800b05dc00784af036a4c6c00785890146001403180a9014e3c7c79992d12ff621dc43e8f05074e4c2c7958f130a86060c7608dba801f028c002817700c602a422180a7001e3c7c6e38dcb1e663cb420b92d110f622044828f1301a63cc4711870508c600dcbfb8f2a806f00dc27783592899034e031800f1e26028c78f8f2d0152507475885e9289a3caa007c00f014e025c03180cc801f003c05180a901da034c464800f01da0144a02846308d65fdc8ce40d381da01440028063015212cc05392d110ee21ec8f291e310e251bc77a84632cc6034c04d842b273e469c8d290ab126e04cc6fa40d3800a028c06940ed8146001407680f701a7034c8b540f7a5a221dc8f2800500a2478ca37887b10e2038c051850b025a018c09d8177006e025c2159195234e42ac27784b10a1e069c58b40ed825a0144051803701da458c8b390d72a4208dcacd40ed80a202a4259940508c611ac26791950b7a179a007c0ed001e02a423c80a7012e018c0668cc10b7a12cc6638849014645942f3919281db003c0548479014e025c03180cd0966037e66383c2801f018c04b80a7019a02a423c84b3099e00140968051006e4b4443d887100ea08ac43e921d261621dc8f280a908f2028c0bb85bd001e09cc06f81e70e6e4b5a06fc489096246848b597f705324662007c5bd025a05dcbb6887d2616079c00281772eda21f490e80a908f2028c259800f234245ac8d58caf2fee46bc4fa9198801f04b4028803702ee5db443d887100ea0fbc115887723ca21fc4ba80a908f2191425984b125ae0a4c16480df195e5fdc00790e921da5c6c871400f801e0a046fa400f8146029c00783f722d9037e0bb976d10ee47942588051006e21ec482889723c621fc45b80a322ca467c20f850f00fe03b487240a3800a02a425980a708e605c4028812d01be028c07b84b105c604f48ce90a921ca0bec88c914727fe04741408357233e133c4968279053e1744b38907b1129028e06f800502e204b40288185234243acb218237014506160c280a9000a191423984b321e6037c0b8805109820a4c73394152231061606f80f7027a467c5e390e4827b281c0b840f781be05c402880050add037e05484732fee037a077c6450112147c239824f027a005c2908bb10966331c04082411a29037e03180970326093c61b8b47015212cc2398caf000a038c06f8089027a147c2908019002e2ec449480a9000a05c44ed818501de122424584b1233246ac26f91a681df479402891e328de162409680e300c604ec0bb8037012e4bdc96b81a9052603bca9085c5280a21ec0f3887107ee01d407b84f4830b46bc8d490ed178e46b206fd1e5000a05c402891e328de04b4054847301c6018c09d81770966025c9ff8bed099e16f40f181e7035206148cd91af235a42c425880df130906169ff80a9000a11cc1fb8df5057e0824856907f1082429a0b8c0a908e600140318f3302e23cc49688f1310ee21f4985818313063cac7868841178e3cd45f68f2e8307018c6e48177015212cc0538f2d03064accb318f051e6a04cc318807e82e3018c6e480a9096611cc6638f0d02e23cb40da8ec10306150c2a0853f1e0a52ec97f83b7283a18120c1c063015212cc01b8f2b037a24d20b8c06301525fdc795889b10963c12097d3772a41001604e8005012e018c053811584720332002c09700c602a404e8473022a12cc6638197006e038c05389df069e0334acb869906a60dfc2e8824f00a23374242807f021a00147b44115814e5fdc087c0e70199018e05480e309a211ec031809d2ab61c0cb1484772b2e136c2e4824a80c702a42688515096611ec03196630196045496888771246))))) (q (q (q (ReplayFast.packedGroup 6 0x1082080c02f0096003c01b84b5000612c406c854906ba1a44080807f022209ec979887f10ee25d48f2890d0d724bdc0d4817d2b4e4bd40a9810d0b9a32bc2d9846308aa1454b08939d230617a44cb410dae4e0432088c02f0006465c8c291a51c4a11a4210410d88025ba2080c24f0096029c1504003801e00dc001809d0472016a051d7bf0385016e00780a28007016c8c3800520da04040078037096a025c05380cd021a469c23c97f5195e5fdc2de91af2332548c0bf887d243a04448d5800329b24d9485784e7091214b4bde931b22d606a471190850852308c03f4111801e00dc0538097019a04348d38ed510910436007805b230e3b54002906d1da604040288037096a04441ea810d08e6043a088c0a7012e003c066864500b6461c76a800520da3b4c0808037096a1f0c08e88652f7a11cc04485072fea1674199410da2d6507c875405b80b61aac08080a7021a45ac668911e821b003c01b8101005e519c85785491daa00148368ed3096a043428384ff06650436002906d0096040402d843b08fe469c5e990ea80b712ac080800f006e12d4002810d1da641b476a811d2356012cb1891a700b64e74875808129ce428c06d84e510da145414e405b800a41b4086811d235611d476a8ed3020200bc28184ff286e016a087c04b069a5ffa086c101005e519c233800f006e123425584191da2024c8cc90af2b0e05fc1ae8881287a26d49e894910d22249427484ed0be104060078f3281db09ecbb8828e80b7466402d84ab05aa046408840d7a9aa02aa047c03b0079003e06580ed001e422c04797fb2231023e007908b01da04043558427011e447c2588c6f10ee47948f18d230846445a007c10110a24464087910d00b603b4213808f223e12c473d88f3021a040401d80a7036a003c819946b28ca445c139888702fa035c28289111bea13f445886c52235043e0768427011e447c080803b09660f040079116820303b4213808f223e04340768071223a040422190750c4244743498e791cea12c4213841701265ed485f91db2ba62f1ca6f899510fe21dc440846f12ea236c2ed89150d761e3426a873d10d50406076910d00765ed408094672066422cac29118820303b447980431bea42fcbda803b014e574ca33887f211625d408080dd222d0436002904081db0014076810d021d048e3fe9802823b02748b5411186ba42ba087c8f3223239ec8819041223e065cc02911c821b03b400288f3223239ec8819041096a59945da931109fe445cc02911d0d2600044cf908a81db00142c4910320822ed498882ac81d341b40cb906a81cf09d40b9976c81bb17f414740ab8a5e3a0a054c17f00733b041418406806f02a401b8f2d01563cac7868039001d02ae0028efb01ba3c7c0558f312ff63c14ae88f191e1a1ce4a6f8f3509ce173cbc340ab81ba3c7c6e680051df602ac44288792ba609cc13f8f0d04ea3c62055c0dd1e3e001477d84b10156016c79184b30782172a055c0ab280206a4b348f0481bb001477d92d30fe2118c63481111e5d02a601b86cd0152037407480e701da043498685e9021e467c3f886932a161be48ce410f80a260ec979410d80a24594979887723ca10dca0081a92cd24272076c037015200bc02884b101da043c8b240ed81ce03a401b80a901ba0d3c02892f310ee4794a3586cd25e621dc8f28437035212c444a8293049e3b148c9810d2302004c4df835f01d90436762890d012634ecb108535233a42a41af89be81cf03a4073919f04f24392073c037015203a406e80e72f321fc496997bf08c604348d291850223188c088410d80a21a4c13d82791bea5ce486f841924b9039e01b80a9005e0144258810f006e02a407480dd01ce036402582730d9a029c07b8df52e660d5c0c6822302b20f9c13782b681ef09ec79d40e781d2039c13c80f681d300dc05480dd01d2268c86b9103005e014408e814d021a09d489b411da2ca12c4087c1cd22c5043614191651d421b3446683c322da2ddc3fa84cb0b86339a074c037015203a486b916722ca00bc3669457046e457434f84b32206507449482830f4a1d3c30d80230e520a4c33d84632b9103a612780370152037408786cd01d2118c239810d22fa437c088c1b50701043601b802f0152037408780e908c611cc04b80a70222515c88d8ec905060434b3783751bea42ac7af84f88223460c11b8caa821f1b348ce90e528ae004c8c040e9806e02a406e92d30d9a03a4431810d806e0d4c3da919528ae45fa074c0370152037401780510d9a043407b9457002603a485240dd805e0144258800520ce4154087800520ce0374835903500a260ec5e840dd800a419c82086cd206a4ffc0a688cd0f4a0a0c834904d20de4a3c37e82752aa902a60178051006e12c400280a901ba419c087c1cd20c903de871802f00a2068a06ec0dd01520dba06ec0a9006e037407b810f23263b1404d869f283a1e942f4874f02fe50f4235972f233a181c4c6410f896203b207bc0a9006e12c405380ed01ee043c0be826f2289043e01780510962073207bc4b10b1d03b6053958f2bba4c6a073c02f232e2f8c85640dd806e02a406e834f0f6a083206ec0a71c46105c25880932326467c34997772a4605fc854887f10ee21f498d80d904de25d447888db243a06a48a3852d051e09ec3dd81610852) (q (ReplayFast.packedGroup 6 0x1547c087bb04ee000c4b6897112e6479443888ef25ee01640d4815d06960e341c582df03a62acc0028204815b00044b5409b800201fc7a480371f3201b47cd808f1ee217f425880ad0a5a14d42a98f5900aa3e041c488850002026a056c001006e3e640368f9b1ee2105c2588705111a026e06580ad00a23bb2047c00100fe3d240478095830205ac7c095851eb1023e000807f1e9200dc0368f9b1f323d9c251875f0a5a14d47c080551eb101fe000803700da3e6c7cc84ef00fe128c7b3407f800200dc0368f9b1f3212d403f86fb1ee23e740658eed2732118c657407f8002109c2a880e30a16105c01b806d1f363e6434984b111ce05ec6f58def00fe3e743d889eb104901fe299853109de038c2a885cd1b0630642aa81a7104a36241b183a30bf217ac1d78d29123e34fc1e2938680db00040a78f98806f00dc030c0011ee1016e34f82872ba900de01b80011f36032c1d5809d0aa2000411c816e807b00042318473199a12ac7c840378f4a00f43ed8283006e095c0f885511eaa1f1c3d4941d0e9e1a7cba084b1000237c47ac872f0a6a06ac0588bf7127a58fc7ca40378f4a00f43ed941d0e9e0a0c34f974100020d746f88df51f2a060429785c100b600dc0658f91096616147c489531ece01046224037a83a5d0434f82830f4a1d3c01e87db1bea0604000835d1f2a14bc2e0805b036a188c01b84690701016e0008df11f2e183c30380cb1f1226341b48959188900f63d2941d0e9e0a0c34f97410d9a15440008f9d1be200f47ca84b505ba0d7442489770fd63d647cb98392ad60e5c1d1816b0dfa532c301403d80023e7429787f502a200de0658eec80231a4c28b4009801200342588011001314d434984b1012a1c1400488a92b19008e06c816c802b3484427893c80230044a3d400fa66e219c39740058d26024c0ff81f903ea217c00a896d23fa1c12001c2772dc90006001805b00460144000800f006e0014723941d0d3e390c42490ab12ee4274a0f907e800b000402d800f133200da001c00502865774011802f00a2000c258803c8047003c789800f1b9a37240008037096a000c258884913121a7ca0e82830f4a54c42a4874f2ad6008c782834b05265042002c001001e250c01b4001801e00dc053800100c244742e4800522d2102c711400580c2003c7988051000200dc2e4800520d6000c96997bf11861fc42319185215a46947f8876280c3018400186930002003c01b806d261a140c2f494931cd22ff43d481631bea09ecb09406d801e00dc25a80610002000c25880a700da06ac0b3931b1e26266c78f8e2318de2544231887f0336598c4ba807f0d723cd2036c0610002003c01b808f013601b40c78f04811f3a740c7909c80db003c01b800100c2026c4d780610002000c258800f006e029c98d81a92cd201b48454061801e00dc000853d000a12d42e492f11c5e3bec017808f20aa01844c1816320be02640b48876811f0014820800f000200dc053806d8a3a388a000c001020201b488b911d2206000c349817f0962003c01b8093082e00ecac3887f10ee21ec47891e511b621c448280590a5a023c028931b25ae34d491280f7035239e422982952b4e42141a58df5217203b43dd8110811f003c789406d800204040078003096200dc0368f311e563c7c34995872eee21fc78289752b0a01fc06e8f0c80db0004080800f006e01b48b19197011e05f4aee95851be9023e0018693082e3af475c80510962003c01b8589012655b4047887f10ee2204853897523ca236cac292d700fe1dac87185fd29be518c35d84d50bb61ee429d406d80a20004080800f000612c401b952302fe21fc98d8975035601b407b810d1d3e3914ac2807f01ba398207bc71d1d3501b60019523096205fc98d81ab035221f4985887f11e2003c01b84b5014e3b3c76590ad22d203642a497d32b0a388c3e1807f08c6575c8d280f70c9246b42e6806c821b000c34984b12a4621dc007817f263606ac43d890510fe25d40008101006e024c05381191bea09bc140909d082e236c08685e920fe049c13c91fc821b1a4c83f810d04f217f4a6f85cd19be156435d4119800612c4a91887723ca4b5c14a817f263606cc0d881ab035221ec438887f11e225d40178051001e00dc00280ed0f7609ec11881110696569c84e80dd20fd04461c5838d07ea074c46b8075117607fc6814101801e000c25880051df64154832906b00a200bc20b958702fe1a4c04a887f2082408c4ba850f00fe037481a4001801e000c2588037000a025c0808efb1c6241948358051005e548c0bf869328ca21dc00090410352479481192d70a920a4c4aa807f034e03b4118815b0bd20b1c8344101801e025c05380cd001e00dc25a81110202012c2398cc7049e000c366814b02490446127804b001e000c01b80a71b9a3cc4795869300023c144be82a1137e01fcb798f2e8203093c025800f006e12d400180a7020211fc5f68bc1087617a4308860909fe04442a485a900fe242475f80ed1d9d044601780032bba3bdc04c887723ca1d8c086d0a72162210483f4101820257740868363005e01440078003096200dc2c4809928ca21dc0d491e5121a4b5c14981ab084a13d2086d5dd005e01440078037096a000c258807f02220264349887f28ca25d435c810d035632bc85390ab08c6) (ReplayFast.packedGroup 6 0x5884af7890e814f02c407780a684f7110c03f809b01de011a13bc47f009610ea13ac68324d24712137d3610742509a133c30b0636092483e4123b046048c9be425f89725d7c15984dd13260a9c00d877e84bb1a7411140158fea1c7c00a425b896611cc26740ab895a02aa12bc2e9242d09062e787d903a908c623c97530c5a2fecc0d84e10a4a08bc338805b04ba1272117ccef1045088e25c82ce82f71a7c5fb4133850e591203fc07f018a3c4a092c92b0566322c14392a7011a4d840109368815b13340bd408181de0204065807e8103078411184b5010202b40998125107e5992040c0cf09a2147c32290750e4212d423d8cc70102599a111c199022200ec0778199022201fc093847b240600f42e28ec107c214b436880f481df03bc106c11d0bee11ac0cc8111005e10b4485820b9102548a077c0cf0aa2093c0938473096a331c3a980ee841320044c7899d0dde1a8408f82ba828f1d1c3f34119823205940a3420788d65b5a100c63f0ddd07e625c84a10dce004c2dd41f588e62fec27b84b92fd65e2c1ff869f2cf6182c307922b0dc618f439092cf062616140e341f18c0212e434c95b3064e07c4220842f03e21104175820b064d07c6193801b0566055c9b441e9866a32420f0c199019907566e982732ba659e443d84a1120a1464361414986021f840a486ec83a712e43ab41d1987e355ca248cf2839b545c19341c3825a4d020dec473024d06e623f80ce836b12e425a85c1008d06ce26183d483631bf464e8c991032326a0d5c0bf033101be03794ba834f11ac04d41a392ae00120ccc0c90045065e02b857a8327148c294871706121e0a0c8c18d020d063e58e8c0d00e62e8a0c5c9472c31061e3aa8bee830b09d439a41838b8253340d787fa82f7168c5ee400180020ec20bcc001077505ce00097a482e3000478d416f80023c0a0b6c001199d05a60008e1482c300047e1415f8002400a0adc0011ff1054e0008fb882a300047db414f80023efa0a5c0011f81051e0008fba828700047f2413d80020a6a09bc0011f6104ce0008e04824f00047fe41258002381a08ec0011fa104660008faa8223000479e410d80023f1a080c0011f6503de000900e81eb00047f540e980023fa2067c0011fe902c60008ffe815f000480940ad80023fca053c00120010276000900481370004805409580023f62049c0011f9d023e000901680ff0004778407d80023f52036c0011c19018e0008e1680c3000470740598002384202ac0011c1501460008e0880931fd425685c321e100de0658036808f0004804404180024032019c7d9006500f60009010806f030c01140338936126416582730bb1008e0008fe0802b1b342c485c30ded00160009006800700141674001800600cc3de80030002029c03e8033002a065c0114033802a065c0018001014e05e47cd40158082005401b803d0065010601b8003014e000403e8023002900f604e84b70d3256cc3b74037802a000c3de4033a23a000c00080a7232e0f4403e91aa802b018400a80030002029c0bc8f931f3602741b080cb06b60eac7ac80631f2e00cc0d597f7046e00f200ac001028e3d9a004c69f1319001669780130b61000e00480030192447c00180050aa212dc00a86992c4a0b3c05780370006031c4f84037802a12dc34c8003000a032404e8c29045e565c167855130465f1c23998030fe614b40a89118802b00040a7815f0005001600480030002001400a814f013a00dc0748f310cce23ac4f940378006005404e84b7000a154405386990ce60324167842f1c5a118c17340238192447a00ac009006e447a004c003019200540d5816b0a6a050c25886cd0006029c0048627000a39dc73d911d1e2601443b1970b28f6096c4429041019e0d2c49f80472c4a37d445e91210d3e0a2412b943904461b1c0f882b70f521f4c3e383050b721cbcb028bf70212446427385c10ad1005601b908b002a000c6148037000a3c4c01b904121160054333855a802b000c00a815f004600dc85f40238006008c0c88df4804700dc0208549096a000c1b18181018e008c4be93390091008e3dd836323b6440c401875f2082139c023818b0045012678986930006012423f840d0cde446a024c0491cf639dc716843d09ce4e842f490410fee061a020c00322320ee40638f12806f032400140158006032484540138a8e1e741674005818e000e01b806d000237b47cc8f9b1be21a4c0018f95000a3e5c0568eed0cce03d400480151e923e247ac8f812d1e26fa002c00113de000432280031f2a14bc01b806d1f363e6434980930cce03d42548f491f12004c7c840038002000c7c484b5006e01b47cd8f991ece0b740028eed00123d642a4933900b201047ce8bed195e3e5c239805480b300046f88ded137e274c7cb80558cde3e42020c0010b8a00dc7cc806d1f361bec0028eed00123d642a48f6700063e242a88f49027605ec0968137040226040d484e708c610ec00c8448800b12d400080031f120b7401b806d1f3612c47cc86931be237b42a89665176a17a427380051f3a171484d88df12e63d6490e854929b20dac99c81631f024e844e240058002000c2a58f888007000403f8f49012a023c274800100fe3d2420b803700da3e6c2588f990d2637bc2a88f670082026c14a80ad1dda01440048f590a92))) (q (ReplayFast.packedGroup 6 0x1d2430b87830bc20c2418380e10f4d01f601d803f000212dc267848100fe01f42ba885d07de040402387ab02c101f601f8001096e133c240807f086a10c42f4803b0b0e52a43ee85dd174205e408880a5023209cc11b8101008e229c0b0406f83920932035c019000212dc01f803b0d3256cca11853f0a820124240809b00d610d4037406b800212dc34c88590332044490483a90d862f0c3f2857502f215f4161824c809312dc34c94232dc2565c4f3856b0871006600084b7007e11cc66380190d32565c9cb832f0a7e1504361824f2975006601f84730076000425b80491c5a0062024c049002e01ac21e93e5276218d422c4049998e116c22e978b0c6a187a00cc001007e26f4066803f000200ec09a4001812600fc01d8019027203dc04b8001019a02a408e8bc70081000604b803f0076006409c80010152222c0a14001807e00ec00c8139027601fc0008473096603dcb31807d011e02bc0a987f502ee012404a810d05f6452c3ab816480fb00fc01d8019027201fc000813b08e612ccb31802f01ee1a4c26785bd013a054403e91a302ee4b4413c86fb10fa1114970930b103e079a04ec019096600fc239803b027201fc000813b2cc603dc1b2803c803300dc03f80f70032049ca5c81008033026c01b807f0032015c04e8101033203a4088807f006200fc23f80010076011c08e804105f602c407a40e9822200fc054888a816300fc08e811108fe04ec03f800101ee1a4caa1811310f6058443881950da601d401e822b0df6063a04ec09d0201006601b813b00fe000407b803f007604dc00c809d82ee024e0cc81108033024c058847f00fe057c5e08439248200642738111113e06140a580e917f20654369926929a602720afc07f0062024c23f85e90c1e057c0cc8693022209e408982fb1356052c07486fb0da602720adc469013500560cc81110196005201fc03f020102663e18110807f033c01d80370276056c07b807f025a00fc0238199022205dca7b8127013212cc43b887b23c62414a6681610a863b040209225013611e4b31803d0eae24dc3fa80f502cb0654591415b806e01fc096813b0076011c1d681c52b1e058429c8165299a2c2c4518897135a04440ce80f5125e04720a7c0cb0045031e0648110807712d429e82f500a200ec24097f68077033c29e803b0222056c0638050807700ec03f85c9096a26a404d81010736053c968887f12ea109c29e817301ee3b040b6811d106201020a7c4b505ee053a0adc4b505e9053e0bb943d013617cc020403b8b9214f403880512fee118cb71886f0002040401d8077009e2d0c21392d1024e21ecaf589050312026a089d48727b903c605e867e8067173c01984ce81bf059c0be814e8153005407b807f27fe049c04d94570239005602880f700fe12cc00a8473049e096c663966307fe0a7c30786130c1659c4914808926f6144c19a809b007a047411b81b0802b12cc00a847901bd005603f80f700a2011c04d84b3019e11ac120803d0dfa1d5c00a405180a2191400380f70152068c08840a9800e00140548943008102a602880f7178e0472036c47f2fed01460288007000a172404d847f2fe9014600381e100da066408880052fee118c4d2805080db026c00284b50b92133c23185c90192044425a853d25e207cc424815a80a70014003c11d01ee00e40cc811110820664088803901ee2f1c0cc8039000e01b407b8111004609e42fe84170d2602444d2805308c6550c1fd887f10ee25d435d855711b61294267406d80a2001c03640a791c214d4299853105a64744387406d80da014e029804680db5fd402340538b9a00f2028c1b901350036017952110fa4c2c43d887110fe22dc4ba887702fe09e40488051001601d403b823307f223e447a88f71232224402981e3022600343d7853319710036048952110ee24640bf800d04f20244247853110be07ac0fb89490f6e5a6a029c69308da34ec29985310aaa1aec2fd85ec8017002c02982330646080a029c05307f10146196812b2459003669d846c800f03dc01c8199022201fc01180a7012203c408e8279001a014404d85f5046e001cb0f40518a5e00bc04881cb024e34ec49a400d80da01442978693005e024437c809b2a4205fc2e0878f10ee32e42738d3b294a1edc3d78277083a003420d886b015204020e5c4b308fe1a4c048855104f2550c43f887712ea529435b8a4f0bd20b0c21c8bc10d1e005c02581ca800f001cb55896c81e3029c06740a9a80a245423640a7895a1a4c048820b01e100e60f0827b0aa201040538589015200e4494941d04fe11cc02d828d16ee03dc04d81272aa600f213fc69f1532165c6a1427b808200e407b80a70152026c02d8929283a1e943a78659007900e6054809b01ea066401c811100fe548c43d89050313047497e80ce8073066402080f70222062401c811100fe548c43b890d2c42049a01cc07f022200bc12d85bd007203320dac55104e60a340b88cac815301040538199022202a423f89a30b16139c080965901df16f40da84ce815301040cc811100fe03bc0938cc10b7a033401780a881df1914069c27b019d029e023804101de029c0cc811100fe19142a8827b0d3e2fdc06980ce84f726dc01140ef814e011c0938199097611e40668cc71091029e0cc811101ee01fc13d80a70136) (q (ReplayFast.packedGroup 6 0x55c05d408397222ecc0398b0e8103000425c80c3017e01fc03e80811f223e547b3805708d2515c25390a31f3621b415986a5121a50b422640818002001c061807f00fa00a425c802f221a422c85f8245223a4804a2b95e110de447c43c812501ce43f203ec007223501be3808c8304fa30f2035c6a10401018e041800080c30c24a444059902a1e7428840558e1201546bf88211af5015640d882d1af9014e35886b300a620dc4178d5480a71acc6ab883d1b4d0146017818a808b19f436540438a021dc2020cddb2a4500fe020803f167a197c5b3404196da2cfc3268b68807f191c3298b3a807b00042a6825c807712b406b92ae8073000406290408067183c126403180025d7cbe0859f1255008e00081ab05e600c42a480a10376278c01140318002152411181bb098654342dd81f90b9a532c9a84023888e538a00ac3fd25b1001e062800080070004261853d0b924bc43ee87d10a3e000a002d0c504d9000601180cb00fe001c00280011346191400a819901a60442002c023002a00c404d84650066001c0cc81111e2e0012019c031084e00542218033090e032c0a18031000e0664088803308c6090426681d527821f9400a8443084e121c04584c900760eb401c943d0bd215f42ba82d0807700c40038199022200cc2318241002a110c2138487019613340ea87e5081e4f043e6808b099200f433487572f46496429e85e303d100ce01880150886001c0cc81110066026c232803b01ee00f431186fd1ae2094c31d90290e2a1df4ace403b802a00c404d8465000e066408884b70d32565c42c8c39007250f42f487788073066406f8110806300c401c80cf00024c440038199022202a406640398062001c00084b70d3256cc0678475261a182c32080010a064c440258311060604fc86540318062033c00284b7000e1a64ad9803b049e010401c828d007e482201cc007033200e415c84b70d3256cc4bb80070d3212dc00a844300024e743618795279d010602080070332044401c807f005e1a6425b800107ae01141468043273a1b0c27387a902e23e92021c007008a0a3425b8699049e0054ad984431dbe075c02187fd13cd010e003860b049e066400080432975011612784b7000e1a64ad9801508860664000954724121e5476f85790c16075ca5d957700874e8406d81a50f2101061278007096e1a64ad982732412011401fc977000d00ee0f08039800e000423a84b70d3256cc00a844303320444b328481176a3b7c305959709ce13fc36d8593021e00ec02c97470f1d005601c809b024e001c00a869913864e5a00ac127002a00e404d8cc1007e014c83a862d000e11e490184d12f16000402184b3198e1a7c76084e1048611f4117403f802a001c2e889b100a1005601c81270966001c0cc80150286330423c85c912c2033201cc039007e000402080ce808f4decaf04039829e01fc01c84b7000e1a6401f8859033204440b08167040e047201fc03f019e00141068062807f001400380390d3212dc322803f008e0f5c0cc811100fe00bcad98001009606f421d959709ce03342de85d1036a093caa387c7021d011e0cc8114807f001c2c180072cca182c0008bb509fe1204acb869908ea092c2e88edf0ffa05ba01cc0f7007e001409384b30d9a191400386ab000200e404080430ed90106bdf8126807f1b340038199024e005410a8001000e1b34322843f00fd001e000803f000e001498880410046011c0518050808f00043f88023008e04d407b404780021fc404d931100fe5efc093866f023900fe0a780070082033c0cc8111000a000403f8023134a1f0c4db8463034e049c25997f72ffa598c023958f02c2071401e8c6f02ce21f498582db01ea066c11a8b890df603da003c0930046032c01f8023000201fc003806b019e015407f812680ab191402b815b2a4621ec4389215023900fe030805500461544000809b007e049c0a7807f000e26dc15286a3019d00fe2a8819f007d01ae0648098803318340a281d903b6077459340018002001400c8063829e01fa00cc063013600640388051020223b406782390045018e0a781990032040403180cf0222014403f94f700aa0184977812708c6087a031c019022a0142022c4b72e824c14141822703ae091a00cc0010032001201fc0cb000d006602380190202066408897f3019d00660238001000a006401f80070272024c09b8007176a139cb2d403f8032015401f807f024e011400089d8807f01c401f8473020204b40c18161023a066408880cd05f6526407a403f824e006601180190202000427380052cb6031a018c005029e001a00cc05500022ed40298101176a01fc0188057094e0004002813b0b8204b400c809b02b601dc4c0803f10de21b443c890d2a46341c08886530c9e0dcc59c925516c500fe5da807f00ee21bc43c952302221334716401980c22ed403f847f0872060c0b097f12ebd000601f8001096e0064be0847f00aa0184037833b087100ee0b480630e5d006600c812700d600fc04d803b2cca01fc000815b00ae0404037940506e60442035c1010032049c01f8001013600ecb32807f0332565c231950f022100ee00c806b007600042e784b70d4a2792037c4b700aa01845e7406b80021a9401f8001096e133c2408019086a01ac01d88592846279429f806f00fa) (ReplayFast.packedGroup 6 0x17a40d58029009e00c402fc007218e3dec894827902fe0e52027c47f2fee00040038029004e11fc9698e770356003c3088609006e01fc2f484b9009e431c7bd8e87225e412413c954326f6170c0bb812d10fe21f4167897526161a4424886b6809f0004003847f1cee003c3088609006e099c22b4029804e001c0d58f71000e1bec349847f001e17a430781ab005200b4969803f10fe25d4bda86b6807f001caa192d1205900b60038f73224e1d648604029801e00dc03f85e9004600bca90887f12ea426c013c007001e183c88e4023800e06ac7b8401d800e00a2007c001000e02fc7b8802d001e10f40258038801f001cb32807f003a003c03e8023004e1032016c02d2cca01fc00e800f00fa008c013802f01c604b401f846308e601ec097917e807f001cb32813b001e01f400e8439049a5f0c59d8b37022e192ca618b3d011218ea016c001000e599403f801d001e01f40118027097200b4027803f0dfa44842069662809f4c3401c403f800e5994011800f00fe04b41269665261a04ec59f402d800e007488f4027800e00bc7a7911e8047001c007807d2cca00a403f400f8002001c05f801d2cca01fc25c847f178210e400b802d0096139c01180bb001e2fb49a5966319fa16f4be18bfb0eea1ddc3bd8b8110a6213401386890456092446281a9007e0f2c7c98f911e92015c439403f807e05fc021c17720c900feafa81a9007d009e000850d09ba2e0467e8bfb2f8606a4273807f0c862314af08027014a00fe01f82732b06001201fc09f013649e2013c1631131003e000847f087200fc00785772fd5003e000847f08722f0400b84b9004602ec0139665017e012c00e8757007e013c28084fb00be139c8f5807f00d60b5c3d183e30086003ca89822310b221a42b583932f1e41bc858889f234501ae00381fb04d24d6c1488311061a5c240e3405f8636017a027c7652eae0c0c030804310b100fe000802708fe1744bf5402780022f0400b84b9004602ec025847f087200740df81c100da5f0c04980ad004e190c18783072eae305a011c00108fe007425c80b70046598c01f932100265e8a01fc001097211fc01196630872013c035803f0ad640640134081a6da0002035c001097211fc0119663087200748e5802680bf001c18582490679013e000847f0872008c28084fb09722fecbc58706804700040038bc1009611fc21c801d2cca5f0c011803f0ba2013c8e5822517f6030ca61830904921a3a027c0070d121a1410c877b049100fe000847f2fd5008e0008bc1009611fc21c801d2cca008c5f697eb0002001c20997a3017e0684be184b9004e472c5fd859d2986136c167868f194a073c5e696af04b2099436a40278d121a141a39756800b001c002401d83560264be0801d2cca01fcacb8473007e009c027805f00d64e74040406b80fe01ac9868081827602bc59d8b41167e196c03e406b8002001c03e8c910bca0acc15383ce80bf001c04c80a0809f0264be09665000e0d12013c001000e00fc04c806b2b2e11cc23181ab2f820074b32807f097248241938699075207343ed8273049a0acc49586f10bca509c8e9815503e2005c027844109ce017c5d4802700a23c5202fc05f282e001c7b9818121f9017e003857d047a3dda01fc00100d600fc3ff81cc807f0004003801d013201acacb84732f8257a43b281ab097200fc986804b273a517cadf830306860aa4111812301b21534081818d02aa0a446f4836d21f900feb32807f01325f04acb8473015e04ec040924f00be00fc047405f800e01ac04c97c1010256fc1a18321249e565cb32807f035611cc057813b003a064c40b805f052100fe2f2803f00f9017e00083630d9a0acc02f8b33166a0f1c6ef88fb0279020600080992f82565c239801d0972110400b801b05660f3c045808080d7000404c97c1003a12e40358785060a0252035c09d000201ac04c801d0972000413a866880d70004035801d047e24aa061c00108e634549f28bfa80d7000404c806b08e65faa035c001013a0264be0801d0972014c05a809507b60f7c03590d2816b001c1838313082102c64958000815f001c3eb4099800202fc04c409b86e204b43c790668133026435280010136173c11184dd099a10f402587670a1a1c643a58001000e0074b32825f000e0934054d59d00f9026e04d80988147324403e409b803a1744000856b079d025605e892a803b00c400080bf003a0bcc04a804b099a10f204ac0070b9a0264b1d85c92cca2df40d080948133133421c401d800e0bccb32807f2f8200741b9939d049a04ec1cd81a116fa01f401c802901322c345cd8b8117290076000809308e65f0425c84330136007420a853d06225e7c17580b30b65026e00084b91002082405a80b70b6e16d4250811f209d007600080bf000e0004b3280a31f0a473c20782f32f82024c219809b003a51241c983a502060094a13401d8002599417997c10136141c27f801d00020dec0db82b3001d028e000966505e65f0404d85072c7612e405182732412256c029809c8147599427380a3014b001c7b840a380fe0274003802f05e603acbb6887d243a445c00382f30b8a536463881750a5a601c84740a1acca5f04126409d800e448204dd63b03562df40d08099800e025603e824d0af9024ebf58000811f4d84000408b8002)))) (q (q (ReplayFast.packedGroup 6 0xfc0174033806e008c01980c3006200bc233817f287a00bc21381688067030c025803d005e008c01b803308ce015c020811f009205fc43f887710f626d4a1e88f110e213b42f48b43066202cc11681fd03fe016c095817f005e021404880351bea57d43d4838d071e077c1e280a70ee5010601784670082008a025c03700610126a918030807b008c01780c308ce00f40cb85e9090609ccb2240478d3e336201ec03d013a008c01b8071005e030c018807d2e42015c2e2952302fe21dca1e91c7121a198c2c688b11786003201ec09d005e008c04286ab012200dc0198035082e19140618031023e119c02b85c52a4605fc43b887b10fa26d4a1e88712616487427484ed16860efc198812b041e217c059822d0bde2524387888f01aa0fcc0d681e4806f030c0d58033005e00d42338057006e21bc487807700f204a4098812b014a00bc233804f007a0f0401fc111132a02ca01ec02f00ae119c2a8803d0b92036c091810302ce31bc4da803f287900f601784670072012404880570aa2105c023819d0b0215fc348816303361ea44da871d2ada50f46fa874110fe21dc478803d28fe5844227898b0ec2193410989691182238411d83f12bcd012601784e7136a059c06d40478a7a00bc01c805708ce154406d810301ee048c0b38c6f008e26d401fc03f10ed011e29f84a1005e2cb4a1e816302fa041c2c38df5118e1f4201fd1e30e82129cb0496070896175c3c9870c807b1d0402b84a71a0e112c46d85d50a6e1c3201bc0330072240c43c802f08ce00dc0118c6f2ada574c1bb817d04e617a46fa8daf01c2265406f403783560294b34808910f200bcab695d302fa09ccb998df48067030c0d5802f29ee0292017c0070201009e23c8134801f5774075816b01b1002e34f819c801300dc03f4007835602940198007006e007403f4007800e00f401b807f005e003c2f4800b015e0022005c03d000e002c9688116801700f401f40098222062c01380b2800f013c005803700fe00bc01e800f0c16184c00380092a4204ec0578031165a03dc00786130c16013c9bd8187066a0af4a49857f034e0122004d521165a03fc02380c8800f003c309860b009e001c596803101ee011a003c87b02fe15444388037001e001c01e807f005e025c09d80af161a01d40d08057001e184c3058b2d018603dc004403d806e01fc017804b006606c40c4952110f621f4438921d2402063c061803d0326331406d810309ce1704ad74189831200c20d8c189006e01fc017800b001e494c0c7886f10f2548404f95430229063e019804b165a00dc03f802f001e480406180f7031e00a4a3e89d283132cb401b800b2f7e03dc0d88189022106c6007804f036206ca024c037001e001c00584cd0b92173c59b8049167e48a48148c968367140c305861326f6506417e41b1801e013cbdf81b3059e177c0d8850300161e6ca5494930a4506ce29e852a8363140c969800f009e0cd4266857e824b049415e4033801601f2003c007006500060e980008353001c20241a783ea00020d1c001000e08c20cfc00703a106761118000824b0494000419984de00020c9c1b30001063e003840c8317001cbda4189800e09120c2c0072521060e00386188303001c22f417991fe00020bbd3bd000105d6a13800082e70ad40004171843600020b7c601000105b624f800082d3001c8ed4165800e0e0a0b0c2d90001057e9b4800082b7001c1584157800e38820aac0071f09054e626800080cb01940004151800e4a820a7c0070ab9052eba98000828b526c000414397f6000209fd67b000104f6b40800082734b3c00041379ca2000209acd47000104be9db8000825b47140004127800e44d205dc0bb0001048e0038e74823f001c73c406780ce000208ec4c5000104660038f78822f001c8234115800e449a089c00722610446003911c821f001c896410d800e448a081c00722310406003910281ff001c74240f7800e39ea07ac007225103ae0038f7281d3001c89740e7800e4112071c00720910386003908e81bf001c83c40db800e422a06cc0071ea5035e155800081a70acc00040cf800e1022066c007081d032e00384108193001c89240c7800e0a42062c2af0001030e003910c817f001c12840b9800e092202ec05d000102de003824c8167001c85f40a1800e430a04fc0072181026e00390c6813306ec000409583820002045c0b30001022605b800080f702e4000406d800e3dd2035c0071ef501a60038f7680a312fc000404f89720002014c0690001009e43f963710f5002e00380010356003c23f8037097200a4890966326962fb42de802700a2445c003807f0fae099c22f80a5005e548443e930b03c606a4005804f09ce10ec00b800722320004017952110ee02440359369001901ae003852f1a764432006c007223d002e0008007268200bca90887d2616078c1e481a9243a21dc49183ef0bd2308c8908e770c2218243228427246e5d4c5fd86710a2a2184005852f2c7e06bc3d488570fe64fa42ca96f1095a4242005c007005e548443d887110fe22dc8618e7f1d0244bc13c800b001a08b410240518002001c014912117da12e423f9663035600dc03f827709ce00c47b8804f800e014488c4031800e445a014c007001e183c88e804f0052205c0d5800f0bd2017cbe085d1001e) (q (ReplayFast.packedGroup 6 0x148c321810904e209a41c884a1000a2f2c6178c1f184e2e746168be1184a30543c484d30dc2258a001c8170032011403180610005019640b8019008a02c4031d269025a559a022c01900c2013c40b80450d06000a022c343030900660308817008a00640018095102e023415e804f102e004a00cc81700c20024027806300ca00640094097804600fc08880b3108200c200cc817008a1a9406982f3025a057c0b091d300420d24135839f0031019640b8061008a000a031c179006501160aa834302a201340c287810b6a05e436c4003808a000a030c001102e018491784cd009e1e143be92432452174418383050e2a025c05880650c7a31f403e4061800213340d58009009e205c06395f50ba20314026809700c60d240328061106a20a447240638002205c02785d10356133406395f5018a025c0588689165a018c3c08da101ae030c065c521028503161898305018a02540bc87810176030c010815a818f13340048671029600ca04bc0130d4a0bfa043c001001200cc01385c50191020e0b9808d0175019600184cd00120184032881f1af203cc5b940458d5a0112032cb711aee01cc64d4061899a002403080650e56206c07740659a6e206c69c406180c234ca031cb2d009e1d94032808b015a045a030cb5100e631da009c0bd0026203a026c3430195012e0c5811080731b3c345403580025cb2002c00102c61eca001c003008a20dc4158daa800701146ac881d1aad00060028001032a066c00481ab006e00cc017803502c62cb4052807d0072036cab6802708f2034443d802b18e6225c08180032c79000600481ab0096027401b8033005e00140b180011bea0294088807d2ada009c43f800d12ea1ae2025c009006600dc72a807c8007139c0019492800b0024002804b08f200ca025c00508c6008c0178009000200dc04190e6800b0014049402b8c5a052a002cb2d009e00242e485cf00c60014043804d019e050c015885900c2012c1a48986809b001404385cf000e000491781410151001602785c90b9e018c0d5800700120004002814100fe045c0bb804d06fa02a2041c9950225001600480050065018e04b80b0809702dc025898680c30c6418d83070626035c031402b8b9e2cb4003804f0002128435286a700560c6c1838fcb010500ae35386a5165a001c027800100560c2c030834701071dd49dd89d704ae3a5a030c643018603ea015c6a50942173c00480b71f96261a002c5cf0b9206ac596800700120004014813f0286052c319886100c200143548083005601341cc8e97020e1fa417796048107173c00080df04c63a5c09c8f5b1bf1001601180010356001406385c9028621840278009059e216429f856b0516149400d8309020a02dc80e808280c3052c0a185cf0b9206ac003804f00120364026831500c20b3c197853f0b56149409c815504c209541de40618286052c31980df0b922184787862d027e2cb400380090002098c74b81390fa21f8c03089d7016e035206fc5c90ad633f40ce82630271036609f8b2d009e03641cc856b059d03660a5862d0c66001c00480012b720bb417880b70c3a0352067c00700120004043824301e2477204bc68324d204b202cc3ed00c9012e3c080b7018500060a6894300960164066809702361e14000809c8097016404b804f02360c1405e80cd2bea48a40254059809e046c2e780d910aa138ca968059019e05bc030816c81b3173c04980090236025c00395f50e92002c30d853f0bba1e0c184852500f23e9a04bc11b2bea025c3b28607023d000602780d90cfe0fac1f48001101204e434c82bd01be54da08dc1290fbe1f6402780070126033408d8123012e02fc09e832901764ac41608654824704a43ec8093165a013c3b293c10cee049a08dc7d90139025e08d8093012e5fdc066869f165a05c4000804f065e067433f86c31db2573208dc11b009e2cb409185cf0fb235cc093c12712bd048e2668122825315b40054123819a2cb4003804f0236118c0d581270246014c4af8eaf03aa3802091c11b165a049c0b8812302362cb4093804f062e257a093c6071b9d048e06687cd101e02fc596804f0d3e3b649ba411b8ed2046c08fc04f165a257a08dc62d022f00cc00441018f6216fc2978417095a35a43fa869315ce125207fc2e9028d03c608d83491b1d02e633c821d068e02e2077cb5300e631e205fc4cd0cd102661a08d8e80e302640ae404d80e2013205cc071017d02de03880b880ff01c405b405d80ba01fa06fc4990ba5036640b80f081ab013c70e40c3acaa261a057c149057902ae08e82f8810f021c0d4405180a21b8a053c5710ea1026e08e8d9c812f013cb31408f80ce08a2009c4b500250216069935880f300a4028846080ef02d40aa812e80eb023c1c9817480bf00cc014805f00ea57ac0064075806e01f202fc03700fa00cc0278479099e050c4d0803308f203bc0a18515009e133c2a881ab027e2cb42e88103014a12b4297952310ee1a7c49197ab034500de0d5804f00be00dc052816702fe036c1e08030806f00bc23581ab006e0292021c1570302010a02fc1ab014a00bc10380b280b700cc0a5805788f201f2020c033005257ac0388041005d012e42b867f013901060c196d2807f00bc093809b0bfa017a01dc09d007602ac0a795ef129500f6235807c806f) (ReplayFast.packedGroup 6 0x1623c814b0c66050c0158b2d0a3e1f2c002400f800200c2005c0030139001659685cd0a422012001c001006200040018005102e1fb400480230f5217140054005801e001400480330022009c00e4011800206ac00480030f5200cc01b80870082009c8738113019201a413c969a800b001c0078003057a029c000800f000a0af4ada801100061b043f0869907420ecc40b840303562cb40048013002e3bfc04d808900322df4057801c803300040b181ab0006205cb0e810702ca4afc05f868f2b3a259a00bc001057a058c08e8003102e020cafb86e90602224c5be97030d35004e00081630356007c00b808b02b24362002c001000600441d083b302c606ac596800f023a205c4f080470332034c05880250042006c1c3808302160012008c00103562cb40078003102e004c4f08047010a0d5c058839d070e0042009c125001d0046000816316fa5c0c0cc400f801e0022005c7730a5a002a007c003001e1f843e78035102e00740168032801f000402780290022000c40b89e1008e003c009895b0e8e02fc05a81550c7a00cc29280788027000440b800f008e000c4f080290066050c0288524801f00040238817000e000cbd0804f0022003c4ad87470d0e004c05f8479016a190a009c001001e00440148817000e000cbd08039000206ac017803f0026006408c810100d900e6000804f0006205c2668042805300040078003102e12d40038035005200e4bd0803b007a11e4021c0ff0d1d00f60008047060e12d400188170c8603fc343403b800200e40238817000e000cbd0800f006a00a4183863d0006205c9e080a28073004401a8b2d096a000c40b87cf0fc204cc36083350d7e151439787870bc21774019814b0efa4e0405f402d965a11e40168cc0806b04fc01940298006205c8ff800300520e8440b8403165a12d4008800f00720a1c01d808100b20514047808b008e00d201cc029165a12d401081ed028a095405d402980022cb40038011001e000c40b80290042010cbd0803b008a011c0258687007a12d440b80388097006c012855f044205e418f40478002000c40b88aa808b03e400140438052000c3e787e1165a05ec9074029965a00440078003102e00a40aa803b00161a7c2a286c524ce00cc05f80ca8077000c40b91ff102e055425a80bf0002001c00188172dde256c38a8051006500a6596881700ee000401d80290006205c021938f028d010e0008817000e000c01497a10022003c05f96ef007b02fc054403b800200a459684b50022003c001881709421e5c0a3812f00ee020499c8067011e02ec01ac0350c7602b43344035817e001cb77800280531a7c00187e10f9e2cb425a881717ee1b143978033005200d401cc1850cba02ea01ac003102e499c5968011017e052c31b812e803b000401b805f019100460018817251e496409b80290065003e0018817001e4a3c92c813706260c1405b805c801f00441a383030616002403f800f0006205c05f801d0f9e1f840498033005b0004015814317ea1cba00ec0010356025a00cc11100965de2009c001005a00ba008c00900fe003c05b82170432000418d8313061e001c18c8003102e004c14383a113c25e849ad87470021004e000800306260c3c0038319102e054cb6097a1028e004605f8c16801f205c19f80b50021000e40b800f016a000c19f8011816e0022007c009006600240278003102e00a4007867f002205cc05e801d00a500463ab81370025003e05c92350295000e00480010006003c33f88170022174400e80328023000c029800f801e013c00c8009102e00cc014813907b600440558012803b13342d08142802300040048033004600dc01780030022133402a803d00620124013868f00be21fc00685e9022225d484d401180ae024a007c00f102e011c066400f8032205c066800f02be008403a400f800206ac1f780190012205c0668003124200bc01981390526003c0b1801d002201ac07a80e92fe6038a008c02f082e00442e28039006a044201cc06d0386039a008c001005e03ac08a810d2ada25fc008401d8002000c40b80cd0032248400480330272003c0b18293005e06ac0c6803f003a00b604f81150bfa00b200ec02f082e205c00e803500da210405040358f621a4c3fa84ad002214bc5838978803b038408781af0075003e00081ab00de010c9a9800e8033002400c8033011602b400081208033205c0c28341000600d400e8039008a205c1ee807b009a20cc40e882f1b52023400c404d902e061419b83dd00f601346d38827010e004c6d6404d902e03341b183ef107234741b3927b033d011640b8185068200e402280731ace007402b8032808b000440b8185066e0d0400e803900e602240668363008a34646b28d0106aa08446718df7050a30ac003858d0066010c07e8479001e06447808d8c808b20b4364882d0eba205c0c283370682007401c832107ba01ec04480cd06c6345c67f82cd06aa08446708df707260d4469580e5017a0f34b0685af119637446c5403980722d945b1882d16c100e601c8b7510722dc201cc833105e2dba01ac81707ba000c01c808d00f600660ce86a50025000e0008817009e00240d580612836006401a804500c6019400180b502aa0d0c026865d01320f643c09757017604e498e87170e621d2400f80170042))) (q (ReplayFast.packedGroup 2 0x5ddc38885670dae000c2738429182605e460780c103dd000600080708007000c7fd4007800e0e2a00ac0010349004e003838e8023003c02f8110800b2cb429080150009001e00081ab0012002c00383ef014a02440178037006600c407b8049082e01f402f8877004e044400696ab020600146fa816901d9) (q (ReplayFast.packedGroup 1 0x21ec43e897511e2478c44b921d00fa016c23c80270c66050c00686932d56040c00285cd1bea5c043dd92df051e037400980070696000406d80150a6a) (ReplayFast.packedGroup 0 0x240198011001e04fc017800b006e105c0d580230122561c0bf887f10ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39519 : (runProg 6 (evenMask 217) (s39519,get4 s39519 0) p39519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3970 := (m.poolC true [62] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h24 h38 h44 h72 h80 h82 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s39519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3245,Z7141,(R u1 Z3 1)⟩,⟨Z901,Z4188,Z901,Z901⟩,⟨Z1643,Z5142,Z1643,Z1643⟩,⟨Z2563,Z6100,Z2563,Z2563⟩⟩,⟨⟨Z176,Z3380,(R Z7314 u82 82),Z176⟩,⟨(R u85 Z1123 85),Z4464,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 Z1857 104),(R Z5378 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2689,(R Z6475 u24 24),Z2689,Z2689⟩⟩,⟨⟨Z504,Z3632,(R Z7643 u24 24),Z504⟩,⟨(R u27 Z1377 27),(R Z4720 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2160,Z5569,Z2160,Z2160⟩,⟨(R Z2880 u40 40),(R Z6765 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u16 Z687 16),Z3827,(R (R Z7777 u44 44) u108 108),(R u16 Z687 16)⟩,⟨Z1515,Z5064,Z1515,Z1515⟩,⟨(R Z2377 u102 102),Z5796,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3101 u108 108),(R (R Z6985 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3269,Z7179,(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4260,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5168 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2594,(R Z6180 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u72 Z284 72),Z3443,Z7358,(R u72 Z284 72)⟩,⟨(R u85 Z1176 85),Z4528,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1901 101),Z5416,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2738 101),(R (R Z6544 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3665,(R (R (R Z7672 u24 24) u44 44) u108 108),(R u91 Z555 91)⟩,⟨Z1394,Z4919,Z1394,Z1394⟩,⟨Z2214,Z5656,Z2214,Z2214⟩,⟨(R u121 Z2938 121),Z6847,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z719 u80 80),Z3863,(R (R Z7825 u44 44) u108 108),(R Z719 u80 80)⟩,⟨Z1535,Z5083,Z1535,Z1535⟩,⟨Z2414,(R Z5857 u120 120),Z2414,Z2414⟩,⟨(R u121 Z3144 121),Z7028,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3291,(R (R (R Z7231 u24 24) u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1022,Z4324,Z1022,Z1022⟩,⟨(R Z1763 u102 102),(R Z5189 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2645,(R (R Z6265 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u72 Z385 72),Z3515,(R (R Z7506 u24 24) u82 82),(R u72 Z385 72)⟩,⟨Z1238,Z4592,Z1238,Z1238⟩,⟨(R u101 Z1998 101),Z5453,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2797,(R (R Z6633 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3745,Z7696,(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1426 91),Z4949,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2310 101),Z5722,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2954 57),(R Z6905 u24 24),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z770,Z4052,Z770,Z770⟩,⟨Z1552,Z5100,Z1552,Z1552⟩,⟨(R u16 Z2439 16),Z5990,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3182,Z7059,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,Z7259,(R u65 Z117 65)⟩,⟨(R u85 Z1079 85),Z4396,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1817,Z5312,Z1817,Z1817⟩,⟨Z2661,(R (R (R Z6375 u44 44) u82 82) u108 108),Z2661,Z2661⟩⟩,⟨⟨Z455,Z3579,(R Z7536 u82 82),Z455⟩,⟨Z1323,(R Z4660 u120 120),Z1323,Z1323⟩,⟨(R u121 Z2102 121),(R Z5490 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2824,Z6676,Z2824,Z2824⟩⟩,⟨⟨(R Z670 u69 69),Z3784,Z7738,(R Z670 u69 69)⟩,⟨Z1496,(R Z5038 u120 120),Z1496,Z1496⟩,⟨(R Z2350 u38 38),Z5754,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6929,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4132,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1590 91),Z5120,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2523 121),(R Z6046 u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3202,(R (R (R Z7111 u24 24) u44 44) u108 108),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3252,(R (R Z7153 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z908,Z4208,Z908,Z908⟩,⟨(R Z1653 u80 80),Z5150,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2570,(R (R Z6141 u44 44) u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u72 Z185 72),Z3386,(R Z7334 u24 24),(R u72 Z185 72)⟩,⟨(R u85 Z1131 85),Z4480,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1879 37),Z5400,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2696 u120 120),Z6494,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z509,Z3639,(R Z7649 u24 24),Z509⟩,⟨(R u91 Z1381 91),Z4732,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2164 u108 108),Z5596,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2915 57),Z6776,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z691,Z3833,(R (R Z7781 u44 44) u108 108),Z691⟩,⟨Z1519,(R Z5069 u120 120),Z1519,Z1519⟩,⟨Z2382,(R Z5812 u120 120),Z2382,Z2382⟩,⟨(R u57 Z3106 57),(R (R Z6994 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3273,Z7185,(R u65 Z33 65)⟩,⟨Z985,Z4276,Z985,Z985⟩,⟨Z1726,(R Z5174 u120 120),Z1726,Z1726⟩,⟨Z2616,Z6194,Z2616,Z2616⟩⟩,⟨⟨(R Z321 u8 8),Z3449,(R (R Z7378 u44 44) u108 108),(R Z321 u8 8)⟩,⟨Z1183,Z4544,Z1183,Z1183⟩,⟨(R u37 Z1970 37),Z5431,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6562,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z565,Z3708,(R Z7676 u24 24),Z565⟩,⟨(R u27 Z1398 27),Z4929,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2221 u108 108),(R Z5676 u120 120),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2942 121),Z6855,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z724,Z3873,(R (R Z7829 u44 44) u108 108),Z724⟩,⟨Z1539,Z5087,Z1539,Z1539⟩,⟨Z2420,(R Z5870 u120 120),Z2420,Z2420⟩,⟨Z3158,Z7037,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3297,(R Z7236 u24 24),(R u65 Z68 65)⟩,⟨(R Z1036 u82 82),Z4344,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1775,Z5193,Z1775,Z1775⟩,⟨Z2649,Z6270,Z2649,Z2649⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3540,(R Z7512 u82 82),(R u104 (R u72 Z395 72) 104)⟩,⟨(R Z1249 u120 120),(R Z4608 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u104 (R u72 Z2044 72) 104),Z5462,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R Z2804 u102 102),(R (R Z6640 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z640,Z3750,(R (R Z7714 u44 44) u108 108),Z640⟩,⟨(R u91 Z1430 91),Z4980,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2317 101),(R Z5734 u120 120),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2974 121),(R (R Z6910 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4080,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1559 27),Z5107,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u104 Z2463 104),(R (R Z6002 u44 44) u108 108),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3187,(R (R Z7083 u24 24) u82 82),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3339,(R (R Z7274 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4412,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1828,(R Z5323 u120 120),Z1828,Z1828⟩,⟨Z2665,(R Z6389 u82 82),Z2665,Z2665⟩⟩,⟨⟨Z475,Z3594,(R (R (R Z7549 u44 44) u82 82) u108 108),Z475⟩,⟨Z1330,Z4672,Z1330,Z1330⟩,⟨Z2122,Z5494,Z2122,Z2122⟩,⟨Z2850,(R Z6719 u24 24),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z674 16),Z3792,(R (R Z7751 u44 44) u108 108),(R u16 Z674 16)⟩,⟨Z1503,(R Z5043 u120 120),Z1503,Z1503⟩,⟨(R Z2355 u38 38),Z5773,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6955 u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z830,Z4148,Z830,Z830⟩,⟨(R u91 Z1597 91),Z5127,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,Z6066,Z2541,Z2541⟩,⟨Z3206,Z7119,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3260,(R (R Z7157 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u27 Z941 27),Z4228,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1657 u80 80),Z5155,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2581,Z6146,Z2581,Z2581⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3410,(R Z7341 u24 24),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1147 u82 82),Z4496,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1883 37),(R Z5404 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2700,(R (R Z6506 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u27 Z522 27),Z3645,(R Z7655 u24 24),(R u27 Z522 27)⟩,⟨(R u91 Z1385 91),Z4907,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2168,Z5605,Z2168,Z2168⟩,⟨(R u121 Z2930 121),(R Z6803 u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z705,Z3840,Z7793,Z705⟩,⟨Z1527,Z5073,Z1527,Z1527⟩,⟨Z2392,(R Z5847 u120 120),Z2392,Z2392⟩,⟨(R u57 Z3118 57),(R (R Z7002 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3277,(R Z7205 u82 82),(R u1 Z37 1)⟩,⟨Z999,Z4292,Z999,Z999⟩,⟨Z1752,(R Z5179 u120 120),Z1752,Z1752⟩,⟨Z2627,(R (R Z6207 u44 44) u108 108),Z2627,Z2627⟩⟩,⟨⟨Z326,Z3488,(R (R Z7382 u44 44) u108 108),Z326⟩,⟨(R u85 Z1189 85),Z4560,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1974 37),Z5441,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2768,(R (R Z6573 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z582 16),Z3716,(R Z7682 u24 24),(R u16 Z582 16)⟩,⟨(R u27 Z1402 27),Z4936,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2281 37),Z5711,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2946,(R (R Z6866 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z729 16),Z3879,Z7837,(R u16 Z729 16)⟩,⟨Z1543,Z5091,Z1543,Z1543⟩,⟨Z2429,Z5954,Z2429,Z2429⟩,⟨Z3172,Z7044,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3306,Z7244,(R u1 Z89 1)⟩,⟨Z1040,(R Z4356 u120 120),Z1040,Z1040⟩,⟨Z1791,Z5233,Z1791,Z1791⟩,⟨Z2653,(R (R Z6353 u24 24) u82 82),Z2653,Z2653⟩⟩,⟨⟨(R u1 Z411 1),Z3568,(R Z7517 u82 82),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4624,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2064,Z5473,Z2064,Z2064⟩,⟨Z2810,(R (R Z6645 u44 44) u108 108),Z2810,Z2810⟩⟩,⟨⟨Z647,Z3757,Z7719,Z647⟩,⟨(R Z1473 u21 21),(R Z5008 u120 120),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2329,Z5740,Z2329,Z2329⟩,⟨(R u121 Z2978 121),Z6916,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4100,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1566 27),(R Z5111 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6006,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3194,(R (R (R Z7088 u44 44) u82 82) u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z141,Z3353,Z7279,Z141⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4428,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5364,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2675,(R Z6456 u24 24),Z2675,Z2675⟩⟩,⟨⟨Z482,Z3603,(R Z7555 u82 82),Z482⟩,⟨Z1352,Z4688,Z1352,Z1352⟩,⟨Z2136,(R Z5503 u120 120),Z2136,Z2136⟩,⟨(R Z2855 u120 120),(R (R Z6741 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z678,Z3813,Z7756,Z678⟩,⟨Z1507,(R Z5052 u120 120),Z1507,Z1507⟩,⟨Z2361,(R Z5779 u120 120),Z2361,Z2361⟩,⟨Z3074,(R (R (R Z6975 u24 24) u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4164,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u16 Z1609 16),Z5133,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2552,(R (R Z6076 u44 44) u108 108),Z2552,Z2552⟩,⟨Z3210,Z7125,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3265,(R Z7174 u82 82),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),Z4244,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5161 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2590 u82 82),Z6170,(R Z2590 u82 82),(R Z2590 u82 82)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3417,Z7349,(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1170 u21 21) u24 24),Z4512,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u101 Z1895 101),(R Z5412 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),Z6520,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3654,(R (R (R Z7668 u24 24) u44 44) u108 108),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),Z4914,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2188,Z5635,Z2188,Z2188⟩,⟨(R u121 Z2934 121),(R (R Z6832 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z715,Z3859,(R (R Z7821 u44 44) u108 108),Z715⟩,⟨Z1531,Z5078,Z1531,Z1531⟩,⟨Z2406,Z5851,Z2406,Z2406⟩,⟨(R u121 Z3137 121),(R (R Z7019 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3281,(R Z7212 u82 82),(R u1 Z41 1)⟩,⟨(R Z1010 u24 24),Z4308,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1759 u102 102),(R Z5183 u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2639,(R Z6245 u24 24),Z2639,Z2639⟩⟩,⟨⟨(R u72 Z335 72),Z3496,(R (R Z7501 u24 24) u82 82),(R u72 Z335 72)⟩,⟨(R u72 Z1230 72),(R Z4576 u120 120),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5447,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R Z2777 u38 38),(R (R Z6629 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z612 u80 80),Z3724,Z7691,(R Z612 u80 80)⟩,⟨(R u91 Z1422 91),Z4945,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2291 37),Z5716,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2950 57),Z6878,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z739,Z3883,Z739,Z739⟩,⟨Z1548,Z5095,Z1548,Z1548⟩,⟨Z2433,Z5968,Z2433,Z2433⟩,⟨Z3176,Z7050,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3314 u120 120),Z7253,(R u1 Z99 1)⟩,⟨(R u85 Z1072 85),Z4372,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1812,(R Z5294 u120 120),Z1812,Z1812⟩,⟨Z2657,(R Z6364 u82 82),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z437 65),Z3574,(R Z7525 u82 82),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4644,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2086,Z5480,Z2086,Z2086⟩,⟨Z2815,(R (R Z6652 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨(R Z665 u69 69),Z3774,Z7727,(R Z665 u69 69)⟩,⟨(R u85 Z1482 85),Z5024,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2341,(R Z5749 u120 120),Z2341,Z2341⟩,⟨(R u121 Z2982 121),(R (R Z6925 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4116,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1580 91),Z5115,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2497 57),Z6025,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3198,(R Z7092 u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3373,(R (R Z7308 u24 24) u82 82),(R Z164 u8 8)⟩,⟨Z1114,Z4448,Z1114,Z1114⟩,⟨(R u104 Z1850 104),Z5371,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2682,(R (R (R Z6467 u24 24) u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z497,Z3616,(R Z7564 u82 82),Z497⟩,⟨(R Z1357 u82 82),Z4704,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R Z2143 u44 44),Z5507,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2860,Z6755,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z683 16),Z3820,Z7765,(R u16 Z683 16)⟩,⟨Z1511,Z5057,Z1511,Z1511⟩,⟨Z2368,(R Z5785 u120 120),Z2368,Z2368⟩,⟨Z3093,(R Z6979 u24 24),Z3093,Z3093⟩⟩,⟨⟨Z894,Z4177,Z894,Z894⟩,⟨(R Z1628 u24 24),Z5137,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2558,Z6086,Z2558,Z2558⟩,⟨Z3233,Z7134,Z3233,Z3233⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3246,Z7142,(R u1 Z5 1)⟩,⟨Z904,Z4192,Z904,Z904⟩,⟨Z1645,(R Z5144 u120 120),Z1645,Z1645⟩,⟨Z2565,Z6106,Z2565,Z2565⟩⟩,⟨⟨(R u72 Z178 72),Z3382,(R Z7317 u82 82),(R u72 Z178 72)⟩,⟨(R u85 Z1125 85),Z4468,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1860,Z5379,Z1860,Z1860⟩,⟨Z2693,(R Z6477 u24 24),Z2693,Z2693⟩⟩,⟨⟨Z506,Z3633,(R (R (R Z7645 u24 24) u44 44) u108 108),Z506⟩,⟨(R u91 Z1378 91),Z4724,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2161,Z5587,Z2161,Z2161⟩,⟨(R Z2881 u24 24),Z6768,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z688,Z3828,(R (R Z7778 u44 44) u108 108),Z688⟩,⟨Z1516,Z5065,Z1516,Z1516⟩,⟨(R Z2379 u102 102),(R Z5798 u120 120),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3102 u108 108),Z6986,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3270,(R (R Z7181 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4264,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5171,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2600,Z6190,Z2600,Z2600⟩⟩,⟨⟨(R u72 Z287 72),Z3445,Z7359,(R u72 Z287 72)⟩,⟨(R u85 Z1177 85),Z4532,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5417,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u101 Z2740 101),Z6552,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3666,(R Z7673 u24 24),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),Z4920,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2217 u108 108),(R Z5659 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z6849 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z720 u80 80),Z3864,(R (R Z7826 u44 44) u108 108),(R Z720 u80 80)⟩,⟨Z1536,(R Z5084 u120 120),Z1536,Z1536⟩,⟨Z2415,(R Z5863 u120 120),Z2415,Z2415⟩,⟨(R u121 Z3149 121),Z7031,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3293,(R Z7232 u24 24),(R u65 Z63 65)⟩,⟨Z1033,Z4328,Z1033,Z1033⟩,⟨Z1765,Z5190,Z1765,Z1765⟩,⟨Z2646,(R (R Z6266 u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3531,(R (R Z7507 u24 24) u82 82),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u72 Z1239 72),Z4596,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u101 Z1999 101),Z5457,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6634 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z618,Z3746,(R (R Z7698 u44 44) u108 108),Z618⟩,⟨(R u91 Z1427 91),Z4959,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2311 101),Z5725,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2955 57),Z6906,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4064,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,Z5101,Z1553,Z1553⟩,⟨(R u16 Z2445 16),Z5993,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3183,(R (R Z7061 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3322,Z7261,(R u65 Z118 65)⟩,⟨(R u85 Z1081 85),Z4400,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1818,Z5315,Z1818,Z1818⟩,⟨Z2662,(R Z6377 u82 82),Z2662,Z2662⟩⟩,⟨⟨Z459,Z3589,(R (R (R Z7546 u44 44) u82 82) u108 108),Z459⟩,⟨Z1324,Z4664,Z1324,Z1324⟩,⟨(R u121 Z2106 121),Z5491,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2827,Z6678,Z2827,Z2827⟩⟩,⟨⟨Z671,Z3786,(R (R Z7748 u44 44) u108 108),Z671⟩,⟨Z1500,Z5039,Z1500,Z1500⟩,⟨(R Z2351 u38 38),Z5759,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6947 u24 24) u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4136,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1591 91),Z5121,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2525 121),(R Z6048 u82 82),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3203,(R Z7113 u24 24),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3257,(R (R Z7154 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z909,Z4216,Z909,Z909⟩,⟨Z1654,Z5151,Z1654,Z1654⟩,⟨Z2573,(R (R Z6142 u44 44) u108 108),Z2573,Z2573⟩⟩,⟨⟨(R u72 Z186 72),Z3388,(R (R (R Z7336 u24 24) u44 44) u108 108),(R u72 Z186 72)⟩,⟨Z1135,Z4484,Z1135,Z1135⟩,⟨(R u37 Z1880 37),Z5401,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2697,Z6496,Z2697,Z2697⟩⟩,⟨⟨Z510,Z3641,(R Z7650 u24 24),Z510⟩,⟨(R u91 Z1382 91),Z4904,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2165 u108 108),Z5598,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2916 57),(R Z6795 u82 82),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z702,Z3835,Z7785,Z702⟩,⟨Z1524,Z5070,Z1524,Z1524⟩,⟨Z2383,(R Z5819 u120 120),Z2383,Z2383⟩,⟨(R u57 Z3110 57),Z6995,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3274,Z7187,(R (R u65 Z34 65) u69 69)⟩,⟨Z989,Z4280,Z989,Z989⟩,⟨(R Z1734 u38 38),Z5175,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2621,Z6196,Z2621,Z2621⟩⟩,⟨⟨(R Z322 u8 8),Z3469,(R (R Z7379 u44 44) u108 108),(R Z322 u8 8)⟩,⟨(R u85 Z1186 85),Z4548,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1971 37),Z5432,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2753,Z6564,Z2753,Z2753⟩⟩,⟨⟨(R u16 Z570 16),Z3710,(R Z7678 u24 24),(R u16 Z570 16)⟩,⟨(R u27 Z1399 27),Z4930,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2222,(R Z5689 u120 120),Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R (R Z6863 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z726 16),Z3874,(R (R Z7830 u44 44) u108 108),(R u16 Z726 16)⟩,⟨Z1540,Z5088,Z1540,Z1540⟩,⟨Z2421,(R Z5871 u120 120),Z2421,Z2421⟩,⟨Z3160,(R Z7039 u82 82),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3300,Z7238,(R u65 Z70 65)⟩,⟨(R Z1037 u82 82),Z4348,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1787,Z5213,Z1787,Z1787⟩,⟨Z2650,Z6274,Z2650,Z2650⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3563,(R Z7513 u82 82),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1254,Z4612,Z1254,Z1254⟩,⟨(R u104 (R u72 Z2046 72) 104),Z5467,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6642 u44 44) u108 108),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z642,Z3752,(R (R Z7715 u44 44) u108 108),Z642⟩,⟨Z1447,Z4984,Z1447,Z1447⟩,⟨(R u101 Z2320 101),Z5735,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2975 121),Z6911,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4084,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1560 27),Z5108,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2464,(R (R Z6003 u44 44) u108 108),Z2464,Z2464⟩,⟨Z3188,(R Z7084 u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3341,(R (R Z7275 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4416,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1834,Z5325,Z1834,Z1834⟩,⟨Z2666,(R Z6391 u82 82),Z2666,Z2666⟩⟩,⟨⟨Z478,Z3596,(R (R (R Z7550 u44 44) u82 82) u108 108),Z478⟩,⟨Z1331,Z4676,Z1331,Z1331⟩,⟨Z2124,Z5496,Z2124,Z2124⟩,⟨Z2852,Z6722,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z675 16),Z3799,(R (R Z7752 u44 44) u108 108),(R u16 Z675 16)⟩,⟨Z1504,Z5044,Z1504,Z1504⟩,⟨Z2356,Z5774,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6956 u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4152,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1598 91),Z5128,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2547,(R (R Z6073 u44 44) u108 108),Z2547,Z2547⟩,⟨Z3207,(R (R Z7121 u44 44) u108 108),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3262,Z7164,(R u1 Z17 1)⟩,⟨(R u27 Z945 27),Z4232,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1658 u80 80),Z5156,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2584,Z6148,Z2584,Z2584⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3412,Z7343,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1148,(R Z4500 u120 120),Z1148,Z1148⟩,⟨(R u37 Z1885 37),Z5405,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2703 37),(R (R Z6508 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z524 27),Z3649,(R Z7656 u24 24),(R u27 Z524 27)⟩,⟨(R u91 Z1387 91),Z4908,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2169 u108 108),Z5606,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2931 121),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z706,Z3841,(R (R Z7818 u44 44) u108 108),Z706⟩,⟨Z1528,Z5074,Z1528,Z1528⟩,⟨Z2401,(R Z5848 u120 120),Z2401,Z2401⟩,⟨(R u57 Z3123 57),(R (R Z7016 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3278,(R Z7206 u82 82),(R u1 Z38 1)⟩,⟨Z1003,Z4296,Z1003,Z1003⟩,⟨Z1753,Z5180,Z1753,Z1753⟩,⟨Z2630,(R (R Z6208 u44 44) u108 108),Z2630,Z2630⟩⟩,⟨⟨(R u72 Z331 72),Z3489,Z7384,(R u72 Z331 72)⟩,⟨(R u85 Z1190 85),Z4564,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5443,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2771,(R (R Z6574 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R Z589 u44 44),Z3718,(R Z7683 u24 24),(R Z589 u44 44)⟩,⟨(R u27 Z1403 27),Z4938,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2284 37),(R Z5713 u120 120),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2947 57),(R (R Z6867 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z732 16),Z3880,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1544,Z5092,Z1544,Z1544⟩,⟨Z2430,Z5958,Z2430,Z2430⟩,⟨Z3173,(R (R Z7046 u44 44) u108 108),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3309,Z7245,(R u1 Z90 1)⟩,⟨(R Z1041 u82 82),Z4360,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1799,Z5236,Z1799,Z1799⟩,⟨Z2654,(R Z6358 u82 82),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z415 1),Z3569,(R Z7520 u82 82),(R u1 Z415 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4628,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2067 57),Z5474,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2811,(R (R Z6646 u44 44) u108 108),Z2811,Z2811⟩⟩,⟨⟨Z650,Z3760,Z7720,Z650⟩,⟨(R u85 Z1475 85),Z5010,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2330,Z5741,Z2330,Z2330⟩,⟨(R u121 Z2979 121),(R Z6920 u24 24),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4104,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1570 27),Z5112,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2488,Z6008,Z2488,Z2488⟩,⟨Z3195,(R Z7089 u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z161,Z3355,Z7280,Z161⟩,⟨Z1095,Z4432,Z1095,Z1095⟩,⟨(R u104 Z1845 104),Z5366,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2676,(R Z6460 u24 24),Z2676,Z2676⟩⟩,⟨⟨Z484,Z3613,(R Z7558 u82 82),Z484⟩,⟨(R Z1354 u82 82),Z4692,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R Z2138 u44 44),(R Z5504 u120 120),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z2856 u120 120),Z6747,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z679,Z3814,Z7760,Z679⟩,⟨Z1508,(R Z5053 u120 120),Z1508,Z1508⟩,⟨Z2362,Z5780,Z2362,Z2362⟩,⟨(R Z3075 u44 44),(R Z6976 u24 24),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z884,Z4168,Z884,Z884⟩,⟨(R u16 Z1616 16),(R Z5134 u120 120),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2553,Z6078,Z2553,Z2553⟩,⟨Z3211,Z7128,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3266,(R Z7176 u24 24),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),Z4248,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5162,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2591 u82 82),(R Z6177 u82 82),(R Z2591 u82 82),(R Z2591 u82 82)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3420,Z7350,(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1172 u21 21) u24 24),Z4516,(R (R Z1172 u21 21) u24 24),(R (R Z1172 u21 21) u24 24)⟩,⟨(R u101 Z1896 101),(R Z5413 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),(R (R Z6541 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3656,(R (R (R Z7669 u24 24) u44 44) u108 108),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z4915,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2193 u44 44),(R Z5647 u120 120),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2935 121),Z6833,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z716,Z3860,(R (R Z7822 u44 44) u108 108),Z716⟩,⟨Z1532,Z5079,Z1532,Z1532⟩,⟨Z2407,Z5852,Z2407,Z2407⟩,⟨(R u121 Z3138 121),(R (R Z7020 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3282,(R Z7213 u82 82),(R u1 Z42 1)⟩,⟨(R Z1011 u24 24),Z4312,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1760 u102 102),Z5184,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2641,(R Z6247 u24 24),Z2641,Z2641⟩⟩,⟨⟨(R Z352 u69 69),Z3508,(R (R Z7502 u24 24) u82 82),(R Z352 u69 69)⟩,⟨Z1232,Z4580,Z1232,Z1232⟩,⟨(R u101 Z1995 101),(R Z5450 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2778 u38 38),(R (R Z6630 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3739,Z7693,(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1423 91),Z4946,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2299,Z5718,Z2299,Z2299⟩,⟨(R u57 Z2951 57),Z6880,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z765,Z3884,Z765,Z765⟩,⟨Z1549,Z5096,Z1549,Z1549⟩,⟨Z2434,(R Z5973 u82 82),Z2434,Z2434⟩,⟨Z3178,(R Z7054 u82 82),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3315 u120 120),Z7254,(R u1 Z101 1)⟩,⟨(R u85 Z1073 85),Z4376,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1813,(R Z5299 u120 120),Z1813,Z1813⟩,⟨Z2658,(R Z6365 u82 82),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z441 65),Z3575,(R Z7526 u82 82),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4648,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2093 121),(R Z5484 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2816,Z6654,Z2816,Z2816⟩⟩,⟨⟨(R Z666 u69 69),Z3775,Z7728,(R Z666 u69 69)⟩,⟨Z1483,(R Z5032 u120 120),Z1483,Z1483⟩,⟨Z2342,Z5750,Z2342,Z2342⟩,⟨Z2998,Z6926,Z2998,Z2998⟩⟩,⟨⟨(R u16 Z790 16),Z4120,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1584 91),Z5116,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2511,Z6027,Z2511,Z2511⟩,⟨Z3199,(R Z7094 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3375,(R Z7309 u82 82),(R Z166 u8 8)⟩,⟨Z1115,Z4452,Z1115,Z1115⟩,⟨(R u104 Z1851 104),Z5372,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2683,(R (R (R Z6468 u24 24) u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨Z498,Z3617,(R Z7633 u24 24),Z498⟩,⟨(R Z1358 u82 82),Z4708,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2148,Z5508,Z2148,Z2148⟩,⟨Z2861,(R (R Z6757 u44 44) u108 108),Z2861,Z2861⟩⟩,⟨⟨(R u16 Z684 16),Z3823,Z7767,(R u16 Z684 16)⟩,⟨Z1512,Z5058,Z1512,Z1512⟩,⟨Z2371,Z5786,Z2371,Z2371⟩,⟨Z3096,(R Z6980 u24 24),Z3096,Z3096⟩⟩,⟨⟨Z895,Z4179,Z895,Z895⟩,⟨Z1634,Z5138,Z1634,Z1634⟩,⟨Z2559,Z6092,Z2559,Z2559⟩,⟨Z3234,Z7136,Z3234,Z3234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3247,Z7144,(R u1 Z6 1)⟩,⟨Z905,Z4196,Z905,Z905⟩,⟨Z1647,Z5145,Z1647,Z1647⟩,⟨Z2567,Z6134,Z2567,Z2567⟩⟩,⟨⟨(R u72 Z179 72),Z3384,(R Z7318 u82 82),(R u72 Z179 72)⟩,⟨(R u85 Z1129 85),Z4472,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 Z1863 104),Z5383,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2694 u120 120),(R Z6480 u24 24),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z507,Z3635,(R Z7646 u24 24),Z507⟩,⟨(R u91 Z1379 91),Z4728,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2162,Z5591,Z2162,Z2162⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6772 u44 44) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z689,Z3829,(R (R Z7779 u44 44) u108 108),Z689⟩,⟨Z1517,Z5066,Z1517,Z1517⟩,⟨(R Z2380 u102 102),Z5800,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3103 u108 108),Z6988,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3271,Z7182,(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z4268,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5172,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2606,Z6191,Z2606,Z2606⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3446,(R (R Z7363 u44 44) u108 108),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1178 85),Z4536,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1958,Z5424,Z1958,Z1958⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6554,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3670,(R Z7674 u24 24),(R u91 Z558 91)⟩,⟨(R u27 Z1396 27),Z4925,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2219 u108 108),Z5660,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2940 121),Z6850,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z721 u80 80),Z3866,(R (R Z7827 u44 44) u108 108),(R Z721 u80 80)⟩,⟨Z1537,Z5085,Z1537,Z1537⟩,⟨Z2416,(R Z5865 u120 120),Z2416,Z2416⟩,⟨(R u121 Z3150 121),Z7033,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3294,(R Z7233 u24 24),(R u65 Z65 65)⟩,⟨Z1034,Z4332,Z1034,Z1034⟩,⟨Z1773,Z5191,Z1773,Z1773⟩,⟨Z2647,(R (R Z6267 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3536,(R (R Z7509 u24 24) u82 82),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u72 Z1241 72),Z4600,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u101 Z2000 101),(R Z5460 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6636 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z621,Z3747,(R (R Z7712 u44 44) u108 108),Z621⟩,⟨(R u91 Z1428 91),Z4971,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),Z5732,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2956 57),Z6907,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4072,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1554 27),Z5105,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2451 16),Z5994,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3184,Z7062,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3326,(R (R Z7272 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u85 Z1083 85),Z4404,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1821,Z5318,Z1821,Z1821⟩,⟨Z2663,(R Z6379 u82 82),Z2663,Z2663⟩⟩,⟨⟨Z471,Z3591,(R (R (R Z7547 u44 44) u82 82) u108 108),Z471⟩,⟨Z1327,Z4668,Z1327,Z1327⟩,⟨Z2112,Z5492,Z2112,Z2112⟩,⟨Z2830,Z6692,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z672 16),Z3787,(R (R Z7749 u44 44) u108 108),(R u16 Z672 16)⟩,⟨Z1501,Z5040,Z1501,Z1501⟩,⟨(R Z2353 u38 38),Z5771,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6949 u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4140,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1592 91),(R Z5123 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),Z6060,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3204,(R Z7114 u24 24),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3258,(R (R Z7155 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z936,Z4220,Z936,Z936⟩,⟨(R Z1655 u80 80),(R Z5153 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2578,(R (R Z6143 u44 44) u108 108),Z2578,Z2578⟩⟩,⟨⟨Z187,Z3390,(R Z7337 u24 24),Z187⟩,⟨Z1136,Z4488,Z1136,Z1136⟩,⟨(R u37 Z1881 37),Z5402,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2698 u120 120),Z6497,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z511,Z3642,(R (R (R Z7653 u24 24) u44 44) u108 108),Z511⟩,⟨(R u91 Z1383 91),Z4905,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2166 u108 108),Z5599,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2924 57),(R (R (R Z6799 u44 44) u82 82) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z703,Z3837,Z7789,Z703⟩,⟨Z1525,Z5071,Z1525,Z1525⟩,⟨Z2388,Z5840,Z2388,Z2388⟩,⟨(R u57 Z3111 57),Z6997,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨Z35,Z3275,(R (R Z7203 u24 24) u82 82),Z35⟩,⟨Z992,Z4284,Z992,Z992⟩,⟨(R Z1735 u38 38),Z5176,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2623,(R (R Z6205 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R Z323 u8 8),Z3470,(R (R Z7380 u44 44) u108 108),(R Z323 u8 8)⟩,⟨(R u85 Z1187 85),Z4552,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1972 37),Z5436,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2764,Z6566,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z576 16),Z3713,(R Z7679 u24 24),(R u16 Z576 16)⟩,⟨(R u27 Z1400 27),Z4932,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2276,(R Z5704 u120 120),Z2276,Z2276⟩,⟨(R u121 Z2944 121),(R (R Z6864 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z727 16),Z3875,(R (R Z7831 u44 44) u108 108),(R u16 Z727 16)⟩,⟨Z1541,Z5089,Z1541,Z1541⟩,⟨Z2424,Z5872,Z2424,Z2424⟩,⟨Z3161,(R Z7041 u24 24),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3302,(R (R Z7241 u44 44) u108 108),(R Z87 u82 82)⟩,⟨(R Z1038 u82 82),Z4352,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1788,(R Z5218 u120 120),Z1788,Z1788⟩,⟨Z2651,Z6282,Z2651,Z2651⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3564,(R (R (R Z7515 u44 44) u82 82) u108 108),(R (R u72 Z400 72) u80 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4616,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z5469 u120 120),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2806,(R (R Z6643 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z643,Z3754,(R (R Z7716 u44 44) u108 108),Z643⟩,⟨(R Z1469 u21 21),Z5003,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2322 101),Z5736,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2976 121),Z6913,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4088,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1564 27),Z5109,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u104 Z2469 104),(R (R Z6004 u44 44) u108 108),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3192,(R Z7085 u82 82),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,(R (R Z7276 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4420,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5326,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2667,(R Z6454 u24 24),Z2667,Z2667⟩⟩,⟨⟨Z480,Z3599,(R (R (R Z7551 u44 44) u82 82) u108 108),Z480⟩,⟨Z1345,(R Z4680 u120 120),Z1345,Z1345⟩,⟨Z2134,Z5497,Z2134,Z2134⟩,⟨(R Z2853 u120 120),(R (R Z6724 u44 44) u108 108),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z676,Z3810,(R (R Z7753 u44 44) u108 108),Z676⟩,⟨Z1505,(R Z5047 u120 120),Z1505,Z1505⟩,⟨Z2358,(R Z5775 u120 120),Z2358,Z2358⟩,⟨Z3052,(R Z6958 u82 82),Z3052,Z3052⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4156,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1603,Z5129,Z1603,Z1603⟩,⟨Z2548,(R (R Z6074 u44 44) u108 108),Z2548,Z2548⟩,⟨Z3208,Z7122,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3263,Z7167,(R u1 Z18 1)⟩,⟨(R u27 Z954 27),Z4236,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1659,Z5158,Z1659,Z1659⟩,⟨Z2588,Z6150,Z2588,Z2588⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3413,(R (R Z7346 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1167,Z4504,Z1167,Z1167⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5408 u120 120),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2712 37),Z6512,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3652,(R Z7658 u24 24),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),Z4910,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2170,Z5607,Z2170,Z2170⟩,⟨(R u121 Z2932 121),(R Z6823 u24 24),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z707,Z3854,(R (R Z7819 u44 44) u108 108),Z707⟩,⟨Z1529,Z5075,Z1529,Z1529⟩,⟨Z2403,(R Z5849 u120 120),Z2403,Z2403⟩,⟨(R u121 Z3132 121),(R (R Z7017 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3279,(R (R (R Z7208 u44 44) u82 82) u108 108),(R u1 Z39 1)⟩,⟨Z1004,(R Z4300 u120 120),Z1004,Z1004⟩,⟨Z1754,Z5181,Z1754,Z1754⟩,⟨Z2632,Z6210,Z2632,Z2632⟩⟩,⟨⟨(R u72 Z332 72),Z3491,Z7385,(R u72 Z332 72)⟩,⟨Z1194,Z4568,Z1194,Z1194⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5445,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z2774 u38 38),(R (R Z6576 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z593,Z3721,(R Z7685 u24 24),Z593⟩,⟨(R u27 Z1404 27),Z4941,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2285 37),Z5714,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2948 57),(R (R Z6868 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z733 16),Z3881,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1546,Z5093,Z1546,Z1546⟩,⟨Z2431,Z5965,Z2431,Z2431⟩,⟨Z3174,Z7047,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3311 u120 120),(R (R Z7250 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u85 Z1069 85),Z4364,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1800,Z5261,Z1800,Z1800⟩,⟨Z2655,(R Z6360 u82 82),Z2655,Z2655⟩⟩,⟨⟨Z429,Z3570,(R Z7522 u82 82),Z429⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4632,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2070 57),Z5478,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2813,(R (R Z6648 u44 44) u108 108),Z2813,Z2813⟩⟩,⟨⟨Z654,Z3762,Z7723,Z654⟩,⟨Z1476,Z5011,Z1476,Z1476⟩,⟨Z2332,(R Z5747 u120 120),Z2332,Z2332⟩,⟨(R u121 Z2980 121),Z6921,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4108 u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1571 27),Z5113,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),Z6010,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3196,(R Z7090 u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3359,Z7284,(R Z162 u8 8)⟩,⟨Z1112,Z4436,Z1112,Z1112⟩,⟨Z1847,Z5367,Z1847,Z1847⟩,⟨Z2677,(R (R (R Z6465 u24 24) u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z485,Z3614,(R Z7559 u82 82),Z485⟩,⟨(R Z1355 u82 82),(R Z4696 u120 120),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2140 u44 44),(R Z5505 u120 120),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2857 u120 120),(R Z6750 u82 82),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z680,Z3816,Z7763,Z680⟩,⟨Z1509,Z5054,Z1509,Z1509⟩,⟨Z2365,(R Z5783 u120 120),Z2365,Z2365⟩,⟨(R Z3076 u44 44),(R Z6977 u24 24),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z885,Z4172,Z885,Z885⟩,⟨(R u16 Z1618 16),Z5135,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2554,Z6080,Z2554,Z2554⟩,⟨Z3219,(R (R Z7130 u44 44) u108 108),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3267,Z7177,(R u65 Z23 65)⟩,⟨(R u91 Z971 91),Z4252,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5163,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2592 u82 82),(R Z6178 u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3432,(R (R Z7355 u44 44) u108 108),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1173 u24 24),Z4520,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1898 101),(R Z5414 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2734 101),(R (R Z6542 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3661,(R (R (R Z7670 u24 24) u44 44) u108 108),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),(R Z4917 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2194 u44 44),(R Z5648 u120 120),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2936 121),Z6835,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z717,Z3861,(R (R Z7823 u44 44) u108 108),Z717⟩,⟨Z1533,Z5081,Z1533,Z1533⟩,⟨Z2409,(R Z5853 u120 120),Z2409,Z2409⟩,⟨(R u121 Z3142 121),(R (R Z7021 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3283,(R Z7228 u24 24),(R u1 Z43 1)⟩,⟨(R Z1014 u24 24),Z4316,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1761 u102 102),(R Z5187 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2642,Z6254,Z2642,Z2642⟩⟩,⟨⟨(R u72 Z382 72),Z3509,(R (R Z7503 u24 24) u82 82),(R u72 Z382 72)⟩,⟨(R u72 Z1233 72),Z4584,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z1996 101),Z5451,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2779 u38 38),(R (R Z6631 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3742,Z7694,(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1424 91),Z4947,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2304 101),Z5719,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2952 57),(R (R Z6894 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z766,Z3885,Z766,Z766⟩,⟨Z1550,(R Z5098 u120 120),Z1550,Z1550⟩,⟨Z2435,Z5986,Z2435,Z2435⟩,⟨Z3180,(R Z7056 u24 24),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3316 u120 120),Z7256,(R u65 Z115 65)⟩,⟨(R u85 Z1075 85),Z4384,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨Z1814,Z5305,Z1814,Z1814⟩,⟨Z2659,(R (R (R Z6373 u44 44) u82 82) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z443 65),Z3577,(R Z7528 u82 82),(R u65 Z443 65)⟩,⟨Z1307,Z4652,Z1307,Z1307⟩,⟨(R u121 Z2096 121),Z5485,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2819,Z6662,Z2819,Z2819⟩⟩,⟨⟨(R Z668 u69 69),Z3776,(R (R Z7734 u44 44) u108 108),(R Z668 u69 69)⟩,⟨(R u85 Z1487 85),Z5035,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2345,Z5751,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6927,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z793 16),Z4124,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1585 91),Z5117,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2516 121),Z6030,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3200,(R Z7108 u24 24),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3376,(R Z7311 u82 82),(R Z167 u8 8)⟩,⟨(R (R Z1117 u21 21) u24 24),(R Z4456 u120 120),(R (R Z1117 u21 21) u24 24),(R (R Z1117 u21 21) u24 24)⟩,⟨Z1854,Z5376,Z1854,Z1854⟩,⟨Z2687,(R Z6469 u24 24),Z2687,Z2687⟩⟩,⟨⟨Z499,Z3619,(R (R (R Z7636 u24 24) u44 44) u108 108),Z499⟩,⟨(R u27 Z1363 27),(R Z4712 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2150,Z5535,Z2150,Z2150⟩,⟨Z2864,Z6758,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z685 16),Z3824,Z7768,(R u16 Z685 16)⟩,⟨Z1513,Z5059,Z1513,Z1513⟩,⟨Z2374,Z5787,Z2374,Z2374⟩,⟨(R Z3099 u108 108),(R Z6981 u24 24),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z896,Z4180,Z896,Z896⟩,⟨Z1636,Z5139,Z1636,Z1636⟩,⟨Z2560,Z6094,Z2560,Z2560⟩,⟨Z3239,(R (R Z7138 u44 44) u108 108),Z3239,Z3239⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3251,(R (R Z7152 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z906,Z4204,Z906,Z906⟩,⟨Z1650,Z5148,Z1650,Z1650⟩,⟨Z2568,Z6136,Z2568,Z2568⟩⟩,⟨⟨(R u72 Z184 72),Z3385,(R Z7333 u24 24),(R u72 Z184 72)⟩,⟨(R u85 Z1130 85),Z4476,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1868 u108 108),Z5388,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2695 u120 120),(R Z6488 u24 24),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z508,Z3637,(R Z7648 u24 24),Z508⟩,⟨(R u91 Z1380 91),Z4729,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2163,Z5595,Z2163,Z2163⟩,⟨(R (R Z2885 u24 24) u40 40),Z6773,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z690,Z3830,(R (R Z7780 u44 44) u108 108),Z690⟩,⟨Z1518,Z5067,Z1518,Z1518⟩,⟨(R Z2381 u102 102),Z5805,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3105,Z6989,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3272,Z7184,(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z4272,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,Z5173,Z1712,Z1712⟩,⟨Z2613,Z6192,Z2613,Z2613⟩⟩,⟨⟨Z300,Z3447,(R (R Z7377 u44 44) u108 108),Z300⟩,⟨Z1181,(R Z4540 u120 120),Z1181,Z1181⟩,⟨(R u37 Z1969 37),Z5428,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6556,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z560,Z3706,(R Z7675 u24 24),Z560⟩,⟨(R u27 Z1397 27),Z4926,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2220 u108 108),Z5661,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2941 121),Z6854,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z723 u80 80),Z3868,(R (R Z7828 u44 44) u108 108),(R Z723 u80 80)⟩,⟨Z1538,Z5086,Z1538,Z1538⟩,⟨Z2418,(R Z5869 u120 120),Z2418,Z2418⟩,⟨Z3155,Z7035,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3296,(R Z7235 u24 24),(R u65 Z66 65)⟩,⟨Z1035,Z4336,Z1035,Z1035⟩,⟨Z1774,Z5192,Z1774,Z1774⟩,⟨Z2648,(R (R Z6268 u44 44) u108 108),Z2648,Z2648⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3539,(R (R Z7510 u24 24) u82 82),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u72 Z1244 72),Z4604,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u104 Z2042 104),Z5461,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z6638 u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z639,Z3749,(R (R Z7713 u44 44) u108 108),Z639⟩,⟨(R u91 Z1429 91),Z4972,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2316 101),Z5733,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2973 121),Z6908,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4076,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1558 27),Z5106,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2456 u40 40) u44 44),(R (R Z6001 u44 44) u108 108),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3186,Z7065,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3327,(R (R Z7273 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u85 Z1086 85),(R Z4408 u120 120),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1822,Z5320,Z1822,Z1822⟩,⟨Z2664,(R Z6380 u82 82),Z2664,Z2664⟩⟩,⟨⟨Z472,Z3593,(R (R (R Z7548 u44 44) u82 82) u108 108),Z472⟩,⟨Z1329,Z4669,Z1329,Z1329⟩,⟨Z2117,Z5493,Z2117,Z2117⟩,⟨Z2847,Z6696,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z673 16),Z3789,(R (R Z7750 u44 44) u108 108),(R u16 Z673 16)⟩,⟨Z1502,Z5042,Z1502,Z1502⟩,⟨(R Z2354 u38 38),Z5772,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z6952 u44 44) u82 82) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4144,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1596 91),Z5124,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2537,Z6064,Z2537,Z2537⟩,⟨Z3205,(R Z7116 u24 24),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3259,(R (R Z7156 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u27 Z938 27),Z4224,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1656 u80 80),Z5154,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2579,(R (R Z6144 u44 44) u108 108),Z2579,Z2579⟩⟩,⟨⟨Z191,Z3403,(R Z7340 u24 24),Z191⟩,⟨Z1141,Z4492,Z1141,Z1141⟩,⟨(R u37 Z1882 37),Z5403,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2699 u120 120),(R (R Z6505 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3644,(R Z7654 u24 24),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),Z4906,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2167 u108 108),Z5601,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2929 57),(R Z6800 u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z704,Z3839,Z7792,Z704⟩,⟨Z1526,Z5072,Z1526,Z1526⟩,⟨Z2389,Z5841,Z2389,Z2389⟩,⟨(R u57 Z3112 57),Z6998,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3276,(R Z7204 u82 82),(R u1 Z36 1)⟩,⟨Z993,Z4288,Z993,Z993⟩,⟨(R Z1737 u38 38),Z5177,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2626,(R (R Z6206 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R Z324 u8 8),Z3472,(R (R Z7381 u44 44) u108 108),(R Z324 u8 8)⟩,⟨(R u85 Z1188 85),Z4556,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1973 37),Z5440,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2766,Z6568,Z2766,Z2766⟩⟩,⟨⟨(R u16 Z577 16),Z3715,(R Z7680 u24 24),(R u16 Z577 16)⟩,⟨(R u27 Z1401 27),(R Z4933 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2278 37),Z5710,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2945 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z728 16),Z3876,(R (R Z7832 u44 44) u108 108),(R u16 Z728 16)⟩,⟨Z1542,Z5090,Z1542,Z1542⟩,⟨Z2427,(R (R Z5926 u44 44) u108 108),Z2427,Z2427⟩,⟨Z3166,Z7042,Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z88,Z3303,Z7242,Z88⟩,⟨(R Z1039 u82 82),(R Z4355 u120 120),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1789,Z5219,Z1789,Z1789⟩,⟨Z2652,Z6290,Z2652,Z2652⟩⟩,⟨⟨Z406,Z3566,(R Z7516 u82 82),Z406⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4620,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z5470,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨Z2807,(R (R Z6644 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨Z644,Z3756,(R (R Z7717 u44 44) u108 108),Z644⟩,⟨Z1470,Z5005,Z1470,Z1470⟩,⟨Z2325,Z5737,Z2325,Z2325⟩,⟨(R u121 Z2977 121),Z6914,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4096,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1565 27),Z5110,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u104 Z2475 104),Z6005,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3193,(R Z7086 u82 82),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z139,Z3352,(R (R Z7277 u44 44) u108 108),Z139⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4424,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5363,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2670,(R Z6455 u24 24),Z2670,Z2670⟩⟩,⟨⟨Z481,Z3602,(R Z7554 u82 82),Z481⟩,⟨Z1349,Z4684,Z1349,Z1349⟩,⟨Z2135,Z5500,Z2135,Z2135⟩,⟨(R Z2854 u120 120),Z6730,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z677,Z3811,Z7755,Z677⟩,⟨Z1506,(R Z5051 u120 120),Z1506,Z1506⟩,⟨Z2359,Z5776,Z2359,Z2359⟩,⟨(R Z3073 u44 44),(R Z6971 u24 24),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u65 Z872 65),Z4160,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1606,Z5132,Z1606,Z1606⟩,⟨Z2551,(R (R Z6075 u44 44) u108 108),Z2551,Z2551⟩,⟨Z3209,Z7124,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3264,Z7171,(R u65 Z19 65)⟩,⟨(R u91 Z964 91),(R Z4240 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5159,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2589 u82 82),Z6152,(R Z2589 u82 82),(R Z2589 u82 82)⟩⟩,⟨⟨Z247,Z3415,Z7347,Z247⟩,⟨Z1168,Z4508,Z1168,Z1168⟩,⟨(R u101 Z1894 101),Z5409,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2714 37),Z6519,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3653,(R (R (R Z7667 u24 24) u44 44) u108 108),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),Z4912,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2181,(R Z5634 u120 120),Z2181,Z2181⟩,⟨(R u121 Z2933 121),Z6830,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z714,Z3858,(R (R Z7820 u44 44) u108 108),Z714⟩,⟨Z1530,Z5076,Z1530,Z1530⟩,⟨Z2404,Z5850,Z2404,Z2404⟩,⟨(R u121 Z3136 121),(R (R Z7018 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3280,(R Z7209 u82 82),(R u1 Z40 1)⟩,⟨Z1005,Z4304,Z1005,Z1005⟩,⟨Z1758,Z5182,Z1758,Z1758⟩,⟨Z2636,(R Z6237 u82 82),Z2636,Z2636⟩⟩,⟨⟨(R u72 Z334 72),Z3495,Z7392,(R u72 Z334 72)⟩,⟨Z1199,Z4572,Z1199,Z1199⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5446,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2776 u38 38),Z6588,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z605,Z3722,(R (R Z7690 u44 44) u108 108),Z605⟩,⟨(R u91 Z1421 91),Z4942,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2290 37),Z5715,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2949 57),Z6871,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z737,Z3882,Z737,Z737⟩,⟨Z1547,Z5094,Z1547,Z1547⟩,⟨Z2432,Z5966,Z2432,Z2432⟩,⟨Z3175,Z7048,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3312 u120 120),Z7251,(R u1 Z92 1)⟩,⟨(R u85 Z1070 85),Z4368,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1811,Z5265,Z1811,Z1811⟩,⟨Z2656,(R Z6362 u82 82),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z434 65),Z3572,(R (R (R Z7524 u44 44) u82 82) u108 108),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4636 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2076 57),Z5479,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2814,(R (R Z6650 u44 44) u108 108),Z2814,Z2814⟩⟩,⟨⟨Z660,Z3763,Z7724,Z660⟩,⟨(R u85 Z1481 85),(R Z5017 u120 120),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2335,(R Z5748 u120 120),Z2335,Z2335⟩,⟨(R u121 Z2981 121),Z6922,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4112,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1572 27),Z5114,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2493 57),Z6016,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3197,(R Z7091 u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3372,Z7286,(R Z163 u8 8)⟩,⟨Z1113,Z4444,Z1113,Z1113⟩,⟨Z1848,(R Z5369 u120 120),Z1848,Z1848⟩,⟨Z2681,(R (R (R Z6466 u24 24) u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z488,Z3615,(R Z7561 u82 82),Z488⟩,⟨Z1356,Z4700,Z1356,Z1356⟩,⟨Z2142,Z5506,Z2142,Z2142⟩,⟨Z2858,Z6753,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z682 16),Z3817,Z7764,(R u16 Z682 16)⟩,⟨Z1510,Z5056,Z1510,Z1510⟩,⟨Z2367,(R Z5784 u120 120),Z2367,Z2367⟩,⟨Z3089,(R Z6978 u24 24),Z3089,Z3089⟩⟩,⟨⟨Z887,(R Z4176 u120 120),Z887,Z887⟩,⟨(R u16 Z1622 16),Z5136,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2557,Z6082,Z2557,Z2557⟩,⟨Z3232,Z7133,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3268,Z7178,(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4256,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5165,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2593 u82 82),(R Z6179 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R Z272 u38 38),Z3441,Z7356,(R Z272 u38 38)⟩,⟨(R u85 Z1175 85),Z4524,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1899 101),Z5415,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6543 u44 44) u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3663,(R (R (R Z7671 u24 24) u44 44) u108 108),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z4918,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2207,(R Z5649 u120 120),Z2207,Z2207⟩,⟨(R u121 Z2937 121),(R (R Z6841 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z718 u80 80),Z3862,(R (R Z7824 u44 44) u108 108),(R Z718 u80 80)⟩,⟨Z1534,Z5082,Z1534,Z1534⟩,⟨Z2411,Z5854,Z2411,Z2411⟩,⟨(R u121 Z3143 121),Z7023,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3284,(R Z7229 u24 24),(R u1 Z44 1)⟩,⟨(R Z1015 u24 24),Z4320,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1762,(R Z5188 u120 120),Z1762,Z1762⟩,⟨Z2644,Z6257,Z2644,Z2644⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3512,(R (R (R (R Z7505 u24 24) u44 44) u82 82) u108 108),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u72 Z1235 72),Z4588,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u101 Z1997 101),Z5452,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2784,(R (R Z6632 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3743,Z7695,(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1425 91),(R Z4948 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2307 101),(R Z5721 u120 120),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2953 57),Z6900,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z768,Z3970,Z768,Z768⟩,⟨Z1551,Z5099,Z1551,Z1551⟩,⟨Z2438,Z5988,Z2438,Z2438⟩,⟨Z3181,Z7057,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3317,(R (R Z7258 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u85 Z1077 85),Z4388,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1815,(R Z5308 u120 120),Z1815,Z1815⟩,⟨Z2660,(R (R (R Z6374 u44 44) u82 82) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z450 65),Z3578,(R (R (R Z7532 u44 44) u82 82) u108 108),(R u65 Z450 65)⟩,⟨Z1318,Z4656,Z1318,Z1318⟩,⟨(R u121 Z2100 121),Z5488,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2821,Z6664,Z2821,Z2821⟩⟩,⟨⟨(R Z669 u69 69),Z3780,Z7735,(R Z669 u69 69)⟩,⟨(R u85 Z1493 85),Z5036,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2348,Z5752,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6928,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z796 16),Z4128,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1586 91),Z5118,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2519 121),Z6038,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3201,(R Z7109 u24 24),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3378,(R (R (R Z7313 u44 44) u82 82) u108 108),(R u72 Z172 72)⟩,⟨(R (R Z1119 u21 21) u24 24),Z4460,(R (R Z1119 u21 21) u24 24),(R (R Z1119 u21 21) u24 24)⟩,⟨(R u104 Z1856 104),Z5377,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2688,(R Z6473 u24 24),Z2688,Z2688⟩⟩,⟨⟨Z501,Z3620,(R Z7640 u24 24),Z501⟩,⟨(R u27 Z1371 27),(R Z4716 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2152,(R Z5568 u120 120),Z2152,Z2152⟩,⟨Z2870,Z6760,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z686 16),Z3825,(R (R Z7776 u44 44) u108 108),(R u16 Z686 16)⟩,⟨Z1514,Z5062,Z1514,Z1514⟩,⟨(R Z2376 u102 102),Z5788,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3100,Z6982,Z3100,Z3100⟩⟩,⟨⟨Z898,Z4184,Z898,Z898⟩,⟨Z1641,Z5141,Z1641,Z1641⟩,⟨Z2561,Z6098,Z2561,Z2561⟩,⟨Z3240,Z7140,Z3240,Z3240⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39519 ok39519)
