import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s40543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375401) (lf 8707908125872637149216) (lf 57349)) (node (lf 57728185999397) (lf 123155772080156) (lf 57728185999397) (lf 57728185999397)) (node (lf 127556839309448) (lf 9150621013826612281444) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449976939) (lf 9445426594857286320136) (lf 7449976939) (lf 7449976939))) (node (node (lf 17985404932) (lf 3359079) (lf 129754989428796) (lf 17985404932)) (node (lf 7583703081) (lf 126458199326806) (lf 7583703081) (lf 7583703081)) (node (lf 14430134419) (lf 1112485875318915098) (lf 14430134419) (lf 14430134419)) (node (lf 111225898279995991999184944) (lf 9445795890026731372552) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 17044376608787) (lf 16644595832) (lf 936856480001867844) (lf 17044376608787)) (node (lf 12416622745) (lf 1117002669220626460) (lf 12416622745) (lf 12416622745)) (node (lf 1135030265628426396) (lf 13960110160) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 8523849851) (lf 999877188910628878) (lf 8523849851) (lf 8523849851))) (node (node (lf 53328528777241) (lf 1008911878976176192) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325103) (lf 9371954894725486215220) (lf 12819325103) (lf 12819325103)) (node (lf 128108474425509) (lf 135804584968262) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889590849) (lf 8191291202118238208026) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1597579) (lf 3359031) (lf 6936768495413189017636) (lf 1597579)) (node (lf 128104984289445) (lf 139648580960286) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925315) (lf 806222407751811080) (lf 1925315) (lf 1925315)) (node (lf 139104127639781) (lf 8707601867903835865096) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1237139) (lf 3375481) (lf 122059750096976) (lf 1237139)) (node (lf 1532083) (lf 17046683760) (lf 1532083) (lf 1532083)) (node (lf 5839052823) (lf 1112492472791433248) (lf 5839052823) (lf 5839052823)) (node (lf 2056403) (lf 6936696425724523053070) (lf 2056403) (lf 2056403))) (node (node (lf 4093911069) (lf 954848892238331932) (lf 8781695121958818873412) (lf 4093911069)) (node (lf 1126003273486450842) (lf 9150620974244193681436) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025162911) (lf 17181335680) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492541) (lf 9445804900524521013262) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123708011454617) (lf 136352865214584) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421873) (lf 9150548936441364922432) (lf 106115691421873) (lf 106115691421873)) (node (lf 8707908163813707907236) (lf 1071971067906097203) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304358969537) (lf 7674584212968361459744) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 8707745998485074772004) (lf 13221798021)) (node (lf 7315365937) (lf 126455917625396) (lf 7315365937) (lf 7315365937)) (node (lf 6375989319) (lf 936847137911209992) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 8560081958509419560968) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 810733705035399300) (lf 3277185) (lf 8707709976285125509168) (lf 810733705035399300)) (node (lf 516153) (lf 1117002668952191000) (lf 516153) (lf 516153)) (node (lf 1549291054145634328) (lf 1153057305031344160) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 7852433461) (lf 8707601871202370748430) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636831121423) (lf 1144021518340046878) (lf 1153049056546455622) (lf 34636831121423)) (node (lf 4362575901) (lf 1026930677478359080) (lf 4362575901) (lf 4362575901)) (node (lf 70925010329633) (lf 1112519961656279088) (lf 70925010329633) (lf 70925010329633)) (node (lf 2089087) (lf 107762474844186) (lf 2089087) (lf 2089087))) (node (node (lf 55528894308389) (lf 1144037463741677664) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595545776) (lf 1135024767264325718) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365720846502) (lf 1112519965414375528) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3547567) (lf 7231916398394055458848) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972293469052934) (lf 3293521) (lf 9445795905419894161444) (lf 1188972293469052934)) (node (lf 131403384938639) (lf 125357211287616) (lf 131403384938639) (lf 131403384938639)) (node (lf 184725470322766) (lf 882803942785318926) (lf 184725470322766) (lf 184725470322766)) (node (lf 70926084202601) (lf 999873890375745544) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10671546503) (lf 13087801408) (lf 8781587024572645507120) (lf 10671546503)) (node (lf 1368215) (lf 8486258964412544385052) (lf 1368215) (lf 1368215)) (node (lf 16980386011) (lf 1071955128611618852) (lf 16980386011) (lf 16980386011)) (node (lf 2089207) (lf 8560081961807954444302) (lf 2089207) (lf 2089207))) (node (node (lf 122606218076303) (lf 1035935128356700206) (lf 9445795937305731367006) (lf 122606218076303)) (node (lf 9298023808194401697948) (lf 9150620980841263448104) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040483) (lf 135802839941188) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099733975230) (lf 7231970438291049119770) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6912548903) (lf 1144050657881211000) (lf 6912548903) (lf 6912548903)) (node (lf 8412670172896167502018) (lf 9150548947436481200212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196226605860028456) (lf 639585918575034376) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3244303) (lf 8781532972581023940640) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 9518817198302440767492) (lf 3522857) (lf 9445795903220870905888) (lf 9518817198302440767492)) (node (lf 89464347790445215167578120) (lf 136349911810076) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 876635) (lf 1144039658134306916) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 6936696422425988169736) (lf 15906726115) (lf 15906726115))) (node (node (lf 1216014783430647814) (lf 3309929) (lf 114362363281476) (lf 1216014783430647814)) (node (lf 105564995961000) (lf 15033303136) (lf 105564995961000) (lf 105564995961000)) (node (lf 7852433477) (lf 1112516661644951578) (lf 7852433477) (lf 7852433477)) (node (lf 958515) (lf 6936669404126758780942) (lf 958515) (lf 958515))) (node (node (lf 10404369013426501156891) (lf 17047249022) (lf 1071964470836248644) (lf 10404369013426501156891)) (node (lf 16711688377) (lf 9298113862040845713436) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034719) (lf 15570108467) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114833147) (lf 8191291195521168441358) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516225564) (lf 1116998270033264704) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 1135017069743407162) (lf 17114325167) (lf 17114325167)) (node (lf 134706081112293) (lf 130849266253875) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926621089889) (lf 8560289133987883630618) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 7158066364012550996100) (lf 3326265) (lf 8191147092427720228900) (lf 7158066364012550996100)) (node (lf 101716705222793) (lf 13423149096) (lf 101716705222793) (lf 101716705222793)) (node (lf 8634058124478226382986) (lf 806234502379896840) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 130307833233612) (lf 107761266884616) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14161240211) (lf 3473785) (lf 140751448047696) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 900812294651707416) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135254830145686) (lf 135800424022048) (lf 135254830145686) (lf 135254830145686)) (node (lf 1728691) (lf 8191075022739054264334) (lf 1728691) (lf 1728691))) (node (node (lf 10805813403) (lf 1008913529384468508) (lf 9445804930211334963268) (lf 10805813403)) (node (lf 4362575931) (lf 9298275991627431346204) (lf 4362575931) (lf 4362575931)) (node (lf 9371954918371161194702) (lf 1112496871911751728) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980599021) (lf 8560009910810986151962) (lf 16980599021) (lf 16980599021))) (node (node (lf 1008911880453079196) (lf 1135023667417153620) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744817) (lf 9371954901322555981888) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 1153057308252569680) (lf 1892455) (lf 1892455)) (node (lf 141304224555201) (lf 8781388857392947822624) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 999889283538534436) (lf 1543626759)) (node (lf 892989) (lf 13423296570) (lf 892989) (lf 892989)) (node (lf 6375989263) (lf 1112518859460280328) (lf 6375989263) (lf 6375989263)) (node (lf 140203773485231) (lf 846751501434454024) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087519223940) (lf 10470121500) (lf 8560172052492199690288) (lf 954862087519223940)) (node (lf 93696104730989123072213014) (lf 8265105198911463276568) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 16577232932) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 107761669537806) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357615255) (lf 864783496760524840) (lf 8707863116264642429008) (lf 88521357615255)) (node (lf 68723570810909) (lf 7896161319033439420456) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010214945) (lf 103358791122995) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711701987074490430) (lf 127553684439066) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 125906229436579) (lf 1135032463510175844) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602263833815416992) (lf 1144037464077221984) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273498665) (lf 1071986465699643500) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227913) (lf 8560081971703559094304) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110512261111943) (lf 3277145) (lf 11811733552) (lf 110512261111943)) (node (lf 1071953480082833550) (lf 139650862661696) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709085573321) (lf 999897533097164814) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926084202545) (lf 1152996279988043784) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1253401) (lf 14228676692) (lf 8707908134668730171440) (lf 1253401)) (node (lf 4362543157) (lf 900815593455075356) (lf 4362543157) (lf 4362543157)) (node (lf 15101239501) (lf 11811577904) (lf 15101239501) (lf 15101239501)) (node (lf 8658034793) (lf 846754799969337358) (lf 8658034793) (lf 8658034793))) (node (node (lf 8191075032088930599054) (lf 1144021519413788718) (lf 9445804950002544263272) (lf 8191075032088930599054)) (node (lf 1564735) (lf 1144006672785473576) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 1112511166905303108) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841401) (lf 8707709964190497603610) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11342766215) (lf 105563317338136) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172895966150788) (lf 9371954913417183887446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915945) (lf 9445372551661757775880) (lf 136904835915945) (lf 136904835915945)) (node (lf 3358995) (lf 1044923081460072480) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 107763145932836) (lf 1335429)) (node (lf 97318121824421) (lf 102265185058846) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794253) (lf 1144050653250650224) (lf 1794253) (lf 1794253)) (node (lf 1126030764565946594) (lf 8707583853505326350344) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 113811198828687) (lf 3285391) (lf 130855037943876) (lf 113811198828687)) (node (lf 105564995961000) (lf 126459138850916) (lf 105564995961000) (lf 105564995961000)) (node (lf 14295916741) (lf 1112479278651703328) (lf 14295916741) (lf 14295916741)) (node (lf 2056437) (lf 8191048001141289992206) (lf 2056437) (lf 2056437))) (node (node (lf 6862900449933387776138) (lf 1008889888743620632) (lf 8707800059272789360708) (lf 6862900449933387776138)) (node (lf 1531963) (lf 1008892085954936860) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 15838576691) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114816747) (lf 8707863079980758712334) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677910173) (lf 1144021520621748288) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567473) (lf 963880284305670208) (lf 70922862567473) (lf 70922862567473)) (node (lf 134705812644005) (lf 999913472794427443) (lf 134705812644005) (lf 134705812644005)) (node (lf 116061638510497148659695712) (lf 8781713113267584204826) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 303109) (lf 3375425) (lf 846766894597242916) (lf 303109)) (node (lf 6789194545579406164104) (lf 136350717116456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679557) (lf 1112485874110955528) (lf 1679557) (lf 1679557)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999))) (node (node (lf 14295670931) (lf 3416479) (lf 140752387571806) (lf 14295670931)) (node (lf 12685090997) (lf 7896071238244798824472) (lf 12685090997) (lf 12685090997)) (node (lf 8120967255) (lf 1044923081459916832) (lf 8120967255) (lf 8120967255)) (node (lf 8121131109) (lf 9445453619753585475598) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684894365) (lf 1134992877333479452) (lf 1071971067906097222) (lf 12684894365)) (node (lf 33539064504349) (lf 9371954882630858309662) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918370892693662) (lf 1112503468981616688) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17249050861) (lf 6493992588950267789338) (lf 17249050861) (lf 17249050861))) (node (node (lf 15235063971) (lf 117660831318102) (lf 15235063971) (lf 15235063971)) (node (lf 106115557105825) (lf 1135012667536048192) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808136231) (lf 1112518865231642718) (lf 61029808136231) (lf 61029808136231)) (node (lf 1157564759124213952) (lf 107762877497376) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208302727) (lf 3162443) (lf 8191291207615796346916) (lf 11208302727)) (node (lf 61026184060943) (lf 12483166266) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448463) (lf 1153057303420731400) (lf 14027448463) (lf 14027448463)) (node (lf 1076488969238724782) (lf 8781496930589865377800) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2080563219) (lf 13087604776) (lf 936845484885590064) (lf 2080563219)) (node (lf 1515671) (lf 9150593950447406153752) (lf 1515671) (lf 1515671)) (node (lf 2056411) (lf 882803944261713956) (lf 2056411) (lf 2056411)) (node (lf 16443547861) (lf 127552879132686) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357582479) (lf 1026927928699289640) (lf 9445777915210640457808) (lf 88521357582479)) (node (lf 106115557187741) (lf 8265105207707556298792) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490641) (lf 1112516663926652988) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887647) (lf 6936768489915630878746) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 810740302977712260) (lf 1135033563021803622) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1728707) (lf 126457259884646) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 1153052355081388083) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178765) (lf 8560136014899087638560) (lf 3178765) (lf 3178765)))) (node (node (node (lf 756688309476966532) (lf 3277151) (lf 129754184122416) (lf 756688309476966532)) (node (lf 1450033) (lf 15436677222) (lf 1450033) (lf 1450033)) (node (lf 114912791199944) (lf 1112518859862933518) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129722695729) (lf 8781587002582412951560) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893321) (lf 15033983072) (lf 8560172059089269456956) (lf 10268893321)) (node (lf 4362543129) (lf 8264979100320919928860) (lf 4362543129) (lf 4362543129)) (node (lf 16980385949) (lf 12617932860) (lf 16980385949) (lf 16980385949)) (node (lf 136905641238713) (lf 8781496933888400261134) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191210140077751713934) (lf 107214464221236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 7084387492795500675124) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 1071964475467087940) (lf 1876069) (lf 1876069)) (node (lf 70927023808625) (lf 8191237158922709663770) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11745419399) (lf 138548666662936) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768159698950) (lf 1144031961552912470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474212521) (lf 6936669400828223897608) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277083) (lf 8560226086891635212320) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 127554355527716) (lf 1335431)) (node (lf 128104984289447) (lf 123155906297886) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794255) (lf 2023475) (lf 1794255) (lf 1794255)) (node (lf 7584194661) (lf 7231862342004387381256) (lf 7584194661) (lf 7584194661))) (node (node (lf 927837191354310794) (lf 3482023) (lf 15570108486) (lf 927837191354310794)) (node (lf 483379) (lf 15435956326) (lf 483379) (lf 483379)) (node (lf 16443416773) (lf 792721498770374688) (lf 16443416773) (lf 16443416773)) (node (lf 2056439) (lf 9445426598155821203470) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 756690508633669660) (lf 8707863109667572662340) (lf 1286173)) (node (lf 138001394393243) (lf 8486529180390187106332) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664121374) (lf 15972810803) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16846119099) (lf 8781695092272004923406) (lf 16846119099) (lf 16846119099))) (node (node (lf 123708011454623) (lf 126457260564582) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268288241712) (lf 7896161332227578953792) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307497435301) (lf 1044949474772582480) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304359002361) (lf 6493992592248802672672) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 8781496945983028166692) (lf 11074084997)) (node (lf 8560118009301034123400) (lf 139649654702126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465223) (lf 1112496869227397128) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574767) (lf 7231916385199915925512) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12147957893) (lf 3383707) (lf 130857722298476) (lf 12147957893)) (node (lf 16443220149) (lf 963880281621315608) (lf 16443220149) (lf 16443220149)) (node (lf 6510256153) (lf 1062947929088426016) (lf 6510256153) (lf 6510256153)) (node (lf 8389566549) (lf 7231862345302922264590) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 107212987826206) (lf 1071978764487606342) (lf 1302559)) (node (lf 68723570860061) (lf 900825489865179176) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838175) (lf 1044933531652653104) (lf 8657838175) (lf 8657838175)) (node (lf 139104664527037) (lf 8707601877799440515098) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3557072931) (lf 1117015862219309152) (lf 3557072931) (lf 3557072931)) (node (lf 141300197695665) (lf 1008923977697722454) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365787996386) (lf 1062977062656868403) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3195139) (lf 127554087092256) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3178833) (lf 8560289139485441769508) (lf 1122313)) (node (lf 131403519221927) (lf 13423345728) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065200782) (lf 16577052686) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 62129856946281) (lf 8707745983091911983112) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 13087703092) (lf 1071953475719970864) (lf 10268893319)) (node (lf 1466519) (lf 9371657643955939688476) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 1062939679261089828) (lf 14967070875) (lf 14967070875)) (node (lf 1040503) (lf 7231916388498450808846) (lf 1040503) (lf 1040503))) (node (node (lf 122608365609119) (lf 1135014319756378152) (lf 8707908159957497610334) (lf 122608365609119)) (node (lf 139101174472885) (lf 8486529186987256873000) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101206689) (lf 1112518862949941308) (lf 15101206689) (lf 15101206689)) (node (lf 140204578824383) (lf 8191147086930162090010) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1026919682161262724) (lf 138551552344176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1459221259480481796) (lf 139651399532656) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044900) (lf 6051171642093026263048) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293453) (lf 7674728328156437577760) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900812294652502150) (lf 3375461) (lf 12617039932) (lf 900812294652502150)) (node (lf 35737416622121) (lf 17047289982) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 1153057303823384590) (lf 5839167571) (lf 5839167571)) (node (lf 70926084153425) (lf 9445732839631948070920) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12416393353) (lf 15436636262) (lf 8707863105269526151228) (lf 12416393353)) (node (lf 8120639513) (lf 9371810766343270563868) (lf 8120639513) (lf 8120639513)) (node (lf 1008926177527169180) (lf 573491) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 1153058410315284664) (lf 8560172033800502018062) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53328528793629) (lf 1135009370007896122) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575611) (lf 9150422829054728552500) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 114354578571315) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023743041) (lf 9445615755937240875034) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1384489) (lf 95667980976156) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 1144037459111051360) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 8191047997842755108872) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211553) (lf 8560289137286418513952) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3408169) (lf 8781695102167609573408) (lf 155653)) (node (lf 57727112224777) (lf 125354795368476) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557309112456) (lf 9298194966416557129828) (lf 127557309112456) (lf 127557309112456)) (node (lf 7449960547) (lf 6051252706886319079432) (lf 7449960547) (lf 7449960547))) (node (node (lf 1171471) (lf 3408231) (lf 130854501072956) (lf 1171471)) (node (lf 7583834161) (lf 14362214486) (lf 7583834161) (lf 7583834161)) (node (lf 8043744303020015894674) (lf 846775146571595802) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279995991730552880) (lf 9445804897225986129928) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 32437673631771) (lf 16912572540) (lf 999906875724578884) (lf 32437673631771)) (node (lf 16711622837) (lf 1135017067730141212) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 16577593424) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 1044913185855422478) (lf 8389615675) (lf 8389615675))) (node (node (lf 53330676293661) (lf 1008913531800387648) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325087) (lf 1116991671688364084) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681093) (lf 135805256138822) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889525345) (lf 8707800036183045177370) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1335443) (lf 3424567) (lf 7231916400593078714404) (lf 1335443)) (node (lf 101716168319113) (lf 95668786282536) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925339) (lf 1112467182413004808) (lf 1925339) (lf 1925339)) (node (lf 139104127590605) (lf 8781388844198808289288) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269907) (lf 3408249) (lf 127557308317776) (lf 1269907)) (node (lf 1466531) (lf 138555109113976) (lf 1466531) (lf 1466531)) (node (lf 135254830145746) (lf 882803943993278496) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056371) (lf 7231844330904412749838) (lf 2056371) (lf 2056371))) (node (node (lf 1279055281669775386) (lf 954870333855924252) (lf 9445777908613570691140) (lf 1279055281669775386)) (node (lf 1126004372998078618) (lf 1116978477548830748) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862863) (lf 17181892736) (lf 140202833862863) (lf 140202833862863)) (node (lf 114852675792889672658419772) (lf 87971265249306) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 864779649745649816) (lf 138551888470140) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691421857) (lf 9298122889031309770816) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003056068993060733092) (lf 1071971072536854608) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304358772929) (lf 8191093047033168429088) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1105927) (lf 3342661) (lf 8781532974780047196196) (lf 1105927)) (node (lf 892977) (lf 12080513076) (lf 892977) (lf 892977)) (node (lf 7449731143) (lf 1112503466297262088) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 8707655911099364409352) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954848893111255172) (lf 3309953) (lf 882802288686039088) (lf 954848893111255172)) (node (lf 466983) (lf 7896161310237346398232) (lf 466983) (lf 466983)) (node (lf 1549304248285167640) (lf 11006271524) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980582645) (lf 8781388847497343172622) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165839) (lf 783718703467708456) (lf 1071986461069115462) (lf 52229017165839)) (node (lf 8389140541) (lf 1035937876733116456) (lf 8389140541) (lf 8389140541)) (node (lf 8657838161) (lf 1153019922709741616) (lf 8657838161) (lf 8657838161)) (node (lf 70927023726687) (lf 10335338522) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6778429477) (lf 1035953271707844708) (lf 6778429477) (lf 6778429477)) (node (lf 9445602264933595545760) (lf 1144031966519083094) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 1153049056546455603) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 792721500045443104) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188972293469052932) (lf 3342673) (lf 9445804912619148918820) (lf 1188972293469052932)) (node (lf 131404458745999) (lf 12885819456) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271053890756686) (lf 1112496869630050318) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856913489) (lf 1044909887320539144) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429708439) (lf 1638539) (lf 8560289146082511536176) (lf 14429708439)) (node (lf 2023591) (lf 756690506821730332) (lf 2023591) (lf 2023591)) (node (lf 15101288605) (lf 1112519960850972708) (lf 15101288605) (lf 15101288605)) (node (lf 2023655) (lf 8707655914397899292686) (lf 2023655) (lf 2023655))) (node (node (lf 122606218043535) (lf 107214061568046) (lf 9445804944504986124382) (lf 122606218043535)) (node (lf 1135012671898730652) (lf 9298194933431208296488) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15504023779) (lf 936856486645727300) (lf 15504023779) (lf 15504023779)) (node (lf 9445881518900173848766) (lf 846761397039104026) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6912598055) (lf 1144052856904466556) (lf 6912598055) (lf 6912598055)) (node (lf 7822338331541218279556) (lf 9150593983432754987092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608659657) (lf 8190993954647226564616) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260687) (lf 9445615759235775758368) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 9445804910420125663264) (lf 1106053)) (node (lf 89464347826474012186542088) (lf 138548935098396) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1486246157188972610) (lf 1117019159479058534) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846266603) (lf 7231844327605877866504) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014783430770703) (lf 3195245) (lf 122058944790596) (lf 1216014783430770703)) (node (lf 105564995961000) (lf 136354475212896) (lf 105564995961000) (lf 105564995961000)) (node (lf 1531287650685304900) (lf 1112518860668239898) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 811059) (lf 7231817309306648477710) (lf 811059) (lf 811059))) (node (node (lf 10404369013426366930962) (lf 711652313336627224) (lf 1153029265336877124) (lf 10404369013426366930962)) (node (lf 12416524441) (lf 8265105201110486532124) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701911) (lf 15570722920) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599019) (lf 8560226076996030562318) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516225560) (lf 1116999922857476160) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325151) (lf 9371954898024021098554) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132933) (lf 130853897093190) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926621089857) (lf 8707863086577828479002) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 73733) (lf 3391803) (lf 8707655926492527198244) (lf 73733)) (node (lf 128105521225897) (lf 125355600674856) (lf 128105521225897) (lf 128105521225897)) (node (lf 14027432133) (lf 1112479277041090568) (lf 14027432133) (lf 14027432133)) (node (lf 138554371817676) (lf 9127378952) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 12147957907) (lf 3539321) (lf 127558247841886) (lf 12147957907)) (node (lf 11363716799950966136882) (lf 7822176175558769311768) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510272597) (lf 936847139521822752) (lf 6510272597) (lf 6510272597)) (node (lf 9224480056518695862450) (lf 8560009904213916385294) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684861595) (lf 85771236016156) (lf 999913472794427462) (lf 12684861595)) (node (lf 35738222026781) (lf 9372080982320913285148) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265145767599913156766) (lf 135801497763888) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105067180221) (lf 8707583863400931000346) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1008911880453079192) (lf 1008923977362178134) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744801) (lf 1035933474928508992) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616135) (lf 1112516666208354398) (lf 61029942616135) (lf 61029942616135)) (node (lf 141303956119745) (lf 9445471644047699640352) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 1044925280483328036) (lf 4764852231)) (node (lf 1351139265865973796) (lf 123157785346106) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 7449731087) (lf 1071955126732570632) (lf 7449731087) (lf 7449731087)) (node (lf 140203773452463) (lf 8191201120230085984264) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519273092) (lf 13087506460) (lf 8707746005082144538672) (lf 954862087519273092)) (node (lf 1515699) (lf 963853890657894424) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 792723702357032996) (lf 6376087579) (lf 6376087579)) (node (lf 16980549861) (lf 9530032142) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615247) (lf 878307491728326696) (lf 8781650092559614853200) (lf 88521357615247)) (node (lf 8389107741) (lf 8265096200508301541416) (lf 8389107741) (lf 8389107741)) (node (lf 15101321425) (lf 1044938474622779443) (lf 15101321425) (lf 15101321425)) (node (lf 141304358985967) (lf 129752707727386) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 125906229469349) (lf 1144039662764933220) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 1035953272043389028) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 1112519965682810988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260681) (lf 8707655924293503942688) (lf 3260681) (lf 3260681)))) (node (node (node (lf 92919001325701) (lf 3162463) (lf 114361021104176) (lf 92919001325701)) (node (lf 1071961176731410574) (lf 14362935382) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 123709085556937) (lf 1112511163281424398) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856716849) (lf 8191291192222633558024) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31338296188937) (lf 14362435670) (lf 8781695110963702595632) (lf 31338296188937)) (node (lf 3825639465) (lf 900818891990007836) (lf 3825639465) (lf 3825639465)) (node (lf 16980386005) (lf 12013928496) (lf 16980386005) (lf 16980386005)) (node (lf 8121032761) (lf 8191201123528620867598) (lf 8121032761) (lf 8121032761))) (node (node (lf 8191210140627843104918) (lf 109964250480692) (lf 9445804952201567518828) (lf 8191210140627843104918)) (node (lf 4362592315) (lf 900825490267832366) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 1044942877702815812) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841393) (lf 8781496940485470027802) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15503532199) (lf 13423018008) (lf 15503532199) (lf 15503532199)) (node (lf 12027736550504854511682) (lf 1035945569556414550) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608430249) (lf 6051225685288554807304) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424531) (lf 1062937480237989920) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 11006427172) (lf 1597573)) (node (lf 92919941079177) (lf 105563719991326) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925325) (lf 1144052852273938544) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 90169080578056) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 3309935) (lf 140750642741316) (lf 783713206178758790)) (node (lf 12886352040) (lf 15301738596) (lf 12886352040) (lf 12886352040)) (node (lf 16443416773) (lf 10737836064) (lf 16443416773) (lf 16443416773)) (node (lf 2007267) (lf 8559982882616152113166) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 1008913529116033048) (lf 8781587035567761784900) (lf 8043492070650799079562)) (node (lf 11585104751533025091634) (lf 9150593952646429409308) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364418591) (lf 15839158380) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816731) (lf 8781650056275731136526) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863954589) (lf 123158725681248) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567457) (lf 1008916280579457088) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108474179749) (lf 999913478498795600) (lf 128108474179749) (lf 128108474179749)) (node (lf 116061638510497148122693696) (lf 9445795899922336022554) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 565253) (lf 3440961) (lf 8191201135623248773156) (lf 565253)) (node (lf 8560118009301034123428) (lf 102266258800686) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480325) (lf 846775145363636232) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574827) (lf 129751499767816) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10537345157) (lf 3473789) (lf 129757942218856) (lf 10537345157)) (node (lf 12416622757) (lf 864774698855563288) (lf 12416622757) (lf 12416622757)) (node (lf 6510272537) (lf 1044923082466983968) (lf 6510272537) (lf 6510272537)) (node (lf 8121131093) (lf 90169483231246) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319069) (lf 1135014318951071772) (lf 1153035862406725702) (lf 1319069)) (node (lf 68723570860085) (lf 900815594260381736) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371950412022486253726) (lf 999895880608145456) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224653501) (lf 7231862351899992031258) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15235080355) (lf 1117010368419266646) (lf 15235080355) (lf 15235080355)) (node (lf 141300197728433) (lf 1144019866925006912) (lf 141300197728433) (lf 141300197728433)) (node (lf 108203214782563847118798886) (lf 1071978769118249054) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1157564758855778496) (lf 10737991712) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 10134610055) (lf 3195211) (lf 8707800041680603316260) (lf 10134610055)) (node (lf 61026049777679) (lf 136351925076026) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845519) (lf 1112477078420455438) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712696787118) (lf 882780298453483528) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5838725143) (lf 11678081070) (lf 999895880608301104) (lf 5838725143)) (node (lf 2023609) (lf 1116976278525575192) (lf 2023609) (lf 2023609)) (node (lf 1794203) (lf 1112496871106445348) (lf 1794203) (lf 1794203)) (node (lf 16443547829) (lf 129751902421006) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326807) (lf 1035935127954047016) (lf 8781713142954398154832) (lf 122606352326807)) (node (lf 139101174472891) (lf 8486466136592473571368) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025113761) (lf 1062952873400696883) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358887615) (lf 7231916395095520575514) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1026919682362613922) (lf 1144040762276560998) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1859779) (lf 1117019164847833190) (lf 1859779) (lf 1859779)) (node (lf 62129454227497) (lf 1153057310265835630) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195149) (lf 8707709967489032486944) (lf 3195149) (lf 3195149)))) (node (node (node (lf 900803497552822404) (lf 3318163) (lf 130853695766576) (lf 900803497552822404)) (node (lf 3288719401) (lf 1638512) (lf 3288719401) (lf 3288719401)) (node (lf 123159329751244) (lf 1071955127135223822) (lf 123159329751244) (lf 123159329751244)) (node (lf 70926084186193) (lf 9445669789237164769288) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 88520954929289) (lf 15301959780) (lf 8781532987974186729532) (lf 88520954929289)) (node (lf 8120705081) (lf 8412553052910864777244) (lf 8120705081) (lf 8120705081)) (node (lf 16980287645) (lf 16577429564) (lf 16980287645) (lf 16980287645)) (node (lf 141303956185273) (lf 882783596988366862) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1318945) (lf 1135014320561684532) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 900822192135553076) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971973) (lf 1112519962998456388) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023808609) (lf 8560172040397571784730) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15503581351) (lf 139648178307096) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035269) (lf 1035951067114553440) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 7231817306008113594376) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375389) (lf 8707800039481580060704) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 129753378816036) (lf 1597575)) (node (lf 128104447402121) (lf 10604118046) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925327) (lf 16576462899) (lf 1925327) (lf 1925327)) (node (lf 8389533805) (lf 738665110377365512) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842271574514024582) (lf 3359091) (lf 15838576710) (lf 7600842271574514024582)) (node (lf 417827) (lf 136354877866086) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 846764694902824992) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 6051252710184853962766) (lf 2023651) (lf 2023651))) (node (node (lf 2214830107) (lf 837755301926486044) (lf 8781650085962545086532) (lf 2214830107)) (node (lf 855787295844221082) (lf 9150611967044938924060) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424395685918) (lf 15973376110) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9372081034554964132026) (lf 9445777878926756741134) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677893785) (lf 13422911600) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288176160) (lf 954868681635692608) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 134705543946405) (lf 1112516665268830288) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304359002337) (lf 6936714450018637217824) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 882795691616272420) (lf 13221568645)) (node (lf 8560118009301034107016) (lf 102266661453876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6376005711) (lf 74771488727048) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 792708305905909768) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295441541) (lf 3441023) (lf 140753327095916) (lf 14295441541)) (node (lf 16443154597) (lf 1008916277895102488) (lf 16443154597) (lf 16443154597)) (node (lf 8120868889) (lf 1062937480976498720) (lf 8120868889) (lf 8120868889)) (node (lf 8389566517) (lf 738668408912248846) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022454287) (lf 1116979578335592478) (lf 1153043558988234822) (lf 18144022454287)) (node (lf 4362575925) (lf 7822284270745919422504) (lf 4362575925) (lf 4362575925)) (node (lf 6510338081) (lf 1044931878560006192) (lf 6510338081) (lf 6510338081)) (node (lf 16980549821) (lf 8781388854094412939290) (lf 16980549821) (lf 16980549821))) (node (node (lf 6778298403) (lf 1117015865977405536) (lf 6778298403) (lf 6778298403)) (node (lf 141300197695649) (lf 1035945575461994582) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394278) (lf 1062977063395098728) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227907) (lf 129753110380576) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188963496369373188) (lf 3211601) (lf 8707863092075386617892) (lf 1188963496369373188)) (node (lf 105015240155279) (lf 116561118134336) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 1112485874513608718) (lf 1712209) (lf 1712209)) (node (lf 70926084202605) (lf 8781532959386884407304) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429659287) (lf 12483387450) (lf 8191291214212866113584) (lf 14429659287)) (node (lf 1564839) (lf 6862945485923151052828) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 1062947929356861476) (lf 14698569883) (lf 14698569883)) (node (lf 974951) (lf 792711604440793102) (lf 974951) (lf 974951))) (node (node (lf 87421577519247) (lf 1144021519011135528) (lf 8781695136252470034526) (lf 87421577519247)) (node (lf 139101174472861) (lf 1026913081534218280) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821409) (lf 1071960077420576828) (lf 17248821409) (lf 17248821409)) (node (lf 140203773386943) (lf 8560081968405024210970) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1026919682362613892) (lf 139651063988336) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 11953940565910645915652) (lf 1144050658216755320) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040680) (lf 78074452492296) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326221) (lf 8191237162221244547104) (lf 3326221) (lf 3326221)))) (node (node (node (lf 900812294652502148) (lf 3391845) (lf 114361826410556) (lf 900812294652502148)) (node (lf 62125695688745) (lf 14227996756) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933395) (lf 10335182874) (lf 5704933395) (lf 5704933395)) (node (lf 70926084153393) (lf 8707908112678497615880) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 101715631349897) (lf 1138800) (lf 8707908141265799938108) (lf 101715631349897)) (node (lf 94300641436780481642561560) (lf 1026930676673052700) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1135030266031145116) (lf 1466438) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 1121531563521933496) (lf 8707745986390446866446) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 35736342749209) (lf 1144021520219095098) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 9297996781644673400884) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280612) (lf 114361222430790) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023611969) (lf 936833390257684506) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 26940786647049) (lf 13423050780) (lf 26940786647049) (lf 26940786647049)) (node (lf 127557309112516) (lf 9372063005305799114848) (lf 127557309112516) (lf 127557309112516)) (node (lf 1117020816129196200) (lf 8559982879317617229832) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3244321) (lf 8707863089876363362336) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155655) (lf 3424553) (lf 9445777888822361391136) (lf 155655)) (node (lf 57727649128457) (lf 126454307012636) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044949476249731208) (lf 9371981942711529554020) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8255299691) (lf 87970057289736) (lf 8255299691) (lf 8255299691))) (node (node (lf 1215997190170861574) (lf 3424615) (lf 140750105870396) (lf 1215997190170861574)) (node (lf 62126769446953) (lf 136353804124246) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 1112503467505221658) (lf 1744981) (lf 1744981)) (node (lf 111225898279994892218925104) (lf 84671925010446) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10404224882845128286226) (lf 16913031292) (lf 1044942872669372484) (lf 10404224882845128286226)) (node (lf 12953526441) (lf 1144024266984898588) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034775) (lf 14898937907) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523833435) (lf 1062927584633339918) (lf 8523833435) (lf 8523833435))) (node (node (lf 53330676293657) (lf 105562445316160) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 1144013269855240244) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681061) (lf 129754385449030) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889525313) (lf 8781587012478017601562) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1597587) (lf 3473719) (lf 792723699068698660) (lf 1597587)) (node (lf 128105521160357) (lf 102265856147496) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794187) (lf 806229004821676040) (lf 1794187) (lf 1794187)) (node (lf 1135037413930598604) (lf 96766150443016) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1728659) (lf 3424633) (lf 129756331606096) (lf 1728659)) (node (lf 1466515) (lf 139654620758136) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 1112496870838009888) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 720654010402734094) (lf 1859795) (lf 1859795))) (node (node (lf 10805813403) (lf 963877533110681628) (lf 8781713136357328388164) (lf 10805813403)) (node (lf 1548349) (lf 1134992876326748188) (lf 1548349) (lf 1548349)) (node (lf 140202833862815) (lf 846775148047990832) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768237) (lf 7231844337501482516506) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1008894837821505688) (lf 139651400097918) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744829) (lf 9371909865326282195008) (lf 141300197744829) (lf 141300197744829)) (node (lf 9003074083391570215076) (lf 1112519963803762768) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304224751841) (lf 8560027928508030550048) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 9445615761434799013924) (lf 1006706695)) (node (lf 499749) (lf 139650057355316) (lf 499749) (lf 499749)) (node (lf 5302181903) (lf 999897532694511624) (lf 5302181903) (lf 5302181903)) (node (lf 110621361578709332299202606) (lf 8781442887394336833544) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954862087519273106) (lf 10201686040) (lf 7674728336952530599984) (lf 954862087519273106)) (node (lf 417831) (lf 8265096191712208519192) (lf 417831) (lf 417831)) (node (lf 1549304248956272664) (lf 12013830180) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712114405) (lf 96766553096206) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 878297596123529256) (lf 1153051255569743942) (lf 52228882915343)) (node (lf 4094074909) (lf 109962437984296) (lf 4094074909) (lf 4094074909)) (node (lf 6510223393) (lf 882808893070671932) (lf 6510223393) (lf 6510223393)) (node (lf 115457138711704186634747966) (lf 114359544709146) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 99517145063587) (lf 125357412712548) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602264933595480224) (lf 123158725001312) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129454243941) (lf 1153049059969204328) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178761) (lf 7674638256163890004000) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001325703) (lf 3424597) (lf 103365904662576) (lf 92919001325703)) (node (lf 855780697969049742) (lf 136352327729216) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513271053890756686) (lf 135799216062478) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856913457) (lf 1062924286098456584) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429642887) (lf 1638595) (lf 8707863098672456384560) (lf 14429642887)) (node (lf 2023575) (lf 9150341751067296202780) (lf 2023575) (lf 2023575)) (node (lf 14698586269) (lf 1153019921904435236) (lf 14698586269) (lf 14698586269)) (node (lf 2023639) (lf 8781442890692871716878) (lf 2023639) (lf 2023639))) (node (node (lf 122608365592719) (lf 1116999921649516590) (lf 8781713156148537688168) (lf 122608365592719)) (node (lf 1135011022429913244) (lf 9371981909726180720680) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15772459235) (lf 1112503470323793988) (lf 15772459235) (lf 15772459235)) (node (lf 9408965512754617893054) (lf 8191201130125690634266) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11342766243) (lf 92369177608216) (lf 11342766243) (lf 11342766243)) (node (lf 8412634141899923931268) (lf 1035944470044786772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659625) (lf 8559928836122088685576) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293455) (lf 936836688792567840) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 96768029491236) (lf 1138821)) (node (lf 89464347826477860678582280) (lf 139648446742556) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695949) (lf 1144040757645934694) (lf 1695949) (lf 1695949)) (node (lf 16040943843) (lf 7674566185375712411656) (lf 16040943843) (lf 16040943843))) (node (node (lf 96217938911367) (lf 3309933) (lf 127556503011396) (lf 96217938911367)) (node (lf 11879694504) (lf 138553498501216) (lf 11879694504) (lf 11879694504)) (node (lf 14295916741) (lf 738678303241830432) (lf 14295916741) (lf 14295916741)) (node (lf 111830139851395718072385586) (lf 693632412638461966) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008792731) (lf 864774700667502616) (lf 8191291225207982391364) (lf 102815008792731)) (node (lf 16711622825) (lf 9150548916650155622428) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 15570231400) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599003) (lf 9445669792535699652622) (lf 16980599003) (lf 16980599003))) (node (node (lf 10625756967207516209176) (lf 1135014321366990912) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1581121) (lf 8486529196882861523002) (lf 1581121) (lf 1581121)) (node (lf 130307766132901) (lf 140749501890630) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926620958785) (lf 8781650062872800903194) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2483101701) (lf 3309885) (lf 8781442902787499622436) (lf 2483101701)) (node (lf 128104984289417) (lf 126455112319016) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712333) (lf 12013600776) (lf 1712333) (lf 1712333)) (node (lf 1135037413930598604) (lf 114358336749576) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14295441555) (lf 3187075) (lf 129757271130206) (lf 14295441555)) (node (lf 11363716797751741530148) (lf 7895963151853741735960) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120885333) (lf 1112503467907874848) (lf 8120885333) (lf 8120885333)) (node (lf 2007157) (lf 8707583856803861233678) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 1116978478823964700) (lf 1044949469739221062) (lf 1286299)) (node (lf 68723839311931) (lf 963880282023968798) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 936845484885434416) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980598973) (lf 8781370839695903424538) (lf 16980598973) (lf 16980598973))) (node (node (lf 1008911880453062808) (lf 1035945575126450262) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557171377) (lf 9150620994035402981440) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273252903) (lf 1062971565098647603) (lf 57731273252903) (lf 57731273252903)) (node (lf 1157564759124410592) (lf 96767761055776) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 1062939679261245476) (lf 9597689991)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 1112519958971924488) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712696983758) (lf 8560136001704948105224) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080579607) (lf 10604339230) (lf 8781532981377116962864) (lf 2080579607)) (node (lf 1564857) (lf 9150548914451132366872) (lf 1564857) (lf 1564857)) (node (lf 1827035) (lf 846775147242684452) (lf 1827035) (lf 1827035)) (node (lf 16980549845) (lf 114358739402766) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282395) (lf 109962438205480) (lf 8707908152260916215888) (lf 105014166282395)) (node (lf 95509714830349899919687708) (lf 8486457129393218813992) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 17248821471) (lf 1044938479656304700) (lf 17248821471) (lf 17248821471)) (node (lf 141304358985951) (lf 130852219371546) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125905424130181) (lf 126456924340326) (lf 125905424130181) (lf 125905424130181)) (node (lf 581699) (lf 125357748256868) (lf 581699) (lf 581699)) (node (lf 62129454243881) (lf 1153051258992459884) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293449) (lf 8781442900588476366880) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110511187370117) (lf 3211615) (lf 122057602613296) (lf 110511187370117)) (node (lf 8781505959783715618958) (lf 15034024032) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1008921229322191048) (lf 1112516660839645198) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926084186217) (lf 8560226073697495678984) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2214797321) (lf 14362894422) (lf 8781713125362212110384) (lf 2214797321)) (node (lf 8120639541) (lf 900822190524940316) (lf 8120639541) (lf 8120639541)) (node (lf 15101239453) (lf 16577331248) (lf 15101239453) (lf 15101239453)) (node (lf 113643749955258445950943288) (lf 8560136005003482988558) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140627843104910) (lf 1008913530995081268) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592303) (lf 109962840637486) (lf 4362592303) (lf 4362592303)) (node (lf 15772442787) (lf 1112516664463523908) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841377) (lf 882790194058133530) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11745419427) (lf 10201464856) (lf 11745419427) (lf 11745419427)) (node (lf 12027664488512300269574) (lf 9150621006130030886998) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899593) (lf 84671522357256) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162395) (lf 1153009474127577120) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 114360215797796) (lf 1138823)) (node (lf 128104447402149) (lf 13423067166) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679499) (lf 9372081032898448162936) (lf 1679499) (lf 1679499)) (node (lf 7584194667) (lf 6493992579054663139336) (lf 7584194667) (lf 7584194667))) (node (node (lf 927828394254614662) (lf 3441009) (lf 13959299142) (lf 927828394254614662)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (node (lf 1745093) (lf 12013797408) (lf 1745093) (lf 1745093)) (node (lf 2007251) (lf 8707556835206096961550) (lf 2007251) (lf 2007251))) (node (node (lf 8043618171440365453450) (lf 107212585173016) (lf 9445669822222513602628) (lf 8043618171440365453450)) (node (lf 105016045559963) (lf 9298167905236374257692) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664186958) (lf 15838666860) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816699) (lf 9445732842930482954254) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677910169) (lf 125357748936804) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862469153) (lf 109964048597056) (lf 70922862469153) (lf 70922862469153)) (node (lf 134706081079493) (lf 1112511167710609488) (lf 134706081079493) (lf 134706081079493)) (node (lf 116061638510494949099438144) (lf 9445804907121590779930) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 8560136017098110894116) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 117659421818926) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1941709) (lf 1112492471180820488) (lf 1941709) (lf 1941709)) (node (lf 69826572574823) (lf 130851011411976) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12147990681) (lf 3539325) (lf 130857453863016) (lf 12147990681)) (node (lf 12685058213) (lf 9150449835259330035736) (lf 12685058213) (lf 12685058213)) (node (lf 8120885273) (lf 1112516662047604768) (lf 8120885273) (lf 8120885273)) (node (lf 8121131061) (lf 6493992582353198022670) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684894365) (lf 864777999202385950) (lf 1044957166320730182) (lf 12684894365)) (node (lf 4094124061) (lf 9150422822457658785832) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 1112511165563125808) (lf 1843297) (lf 1843297)) (node (lf 17249050813) (lf 738675005982015514) (lf 17249050813) (lf 17249050813))) (node (node (lf 1017911383462019235) (lf 123154631360608) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197728417) (lf 9298276011418640646208) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407277777123) (lf 1112519964743286878) (lf 131407277777123) (lf 131407277777123)) (node (lf 1157563659344150720) (lf 114359947362336) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 8781587017975575740452) (lf 11208351879)) (node (lf 11142328850567662002214) (lf 138550948364346) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972559) (lf 9529876494) (lf 14966972559) (lf 14966972559)) (node (lf 1144045712428351662) (lf 8191237149027105013768) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10268893331) (lf 13087653934) (lf 1044931877553094704) (lf 10268893331)) (node (lf 1564851) (lf 7895918118056491204636) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 936847139790258212) (lf 14967070931) (lf 14967070931)) (node (lf 16443416757) (lf 130851414065166) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014166282383) (lf 107213658914856) (lf 9445795929609149972560) (lf 105014166282383)) (node (lf 139100906021045) (lf 9150548923247225389096) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490593) (lf 1062952878165819452) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358756543) (lf 792718201510559770) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1026913085091496068) (lf 136348770959472) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1613893) (lf 136352864600176) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 5682236760618164142088) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244301) (lf 8781496943784004911136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900812293645844612) (lf 3342687) (lf 140749300564016) (lf 900812293645844612)) (node (lf 4362477615) (lf 16644636792) (lf 4362477615) (lf 4362477615)) (node (lf 123159329751240) (lf 1112519959374577678) (lf 123159329751240) (lf 123159329751240)) (node (lf 70926084186161) (lf 8707863076682223829000) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10805780617) (lf 15302418532) (lf 1062952873400778812) (lf 10805780617)) (node (lf 3825541145) (lf 9150422815860589019164) (lf 3825541145) (lf 3825541145)) (node (lf 16980222109) (lf 13154803780) (lf 16980222109) (lf 16980222109)) (node (lf 1153058410315284712) (lf 7674728318260832927758) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18144022470681) (lf 1144021519816441908) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228243487) (lf 8412553066105004310580) (lf 4228243487) (lf 4228243487)) (node (lf 59930430971941) (lf 1153029268759904324) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023808577) (lf 8707745992987516633114) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15503515783) (lf 86871887822876) (lf 15503515783) (lf 15503515783)) (node (lf 114912455598217) (lf 1117015860944175200) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 693629114103578632) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490079) (lf 8781587015776552484896) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3473717) (lf 130852890460196) (lf 1204363)) (node (lf 101716705222821) (lf 136350046027806) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695883) (lf 135805256138803) (lf 1695883) (lf 1695883)) (node (lf 8389501029) (lf 7674584199774221926408) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 3473779) (lf 15972810822) (lf 1204243)) (node (lf 417811) (lf 16643981424) (lf 417811) (lf 417811)) (node (lf 5839151175) (lf 846775146974248992) (lf 5839151175) (lf 5839151175)) (node (lf 2023635) (lf 87970459942926) (lf 2023635) (lf 2023635))) (node (node (lf 33537319477275) (lf 109961632899100) (lf 9445732872617296904260) (lf 33537319477275)) (node (lf 1126004373065261234) (lf 9298185919634883772444) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862875) (lf 16577839214) (lf 140202833862875) (lf 140202833862875)) (node (lf 2072701) (lf 8781713106670514438158) (lf 2072701) (lf 2072701))) (node (node (lf 123705863938201) (lf 13423370352) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268019740704) (lf 8486466149786613104704) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9003074085041039229124) (lf 1062963873282097232) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304359002305) (lf 7231862355198526914592) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1351813) (lf 3227973) (lf 7674728330355460833316) (lf 1351813)) (node (lf 401445) (lf 105565196386356) (lf 401445) (lf 401445)) (node (lf 7449747535) (lf 98415418064904) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 7674638242969750470664) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295670937) (lf 3473791) (lf 140753461313646) (lf 14295670937)) (node (lf 9002857885867424759972) (lf 1035937875659374616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967193) (lf 1112518861070893088) (lf 8120967193) (lf 8120967193)) (node (lf 7852564565) (lf 7674584203072756809742) (lf 7852564565) (lf 7852564565))) (node (node (lf 52229017165851) (lf 1134993976845107230) (lf 1062977062656868422) (lf 52229017165851)) (node (lf 35738221977629) (lf 7896071247040891846696) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329681) (lf 1112516663121346608) (lf 70925010329681) (lf 70925010329681)) (node (lf 16980484285) (lf 96767358402586) (lf 16980484285) (lf 16980484285))) (node (node (lf 3557105701) (lf 1135030264486920288) (lf 3557105701) (lf 3557105701)) (node (lf 141300197630113) (lf 117661166862422) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108013067185963174) (lf 1071984262045827123) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3318163) (lf 130852622024736) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188972292462395396) (lf 3244369) (lf 8781650068370359042084) (lf 1188972292462395396)) (node (lf 131404458762415) (lf 117660629778496) (lf 131404458762415) (lf 131404458762415)) (node (lf 1513271053890756686) (lf 846775145766289422) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946257) (lf 9445615746041636225032) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546515) (lf 13087752250) (lf 8560226095687728234544) (lf 10671546515)) (node (lf 1564823) (lf 900812294920142876) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 1062939679999754276) (lf 16846119067) (lf 16846119067)) (node (lf 974935) (lf 7674638246268285353998) (lf 974935) (lf 974935))) (node (node (lf 122606218076311) (lf 864786795295408174) (lf 9445777922907221852254) (lf 122606218076311)) (node (lf 864795044787683484) (lf 9150611973642008690728) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 141302345375905) (lf 1112519962461585468) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881521099734106334) (lf 8707655920994969059354) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 8265105231896812109908) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004648) (lf 6493893499862860808200) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162383) (lf 8560172043696106668064) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1171595) (lf 3457381) (lf 122058407919676) (lf 1171595)) (node (lf 62126769446959) (lf 139652204838996) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 12013748250) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 9445777875628221857800) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 828750302635278472) (lf 1597552) (lf 8781695117560772362300) (lf 828750302635278472)) (node (lf 12953526453) (lf 1035937875927810076) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266031079580) (lf 2023494) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 1153058410315186360) (lf 8781532962685419290638) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 53328528793625) (lf 954870336271843392) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 7896071253637961613364) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132963) (lf 135803645329478) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590897) (lf 1062934181703106586) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 57727649128485) (lf 116558702215196) (lf 57727649128485) (lf 57727649128485)) (node (lf 114362699776136) (lf 9372081019704308629600) (lf 114362699776136) (lf 114362699776136)) (node (lf 1117020815994978472) (lf 8707556831907562078216) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3277089) (lf 8781650066171335786528) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 548883) (lf 3457321) (lf 8781713116566119088160) (lf 548883)) (node (lf 89464347826477860678582308) (lf 10469900316) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 876623) (lf 1117018059967430756) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 6493974564656153624584) (lf 16040960235) (lf 16040960235))) (node (node (lf 1216014782356905990) (lf 3539303) (lf 13153910852) (lf 1216014782356905990)) (node (lf 106114751783081) (lf 139652339056726) (lf 106114751783081) (lf 106114751783081)) (node (lf 5704933445) (lf 999897533902471194) (lf 5704933445) (lf 5704933445)) (node (lf 1007733) (lf 6493947546356924235790) (lf 1007733) (lf 1007733))) (node (node (lf 10404368998033204142098) (lf 17046790270) (lf 1062957271447289924) (lf 10404368998033204142098)) (node (lf 12953526425) (lf 9150539909450900865052) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701915) (lf 16577708126) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523833403) (lf 1152999578522927118) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756950164884652056) (lf 107215269527616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 7896071256936496496698) (lf 12819226783) (lf 12819226783)) (node (lf 125909316706469) (lf 135805524607046) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889394241) (lf 9445669799132769419290) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597603) (lf 3309881) (lf 7674638258362913259556) (lf 1597603)) (node (lf 128104447385737) (lf 105564391079976) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925259) (lf 806232303356608520) (lf 1925259) (lf 1925259)) (node (lf 138554371817700) (lf 103363220307976) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10403111059) (lf 3449251) (lf 130855843250256) (lf 10403111059)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (node (lf 135254360342678) (lf 98417028677664) (lf 135254360342678) (lf 135254360342678)) (node (lf 1859763) (lf 7674566188674247294990) (lf 1859763) (lf 1859763))) (node (node (lf 103914654638235) (lf 1008892087766876188) (lf 9445795923012080205892) (lf 103914654638235)) (node (lf 35738222026805) (lf 1144000075715706908) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 882803945067020336) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249050875) (lf 7674566195271317061658) (lf 17249050875) (lf 17249050875))) (node (node (lf 8265006124671624773784) (lf 116561319690324) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691323553) (lf 1008911877164236864) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074085041038983332) (lf 1153035862406725683) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304224751809) (lf 8707601881097975398432) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 936838887815823396) (lf 4764803079)) (node (lf 892965) (lf 105565599039546) (lf 892965) (lf 892965)) (node (lf 7449862223) (lf 1062947927477813256) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 7231970428395444469768) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 954862087250788484) (lf 13087473688) (lf 8191237171017337569328) (lf 954862087250788484)) (node (lf 516135) (lf 9150539907251877609496) (lf 516135) (lf 516135)) (node (lf 1549304248956256280) (lf 11006828580) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16712114389) (lf 103363622961166) (lf 16712114389) (lf 16712114389))) (node (node (lf 86441664369572614550798358) (lf 878300894658461736) (lf 8560289163674697580624) (lf 86441664369572614550798358)) (node (lf 8389107765) (lf 1117002670025932840) (lf 8389107765) (lf 8389107765)) (node (lf 8657838113) (lf 1112496872717058108) (lf 8657838113) (lf 8657838113)) (node (lf 115457138711704186634616894) (lf 122056126218266) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905424130211) (lf 1117018065000661092) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933327044768) (lf 1117015866312949856) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755045) (lf 1153057309863182440) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211529) (lf 8191147090228696973344) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187370119) (lf 3227993) (lf 107763951239216) (lf 110511187370119)) (node (lf 1071961176731410598) (lf 138551351017536) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184725470445649) (lf 936847138313863182) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084202577) (lf 1071931485487415304) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7895918115861830975622) (lf 14228217940) (lf 8781650074967428808752) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 9297915703657241051164) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16980336797) (lf 1153057305299779620) (lf 16980336797) (lf 16980336797)) (node (lf 2039929) (lf 7231970431693979353102) (lf 2039929) (lf 2039929))) (node (node (lf 7010483411371519295630) (lf 1135014320159031342) (lf 9445795942803289505896) (lf 7010483411371519295630)) (node (lf 1135012671898681500) (lf 1116985074618597416) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15369789603) (lf 999906881429028932) (lf 15369789603) (lf 15369789603)) (node (lf 2105473) (lf 8560136011600552755226) (lf 2105473) (lf 2105473))) (node (node (lf 11745435815) (lf 98966247473176) (lf 11745435815) (lf 11745435815)) (node (lf 8412670170696942895236) (lf 9150593984532266614870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 8707502788712033533960) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326223) (lf 999887084515278880) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 103365099356196) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 95668115193886) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679555) (lf 1135043453861691504) (lf 1679555) (lf 1679555)) (node (lf 16846282987) (lf 8560009900915381501960) (lf 16846282987) (lf 16846282987))) (node (node (lf 113811198697607) (lf 3162479) (lf 129755526299716) (lf 113811198697607)) (node (lf 12886352046) (lf 139653010145376) (lf 12886352046) (lf 12886352046)) (node (lf 1745107) (lf 738678307805233184) (lf 1745107) (lf 1745107)) (node (lf 2023669) (lf 7674539167076483022862) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 963877532842246168) (lf 8560226106682844512324) (lf 120409073901723)) (node (lf 16711622809) (lf 9371909845535072895004) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701855) (lf 16577790056) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 8560289127390813863950) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357631641) (lf 1144019867797536832) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221944865) (lf 9298194943326812946490) (lf 35738221944865) (lf 35738221944865)) (node (lf 134705812644037) (lf 140754065293382) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926084087873) (lf 8707908122574102265882) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 7231970443788607258660) (lf 4630585349)) (node (lf 128105521160329) (lf 11275206696) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906513101) (lf 16577003528) (lf 15906513101) (lf 15906513101)) (node (lf 138554371768524) (lf 122054918258696) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 12147990675) (lf 3219847) (lf 130856782774366) (lf 12147990675)) (node (lf 103916265447589) (lf 8264898033328603856920) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167513) (lf 999897534305124384) (lf 5839167513) (lf 5839167513)) (node (lf 8389599349) (lf 8781370833098833657870) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684861595) (lf 1116999920441557020) (lf 1062963868517138502) (lf 12684861595)) (node (lf 4094124085) (lf 1144024267119116318) (lf 4094124085) (lf 4094124085)) (node (lf 9371954918371161129118) (lf 936845487502917680) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249050869) (lf 90170288537626) (lf 17249050869) (lf 17249050869))) (node (node (lf 11208532131) (lf 117657073221718) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171361) (lf 1116998268758130752) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029808365639) (lf 1062971569863491678) (lf 61029808365639) (lf 61029808365639)) (node (lf 1157564759124410560) (lf 103364830920736) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 1071946878650204196) (lf 10134560903)) (node (lf 26941189316623) (lf 126456320278586) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730831) (lf 1153019920025387016) (lf 16040730831) (lf 16040730831)) (node (lf 1144045712696983726) (lf 8707709954294892953608) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5838675991) (lf 13087522846) (lf 9445615768031868780592) (lf 5838675991)) (node (lf 1515687) (lf 9371909843336049639448) (lf 1515687) (lf 1515687)) (node (lf 1794259) (lf 846766897885577252) (lf 1794259) (lf 1794259)) (node (lf 16980549813) (lf 122055320911886) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326811) (lf 1008913530189774888) (lf 8781695128555888640080) (lf 122606352326811)) (node (lf 106115557187765) (lf 9150539916047970631720) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321377) (lf 1044938475629772860) (lf 15101321377) (lf 15101321377)) (node (lf 141304358985919) (lf 140747824168986) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 125906229436549) (lf 1117019164512288870) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 1117018065336205412) (lf 1614019) (lf 1614019)) (node (lf 66527500754985) (lf 1153057310131617900) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326217) (lf 7231970441589584003104) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261243017) (lf 3244383) (lf 127555160834096) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 15302459492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1008921229322191048) (lf 1062947927880466446) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722695761) (lf 8707800026287440527368) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10805780631) (lf 15033524320) (lf 882808885755805756) (lf 10805780631)) (node (lf 4362543145) (lf 7822257242551085383708) (lf 4362543145) (lf 4362543145)) (node (lf 16980385997) (lf 12616958003) (lf 16980385997) (lf 16980385997)) (node (lf 141303956283625) (lf 8707709957593427836942) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140627843072142) (lf 1026927929504596020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592287) (lf 1008901981559586862) (lf 4362592287) (lf 4362592287)) (node (lf 8634112179769926238370) (lf 1112518863486812228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841345) (lf 7674728324857902694426) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15503515811) (lf 136349643374616) (lf 15503515811) (lf 15503515811)) (node (lf 12027736546106338197510) (lf 1117010363386036310) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899561) (lf 6493947543058389352456) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195163) (lf 8191291205416773091360) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 122056797306916) (lf 1204359)) (node (lf 97318121824393) (lf 117658348077086) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695939) (lf 135798813253640) (lf 1695939) (lf 1695939)) (node (lf 68727060930661) (lf 6936714436824497684488) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 927837190347636870) (lf 3457393) (lf 14898937926) (lf 927837190347636870)) (node (lf 434227) (lf 139653278580836) (lf 434227) (lf 434227)) (node (lf 2007253) (lf 16577200160) (lf 2007253) (lf 2007253)) (node (lf 2007219) (lf 8781343811501069385742) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539877081226) (lf 1116999920173121560) (lf 8560289157077627813956) (lf 8043618172539877081226)) (node (lf 138001528627387) (lf 9371954881531346681884) (lf 138001528627387) (lf 138001528627387)) (node (lf 105784551419033653416149022) (lf 16577822828) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16846250171) (lf 8707908115977032499214) (lf 16846250171) (lf 16846250171))) (node (node (lf 123705863954585) (lf 126457260105830) (lf 123705863954585) (lf 123705863954585)) (node (lf 96716463925156082222497824) (lf 1144024269400817728) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 134706081079461) (lf 1044949469739221043) (lf 134706081079461) (lf 134706081079461)) (node (lf 116061638501487749844697152) (lf 90170691190816) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1122437) (lf 3547567) (lf 8707709969688055742500) (lf 1122437)) (node (lf 8560118005452542083208) (lf 11677859886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1695823) (lf 882803942382665736) (lf 1695823) (lf 1695823)) (node (lf 62129856897071) (lf 140746616209416) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295474329) (lf 3359103) (lf 140753058660456) (lf 14295474329)) (node (lf 134702859460773) (lf 9371810764144247308312) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967253) (lf 1062937480237834272) (lf 8120967253) (lf 8120967253)) (node (lf 8389566565) (lf 6936714440123032567822) (lf 8389566565) (lf 8389566565))) (node (node (lf 1548445) (lf 1008893187278503966) (lf 1062971565098647622) (lf 1548445)) (node (lf 8389107771) (lf 9297996775047603634216) (lf 8389107771) (lf 8389107771)) (node (lf 6510338129) (lf 1044931877552939056) (lf 6510338129) (lf 6510338129)) (node (lf 16980549869) (lf 7674584209669826576410) (lf 16980549869) (lf 16980549869))) (node (node (lf 1351717) (lf 123158389456992) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 116561655234644) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777063) (lf 1153043562411065438) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162371) (lf 122056528871456) (lf 3162371) (lf 3162371)))) (node (node (node (lf 747680011046158471) (lf 3342667) (lf 9445669804630327558180) (lf 747680011046158471)) (node (lf 97318524477583) (lf 139650460008506) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714383) (lf 12013649934) (lf 16040714383) (lf 16040714383)) (node (lf 9372022478413690945710) (lf 8560172030501967134728) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671562903) (lf 12080734260) (lf 1062946276331012144) (lf 10671562903)) (node (lf 1466535) (lf 8264852999531353325596) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 1112503468176310308) (lf 16846151899) (lf 16846151899)) (node (lf 991351) (lf 140747018862606) (lf 991351) (lf 991351))) (node (node (lf 122606352326799) (lf 1116999921246863400) (lf 9445804936808404729936) (lf 122606352326799)) (node (lf 106115557138589) (lf 9150593959243499175976) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821457) (lf 1062952874139287612) (lf 17248821457) (lf 17248821457)) (node (lf 140204578824415) (lf 7674638252865355120666) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8412526037914533249156) (lf 136352529055856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1459212463387459588) (lf 138551887888496) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642281) (lf 5903597689503081414664) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260685) (lf 882793492593016864) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7379454317793297612932) (lf 3514795) (lf 107764756545596) (lf 7379454317793297612932)) (node (lf 7583703087) (lf 16913072252) (lf 7583703087) (lf 7583703087)) (node (lf 123159329734856) (lf 1153019920428040206) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722499121) (lf 8781650052977196253192) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12416458905) (lf 15436177510) (lf 1071960072789737532) (lf 12416458905)) (node (lf 8120639529) (lf 8265006121918684200988) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266031145164) (lf 16577495108) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 9445854497302812360888) (lf 8191237152325639897102) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 35736342749213) (lf 107214866874426) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341871) (lf 837768494254080052) (lf 8523341871) (lf 8523341871)) (node (lf 57731139018789) (lf 1153057307447263300) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023743073) (lf 8781532969282489057306) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8486285992611741450374) (lf 92369446043676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595131529) (lf 1135030259722092640) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425576) (lf 7674539163777948139528) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178785) (lf 9445669802431304302624) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335435) (lf 3522869) (lf 140748495257636) (lf 1335435)) (node (lf 97318121808009) (lf 138549069316126) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794243) (lf 135805658841139) (lf 1794243) (lf 1794243)) (node (lf 13429788193594314408036) (lf 8191093033839028895752) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10109185075051814371347) (lf 3252619) (lf 17180917830) (lf 10109185075051814371347)) (node (lf 1482931) (lf 16912449648) (lf 1482931) (lf 1482931)) (node (lf 6376054855) (lf 846764698862321696) (lf 6376054855) (lf 6376054855)) (node (lf 2056419) (lf 6493974567954688507918) (lf 2056419) (lf 2056419))) (node (node (lf 4093878299) (lf 109964250284060) (lf 8707908145663846449220) (lf 4093878299)) (node (lf 9224227824150620029082) (lf 1035913683719208988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862871) (lf 17180917811) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889607277) (lf 9445795893325266255886) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123708011454621) (lf 136352864755832) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228420168508112928) (lf 963875880890449984) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9003074085041039229092) (lf 1112518864292118608) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358969569) (lf 738678304516898848) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1613957) (lf 3260741) (lf 8191237164420267802660) (lf 1613957)) (node (lf 499761) (lf 13423247412) (lf 499761) (lf 499761)) (node (lf 5436465167) (lf 135798813409288) (lf 5436465167) (lf 5436465167)) (node (lf 110621361578709332567834702) (lf 8191147077034557440008) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14295474309) (lf 3539327) (lf 7231970450385677025328) (lf 14295474309)) (node (lf 466995) (lf 109961364242456) (lf 466995) (lf 466995)) (node (lf 1549304248956272724) (lf 1153019921635999776) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 7852564533) (lf 8191093037137563779086) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022421519) (lf 1144001176099864606) (lf 1071984262045827142) (lf 18144022421519)) (node (lf 68723839311925) (lf 9150449844055423057960) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332689952801) (lf 1112518862144634928) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513900345131196) (lf 103364428267546) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6778331173) (lf 1144037459983581280) (lf 6778331173) (lf 6778331173)) (node (lf 7121298999747529801888) (lf 1117010368754810966) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108016365787996326) (lf 1071984266676387944) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3326211) (lf 140748226822176) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061028098481635332) (lf 3260753) (lf 8781713118765142343716) (lf 9740061028098481635332)) (node (lf 131403519221903) (lf 123158187999296) (lf 131403519221903) (lf 131403519221903)) (node (lf 184724396580942) (lf 1112492471583473678) (lf 184724396580942) (lf 184724396580942)) (node (lf 62129856946225) (lf 936823494653034504) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429642899) (lf 12886040640) (lf 8707800048277673082928) (lf 14429642899)) (node (lf 2023615) (lf 8412471988117571960860) (lf 2023615) (lf 2023615)) (node (lf 15101288661) (lf 1112518861339328548) (lf 15101288661) (lf 15101288661)) (node (lf 2040055) (lf 8191147080333092323342) (lf 2040055) (lf 2040055))) (node (node (lf 105014032031887) (lf 878307492130979886) (lf 8781713150650979549278) (lf 105014032031887)) (node (lf 1135012671898730676) (lf 1035920280788975656) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1153045214564843680) (lf 107764152582212) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445881521099734106302) (lf 8781442897289941483546) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3154452519) (lf 1144050654123114616) (lf 3154452519) (lf 3154452519)) (node (lf 125907571875973) (lf 963886876006727764) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196226605860044840) (lf 6936615357632695353352) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3211535) (lf 8707745996286051516448) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1269899) (lf 3539301) (lf 127555966140476) (lf 1269899)) (node (lf 4362477609) (lf 123159664394326) (lf 4362477609) (lf 4362477609)) (node (lf 14698602707) (lf 792718200235491354) (lf 14698602707) (lf 14698602707)) (node (lf 70926083956785) (lf 8781713103371979554824) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1269787) (lf 16644137080) (lf 8781713131959281877052) (lf 1269787)) (node (lf 12416622761) (lf 109961632677916) (lf 12416622761) (lf 12416622761)) (node (lf 1135026967093543068) (lf 13959299123) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 2056315) (lf 9445615749340171108366) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293663) (lf 963877535526600768) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 1135017069340753972) (lf 17114341567) (lf 17114341567)) (node (lf 128108474425541) (lf 122052099489843) (lf 128108474425541) (lf 128108474425541)) (node (lf 70926889590881) (lf 1071941381092065306) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 31338833158153) (lf 117658213859356) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476249731208) (lf 1035953266137808996) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925227) (lf 8781343808202534502408) (lf 1925227) (lf 1925227)) (node (lf 3326241) (lf 9445732852826087604256) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p40543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140c47788df120e236c0c181850db21c1c46488c50e8e22fc8fe88d6903f1d9c49d881e926f05f44818937121a01fc0b9807d02d21484921817f127a41d43d288ff2492231249ec767243e24ee36f919e926f05fc486817300fe01f406b816702fa240c16f8169126e153483a49378ece24d490f490d82fe243446f907502fa109420e8937247214cc48387750dca488447f8935120524de49f893d0eea24ec36f8935244124360bf8425083a24342a688ea82ff05f40b9817f137e48444814935861e467a488c415083a11ca486c52f11d5242e03f807d06fa038c0b345278a4e260449b89108a4f149c485890c8a4f061449a417f8a4e237a0bed23711de05fc91d817d118948ee92380b7247d23ae0b9807f00fa05a491d417d80fa05cc03f817d119a0df40b380e3096623aa923d2370e3a4916212841509f948fe91b871d084a105427b417fa46e05cc47788df0f0e149c0bf81850306231491f88c8a46f491491b88dea48b10949238173248a0f1c1bf82df20ea1c7420a924b023213fc24b86f911fe1da4483524ba48e05cc1e2813711914916923907506120c1c922923911fe23143b489070a3e492625a88eaa48b49144665247a48a23342a69238a48b48dc0b9807f00fa05a4290924511d6237c1be87ab02ce23fc06b84b5118949160b99237245e237a921c07f00fa490616882cd02cd48be03f807d245d48fe03f807d01ae059c1b481690a06241c46b86d90e021d1c418923d917222da91bd2370a9a41d43c288faa46f48dc91dc8cd247301fc03e92391eb204ec76f523980fe01f409e81431d0d48de0b9807f00fa26fc0b4854d20ea1dbc48352358dbe0c3437b523389960514083516f85ba0f1a46bc07f00fa035c05a816711ae0e0c1be88db22de237a918c7df107722bc41d522f86fa0f1c1688166a45b1fb43e8522b8796489601992250101471e2f991c6a453038c913c47d094d48961eb92238fb620bc4214ac79092227c3f04835906a20dc45a452782e601fc010801f001a005420e807d02fe05a4293838b02ce2b1c4778185118905fe466817f11dd4886466817b1189242e0bf890a926f05ec0c28936a42313c446492111199487e46f88ff0eea241a90ec1eb0b79485e1bd9216857b1b2c182829f06b2072c15e521b850e09a290cc57d0d550aae0b682aaa3ef1b7c18691f6a42f079c1438264a42b1b7c2f786f6a40f1b7c8fb49df86fa0f1a4c4c3890ca126164c489b513aa1e344c249899312277c3c4898093bf1e2c3c689b4903f207c4ef5195817a13e24c7c20705924654400481fa40e263a3e0c7c1103d0aae14b82aaa4271b84384875ca42305dc46f520f8bae266a906c8b91141482e481878111bd201e44c8806937f01fc03e852502d1263e4c7878d137d482641988a5914e229249ac17d1269481e3b9877513010c6e03f82a106354816384873ea407201c44c88a882db206c451416982d20b740b65201830e47fe3e988af0ff147f63e0883486370de418d489b8dbe1b2418186f68f871f0c44d868ca3f7158c2de481b9162206a8fcc7150ec120863e188210591201641988a71009220645c8880a3ef1b0c37b48979132225a8fac6a305cd0e5e418839693731b841c487610ec61a8c12c82e6931326243c789b8a3e70a8437087150d5547c614f82bca3df40348f6c24720e147ae124906486271c0c14c8312a3d306fc10351e78e121d7a135c2471c6509a613482db04d507de0d781f6a3cb134c08951e385420c7434c82e6a3c30a843878320969f1b7c3628acc967f0a8418d4b3b8dbe2d3a2d3c6e303de15ac2dd45a1967e2cf42568b3a8793168434985a6878b0f2416683c4a3bf1cc43da84f7061a1b1c37d51dd975e303c3b78c10a3b704cc24a84f8a3b31b442ce51d78f460dfc3b051d5861608e28e9c0fd02b20b9a8e8c307032a03f28e7c3b907520b9a444c8410bb61ef63de8888907b227c41e51cd85b60f028e5c3090df9472636f91c7861a1bf24efc9df13721dec4c44ad195a20b743b148139132204a568c6e1094a1a843ae423b83d616fa11ac235059e08ea566c30d0df52b1e06b80d50a5610940144ac5958a2b1c56684ab15a12d5e18786fc969f0c3c37d4ac995922d545ab84ab169d2b265648b51095a2d2a564c4b1096e2d22562cac3159212b45624ac3896212dc56151c580fa025a8e1c1f30ac616ea8e0c6c50de946fe08c84fea37b0f2c2b9802f07b146ee17e83c28af30f2c2bc803507b146e6016820300b946de2178027003e113c8dac607085146ce07a80c0a363135435551af889e114413751ad8c0e18a28d5c04b2353094404451a788a211c28d2c4d90851468e0fd91a1808e01728cfc6c30df1467600c8011233708b403a5199860e0f1a422c8ad1089465e1648819232b22e4410519386f609ba8c8c24d0519463e10f8074a31b012c044518b885e46262278470a3030e2c3849180a30f1f448c2c8ad0fb9460e07982e68fdb22b43f6447788a2025a23ac475081a11da8c0c6e10a4a1e6c3b0517f8dc607ac173517d870a1c5418f41cd88ae026a0e3c1c7039a00a2325c6e10c9645ee0f985c096cf18dc0f1825496c32d9c60585d316c12d9e2e285c916cd45e62e28bd4a2ef07ac2dd51758b8a15842bd517381b612928b8c22b04320b9a8b7c2e9064e0e628b6c5610b65) (q (ReplayFast.packedGroup 6 0x1fa404f47b98fd6027a004c7b900111efe3df80088f771eec00447b78f6e00228c6c44523194c6601d83e4926b1b7c49a490b86ee242a90ec6e32439246e240891aa3cf1b848f35215861a48528fdc6e323f5475e37091d6a3cb01fc8f24b578dbe2d5a8e0c6df2381472e36f91ca959b1b7c56651c38dc6470a11dc6e30475044603f8110822b01fc08a411780fe045a049c07d0125073603e81cc813701f404d475d8dc21d72191c2a106450c8615083208ecb1b843b2475f8dc21d7a089c07f0225120e1e884828df71b7c37d46f78dbe1bda37ac6df0de90f8e1e783e28ec71b843b145bd8dc616f28bdc6e322f5170637185c08b731b8c2dc51778dc645da2ddc6e30b7516fe37185be8adf0f4c2b743e1879e0f821f4c3cf07d10f9e1e783e687cb0f3c1f241b5854606d204ac07d012911de03e8476a2e71b948b944a38dca128a252c6e5094912a637284a8a61b0f3c986409788ae025a98bc45124412d3e2f78b4ea62b1324989c48509f121c64488870a6231ba42f0530f90761f1a986c0410862124c2cd83e8a6171d0c608527989a249e2984c6e915394bd607a92ad0452085c49e92f5034548de03e9236a60f103420c84f8a60b095c0fb530380fa052c8f281a9002e029c1d383b701264c0612b82e6912721cc44952ff88624bf61e7840307c94bee3a18642927f0f3c49f498188aa13342a78980a5f3115c97bc25f0ca14bd649e807d074e0a1c173805301254bce2ad83bd25e304cc07a81aca5bf03d496f52ef876e4b9a976c03d03a9033e02583cd0f8e1f7c423805b00ba021c04483ed019e0dd40ef898ea5d71f1c3ef805b010e03a409c81a4a5cf013c973493f880624fa974c3a704ba0a42973c05105cd4b7e96f80c2a5cb1804321498fa3f2016c17a898ea5c716ac2ec52e188a613342a7852aa5bf005c03847db80661f6a96ec02b0fb54b6e1e7893e8f9f20bc3e752d98dd22f1a3edc0810fb620bc4318460a5af091c807407b845a01e603c800b00f54b56365873ea4af10b492b52d3808e47e2968c0472549076e11282e683a7076c00881d2812f01f402a8261012d4b3e0ad82e6a4f3133c3554f27a4f21104221914a845f08bc17347fd8242047c79347ef915e1fba3e5c7cb0ff94b3601180c6a59717f42fd85630b811bbe37787b4a5930ff42fc52c7891e1aaa962c039044e076a961c3cf08560f8a958c07d09b2058495852c18f8e1f4e45787d2a57f154c23952bd872a421295dc3d108514ae61219080a56f0f3c02083e4a56b00ac94a517d854245f2959c4cd09f14ac60898017012948de0a59236a55f1c4c3b05259885a4962956c04d255700dc03852a9a4d213f218fc2a107060c7a953c7d3115e1f1c952c0ed00b54a8e34f860f0b7a195a950ca6914be1dcc532529f8d5649fc1e98428a53b152c94dc42d08e522164538884a5330acc0e85297844603e40385295840a4682949c23f20f54a4600c81d490ef00640e847f590ee1fd2947c3cf07ee24fa3e5c8910f954a360768060a51704f429d80ed030d222e44588af10b54a1624284fe80c710c4942406180c600040305285879e4a1427b5287879e4a1a944c49509ed474606b91d0a50f00fc1f452858926123494052298dca48a2253c5290dca038c253528383ce099a18ec2a10639236e26688da8fff20bc3ff5281a4fe10a2913c6e5244d49fe307860d0d55026603e8098a4fb0e3c0c446f3a33e0b9c37987b4a4f7075c15982e6a4f349dc8988447225549de21e843b22714816266923f240a14ba93ac13309f149ce216855908dd49c60128428a4df03a4061526d807203ec111807aa4d7153c8edc43123b549a6387831ca4cf0f4c35552658a9611ca931c307077d498624a80c2a4bf03e4173525d8aba11ca92dc0f500e549662ac8472a4af155c2395255879e0fd449f5253890a031a928c55108e5493e41787daa49b03d4061524b81d2016a924c8910ff9135629684d5248f1b9425352458a8a119a921c4cd0a5d48fe3a884cd0a9a14ba91dc54908cd48e603f923781464792910c07d244148be2a18466a443013404a521f8dca1b84299521188221034906c6e50dc214a2444c88907b1482e09a81aca3f300ac02e47f191221fc28e3c03b00ed467e1d583bb05cd26fe15282a3005126060ab852a927f00fc218849507c524f60a8815505cd24de0f0916c911b21cc4464531861603f2296c531083214b248dc0df09492436370838523f11d86370876092171c0436c876b0c721d12483c05b0fbb1f7445687c492070b44166817091d7482c47f48db8a9e13f242bc8570815235e1e5803308be0f5c462c83b10b522fe22f88b78fb620bc431481f860603023e4c37f07811be636f86f88e8f1b7c8e34707913e1f2237ec6df0df90da61a58337123505fe13281f30c9905f60be89030e0e05fc0b9835b06d20f12383c70702fe05cc45b874706d3207c0bf81730f3a0da447548b7a48a207e0be89030e0e05fc0b987a90e8f48bc466470782fe05f40b9800d003a48e438388c902f2240c477854d09d60f141ac80c88e0f48e40bf817d0e0e05cc1b4890306b61e741e2470782fa13c44814369884a1074297890b0a5105fe0be817f1205061690688b6830722bc445417f82fe05cc4869243126e207c0b9807f00fa10940b4841d0a52038c0b3838306d2) (ReplayFast.packedGroup 6 0x102e424840aa4df00bc1eb805b090a49baa2cc83b07b1515e3f393fca80303b4a0053db87ee4f6aa2ac2510115514e08a93ef0225514611381d6a353112c8d4544f85da1b5aa26c2e104cd512e27e84f90d9a1c2c35554498f7e210c1ec5447870604523e5c7cb030d51162c185950d5550060229400a887164c0eb543b809a4c04568943aa88300dc24a931d0186032436980f923e150fe0ad815f15a250f6173943b81f24ab2a1cc0e3095108be10d822ea86f1b2c2cf5425809a5094a165435814600a40d782e702be096c04954338236132c09e851710da21bc3f78849020e00141f65301812a4c048e2543184c2098c173542f891e4f12a16c04d264550ae2578186a853058ca13c16505cd509604a91c501f203c4980c3872601463e01c804d231d12062409246a84704b40518114a84300aca0fd41725a1507696880472683110424f9340a83710a408a87170639506626684f6a82f1f1c3e9931ea82b164c98e5413839200a2a08c2cd02d5503e09e84cb020d503622b8094a817014c02a82e6a7d710cc9f5532988864ca2967c15f259d502602292a6a80f03e497354058032075aa01d2c125a150060a1853b27fa061c92487e2a7ff1f148c293fca46704b491953fd8892050c04353fb87060c729fcc3d327254fde02584450276046c9fac087230e02029f9c4350e6e125c27f53f18c0e469603f91a4a7df0e0c43d53eda74a1aaa9f5c59923594fa610191a0a7cf0c0407e53e581da4c929f1c0330ae64f869118080a7bf1cc449d53a78d924e9a9eed1e5022a053627e814d10f54f6e219858b26314d4601c9350a7b3127c9e353d7893e4f562d58bbaa7a70c1411953d18892051404553cf838a00a236ac0c10daa030a9e6c15708aa48829e5c457012e24f491053c98ab613f298dc45726354f1e22185ab07d5488e91183d8a78b182c30486aaa6171ba498553c38182030c36a91f0a78303d499153bf87de09342d48650a77b127c1f653bba4f21aac3058428a7730b748f353b780fa115c9cfc6070b1a4e7a9dac58b26394ece2b883d8a763209443653af879e10cc214536388864d8a9d6c449246d4eae0fc805ca7531f3c0fc92d2a71311249c453a786061be29d2c0a509054e8e11a8a28a743008c0ea537387de2b1c8c640cba6e6016a062c0cb001e03129cfd26927254e76015820326ce4c3c8fc539b8866160c2ca83dd24f213fc3108428a733497412f809702aa054449e9171076e0a429cbc56103c216cc35e9395910621a42bd5393886a189495dc7370e5249e495d86aaa723052c99c538f84424e3601e81d50046030a9c5c7df0fc220ec3839364a713051404353878b324c729c2c49f14d5063e026818f02aa05449c1cad100e14e0621a937f8e6218929bec7650f614dee020859907d10e161c287150ec948662c492188d1b15ec435868ca6f3103420d8628a6ef025402982e6a6eb11f4252533d88964cf29b9d30f07ad460e07d9182837306e43db53719086493c040536f8fa202029b6c3ed26d74da41eb53638aee4d8a9b4c84510714d9e2bb83d8a6cb00cc96981bf07b14d8e1ec85ab107221141f7536181ea01c29afc1af04dd4d762c68628a6b7145c9acc871109517662ef81bf0bb14d5e3e98080a6ab21143e253538866162c3145351844e01c29a7c7510a510c7e38c831ea69b03740708028a69746140435349899213e424283d6a68f005c03951a588a646929a2c6d10b3d4d0e98783d8a6831f1442283eca67f4b9c038533d808a46a2934c1b124d14cee2e9805ca673049499053378d42491a99ac22d05210fc62d4849b07e14cce12d831ca66306bc014532f89221aaa996c1252465166e2c3859b0d554cae4498640a65316ac1f753278c82224c426532380724c8a992c04500b54c8e10f8070a643028c08952ef874e4bba98fc02b01014aae07a92aaa63b10c401f849507d14c6e12f91c4a5bb00cc1eb52b1893e2b0a954c045010d4a8e07780f705cd49de2db85f6a4d316042da856ea4bb097c91fc457013148de0228088a467028c0615205899e13442c386aaa3bf1c541c2831ca3a709448c65179828a48cc8b6c005010d3c9e01180c095a3085c11482e69587012c1f6498f8056263a49bc2a12551230e21a91de91130f2c44448c188a6481245cc0d723a522c634c92a2915f10e496e48ad88721182453c44f24b9227e2299250913b1b6c49b48998dc22b42448c4bd15851bb636d916c8b671b6c2d943d787960f5a1edc3cb07b50f661e583d88daf1b5c37647498db21d223a2c6d90e890fc61e683f087d70f341f543ef879a0fba447c5c722f10aa614b82a8855b0a5c15643ed879a0fb243ec125246d21ee150926890cb2194793487388aa4ac2432c43924ed20de229923e902f20dc40b4809906e20223f4c8a70fd11ee645387b8905f229c43247eb905e1faa3dfc82f0f7d1f9e41787e6904b22bc4124009915e0022435c89910f921a6458887a905722c4415480b9162202a04fc8b9013d203645c880c85f721cc17d486790e6230a416c8731059215644888c090a7224443447bb913e1eea428c89f10cd212644f8848904722b441147b7915a1eda414c8ad111d209e456886a8d1b2274346440b90aa102a412c8530815208e428840a85f7209c17d47eb90520bea164c82505911fa641182c8813f))) (q (ReplayFast.packedGroup 6 0x574e456947d25a557460268476a343011c8d093552651573e1d8920aab9b029c0a48112ab970ad40e855c982620ed41b355c7842606bc0e855c5814203c406355c3843e0a4aae0c5970b0a1aaaadfc4550129531e20894c6ab7b050caaa5475805e216c42c885d10762114383947507b156ee33e8466a4e301fc26e831924e12b0e2228ac2a963151407694b0ab7310bc23852b788564adaadbc43d08c1181630086050d1956d6303843529be4abc21455b3aa5a4f829dfc04b230a21149df8088ab6307540e981b1056e1aaaa2bd2b10096515c42755af808e127c9ad83ecab5b00bc1eb55118a86117a561c845230a012c561808709365442ad5c0452a0206fc8fc55a9808a4e721f7c04707dd569e38e861eab4b152c2375591872a5642ad1c5830b2a49e427b531382324c4aad0c0ed13d5467e04a81ab00a601548cf559f81c61292acec58d0c4d566e0548482ab3348b40405597875a08741495485899a1534a4244658a861192acac0230022031a966c03d259a0762ac9c02f27c956462a3818cab1f057c18e558d86fa05ac16883c2ab1722fc04055898876117aac3c11b29ed561618383c2ab07036c923558185ba0b3407e5271a4e20452abfca0913fa12b44ff54b1808a10fca58805aaafb002ca02557b887a55e63358460aaef10c41f4557587de520c23053fb822a4fec0895573887255c62a2845eaadf14fc22f5461806e5184038556d865228f2ab5c43100760fa2ab4c4451585559e29a9565887e117a99cc4d32671558e0a292a8aac307e4030555f88620f82aaec4510129556e09b80c4aab31494aabc38b0ec5552602083e896e30d041a2833516e1549e1249548968f549c5a385cb1685555602294ad00b9554e8599551849241faaa7c2491e95553611f91eb20e11bbe39786eeaa9704d41b15549848a406aaa3c02f2686550206ac0d901aa00a2aa2c133092a00fc064554387b2231422f5541805e016aa9fc43f011154f621f8907808a241c044553b826a54e639a84faaa6f216423051798fda46142249178a7c315cc1ec50c18afa49e2810c03327c12f1e02594e09773173c53a4b898492091c8104ac195824304122902a958308fc11e9036957701140424ab995722e2455d84b115812e2625a84b3178d2ae65dc8ab9097a2efa1a4c34906622e22a9ad10d028a3bd2a99c5372a6310ec232552f887e1182a96c8c508c154ae21184110c49513e35a944e916b1f0445a5529914a225258fc5cf163d549e2eb85cd17a5549637186e10c99548e022805caa4300f4060551f814203025f1c41f084a0b6402b89be97c346148c64ac5958a22445eecbdd096612bc5f14bdd97c212e45f348918976224425a8bdcaa3b178c8fd546d807a0314061829f28d9546e9738076aa335464a8d8bcd0baa2f52a8dc5d30bae2f3aa8ccb45168e17445a055178cfa22b2a8ac44f08d9544e300843d10454d2e022934b0fa1544609c852aa2db45b4083550f916e53da280c04b07dd13ee27d84110a0153f63e9918529fa0202a86c0e101ae01caa85c7430a3154261d8828eaa0f110424f943281ef03dc1db81aca70703d401b83a707620edc9e192e701424e0aa82c14b0129540e45b8462aa0300ac0229237010e47e402d8375019a09cc0ef898ea9ff03e415880c0a9fb000404354fb808e0fb2a7cc8c507ad53de0198080a9eb1d8c3ae82cd0d221be2317c5f31599189e31384130c5d53ce384851f23ad201601489bf03da0b9a386c80507391c2e385870d085153c6005801903b153be13194ed82aa0262a75c3cf086210a2a74c7b30f621b0c56654e7833e0d5c1e154e58e021d1298cc42b2631538ea718b471686171c5a054e3a9c617542e78bcaa9c72f4c2e48bcea9c310fc230948b0111202e303862a90071c243b0424b840e092c4058802a9bf13342298428a5ff010497f54dd887a198c2305487879a521aa6dd48b231953562d594d4a9b3011ca6bd3290cc6534aa6ac5db0f7a2132a69d483115953461c58764a99f120ca2e54cd89064f12a65c6070c494fe630393f90851201e403881ca88f511c99054c9840e5306a60857aa60704a4981547f899a51faa63c4230c51531609484d309f1530e8ba94c190d2200aa5fc42309f152f636b9209073152ee2a6934ea973522c22f54a987fa100ca54931ca96f10e4a5ac54529674b44a58d47d08bd52be2698114a69f114c9a754ada6961f120a7c125029e4c829c7c58d271d52ae36f85f6a953164c2c5900f048e4202a53c221052552963dd87d4a947162c8d654a188aa055c04a549f877a52760ab81a8a9371cc42ad84fd08461892a4cc6a50c21525e1268098a91f1f4ca47949590b6117aa49c4f72923182c304932f89264cbaa47c0470fa21f54422870700b612cc1f6548d877a0a4aa45c7e710c5522609d8086a90f4ca4300840aa8fb1f3c4315475a8ea0fba457c43928fa22baa42c73109ed4bfe2cc92fea907212442e5481916e0202a3fc4550a5551f602380810fa21f54422870707de1734969547ba74a49faa3cc15724b951de92e825f127a0edc10e8288a8eb17248d054738a9a13f2a38c4d902dd51be41d83d6a46348c41ec546d81420b9aa35c005254951a60fc828ca8cf1f3c02e5465a602518e0b18094a8c3005c063545f89321244a2ed3c50c51516e0258445010d) (q (ReplayFast.packedGroup 6 0x108c2b894a50086315439e86270ae210d4315860b0aca106c4058d192dba495cadc8d1f07f234242dc8cf90cc259fab6ecd191832471404a8387052a0a6467f96c1045a0a4c1d983ad1a3e4c04333815b06462942b6dc3fb231d5b663158299052e08b49ae828d0526096cb1a887b14755b5e0858c54aca3110cb285433888250cab22d2132c89590635b9640a97b0a14a5e55af888256baa2bc44528ad56f622495bca93710d4a4d48af805622ba9b1c03526c55b5601792a4ada70fe48cd416d85da05b2b10d1c12c4105662aa8158ac731df4b1c52b1888a4ac2aa6c3252a992e261218b88ada3090c8f5489181d22242a7fc03729fd4b5e12492d697c70b5c5f154e785fa539ab67c03526cd5b3601693668f730a743dc409f853a027ab65c3f923395a9e2b696a68cab0df432a56438b8a590aae2c0372b89571e01c95c68a031114280553b8ab654eaa77c45729dd22762e4889cad9311540b28389013558d61ac9634ad8f036c91352698c1a49a248dc6e5123548563629214ad8b106c31556c38e7a189a942cd0919fe537442d87d3107653dc96e811925095b0668c8d092d5633fab5fc2b503a5042eb5f84130846042c39e86270ae252940258cf8a94b00cc1e5829d05361edca52883902324a141ed56bfac16042ab5ec743154f2a945348781154d35e66bc96bb8f761182b05c4352c155ae61d88292a4730914661410b821633e23ddc8c507b1042e085803307960a7414d804b088a1eeca5287e10232021c09c923918f548b621a822d007216340e991ad03aa06bc0d886270e6235fe2e093a70bed3526217822d07f201e4adc828d052611d403d841b06f656143d4862a9877035c0b7410b8216047c677482d887e150c46b47d9889a59f21a6c44d0aa659f2085c29d053253dc3e887ed02161324082813922f21f6441683cb294a0114025922d052e352461d8d7f086a153c07a8133034e13f41c6871d069948b614e82992d72324c09d94f7245a0412b5cc11b023e326ab5bc731086a13f2b5ac4d3025213f2b59c37b04d95ac642d96af8a8a5592b56c73d2d215aae1ec88c529b95aa61138078ad4f1c5c30856a5904e1462b51c7bb0fc15a863b08652ac5300dc07a932ca94b0a7414d8033294a53da4c4c9890c99589601c962880f70fe403d822d2c4a11d2b4fc49f0dd22efab4ec5630bca45dab4dc4cd2d33153c27c55cb807a572aad9c66f2b654c4e96e931329ed1efe21f83cb053a0a6c022802f08c21efc4315697825a48e298cc3f526315a562689444aa83011caa0569388720fbab48c4d3025e13fa49bc42d0a9624dab47c6070ca15a362d58640abf714ec24f84410a2d496e01b925aa357012c22295fb23555a2e2c681d4ad131be4b43c6930d8a17042fc5685861e1be2b41c155045d22262d58888ad0300ec1fb919aacff16ac54c567d885e11cab3dc839108646143e79500acf301149755677815600a2b3ac4e1085155be21d956eace701149fe56718706506ab37c043254959b643d831d0c1618aa933c3d124cd4ffe02293ff2549519e1029467237959ae36386f4acd34efc3e25281879e123426f9280accf10f432e8460a56f0fcc95b5469849a51a295bc593256d59962d58a70a667137404c93332c8d598e328864f0716183cb30c5250ec14bf601f92fc829f13640a7565f88664a1ab2ec0472779596e21983f30b160f929bdc43326f50c7e101802d2bb1043e087831eacb3028c08b56578892021ab2ac48525b94ece9d98628a8cf519c421565387e64b6ab28c04b290d593e23e84a2ac9b19bc456564b87ea59262159188ac6f013498d55e9889a57a2b00c04d262e5804ae84655832a5612327c6550836193a0b6d63702da513ab23c0a302210526092814924714ef622093bcac8b1d8c486837f06c547a62e991e88e071adc38186170e45590e0f186370dd959061a1861d0e4505fe213841d00fa05fc134563f856a0762b1ec247217558ee3c59074a97b0bbc2eb86b50f1652f2317c6c70c5d58e635785d70dad58de35a82a8ac6b0bf4b19c6cf23e158c63d38309127558be06b80fcac5b091c80a562b826a5872b14c21f03a9589e36186f4ac4b0684149562387121d8ab10c01f001a4e9c8e481d6a69710fc9a5931eac3f15c424283daac3b1cd427e5261801a0074930541780560114a0b805cac3715c481056178d92585ab0cc37d07851c36177870d040d585e18186faac2b0c0c36491f0a77f11149df56138fd2204412a5611849a0a42b07c425082a156427c560d8d421d7ab05c73d0c5558261e8958291df23c44778028ac0f039491356058f3224ea3e4c3090f421f22b01c40d012958061c3807300ea543407c81e705cd57fe3638b3a82b31d540ac852eabfb012cafdcac7265157e653a95f796ae472403c48758fce21d2afac53914fd57ce3a38b5700e11cee39d86aaabdb133422695ecabe3046c04055ef8e6a5722157c2af044a0742af6c54b0a5d558e2249562abd7057c051941a95ef152457b55d7808e575aaf4c55308dd575eaeb88acabcf171c518413f80964ca2024c049027e021aa56d4ad00b5579607a8078abc704e407481a6abc31d0c53c529180164a429f4c02d27d1577e22183eea64f110c99383eeabbb158c2dc55db8dd229d2aecc43f008a1184aebd47d00b95756230947d23f1) (ReplayFast.packedGroup 6 0x504a9d0c00f27415bae10e96e98566074a9d5c04327564a42b73ccff022a02a49e24a9195222a4c2e58a94adcb091480a546380a6518ab6bc1cd002e045ab62c2b50262580ab60c3ff11c9580e1d88366abd71044211862aab770154980556184b60262a55c58d04420afc0e9829f2955119621e866708c95306a60901caa63096c0aa8092aa070ec41de9084a983091484154aba6f252ac12b825b182e08ae1db822b052552ae8e28099051a014c0aa9170a94b03d4956468b84be2904a77860708ae194c345828f0d460ef43b04d33886a1cf46995475809a00dca32c3fb00e94eee21a93baa89310d4312842309ed4dde20696c4a61f110ca7d52fb88724be60239474a59b1eecab752c7887648e62658822a4470ad496681d301d255828f4c7d50e0e1f44422844125a617241f7519b808e4ca268fc455009a5192084c4cb027a0422684c04d006e466a682c29f05420d9267fc2a505420452674c0dd01ae5482661c03d03a607640fc80232a420324074848500c24c3cad64c7b812a056c9804c5588aa058404a410b890a14d446b41058216041462a4c198252052c8f2801701292e0e1118070820b30640828b7988a24962082cb7918320414b61857119d240845c18c7b0236324a5c1c23d0e7a10bc14b812f09a65a4427e855719861634b358d091a3e19ec37482b5170531fe051812b18fd32660518c7f807a0ad40644c1996f233fc63f8c190ae200cc21a873d026a236c6828c989ba3013492d4d058876341264cc73d086a0f6441e885d1ba2117a63fcb79183233fc39e84350ae204140198c7f244600cc04081190ae208f439e843507b220f442e8c991ba314d4699c4fd0846582a64cd5bb23d131fe64c8d331ba231fa699cc99006604bcb48848507b621cc41e8d3310ba55ba8f4ccc30b1a34226e1c1612d2d33be29f9530983f0f5c60ec8c508cd3066b618b79820a33a411f8cee96ef01f4b4b812d2bd52dd637484c6949b50bc27f4105820a5b5a522d5030101290622a8157013120262d593268b77004c01381d0852b115404d41c7881a106c3164105838e0414146828f060a0a54206841b26f218ac15e85bb06f221ea2ddc299052e28ea14ac295013247141be80e100aa30641734105838e293414a868b020a095c12d85bb2386324c4048293077a0edc5228a410dc21d8c52ac455182d291643d8a44949f1b4c8f84a418532295468c48099012041414a868b0b76470c12d8257038e2902522cc1d0639290614c829707aa346452781cb1476290c520831d0c6a1c545224a4f85320a5c11b8c1b05fe0c7451d45bb84b6095c0e38a4d052a1a2c08288090066189c9bc8c93149e0a4c1db8c170d3616ea527c62726f20a54345825704b621ec5ba821d03f20a542dd8a4f0d3624f25bac299052e08dc17f830d16ee2de45ba92390ba2352a60ec6990e2e24f4173862b00a6580a60dc6910d3e168a60bc93d26ed293e14a8c17012929360e38a4d0ae240840908cee949b071c14a868b25f605cc082862718361144217967d0c5218242dd828d051e026410e837d0f520f0a2ddc29904ae096c2dd887b14a2293452785c51a11306e31381c7052a1a2c97d8173020a10d439886290836306c146828f01320874b0c4c1b8532096c68c8cff10f6370c528468b84be115c30392f92636194c146828f013203841c5830522fd071e14a92c7020a00ccb618571038e306c3454c1780a6305c1734c1b853a0a6c1e58451012a010ca2441c7ad8615c414a92c7020a01f4404803318360a3414781f9060a0e8460b81c7046e015423b96c0838f0a5414b821103960b9c46c80e1038d306e082880907aa024460d8105052a4b1c8f496c2838f03740e34c1b880256e260bcc17183a307c8d08c1aa58f097c22b860725f24c6c146828f0132038418283a122fd47a62b8868b80665b02344c55f09f90b161af810d06cd0afe37194aa820b04142e18271057e0b14344868b0532184c97d81b70b1a0884313828d04b621ec5288a25149a53048f44105852a10d439e960b0c4e106c211860b0c1215c42c494a50086025409c810518324b1c27f56e38be20a4ab70c25f08ae181ca92931b0ca60a3404c80e1071645c2b6cc2fd2c314bee91c8cee820b0a7414c8033023204bc04087d10fda041463d52858aee5aaa6e8c11b204136f63db87c49b4f10d439e813511b520a641488589b2f111c97d4c0d8b5619843a18c0c9b231b2c2d14d89875a0a4a6bcc45119f30fe4adc4a5781e24ab2404c8092dad294e0909020901333e421a8299009a58dc404845108ee4c5c92b8d4908e6095c12d95591a3216fc6848a5310f629565288a570c6a293a529c62b0c4e182c8e0831d14a629442e58a4e901358dc67c84350066202452a843708361154314862b0ae21ca4398875d1b1235e46d38d971b2219846d0c743154135e60198dc32dbe35e26c4cda11b7a36246e886792dc1295667c88092c6e013414c8297012a47141c38d1914aa1cc48f3887b14ae28ec528889b14a6370c3b88da69b87198c3338dc294ab10d4942862a901310d402c8271057e0b1414c82970b8648b411696d9051a0a4c305825b063a289451d8a51041a5854b1a880914a629544559638adbf00ccb6f56e19b425b7e3dd88acadbb035c980528588464a1267cc73d086a042c019862b0c4e)))) (q (q (ReplayFast.packedGroup 6 0x11402e81f90516093404484492141069e716857300660f6442187cf10724614022805b27c60174074811903f2069cba8d75105150216022941723f204643e281a9230a0212bd2c3d52f4a428abd4c6ef2bde0f54bd28eccaf4f035c0d457a588025e62bd1c3d5080157beaf786ef006610fcad983bd246238c2af7c6ef006657bc2ad86ef077a00cc1248ed11d8e56cc39a843b0f621d4476755ef84925e8c9f083d72bde3bb2bd1d52d1da91bbe97986eeaf430fe4bcc579f848e404abcec55b03595e5e42392b08ddf5e5c377979b848e384abccc55d08e95e5e110948ca9f353e4230579587f211d2bc9c55b25e1552e3f08849256154ee09c81a8a687158c36585fc9d6f091c75947158b221b3c0e946ef848e3adc1de86ef0e2a4054918c04500661bcc126828b03f2576402e861926851c5612483bd04420a2c12686f320f61cd4b6246f3808a00cc21f94e1246e186491846ef8492091ca9d8eb30ab60ef4377926904423b1c62c8c57051604d439a954b24f2096412e87b10e2a0c8cae686f2aa77092475b953a9053599c21e865d105154ee0198ecd1daa599c42d883b07ae1214a9d8ec68ea709743a9864e8ac717f42fd85630b495d4609c824d1575263e09c81a684a703341ba8253131d3ade1de855d085a495c21b84191d6e5d44bc8c7d310764c4aba8c0450f8e1f7c8fc92372c2307e4b084eb78aba11d41de824704920a4c11085f32ea23ada042c13901095e3e0f88804af1b105c2078472aedb10b42ab9514adfb046c09e96fcaed31b6436d863eae67134c09784fcadeb0ad4b7a446d885a155c23656fb825a5beaa0cc42d0a9650620b1c1632e6641c245bc8b7263d5cee339922eae675da4bb6816300665cecbc6845f08c218641ec8839108621143e7973320d15e36b9b9068aedb058cbb6976eaf1321f4798576d82c60f54bb697291c4954b632e843d2a595db6bb4816300665db42a2973b08be235c42d84850fa6020408d96d118fe3cf2bb6c1631f595da60b1906a88fb5c3c251869508fa5c6cae2813123e1058e0b1972184864292a15c1372e35509e29d9714a797103420c8455260e5e3c27f5245895650aa87fc4130ca5058e121976502c6491411f8243284e19fc335916b279643faaf7c4852a75509e922803307aa509cbb4885b10ba20ec38383d925ba15c424297291c66488c8405427a79a38ccb9084612e6e426a922c243248a19fc11f90bb21024f2e15a95eea72f101453952458c6249140268b832ed9491671993972135076e0268b832795058e12197651f765e2401981db10b655ecab792450cfe058c421924f0102046408d90ad10e63d2a0b1d0b91a2e42b468981632175076e01987d31076020496e811b090a5e320b1c03d00660f642b8883702c605940ed81d50032509abc4c2432f115e3e39a855eaf1b08fcbc7578b823e046c7e95539826e54e2bc4d7652f161f4c42d97890cfa42cabc5c23f00660204bc5978caf1f3d2c63f9080af1b426c21c8fbb1e9642042a28c7f090a235abc5c11b1f755e2692288ad1fd55e1e2b980330cb22222bc2c1292c8d5cd60509734af070de41a9887aaf0304cc27d465f8cbe19c48a7559982365664bbb577f87a606c4014577d99aa335c117577b83e616fabbcc4d3022d5dde08d940eaec710f4bb15775806656ca9cbd6df115a574c0df9396aee704d427d4605847a4132301c6030c095dc617e82e6aedf091c806576d9a26345c9e5576b8ae65aaabb4d57b08c210ec8af5767adbe15c40ea5765847a406a91cc44724715d8e3008640aec30acc062575fa9064ef2baec3d52eb701341fd925aaeb31b94370852ca5cb08bc8c18078905320a49725757861217dabaac79d23cd5d4e42e9532aea31cd43da4b83807203ec5c1574f86f60f02b94c039009a03d4b94574d86f6099aba5c3911fed5d2609c9696ae8f11f48b980c0ae8b1fbca07574380465482ba0c60108862092b9fca6315425ba61bf8762a84f5ba4a13573d8e862f62b9dc43920d15ce638b8320a9671514017843929654e5e0238439005e216c42c885d25f620ec42287072b5a0f641f7939700b95cde42d883b2b5a21743838859108a10e4a7d84af2a815cd6051816aae675504b98c4b329f55cbe01792d0ae5b4b44809456f836215baa39c4cd28e55cae2a684f6ae2338bc4398deca72b032401181d88b6715849ca85b2a86303e4b885427a8620734b7c9426a89b0b74a26572980e64d441fd5727853e0a8c0eb5725854a0a7c06357238cd623f2b90c43d0872450ab8fc6632cfd5c761ea83fb14e55c6e01b80f10142030a158c0f90562556ab8cc2db02d55c5e111821305cd5c1e24b86aaae0304ac08a5297ae024a5cb835715893e5bdab89c0d705cd5c461599520ae1f03c405080e6ae1b04dc27c570b8cde197487557098cd619f48b2570794ae05aab82c38104cd5c0601c804d02c65c0294bc039009a4a5c96752998072088c94c5703856a556ab80d29705cd49f608e927c814f035c05391e4adff098c0b281ccadfb0e542a08188aa27544c42c41db842a076ab7dc4d309fd5be62db81f6adef04f42658516adeb028c0959520acb31364b2c544ba89610a2b79c12103112dde2698b76a847134ca1156f187260622b77c07d009a00e44df56ed809a1002a09c25b01320df414741cf839e) (q (ReplayFast.packedGroup 6 0x1c344148809217920a61248bc9010a095c12d960d1c6a42f468e8d1b21060ef4a539327214e11444145327a16a46f441e885d0cde22b484e4809877a0a3a386c70d17920924a81828e8e1b18041248247179202141388033049a095c12d97e10e1a202499385730cb20f6442088932ec6110cb46576388a233f483c8cfb10514c9e228907f1a16343c414d597182d202630090191c26404c32c88088e1b00cc1ea83ff0e1a15cc32c83d91082224c4148e2b1c5a16acbb14829806615cc1ec883d10ba20e4422966723364252386c6010492091c0b9907f1c6242dc8519099076a197441495d3264e29642d883710e195f86042825b04ae09241238bc92a065f842288293045608846628cc9182d5f865e482492a06529c1239013202a384c21c80470cba365cbebc1f92ba95f46a77809704be092414783b1076e33cc6788c16979302145bc8bc8af0f04d41b3571d8ece5f5c336914e97935c7404282471792025c68190151a0251da5e4d71d049241ec1d88bc9052607e485190a72f0e4252b94d0132f0e406297dd2fb11595c765e486732e395836123901cabc3196c6d04d97afa20a4a5e4c085179208845bc8d9704be0a326cbc08517920f54b9480851792088412480331b2e429c8418d1b1a3a19cc2a183b1183e0a24242825704b64a8cb814d979792196c300822104921d9c04280332c1a2194af083d9108220f4449885d2fc2365c1268289076241ecbf2c53d08b9578611080850ece58341ea83fd0ae24a44a9887632bc25f8684b8e2f2fc64282b06c54f2c192f2604297e116f22f22bf0c25f2fa20a3a5e4c08517925e1611694a49793091c5e490551c46413cb9dd7372e752f261ea808507fa092412387671792153cbc28e172fce387abc2c2472fca1d0cbf0814b2f0a0e1453c57e1afca0f2cbf097e32cba3cdc42384cb2e815f9682897e320912f261ea808507fa092412387672c1a5f9470f8e1d1c2e14f43a181352c8a2f22bf3c1352c8a5782bf2c249048e1d9c1e5813310fa5f84bf1907b20a259143a1853917915f8eb9b9666afc341248238f350996544ab06d4a11302055c26684551482014c923852f04b65832beec44910455f5e32c865b22a15e8e3a187631541094e12980809abb0ec42ac81a9085a0d8cb9983830ab210b4bd181a911b605c2530c21f25224f020d3c71d2fa902165308085006609240d397d72aa215cc1ec883d10ba5f7c83d97b91ab94bae97793229abb5f74be783b7074e00cc2b983d9107a2174bef907b1082223441c803d07964bacbf08d5b1aba394407a821f267d5f86be9871d2fc14bae019857307b220f442e97df20f620ec84180450896156497557dd806615cc1ec883d10ba5f7c83d88430f9e20e4420888d07965f3c8c297512fba5f84ae18e50afc31804225882309925f52beec71d2fa615649788e50afaf069c5308033076204c415a97d70ae60f6441c8843107a46143e7885d2fba5f7cbdc97512fb638b2befc66f2a5d5f762b982b50262580c38e803307b2210444697d310861f3c41c918507625d4471a97db807a03d410f887726455f5e09883b1034e298404280332fae0f6441c8843230a1f3cae197511c615f66339952eafaf0ec409882b506ba0a84b01803d0ae2074c0ec82111a1e008ca9080c9254613ac1c181a8834f09240d38ec6afab156421684fc834f00cc0428a611da215cc1ec8841111a069c09882b52c061c74be98ed51dae19b430f84072eea5ee476657d38c02196430f57d187624b5abe7c11927c55d46022932523f203a40fc9751034552b602294ac94c3069c0428a60af9b1b843274a618c260f541e482470492298481a90850ae619b45494a61af9a0ec4123861307aa0f245378a612f9e0a4c3a38a950f16407abe7c61307aa0f2454957cd848e15cc80c5513aa26599abe5c5710f765ceabe2c6732a5e216442e91850e0e5402be0c2b52f815ede0118011019151be3e387df2a01464642d8e4b90760f642b896be985719cc71b4c29ad2e3e12042c1a72f6e091c8c8807b1c9651bc1d8828f05260ec42ac8135010a5e8c0d48c2b18520e1c8b8546f8492091c019946f1c2d40ce81892b1206551be022855924b204ccbd58437090a51bc9754e4b80f6092411096b905260a3484283a7049a15642169259086e1064226844f0ec6392c91b97b3af221f7a725ce4b2f6639428c8c2472f6e069cbe29191045a0924b5c908520f620b424297bd806e5ef2be4c29f05420d72be3c43f2a5e522c04557c5844209240d397c52d724212be2c2492f8a5eda96fc7d3107602041eb8119090a4b7abe2c2212d720a3483d9079049a19cc5e357c38d2e1be42b157c1ae86572abdfc4cd15855ef609992deaf6f5edc75b57bb8aa611d2bdcc44f24b15ede11096b92f6b092476357b38a721d0c32d8bf8af634bbcae157af9dd2597477557ad890a5eae2ac925902664c1a8c8d015048e384c1248033232207e4aec86732a0648c2bd4d6bf1c4d46468c886f2af4f5afc76357a5907a217423257938dbe1b843d955ef81ea087c377c3fb00f1069e1de9793034d0216149828f03f209340424253889601143e887d5230a1c1c043808904a6016a0d3c6ef2bde069abd1d7a7035957bebd19798834f1bbcaf797a92f4a15cc01983d910861f3c41c9185077a069c2aa8e2d0066) (ReplayFast.packedGroup 6 0x3c412e8804aec700cc04090210fa6186442d952ea623091c918931102363acc80a90131e5e52e621f96970272516c2a294b8a623091c019808120421f4c30c885b262254bcb1653119d7a22b475d4407880e1bcc6cbc2491c4d22e667480fc880f101c45c97630066365c2b983d910821ef437983d526215fc6347859ca62311442e18613026e495cbf581f91c6e19b498857ef807a0a4ca09958507860acc0e8959500465fb627680c0ae770f641eb8571090a492a45cc2490de6389cb9d8d970b865d8c37980850c260f5409b97eb042208749f1811b1bda30bc61696f528465a5c0538315117205babd1d18d0c6e1402925c03d056a04dc9ca4d978de65cec71886f32ec609247138d97185a30bc08c811b1bda31fca11924b2f45365ebb182210de6365c810573b8de65ceabf4c0a90d555f9e8b8828caee308dc14657638de65e6a75bc4512c5d1bce20386f31d6e11442e183d52c5d4a361238f969d6f46f442187cf0b86184c1ea93e30232092475b97632b264a347635763a37a210c3e782491d6e021474e8faf237a210c3e7804523f207e49f181190b86184c1ea97eaa51b5fac0fc928c9d6f091c0428f972b263adab17c42d27df1004238527b92761be436384fea44700f4b93801900a649ea5bbd69728464fbcb7d4873853e5dc2379c407010a184c01983d507961bcc4398b772aa658bcbb18081204248943ea8571090a1c1c91157638232046c7a496f52d2e056c29897eaac5f184c203887316ee554c37980851da258bcbf381f9282d58be08c811b2e5a3d2410e96f52c5e5a5a5bbc40710e61bcc124808504425d8c228941305262ddc81085710c32074c50382fd06ae495c1e14b778232046c110828d04ae1144bf48cf119e63cfcb4b92cf085a0acc2dd8b76afd308841498451056a572c01180192a42474404a576384421bcc12497632fcf40842b8803301021f5438382492b265e9abe2c57107b2210c3e796d4af47134c11081d3274204541a78292aec7046c08c822100663264b968f3f2d2e134ca118139070624dc83e84491bb15cb601996bf056a572c2b8802307b2548442180e92e231f3c9924c998442316462b8ec71d0a5e9ca11924b193121ce20386f3048e00ccb88887301021f54383972c90e7046408d8f2f10e6405ca0e9012ae231bcc12380331d660114b8892a7a54e0202b88d711088a404ab88c11b1e5e5a5c09c80331bb303b4a5646f38492021491886f31f7211441109413051a0a4c12f8257192e32547d78fbd2b2e0ecc1738fbf28c6196cbd18fb68de702147dc92310492021411080331d3a3ebcb5f82b52b9615c401183d92042210c08c87cf2a4203a49924407880e38b4b8891bd10861f3c20386f30c260f549f18119049241ec6ec811b2c5a5fac0fc806101d25bd47a25711880e1bcc85144078de6101c04280331c6215cc9f0883d10ba5f7c70292cd27c6046408d97111bb5101e379861300660f5412497c52ec65f9c20397e90ae619bc8de93e3259a210c41e811902361f3c42e8467030201840fc97eb20fa21cc79f57eb807a0ad4b5f95cb004606c48ec80c8afd35d8ca599098afcf00cca585763810a3ee42b9866f2dbe3ecaad9c11b1e91101e0198ec71da215cc33791bd2b664f8c420883d080e0464446885d0c3e5d8c15a871d1dae5f8e1d98366af8b1bccbe29231048e00cc80c857327c64b3408c811b202e21cc79757c5848e00ccbe257e1af0a54babe2d0191d6610fcad9524b891e125c2c083190d551bce3798e2d0de6492c110962ca4971bccb16824920f600cc84a8047007a572c15a96bf004615c41ec9021108604643e7924b0181583642287d09c9703b42a3811b1857061c8ff8080905304bc8f246f38de6392cbe2825f2f360884715960d185620a2be2c2471c260884be257d18cba5b7abe2c2471c2638ac71a865d10515836124960d05155cee0428e04adf3074c14583b3274d577e02a96f8a323097c7de4e4b8de600cc12495df04425cec72594b320f20a2c1d9909f23225d8a725c24904be392ca59909c9c9700ccb3397e310b6392c83c573b8442092404297c51f5e3ecc14583b32e763efabe5d73711595f16042825f1f665f8c7de57a9a59a42baaefd23129665e7a993c3b3051548c612380851f2d3236b4b8f2e8de7323437993272c5932363798c8d048e4c9c7094c8d8de64c9c12495df048e323491883b3201d323612385c3010a00cc64697852fb2407abc2c43f10b6216442e87d3230a1c1c98f92a902ea4c92646c43f191a323cbe28faaabbf1bccaef568d87660a3aaefceb7264f088414646f38de638b4766824d0066092483d962d1bb242549fb84451e8a241c07496f49bb302147da46f3849a1bcc6ec968d185653840258e2a9bb3091c6ec8de104424c9c33995df1bd14c9e1238dd91053365cb6f46f3905209343798249264e3adabb1c67324755a361238e130492529cb06c3b31c4d577e12494a70766377a993d4a707663b1a414c829049a4c9a6cbc5711b2d4c9e11086f31dae092401997cb2f4d20a6bcd824d1051365e12497a897931d0495087750ef62a2a414c6f31d6d1c3610f803928c9021641480850e1a0f545e4918f16f20fea5e4c829010a1c34b1b82471b2e58340fc972890530214bc2870d810a1c3422b97d090132114aef470d9792))) (q (ReplayFast.packedGroup 6 0x604a564c9f880e3b4c045c08b18b32934810408b8236315c62c8e852d861cf421a960b0b1250bcb4840098116002483f4c9b87b215c401e938d03aa06bc65b4009811641ec2038033001206dc1108cb11d423f4c7048c9b193e10fca37828d03fe1f4c12683d7010254f4242811901d24e3a658c221196204cc2c68cb303a532ee3e887d5230a1c1ca9d4cb7a5460e9c1494cb3a9364e9ca5485fc9963101c8404009811600247d741ff9072210c8c287cf2a750026045907b1d8e0024713843f006607fc1ec8839108620f48c287cf10ba48dca91824d03f20a2ca88950283ff041421f803303fe046404094170fa606fc667946e83ff15c4082843f006610d4a4d91ad210a530433384652bb2216442e81bf230a1c1c6679500801310fc203803304e240dc6ab8e4f1aa6011400483d92a8e20e4421883d230a1f3c42e9237010e548c12681df06ea03340fc81ff0fd20a2c408950308ca0952004c43f006606ec0df8009282d022e019808b036e0ad465b8cbb1d563fc47078cb3196210fca3787d3107602041ec81190ae2330a65dc2b5080e04c4b62873d19755166019972d03f2548a65dc1b7006639ec6dc8dbb229a3c5c661843f0ae25164a374cb7856a06dc20380330442074c2b8858d07b220e442191850f9e578cba88cbb1c223fcc65b976b887e5402ba8c2212d71578e11084072d723ab2045c03301165e9c768976b07b2408441c8843230a1f3caf18ff119ba383aaf1c8430f9e20e48c2811900660ec4af197511cd95e9e04587f2abc720f442e81312bc5263e992843f2aca021c0748535131d5dae3f98a4d8ae25b0a3f9c407216511ee39e84350c59022e23d8a4d0fe6022c01983d9107a217481081191f6a578eab285351a6554eea919469246d022e1d8828f049a00cc09883d910861f3c41c91852ea220f442e8e2d087e559404585352a751fce01983d910861f3c41c9185080e1fcc7088ff319bb0114a91843f28d202223f9c03307b2210c3e78839230a101c09883b12ea21fcc7374a4dac22293474e47f3876204c441e885d10861f3c41c9185080e00ccab285351c664c94af187f29577414c21f8cdc949b316409883b12f925b0cb05873d086a16242118a4c88f715c4bd3976b2d86101c019847b087e02043e98abb19b95daebd385712d865dac0df81bb080e00cc8528e33087e0022bd3c5712d86584266eccdd19b251bc710447ba0a639bc04fc1bf282d00261e58045013e01743e3883b001211ec1eb576b880e406ab08c4071da536f60198cc704a52aee0df94171c651fce0228abb2c220172091c8592a2103468c29236813f011402e87c7001255546de80d10246027c3f9550b8896132c0a2950a9b7b0114aaa805d020236f2995d09927ee3266a2d81392d2e3d22203d0352f4e3264203861300660924bb596372ba20934aa990830ae6180432c907907b2110c2d5932b10815dae64c808504923ebcbb58ec720f200cc2b983d91072461412493e302364d0c79f576b99325e9caa85407ad5e3b429f0c03700ea501c03c5035af4e3264203803307aa091c124907b27c258dcb6d90352ed640e29f0c2492f4e326401997f9118a4f82bfcc2490c26554cbef8ec6a7c34f8483f57f7adba0a34149837b239e5612bfad3a70df21b140eb57f385ce5f6414897f186fe194abe8c4ab2ad15e9e20397d1007208b464c82492dba5e9c83d83f92d965b4c146829326224a641bd92e6af4f09242038c992fe6216cb3397a72c6e420abd3d7f12fe6216c3ef82492fa2101c1168c992f4e408476390792aca05e4a2d57f3afe2101cbe88039045a5b741248c9900661f4c41d808107b20f5c08c811b0ae21214b7581d527425c6c0d78cf31e7e0b9c2699446af4f09242b886192a5e5e9a9c6c3d907ae15c4242938cafe3092464c80851f5d5f6612c97d8afa3326496b57cf826e4f2a68fcd1f08aa0b44166943aaec71f4cb58572982564c82988c6e30dbe17ea918c3b305253266203861307aa3264918918f262211441fc8039043e5b74b5f95cb284a159cbf85311a462101c9888c98adbb0a7c15181d0a623087cb1b96bf2b9615c415193111a063474be88cfcab6f0ecca535311a85a087c15a8a5701f2571c173825b051948c62038c99048e332466292312ba2114412d93112c6e40746628cc928765ca40fc8a56a623114498b804d07f208b41498079075a5b72918c247080e3264b1b901d010a3e5c6628cc9009a00cc80a865d2b6e216c3e9883b01020f5c08c811b090a3cbc15893cb18f53266203861307aa32642e19231043e4c42918cc99006615cc1ec8839230a091c9188eb327c6046c797901326875a5c09c945aa6235f3cbf54c999932091c20380850c2600cc1ea93112686087cae596bf0ace5b2c8ec90991da231fc9fb8f48a687101c1238c9907aa406430983f9045a0a4c1d683b3268629cc30d8a76a68724ec9a153119f2e087cae596cb1f7132662039311043e184c1ea96bf0ae25d8c8108c9902325faa64cc407043e572c01996bf0ae20f6441e885d0546008c15a95c700720c94810811902360304a7f8c9901e25abc6818f4505ce0c54a1157d984ba0b9abb1c033080e4c4410f96bf0ae20f6441e885d2b96007c00c8023056a16ec01c80851d3a3ed464b97632a5e5f6408c865d1f7e0304a7f8fbd264e) (q (ReplayFast.packedGroup 6 0x5ac4852409f880e027c11690a51f7610fc6a9409f845a00dc7568c6f18e232c2045c009013e0484045409fac22101c019902101021f443ea91850e0e42947198d111a2a10fcad5408b8012101c08c8ed31c66091420380332a4e42947dd8d111a26345c68a8221087e59ec64d4009811641fc0048c590116029c0b9809f045a0fe4146829300f256e423a837b2b0a1ea49bb409f98b20414004842f0116029c01983cb04e2327476392252042020424285710fa246b43138845013e00f411093a12dba1c5415f88c5093655a483c409fa982389c04f8dbc993b00cc08c811b1aae32726fdc731127635762e085f69aaf046c08c8e27008a10bc01997c526f2531c314842708423cfc05194232ce25a5a64ecddf1d12508cb4b84d3070624dc775941d1dd1316604580a70012101c6ac8eef1aaa43ec62c8d571c9d31660198045254e046408d8f6928465a5c2698139070624dc07690f902171124a56408b814e042c004808b18b20f5464e80331da202043e891852655327662c8037023232dc10f82b52dba572cacb828d0526571c01183a12a4209bc8d780f10c0e5494bf94c59806e08b41fc96d3051a0a4cadc8051074246ba085c08b0012101c1ea810b21651fce08c961a821708b41fc96cb05264c44ae583a1075a0eccbe193e08117029c04587f3193a316401983d50232046c65b82b51aba210c3e79459021637ea6aeca4d07b132de39e96c32c1657ac30493f30b453276768808b8012029c3f9842f0116327462c811919435b0c39e960b0b123414af584ff091e30bc9e24c9d996e029a3f9c4071c66101c00480a72c2210b40228033026e32743f9811b254d327602280332d2e134c09c80ed254a52b43e384490fa620ec856854b26251fce02292a50f8e1f1441d918507ae4ff42428f8b0293152c95940a78012029c0a487f31fa2328464e8d57845a0fe4146829306f64f823f9c07b20fd05260538faf001200cc3f9834d029207fc7134149af5a4dac0a44d4b90764e323f9c4071dde393c0ffc0332f564964242843703fe0f5a0a4d7af1bbd029e00480a70292355c10b8d4b026203d41d881a3035a1fcc217828f070e46bc1378607235a202c8fd91810c99355eb5c8d4b82923ee2647c1ed2b95052601b822d00f60fe4b69829326220e841d68c9525cd029e00480a7029204640988e0f1d56505c81081f90ae206fcb5f8fa48293002464780a71a963ee41d8828f2f92079c6ab82b52d8a08741ae872b070209bc19191af0c0e54940a497d89aaf0ec414781e7046e0c2c2ac81ac9a975ae47dc4c8f80121fcc053c0a71a9610bc6ab8119026235741108c8e9abb10bc62f96b9191f408408282710ae246b464781bf282e3812647c0331c06323c1298fa89aaf352c21796c30e7a582c2be85891a0a3574af59377084e108427f848f192e4eea6a5c0a7080e352c08c81311c22505c81081f90ae206fcb5f8fa69a97101c6a582191f760ec42ac9259051e06a41c391ae814f029c0988e9c918b531ca6740a7880e3b4c39e8d5d1d39002605380091aae41fc3f990a300664d5c4624e858ae24b326abc4070066355c83d90f526ae00cc1e584351d0a3cfc08d92252042020424285710fa6531c42d956709f13a1621a84d32d2e508c1c1938f0ae20f6441e885d2aca14d42a48e8509f94e3e43d8626a6af04646dd50f5806643d47b4811b1b7543d621f96970272151422f8859230a516c87a4d579aae04dc46292dfad861cf421a960b0afa162468295eb26ee109c21084ff091e340c9dd4dbbaec60202462c033118936e61aa80c89aaf101c85284070066355c9fb909a9aaf5abc2038859230a3d2c6a7d6970272516c84d4009814e00246a7907f1aae428a377c0f50ddd355e7dc813101ea0ec40d181ad027214d4ab28859230a516c84c4d4f845a353c83d843f1f5e354e01b803301ea0a34038824d0086022496f87de9a9f08b46a796b91f69353e6a78c591a9e00cc08c88c5ad8634cc2b8853507b22314ab24d4f845a352eb5c8c9f880e3eea053c0a71da2327c7634c5f8b1a5afa053c009014e3b4260ecc1d07b1029e01b822d014e3a8462f8c5d196303d403892ef0525029e11696b91d3900260198009014e32c483d8e4d1dda352c6a7843f1576408404094170fa606fca374cb1814e00246a990a31962316455d8e30996310fc20380331cf636e46dd8cb1157606dc9ab4d53814e3b42085d6f52d2e1cf48e882c4814f00240b9840707aa029c83d810b036e08849c78d530b1a5674a53828d2dd60dec1e187a707fa17f26a9c43f0066355c7278d5315764d5e9ab946ea71f08840b98eef0b1a5674a53828d2dd6333e1bd87310785042e00480a720f600cc763810b199e408404085710fa6189c42d95650a923a163989084999f389c55dc43f00665e140c0845e821741ec2038abb1c9d029e203803302160884adb96bf0ae216341ec883d10ba029c81081192e5a39bc74085492ac9029e01982212d7e15c41ec8843249e163401e82b503a2007c00c80230b76101c6f38c71263e046408d959705260a340608e950742029c402410b880e327c08590a51c5a32de0228cb380665f14b61410b887e32c462c81190e7a10d469995eb021613fa658c4071c662aee21f840700665e14ab281ff07b2060404094170fa606fc55d418182f2) (ReplayFast.packedGroup 6 0x87410882e6814f029c66d803d0012170c20388b9043e24dc81085712c4a4a440e981b1035e01c42de80b513ee17245024937807a087cb6e83d502324d7cbc58cc31ab23da4a11969707060c74348869f0b3a5bacb129291035e0b9c07893229173029cb0888b9080e38cc01980810faa1c1c2038045254a3eea45cc0090b86584466d80a71172101c49b8abb9c2204847274937880e029cbc5811919b6584400480331576352449b8cc382423eea49bc0451fa63da4a1184d32d2e0e0c49b90f902de56f49fe80d703f2330a6a4d07b02423fca55dc045006610fc55d8f2b2d2e04e4aaa94ad010e07e40748cc39a961f7a530c3d907ae15c4242939491730ad4203803307aa04dcb9d97eb108607e410e924f0f9e548c0408e11023637f4b4b88b92de9029e66d803d0012170c1ea8cc3043e2984bed96dd0576167434d80a699870024b088cc319b5337e9d0926e9987330c20383d50b8634348524cc38266116c2e183d5080a27ec2e183d508b610142038e33026610fc66f840700660114661857107b220e441e898f230a21741de80872a2204e48429697023e3e4a661c1330b86330cb0b8a7514de17442ea95d899bf170c1ea813126be5fac1088cdf02620ec415a835d2f92101c019973b10861f3ca2c8c491cde15640d495cf07064a8a66fc3d50b8604c49af96c50e6a10fc1d88131080e00cc66f857107b220f44c7885d2a223a0266fc2b51986492c74084851059336e66d840719be40da66dc4070012584466d8d492d9e15dc41c90211e7242948c2936b0236353c7be94571b7a3e2a9b5c8451fd64ac46de8ffa9e735b3c41e885d080e55942a28fba9a93101cb088cdb00660f2c7d38d49010248943e887d3090a216c79c9053209a515c6de905a9e73559429a85492a7241826a4c40719b63e9cb08811b1e72134cb4b81391a92414c216904d28ae516c82d87df1aab152cbc84d49ad2e04e47d385452aca21648c2945b20992aee01997e1157640842e9941699b75844004936b19b5337e122908099b74e3c20381332706336c1228d591aaa352266dccdf19b635229c1d38f01ea00dc2e1840700660f549c682451ab235549c1538d81ea00dc2e183d519be336c9c1c6ef27064e340d6538f880e40dcad482451c9d40de2039527206d4daeb088009080e00cc9b580f52b9e04c42ac80f5006e170c1ea86ef271b14d42e183d50792153c2ad91c9271a20f442e956520a645542bb86e915294e361eb96cf090a418406186e9123627bc2578a84a6d7584400484071c66101cad4901aa6bf087cbf55357848a41fa995d0fd0cce4212975c3d90ae2189a959d6e520f546de7d782451f2d43ee3988dfaa1eb10e422f4fa5800a4ef2777c7310ab65122775ce271dd309147094ead851635761678d5c9bf710d431395eb0fe613f24c7c0451072210c41e91850f9e21744c748878c4e18a48d68293051a1824b18917b0bed205e443881704a936f6226854b2f7d3576166826e9aaf10d49f984ff0e524fb26a9d45d014a23126a4c0f50266156412981ac9a2b0b8c1374d11845a5ae2686c559199f100423a4cc7899a04ccb4c4cb1886a508cb4b83832d860c7443d860b0c491f662a587d8993b127c64dc5390e862fa2638c439291d31be21184fe98b310f4789425381ea4bac9c141ffafa2559204fc475262210b42ab91892d124b2a045c4071c650026004808b013e31640ff821f18de094c638842f05260a341bd961b2c4a46b49af4c718012027c62c81ff18de094c0199021010215c43e98a6110b6428ca038fb884a7087c0908253088a354c7dc42539fd200f410f96dd1b06029a0ffc09f011604140048245006609c46378c71085e07fc7188d0d04a6408485a8571235907fe0908e3103fe3ee2638cc6f013e022c0048245193604846384c9b820a00cc04087d10faa46143838e3121463434bb54c71813e0024192834b023e3ee408c83d51e92508c2699321029e57341c190ab0952101443d9099093e2f02637c09f1da1316604f8009048a406204fc08b00120c9404f8d49245a09140198eb318b2048481080810ae21f4c313885b086a1cc48d6901f203a1194b724c59848a3e5c1168d53088a10fc82340a7806e32c204fc08b014e00f4110858d2b3a531c0ea96eb035e06c404f91b71bf51c56a048080813f029c110808b0b1a5bacace8009064a027c0b98c58813f002404580a718de08842c696eb26f2091404f803301021f443ea91850e0e1c547da8cdd1c091c56099871498df0884ace858d2dd64de419281190e2a3166a538ccf05191c5601e858d03aa06c40d7801f298e0afcb6e8435273e526c93d8d5c814f0024122808b013e041413880a7085e1c5409090210ae246b47098dbd20391c560538009048a022c04f8f9703fe384a053c009048a022c04f81050066029c04087d32dca384c663843f28dd029e1228325023e3cbca119697086a0e0cb36409f9d6600f4110858d2dba529c1469379057e07541bd801f035e4e7c137408b80120c94aa98009048a0c94203808b013e00dc11683f900f65b4c1468293262201e4028804f06f60c1cbfb8cdb25cd027e0048245080e00cc04f81212c2202043e887d5230a1c1c7198d111a2a5404222909a813f022c2038ed31f7607fc719408b8012101c019808b013e0484b0880810fa6))))) (q (q (q (ReplayFast.packedGroup 6 0xa3f8c0030123042467b400382120134b1b807d0006024423e8d7081230244001818fac6e4272048cd1f000658dc8578a57031e000cb1b80910fe23ea47cf8f3a8fe3024452b96370fe2549c68f8865031e0134b408003093e3d948018f2d2322132c29b804d2c6e024c09c851710e2217c12295331faa5a349c14f65893e14dcb1b94331e99024602687f12a4e063c0484a578fe2549cb1b8003214d1fc600184c1821258dc84840038212013403e800319ea11f61e7803b137d08a622187430a72127c28d4003831e130468f9097031e130423e822914ae3ecc02696811e8614fc28c800300625ddc82587f110be537252bc18f098208a40c784c10c67549c84a4519899604f408d84472b32020400387d10fa6209c963885b0a3218cc677447d831e013423e8091045111f6ae8931704ae50fa114c109210d063e68f8037009a54c4a5292f515a208a40c7847c8983295c2608d1f1f6d130668f84432496013426096812a4e295c7c493cb29ba216c42c87d3108a4ca4000808102360484a1d8f64a7971304a938a5720b3347c8504f899ff2451c82c8f890a8a00c408d958a94af1304925952d0b56140c02696812c6e125498e95dd14ae08a49e58a4f2b8a12a4a9e4a57809a295c444c8890126551e12b825b197954b6026968126ae50eea1d82292797549c0268495026e4f2cb8d9300a877549c02692ad14ae03e498093cb892a5f3a925c4c1009a549c048c091255a295c07c930118f7103424a97cf16ed130601b8109009a1304ae8931708a25b4c12b825b027250eca1f9285211a422c7d8952d1e81024610b8229006e013403e80a3259e31ec04984170832024412d8029264206d4095869f0639130601b8109009a31548e28093082e115426085c328ea08a410b924b279513060268c55238a115408484c127973ec484590891e823e7e29f95068983110c2604c55806e013412b825b197a08b456883fb1f3d13060268c55021242347d8908b211208b42a2849f255a295cab880e901f221749808851098204b4a1e8485279554f624f8a80aa771ba45fa553990b65372a96c4cb2a59540e331950327b154b624f95fb26b24f1aa93c03b07ea5802a81c8492ea5533e1239010a91f1a8439f40db81b612a2a31c55f17f151661248247205d50f683b824520212226444816a9f4b127c09e96f709960474436886f0fde21247d28106a813152c0b5528588aa518a5f6c03525092faea96857896a72d4c5f585d717d936461e9840f084218ac6c88628a80f00e4b6e445d8a92117299dc5ab0dd21984605524b80fa26fc05192cf00521a6c0da523186122b12444c04d04b6024c1be8290821322245bc8108907f18ac31386090b450c4629d950682132224ae8825b04ae4c5c2038037107e042410f96dd1a2e4a5a084c83f111210b4ae8825b08a24c5c20380331a96344c7dd8d17026e50ec52b946302b65c6c1438f4b090a11cc08d83d709d620e41b187ed0622042485651bf8da246fa5bad22709f120fe444845124ae0f5468495d104b64c5c019967d0fb214d401b9231285a087cb6e942501d2035cbf7816b2e7631fc41f848510a6343c5ba8d22a4634c5cae8825b0fb25cd4228967d1a1232dc91880d701f205ac096924aa46300dc956822927864dac27680c69a130fe46844889a46252941ea933b11114fb633c97e4a6af4d5c80c535f877a5e72918d23126be096c12b8889080e0f541fd8d171a2608b465eca57287932e665c8cbd05cd4e86019883b25d546fe8df9020a46348c40268455012a0584a31935f04b6095c44483d5086a13341fd822d255a0a4c07c91f506464e8439e813706ca02f427f53a1ab0a4e562a690faa46322241ea939507f608b4918855f273f04dc6995395a6be096c12b888907aa013401b83fb045a01c452b829301f256148fa831d0e62508c9bb816b01294e3e3989376a71b182c3af53838cc619e48054cb7826e32da9b5ca4f2c66189a048c4190122045a9afc88907aa4cec146463f912618fa99dc22d07f54c8e06b816a9113013492d8888a627198c33c9062976f2edc55f84bb17a9049e08b8113024e0c72444cd09009a58dc03e888904b64c4c11d932314e229cc2e285cb14de2d3c53a5323806e239403989bf01e2343c5684f9f81e201ca444cd09231e0f540269637238a024c22a932328ea07e41148217047622247cf933b006e54342548a6b26be417424f904ea6bf198c539533b80664a142bb97a89f3f426468790ab1a16151424f92cf28663d22444cfb9006e2224a868f9f1f463ea425493d6a64758dc684804d238a115404983d5214651d411d80372a1a12a484a90a727ae4282989cd0907aa51d2444c0330aee3ef47d9866311114b5e39e9732a4eb1484252473b8e5a1cea1a8c11702260d44149526faf3e426a8fac69923e9492e02684d3022a33fc18e86992601352e96b8d4aa1f3123c05280c294c30ad45305037968e2f545e885cf16890e0e21a84d32d2e2ddca1193f30706123c43d93c50c553f4e21a92749ed300cc12292851ca13ce63ef87e1230a20ec383885907b24cec2304a61807a2982795c5a725d906261c985470311393ea3881149ab3150c5ba4d4f827e42e26a5d52721013526025936299b710b46de854b0fa220e49894cc38cf2421249bc445295922e622594ac843b) (q (ReplayFast.packedGroup 6 0x97c22b968e88fb013423e4e7d825e30d2730c2cb05b203f26f8c4ed186932de01e81d8987f04dc1b04c3589a633fa45bc0c306020322445c43528ba1cdc313461f8b124eea0c1c383196e060c30f865d087a000c2668461111630d230fc0031be2197421e84071b8622dc7b64183996e0e0c32e80030c3e30f461f8e6119de216c0c182471c3639f498e930d0b0e49e461a4e7d8006187c6f8c4071ca5187e0018df10cba10f43008495263a10c42b88461048e216c3e98183263e187c08d871d2df603ac79a4df1880e421a45bc461023622da68fc6fb1589001e08d8006996f0e0c84a47cb8dd21e5a030c7cb00c11fb63fb8186800f1fb491c8007281d328605183192e012aee1d686f891134dd427f46f38b2641621c1c003006a381401a86f311120e0a379c6f3006a0f341c18495263a10c42b8858b0b263eec8db813724491bce01a83830de62226a6c8fb88de71bcc1c18035088601f455d8fbb026e1cf468f8d05194a222255dc6f3006a000c31891b725923eea379c03500061bcc7d843839f6a00d61c1803500062aec49f4c358cba180496d8495263a10c42b8861f04921c743f894a89577000c98e858b1c664c742c980032f351fc609b84fe870700d400187f119420e0c71484430c6240d455d8c352dbe1f6c2b881212d8639347b48e16986b198c65b8ee91c992aee7cf8e7b1c4215dcb6f4383807a000c65083ff0fe200d431892c70706599472b4383806a000c81a803315763d941c181370e7a0ad4b6193a106ce15c442d83b32d56119473e4383888639346198c350cc61f6c08c811b070637c27b2c44302423d947184abb8066110c7cf84610fb6216c08c8abb25eb20ec5304ca1800618c401a92f525923bac21a8137194143062c490c0a59310d401e822126ba163430481d5035e170496452f5a5ea4c060018e32a5eb000c96fc4071c514b5ea14956105cd1fc601a87f0a58f08ecaee85a703a900d62218f890069489630096670cba544c42d84c90306569c27f424ba76a24fa01ac0350006092c8448433276a4bf42cc9224a4971d0c31fc63f10994896851818f2029092e0019225249624fc852824b2c594a5e001893ea49741ec0909420a44b00d48444f27826e1cf4682885f88660f3c09b873d25b6125498e939b10ab106427f45b180560ad401e804725a6016c0fc80e909833c9cae5424b8442164cb5f40eba5b64c742c98402806b52cc01a924b07aa000c3799297064a00bc023844304e204dc39e93a10f8e211c8fc805b23360fbc07585b104964b7c6cd84c0806b52cc01a45af8f2e215442f4035805e011c22183cd000609c483d86f302424894a7b90210fa21f5435e88450e0e466c1f791f900b616c42d780eb006a532294bd0531b3e1302925c02f2e76210c3e7972ea3231c1cb6a518f8442163444343b987720a4282cc04108620f92825c73d27413e7e32e86631cf53e2601594b49ecb198c3ed4f2d8e6251226afc43525ad06ee0dd87b69a3f37ec684d3a10a6a525265ec4cf2d2931ee398862698ab1334b954a578b165b0a233c5490cce119a4d6c443093e59743a1884b10e21452260d089098201f43f889ad026e429439e8d051112063c85149ad9f6a41ec01ac0350242500ca7b48898e7a04dc21a96c32c1657ac9bb857d0b12108427f848f27751fc60018e2c831f00b40c7463381465c02260c407299d102e0238443290d063e10191a08317102cb2e4109800638a207cc45108e502462b28610800702440018a5681230244001818e812318cc084807d009a11f404880032c6e3ef42a280f91a3e3d34a8390ae8213000c260409180060134b1b807d012211f4a938ff51a3e000cb1b807d009a11f4a93914b0a76127ca1980f91f09024600181092c6e35c48898c7b2ba1000e0c58cfd000650b410f8091031626b468b804d0006463c0c580912d020fd4681865d0dc659fc68740918122062e0c58633800601349e0418b80fa01340c5847d0006087ca168d1f01e203e4444418b8006087c01c96dd031618cc22d8003043e0424a129475081a106c9ae908e8317062c0848d1f2115062e31981091f621974001942d01d2087c026853f19de218c3ff8c7b012604e40c5838d051118ce62a87f100fa013423e863298ab1fc4001821f02123154ae8931704ae096c6af929698ab042488047f18fe2315403e804d08fa549c82c4c7b8006087caa34c558fe2000c10f803918aa170c63d84512dba509263dd6db00053156001821f02123154ae893171a12095c12d8d6b252d31560848d631a3e44324d6d37b0b3202f40e947f1809a01f43f8847d2a4e26b47da40f9800650b407c80f100fa013423e83cf007250d24d6c53b093e50cc3f8800300fa013423e95271e8a31eca1247f18a06000c8c7942d01b61fc42e183fb2c6e170cae882570b7e000ca16931701ae11442d5821f0072013403e849f135a26fc980830f16a51fc6001821f231e04243f88d6b07f6574498b825704b64a5a3f8c0030072042402696d31fb2042429d849f000650cc7b78d63043e00e4026807d0fe24714049841702be32f405193308fe304246b18c548007000c3f88a57ac6e34723f8c00319fa295c3f880030cc616ac3718a988fe301343f896811a1e000a52bc7f114ae0134b4080030d361a3c22883f5263256e42cf4a579a06) (ReplayFast.packedGroup 6 0x50ee01c943aac7310b4a69529d889a4a729a3c04f2e1d4a0617b96388903038c9a340df81be1202655cdbb1955367611c8d9c819f111406744e989d24a02a0dc07f28354fe621a93f8a7370f3c9cd48c3af26230aad8d7272b615ac63888428ad335564b118098abf31ba4afc51c7a3fe53da1f3c03b0b26089c1f381d3017a471ab4ac4d3007e1254b4b91db032e4cb2b47c8452fa15a3601993f6a6e7012c3a884530ca6193412685a926e5554e21f9552ad13110402395658a6e5592b3fc539099626b27a8cf5100063a22a93c42b2a4d59eeb6890808c3f346c842457d8afa187ab38c02b18e159b639895eb2791599612894e0a8fb1184a3e9324acaf4c6c029825f28265f9ab1fc40702c558de352859eac37113c239518987f24622b08c98904c958063268989255d57ee8e0966b250d51562259454abd300ac6ec5375ae9252b20a6c129029930662288c18829b10b426985592d2e0534a1153478a424dd2302c2430c09003e00793469827090cbb24b979f3e304c5cb55e399e2031aae8c0f50262068a867d0cf223e449c33d90caa19f5744864866d219d574633a8671224556f69d380c0ab572b1cab455a7848641a2ad2d2470d4a16f2acbc14526b5347e9238d1ea3bb45ec0f986a705cd2e2600180a684170bac1054ac197122b02008c019002201d260acd2104cd06ae1bd83870355304e60991dd182630527cfd59723ba304c7cf55978ee21de43b58bb4982b1e1460a4c138f161dd43c08c12ab170b6435484a4a6e3091c121902287b700cc9b883daa32346443f0557189a65e42ab3c4d3025a13e2650c4dd1941355e93c8d56aacb5d7c22f5359a77a4d64afd54418076028c0968495288236e66dc9690aaa714dc22f948325614f2639893c8aa8f0e4c0c6553dabd613f2935c4cd24d554c660d8624aa5b152cb8654fd8fbe211c42d94fcaa4f0fd4af4551387ea534aa7ed7a32a5d534e22695a4a96b1b1c37d4d55899a3552a4ac54b099a1cf409b84fca90b10d4a424295809a0a52a43c1ef0ad616f2a3ac13b28b536e609b80a31b72508aa12c4952f7950860018008a6b7112424f935b2ad1501618486c527071eac37c4807834256141e2837b0519082e154880704154cae995823f047a40ba995d0bf048a408a91ccb2716461dcc5885229848a41928d9c03d2c7d036606b80d901293e7e3b48a669ddf2f245474d5ba10a19e49954d4d88a2495a6a1c4cd269e48a441b4d39879e10c4a6f4d21a38a0e1c04a45238072501403b451d8a4614742144d1b886a1cc44054d13808a595a678c6c70df133365178a2704fa288a63ec60721213176a69969298670dfc1bc871a96e30104110923886bb08e46dd824906ba33c211cc239284a33d24c7c43f246d1fce01b91b28473344c11c87f3131e0a7c5b885c31a4a002462e803318661f5441e83d7090a36ec7778dbb18fa00cc6198ccd1a3530ce6dd8c33010133363e9885b08ca348263ec6a305aa181c22b825f28f24e04b504c5d9f3e33325b8c239131e33c468987f3006636ec61980811a161f4c21a885b235a537468d498f9b760d76098835c8fe71fcc6dd8d1304720d742b8898f077a2dc42c68dbb20423e7c6198ccc96e315c40198dbb07b2408441e885d16e230ce08f947118f92dc66dd8d4d210a537433c8d5b2a5e31724c7cdbb1a2608e41ae857100660a8414f8d39236e34941ec9021107a2dc442e8d4d186653744c78d5b18bb1a2c62e4d398472509435386970b46170c6dd835d0ae20a4c2f785f105420a7c8108a7514e628fc52c8b711f3e1e2c0b64d25844216340e94cb78c0e4e0211cc239196e19f433f8d13284252549c186270e66348265bcd1304725084151829f1a4a163465b4d25854236ec14f8d390cf2350ca3a8d250e660ed41af543f8e7a5dca11cd43f1a265094a109487047252562c68d0aa90f5084a4a81f9185a00bcaeb8cfa84730b5c16585c30472521ca10949585460a7c01e81d6a90f0b5c16585c304721a9c34b82a3053e168c01e81d0a8eb08fc675543f806e50faa38c12918695146303843529bd510e24f88eca87f36ec14f82a501ea04cc060543b85460a7c2c69450a86b000c0b1435d85420a7c1d8835c945b28b454c85cf145d50b654d8a310b9a2a72516c5cb0bae28b2a12c2a51b760a7caa2542199d608f4662522594e218d453c447d80fa11f26ddcdbb244a090c689540f8eca1eb2a03c06b00ca00a2641c2a10236508c64152259b7648949c1c23f19e148966dd827127060464151829f047a33149648cf5006653dc3ea883d24494f2e26684fea593010496452c58b1a4b129c1c2d505960a8414f835d06ca1ccc1e353658cfa0814aeb4a3d947a291c1998a66a62f216ca7e8858997710fc01597851976117c0c0931e9ecb0a8415297789b7732547b28ceb262e36ec62b5035807e40d26ddd365023646dc66280311b75341609b8d04a6cb046c09d934b18594cc616a82d905420a94088947119fd4c5e150942318f94b26151829f0b320762953c4b308bd48e6151829f288532ee015843f197548961ec8571196d46de10f9406a0b320ec3e793649ecb32546758f65007e000c16582d901fa40d624a97249f1310e47c44d058e7a34127b2cceb19ea3d94a598cfa9f3f09146784f698056566408d8005254d3d960018c2c9dd3))) (q (ReplayFast.packedGroup 6 0x2f341de93a71432068444780bd053e300cbc08fd30e52133ca638d0f2b81300e18091f1179a0ef49d38a19032a06841d3888f017a5e0496d873f23ea095c5e7c00921192f361808bcf01f928661108bcc8a272a3c53f851314312f3e4478301016a47c405e8bcf25b63006a10908c979f0c045c7821f179b17ec5e5cb5905192e3e37c96310f5613ea5c6cb8d1ece04847944b8d823e046c7e84b659ee6047c8784b638dbe1b843d64b2b8b1a17f2591cb2516521dc45954b21a4722c7c3c1876b162d2c7e594878916292bfe124908e911f170cb0b888e95fb2bfc56e891f0b9a137457e4ae596060cdc5764ae395ca2c7c57085cb15c52c7e2eb8b1e95cb2b9459185cd164125e631595eb299904461be811086d30da44bc833512612d860338a908e37120c38d86aa932b1b841bf8872911f223c4ca4b3781565dfc2de4a2d80ce015c91f85be911f2cdc4478b5914592d6e2e78a98966f223c4ca8b59166e2c2a5acc37b0dc607cc4394b37932a223c2e18301053e2cdca164b418b9a2a6a59bc6e32fb2470a088c11102cd2a460d080fc932b0a34447c995043e4f9c4ca81cb111e0c0414f83a722fe2a42447c9950b8602f4180829f0ae22cdc10f8b41074e45fc4478401080610acaa44b41966e265410f93e6966f265401e89950ae207540d78b371682561416f97f6968315c414f91cf0dc62c2a59bcb370ae20e9c5a0840f16161b8c26e887296872b742ea8b0096830e9c59b857116161b8c4398b41082e13725a0c9950ae2546405e95490b862c7259bc571132a003400f81d4963b068407a84730809265605e9635132a105405a8adb884a13fa515c92d0baa24624cac30123e21a4c34780b52c6a585452785c3021e0a7c4ca8873239e0dfc58e85bd15b628ac5c68b191802300c60283350ed24212515ca2b15292b6e56d9085166e1724af34b37953617545b1876916c92c7618091f10d26585452785c3046e16f40378b0f911e2f3c5e585cb1799223e4478a7095e716f45854995860247c434780ab01725854527829f132a5de426e8b0a95cf2c842e48ae495b72b9c19b834b15b6175457a4ae795e60cd457385d516512bce5c785c9166d28ae2e78a2a8223393c0884999963a0cdc57944dd83de13724cac2db161e45fc56883cf0b8610044ca888f13312c3e58581f30519043e1808379021e5f3c8f84b0b96b22d846038b5b180113760fa9676821f0de4180829f016a137418e8699021e4b9c8e84ad98d6e185c31e85b295af17245e8431b86362b5c2e68bca95af2d0418dc5c50ba62d0a087c31b06020de405a84dd10f6043c8f180bd2cee103c27f418585ee061226ec37909ba4c8459f44dd8832107c26e4ad595aa2b5c5858513162d2b5e287850d161d2b5656b8ad50a162b62aaec0552ab9095e02a825701255f4605580b9017a59dc47788e92c1212ac47657cf8d220c72be4c23f049243928f1c1af23c55f160e78a4eaf870c0414f82e703d20794b3bc0b92ced5de60f49778a8c3585c8e4966b28c1520e11395e4a2f322b4a4195688fdb04ec8bc87ecaf0b00acbc24c118cc21ba460857bfa88a4c72bd7c2032ea1137620884dc8217050c085570f80964ca4331970ea3d347a481057ad9b7a1f1266dc4cd19b54606303809704be3ba4a8e80990ca6460431257a98dea47043618624af4f1144b3e579f82865152bcec43f107220f48c2884510ba516cab4850d08bd5e6e21c845326e64efc84288590cf222b2bc5c40720ed5de60f280288e93159c01443778d62174436b41858c721dc41bb86d7030a1d22bbbc7110eb912fe24f8539097d5d16217862a84db079c13651b580fa115c8da564987e65922b8ac55b0e6213eaa5fc755070e14ba9b4c413297d4d6604a805309510376486838b02d205bc95780dd02293e96184927a8af34ac49b4857890db11047d240058a76132c09e84412e2a4d6443680052e895d961e78400a9cf174cbb24bff8ace06d2290c52128712d76a7380c696b717345ae4b5996b22ffc5ad85c716bd2ffe2ea85cf17fd0e7e1cf86d696b3175c2e585d116b15dce2f4921c917b18d445e40e5923600a407284a8917b1d14341889711795dae02c80fcaecb070480c44dd967e0c7405184dd28355d7e16d82cd04615d460a29554a8cf00bca334835a4561f4c41a9750aea7516ca4590f4aea3216c87a54178406505a95fc44d257d5cd621884cd263a12541e7844d2a5a5064a7586cb0e16188439f572fa88e506ab96c11b2e594c8eac093228a3314fc0198518ae5b45e43e89586a40304f408d92012b0d59ceb39972b8fc22124b2e572780565072b8ec37d07815c3ea41952eabfb57f4a3a4d39a4fe34e2b47c423277d4826217961a906b5a3c3e8470384c6073235ac88511290e7ea94868287371e141968399106a1c0a1b9c2ff2c650c4e1b9831285830e7c160839a85571ad4155944e96f70e64904944e86870ca41a1833b16f55c2e16782e101f95c26ab7948b27f933be9fe948b19dd5c060768060a34700b48d156eb83f6081480c554daa9a59ea7cfc7411f3d51062189440a79310d49e455138862544a982c23d245100d60b980349b230f3c6c8421184224c12aefc2152bbd5b96339971c8cbf19dc32f56dd84865dbab6dc6772e112f7633b970a912322445ee54478146511a641c1211905) (q (ReplayFast.packedGroup 6 0x24a6a4382ba924f1eb41e280f51255061605e806d100e02d419b83012c6624a449881850172170c8ea806500de2c3c32a8b36830b023c3478807016a0cdc180963300da24a4498892706fa26540c28a089263170c0e591fb15c5249e05a8807017a2662409c81304a90cde18083370d9e24c4493499993fa1acc50449318f4e1be2049c04d012524b62c685f6924f01b419b8929124e02d440380bd140212dc4fe492983421ea41e24927900e02d450448c9925227f21d5c8c905750cde03683370ae2189caa64369817a13ea19bc0b5100e01b419b90650602280c52782432102163483f4337816a201c347810f017a2664577836903420eac49393a7096e0cda1b4c301149e07241b449218bda585a1b4c0bd021e201c05a83690d1e0b7c4ca830101fa0aec0338ae4866f2bd419b8b28830b27e45068921140e27dc50185d1030924a625b8a08924f2bc419b8b14924b280c50485d513ed248e26984f6924328044fa850f141921565a18afa900f1a3c1be810f0232591c40381a1124110362068854900f0464347837d021e201cb2389219242047c0908f2292433cfc08d8fae911f06c435542bb857602ac05c829f2cee5dfc20f84212c121c6a403c10f00da2654047868f05be0df41d588068a271034208852e8a1b144c2868a210a16285a403c119017a0c0414f84fb260e1b3cb199243100e06c493c84f91fa610b439f86a122e6223c2898a4b20f9223e4478919a10a41f429e907a911f24645084807823202f4983924309f6026436780f5100e223c7e9873f14221a84525917312335f24286c50d0a1e2a1a447c119017a478c21280572ced201e842907d0a7202f427d888f0d42201a447c6cf017a1cfc7e984cf100f45cc289468f860201b41df819b03420f0405e84fb0e625532047c99500da02f4180837b16b20efc0d0819b0d1e0994133808f26d21932347c30100da0dec1df81950a5b0994a06826688d70df40b543a986f607c4439406d943202d4296806d08d60c0403380fd074e474405c80ab081e10544038f250dca1b8490883a888d711ac50c80ab0a5a104c2078415081a0c04be296770d1e47c479481af132a0a341bd8b59124a193415f826f00061002347c06d016a02f436784fa88d710c429643a995aa341a088c195022101b6296840f082a286405e830115222d8403680ab2f8a55dc34783a90a5a103c20a830114322d8405597c5152201b4037846b1e4a0afc1fd468f860228646378a908cab2484496452d8602246405e8a4f250e585450c888f0a5a0ef407e806f18022f2c2fb452d8caa0c0448c91f10d2a02f452792872c6a585405a88071432223c491892701061a3c4948931074e560458383f92b0614b49e5855e960f50848914931900e02d448c96152c6a248c3478929124e020c32a830123e21a5405e8a4f250e223cac281a1248e14b2495cccf080914b656a852d00124472347c301123247c4348868f017a293c943961514320a7c1bf89950ebe1d84ac28453163a45c493b492996461df43b48b26924f248c50c8655060224648f886930d2a1a3c05e8a4f250e58d4b0a80b5100e223c14f8929132a21cc1d39581000601bc602892707f235fc590855f2b06114cbf984230a6524a632a82db04ae56140d0892712522c443bf8b2492531df458f492780123bfa491c9192c2a02d44038a089233201c05a8919274e249c4918a08924f02d440380bd13f9249605580b906f63c92491c4b71246201c05a8a00924724649d38301017a201c05a82bb124628640d08a9116c201bc46489292ced246618080bd100e02d415d8923036e02ac05c8a19111e09c41de80fd00b201bc0338b07124a249c3d4892900522464495893105ee4a04901820e925302e405e81af2fee1b94abf4927924a0c0405e8807016a0aec4918a19077a03f4033810f0156000c088806f111e0a7c49096772f8a06bc4ca91cf0dca5d6456a8daa9243248425b8926924b286405c8301077a03f40378067160e02f440380b50576248c4928928960f0a7c36f96170bda343c8e7492986020aec491829f160e24b45899677095606bc58686e5239d249650c8301077a03f4033806f075202ac05c80b5100e223c08787ab0f5224b457a8b292f8a3c9419b82bf1aa1248e4919609124a12b4255892f270624a26d5c2bf1b553ca6110806f038a5d94b3b4c058006508477c4807900e043ca114807900e301450c888f171a0e9c05c80ab01ea5d947928d51023e3222792c30110e65f0cbc7828c9c9f048408f8f249a1f06bc0ea480786023ca47278a4f03921b4c4038f670d3202ac2c68c050232286405e84fb0e7e0ef48f18d0f039d478e207841f09f13d9e16f8c050232286405e830103422d84ac296770f52103c20f84fe900f0c047948e4f0da6293c2c081c9180a046405e829f24f20a341bd887303e259dc207926709f213fc39388069e53046405e830104420dcc1168a9109f5393e14f82bf179617dcb0a92ed274e06bc8e74d0f80ce03f2602c425082a046405e84ff060202f450c8425082a301454887a918df01bc4034c05823213e2508c3351421292e19a8a4a9613104c6374a19911e043c05e830114321b3c36486d3016a508c60289fa95df2bbc19b8b08980b13ec0d08b8d0bfa08b407e4c038ffa41ea5e6cadd037e2bea50cc30123e2) (ReplayFast.packedGroup 6 0x127c5a9471b8f8e10b46aa46938bd611c2347c3f92f7519562e186a70d2e0b5c16586fb15e517f622a854f02ae490a2b5c2670131158e1338a408a1b1d0c24f8a86882b10744df42ed853e0a943f942ab85da0aaa1d0c6e914610da61ae8d00866f08e4680421586ea033441041f1808a10fc3e3884710b64c9495383ec838b19443af41b3850202e65ad8a9c8157090c833408f87a61084286406b87f20fd42d1406580d60d5c1ac806506d1019e41f83c880cb023c369806b06ae0d64180829f034202f40d980670396085405c80ab038a0e840f880650ac613fc20a8337081e00a41e38567233a167a19bc2df066e2ffc014456385b6085c1e343a1838a023c03380ab01720c0410a81cb017a1b4c0358425083e1044bbc83e30b4a1a6c2b38873280e0e84baf41c580d60d641ab80bd0749019e0d981a1017a023c369806b06ae0d6418082b5038a2a4403385630ad6157c584840d032a1334a7585a507a6159cb3b456b87f20fd41e44563abd610d427f41c580d60ad405e81c5011e1b4c1ab835916124b6cb058563079114361e7840f0c56169226ec24721650e96584960a842b01bc54841b380d60ad43d183a5034202f404786d306ae0d641808b090a9a03f4b0581b30d36167c94785a4836701ac1ac8357032a2c2405580b9011e1b4c180829f036649e410a4337ac120cda0e2c08f124207121d5c37f0ec10cde1e783d3081e25e42d242bb86fe1e841e341e5807207920fbd28d1f7507a61be837b0125071636486df00d60c0414f96170df20ed41d280fd10e6086c9f04185887e51f20bfc1632195044609d9316811f01ac1ab834f06b20c0414f81c5017a2c240fb8195022205fc20f84cf09a213348b991d7017202ac15c8b8f011e0e940c2806f16c217dc15f80290ad607a20c2c5fd22fe17d2047c301038a068405e81f700d60d5c15c8b8f056a05fc2668111011e06141168334830b157c1fc85fc82ff01ac1a7863300d60d640e281a1017a0d5c27f840f032a07dc2068b0906020cdc2a680b9015606141d580652ef2265415d817f0d4a491a1d5c301038a06840fb83370a9a061403582b5011e304c1d5418586fa06140b343ab80d6071419b854d274e0d6405e835709fe103c0888195081a023c90f83ab0bed0ecea67908e875701ac15a84dd10e60e848f7433780d60d640e281a1017a0d5c27f842d022206540fb8b090abe1e8c1d287ab042a1b8c15f806f0be9085603582b9015602e41a7835906020a7c0d980db0e3504460558110830b000c1e34111838a01ac1ab8359022206142a5842d22e611fc444418580d60ad40478335060201ac1ac8357038a068405e819502221b94b0482b5017208541a794232c2e07dcab583a1000621cc26e8b0b07f60eaa088c06b03ee0d641ab81c5017a10341a78301030a1b8419b86550822143400183b3022214ca286c30100d61b7c17186e30a191956180806b06b2071405e8357081a07dc0c283370dbe0b8c37184ff099a0ecc286c2b504662c2c69e823d20310ece0d083b30abd0cde36f82df0dc655ac0d08557085a0f1cb488003066e11c40378b0a866f32d46b68c891b065a346364185838a02f4035835706b206141bf87a3066e152c21692af09fd0cde0e281a1030a0dfc0fb83010f460f1c14f8ad1017a55ac19b43aba0322f340048fdd02363dca19bc29f07f64f820c2c06b057201ac1ac8357017a06540fb8b09011e0d3c180829f03d2061405c81b307420cd660991ee857710a4299842d0abd06ce1e9829f10e64b9c0d98028842b5de443983a10465065620a8ada830b1a7c1e986a5007256c40ca8adb030907de0e281f183424f9a0f4d2790e3507961098d0e838b01ac1ab835906d106562078415030b00e403293ce82ff0ad40da9676821f0b8cadd408f80d60d64313406d80aa0252035c06d060201ac16d83bf0342023c05e81e503d202e4055810f02fe00a447788ff096e239a0bfc0212fa1043eb0a82152c2d023e180806d00d60b6c1df819b032a06841e0810f017a023c0e296330f3a02e4055964702fe41940fb81f1023e3d620bfc2db077e06540d783c10f4e1e740d0817f03e206140fbc513198d06160c2833520f907c628180db0a1905fe16d82e303e205fc477880511d2077625b8900838b0c04036806b05b60efc0cd81a106d106165128a5104f628ca047c08f00da01ac18082db077e066c0d080bd11922802047c08f060201b403582db07820efc0cd81dd05c6043c05e96150f921e9c0db81af030a07dc15d83a9038a24845058a0713f228345018ad9140907de16d801502fe07da0c2c1af05c607d41d5408f8b860c04036806b05b60efc0cd81a1017a03d4b0b86550b86585c57e8ae32eca1372035c3370b86585c19b80b50156201c036830100d6061420a840f011e5f14492408f8d1e201c05580b5066e01b403585c306fa023c34988f3145a2152349c301100e02d43498336838b2b745728ae904e64192035c5c3060208cc8ea806b00ca01bc0e2891d923a247c01448f391e62b9c58d48f391e62b7c2e38ae091e7173c2ea8b18830b0cdc05a880706020614349c931149d061640380b5066e2b8c2e18301030a47c434985bc830b201c05a833711e6546457180bd2a92061419b85c30d1e0b7c4ca806d021e02f4180892716c224a2479ca2b11e5)))) (q (q (ReplayFast.packedGroup 6 0x46d258ac42523692bbe27f8b09083e2bba589c733056a57221c3c1e7070d2c4698e91db261a48121d2c73d0749166e98e89b90b352c3e268870b09fd223e0ca885e874b582c4d683a48e730ad4bdb91b28e571cac39c937b0b32124444791b2961b156c3da4b018ab65872579caf327912bf65468a8b0f02297a57dc6e9154e2a8c3b78a6495eb4704b35957695e74304a4d4af182a25a0a577c4250c492ba637484be8c7f16ac31f919a95cf1234572d27928952b8e65e952a95c31ba429c84c495bf011c9de84410b56492a56ed279091a49fca754adb85a20b340b746218c42188c2144ad98e7a0e9256ac03f086212546dc4425899e109420c857c95a716acaee8c0a95230bf418281d6949728c43154a33805e5aea518c72b0e72499a516c1fb005a24c2515c4cd2c55289642187cf1072461466e4a19805a52da089c4d90225285e017804700ba1734b494a1188a620e4b4789f6832708b49748192941b10ac1f991a6941704b42699697288e05ba504c4d3140b028ca294a03a9224e02500d3910296049420c933293fb516ca45964c93ef20e441e8ac310ba14d487a41b3848606cc7dd49b9814a00f409b82b5091e03220d9c9b9047a3e5c4fb85710b323ec401983d910821ef42c68fb91f7a19942b88fb32bba16ac97185db0dce06ca4fbc23f124e3eba4dcc23f2d863eba4d6c42327e650ba4ccd3a110b52656690816a92f30114a33406388ae018a28bc439093e14dc28b4931808a548c3ee91a88de700fcb2d44e587ee1bca031c4ed09ca13cc031492b88ae595a494c2472a01249e303960a89d3124c274492582d60e2c32789218ca615a42de491f8b32517c9bd48f7889e10bcbd39181234d23ce023966900b9239e3748b0091931734456421da38a014c14694130439222614b836f232e1fca277c4ef2ce9215e18486f6870f0e1cb8947f38d760cfc15446a98d8e5a1220ac3572db10d763ce835907810cde1ac87a70781086e435881c833b5ddc909862a8327064c028804f25c9064e03980750436460a05fc539135902ee1ae80b3866e215c0358ceb05ae0b5416582d90166311c0538451017632e494d8d852e4e152c6d740bb96f2029a059c33705aa0b64150819d001602cc05f8193069a1564a1197ab02e202ec0d24193833a002c05980bf007a004c006806b05960b6414f80fd018a0cdc035805719d6105426f84eb26ee0cdc2178ceb00d60b5c16a82cb0852181c004826f0b865dc205fc33700d60b5416582d9053e1144bd3809516f203f40628df1281102ce19b842f0326469c0ce80bf01661aa4035869705aa0b2c4448559026e13c42ab83c30df21fca444c337085e534a0c9c19d017e02cc354800b066e11a4444809503261f6416a82d90542508c0b5488980d6015c67580090b861002354c3372f4e33ac34b82cb0d520b6400485c31a3d10561b48cce833b0cdc03582d705960b6414f82a51112067406080fd0ab24964bc68414833b33ac19b806b05ae0b5416582d911925c9407e819d033659f48d7828e919313b42798dfa91130cdc217806b00ae33ac16582d9053e0a948d397a7080222242f8829315225fb4063488980d633ac16c829f054a189c44384eb2e4a03240ce8530866f215c19b48738ba229d242bc40719d52156300844b10ad201e11081d280d701ac6758003100e0d7462b800919f63524662435d80ae33d2035c05719ea0d7411c806b1a010da62e1800880d74a74035435d99d6184c5c4406b80d60da4675835d010a0cda1aecceb00ae0d746b1436999d601ac001805710aa0fe440397b91ae231cc6c58db3256233841b48dbe90ab01ac41fc55908e9201e8db8cea80d733ec0358c9486d3211c41d96ce80d70b64675800305aa05bc02b806b1ace31a401993f7107d01ae16c8ceb000636ec02b86a70d2e0b5c165836928ae319c6308c73089e0fe405385bd236e59f4303842f0c9a194403589b90f3618921b4cdbb28ae33ac001805718ce3184639918b014d015e675805724aa0da202bc80710aa015c6854855807e10ac1f991a708560f3c16b82d9082a11c241fcf65190d201e02b8d0b19d6340411c8b71048e33121efc14b24b9015e1ef8056900b046c09d89f48fe71a8c16a8761172e31dc6278cbf1b6e320ca0042378b96265a02bc2d705b2015c35385c30b7a1a5c16586fb079e08dc4df88fb11ee172c47f441580ae105232ac49f17dd0f7e67583df253a170c16586a905b2491c20189811b7632ac07e95a118810f7e218807d079e0f7c61e8c45046e26fc02193bd1092217432a8c41047219bca994655893e0a842288b7908e6309c29a9433284630921efc6a70b860b5c2de86a305aa19543f98d4d07be1d846c5825f0c9d1fce2e18d7b080608e43378a7287bf1a5c16585c30df60b645bc8d4d01fa329c6c680ed0dd2198456942378d4e170c16b85bd0d2e0b2c37d8041046e0f7c81b4655ab161a5c16585c30df61a9c16b80470b7a19543f984031b2640dc11c866f08725f5a3f9c6970596170c37d82d916f2353407e8caf0fe636da32ac6a70b860b5c2de869705961bec24f865508062eec5de85cb177d1956b938047277a212c42982cb08620b6414f82a516f235348d380fd0caa32fc3749253097d19561fa83f307bf0b5c165804107be08dc32a47f38dd203b44f747c98b56) (q (ReplayFast.packedGroup 6 0x3c96210840f0e5218aa6e6d21503a1371e2e789549b8b108420792070dee1b143124db384e202ec20b84212a4a103c67d880a9b0716ac33089cc960f0f3c84642ab84e20aac58380bb1afd341e2f688e499f7108420783d30042105c95d4ce78842103c3154c338842107c1848c330785206e40d89d913ae1e044c34ce599ca26ec4de877d136d339667289d90f122772672c7830efe275a4c9c99313461e0c4ce4c4f92d6276c3ba89d6960f0f3c67b496b92d61de43c589e093ef27dc3bc878513c527de4ed876f13b126862f6899c85571084207935d055525ae4c887711315206e40d898d0efa262a40dc78b0f0a2772358c0fb070f24043be890485570f3ca1e40fb879e424c4fb80270d62170c58380fb20ea315c11e832520c246ccae582b50be248544b582ab134103ee4fb8b071b9e3734358840f07a6006c20b80a701f611dc1c3847311fa33ec04a40fb903627dc583909f01f6341a583cb0720ea1ac4210840f0c521634315823d19ca339c5188c56960f09c40598421081e18ac40d83d30042105c6c18b0718a24aea583c0330842103c314857107b2210c3e792d1213d292e6c887092b811ac635889f70842103c5838dc51b8e459c5258c56960f206c35890750066427c210840f160e18a4315857107b2210c3e7929518ae31446278a30960f1ac448ec91d20e91ac640d89f7213e03ec58386b11a0f455474094b320111ac613880b3160e36cc683881b133a00cc84f8421081e18a42b883d910722114358919b0cc639ca358cd910842103c315862907a2105c35895c10e1231dc85e4db393ee108420783d30042105c6e39167257618aa583cd07081e2c1c8d380089a0f206c4fb8421081e0f4c1e7801b082e0ffc6839167001218ac23b8d2111ee23f48f3917b1b65341e1e7881b07fe2c1e4fb840f07a6006c20b8b07014e11dc04a88fd263611cc67dd17b22d655646c24b07a13e09c40598b07008e00cc210840f07a218a43158d910ae20f6441c884526521ac4ae08709190642f2583c81b1c6d27de1e79093080e090c83a481b9036427a48ec2432175206e40d90a9123a00cc07d8dbb087227dc83a81b30486315cab9854510b6235c3e9883b090a53dc1ec81190ae2107c20783d307a213fcb618d0693ef247407d881b006636ec1e7841f0042105c0018009014e170c1fd8f2513422c1c6608e9d009627dca6b83d9201615c49fc4b07887200ccab9854510b6216446b883b108a12b41ec85c707d524761e7881b01f63f8c88a84390a8a117c42c9185123a000c77f945b28ea04e4b4b8f78923b0f3c01380130036009483a823d208a315cae58cfb044e0fec09b891c90370f4c1e780130036206c83a96d3160e239467088fd1202175c2e588d11e53487447c481b81f623f414182770502238446a88d1060a206a792c01300362d5c8e480769be30f4448084bd0962231cac188ec9b7f132c9ad4db7883e105cb04853299f70f3c6bb80fb1fc635d4207811b1b6e3de49338cfb092e5a426dbc3cf01f63f8c210840f082e046408d92711ef136ce6c291689b5f461442297a2920f00ac4834dab8012448a6c9c5cb0b9a255a4a9c5d712a5362e0f585c09b0b23e431a890893ef03ec7f6841f082e5e744fb8ffe9b0703ec7df46b18842105c3584215842a20041034d51888a00cc1eb94f9107209dc5f04835906a53da685c5712d7533762c691ac81f70f3c8498d5101f641d468583cf0026006c68f9465000633726bfc421081e292a6a8c0fb20ea342c009801b05f208b49b049358b860fec47246b1aa4a374a07dc0fb1a160be61e783fd11c903ee68580fb1aa203d400d9351047a415a07dcd5111ca1084207802700260be407d806f11a21ac448093a70bda24d4bfa88d911ea23f431281c10cee4182358c8e51aa20be403788d101e6170c11e823f04fe05b4470806511b10be647285c30026006c03888c70be217cc2f588fd11ea240447c86770ac21ac417c86d7115221ac11e857a9aa3239468583cf07f5347e1e796c09a1f08144984d0b8ab25e32683cdcf0e7533ee1e983cf07a235d46bb873a99c3004c00d95f299bb029c10f8d9083bb07744774ccf80521d240e781b4997b013c9234cb985a245ba65ac695291d32be2a792f0815302a49fd486d8a7621b2260c03d056a04c42604ca7a3a6522cabd40a9854a02a4ae04c958aba03e2644c43b27d9321e33c90749907113c63bcb2723f61932639c6e30dbe40da50bca17115931be3d3885698db28a453985d714e9319e27084f128a5315e842823f20e9311e77080091df1309e16d85bd13111d261e98748981716f42df85690eb6114c3294c05acba5c444274387889e595a185c30b070d1e6638486c30f321cfa4b3c9670f022592600d299004650c25e6c5e32bb920861be837b01310dbe066836f1041206e1bd8287078d086e154821b22e90ab640d82ac97971e1414283989777038c93a4b978ba2070c0b646b58bae06f40b646838c6e590c35a8682971f48543134b71899a13f25b0c6c710ad2d6ea05809a96b30c246784b43804a004c0604b3781de0192594c6e303e60b9a593c64d03e6194a592c43307c52c8ea4385bd07a600a2590c6070c992c7e2478497253d1f763ee9522963b09448484b1b80764b0a237c419082211ba58cc607086a115ca92926724f2) (ReplayFast.packedGroup 6 0xc34278879912ca1e3c3bc89c0861b0c344b58957038a06f407d83d3079e009c00993a703ae1874362878512bd0c3607d895703f20c3449941d592de255c07d896112d618743c281c5037a0f4c1e7802700260754362895f92be16724b7c95701f62584499c96b0c3a1e1449941d9804e004c6e681d892d706f41e783b292d31e04482494f8f1e1e344eb477b8ef627043ba89ba8ef71e343bd89e0861b232c278895701f60c344a7496593b61dec4db494f92aa1e3c4a749618dbe0f4c1e8873b059624ea4abc1c511c124ce3a3899c925f0f444e148819102196c44e461d837a0f4c1e7861d0d8a25942ce461d804e004c9d381d70e8e268a2d2c3d3079e16742d285ef0b750b0e07d841f081e004c012893309fe1e0449786a92b790abe25789b0838b255c0e283b1037a0f3c155420f81f6004c01280c1019206843548ce4838b23f44ab82af041e07140de83cf06b2187416146b186b246ea157c2af274e1ac2157c0fb055e0e1a30ec2210b750d6e210841706f65fc2161d4cf05850abe1578309056f004c01295e2855f1aa418482af041e071420f840f0026006c27b813707865864ac0837f2da636dc2af42af81f62d0c009802501921aa41c3420f837a03ec21083d3079e006c20b820f078e0b6c1bd837f06fa194c04d8b1d0b82258c4b489610c6a433433a9124841f0f140e281bd004e004c1578334838b23f40128957038a0d6c20f8353022a06f407d83cf219e0ec4583866d1fbe3dd408d88ca838b472c07d83870842255c8e581bd01f60f4c1e7801b082e27644eb861d041e1da42ce82b7012a276c348921d242e0dfc0e2420f81f6472c67281bd07a60f3c4ec89d70c3a1da42ce89db0d22083a30ec9d9138a0f3c30e908e92af06f41e7895395fe41da3f9c9c50c3a2762161c3cf211d0ade1e983cf004e004c1e4859d056e0742155c0ab211d083e29283aa83f75194b6041bd92a60f3c8468ce70fe607e415583cf041e06f416982cb14624caa0dec1fb2c6a255c3f982ab079e0a044b88273037a258c6688cd314625d3a107c02700265a2a0fdc1fb11c1040e0818f608413083c161820892cf06f40df896e92af0f3c4ab49658bda268a0fdc3cf03f6255e155906683f7255c3f9828503f60e3407d8421081e18944afc9a11035255e07d81fb071a206c5ab889b2cd625160098025018d07ee4a982ab01f60f3c0fd8d6d1ad64324518839121e107ee3f982ab01f60f3c4ab81fb053e1b3c4a2895f24ce1c241c68c4e92bf34a41c88d46928b0a7c1e78a3104fe34a20fdc7f303f20aac07d83cf12be25140fd896512ce28c469383951945259e6948395194925960fc897c83f70f3c4b38a311a5230e40fd8cd2928b1fcc0fc895f055603ec1e7894512d6259485f83951f9e25f607a8013003601c24b5c2ab01f6108420783d3079e008420b83911a524aea4b3cd27186e07ec6684965a17e391c0fd902e92bf009c009858d03ad251669383911a891fce4a287f312af1b7c210840f07a6008420b893b05964aea3f9c421081e1fcc314494b89d6269a3f9c94b1b0603ec62789451496252c3f982ab0c2603ec20783cf07a21b841c48709100648646938d7f072a4afc651494b9b06252c4a280fb130e255c186896a92af360c4a2894b130e1fcc07d83891006255c186898a92af1e244c1851f12fe12b4275897c928b360c52580fb1ef2360c07d894512951fce6c180fb12be252c3f9894592b21e144aa47f381f60aac6c1895f1296255c36f8945079e1b0c4aa877904fa256c69387f292af252c4ab878b12a9257e6c18a4b01f6371c4c8895f12ca3dcc4b3496581f6278c4b486e10842105c51882d523ce258c328878b0bd225924f1c77912c526466e38d8301f60f3c4c88cfb13c61b7c67a4cfb879e1b8467a49e392d6313c4c349dd8716479a4c8cd8314960aac07d83cf0036105c6d98f73163a026c4c88cfb13ba1e343ba89bd2ab2278a67dc0fb19f61e043b7955913c1264607d898d13161da43bf89912ab2260a7bcc81b1ee7108420785ef0c492c767648b1d20cd371e07d82ab1b06371a186c30d1275371e1e7907711c20f3c1c890669b8b1e044804d839b06339a6d9c421081e105c32885e50c49360e46883050556360c39e83c09b070dfcb1880fb11fa24043b889089aff08e46b14cf599ea28c267dc7810f0e26ea525c953160d273e16791cc9387147c25149538b86108420797a9079e0aac07d88fd0cf6349c2e18d8312a633ec40d45d1939e17444e149538b860aac1e780fb11fa19ec33090cd184e360c52583d31afe0b3c18285bd12a6273a613c42107a6105c6134d7f879e0aac6938d7e949703ec2e18d83149637146c985a9055610841e784171b8e19ec2e58d271b66262c4c483051aff35fc1e04dc781f6292c6e286e913ad360e21084172a4a360a6c9cd931b8e275a6e2c5c31b8a3de418489870b9a252a525c5c30842103cbd48a4a8b9317142e489549497292c2e385c513ad292e1c682ab01f63dcc5254f79861a3712525c5c3079e0f444eb881b138e19ec4b58d271a52292a7b9c6e901f53d9e37087f38e12499a174c2e90fe53c963b4890092cf259c4af4db3879e43342d590c29b231b142d142ab84e202ec210840f0c5203ec1558db31b22360c1e88f252b81360e1e985b9079e35846b68d831ae5))) (q (ReplayFast.packedGroup 6 0xe7441988a5126a1b5a342c1fb1d3a3f0c7e386852f1a24bca21468583f63f1c7e295531f85039e35486e1079e006c01283fb07fa1a14117806f0a4a147c07346a98aa25e32342c3cf2f1a1ed42f983fa8beb1a142fa89ab097a26ca342c913122e12c44874683883e0f4420b84a30a5f491c071852e8d030f44acf45f5896a12cc4dd45e3804e004c00d80250b3b37c4477439f8842103c1e983cf0d8a18ac2ce42f78fe6186c30c89c885db1574bc641fb83f62414176822d05ee0be21b5c5c311fa04543b383d311ea17d430b85c10c621a0217bc5c3022a23f43b38271081e105c22d84710be217cc2f588f5120223e430b86830d0a235444a8287114a2384179837685db103c1e7841705da4fbc68f42ed87a607ec90e88f911fa087c17b85cb0b8a240417688f485ef000c48288fd0842103c1e7862b0c36002488f42c7801244820fdc27111a224140fd820d920223f420783cf082e4a042eb88a1247a0b1c106805905f211c417b8400858f04543b383d3058e077c0f086ad11aa23e4484917b0c62539217bd281115647f445488970bae1abc17b81150ece103c20b845b2f1a11c41cf86850aa218c430b88f50bc636143d1838511c20dac46e41fb822a1d9c138840f082e07ec2e188fd04120be422d978d08e21eac3cf85e711c2242435488f88413170c46880130036016403a85ed0bce23d447c86b70c2e06fca61820883f70f3c009801b03f6585c46c88d1081e0f3c01380130036105c47e8471080201c459d86c511ea075ca7346ad87a6077c0f088d50c9623e2106c2f7041a480c940436b85de0dac1968bca8d531c041b888bc85db0f4c1e78d9084a70bb412945a58d8a16921aec13516010cde1bf835c86070c0c19b46898a9a28aa30ec5d315ad0abe22d82ae8b931104a134299899a0a6220ac03307b106460c884148af71144a824149885a052223cc4332945084602a821084c30984aef43e78d8631ba1cbc3f516350e1e1bf975486df02cc69341158e3a0452067c02b019d0d5e22293728657133c344430d80aa488a161c2272ef90aee98892ca856f10e43ed42af8c2658fa156c3f707cd0aa621a966c854f1b8c8ee4299885a54b214bc54d1a85060e0b9818284370f34ba0420788465b9a0e2d4712605066e1e99772832f241408ac0fb038a045407d838713ad04560bd83090dbe066c0cb83d3022a30cc1e182d505b60dfc1bc835b24ce4e9c4ba897b0b821ab43628333134a1d1c10d4115840e05ec184819b032e107c012832511ca04543a385e70bda4e9c37c86ad0d22086c1bf82bb037a0d44191813706c9070e4b389510386251a10dc9db12b6274c4e589750c2e0bac107c1c10435081e07d89930206066c0bd830901f6065c14b82bb04e202cc1bf86df0842107c1e88417040e472cac186f90bce1a441d5875f0a56194406b97d8840f05ec1848cf1033603ec0cb829706fe0f0c0098025040e083c1ab80c2841f25b43c18970840f0a9c4a241d5828a3c8a0cdc17b03360754210840f0c56081c19a419b841e066a14bc9db0f062702107c1d5040f4e9c0ec419b876207541849615040e066c15b420787620754b0a820e82f705ec47041d5920203ec0e2c77d11f9065e0cb89051e4a03ea0cbc0fb032e07540e28297274e0a644b986c1239650142e1820713450a6607d81d5038a0a5c35c876b032e472ca0285c3133a081e3a385e7040d0a5e4d4876b134d081e07d8207139227644b9895913a20bac0e08635113a0ab444142078db21dac3808971138a25544e6829705d607042b082072c1226c423c87c3103221e415487210af5081e242894483ab07543b5876d136d07564ec87771379065e0bd80fb131a1dac4c3417b871a03ec40d817b032e268c2f68114832f05ec07d89c9032e27640e289a90d7a268c08a87470b86179c4ac93a713a20bbc14281e112e615840e082072992220440041c5802600943548cf109da207a0bdc0fb032e05ec0e281d505320abc07d878507a627dc4d389c5125e192c35c899d136227343a386dd08f217242b08955274e25c414b81c105d2206440e87c310d61c7c2bd42af81f61e14362968513ee269c48a892f055d05ee0ea80fb02f60b0c4fb80fb0f0a55644ce8417022a179cb3142c3832e03ea0bdc0fb02f6065a14cc4ed058505ee0ea80fb0f0a0f4c1e889f712c624e4497836d13621b74069830d138a485436289552d0a47cc17781df04f224544bb817b05320cb41b78396861b03ec3c2899d0e8e25549d382ef03be25c40e0888883ab371407d41c581f60e3440d8119002600940e286a9274e03220e2c11900260094ade41bd8716598208acce12ec9040e08a810303aa0464009802501921aa40604197832e27643c789bc832f1e143c389b6822b4e9c081c901020604544b480fa822b071407d881b038a262c081c30d037a0d540ea81c501f6238414f86cf1ece009408c841f022a0f3c00987750ef625ec275832b018618747b08103032e250230ec3cf056a0eca186c1d50232071407d8013004a032406096c709d60c344bf84b11305040e195810286ab1b3c38783550e7d065e0cb811b1f9d0c363c6878b136d07560ea89571196071407d830d10361e2c3c684f1136d0c360ea8957119603ec18684f1129e26ea186c90501f6255c6e281d583aa255c46581bd01f6) (q (ReplayFast.packedGroup 6 0x23c37186cf07a60f4414f87270d550096009808f0f36066c47c40138042004c470401b823e3c8a009c08f004e004c00d802511de045407d8731011e070c27988e907a60f4407d872f0e4e076446c8103064e237415086ab0dca1b7c17688ec8207023c393872f0e6a0f3c08141c3811e107c20783cf119613e436681c301f61cd4393873103b2236419e81038206351484080b32f1a23f433b907a83b3023c393872f07a60f4414f86ab0dca1b7c2fa841f081e02d48ca41c3822a23c20cbc28311f905ee01088e0822b0084470878f11f9040e01380250026006c477808f083e0f4c1e884171ece1aac484920d022a41f2010c10303ba023c4748197004202f417e8337118e05ec18183c112021ea425a868311d905ee047802103ba23a405e817b04120df427581a48043065c04781dd11d208244658103081e004c21083d3004e008400d8417004a236427588ef0416070c16f82d506f24aec46e83312cf5070e0cb808f03ba23a4366810301f60f0416583091ece24043b98908832f05ec047810300260824013801b004a0d641da83a3032e23bc39e833503b237c20cbc013004a070c060417b811e077447486cd02060f4c1e8817b032e082c10683c705be1cea106c35905a60c1451885bb0669082e0478013004e006c012820c832f023c08182cb05aa1cd41e3417b87a60f441e28727032e1aac165817a832f0b4c16f83be8207004c0ee808f0842107c1e9802707a2006c20b802504e2040c3ce87a9017623a4477890911fa1b3408a87270d561b8ca92920d032d040e138808f020602cc10786cd1ece082a107c1dd11d1082604781dd09e623a20cdc3d3033616e20eec209011e0f4c013801307a2006c01281dd01f6083c370870905e223bc47e82eb0f121aac361890085e323f4047820f29e623b40ee87090dc208241e983d105d61aac36182ed895a2402175c103050202ca107c1dd041703ec047890911fa1dc4b18890083bb023c0138013003600943d487a703b9065e6c28db4822b04540cb4209811e009c009801b004a23441048387121223f4105820d8f521e9c2ce420b811e03ec3b8890123ee17cc472420991a2108420b820b03360824326420b86b60834182808f08420f4c00d84170f3a200c1e394a1242e082a106c42107a6105c143820b8ca24874104c5eb11c907ee0fd90dd0cbe45320fdd6db17ba43a20bdc2d5077d05b686e90d10b56438208ac5030a161a04476408f82da0454b0b817b03f6023c48288fd04120be20b6c1fb02d9045608a81fb811e234414088fc838706848cc4115822a05b604788d1041a241208ac08f022a05b43628013003601d403885ed167505b62078115082e05b423885ed2ec905b66838d1e822b0454192816c832f143c467416d811e009c00981d70842103c31281fb1581045604781fb0842103c31585bb0b4a045417b978d038640ac0b687ab032d066e21080130042006c20b8025164e2c8c326416d91a223f414288e0822b023c1e7801300360be402c807507f6170c2f689050bce045446888d911ea0d7447c82eb0d76083a08ac955138a25c44e681c10d6e078410540e7967601c2047c905011e186c47e408f83f6023c210840f0c560cd2047c905022a1d9c1e981b7011e039c0e588fd120223641a3816d0b86172c794408f82f6241408a808f0842103c1e986251b3a0bb418582f10336192c3d7436b8dbe1b843d742f1836e04543b383d307a223f446388e111ea23e417886b722ea21fc434886b0f82228c45982e906ee236448086c90dbe1aac37f964086171084207862502f6023c0f381fb079e0c2cb59816321964494b9191108617023c0bd890503ce0f4c1b6836b0b790bb60bd8421081e18946ce808f03f60bb41bd830a86db045421080270026006c20b80250c9a1e843d1859c8617079c210801b082e14b4941952506150bb60bd82ed06d7089c17c42ed882e006c0bd8421081e18946ce808f05da1b7c185809503ce07ec1328c2704d10bb60bd8421081e18946ce8905022a023c0f381fb00361ebc3708389061614b205bc0b705da275a1aec8f50c2e23f2176c0b7139a171c4e2417b882e241492b8114816f17442e285cb138d023e20b8421016e194c17689051212235447e88f90ed6242c45d8885114a590c47a80e71202172ca2788d903961b4c04740e78bde0e7a05bc0b706fe05ec3aa835d0f3e241407388e086bb1b8405b82d507a60f441bf817b0e9e1aac1ae8904816f241408a80b70f461e842f1432da0d6094476642ed87a6362a05bc905022a07ec21080270026006c20b802511c2235447e827d05da02dc073819b0f3e194447c978d11de18dc870853f21cd039e46a88fd04fa0db408a876708420f4c20b89010d5e0bcc073865103d616f42e185eb0bca1b5ca94836a81cf0bcc35781150ece0e1446e832d07360e6447a88332d3a229447c85cb0dad02de0fd83cf11c223f413e836f022a1b841e9801307a2006c3a686a90d560d743cf85250a3e240446788ed01ce0be40bb8073119602dc25688e885db07ec1e788d511c223f413e836f120a045417680e711c90d7608a841f081e1ed436384f685db235447088fd04fa0db408a8417003647140fd8421083e103c34282ed073a1ed40cd8651070a2374196835d20c90e7608a8767079e1e7c48086af05e6) (ReplayFast.packedGroup 6 0x4c28e45e7802651422bec0130af9073e00981ce8bcb004cb7745e380264eea2e8c0132b69173e00989be8b8b004c38545bb8026537a2dac0132835169600991a48853004c2144029802600a22cec72b0c59017602e859d00ba168e1218fac8b3b101c7d84011ab960fec008450f8e7a085202ecfbb00ba1cf47d88215a742216c87a85351bf501767d8821500ba116c1b8850f1c2250d4053450f873a143ca1084351a3646b42b896df0cf23efa296c8470a3f20ec20a450f80260e7400194210a1e10d408c85c300724b1c10f851f0cc619e47ea900b023e1cc49c78f232bd6028cb97451f8b8600e4019843908b65b7ca7c97670ae21214bdb961707f6538a287c835056e198c757430386064cfa0f2c21f00061634a53828d03ca464a212c013086a46d421294c6842b3ec41b8805d042a143c5c48e108a1f143ca108577048a2fb4b6f8fd50cf2187a287c05d048a3822285c09900a60e2c0b542158026380c7d38f9b0006508421a8e9b2e1e20d47d4811f1e464fc410a44f38c0e10e445696bb10b215c49bc93be88435c5c99f441f8cd6599220bc29709f1103e398907487cb132cacb43d38a7a5d4a1abc60706ad0f4638c8320873f16ac0fe8b5e873b0174702406380264c34218845700fa0f941f1858700c613a45734387aaa63eda193c047099a20dc2a6934f0272126c0438ac729f5098637197cc80bb09840db81f700ba09847d98387073a181cb058327048a346c7e890850cf20c7a1c3c39f00bb098402e8386879f211c82c884e80bb170c13083711b760174303960b2dc2002423c82451f9d0c9e1228ea080bb09841b88fb3064e3ef42e180091d3a01742c58fb0873f0e7c13083711f66011c77485a92d26213c3e791b91f710e7e1308fb3073b3ef40c78fb8870f06dc0fb41bf80123ec202ec02d008e189c1ce8daf0f8a01740fc828d052609341c3953f0fc22124b498635037e2a5a1cec02d2bae06fc54943319d5214f4758426184c20cc402c845b127d0e6e9f58fba84c30cc41b88fb31f2e0e6c9f582611f760e7433982491f7e56dc7d7439d808e22b41cf8859049a4614a9f8e9c84c30dc49f582211f66098412f8457073a0e7c33982491f7e4c9c7d7439f8b26088462e85a9049217dcb7c8fae873b164c11082bf1b765a247fd880725220a2c04d82fd28510e6e1b883311f2e170c7d9804708720f3402c845b064e3ef41948fbb0cba599c62e885910ba1b6c8c2870700560bfca808e9c864f0dc41938fbc842b554c7d1418598ba078caeb818505ea0852198cfb106e2327c198802b06e209c47d9845b0c260ddc1cd839d07060baa1cec02b04e236ec21a839d235a202c2b885970b0a1ca41ec8b191072210c41e88450f9e21745128a17188d0e7621c90030cf24be4805845f0a6a43ea1cdcfb306e209c4015861306ee0cc480c86630cf23ea468d8faa87331d4463b43319f620cc464f837086630cc42e183711f66116c1cc838300110e662c68435235a3ef2198c5c306e236ec648840700123e9c1938fa91dd216d4198437788725aeca7c88ad25f63174aeb85610d7a21740f0870729920bd4aa0437183663eb21b7c4cd29750db695394fa86bb16341adc43523590d6668d9074867f1664313433dad7653e435e85b2866f19ac7d643318026181c22b807d086a2c549c943298866166497e8221110d0c9e22d830b87063eca181c0f100c90bfe14d829d0f6d07ae0f585e523f50be629a861304721cc42c1859516c610d493c928885ef19e491d42f3827204ec64642f19f2e561c79782f105da0be2178c48525ba210c92795871e5e121496e82f720360bcc80a922b0242403c39e82f085e720f442e956f2d5e405c6e18eb285e3125c6628cc905e2328424786ab15aa404409684d300fe10b4bea84fd1f2e152c80b82f30c120be680d82f7880e090c80642f3802610a4809845128ae3aca178c12d09a6028ca29944728460c7438b8d4b086a18aa176c4352d5a2dda175c66300110ba6a408466841f29445038331148507d617f81cb149d07be00981ef03ea00a2106d03723865462105c013255e5ac43b04209887255d20f9ca930baa2a720eed51923f640da0a0c4450092516c8c681412c25076621c81f92a66127c29b885910ba211442893bd07d6010c2e7807101d213120e1c8c90a01066e33789fd22f22f1c06983752c25065e1028203205105ee0f9970480430cfc010411580fa09a2081c3b50f6903ee01588f2816f10e45619536811f0b4c16f83c0804f219c3c9402584723352010c6bb05d222d43914013802603ec010808f11c223f4012878b12021b0c7b382cb2c09009600980fb0042238447e87791211004e0098021011e10841e983d1082e1d9c3d2879b02f600942d4864d004e0bcc08a829f0d9e040c05b88fd121236141b8819707320c940cd86ab0e1e0ca446e419b85a635046e094a72c6502de2d483d3079e170c6c980b70396168a0cbc831247a20cc452817b06e2009c1798025011e004c3b386d70d0e1acc3a2863512950456009808f0f3624240bd819711b205ec1b8802705e600943b388fd0b960cec5bd40278026023c3d28900804b004c04787a5120223f401288f9004e04540bd8013011e1e6c48488d911a20dc419d94bc822b009c0bd87670bca236447a833b172d040e0cb817a804f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfae10c805d07d61a04aa9926b202d1aa642282ff07de1b6c067468187d60f4c02e821920321a0494786a9005631c498f86d3823210c47599017099a153c4c0928516e91aa69358e1e8d031a04b448e128d035a04021871e87d7086480842ef8266094c657410982123b2210cc031043201741f582ef27ee5abc42c918519310bbe1f5821907a60bbc22d92971da117e687e8dc11e4d0bbe02e8ef900060bba1f5c2191b76017401883d3048e09141f58cbb0d0217e49fb908115aa4a3c6f6468187665abc42d87d301020464a1e84dd99ee0e921f5c3d30432091c6dd805d07d6137423c8f89251e38ca26ec27109ba3e2434043eb87a60864122824708b60fac9da805d08b64a3c7c4831289bb109476443eb87d63b241c18c7d2c1643ca1f5d12507063bea10cc03104320fac26e82450d52554c36946a987a61aa4b4486d3a156369c9ab46a98e8a1aa43694745886a1d143458eec8da71b4c0018e308da73bb46d38f0e8d5310e429b845f10b61f4c04081191c620aa4281800300761aa47768f1b15ea0ec439e96452d7917ee78d86671e310be617c87a689bb086484643eb89ba08661e982710176116c1f5821914ae4f6c2c5824526a633cca5494912abd17e69ed8a571dd508661f5843507a6086422d85f900b20ff4a1e8745026a582c6d382a918fa5ddc84590930cce5cf22fcc439048a38a41168d110eaa0a34842824d29b654421f5c3d30766091c122908107624b6cb71931c84d7091c847419384e202ec116803b2622064a10cc219276a0f4c13880bb043209acb7080030872116c1f5804707fa29cc3aa87a10da6117c536885910ba211438383ef23f216a40fc85f90bf6501414947a19b4e50f2369c6d32d1244723aac3bd0e62156c63d948d169e1ed2369c6670a7a446a1f5c27101765b84001845b1cb630e41fe8a730cce1b4c72e426b9d92295c1228ec684330f4c1f5826b04e202ecb448247048a08ac84083b105260a3c10c825b1a2e2954856426b800609aa1f8c25f04c24e621f5c2471da50f4e1f583f10eaa1e8c3d08eb5106a0854287873120ca41d4090811f00ba3cc40a79697205204e41e947a18f460fac3aa901907e2085428787a10e62419481690750cce0adc090811f2f1201723d1c75507d65b748154755866a0fac1f882150e7a48a2369c13315e50fae1f583f1047a0cf421a82150e7a1cc4369867f18ad1b4eb6f823f0ae246b481c433d8486406a127c439115a21648c28845231a1404127833c87d710e41f882430cd6329cabc885d047a08fc38383eb0da65b7c2b896c32e6e385a369c45b02c61b4a1f5c3f108b6329c12183d5047a0fac33596df0ae208fcb61900e87e31efc3d187c10eaa1fcc8148e151f120fc23f9c7c10f7e1e8c400805d0fe63e2472047f3848e1fcc7c48e4290031e8c3aa87bf066a1fcc8718da724511fce2c582450f875b0c83247558f821e8c3aa96891c291d563e087bf0f46091c12290650f865b0cb4487548fb733b4a4847c3ad12390a3e0c7bf0f464a3c83747bf8f46419a392c7250f5d1e8e11e90112032090c3df87a31c251efe7c4968900ba4ed4935905a8f6f127c54147a9a6aa4c3a3d3ca0329091e9614b94848f474a3c80c47a18c2608e4212445d8ce611721f8d26b00b90226229804b230a2114044945b049a04e432883f125c11e7611e90108f332174383828123f11deeae988ad10b209cc5f046cd8d9a01723a2c73d1015018e22b80630e8a100a20bc54d082d1db69a091a28eab390c2c58e408e8b4c34934859315ba0fa23a0cec502c6419a0bfc17f1dc51cae71192e11c3d1c8e94894648e43181c50893b28e3f10e4ab2470f8bce431a385c73116c62bca384ca112f3a38fa37fc0031d91044e0898f5c8daf5d84a36439988a60e62369cee31bce468c76046cf9bba058c71c46c188a61b02366c5352cf10ea600c804f07520742364c02f2bb11b0626b860f08511aee01792cc8d730b9416f8167243d109622b86072a4a109235bc07d0bce50d2359c07d0bcd1a163428e188d031a0472c46af8c0e4dfa356c45b02c63b4a0c2cca70c0210e432e966710c2224cbb48beb005e1efc0c241f783ee41d41c990648d533bf49ed8f188d0f133422a84288d0b3ae400190228227028c08990e48d07099432746819df6000c865465f88b6423ca1a8ed287d73b04a1a9040873b097c130439b8db61b741f543878146511c2da43139bce0e0c73f41858096599c32e885929c246140c2945a85df286472b42ada8ae422a0fbc38f2579066e2299525236210a207fd291055901767d9865f06e209c402e839d0076000c0fb821f1f721a0474e839b2c9a2184433804b0cde08242d689fd22f2034c36e849b29c20dd409c863104aa324c1c3819b101e2054aa98453099a20dc375882b0fea14ac2998fbf15ea051c29a87410eae1d6c07f82490f221e54191831305de2cd21cdc05d06e2197c1ce81f700060e6c34041f783ee197c1b8839d0d06000c3038e9d2c161a141228fae8d0b181c21c95531f46114c1ab93bf02463eaa341c0030d033a747dc970f1f79197e02e928f0739004e0098cce8c43004c310464b80262c3a31bc01315c913be00984ee8c5b004c9a6461f8026501a06ac01301a9185e00996768beb004cbe245ef802646d2072c01301c917ae00993f08a3b) (q (ReplayFast.packedGroup 6 0x4efc091901e828f01240a380ca81a7012480d81010092032c0ba89fd05e6032c080866f22f2126c4fe813902125c3c069804900ba4b84395824920fa0ec4ae841758092032c0808147ae1e4072084d5530203034c024868481a7034c0808049201a032ca8b8859230a516c09c867d22f2126caa9970f0096012421c8435203a04242f592e10f423cba0a0c11f20f90406024900d01960124069970f2aa6545c42c918528b6040433e91790936042409c92e105e60172084c049202d034e06981090092403421a80490196545c42c8827028201f42f785e70992405c22b871f0a2e010c09c809482830124759410981a6012480680490196545c42d87d31d66407403e9503202e08fc8078109279a384a084ccc90c2608e4178885f2021034e02480d320190406121905e81a70cf4024c0cb0092080cae9843927d21f1442283ef0b9616b436d870710ba117ca7d8679008e00c41e682ff230a1f344578245047a3e24b4484a10966034caaa918d06ea2d9c4088815101a1fa43fa8831028e0b0408081b905f5034e02480cb048e10e410193e90f8a574c33c870710ba117c22d80590b86100c42294fb07de16a40698f8900ba5a2424d81090fe6091c21c94d90406011c9f495d30cf21c1c42e845f1f120174b4488af02324e7411c9091055206ec1e7916282133b4c4c090ac81a7170c11a8b4706361b1459d84b31551012608481790866032c12382390b86116c0ec80490c0e0504069805d0a8a1fcc68d880b235a19e437497a90d961ca42c189d517ea066c2af41418c0e582caa982452f3641f2069c0490c0e582c122868b1d8d012621c823d00620f34069805d042e012cb878d1927ee5abc42d885910c61f4c8c2884501024634a2d80490a0255a41ba817502ee1b6c2d6849d04aa050440882010dd61fac3dc81b8842f034c02e84330062170c21c845b0a8a117c42d88610fa61ef40408119042e4a5c76a421788b616ac3319503070617643748ed70e6251cc76740d3848e08e42e180d30cc619e410b9553048a0be46ad8da722c50be621987310ab657ac5b194930c55085e06986790cc609141898217026a0aa20ddcc751e420be478940d382e608f401883cd115a216c4308859048a1f4c3de9185108a020408c834500965c3c68c8bc722f2516c280955306ea1b7406985ad04aa204440a87e90fea080437581470bc204040dd4345855222b443087bd0b86085c37485d90b560c4c39e8da707625914b01961715f50c4e72880031de1085e8428da7042e000c74195031cf1085e78a95031e4107660bc8109019608f410b81d9062619e41ac4313847a01740be85e70c0e10cc12382390062116c456885b048a1f4c68d90650102157c39e847b1abe046408d832b0b2a160c27e8c81083218da0ecc433048e08e411e85c303b219e483a87310d5e156c2ca858316c649e427b848d288a1d2c3d687b107761bea0ecc247047208f4456886110ba09143de885120ca181c23d8571026a369c39e8d1b20ea10cc37485e120da12fc0ec848518620f4a0ecc03b03b1085e0848179019608f410b866320e5085e1238239047a00c4456885b048a1f4c83280810232582c3ed8ad882f30fac08480cb048e05e433c8313068a012c719821700ba5c24b578859230a516c09c963d106e42b210bc24704720914840813507625ae4147821704ba345cb1e918326bd0c4e06586630062091c73f80031e3a554c8af926b00ba4fdca208f9082f30fac08483d5019608f40188247079a22b442d886110b2217443182450fa61ef48c2884510a2420404083130c620d140258bc722f2516c28082ff049a0dd436e80d30b5a0954408882f0fd20804a84805d02f205d40bb849d0dd6131c3f585e10d7e122a1a2c2470e8a38ca189c031019622b442d87d30102091c42c884510c21ef46a78245210210c418983450dd217642d58e7f00063c72189c45b00ba0c4c08d800328823a521a2c68900060d1473f95031ce91a2678e8f1f2a061a2478843eb847a47b2084c0cb07d6042433c87bf0fe709143aa47bf8cc610e484896cf107a2174122845f0a6a170c28790fb1ab504261f580cb115a216c42c883b108a5b3c3df81090c0e38a40018ec925624efc229908a821322b442d883b2d9e042484847c182360172084c8ad10b620ecb67970f02111efe06588ad10b620ecb67823d20cd0fae06582470f7e0fac1d947bf847a091c22d90cb02fe2fb4b67979d0f7e284487247bf9cfe43b45c491248f4f410c203905e8f4716542c18d568f43522402e47558c0e346cb0590848e8b000c769468187161c0a1f5d301014d0f4e57184fe879f133403e9479148211542fe93af04b64e321a2c4cd00fa51e422a9285130217f421492470e225262115c4d1085108663b88a78819708641f594b304320f4c138840701960fac0f094f702324064004942107aa10e422d805d04565cdcb4483fd21ea544429a83cf0232143c154936b210a0d1451f43cfa0b6527c83041e188721f443ea88450e0e20f41f792d32a824b7420a81e105ea158435e94c881970864019843907d6011c1e7973707da43d425984ab01950fae10c83d32842101c719850f1dd508661f58f8907a6086480c83eb0d024a3c70946859c26000c759468184e210e42a28f8908be1a1442c918528b651d409c96971e65) (ReplayFast.packedGroup 6 0x174333849c8b4b137402493870472143c09b8d2907491376024815d0b4a1374113858d2d7e19ac02493872af621648c291d30bb23b2483b94a5024201722ecc439006653e411f84851d8e0bb4a5287c11e7d13760ae8049270e08e426e84e72af6216442284390cd610d4019821529f25b7c39b823f090a15c483f8cf31aa6126c9e344dd8b4a046402493870472143c26e45a580924e1c0ae840f0b4a089c2c696bf09cd16960ae840f05e601249c3908c881f0adc10a866b0cce103a179d4d729ba0004a40415d8092057400182f3014e169484785ad843e509424a805d05f2048484045a582ba0bcc0018049043e10e42d28431284a125402e8ed305f242045bb96af262e04ecaa745a582ba000c17983d3814e423a179c049270e012410f845b05e604641e9922d0dde0174090811b0b4a004487945a58a1e08545048f6a8a2f1bbc02e43d38092087c22d8607245a10d4b0591ad0ae21bbc02e84c70242046c5c68f610eaa19e4b6f42f38092000c179922d07a6145a008d22d043e004228bcefd1e320adc10a86790e623c821e9c83521210bce024821f08b648b421a8d1b235a15c417988350dde017484688350096116cb84908b0bce58841fd899f241e2532179c00320423b220aec51705e605741e985a52102047c090805d2d2a49acaa98f8a8b4b12540248ad52e0603d402e859d82363d2a28bc15d07a641c40ae83d30a2e1672179c15d07a641c4179815d07a642e2179c15d07a60bcc2cec23f21010bce024930d047200e428b8119263a12544dc8ad5056a161cb81971b0192491c07a801d00ba046c74a8c8b08ae0bca28bc04909ca12fe9868495026e26e4b818b3b2b0655fa248cca1265e31fa127d37b093212449e284330b3216720ffcc15238906e609891b3056a03d4ba1415d83fe423c0ff804902ba08e421a858d049e12fc8668d290c0e49a431287290e6e1aac02580490072145c0dc805c8adf047c7bb44bf80921634b6184e6849f012412790cd1a524edc76c424f8092089c62f835d0a1107fe0ae824f0ade07fc876954d009249a401982390b4a12fc02e45a59a7e4fdc18d8f5c8adf197c127c15d0092093c1ae9072849f143c284835d009107fe2e18033009206dc1278d5104ee46343f09185109221640ff4509847e420a0aec15d211e057428490668a2f05f4b84870e8a131284273c23f20ed1286493909083b710d4405415d83b6128485981db094220d4024848d21da057402e84bf2102047c7ae814f2aa6439225fc8350232012407a82b52e065484242955301be20b4872836f20e9057669f88350232012c019823908b64fdcb848f5d21ca134cb4b944702ba0fecb8b93e0894308e428782150e62128462b906f037700cc02481b70375128610a87310a1e20d401984390246419483a8121023e19e402e849da9f2121425f4123842a1cdc398871d0a1e10d402580490cfa545c5e396df0412216c430823f18ae09d42b885a90b8e219c091879719e649e429a979083b71ab411c8049086a143c10a8731093a128469e8ee121d6419483a807d03b6115c2f7860700ba0f1427784e703ee048457b44a18a1e08e402485170a12017411f84a08a2f08fc87e450982e60854398850f0092116c2638b8d056e53dc33f87d31e36216c35b956f22b9131e30384350b4a035a24ec2150e62143c0198439093a419483a8679056e53e4090811f090a017425fd6291e79127610a87310e3a143c024867d2a2e218411f8c5710ce127402e908309433b1c67981da893b07dc2a487ca891b20d408c80330092545c11f885b25ea4202245c0f52de911febce841487d70464a7b43d3a70e01221e7c4352d590eee06f8ac486af52141a2c497285d0cf6b4b958f28450c9e09b89b9056a1cecbf1431b937231fc650970685f7125456a8b7685f3572c09b82b52f6d0bce24a927928f653aa031c07d0862010403142f18ece157a160c4950c96166a12bc3c511bd09561e281f714c5085e39e8137056a0d941b383790645035e303843500fe134c0969697014610a42f7944702de038406b8ce92dea073c100d453038d034eb2c91df01a507c62018a7283b31d5c45840b78a12141405b41bb8cfe093a0dcc0a5091e04cc926417980b203aa0bbc4b514e905d6024845b01d5051e246937a824718242b7410988fe128a080c679245d034e22985330846195a065c83706de04e424d80b7ab56516a024c10101a600ac065845b0b8601642018047009210e405b968903e220ec0848607202e114c9df87c510b2016c22f84b90a6a0f5c9cf92db2879042606980cb0092536405b8f8900ba5a2482e8da7298102de080808308b6032c2e180d300b2100c02481091f125a2402e8335014e048c229810101a601240658439064e13342a780b70cde19e48304123a5b640fa084c45b0196170c0698059080600ac9b294d9009240b496d87a68203034c01580cb26ca22bc05d811929b201240808f8900ba04240a381230d663ad20a3c3350212034c065804900564d9445780bb29b204640808f8900ba048ea3c8eb28213034c21c80cb009200ac9b288af0176536408c81011f120174b4490291d7e1a2c82d97750da6533a080d02d1d86338c7c4968900ba41742a7815708aa527412b83a7076e305a069c1090202034c0a38607009210e480b845306ae))) (q (ReplayFast.packedGroup 6 0x786069808b0872216442283ef0b523e2402e8ec90387034c04580491dd252ac43e8b6529b215bc87941bb81a6423c0c6c08b263e046421c84350e7a05fc383885d08be14d4a9e418581164c7c0698185031a3b648328121023e017443e8f52831b034c273418581164c7c08c80d3087205fc383885d08be14d40c28d3321950616abd84a1055505fe045931f023216c402440d3811600ac0238049036e10e41e680d32eea090c0bf818503c6186420a883910761aa20bfc0d3080e0abc1218ec481a7022c21c80d3010605fc0dd80a70012063497c81c30f8e4b4a0ddc0d3106a0464045802b087206ec42d94b30d9a43d20ddc18d2a9a022c41d80d3106a04640158a61009105fe0158049036e1dec1bb40d3811610e40dd808b02fe09c40f080d3031a42040538121023e017443e954e831b022c41d84150ae210d4a6397910a6a5cdc87a417f81a6022c22d82b7031a05fc04582152f961cc462b82f38cfe199c83942b7887206ee3e3884710b60db4aa0418d81a6116c091817fa10208fc0bf4123907610542b8835a81a7022c069812310861f3ca5992d300ba07e4b5c4123811600acb9d804881a7143c045804708b6058c0bf97cb0cfe0a043cc80d31e3e4b4c87a81190e6a1f1c29a84fb10765952045c3d30022022c041804b0246029c15b818d03760bcc20f865d1c850bce73f82431c8906ee04180a7009600440dd81e2856f022c0418123014e0044318818d03c60adc72186190e12105215bc011048638ca0f1c033009206dc21c88ad29f25b7c42c86bd230a21148c6945b0a020dd40f185b30dda090c40b418d8116020c09180a7002210e4bba848d1c85048e04588350232020c008850f042a10d4398812300125c3c0c68e51023e28246f6418d810600240198011235a13cc39085710cf211fc73c4123842a1cc4287808b002206340918c57056e19fc3338e44856f184c0258033002201240db8439115a53e4b6f88590d7a4614422918d0a02078c2d981bb883e3892091c61304720044091970f1c89063610a8731086a143c309808b00220124318818d18ae06ec66e8e40831b116c0458011042a1cc430982390b86048c1ff907511c619e42f39179093e38fa045c011056e022c22d82f303190ade008804908b612fc26e82b7001238c471a94ab07050ade26e80111c6a198c008850f056e389c090811f00ba37b443e8dda89bb085439b87310e52184c11c84350022012430391ad26ba15c42c296df163237a433c8de4897f0044712850f0022117611f8e268387070c2e9852c87a7004471443278ae2337a0f0c049036e53dc45781e085e7090c367418d82c6379a069d4f70faa1c1c15b8049036e011c45791f905020782008c0d309ba0bcc00884070092063402e80f52782005c207827100d609246a397b0831b0044179840700060634193812102363b9ca5c8f60864f063400882f3080e10e419396af262e04e409d824907a50c9e0c6801105e6101c00182491dcd063606982f304e201ac00884070092087cb5f82b50b021644ae3818d02325f0460080f1137233dc18bc73b0d560b9c18b8364831b0124179821f2b96008c06996bf0b020ad4138806b0022101c0018439026e26e4be080e9031a0c9cb579317027204ec8f28f40864f318c1938efe831b11742a488630ffe06341c68cf70e760d9a104c49516ed034e25f85930a2e034caa8801081a7012c02482f3043e004433789fd2e1e45e45e38209093609342d482490b4a04e4677813b20fa420c0698f3e8b27145c2c945a5a84a01722c9c2f300065ed40084517897e0124179821f05f3125417c44bf85e6012410f845b0a2e164c00882f3097e004417984070092087c30996bf2b9642340d889fd23b204ec63f8f408b27004417984070dfd12fe124978a85e70bcc25f84dd89ca0122179c049097e089c179801109ba03d42c9811904925f04832459385e6164c41a906689bb164c02484bf044e0bcc008805d09ba048408d906519d6572c79e8ced03620c6a26ed76309b9164e02484bf09ca0bcc008861308b61d0226ed4f7015512fe179906f05e600448f58049097e03d409882b5018a125426e44bf85e6164c25f90648b27092400844bf80ba164c17984bf02362b5479e44bf809212fc2c9c2f30b261374864459385e6004421c977520dd137600884392eea02aa207c2b5026254821e9d6971ec10bce121801082bb3a2c0a78ef681ff073c0644011809200440ae83d30b5a0f4c0ae8049043e0bcc2c980fe87a700440ae800307a50576008815d0092116c2d284e5081e046426e90cb02fe00cca7e883b14c2553226ec0490b4a139426e440f80921694272801102ba103c84745a58022057431885a5263a57742ec971f21d117662d2931d02ba18c4aee857100221254859957b10b2211443087bd0cd616ac9e392e3095a2f922d2c01102ba116c26e817f2e1e43a2179c01102ba0bcc85944dd80220574653865e881f116c15b88350cd605fa008c40f0022116c024922d043e4e1c377805d000609c40ae84dd0232048408d85a5284243c22d2c049270e5374b87885b1dce3d4450493a089bb103c024922d270e0574179942109b90046024938708b6004226ec15d05e6423224ec0a10be9103e26e85a520ca01249c3815d20ce10e40198215081e1cc408f812120ea) (q (ReplayFast.packedGroup 6 0x87c01c83a90e1903be01e82b5026203bca8f4289826603d401c84d301465734a2394310841093607a931d092a04cca1281f501890856b2784a3099e13fa108d26b05e907562b88cb081af10d426985ee81130dcc06240258c0e582c01281d527d609c405d801120f6022406b8435235a202c2b885850b2e1ca458c8ef514a63a9a06bc089002200943458ecc8113004483d81d527d6035c0448435235a17ac2b887fd20424222044c60700224fac21a8089235a20e42b884152111035e008907b03aa4fac10a80d704210856008907b27d610d48d6880b0ae208542698129140908560088297082a408441c811f108a4ac47c04211802208443fe87df0fa653dc84441d58c0e582c0ea4211a8b6054400882111fdd075e2a096f08113111404441d580224aca0a8c14303a90096008828903c200940a8821503ae09342699471025257349e484a905860c3417f8f09093e0abc1fd8bbf23924e9c5ab91c10a450c36008823f20f60f3c8508485009600449de884b10a6428c57490a88587134c0db84350c0e49a42c68625058611ec39b87292fd2514a126c1510022093476642afa6f61664b278cb72cd60bfc542424d83ae08540f080110c0e08fc83d873d08f6166414b803325d6093441c4297802244347b7825780960aba10ac02503c200440efcda7252505460128289086a013422b94ef0bde48849e691c509a205440ef85e517060c9c59487611641077e1448025086a17bc26793cd08ae48840a884a5012e077cbae821508fa4f3417a94a505a608ca10ac01107f64e1488641df809a01f421280370b9d00960088fb504ae00940ef81d7042a00443038297061a4dec2cc964f196e11ecb35855f01620f145328a5d0962297a186c01128ae443214bc0111dea3c249bd8599093e14ecb278cb70abe29fa12bc02503ae00448448607086a16ec9bd8599052e11ec058825683af075c0f042ff9e161ba47864215804a0a2400893db2111077e21a85ef09a2133c012801103be32b465597bf1fb1077e0ef84350bde134c008849f0a7650cc7a241df886a181c03e85bb042900960f0843505fe009418681df0366181c21a83d507f6238c2dd801106b2131c0b48a15027a050c74743598066004478493f7098e3e02186c02507aa0fec17f8289086a00442f786b7099e134c25183590bca0c341938c0301620f142af922b172212ac5c943599f4241441888f36804b0bfc1448435004a109466e81df806600447d08ebd27ee515c0ef8f36864f10d42f784d1196e16142cb8b18861b10d42f784d1099e181c23d8d032b810bfe11e81e085eb00ec07a813321f2125498e84a30f450a26008860705ea38f402382ff1f8a05f414490c5086a16ec86d830d21ba4e7481384c71eae561c08d91e885ff004417a8e3d008e181c18690dd086a0a2486283ff273a409c0998d1b20ea1ba419385bb21b6597442793a905fd0c9eb10899e85ff00f4423884f10761f3c193841485130c3421a801105ea38f430392ff204e08d40ba82890f8a2114201965d129a0bfa186c0110c0e582c83d8245086a004417a8cdd204d0bfe2dd90da85eb004430382c9ac164a4a161c6e305ca0b7c36f8cd7058624b2012c6132876009215bc0a3024a4f0a0cdc6c103350abeaa593888513004486e93e91c7909364229569093e428210ac01121410846025801127fa51d47c041e38012443a0f0c01120d5077e2f5905083af00440e1c23d202906ee03f80a3005106363cd8802830b58443284181840640aa05cc0b90bae2d020bfc51d190502c683d81f72e963f12057c1b1007a01f4186977f03ae185c05780b10dad05d671696eb21ba080c813404985b647ec4c44011809200440ba415d80fe028c138805700820ad4248977f0b0e53c2069c5992d8503361218e2481171174712404981a60574309895308b6004404580d302ba090c0c2824902fe0334bef843908c219cc30d802b263e117c0c0805d031a01241d881bb0f8a46148c6908d049a088414441bb88b60044045815d04860614124817f019a10e423086730c3600ac22f818d008e47e402d81f9051609348c687e110925cc20c6d06520ea1cd41fe8a76830b59c4045417f8116057412180bb01a6012421c83cd02fe1f1c3e28707108a2174a7d83ef08c2599c22f849b0b521854412850501563e2402e81851dfa260488d417f82ba184c069817f12a506167648cf7042251da0aec0d3011605740c68185211d06360158047009206dc21c83cd0fa21f543e99185108a0bfc383885b231a0e6c1f791f908c209ec2e680ce830b10d40ae823901a6022c0158047009210e498f8119019a118422f85350302017415481c3030a06340dd81df03c24d749b48221086a4d742c68119057e26b20f0d12308ca44820efc119086a181c8d6880b26ba165c2c287291ada2d9493c80a88377034c33c9092830b10e4230843501a601240c281ba8387107c33f823f094242120ddd0c920ea163423291ad21990616069808b005653649b2867906b24332066c02b008e01240db8439079a216442e9185108a0bfc383918d28b60e6c8fc805b04e6077c06683752a020bd416494d910250576045802b18e2034c045931f030a06ec4a9811901a6022c21c81e108be3e2402e82a903863b9c77f811f0a7a05720e1c049007a1a2ca5592c70385) (ReplayFast.packedGroup 6 0x10d439b9387004a02a42d686290c1217ac6d5862322ee101433740a9804200f49c38025003e02a41f385231b561014636969d0cdd02a601080a90e7a4e1c0129085003e17946d581e303ea0cea0f1d5c3270e007c145840504190096010862d07ce0af42f58347004a078a1a3c5eb0c7d0af6010862d07ce0e9c39e801f007a148c31f907b0c960af41a3464b83c610146364523874e087c2918d15051918fe00f82c7272d18b6010801f2426179425f40a98e7a1ca48f0887b0252134c16f80a88bd7087c2f546239e562c2a291c3a7076e148a2fac3e709e517968fb8ead240d0b1e33c8667058d0086ace8020839719fc0e541e183c241a20e5c669214d067e83d801120f1008619f8021086a072c2f2808f0c32067c5b0801f0b665ba42fa4619886a108c26884cf2b8218920cfc4f7033e13fa2f2c01f0042189c2cb885707f6577433784a0804300842d9d09f002242a2010c021086a007c0ce84b0804306dc00f861311360e8c8e080208adf21dc5c14523843e03cc99f450f8cc219ec870436d8cfe0db433390ea8043148c1ff80208943178400881e2875f128459f807f08510e8e3b1875d059a1a4437b4283acd64dea0e5d5eb05061a6436f86e1086a04d427e81cb042e0684b7a41cb8c4e16641fd801f2bba0d9c25881cb206e45048ae91512aa63c6a141d6c50506143c1d180f3075e5c5c050840e875f143c1d796c505060e8c973862700721664a32450f8c4e143c0e597868a1f5b142e982838c4e007caee85970b320ffc53b8a730506296442b96e90bca19bc9128011229d0a0e3c28282833302540cc84f389e615bc54e8773154113ce5478a8b0ee22a2210cca73043229d21d2c4192c01076622981d8863739f418d420d8b8608321aec4430c7d0c3608d87ec850f341414342d7a38216ca161c78509e5093e964824e83270fdc0c9410f85ae043a14bc63115a50a1e09b83a484b30b6c605421d877a2c32087c2e1021d07be17181ee803f0c341ae801e83df0b7c132826083bb18b40b8419b8b1a181c23d401f83b61cc400f402587fe0d2200fc30d270e184c012865f03b6007c186821d0d09007e0ed8435003e0f9c0ee91ad0c26009432f81db0e7a0c341fd819b0bc2084a0eec435235a076c394801f07561cf416181dd139e1a0a0eec02503b61ca400f83ab0c0e31dc20e830d007a0f9c12c81dd0dde0a1a0eec6130cbe0ffc2f08c7303ba40dcae080a503dd087622b860704be549410e419b8c0e16142cb86230336267c4cd920f0b9625340f58996850f0c3410f8039003e00940ed85710586200c35881d1290e193c344829684b307ac143864e803f007c1ad42378072226c903957d061e01c20c2d62703b5007e30980250cbe076c18686070b0a16642cb86230c96114c0cd807d003e47dc0f5865103ce061410f83ff133e178411b899a803f181c30980250cbe076c311830d0b0a165c325819b003e00f40e8889b0a1e0c3430980250cbe076c30386230b0a165c325819b00fa1664145825907f61862325c02503b6192c342c73d04251a0e8fd86828c97009418685990c96087c145825907f61a12344cd611afa3604654803325991a1610f80030b321862325c30d0b3215c4012864b0d12076c186859907fe0a4c8fb86848d1344b47319135220a1aec7f4464b861a192c01281db23ee166434585e107fe1a160f5866f94e629d42e58a708c97009418685990d160ffc325465f847235ea32bd57d1705192e14582590c3347040ee85e08c2b01747f242c385b60dfc1bd82c28a47226c1fd91c916ae148a2f5c0390e45084e2f5907880cb00e417082cf0426571c032933e8beb0fec26345eb847e41a2010ca77147e29e452c87010ede00822f2ca7714ea29cc3be9133228219f483a4297861a4fac14b45e18012441213ac5e104fe09d44a145e1929209cc4ae45d98bb23bdc7ed813b1ee117660a88ea3027a3a2a141c28320e903ce07980652b8e460a282cbf50a0a2fda2e9c0f50981143e0cd850f11f6237cb1d88fe89cf139c2e987850f162a8a2e9ca650efa299a2d9c89b2392074a280c7830a0116c69508bc91dde1e3455245ad913648d40e945a9999a09cc1408a368a5b14b45178273146d169654e8aa10ed22a7a2c9c76b0d6916465fc8bf70ede2e9a2c0ca5f15121de4547456f8f121ddc552452d850209dc511443988722a3228ec43b008a11fcab145178df61eba287c8df050623ea282c76917f112fe25f85050f161de45524505953a1dd455044e7953e2a743c08a62869329cc4398a6e8673139c1a48b7306722dfa280c7890f1e2ed2279c76b0f062ea2273cb0315da0ccc57541ad834a5c740d644dd8716082a263ca7714ea1da453c433b86760cbcab6433b94760cec52344bf94c629943b88a6883e707cc2eb85d315290d0e1a18a3c89633e7c55344a5ab2a571492f4347880a28fc1a3832f14ee21ec52444a18e320c7224dd6eb1f9112361c5880288ff00bc79c445d90b61f4cac3443995121df45454421932a02521f7c7f90fee1fbc8c2916c837700dc0dd43d38a9214fc89d43a9871e5bca1cdc5772d750abe157901286ef00dca86934686eb15dc3dd8c8886e710fc0198577048a330cb5d436d8cfa321a1acd305204a08fc818430d804a404c303960b004a0aba161d1fb0c9d0abe1229078852f)))) (q (q (ReplayFast.packedGroup 6 0x67429e855f05790436192808f003e199c33c8a572c16109c2fc408f811e4284047810d003e42bc0a0907d0592422a0a0c01f011e0434857873d028226642334141811e422a086c027021a023c0d98fc6821b023c850808f0282007c0868767004e0d2c83e81910a920e4c83e80330242086404041918726152488d846710c61ffc0c84141821a023c013801f1ffa3f6c019843d0cce342c658410d811e009c00f810d028241f410690af05930484107c03305d108361c985492236393c17484670056218c72a87ff00061764b794141803e023c013810d02820834333843d0a92083a15ec73d2bd610d43b384f70a0a2d642c8420d9b6a0a1a0a0cd69050d04367fe8fdb1e4610f433385430066083c0a08a44811f0b24086820d011e009c3b3832b0e860af417883c503ee10d43b3801f033a0c4c5d942f185e2357a15ec08f004e083408682c90656111c3a1906b057a3d12195c01f21c20b0c7c28da51b461d9c94984350e7a0f3c097960b0c4e0cac36893c485875bf48ff9586857b1504b7e84cb027a5a943fb42198fae49240c8d7492de50436013808f041a0b24161801f043241ec15e84350ece007c3a1821920f60e4c2a081212e92157c0ce8ba9162e2cc4086819117160cbc5c042c38432007c83d82bd0e860e4c21a85410ece0bc400f819d17525634598813d1e890af61c98541024253dc3eb92492de604e409e8c2884331d9c00f8541057a1d0c2af84350ece067439e95eb2d86086427b8bfd0da21df41618abb17f50c4e334906a84331d9c10c8bf9071a484cb118afd171e0a2a164c08f21110836013808f1f690756bbb875d0e2610a2047c027011e19fc3b3855f0591023e21d853d004e007c106808f068e00cc0ea831300ba0ba4008812120ca34ac14343138066118a0eac033010610ec29e801f00060c4c1c1805d0a320ba410781211c9207547b14313806610ec7de820f148a048408d83131ed607560ea86ba868f023c106833b087614f40138767003e000c1a38743086a0f021a3cfe11ae6396c015836d1489023e013808f0cce007c7de803306ea10ec29e801f0a1e04841a3450f802243da1bace852d850836013820d06ea1d0c21a853d004e1d9c1e0c01f033a518a1bac53d003e0f041ba44639a823f345228121050e41921e0c033087614f400f8fbd08c6291442d81190242046c41d83c11ed63a1465843c1ad86587c56c437588763f8477e8d7308c6050c98b836d82420a1c879420d803e199c106801121b10d2e2af8d5e841b08343338679004e007c7f08efd219a44840a1834b21e604849a58e5b048a48b4821434b803e35cc1434347917e53da164c53d1511083633c8008804f009c85080270333004484b4027804e08343b3801f03325ddc16441998332009c3348da0804f0d1c0138199041a000c43e90951c5a59fc7a24347a0d608360cc80270ece007c333820d2dd2484c0aa94f507fa2f545eb87811729083610681988677004486141558ec6588c0aa8092863f0d2c1a08792857b007c6d28286833308dc0cc801f057a142215fc1e907810af60cc867f087614f400f9091041f1cf44cc84628333007c853820f003e42440cc801f20e5066621d853d004e000c00f8e35006610d43b3845f10b62174a60883b0e0e4e840ce94ab082a1cdc2b885ad26f24eac0cc84be841f007c83981e38ece007c107402783c6009c11e8767202a34040104027804e078c8354237803e429a112c269146d078e01387670c2608e401081e320da08f480b421997f25ba45d341e3803e009c3b38613047200840f187430cce10d43b3819d1541078e80e81e3047a4334982873d026a20b4b0584851611078e11e8ee4838347045c28b6903823022013c01f0432009c83d82450ece09c405d8021202a009e01385c30012007c10c876704e202ec010943c804f007c10c876704e202ec0108027044a078c80b8237215600ccbd29366846f3c4c1b9915a83c700cc11b8219203219e40f194c0844b007c3b382710176008421a82bf04320b1c112907d048a405a11bc3750011089600f94c10e8610145ec4027a116009c10c8237044a0af215fd7770eba484ca9842bd848a43ca11bd043044b199c0f1c74303c5009e01382c71caa3bdc88b831f207d08663b3820f8e7a582c09a83b12c065ddc9d384b0804f0b1c10782190e86009c1228e471dce0c7c8784027887614f48178e1900561184522886106960d0401342199cb63bf4821831f2241083e21a87670e7a582cb6183b12eee019c36284b083c7078c550420d8cce36820f1c7672dd21d749099623266a1a442739235052102a6ab188752a15023e00f86672121008601085b2804b004484f4021815200e4012801f0042484c0f180f50e521cf409990f9011e5704445408f811e12fa0fad213097d078e0f181f5044e24ec9d3865683eb47dc11b41e38072163490a9207113615ba0e5c6090b8106c61b6850f214502a601280210e7a315c01e813300421cdc39e8729004a007c134921303ea078c2c6820d2f0602a404793c50d5606c422c81cb1522067c47d820f09de2cdc0d6420d841a12fa0f1d3870e6e078c37a84be841b16a4112893a83eb00940f041e387ce101410c40a9826643e4052848f166e0322012c0250b1a088469282bf1116529c099803d166e43e2012c021003e) (q (ReplayFast.packedGroup 6 0x1816302840e8c5f1cc41de8c7b0f6a230c14585971aba1bea311c55b15e60ef4bc946058c0a116c125460588b603ac2fdc01124dd16be17097188b4b5e14a97459b83f20be22bac13715b115be2fd86630cf23c822a1d31320310d8e1c296450e660d8a29ec49505d914160a88d12897b1254ab3443381da3f2a20fc0111c550ed60a8843284831c5c12043af863a1c5c1d7432ba546467a189c03f2cbe2c942c58402820f1fe43fd87ef0e0e51ac08342ff803e0f8217ac01121390afe0fc97c0850700447a1426d803e4242120c719085108e615a8c012e52511cae38ce905cd077e398855b092a5e020d0c43b0c4505564cc94dc821b103c84440d383fa0caa03bd18728a9009e11f92b880030004834801120d6000601381df021a01345c1807727b600043b38283279a007c0aa84bf01a60afa086c0770342077c9e68001021a4f34008823d2091077e0ef81a1046f004476541df80ee007c0008767004e4f6c0d881a10022020c11c41a180ee009c9c38077004e4f6c01d80010ece2bd40ef801f036208dc02693cd02aa13cc2d284bf0e7a273c0d093d300e108de01d8af505fe2a720efc077004e08dc9ed90952356428a013c0770002009c0ef80111b4e084a0efc00100ee077c013423984d228dc7658251213901de11c807707c108e603b90a4842b2d5ca30407780020854120807700761d9c11c84e515ea0bd210ac077007600043b3823909ca2bd412090dd0cda434437484312da204d413688db21b6085432a426d9a6233ac396859a84830904000807700761d9c11c84e515ea09b2120c001047201dc272803b0ece2bd412042f58ce6004454e86e921a909b633a8011153a1ba484c42418cea2a7437490a2847308e412182470a7908e6121906a845f1ba42ba8c0682072c7411240778a0a01dc2b7807720ce5b7403b94350a0a08bc00081030a8600cc3398ee10ae63072081c103045f089c2e996d082070c4c83740778486423c03b82430a0a0004019867f0a86307c242823f01ea5c0c84040778a0a004430240258a861ba42d7810080030bd401282f50a1e0004935810280030bd40818555045e184c11c801f279a01dc1da82410cd60944abd841f2f8e216c00081390fa65d64040811915e509060089395221101de08180f5006e0bd40088555003e4f341fd84bd076a54bc42c9185048246a4128804316da01dc90d826d071253a225ec66b0cfa44fa1dac011272a3bca120c0110bf24422117c22f0a1e0bd2117c24105ea040c117801104864512120c3b505ea0904008914484830ed41209084876b040c2aa82f5047e420433b80f513da2a2425e84b3097229cc54e8a8314f618bcb0392aa85eb41ac8548103252608be2aa83b501ea482a0fdc66503f5040e11785190c6e184c11c8011263a03d49c3849502660bd406282d30dbe363c0818a4e8c6f1464117931d01ea4e1c24a90350266165410880c505a61b7c6d4810323e118b641c918528a908be1178011210e08bc28c85f90022363c1438c568c4710fc62c45f98ab643ea2fac7310c324f22117c5190bea17e4026807d006e03d46e892ad026643e42e785f10946526c6d48af103464d1c0f4822e8bf35d6c2fac519215241ac00f855b0e6217d476690a10ab610d439896b516c6070c844843504a23d1468093d10c325eca2facdfb222517aea8794dc8bcb0dfca0745ad9dba05147ab459189a6235c2428427825a109a2c0d0df0adf004486b4541805e4ffa19dc33b218914f600890248a47008c0ee45198a0a0f9c287c01120d114161f3906a81ff00ec98e9441092a04b405180fe88cf05a42ec8a1a88c7028cbbf831a8867375c09e8dd4823b14ec08e43ef89a604bcb4b944718765bd208ec449099604741f7927c884f4c84a23971b02dd062e220818a881f0044843420d8796083499e437f8f6a0dfc3d643e784865c841f0c01121350f062ad8a88874750e49ac4391896a2ef21bac91b2e8e0322081c55b0e6a040a1b6c49f15962fbc25d8bde868f1a54b1b432f8a762f12195d4d527b10c4e21f977485e7125c247863685e34284008913a8333066485042e984d22dba106c7e710a9078e07a840e828f09c402b930d028d050604793b50ece007c0f181b1028206463a181908283078c0868539003e453c87087670362023c0a0873d20f60e445d383e72a75078e00f876703c6484c29c820c828f10cc2cc814728b908362fa858083c7007c106874303c6064629c819083c70834047827100ae04343b3801f0cc2366c174966b0a722bf4b7481e285d310ccad19448841b08dc086c08f276a007c3b3820d242604346d08011003e1d9c106810d0e6e1bd4984913e841b023c10682bd8b16189a106c01f021a1d9c15e82190b4905063b38bf7032205043b4820d17e90436086801f05e508365b088570b2a5122086c08f276a04343a1820c8593166452742bd811e10cc3b3966b238255ac20183e083231d9c5fc96e924260642106c6670ece007c10692131541083600f86670ece08345508219add2139a106c3a3154105063b3820c821b04342e18140841b16440c8c3a315f904360c8808f021a1d9c00f8141041a1cdc37a9308841b189c2cc94c0832319e40c8808e83c72a3c3b58a8c83234ed400f90b48283023c9da801f002244fa086c1e3021a023c2198767003e) (ReplayFast.packedGroup 6 0x44422d80d10002007c13691210cf24bcc894426d8222198c84640318062116c06880010b86020c004845b01a2000468885d4811300cc21f808307360022018c03107c254bc42d87d3087e09b401994f92d7653dc242857102320224313426d8222116c13683e080631174018425d80120002018c45b01a2000404180310b8e10fc019845b01a2000404183e120325aaca6e94f9087615c442d848502324e84044d6c301a203d4044825c80631784018843f078214dc52281190222116c068800107c2007c2ea909307621cf41b196032c2e12c229bc45b01a200041f08535026a091448c43c182220f0429b908a8bc30f8421a811108b6007c81f90190a6e54cc430885910ba219c4138851078241143a186e92a161e443ca8f330e3a0e3426981292d6a13fc242966b1ab22a9407495590345171e5f6800888bb020c266854f0b8e11722eac111287911761f084350222116c068800100220fecafb845d14ea1784374910a8b8f116c0688001077a32ba1f0c3e104860bfc068845b286a171c00884071db5118e03f84628b8f171c00895a68b8f020c05382fe847304ac11c4461899611822d2c21f04bb0444068845b0ddd096612e82590ea515be0888fb089b30444833440f826e5faa17fc111081d0b060008fac846f04dc160411188b608dc17f8110846f090c00890690222116c00f83e109b2034410f82f9046d136622d8111003e17ea11bc011046d107e10f95e482230bd400881108423000c6d383b12d2a084417282df02e25742088c111270e0abc24a85748223426cad3811100ba17ec068821f2849044684d811101a2087c17c8237849241e2088c0d10006197421e80d1048e3aeca20952f02223cd2109c6631f71034606886048203136421440d181a2090c20f40d18ade040406881010426116c1388163046d01deac3813b00ed15be71982138022084c7154561933255ea2a4c7431471147600f909c84e709cc23242138202004422d801f213a0044138802f087a19acabd8a3329f2216c11e8571090a1f4c98f811904261ce480945118e7a142223fd39521790346017843f04ee54bc364885904e6034213bc27705021f7491b446588ca180c41286430c821c142b0868c88cb1b6436d864482ab05540044135826a1cf4b0195cf017a50fa230c6012762542a1c3c4d3025a0e1a010d59d0e62008222ec0092f2254e220fc101083d10ee2f5800887a7050c29f80332b124b3498b82c78ae204843e1420fa0ca5b440908fca8343316c69a956319010406080845b0a32040422d801f041e068430283d5058e023c83a434982421cf48324331a89a1082107c45b003e004408090d906620404302820f005e3eb4a588ec4841f040419886050022370c02e8f55272a046c1079074866304043028da720ca133421a845b003e331c099814f090a4f24ad69075107a21742328f5f0507047c91541a1887a10ec873410182021814017845b0342007c21a828306620044432834907a6117c42d87d310760f5c1ec84850ae253dcac381212d862ddc7b1434988b6007c43282c686831f4c41d94f707b204842b896c321090cc6141805d002217e422d83d5011e427a18fc25b29d90bde8028bed1f550b1e3988d0921f50a0e163845b003e370c2a28011213a10f4141845d08bd0b1e266843508b6007c02e89810bfa153c5209285244e13dc12d948523cd0686302840707c10406302845b017604040538009003e068416382f706820c7c757956f10b61f4ca7b93a102421cf4778431f814e00241a0845b003e068421a802f2d565374331857110b62184a7c87d310ce1214a7b8c7b27421cf4198831f1ed204845bb8e88863f3ac47508743063d0cc629f83308683116c00f8ea91e26537442d87d329ee4e84090873d20f90bde017804508fe4aa4512813907b215c463d82f72d2e141217bc45b003e0d047fe91632f0a0bda1a0c5a51f6d0b1e22d80a7003e068400485c3002217e41a4856f08c2216c43087d32742219ca7b8f01014e1cf438e80090b86116c00f85f90ade0b1c7908ef1004b0d0401242c788b6029c00f85f90e3a00242e1856f002214dc1638f06869300241a4851d08b6029c00f81a1008a11fc9548139131e56a42fc85c307aa1014288802126723cea288c5c308b6007c01783cb2d565374331854910b62164364855b27421754909962717b6144431d97dc869300241a480a68a9310d401796ab29ba15c442d94c72f210d262e1845b003e0f5420290af0b8600bcb5594dd0cc615c442d86c918f64e842ea962714e90b1e37487430f210406302802f08b6029c004801f272a170c163856f02020d247578f210a920bdc60f885b090a1f4c17695871d2d0d262e1939508b6007c01783d52d56537442d93a12c4e101453a85d50b8e28a411d8a7082034e5421a845b003e13342a7979110b653740808f20858f0024053939508b6007c01783d52b520b1c51283d90caa00bc1ec85710b860f5422d84050ca20b5c1a44651805e52c43284655887e01142e1845b0b4a198caea85d51f2e101416b8a74858f002421f85c3014e4e5421a845b003e13341ea854f2f22216ca6e8461058e42f2328d0032d9a3ea20d5c1ab04dd192e1e285b0858310c4160463f826a5a6a088c11b02210e465ea8391157d18de09a83b10a9e52722d2c6630b49))) (q (ReplayFast.packedGroup 6 0x1a32108c431092a331cb4a81df048e1aa42fd82570d5d077e1e985eb04ae11fa0aac431092a10f436986b509b204cc663969524f20f3427c867d0baa05542ad843e81530844109802b086212542258cc72d2a02a4123877303be1dd42d982eb0c051dd624a8431198e06623b9c6b70d525ebc2fd40a9ad2a12542188cc7026600fc1e985eb028a22e407480c3018a246cb0b8ac50a6a156c054839a842309c405d82130ee6069c108824c8ee718c40d384950862331c099931d284a03d41268459169e4984ae7955b26be0ec40ea8535057257442cf81390aca13bc21484b10992116c9ad82f08edf431c64e90c28ed3408c12190408eab1ab4042810c8ea75bac498474b9c7638fc12b8dee8e8b38541218e20865b0cb448347418e8627ca39cc2470cf11cce8658d4921ad1cae32191ab0c291c9e0048fdc8cd719ac04286b68e47583409f4721885e007a38fc44f003d1c660c78e248e2f4094a2b9028805b069c30180ed005a1c3e09d94ac8e130114384470d8aae1cc463d97450b2e182c2f28b4f0df60c247564709a3224cf206ac0d501f91c16258834321090a165b68b33050a2daa380c21f00720fe4b6996a900a2027a37fc4d3084d1bd62a58b70813f0aec187809e8dcf3f0c12b8fc68223044429544c3877a4d7c39381a901d2534426186e70f6516b6aa591d2843b4e0439885ed0439004600885ac82eb00440ba40b1802202c20e1c011038505b6008816c865b004419646ef80224aca376c0112c591bae00895348dbb004462046db8022454a36cc011229d1b5e0088d988da7004462146d180223212367c0111b3d1b360088d7a8d9300447fa46bf802236a235ec0111b491aee0088d948d6f00448a646b5802239ba359c01120a51abe008912e8d5b004485246a980224522348c01122a91a360088ff28d1700448704689802234ba342c0111a591a0e0088d308cff00447f7467d802239aa33cc011222119de00891008ce70044886466f80224452335c011221d199e0088fd88cc700446b1465f8022359232ec0112225195e008914a8cab004473846518022455a322c01121b5190e0088fc48c8300447fb463b8022340a302c0111edd180e0088f448bf700447c145f980223e122f5c0111e6d17860088f868bab00446fb45c780223dea2d3c0111ead169600890dc8b23004473645738022451a2b7c0111fe115860088d9a8a8b004484a45438022428a29fc0111d9914de00890a68a3b0044898450f802244aa26cc0111cbd11fe008904688c30044896445f8022434222ec0111af9116e0089132887f0044739443d8022383221dc0111c790f86008903c87a7004482843c18022409a1cdc01120ad0dce0088e1c86e300447d04363802240521a4c01120a90d060088cd4866f004466b42ff87f215642378133006e03d497897d52d52003cb1a80c085ef4c641fa95dd14e10bd673d8a2d1e2d0836017933d0fbe20ec9a4820c85d714e4054426d8dd2127c54241538ae6054a12ac53914d9084e0088fb483cb087c0e9d4250ddd069e0088e2c82ab112c0aa4153879618040a991bc82ab14e42304153908220e444688232fa613240d3411193ba14a2081c409017d03462ac84752f5612542004089a792106492c405d82660172012c54b085a113426695ed0a52054c91392470c7e32d4a0c40118022040c044801105fe0344012800307c21a142b0408982220bfc0688025000610f4044411188b60344012800300020dc2012c011004a3b2a081c45b0a3a0f82044c03307c2151422f885b0fa64e841a4808080bb094c9784031826603d400192f1034a0e9c0b8402588b60f8400f82f501a20094018822707c21634008805d047e5afc83c405d80ba143a018c05d00620224019843f022219ac2a2957b0206550a088c11100ba004486a411180ba00c404480330cc65374b55810390b615c40b983e127425b0c398825481130444846866300ba020c22d83e1003e0444081405d81060d8c17f808300120bfc01983e1004a034410f845b003e5aac2b8962503a6169cb0b8b0a8063017401283e101a2116c000801f03ca1692012c089047a084c012843f02aa0224018867f05d609b4b96853f0a0605cc041845b07c2007c06885911e750bae22d83e1003e08f4831426d84260554044823d08b60f8400f939520b902261368155011109b622d83e1004a10fc088821304da023c2a2803307c2117c42d93a10e620d02136c1550062020c22d83e1003e002433c847e8427116c1f0801f022242440aac155042600c43358025087e0f8413683d320d909b6018866b02aa1362109c0310cce19ac1f0815520ea4e54018866b09b10556018866301060baa044c3e10022116c00f90d8806300c401983e1002210fcb5d8a4d055d00c61f0811119ee0a1ca1e402588b60f8400f8031004a022419b81b31f990226041826d06d200c422d83e1003e3ef40188213004b09b4012808907c254bc42d904b260902261368089004b00c401281b31f310096136808306d200c4136808308b60f8400f8fa9203210ec01996ab0ae2055463d96c30e3a0bdc0128f9a84db15bc018c08308b60344000803104da0d8e2e182eb80120bfa136c26d06c6116c068800101060f8400f82eb001217e433c83731ba60a1a175c08305d50d8e22d83e1003e17e42a1426d87c2) (q (ReplayFast.packedGroup 6 0xd020a7c1730106079400782ef029d07c62528083096a020c05381f0896b170c00481e0894b05cc04181e502190bbe041817305dd062e1e6818a8933156c38544938e3e17420aacb5702a903fe03f80fe8283140c0a043a588460e92232c4310979043e167810e88b3136cacd443f91ee007a21cc7210bdd107e904801e8547462c00f428389262b720a9c2a3094902be34d80ae829f107c0db844b087e154c21c814f1c8234ec69b842d099a5e44a37414f8872154c712814f02a63cf42668da71fa64194242828282a7112c099815320e110fe20f80330896101421f843b0b4a153c0999679068220ec21a91bd0b0110fe3188009014e053c30184cd0a9e369c3178133033e0b5c2d9811f11cd107e086844d080249ca177c1e5001e10fc177841f04bb170c12e42ef8d1e000432f82ee887f0794007929d04d510e61a680a6883f0fe4a41426babde00020f2c00f03ca09ac9359387008210fc20f855923b6133c5f184a3087110fe05d841d8ab22c44372841c8873107c128844b0ab2125458886df048622444838c48883f0fd492d801703c6009a20ec55924aa125458886df186234d4695889100563012135c1e504d6003a1e4d66b238255221acc44b06b10a5e330829684d74adc13580d087772b1406f80c686b329c453a8a6b14f212d431e890684ff484c3ae871309ed079600781e504fd07c61f380010b4a160432c81f084ff000407541e5801e505400781e5127d09ae1fa841e845f438c09f90d2845b05541dd80c2804b08f4012802b0ea5086e33086e90e862a74a7a8aa0841b165424c965e83bb13cc9098438834316ac9ea8bd3096a2af2067ca9d2c4e2a7a05bc43b04861ad2054c5c3080602a203dc04b26c6002200ac61703ba068a007c00f002a02dc03d8358816f01ecb2985c3037d027e01b96d3045a0fe4028809f00f101eeb2985c300f602dc10680cf043628b48348a2d08964e2c66d92a902725a5c0d082872609033e0158559089609ac08280cf04a24cf449889070fbe1f9441d93a110ce4b7438e873d0e620a0413f822f18ad033e2168ccb204a033c66d979109a60ada135d023207616b481f8da7047e40ba106c07b016e156409996530b86083451691ec843728b4833420d805610b4225876907964034128933d126208343ef87e519b220ec449841525ba0a0407bc4870912119205bc2ff1c2608f417f8e2480f7156409996530b8618c4138807b01764a74bd5925901ee1214247964f08320024bea826b016e188c9ef8729242613cc6bb910b223a486412b8cb11e9d02de225802b2cf202dc1239119220e127c6028a7f01d214e49af9126816f410481d903f0436127c05b8a7e84d718c472a8e530096127c9de884b10a6130c72e921319350056007801504d60d667cb823d1f590bae80082431f9109ae1358fb91f2e063c7d9426b84d61c9c7cb82eb2d9e20e4422813f1f650bae7d8826ba4aa381200ac00f002a09ac175802b06b21d4c83795a920cd0d66015875320190d4e2699791108d0bae13582eb06a60d6411e8e2486b315640998631006e03d497890f9034a02241c6813902aa4a7425196e9158a121411e8229a0ea1dbc96e88411072219c422882706b2438c11490d486b31984374813f21a61d0c29c879486a740647098559026600dc07a92f121f2069409c83532356515481d87df20960d621a9c0890ab218c48129075253a128cb748c9d20510bae13582eb253a08f41a990e321d243242bc90d486a7091c39942eb8e8a1564099803701ea4bc40d28ac106fa496494e8419083a5f541a996350c66148c060426b8ab204cc01f849525b64c7492a969524d6476cb07930717c609ac0158753056e0bd40c782eb1a564e6a17ad0e321aa095c7ad42eb831e091c86b42b7a04a3cc412b902884d749542ac8495004a09aca1f930484d74954012926b2d2a1d2c12182f5026b46ac7324025a03238548d58e1a802b1564099844b002a00c40128135014e09aa09ac0a7208251641d895cf035203a409c80108063156409980f7069a343409a803701ea01740d282b705ca0b7c0b84025804a00540538e28804b156409980f7006e03d402e935f2b9e0adc17286e1004a00c200ac4952f55004601594ac801f084c00780110266005410882eb145a07821a0c02b099a153cbc8967885d70844015844b07820cdc1a083e104a24cf412189070fbe1f94359893110764e844338af325ba1c741cd828104fe08be25d84b90f2d084600081a6802b003c00885c300120432007c011001e016420280a9002a0dc42b795a90ccd02a60ba93a2802b112c1b18015045e128401582032b52555409c86eb2d2e181200ac0a70e71003e109801105d609c405d80a9034e04cc31880f526be0554108822f086a04cc07a935f02aa00dc87c83fb08b2128c92d800f1572005406184df085218ec4d6422f9b4e09140cf42118cd60f24053866f0cf219841174155913659ac06240a9826618c480c8373066e00dc07a805d05de094c87c935f07a6068c1cd955917761ba43a18a8713e62a94257966b14f9004698e80a900224a3c9da857f0b1e05541088371145a190a0aac6dd02a900460548431092a112c21f8059005605d43a995550c86331cb4a80110c8910fe05482eb0e5615ba175c001087608f41b940a981524ed41088371048e) (ReplayFast.packedGroup 6 0x53e015844b26e904fe04185c3001204fca67943d19ee0a1c847413f827e594c9da86ac827f594c376407b80b201ec039408580e6069c03dc0830c6201e6138806b010901ce318807900f6027c03980832ca6040e0048e2880f701e40398e3124aa020c5e7407980e6150c0d3808300124a3c0864073820601e4039813f0fb20194041814f0aee01ec8108cfd02420a1c83c414fa10e0ab4032413f820601e40398065027e053c2b89011082a40843ec883902422114819414f80ca01cc03c8103027e32c415795fd1e5d04fe21785c30e7a5b0c80880672bd615c48df410380e601e4081854500964d8c08641038206067c39e83e108fe4e84423813e82070194090824507c211fc39194f680f301cc03c9255092a0bb4056c0651c5657f46f640798b864b6c20194410a8a0194afe860280e701cc04180a7076501ce032810300e60534afe813f109e1f9ca2d81392d2e37ac1238dfc80e700fc2e1863126320e5c1fa83472bba4d142b380ad00f201cc0b88b4f197a068484d40ad87ea0e5c2e180ad2bfe053c471861e82e319645394103820651040328171048e1abcafe85fa82e3019423f95fd0bd5057688394572231053e1fa85c314522ee417b414d9cca091c70d41038d6a091c1b94065804201940818131810606fa081c1030106003c01e806500423ec42e1802b00b218c420092c71f66466c8d088470c3a147a081c63101060084007827101763814042c03d043e0212032c083001e09c405d802100ca10ac0818c97123d040e041800f00ca4adc0108fb90206020c00780211f7600ac7d982492342166c7d74125867e16649bd81472d8631ec27582d305be1b7c3708cc1078616c2081c0211c0a495403240f782ba5bd4079c2e505a603f2055c46915110216149828d06f6357413782e30606571a032c021042501468d5908c80430214055842f0042020c0b98065020a003c0db8613029e112c2ac805101ee02ec099906d19da17d483a906902060d62028c14f00a238bc07985ad1c5503ce02880211c4902ae010808302e601440428065020a003c0db8613034e03dc0f0402180a2020c0b9800f03ca0214055802081df10bc8c74021810605cc0288085001e04cc15482710176053c010815503ca10142508a750dd216ca028c051010a05cc041800f01de047c318814f007201940f2855901ea04cc97890f9034a02241c696e9094604e4116848525ba18b4114405182e6020c0078631043e570c14683a72782014413740ef80ca05cc041800f03ca0974135406582e6020c00781e5010a019425284c3015603bc0b98083001e02142c6863103ca2c74b6180f3024a4eb43f088492cba08fc8774125847e391a079ce3921865cac9d640ef810a05cc04181e5001e019425284c3015618c4041817303ca2c74077802b275a1f84424965d01e6343c88240f3810605cc0f290c281df020c0b981e51cae38e48d58e52815710bc8c78d0c80cb05cc041800f03ca02140a78065015603cc07a81250916078c15a80ef0372130409882a5014a571c2c2859704460c5c0a2c699042d049607a8083029a156409981a50112240c0d6411faf420fe42c682272b7249b4595893b038d03ce318842f007246dc10f8125291a4b1cae1819d27824bbc6b08d6d181a35da055c06502e6020c00781e50cc609dc000406582e6020c00781e5029e18c46b486731ace15648818065218e46acbca911680cb156410f8293051a0e9c0798065035502160b8808502e6020c00781b701560f2c0f8814f089600cc12a811f028a011407b933d05360a74b514145810a05c4719411f8106029c7218559085a04cc08f8f5d09a65e44bcb90d6823f0114019814527ea0044aaa811f01d207e4be0908084ab020c73a8dad01ee029c872417184aa07c404281730106003c055814f08de05c42d6909a82e3020c05d8d3f0ab2435c9588847107603d4099828925e24b740d2837d090a5c6c0b8446f83e202ac0a790e50ab210b489b91d323561f7c8ac979107f211ba12ac083014e02aa042c08504860954055860103e2112c2ac842d026641a41acc3cb2562211c41d8825262a4b7212ac243029e41b2110d2b11ea9021604280ab82e6020c0f2908f0156090c0b9808303ca419a055c1f102e6020c00780ab04425ae40a78255291a156412490850cb614e45444255849241f20c8c631032102ae0f884c3010605cc00781e50156053c31884012f32136c16b8255093e00f409882b5258e59141ba835927aa395a12ac4012f32095488544db83e202ac20097990492421412ac55904a9049610f80392f420fe4b6996cb24da0144bfa82ba815705cc04181e5211e05cc04181e50156020c0b981e503e204946b784d98ab20172092c1730106003c10f85d3010605cc0f8800f03ca18c412490ef0e0243c4b2881f1098605cc041800f0072132426584d901ea0494a1180a301825f549af835489b305cc04181e51e81130e0b9808303ca053c84541f187ce07c225ec1e107b3020c05342778cbe0a2402e86050a6a0f9433b40f780660f2c128844b267a343c13b87df0fca20ec44983d901ee4b7225accdb20d10d060198553099a10b409997910f8e016c8fc954d057f03a415f414f829e0bbe2269258829f053c1f3823f1b4e067a0a7c2ef089612940f8814f01060da421d84350266))))) (q (q (q (ReplayFast.packedGroup 6 0x450c076802b02164f94bd6915e8227134c03f8b1f2acd040603b802d2ca63964883802b2e4e4b44bd6911880f71114af44077805a01dc019810100f6044c08d972d27ee4f8c86a842d001e434c2a5808521b1044e016807700f6044cb688f3d010612d41f74113848e1c5c66d9024820301dc01683d91c4a044c2668100822710b402296d50f8e5e442a581018a8241b203dc3d900ef00b403b807b0202044c09d811b089e020c216929d08e605a423389f509e2186c50f4113820201dc7a04101805a01ecb25802d00ee1254080811b016e125471594571b2e0a6471741019bda03b401580b7021604640a48f4680f701dc03d80f7801e424203dc07b005a003c24a8249020203dc14c90828203003c29d94571efe399c076830c81ef3e3489c8e7700564fda06ec11b016f00ac38a408587f2545203bc02d010a01dc035844f006e028c03f8083016e04ac21694232d2e134c94e8315187605bc21486d521f20b9493f40b7885a0e1a042c077005a003c92a909080f74954016407780fe00b403d8085089e01dc05b8d2901b902de56a96d080ef01ec03b9370810b003c03d8077219901ee016807b016e021206ec42d09a60e1c18d860d085102de2278083085a0e1c94e83ee810b003c848842b01ee082203dc3b300ef00b4039c42b05f50196b6a92c12b0d00b625e802c809f0fb44258853098900b6356802d0dda04340f0821f04920be40cf402d805a03ac086402d8dda1ab2012cad5070d008629b800f801e008403d400f80ca009401680210c62020c039825100ee09a40078603085e08fc79f873d026e1bd40b48f470286283a007c02500e6020c1288065001e00b4010807f014602140958ca1016e037401b84d32d2e357ca23854b187605bc06082e1009e004cb6140dd8c6209a46af85570a961d7471b85491c5d02de09593311942028c03f81a70c76134c1e7803729fe4fcca23848f0d564b9c3a496c2810b028c318808304d20944042842f016e134cb4b812d070e2ddca29944709fa1134234848106ee05ba05bce27025a04844fc4085833e0484a7b87d1230a5d24a2a407380ca00940168021010a01cc05b81e1085e1cf409b86f51e7a5cb483640b78106028c09594ff03c210bc09584d32d2e357c39e94470aae152c83a80dd078e49ec2584073804a00cc01680731e7a4fdc8344073804a00b4832812129ee1f448c296970272516c8344065804a019403b8073001e02dc7a584d3025a33fc0138e331a2e08e205bcc1300c901ce1218065805a41c4039842d010a00b40be8ceb016e11342a584cd085248340328119023604840a490651e7a0bcc05194470ada53fc97381ba80cb00b405b807300ca121414c91ea816f00b405b811b02424194bb7802d0042020c1f78f3c816f020c0128601010a0f2c0168021089653dc3e88845104613240328485084e41b4b96822080cb48ac012405187f211b2012c0b702020194089802500a2019408980b70202421c012d38724aa00b40124113820202dc032800f0de6044c2c68135044e0fe4b5f81150a76050cbcf87e324920ea483b41358de638a2089c0b702021bcc0894115ac72422a089c79d00c9040603280b7021a18c401682510226003c08093db022a08fc0cf4115822a46ac22e86cd10bd045636b856110bd044e08a88d282034e1c9da81750b2208d43328a2e816f02dc03281010486423a080c101256e090c92a800f026a39ea080d65324aa090c0078e7b2356053205bc065021a00b400780b701060944318810109ca089431881fa820300b419a4065805a01940399067007e596c92a9387005a003c70a8e410e3238ea056c44d02010216016800f1c490196016800f010a0194016800f24aa3892042c63108760cec2c0928f263a16940b695dd0cb22a62007c021001e01ee0898084801f003c02296d50f8e20ec3e9870900f600b4a7b82c7082901ee03d80ad022700840d940ad804201ec042c02d1f5901ee00780452daa1f1c41d87d3005e112c07694ad027604e42a08709005a008401794f70232083c0898a612db901ce01681e0801f00b4010807b010a003c0d98fc0801f020c007938700e5021603d802d010600ac225863101da4f9408589070f8a2c74225890704a200b4b298845010a36f48344085805a08ba03dc02b005a008403d86430cce090c687868d276a15ba03dc02d0896020c076832c80e7020c00792b7005600b401082eb1a1e3eb2032d067005b0214216807b00e602b401680650042020c71480a70fb2020c09f828707de051209fc13f09a604b4051838728a64dda09fce2f2e5a37b2056c07300f630bc09f843104e2015c0168495263a161c056849116ed053e0598c36827f00b4039807b010a4adc7184085810a01ce03280ed0056112c03993e5021652b43e38139027604fc21681711e8235547a3413fad2e180a039c06501da00ac225807327ca52b43e2813b108a466c0a78f4280e70194016941501da00ac2259375035500b60328073005603b4016810b027e4f9480b90110e360d8a016c07300ca03b4015802d027e4f9408587c5202e36f4809413f80e60194076813f0056112c0d081ab031e52b409d8f42835703b47a4813b002100b60d5806500f6112c35683630a7a00b20d5c07300ca03b4015844b0342091c3878f2e834301cc0b8c06501da) (q (ReplayFast.packedGroup 6 0x2dc007813b010605a408e81dd021607f40768115018107f6007813b1eee442488d945b10ea17220eec1ab02870fe4007813b1429047600780b7005a004c0418169023a050c0d5842f027607742179381083611ca0a1c00f016e00b4009808302d204740a181aa83bb06e44668a1b03ba28840ea9213038d07763b8876b143a589c50f41ad8356003c0a1c13b0aae5b0c0dc814302420e4c4fa8a1309e2472c0dd411d835a15c40168013016e06ac217800f03ba0474398873d033a470432581b8823b003c27b84fd090a046409b83db02863ddc866811d223507760d5800f010607f48e081b90a8e07720fec42f0e1a1cc460d84f70bca1b1c56686fb1aba0ee20d5c00f0355079600780b70026038609d800f021603b4008844501c106b600780b7002604ec0418169035a28520f1c00f002602dc2ab81aa835b003c00980b7035604ec0418169005a11a42ab91c10372233431081ba835717e432e972d0cad02de01680b7083d059e00f842f124e13dcac286b1077502de05b802d0a96007a05bc02d016e107a080c01f0de60834303844f2a4a10bc98e84950b0649e427b873102cd02de01680b70106004c0b4801f0de6113c303931d0aae040205bc02d083e00b40fe802d03c6020c00981690c0e06ac0d6960b0a82079405b420f88020a8a104c01f089e181c0b381da83c700b400f842f0c0e078c2a589110b750806217949483fb13c40ed41fb889e495a0f1c1e3005907c630387312e890796090907c83c7007c227860719f206fe92b81db02ce0d6a0ddca1b143e1df450e4189803e32dc39885572eda0f7427d416f885e227a0b3cc770092200a080cc77009204044668492829b31dc3b083a505b647ea085c00f1cee515c7334013802614f401640e19cce042c89c404b85b20b540b78f64802700b40b38013009610bc070844d0a96357c1c340e1ad2e04e4041812d2662003c0b38013005a012c2178a0b05ca02b421b80e12212446cb398e5a81c3003c01980c128ae376473b40c1801e399c2a09138815b134c03f8429068a0bb2025c02d001e197432a9593016e1f1c09093a10e7a067a009c16700fe00b4007808309a605341928189086e028c0969697006e511c025844d015a30ec17080e10182004c100404bad2e04e432e812100664fd4025851c829b134c0b3807f005a003c04181890836028c0969697006e511c0dd844d141630ec17080e10182004c23d814d21ed06ee096933109a64fcca2380370146106c03f86bd033e0f3c65094ff091e4b9c355874908f50626269802d086a059c03f800f010610a4304812d28460bb49f99331091e0d148f982e50d7a04fc5054167805a181c00f842f00fe113c0a2c4d30851042e015810a805b00b40b341439ed641f4b9690f2815b10b4269812d2846282ca23887b0de902161fa89ea805b0514042802d010602b40dd8169037e003c09d813713ea050c40281891f2906fe0a28137085a1cd42ab84fd0832495a0ddc137085a0a6437a848f0e6a0446266854b089a044409f93b9244d06e67ca91632e5a44a20a1c11b1f2102b66508145284601fc2168085005a09c40a180ad0c225a9c2b291b30669050e016827101060fbc19a413b8276050c7c641b7885a113c1c3411d827604720d6c8051bd902160428167804e00b20a6d45720f902160a28085005a020c56a8137092a05240b488050486059a042c085005a020c0a2813701ba4a740d58243029906ae04181690bb227d408d8df303433db4b938f7082bb1004b1c414d8106051406e8137029a0a64242859d245505360418169100a3e2c2a08dfc810b05348478083028a0374019815d010a06820aec083028a037409b842d089e00b413881ab099a152c0ae41ab806606860b3972d27ee44da0b3cf8b28ae3df20aec2990dea057435c848f0e5a04fc3ad81670a565b1c91382d91972149c58f41678e5a04dc01b82712482277c0b382d905c202840788b1f04ca030415a823304e9062633a8a1a826b128c06d90f881bb113c2698e7d022604d406e417588c207f423f417193d229742578a5a82db10c401f8495025a028c56a96fb01d6032445b963282bb133420b414d848600b20a2c3e7005904fe2a584cd094e57b2042c42d0a96021209ac54b241904560178936822710b4227807f09a604b405196972846511c2da816f063230ec1728b1f02260314b7d855706a9040609d81431e8d038e24a81372ab643e493082b91a7100962188024809f127c02740dd8a9610b4227807f0201033e266854b089e125498e84652ca60a64a0c86cb1182033c1b785290eae4b52067c0e302ce491c12c8cb480f71ba40674077889e1d442a8889f0a2610442098b27269e193407195a4805b00b403b807b01ba432c86b945719b64392080c6c102250376016925500f601dc0168e4301da00ac08593e521ca1f146de90d680f7020c0538077005a01ec06e964b253a057206ec00f224a450ca89945722bd027e2169189013d01ee01680770202046c09d807b022a0374732947528ae1f8c73a924901963a040c490810257125414c407b9cb201ec883410180ee00b4080812b1cb21004076802b021658e488c412b805a01dc0958e6528ae4a7473a412b80564f943e2812b0a9636f42328f7c825700ac9f287c5230a03b4085913726863e2a08ac00f1cfe) (ReplayFast.packedGroup 6 0x10bc009800d001e1564020823d209e336c82e965d04ae211cab88f3a808301140108013001e40b486c84452716336c04397490081012e009800f212200c40168011004210bc009800d0266012c663939511b6123c088404b801a0044010842f0026156402e802b001e010402587c7264a548c07481f909821422020c013001e0104873405d8266134c0518d5f27b9012e0088013001e14449d04031805a0164010801100260034007834d0062446c2ac8d0d107e496420c841b22123f4c10e849f2c9e57d48944031805a0164010800d010600242e18d0c805b004c010800d001e00b472d804b1c4600440418031047a3912018c369006100b600680210022004c007802d0ab204cc17f929d25e202240aa96e909e644a2016c037001a008417f802c8097004c0078e3500220084009800d023e00f4007802d1ae635c48848289253a3ddc12b911a805b003407a80210022004c00780330ab204cc04481a5045a04e424283d710724614a2d909c802300440109653004200b4068800c805b004492a802180260082008c0b7001e004c00890910026003c04180a70096450c8768e7f19b608f48af802d20bd012e121800f0026020c00680a7048e10b42ac8e450096439c054835300b903060079072816f0044009800d001e02dc89291090182433409982ff006e4a7409a9121223619c43db40c1801a00440078013016e35cc26c40b78022020c007800d0026029c2ac929d026603d4bd581a5090a04e496e8839230a2114054824328b6450a054c013001e436495890e680ff004c07b405d84860106009800f21b2095c7af402d805a213c9584023803e113c21786070b1631dc024820a8027004c20f8013003e15640064015ae720f442144013802a004c935800c802b005485680130082592401180150026003402e969500fe3e3c12b913c80ff00ac224807f21ae3df4102975080ff597412b884f1eba1f3c95a405d80d2426a020c0150d59008e00a8013001a008c21580411cea0fd4453964922c257e48ac4041802a008c2278013008238cc24f83f5072e593c5354041801a02dc7324023802a004c00686a90d6a1b3c00086af004651042fd83e50a6a0172011c00d0002087c0c981d2802b004c00a80410046090c03f92b7048e40a203fc2430c89008e03f8013002a010412185c32c92112422f86850d12008a03fc0410026592400a82110019010600a8041048641b2020c243002a004c020800d017601fc69e80a905e901fe215800d048e156403f90752bf61ba429c8a8a80ff00342ae844f0176020c0f7807f083a0ada054c44f0ab201fa020c00d0002117c2d284030152127c12b804114d6169cb2780db265902de1fa9272802b0034bdc801480d30114b2e884f0f9e1f9c8fc9469275900560068013002a064cb4a80eb048e077a011d65d109e1f3c3f38928802b004c00a8059127d005600981a7016e003401d808325b61254126813301ea5ef406080c3018a0ec4930806905be008c00a40c1801a09c405d931d092a093409980f52f7a0ac4129971b15a207acbec81a30716193a05bd695001901fe218807f298a0384306828280b714e496c404b808a336c1a09024805b493c1f5802f0f9e548c99282bf004d004e00897b90019004628c8755001b003c0098fbd0026003402580b70a96107c7dd8243018100360088431005a004c04182710176003407d80450056037422984cd016e152cb1c920d07e63fa40658dbd200a1f1402d803f263a125406797352bf603a407183bb130a0bf416440dd81ba0044006802d01f600ac03980130cfe1854602825701d23c8c01f8495246503ee009843d2ca6383a006c0110026170c0258453099a042c0898607003e179c3d28125030a152c006931d092a01240b389851fda3eac10180fa8227012c0088083019e02da085c04b08a600442188013005a499421e404b81ba00440398011005a05b2008c0130022012c94e81b30c85012e02580130261012e0088083002600b42e1815d0229004600980830022170c0258f23021600240d986e68217004c085404b809602da008c013010604540258f2300223fe412b8fe8802300b40418013022a012c20082a30021012e216844f01060384025860702250476374867b15390046009811d027600447ed8ffb12f23f1a008c02b08920544282955500221f7c102883b1f8246f4219413b9c22090c703411d8026020c0538e0b1fb617647ef802b08920924aaa8fcf03f2080c2078f9c822b007c333868d0486029c321402d805a495405b40e180fe0512016c0b7089e00b467c802d016e1f64070410b9fb6004c12b8fd681c3181c22781be81bb004c79180131f6e095c7d9402d805a004c7d68013036503060098fac805b00b405b842d089e004c7918083253a11cc29a80a71fb617646df8fd6816f004c109402d810601fc269802d089e10b4214860701ba06da016c0130106007c333868d014e090c1604013818200b49da9387092a042c05b8013001e045407082992981038600980b70216003c0704115801e17e436c86550692046ca0b410b818202dc00792550a6d030600780b70182008484880b7001e336c84e40c1802602dc0d5808302d203040a181e48183030420c802d002602dc0d5842f001e04ec041816908e6078c0d691c1037213840dd40c18026))) (q (ReplayFast.packedGroup 6 0x3aaa069c00d1d3502c60068eba814b003476940a3801a37a204ec00d1d7d024e0068c20812300346354089801a314a038c00d18f100ee01d819f0083038c0018086807704dc014810d01c650d402080a5013a00ec026807d006e173c0018001086a01f4109863b0c0600ccacc819908aa133421493f32789010601d803700e2038c0018001018603a40449435042614dc301958702361f5c92495910b6652140cc844700810226014810c8077038c01482ed007501c606e80e280df007c01dd435021900a6014942b00520b44ab580e3009a01f424e95c4805310c4ab580e308fa000c03782df00e200a428c87312b4500a6218803b07c60fdcab5806f05b647ec071804d0052098c340864e805300ec21883e307ee2bd4071800300e20134ab5806f0052000413f81e91a4211942d893070c82116c2f082f102320012014c2db00fa1154b7f84cd2d920594a7585330aca037c92380290d422ffc9bd861080e301c403780e305be11f4001807d10be1462038c06f01c6000c038854d09521464048838d08620b7c23e956b0b06165493c82cd00760f8c1fb86fb274a0222048c2cd007610c41f183f72ad601c40718003009a024438185190b2a1bec23e858305b64dec119873123f607a42a680f70b4205d422f409180e210c401d83e307ee55ac16680e300060df41c585190e62165428b40718b6600ec21883e307ee55ac0718003000201343b38af50abe01c4adf406f807610c41f183f72ad6038c0018001009a028c0378767078a02c457a80fb1736024c04895bf0abd0246071800300021d9c1e280b101222eba049c0e3000600043b383c501622ebc5cd8071012312dc5d3407181c6000c0008767078a01f42af852508aa133425885c50d96188439f406f81c6000c000804d0b6601bc03880ff02d501c601d843107c60fdcab5847d00fa1154266854d290a02a4a7584f7241a1594397859f0d560294026807d0052073c0d7815280df16cc218956b01c601f40378455099a20dc2a6948501520244a75406f814612a406980f5033e10c4071800308be000430a838f00760f8c1fb956b26f616540ba809300e2498c0378b3b0b4101c60718003009a01c40f393d302e1034e21884a90b66028c01d83e307ee55ac2b880e300060004073810b058215bc33f80d30a31042e0cf80e3000601341c7864510da03fc2d340d3803e4dec36483710cca034a073c03b08620f8c1fb956b01c611f4001800101ce03d400f937b0e62160c2ca8bcd01ee498c3d583bf060a150c085849f0c8a195c1e98665073d042e5a985ab02160db432b410b8b9617345aa40f7833e0dac93c84ff0216127c5cf8b9d01ee1e7c5a78ba5167a18d42e686d881ef2e8c3d78385170e03dc19980b516f9042e32285730cae19942d58baa81ef2e8455884bb173103d607180030a31039e07180030002013407b80f5169e1b1407340f7a4c648c41df40a381c6000c05183cf0a31028e05180f701c610c40018001021655ac23e807d02d6115426684290aca044429087f10d7e4e9439d411181c6000c00080a302d61334218970c82171cd4b488c5502d503de071843100760f8c1fb80030ece03ec07b803b08620f8c1fb86e90a8503ee0d8801f01f61adc33a85a481ef10c401d83e307ee1d9c57a8a9c814700ec218956b01c6013403e80f708aa133414a84290aca028c06f9247005207b44dc81b481f719ec33685808147115403e84cd085251fc299854d0c92028c3af40f781c6013407b8095026e4c1a07bc0e3000600042af8735009a025409b840c81eb296c53284ad14b9038e006853e81bb000c0f040d18bf20e0c2e340cf83061472065c67f0306195a060c4a901b6128cb2782d10d2a1be45db406b935e07545f8405180a211d400686690aae3b5a028c00d0182032c02892551db10146006883f1d3e01ac0288ee080d7198483a855708e90146006817d02e658e476f844718b601ac2168631019e0344028907503aa196c3a18ee301ba2bbc39e9065078a07dc0908af881bb003408c804105da3a1a068c00d2c723b7c31884750aae41d432d87431dc64ddc2ab84f124261cf4582812120c9033e23a800d1db658e476f86310aae13acb279075093e2f043a1877d178653d45df40cbac72032c83a800d0aae3b7cbcc832f1d3d032e0068edf0a721d0c3b384470c623b6c24f80cb2d2e3a1c265851510de21249ec8ee1019e0bfc74f40cf801a3b7c24f813d165a226459740cb801a3b7c76d849f0e861d9c318955728722f0a060c42d234d02e63008536816f180432c835c81531a8426b80a30a5e14a2051c4d70e2210a2044d4450e9e1c92043c23f03c1021600f85590201020e21684f680ff5cfc550838d242653d427340698c02196456f405d89925e42025c1f3179a02e2022d5dd04765462020c53b027a53dc3e887d7104e4924b7b9245245500d6265818a80631b6c1c186ae805b15141c1853680430c2c36440138cfe195c01a850e802356145ae400f880e190a006c00f00260044006823d20390046008802d0026003c010800d8026003406040219a3a093c284400d806200440108013001a003c1a6804100d242ba020c013001e4272018c013001e38d40088021005a1bcc217800d07ea0e5ca9380f52f32593cafd808502ee29aa016c02d0062012c03f80110042) (q (ReplayFast.packedGroup 6 0x64c0b78145031e054c044814701a505be07f811f2e4e0372041c41901060f740e34153a3364d54968414fa53a038a08ec1b502a6073a04ec09d00da034a066d07d00da05da03fcdb9070d001603f8005019a38ca045c5510116586a08ac45101ea58ba06fc0df08a2043c12f84730132598c292892082070ef412f828e81eb10b4228847304e2015c08791a71a9a01f412f931b04c2026400584e92cc654741f440ef936a2fcc21485690b71037e226925081470904191408b88ea10ac200407f834e4a7471781a701ea11440028e331c560e8c03f849f034e03d422892571c6e14e40028e331c62101c33686e9047638a471a931b17de002c57a407f941a4b7a002c0a301ea001403f8e3501be381401497a7023a022c2ab80ef05ae05ba03fc08b1c5e040c71b80df1c0a38940148c2f185a03d4228842f00fe0454714407f80fe0012081cc2f185a03d400280df1c0a00a421785570e6218640db808302d2040a051c0df1c0a00a405180f4823b037c7028029085e03d408e87130c1606da08ec0df1c0a00a404580f508a208a2081d4911c51022e06f8e05005203d42a597a680ff166404540059c26069c03f811d00d609c40dc814f085e0014b05817f00fa11446a697a7234e2de4037842903aa13bc27184df0c4a2bbc2f682d305be31441e184b080ff06e408e806b0b86040c0dc811d00d6106c138814f085e01fc0df84cb1bda30bc05641bfaf4e152c717407faf4e152c71781b91c52001408e8b791c0a01acbd385351a9a17fc20d83cb04e2053c2178e2b0882127c03f823918a21d0c626417f837204740bf806a83731bcc08e4005823a11e400f80a3000a04740bfc5c30205022e313873d011504760d380f50146114421782452f4e35342a59699234e04740bf8e4d210a41f43a186611822226c3a381c082ff047407a81a708a25e9c2a58d4d01465a64b6191c102df38bc71b8743182238c208ec0f5034e028c1228c4d050e394206fc0f516f2069a051c43f000901eeb7691a6800b01ac712800502de061408e806b085e181c03d86250146001203dc06b000a05bc7128607085e1c74037807a814701f4303842f02fe107a03dc0df014619ec03d4005849e001208ec0df023a028a0b4c55721f500160b4800500d6083a0b4c71f0c0e01ac2178e2501be07c405180e10cf605a20dbc07d08a210a20bdc6070395045616180ad1bd9024e1c8964f176d01ae94e842f049e38140498451022a11cc29a806b1896313473b8e6700ff02b4a838dec80d738940498115085e01f4228925703aa093c70283a31c5e01ac03f8e6880d7389421784730a6a127ca838a83150e01ac31c8635284628d40bd8a80822b1144adc842f08a211cc03e9257012d01fe3a1866900fd024e1278e05037e024c0db842f253a045424f853b2a0e078c0569697025a106ca1c89ff2c1604840dc4189875e057c1c0809882d304540b483b51435056610182051f31055e1018205204901b6177806d01c502d6017936c80db17f44c0806d031211549429337044901b605a80bb04e20b5403640b5816a1154266815900db06240ab845500da158a05ac55502ae11540c4825324861d3426682512eb201f41de8637038a5274942919f248e5b1c0cf917d016a1a94a428611085213d41a142558f524b4a129c1570aaa11549428a4104a652fc1c484d484a715540ab97592aba11541954181add60602128c55502ae51fa0c4d47900fa179c94e8163021a26042a7807d0bce1334a50805302ae10c492392270d2a18fc46084f681af0e6c11e907480d7078c61284251bea37fc21681e308a2495c94e8e011bf20e8c035400581ae114430395250872093c70284d1099e09449c08189288a04646128c3d000a3112128c07d00460d6a127cb7901e908ee3a1823a80d719a43a1849f00d50936170805303fd05960b295608477111c24f85ab27b22134425889310e2145428d84090272525c32342258ebe05941124239a762145210fc4512d31000610f8000846708f41e9422f8b9a175c5d642238712082a04bc6070872025c1d284ef044508b6228833108ed08a6a688765044b0e2404c4223aa3a1892110c1ff00a605ac2b5421f8006038a0a9c153256e038a0aec399196d0106121815c8053069c0148041033e05cc24a803701c6000c0869435003e04dc39e8435043e0ad460092c506ca0d9c1bc83c728e60dd414386e30d7a11742b086bb07f64f5a10fc2870d0608f419b421da5b60432020c041034d01be03e86868077023c33740298052038c037803a801b00346314211801a31a20fec00d1d3107ce0068f0483df003477141ed801a31820f5c00d1d1107a60068e8a83cb003474b41e3801a37520efc00d1d1907760068e9283a7003474841cf801a3b220dfc00d1bc106ee0068c64837300346ef41b7801a308a0dac00d1d7106c60068eb0835f003474f41ad801a3a8a0d5c00d1dc906960068f208327003476a417d801a3aba0bbc00d1d4105d60068efe82e3003477e4167801a3b620aec00d1d89054e0068ed082a3003474e4145801a3b2a0a1c00d1e0104ee0068ede826300347544125801a3b3a08fc00d1e1d04560068de28227003477b4111801a3c52085c00d1db503fe0068f0281f7003475240f7801a3b5a07ac00d1bb5039e0068f1881bf00346f240dd801a) (ReplayFast.packedGroup 6 0x16f434f860d2d41015e8af919b226d013e2ae8072804b00246a68024808b015c7fd402584e202ec01280450012097c130892a808b00240018114804b00245bc8009004a114403e80030a6203f41838292804b00240128a0d00e2006c3b1845100fa01a40418c19085a12a40488045009e015e2038fda809f0024001800501da101c02b911a808b0024048845108e614d400180052bc20114076804f080e4422027c0470882127c0278acb0ee22b3a048c00900060014042802f01120234022850d1fd5023607697270e82450a044cffb226e457c07689f325a227b43e28635101102167ef91192e4e441a041c01b004a42c40048a0d00d2000c0028c1901064024b9391448107020c203910a810700240018005080e5c9c7f1407d8012014c0ad809480e70024228847308ea10acb7640258012000c0048451004a3adc0044069801201c422880032b7201a403996c3079e0f74b17407380121144217838680e30024228825b02be0262034c00908a256e400180690af602540ad807105a603f403996c30be2002414984d30c660d3c39e83250006001437086df192e03b44f789f313da27c44f3859313c901ce00480710d320cf2038c00908a201c421780ac80e309c405d406984e201c405d806880e3002422895b905a601c4039807d1a9a0f0a03ec0092f4e1144adc807100e610bc36f80170036000c002807918ce063c8588cc12e4e363a03ccd4d001101ce00480172d8617c414684d3011a0d42038c0090d32005c22895b90296049c03896b90be2531a038ca01001101a6004805308a2043c173917100120034228842f1b12062400b801b07465e9c08780e109a652bc0bd811709da023422c82910afa5d5a02ec5990b1608d202bc65b13d901460ac849a80934bdc00440459fc2101c803404189562ab200ec5a31f75006e6e1800880231cf4ace400d80fa002600880e3008210bc00691890022038c00683f900821bcc2e181450036007428180450012127c0d5883f02fa05a40d28171072a5a5ca1c8adb13be2e42022c01101c600341fc809f00a20074281801101c600341fc80370082051424f8bbd0dca12a406d964f0182562c16882dd0126155c7968b4f2a35007600880e3001a0fe4b1c81248037038c02080570021003600885c300820034004805701c50036002800d003601140a2802b003a1f1c42392d12cba06bc036813a808b0514020802b002208f400e87c7108e4b44b2e809d033608fc066401d8246010200dc04101c6004437985c302ce08f408e400d800a038c02080110de605140a78193003600340f6816702265c9c0d6855902662bcc0ba8b1d0a7219a4174401b81c605140208169008e10bc00d813b20ea042c9de80bf0ab20174423401b824a01040a2823d020a110c02380110b860f34309849f277a02d412a8847109a1224243883b1126105414082728023004402080e3253a006c15184750ab2155c00e816f01ce002407f800500a203c200ec0e3003611d42ab8041054600740a2819301ee16ac330804517a1006e07180690ab24a740a2801107aa100403886ff00e6006c02480a7003a010407f86e900f213c40ed8627052e064a03cc03701c64a7409a957e80e715d4020401b82fe006c0bb407181c601a402084eb09da125c2ac801100920f54200801d253a10bc0ed862b0c4e067407b860b00ce12c4600807913be0f14b4b821680d30044024801d01c64a74020841f036a03da024c04102d2038a00ec01107aa0104071801d080205a410a401d81c60104217847508e2155c20d97a8802300440e7804101c610bc92a8005029e00742ac855701a601ccafd806900e2029c1e281f5009101c60528495008204dc39e888e80d302240a24049814e0f14273401da5b6038c020842f003a020c239401d80824c742c180e324aa064c0a78005014a08340a2842f0e521cc439e95fb003a13242679279012202fc038401d88ca053c8ed81b5014d00460718069253a038c22780410c0e10bc106931d0b0654940529279085200740248c83092a00fc0708101010a155c0c68185032a04dc053801111d5029e0a2811103fa06c44369084814b12540719255007e0a9414f82d905965c94aa280fc80d3010430380e3089e01a492c81ad0a8e14ec0ba815d022501a6071844f008210bc30380e103d201a43ec811280d30514071849f286649640d640578de6073a020c0e300824954b298005005604640a78193014a015c034816f01da054c32c81b90286560461d9697143604f4053406980ae029402080e324aa04640c9814f000a4b6cb29842b01f60374098811f0cb201a405b85ab099206c42838557015603ba02bc041014a090c02b80e30ab2476c264811f03762c4412380b0823f010407192550232064c0528601029e0014b29818b0816047a08cc0e32f7201040718073028a054402080e324aa001401584952e4e4b443e387d30102046408d814903a5042e0d79727021503c6b4b86ff14162b6c2408cf101e20e42053c1d3283a077a020c1a7039e029c02081ee82e306940b882c303c9024610880910d5502260489727011106e607189ed0cb219940f980d3021506d627992130431069e12180a4800f001c9b7418f896223ac105417f823604840f540ff823e037407f831103b9051e13c8b4481a71bcc002802b029e)))) (q (q (ReplayFast.packedGroup 6 0x1401584cb251604f408340258d5a009494e8048804b0024228810f009600940018005009e01b489b911922be10ac50680690b7e015c8ac90b1109a16ac33086e90f7a177c101905b07922a6a027c009004a000c002802b009e1f443ea88450e0e01849688071220d013e004805b00060014015804f2be20182038c0090096000c0028a0d253a015e02b915880c300240128003000a401c7f58fdf23362834800404f909e1f3c7dd80090096000c002802b25a24a7489b404b8a06012c35680498012009400180050092020c50680848097002402d84cb004a000c002804b1b92372c89286db228610ac50684512cba127cb939165021e212c8038853009e01a460b916b076e14e457095af01d204e409981a280971ab4004800d0a060094228807b220e10ac506913d00963fac0278069041645143a1807080970024001802500f6441c506913d08a2016c002811b01da14ec09e8061263a4b6c92b91c1009501ee004805b0996000c0029727017e027c6a6900880b70024012800f000600142fd8f751efa11442158a0d021e3e3c02d8f8b2e4e3c8c027804900d21d8c7c885bf181a3e4a02dc009001e17ec0128f75141a3e3c2158f7d00060014015806d01be3c8c0a98f90804b00240078271016600943568451021e01ec02d8c8b1f22495c7c98f7d011a3e2c94292d6811b0024006845124ae10b40078003000a140c29c8743093e5c9c1d181d517d2156479140898012000c052800480b700243568451021e009413880b300b64a140b282e70d3a1b8409f405b801209c405980250d5a01ec2288003000a016c6d88d871b96132c05f92571b9d016e004827101660094356807b08a2043c02d825b05ce014c04a80891a9a555a044c0090d5a114408782710166009402d825b05ce014c04a813901b2305c03d8003000a00ac044808d0a6a4a6a046c0090d5a3534046405b80121ab42288271016600940878099127a016a046c00904e202cc01286ad00f6000c00284cb2b5e3fac046914480b700243568093001e114404c8003264604e413880b3004a01ec002802b00b602240fc84cb085a11cc29a95af1fd6046cb80407b80121144087825f0092026413094290106024c02d807b0c9e104c34940258d5a003400480a70ece027c22882cd05a20f54007842d253a11cc012842104164d6404c80170016097c048830f060e063c27884eb116d029e004809f08a2003c0018005085a495c94e847320123e4c8b08535014b03b4900409f96f20022003c11b000d022e0048003000a00ac0078f6d22064424300800680f70024228825f0126022a034cc950011013e0048451063d0126027842b0091013e00494ef04e202ec1f8806d01f2229c034404980124c6c13880bb29de0fc40368451021e01ec2098049011616f434f804f0ec1022e04f800880e70024228810f0006097c045931b03b2026406f8073037a43fa02dc00908a2003c02d409f84be194a049c00908a2003c285847681070024228810f001e097c98d809900a62492038d5fb1821016e23b82910132014c23540318012003c068402585a25042009c00d0eca1c44115400f801202ac0128031033e01c400180050056004c00f805b021a003c09080810fae4924041813902c2101c34881d70d51020e00480250062067c009801f00b602ac086800f0242000c002802b01021f54383825f2cde073202dc3df0011008621a80ac80270024096802501565a5c0a58031033e004c00183ff004204844fd4031801200c41ef8009006204bc6e1800900e200942af801f0026000c0b68155021a101420386a90d6e016c34840318012004c0388025025e006c041814b014a024c04f80310abe14e40c886d90dd205545fa40a580120094041814b003601c41a5408389a65ca2018d6e50db6198435b4013801221f40048083004a00840388003000a006c2af80132e4e00c2049c00900e2009432080930ca1020ea1180090162097c03884d30036020c052802500060014bc1855f0b62029a058c00904be115c03884d30036020c05286530c1e104c3278025003e1b0c2f4873f025e3e9414540a5921a123405240838012006c12f845700e202dc00480c10106006c22b80710162248c67882cd2e660ebca1140c18012006c012807100060014053c64121625c9c22d40838012006c12f826108ae01c413880bb014e0304070860f0756193c2db942306f20c741d680828183002400d825f08ae01c405bc4130ca62434a1140b1804a01c42af40a7804a01c42af809c814b5b5c004409d95fa140404e87870efe2eba04ec50117621e34607409383061a42018c009004a0084038845b028200c2038c071004a0274055810d0162024a038c09d004a01c41438009004a02740588021004a067c00480250006001407680ab021a029c29a81212e920292018c009019e00c2058c009004a000c0b68009004a027408680b1003e003a053c09d004a029c00f80ab021a003c00480250156043405380b1803e006c0018005080e1aa4b9386ae81570024012800302d9029e0048025013a134c09696b7000605b4049810c814b471c0c3409f8012032c354409d8012052c1de81290ab606a2049c4070061003e138800f0d19020e00492cf16b501c6004845d07060e7435e403180620022034c00908a2043c12f80992cc6) (q (ReplayFast.packedGroup 6 0x4c7402582e505a60b240638017023901fe81a803f092a48cc00381730096039c09b82e505be030c0b5801700bd01de01f84952466001c0b9804b004e04dc06180170142047200cc495263a166400c80772e06009a03bc03f2ca6001c0b992552e16033c06a830103a1006698e8495007e001c0b992550856012c00c81c92b2a01fc991805e803b125401f931d0282007407280db0392565200ed31d0856012c08480a50aca0074b29854b00a202a403b861082834c74215804b021202942b2801d092a594c1a394372832128a084c4cd0211007624a931d00960414a0c81248007000c00e4009843e002209ec0030442002209dc003045a0022051c00302ad003600680a2827306240044131800607fc00440d78006035a097c1b70011021e001808680df01bc004406b800601aa04bc009001a025a054c00d015104a6bd38008824f000c28c41258746002200ac00d0029035600680d48247003411b412180065d3208fc00d03a9039600680e4823b108400440af815e002208cc0032da1045e2128008822b0c9c0044113800607da088c003032d043e00182aa8217000c94141078006315a082c00d0c41040e00183348203208400440ff801a13ba07ed1a7001103ee21c800881f3557400440f78006419207ac00320e903c6001954c81df348400440e980065c12073c00d10bd038e004800302c5037e001944c81bb5bb400440d9801a178a069cd790011034643e8008819f000c8ea40cda38a0022065c15f0011026e04d80088183000c7ac405580aa0022029c053001102e60018f54816f000c86b40b380061602058c00321c902b6001833a8157000c34540a7800634d2052c00d085102660018644812b000c133409380060f12048c003078d023600190668117000c837408980060782042c00321a5020e0018fc28103000c86a407b800634aa039c00304610136026800880e3000c11a4069800640a2031c00307810186001902480bf0254004405d88ee002202bc4550011012e228800880834134b93905a80472b243628b3b0082012c02b8b4a800f4954002809f0366001c015800320d2003400480032c924c74228806d074610ac45391c1004641d402e800300da41bc00186e90cda2fbc24f906c80bb000c03690e521ae43a429c849f0dd215645f34051801a5cd2015c0031f59001e00480030056016498e85710856114404f8fcd2ca601447e48fc30b56011c8cd884d109e1ef43e780070bba017c2ed84bb0cb211c47e583dd00ba2d32003c003000e16642d18fca80b703e40044057895e2d42028c0092ef616fc02a8476809f000cb75818121d101060208aae809712e42598b488083010455540498012000c1264045801201540f38476806b000c676402d80060b3c16d83c6801f003400484dd04460262005c0031239001e02880038016001c3ec8009006a003c0168f23000e002c228843f000600147db8fb31f7a132c92b80bf1f7d00d60048b79001500c63e4909e805b00240168003000a002c2288007087e00ac92b87d900625c9c8578153215500c60048007087e427c84b909904364272016c00700161f64016800900161144003967d0a6a003c0188f430112425a018c009001e000c0029727006a3d1a016c009001628340018005210e5c9c845400b8012001c21f800b00da00b2012c5472a8d002e00380250e62011400393b500150096003800b057a00940228006804b0094003800b04e202ec0998498804b00240038199087e00c2005c0090006100c10e85450012000c002800700160664b2e8847107610542b896c30ddd002e012800b000e163463d8045811e16ca012c543001200f40058007033210fc00185c3080a4b1c0128031808a00c2012c009000e10fc2e181990266009409a82a90a3a19440aa969e804b001c2e18199026604d4154815527ae576c22d400b8012001c0018328800f001c005802500da0662012c0070a8a00241388007017600940078003080e043402486d10062091c03185ea8093001c10980358012000c002802b00ad002e0248009004a001c005804b000603ac123847e80170024003804f001600940018005017200d2027c00924ba04e400584cb000e000c00285452b5e14e408185b28097001c3aa4049800e002c022c21300920022005c00f0c06001e0048b79253a00940258045000e013c0048a0d08a2003c92b805b0dfa2bd4168800b0841016e004800d085611440ea810f141a16fc300805b1fd23f9c7f686592615016e004800f1e46000c00280351ff24cec858404b808a001c0278fbc808b001c0278045213a00240018005141a00ac02580578236507a027c0f50011012e0048003000a003cb938f4d00e63d1a022c00700122834022800900060014015800f25a2054c3e387d32b660202022c00f1e860024001800501da10ac228802b023602043ea87d70e0e49249528043012a04e40c3853501f1001e0048d4d004a101c004800f000600140038f23253a0682003c00908a2009402281390132097c94e804b1fb6001c7f0404b8012000c002802b02360204a01808a808b10b4012804b253a00240018005005642c472580448097001c02585350a76586c7f0404b8012132c0018005005656bc7eb811b01da30aa003c0090006001430080351fae002400180050056001a024c11b0006) (ReplayFast.packedGroup 6 0x174077812500c25dec017810b144d00be531822f14ba127c8a04019804a05cc00e843505a20b3c07e8015800e012c06e811d09a60062009c04b000a10d42ab80150f5a0dfc0ed8012802b10d4002801d000e00cc21a855716c6002c08a8619025e00bc30580148067189c3628066805f2d8c21a8619296a13da00ec01d000a10d407e85ed0c4d00ae2a5806f099a50640158344804b00bc0128000805f0004019802f0aae002c08b801d000a011401c86f90b12189a022c001006600ec00d802f0aae007404f8093086a010e07e85f30b5100ce0198001013e00bc2ab80930a06001421a8034806f1bf48e4803900c50026025804f096200243ac860701f6015ca654035800e012c07e800f01ba12c402e818500721bf2019c001005e027c2ab8fbe805f00140008007013e37ec7d84015859a0c249be4005800204a400a84e101f613c439b8731086a0004025809f025e041404980050dbe24ec16782cd075e081c09e40158a960002002c0050e6210d49bc835b023e00542d88106802b10d400e873106b64de431487370abe13c400380fd002a012406e811d02620b8c103401d800210d4025800b022e00742ab873116c60dfc3d6801306ae01ba00ec00b022e027c025801d086a04a42a58125005e1cdc27884e109d604142fb80450032005ca2988c505be04f2017c00b022e152c04f8093001212c408340299bf635da00ec01d0002002c08b917b0b82015402e401d8dc61a9c3048001086a00740974025a53a027c7db401f820200a2005c42d00b6027c351869705aa0b2c16c82a1053e012c2a585570ec21be4048800b009a047461a84f100a1002e04f855705aa152c16582d901221a5c37c842d053e0a94025801f197e013c27884eb0015007e003809f0aae0b542a586a30ec2007c01782cb01221a5c37c84bf216250746c6401f85960b64bb582d501221a5c37c80bb194635d40768395156e2acc3b88ab480170314064976b006d001604f80008007000c1218127020603c40028035056a012c026805f013e4a7409b8025003d0016121801a8007000c093804b01e2040c002804d00b204c40f38c8e800b049c00d8005013e06ca002cd17024e001c087803301e2040c09b8a611086493c3e795872daa3d2c02180248007049c081929d215a07ec005804b0006001416b90b3024a09b484d4003824e4a748568007021e00ccbdc8003283a426a031c28500c6051c5ca406384f609f459c4039859e0b3404a400580720194031800480b3012c02680cc807b01640394005807a0012032c2270009018e1fc8004806f00dc002403980720012026c04d0009018604b841e80af10640a6405186be1c12027c767031d011eb4382ba802b04e400a40418402000201fc04b2b7100f602680748077034c035402b80ae4832014c3050121009e1a284f6804b00f4231401b8002027c02c8001009610b400d807b0106009405b824700c2009c05c969701c201f4065824901ee5bd418d970b0a62159405740278046006c04180010236561c3eb924925164a74042401b8046011c015801b00ca008c000842d005e507496880c11aaa1f1a00dc02b000210b402580bb00365a5c065802724ae008407a800f05a61b7c04884be804f006c011802f004e5074058824700d1009e096801b004600bca0e92d101621f1c41d8a6102310096076802300f6000402580bb0042009c05c80f50236561c2a3922b0fae48042429249010a009414c80f6804f00040b48023811a001c000401f99d2047200ec423085e012c860847301fe189200cc04b01f604c2000c5450002070c04440018002084c0148047003204340718089047e32cc0cf40198002084c0bc80288003007400080eb0046121400c802700da007c4328001000a011c05a849f0331009e00e800101d600f40368133026a0ff40118019004e00ea00cc0e30032090c05640278ab6125c09980d127921cc458984d1033e0c8419c82b3017a013c55c4023800200740758133021a038cb8a80e3003e008c21184c9007e08fcb05819e8047038c21a813309fe1cf4043819e803b009c01180e3003a127c000806d003e219400280470082121405a401d80da007404c404f853e585c24c86f88083009c01180e302665c54036808f01ad00fe000800500da026405580bf01e9009e0138247004e090c03140278002009c12586b2804f1254000831300020014023806d01661db4354402387c208f4056401d80da08ca00cc0e30cf1001eb299255000a4c7400c8007040a5bac2cc8243047e0072003c495000e012c98e9255000a0064b2980810146166405b807b0176048c12480f6800f02ec00c800724aa0014b29803f004e008c02782472e4e40640888299023100fe0039255000a5c9c025869d0dc204fc0534023a63a166405d804b024603c200cc03f0032001c92a931d0096008c2cc804080471254b299255263a01c40a080230aae47041d080f48083125405d817301e2048c0799702807f594c00c808a804f4c742cc804b028201da00ed653000e4954002913d21025c9c09591588033125400c8051053252140134019803a001c92a800502e64c740258019007e090c0798e6100ee08f40204077892a160c2ca80a4807f007424a803f263a012c919903500ee160c2ca807f0142029693c93a501b1028601f800702e6))) (q (q (ReplayFast.packedGroup 4 0x12a4a1c805301be026a004c7670002002c002873d086a045c0c28008802b0004b1c87670016005400d81170411006e0008475002a50143b39639086a012c002873d023e131a00ad6c30009003e002873d03b6001c00d800100261d9c04f804b000a1cf421a8049002a003c00f81210a59003e0258767253a003c2588043274e03a461f401b8002012c3b38435253a003c04f80050e7a0b3c07c802d0b5e12c467883ce802b10d4000929d0ece027c002873d002900663b38001013e012c002873d086a00ec02c929d01fa00d4030802d0241004e01180070ece000404f804b000a1cf421a8dfb2c16152c30380130036012401d8015802a00b401a4013807e0002003c001013e001c002873d00263efc7d885571bf5004e00080070026424c03c800080270004025843502d2004c00c929d00c203f2009c005003a3d3cac387d72492046c9458012803b348c000800b0096008200cc001013e012c002804d00760164077929d00f2017c09d80490072042c85890bd216e50e41e782a719e200c2009c041216100160008005086a002c0158005003a004c00c802f004a59ac37b86c52891009601780070026001401281730126027401495eb001610d4013812e805f00640128013022605cc049801d000e012c00284350dfa002485880fd01ba) (ReplayFast.packedGroup 2 0x2cbb58cf12ab5002e36f800108ea002c02580050e7a10d416686f10072007404d8017105200341b084ed09c6120c9e2812e803b0b340009639013e001439e82c502d50046002873d002a1d9c0009639086a012c23a8009023e12c400c82d105c21bf437c8011007a011a00dc00108ea58e400a80090096)) (q (ReplayFast.packedGroup 1 0x4c3b380010096001439e8435001e11d4b1c80150012047c25880370022006c002873d002a1d9c0009639086a012c04f84750012047c25893a70032) (ReplayFast.packedGroup 0 0x3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40543 : (runProg 6 (evenMask 217) (s40543,get4 s40543 0) p40543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h22 h36 h38 h44 h72 h74 h85 h99 h108 h110 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s40543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3508,Z7483,(R u1 Z3 1)⟩,⟨Z1004,(R (R Z4761 u8 8) u72 72),Z1004,Z1004⟩,⟨(R (R Z1868 u99 99) u108 108),Z5854,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u37 Z2703 37),Z6778,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3784,(R (R Z7585 u21 21) u85 85),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u22 Z1214 22),(R (R Z4878 u8 8) u72 72),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u121 Z2106 121),Z6248,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2881,Z6882,Z2881,Z2881⟩⟩,⟨⟨Z619,(R (R Z4040 u8 8) u72 72),(R Z7733 u99 99),Z619⟩,⟨(R u91 Z1423 91),(R Z5154 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 Z2381 110),(R (R Z6418 u21 21) u85 85),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u57 Z3106 57),(R Z7140 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z790,Z4526,Z790,Z790⟩,⟨(R u91 Z1590 91),Z5637,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2571,(R Z6584 u99 99),Z2571,Z2571⟩,⟨Z3277,Z7372,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7501,(R u65 Z30 65)⟩,⟨Z1028,(R (R Z4783 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1899 101),Z5958,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2784,Z6803,Z2784,Z2784⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3858,(R (R Z7607 u21 21) u85 85),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2179 44),Z6308,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2940 121),Z7071,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u6 Z685 6),Z4154,Z7764,(R u6 Z685 6)⟩,⟨(R Z1498 u85 85),Z5184,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2415,(R (R Z6446 u21 21) u85 85),Z2415,Z2415⟩,⟨Z3173,Z7172,Z3173,Z3173⟩⟩,⟨⟨Z822,(R Z4580 u36 36),Z822,Z822⟩,⟨Z1634,Z5729,Z1634,Z1634⟩,⟨Z2590,Z6621,Z2590,Z2590⟩,⟨Z3297,Z7403,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,Z7528,(R u65 Z71 65)⟩,⟨(R u22 Z1110 22),(R (R Z4833 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u37 Z1969 37),Z5998,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2829,Z6825,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z506 74),Z3890,Z7640,(R u74 Z506 74)⟩,⟨(R u27 Z1363 27),(R Z5018 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6348,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2956 57),Z7092,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z732,Z4252,(R Z7793 u99 99),Z732⟩,⟨(R u22 Z1514 22),(R Z5376 u36 36),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2445,Z6488,Z2445,Z2445⟩,⟨Z3211,(R (R Z7322 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z898,Z4672,Z898,Z898⟩,⟨Z1654,(R Z5766 u36 36),Z1654,Z1654⟩,⟨(R Z2646 u99 99),Z6696,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3339,Z7424,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3694,Z7565,(R (R Z166 u8 8) u36 36)⟩,⟨Z1193,(R (R Z4853 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6130,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2864,(R Z6851 u99 99),Z2864,Z2864⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4008 u8 8) u72 72),Z7665,(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),Z5083,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2358 110),Z6394,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7114,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z765,Z4404,Z7847,Z765⟩,⟨Z1549,Z5409,Z1549,Z1549⟩,⟨(R u57 Z2490 57),(R Z6536 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3260,Z7343,Z3260,Z3260⟩⟩,⟨⟨(R u27 Z945 27),Z4728,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1759,Z5793,Z1759,Z1759⟩,⟨(R Z2673 u36 36),(R Z6739 u99 99),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3385,Z7451,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3515,Z7487,(R (R u1 Z18 1) u5 5)⟩,⟨Z1012,(R (R Z4765 u8 8) u72 72),Z1012,Z1012⟩,⟨(R u37 Z1885 37),(R Z5859 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),Z6782,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3799,(R (R Z7589 u21 21) u85 85),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R (R Z4885 u8 8) u72 72) u120 120),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u44 Z2131 44),Z6280,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2918 57),Z7057,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4048 u8 8) u72 72),(R Z7739 u99 99),(R Z642 u5 5)⟩,⟨(R u91 Z1427 91),Z5163,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2386,(R (R Z6433 u21 21) u85 85),Z2386,Z2386⟩,⟨(R u121 Z3132 121),Z7147,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4542,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),(R Z5670 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2578,(R Z6593 u99 99),Z2578,Z2578⟩,⟨Z3281,Z7388,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3587,Z7507,(R u65 Z34 65)⟩,⟨Z1032,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1904 101),Z5974,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z2802 u86 86) u120 120),(R (R Z6808 u21 21) u85 85),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3862,(R (R Z7611 u21 21) u85 85),(R u65 Z450 65)⟩,⟨Z1329,(R Z4942 u36 36),Z1329,Z1329⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z6316 u99 99),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2944 121),Z7077,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u110 Z701 110),Z4164,Z7768,(R u110 Z701 110)⟩,⟨(R u22 Z1502 22),Z5190,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2429,Z6456,Z2429,Z2429⟩,⟨(R u110 Z3192 110),Z7303,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R Z827 u72 72),Z4616,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1641,Z5737,Z1641,Z1641⟩,⟨Z2594,Z6628,Z2594,Z2594⟩,⟨Z3306,Z7409,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,(R Z7534 u99 99),(R u1 Z99 1)⟩,⟨(R u22 (R u6 Z1115 6) 22),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u22 (R u6 Z1115 6) 22),(R u22 (R u6 Z1115 6) 22)⟩,⟨(R u37 Z1973 37),Z6020,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2847,(R Z6830 u99 99),Z2847,Z2847⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z3978 u8 8) u72 72),Z7648,(R u74 Z510 74)⟩,⟨(R u27 Z1377 27),Z5029,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,(R (R Z6352 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u121 Z2976 121),(R (R Z7097 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z751,Z4270,Z7809,Z751⟩,⟨Z1519,Z5382,Z1519,Z1519⟩,⟨Z2455,(R Z6497 u99 99),Z2455,Z2455⟩,⟨Z3236,(R (R Z7328 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨Z918,Z4688,Z918,Z918⟩,⟨Z1658,(R Z5773 u36 36),Z1658,Z1658⟩,⟨Z2651,Z6702,Z2651,Z2651⟩,⟨Z3353,Z7430,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z177,Z3729,(R (R (R Z7569 u21 21) u85 85) u99 99),Z177⟩,⟨(R Z1197 u85 85),(R (R Z4858 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2042,Z6150,Z2042,Z2042⟩,⟨Z2868,(R Z6855 u99 99),Z2868,Z2868⟩⟩,⟨⟨Z565,(R (R Z4016 u8 8) u72 72),Z7682,Z565⟩,⟨(R u27 Z1395 27),(R Z5105 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2366 110),(R (R Z6401 u21 21) u85 85),(R u110 Z2366 110),(R u110 Z2366 110)⟩,⟨(R u44 Z3069 44),(R Z7119 u99 99),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z772,Z4420,Z7851,Z772⟩,⟨Z1553,(R Z5414 u120 120),Z1553,Z1553⟩,⟨(R u121 Z2525 121),Z6552,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3265,Z7350,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4740 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1763,Z5822,Z1763,Z1763⟩,⟨Z2682,Z6747,Z2682,Z2682⟩,⟨Z3401,(R Z7457 u99 99),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,(R (R Z7491 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z1016,(R (R Z4772 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1891 101),(R Z5870 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2748 u85 85),Z6790,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z346,Z3823,(R (R Z7595 u21 21) u85 85),Z346⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4889 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u74 Z2152 74),Z6296,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2931 121),Z7063,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,Z4094,Z7745,Z665⟩,⟨Z1447,(R Z5174 u120 120),Z1447,Z1447⟩,⟨Z2398,(R (R Z6437 u21 21) u85 85),Z2398,Z2398⟩,⟨(R u121 Z3142 121),Z7164,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z806,Z4552,Z806,Z806⟩,⟨Z1621,(R Z5709 u36 36),Z1621,Z1621⟩,⟨Z2582,Z6609,Z2582,Z2582⟩,⟨Z3285,Z7395,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3614,(R Z7513 u99 99),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1036,(R (R Z4796 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u110 (R u101 Z1936 101) 110),Z5984,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2806,(R (R Z6814 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z495 74),Z3875,(R (R Z7626 u21 21) u85 85),(R u74 Z495 74)⟩,⟨(R u74 Z1345 74),Z5004,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2229 44),Z6333,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2948 57),Z7081,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z709 74),Z4182,(R Z7774 u99 99),(R u74 Z709 74)⟩,⟨Z1506,Z5297,Z1506,Z1506⟩,⟨Z2433,Z6464,Z2433,Z2433⟩,⟨(R u110 Z3198 110),Z7308,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4636 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1646,(R Z5748 u120 120),Z1646,Z1646⟩,⟨Z2613,Z6680,Z2613,Z2613⟩,⟨(R Z3314 u120 120),(R (R Z7413 u21 21) u85 85),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,Z7541,(R u65 Z117 65)⟩,⟨Z1158,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1158,Z1158⟩,⟨(R u101 Z1988 101),Z6028,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2855 u120 120),Z6837,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z3988 u8 8) u72 72),(R Z7652 u99 99),(R u27 Z524 27)⟩,⟨(R u91 Z1381 91),Z5039,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6362,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u121 Z2980 121),(R (R Z7103 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z755,Z4292,Z7814,Z755⟩,⟨Z1529,Z5390,Z1529,Z1529⟩,⟨Z2469,Z6520,Z2469,Z2469⟩,⟨Z3245,Z7332,Z3245,Z3245⟩⟩,⟨⟨(R Z930 u86 86),Z4704,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5779 u36 36) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2658,Z6709,Z2658,Z2658⟩,⟨Z3372,Z7440,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3754,(R (R Z7575 u21 21) u85 85),(R Z188 u72 72)⟩,⟨Z1201,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1201,Z1201⟩,⟨(R (R Z2060 u72 72) u120 120),Z6160,(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨Z2872,Z6861,Z2872,Z2872⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4024 u8 8) u72 72),Z7693,(R u74 Z593 74)⟩,⟨(R u27 Z1400 27),Z5131,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 Z2371 110),(R (R Z6406 u21 21) u85 85),(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3093,Z7126,Z3093,Z3093⟩⟩,⟨⟨Z776,(R Z4456 u120 120),Z776,Z776⟩,⟨(R u27 Z1560 27),Z5587,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,Z6562,Z2541,Z2541⟩,⟨Z3269,Z7357,Z3269,Z3269⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4749 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1791,(R Z5834 u120 120),Z1791,Z1791⟩,⟨Z2689,Z6768,Z2689,Z2689⟩,⟨Z3446,Z7464,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R (R Z7497 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z1022,(R (R Z4777 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u101 Z1895 101),(R (R Z5902 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u22 Z2766 22),Z6796,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R Z350 u72 72),Z3830,(R (R (R Z7601 u21 21) u85 85) u99 99),(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2163 74),Z6301,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2935 121),Z7067,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z671,Z4126,Z7760,Z671⟩,⟨Z1483,Z5178,Z1483,Z1483⟩,⟨Z2406,(R (R Z6441 u21 21) u85 85),Z2406,Z2406⟩,⟨(R u121 Z3150 121),Z7168,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z813,(R Z4572 u36 36),Z813,Z813⟩,⟨Z1628,Z5717,Z1628,Z1628⟩,⟨Z2586,Z6614,Z2586,Z2586⟩,⟨Z3291,Z7399,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,Z7520,(R u65 Z64 65)⟩,⟨Z1040,(R (R Z4825 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1959 37),Z5992,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2815,Z6819,Z2815,Z2815⟩⟩,⟨⟨(R u74 Z499 74),Z3881,(R (R Z7630 u21 21) u85 85),(R u74 Z499 74)⟩,⟨(R u74 Z1352 74),(R Z5013 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2236 44),Z6338,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2952 57),Z7085,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z724,(R Z4240 u120 120),(R Z7789 u99 99),Z724⟩,⟨Z1510,(R Z5363 u36 36),Z1510,Z1510⟩,⟨(R u44 Z2441 44),Z6478,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3202,Z7317,Z3202,Z3202⟩⟩,⟨⟨(R u22 Z888 22),Z4662,(R u22 Z888 22),(R u22 Z888 22)⟩,⟨Z1650,(R Z5761 u36 36),Z1650,Z1650⟩,⟨(R Z2641 u99 99),Z6689,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3319,(R (R Z7419 u21 21) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z7557,Z141⟩,⟨Z1181,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1181,Z1181⟩,⟨(R Z2009 u99 99),(R (R Z6120 u21 21) u85 85),(R Z2009 u99 99),(R Z2009 u99 99)⟩,⟨Z2860,Z6845,Z2860,Z2860⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4000 u8 8) u72 72),(R Z7658 u99 99),(R u91 Z546 91)⟩,⟨(R u91 Z1385 91),Z5072,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),Z6389,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7108,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z760,Z4308,Z7843,Z760⟩,⟨Z1539,Z5403,Z1539,Z1539⟩,⟨(R u110 Z2476 110),Z6524,(R u110 Z2476 110),(R u110 Z2476 110)⟩,⟨Z3252,Z7338,Z3252,Z3252⟩⟩,⟨⟨(R Z934 u86 86),(R Z4716 u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5785 u36 36) u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2668 u36 36),Z6734,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3378,Z7445,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3775,(R (R (R Z7579 u21 21) u85 85) u99 99),(R Z192 u72 72)⟩,⟨Z1206,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1206,Z1206⟩,⟨(R u57 Z2067 57),Z6168,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2876,Z6877,Z2876,Z2876⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4032 u8 8) u72 72),Z7724,(R u74 Z605 74)⟩,⟨(R u27 Z1404 27),Z5147,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u110 Z2377 110),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R Z3101 u108 108),Z7133,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z781,Z4506,Z781,Z781⟩,⟨(R u91 Z1580 91),Z5595,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,(R Z6569 u99 99),Z2560,Z2560⟩,⟨Z3273,Z7361,Z3273,Z3273⟩⟩,⟨⟨Z989,(R (R Z4754 u8 8) u72 72),Z989,Z989⟩,⟨Z1863,(R Z5849 u120 120),Z1863,Z1863⟩,⟨(R Z2696 u120 120),Z6774,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3470,Z7479,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3509,Z7484,(R u1 Z5 1)⟩,⟨Z1005,(R (R Z4762 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R Z1869 u99 99) u108 108),Z5855,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u37 Z2712 37),Z6779,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z300,Z3786,(R (R Z7586 u21 21) u85 85),Z300⟩,⟨(R u22 Z1216 22),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2112,Z6250,Z2112,Z2112⟩,⟨Z2884,Z6883,Z2884,Z2884⟩⟩,⟨⟨Z621,(R (R Z4042 u8 8) u72 72),(R Z7736 u99 99),Z621⟩,⟨(R u91 Z1424 91),(R Z5155 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R (R Z6420 u21 21) u85 85),Z2382,Z2382⟩,⟨(R u57 Z3112 57),(R Z7141 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z793,Z4528,Z793,Z793⟩,⟨(R u91 Z1591 91),(R Z5647 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2573,(R Z6588 u99 99),Z2573,Z2573⟩,⟨Z3278,Z7374,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,Z7502,(R u65 Z31 65)⟩,⟨Z1029,(R (R Z4785 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1901 101),Z5960,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2796,Z6804,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3859,(R (R Z7608 u21 21) u85 85),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4901 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2217 u99 99) u108 108),Z6310,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2941 121),Z7072,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4156,Z7765,(R (R Z694 u10 10) u46 46)⟩,⟨(R Z1499 u85 85),(R Z5187 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2416,(R (R Z6448 u21 21) u85 85),Z2416,Z2416⟩,⟨Z3180,(R (R Z7294 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R Z824 u72 72),(R Z4584 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1635,Z5730,Z1635,Z1635⟩,⟨Z2591,Z6622,Z2591,Z2591⟩,⟨Z3300,Z7406,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7529,Z88⟩,⟨(R u22 (R u6 Z1111 6) 22),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u22 (R u6 Z1111 6) 22),(R u22 (R u6 Z1111 6) 22)⟩,⟨(R u37 Z1970 37),Z6000,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2830,Z6826,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z507 74),Z3891,(R Z7643 u99 99),(R u74 Z507 74)⟩,⟨(R u27 Z1364 27),Z5021,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R Z6349 u21 21) u85 85),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2973 121),Z7093,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z733,Z4258,(R Z7794 u99 99),Z733⟩,⟨(R u22 Z1515 22),(R Z5377 u36 36),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u44 Z2452 44),Z6490,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3219,(R (R (R Z7323 u21 21) u85 85) u99 99),Z3219,Z3219⟩⟩,⟨⟨(R u22 Z901 22),Z4676,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1655,(R Z5767 u36 36),Z1655,Z1655⟩,⟨Z2647,Z6697,Z2647,Z2647⟩,⟨Z3341,(R Z7425 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3696,Z7566,(R (R Z167 u8 8) u36 36)⟩,⟨Z1194,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1194,Z1194⟩,⟨(R (R Z2035 u8 8) u38 38),Z6132,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2865,(R Z6852 u99 99),Z2865,Z2865⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4010 u8 8) u36 36) u72 72),Z7678,(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),(R Z5084 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 Z2359 110),Z6396,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7115,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z768,(R Z4408 u120 120),Z7848,Z768⟩,⟨(R Z1550 u86 86),Z5410,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u121 Z2516 121),Z6538,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3262,(R Z7344 u99 99),Z3262,Z3262⟩⟩,⟨⟨(R u27 Z954 27),Z4732,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1760,Z5799,Z1760,Z1760⟩,⟨Z2676,Z6743,Z2676,Z2676⟩,⟨Z3386,Z7452,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,Z7488,(R u65 Z19 65)⟩,⟨Z1013,(R (R Z4766 u8 8) u72 72),Z1013,Z1013⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5863 u120 120),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2734 101),Z6783,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3811,(R (R Z7592 u21 21) u85 85),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z4886 u8 8) u72 72),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R (R Z2142 u10 10) u46 46),Z6284,(R (R Z2142 u10 10) u46 46),(R (R Z2142 u10 10) u46 46)⟩,⟨(R u57 Z2927 57),Z7058,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4054,(R Z7740 u99 99),(R Z643 u5 5)⟩,⟨(R u91 Z1428 91),Z5165,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2388,(R (R Z6434 u21 21) u85 85),Z2388,Z2388⟩,⟨(R u121 Z3136 121),Z7148,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4544,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1598 91),Z5692,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2579,(R Z6594 u99 99),Z2579,Z2579⟩,⟨Z3282,Z7389,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3591,Z7509,(R u6 (R u1 Z36 1) 6)⟩,⟨Z1033,(R (R Z4793 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u101 Z1932 101),Z5976,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2803 u86 86) u120 120),(R (R (R Z6809 u21 21) u85 85) u99 99),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u74 Z488 74),Z3864,(R (R Z7623 u21 21) u85 85),(R u74 Z488 74)⟩,⟨(R Z1330 u10 10),Z4943,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2224 44),Z6318,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2945 121),Z7078,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4174 u120 120),(R Z7771 u99 99),(R u74 Z703 74)⟩,⟨Z1503,Z5192,Z1503,Z1503⟩,⟨Z2430,(R Z6460 u99 99),Z2430,Z2430⟩,⟨Z3193,Z7304,Z3193,Z3193⟩⟩,⟨⟨(R Z828 u72 72),Z4624,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1642,(R Z5743 u120 120),Z1642,Z1642⟩,⟨Z2600,Z6676,Z2600,Z2600⟩,⟨Z3309,Z7410,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R Z7535 u99 99),(R u1 Z101 1)⟩,⟨(R u22 (R Z1117 u21 21) 22),(R (R Z4842 u8 8) u72 72),(R u22 (R Z1117 u21 21) 22),(R u22 (R Z1117 u21 21) 22)⟩,⟨(R u37 Z1974 37),Z6022,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2850,Z6834,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z3980 u8 8) u72 72),Z7649,(R u74 Z511 74)⟩,⟨(R u91 Z1378 91),(R Z5032 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),Z6355,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2977 121),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z752,Z4272,Z7810,Z752⟩,⟨(R u22 Z1520 22),Z5383,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u110 Z2463 110),Z6517,(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3239,(R (R Z7329 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨Z924,Z4692,Z924,Z924⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5774 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2652,Z6704,Z2652,Z2652⟩,⟨Z3355,Z7431,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z181,Z3750,(R (R Z7570 u21 21) u85 85),Z181⟩,⟨(R Z1198 u85 85),(R (R (R Z4860 u8 8) u36 36) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2048,Z6152,Z2048,Z2048⟩,⟨Z2869,Z6858,Z2869,Z2869⟩⟩,⟨⟨Z582,(R (R Z4018 u8 8) u72 72),Z7683,Z582⟩,⟨(R u27 Z1396 27),(R Z5117 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2367 110),(R (R Z6402 u21 21) u85 85),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R u44 Z3072 44),Z7123,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z773,(R Z4432 u36 36),Z7852,Z773⟩,⟨(R u27 Z1554 27),(R Z5532 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2529 121),Z6554,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3266,Z7351,Z3266,Z3266⟩⟩,⟨⟨(R u91 Z971 91),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1786 u36 36),(R Z5828 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2683,Z6765,Z2683,Z2683⟩,⟨Z3405,(R Z7458 u99 99),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R (R (R Z7492 u21 21) u85 85) u99 99),(R u65 Z23 65)⟩,⟨Z1018,(R (R Z4773 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1892 101),(R Z5871 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,(R (R Z6793 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R Z347 u72 72),Z3824,(R (R Z7596 u21 21) u85 85),(R Z347 u72 72)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z4890 u8 8) u72 72) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R u110 Z2160 110),(R (R Z6297 u21 21) u85 85),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z2932 121),Z7064,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,Z4096,Z7746,Z666⟩,⟨(R Z1469 u21 21),Z5175,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2401,(R (R Z6438 u21 21) u85 85),Z2401,Z2401⟩,⟨(R u121 Z3143 121),Z7165,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z807,(R Z4564 u36 36),Z807,Z807⟩,⟨Z1622,(R Z5710 u36 36),Z1622,Z1622⟩,⟨Z2583,Z6610,Z2583,Z2583⟩,⟨Z3288,Z7396,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3616,Z7517,(R u6 (R u1 Z42 1) 6)⟩,⟨Z1037,(R (R Z4814 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u101 Z1937 101),Z5986,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2808,(R (R Z6815 u21 21) u85 85),Z2808,Z2808⟩⟩,⟨⟨(R u74 Z496 74),Z3877,(R (R Z7627 u21 21) u85 85),(R u74 Z496 74)⟩,⟨(R u74 Z1347 74),(R Z5008 u120 120),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2230 44),Z6335,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2949 57),(R (R Z7082 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u110 (R u74 Z710 74) 110),Z4184,(R Z7775 u99 99),(R u110 (R u74 Z710 74) 110)⟩,⟨Z1507,(R Z5330 u36 36),Z1507,Z1507⟩,⟨Z2434,Z6473,Z2434,Z2434⟩,⟨Z3199,Z7310,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z872 65),Z4640,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1647,(R Z5749 u120 120),Z1647,Z1647⟩,⟨Z2616,Z6682,Z2616,Z2616⟩,⟨(R Z3315 u120 120),(R (R (R Z7414 u21 21) u85 85) u99 99),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3663,Z7543,(R u65 Z125 65)⟩,⟨Z1167,(R (R Z4846 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1998 101),Z6112,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2856 u120 120),(R Z6839 u99 99),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3994 u8 8) u72 72),(R Z7655 u99 99),(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),(R Z5051 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6364,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u121 Z2981 121),(R (R Z7104 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z757,Z4296,Z7815,Z757⟩,⟨Z1530,Z5392,Z1530,Z1530⟩,⟨Z2470,Z6521,Z2470,Z2470⟩,⟨Z3246,Z7333,Z3246,Z3246⟩⟩,⟨⟨(R Z931 u86 86),Z4708,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5780 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2660,Z6712,Z2660,Z2660⟩,⟨Z3373,Z7441,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3756,(R (R Z7576 u21 21) u85 85),(R Z189 u72 72)⟩,⟨(R u22 Z1202 22),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R (R Z2061 u72 72) u120 120),Z6162,(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨Z2873,Z6862,Z2873,Z2873⟩⟩,⟨⟨Z596,(R (R Z4026 u8 8) u72 72),Z7695,Z596⟩,⟨(R u27 Z1401 27),Z5132,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 Z2374 110),(R (R Z6408 u21 21) u85 85),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3096,(R Z7128 u99 99),Z3096,Z3096⟩⟩,⟨⟨Z777,Z4464,Z777,Z777⟩,⟨(R u27 Z1565 27),(R Z5588 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2553,Z6564,Z2553,Z2553⟩,⟨Z3270,Z7358,Z3270,Z3270⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4750 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1856,(R Z5843 u120 120),Z1856,Z1856⟩,⟨Z2693,Z6769,Z2693,Z2693⟩,⟨Z3451,Z7465,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R (R Z7498 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z1025,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1025,Z1025⟩,⟨(R u101 Z1896 101),(R Z5918 u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u22 Z2768 22),(R Z6797 u99 99),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z352,Z3833,(R (R (R Z7602 u21 21) u85 85) u99 99),Z352⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4895 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,Z6305,Z2170,Z2170⟩,⟨(R u121 Z2936 121),Z7068,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u6 Z673 6),Z4142,Z7761,(R u6 Z673 6)⟩,⟨(R Z1494 u85 85),Z5180,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2407,(R (R Z6442 u21 21) u85 85),Z2407,Z2407⟩,⟨Z3155,Z7169,Z3155,Z3155⟩⟩,⟨⟨Z815,(R (R Z4574 u36 36) u120 120),Z815,Z815⟩,⟨Z1630,(R Z5721 u120 120),Z1630,Z1630⟩,⟨Z2587,Z6616,Z2587,Z2587⟩,⟨Z3293,Z7400,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R Z7522 u99 99),(R u65 Z65 65)⟩,⟨Z1041,(R (R Z4826 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u37 Z1960 37),(R Z5993 u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2821,(R Z6820 u99 99),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z500 74),Z3883,(R (R Z7631 u21 21) u85 85),(R u74 Z500 74)⟩,⟨(R u74 Z1353 74),(R Z5014 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2239 44),Z6339,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2953 57),(R Z7086 u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z726,Z4242,(R Z7790 u99 99),Z726⟩,⟨(R u22 Z1511 22),Z5364,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u44 Z2442 44),Z6479,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u110 Z3203 110),Z7318,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u22 Z890 22),Z4664,(R u22 Z890 22),(R u22 Z890 22)⟩,⟨Z1651,(R Z5763 u36 36),Z1651,Z1651⟩,⟨Z2642,Z6691,Z2642,Z2642⟩,⟨Z3321,(R (R Z7420 u21 21) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3690,Z7558,(R (R Z163 u8 8) u36 36)⟩,⟨Z1182,(R (R Z4850 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2011,Z6124,Z2011,Z2011⟩,⟨Z2861,Z6846,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4002 u8 8) u72 72),Z7662,(R u91 Z548 91)⟩,⟨(R u91 Z1387 91),Z5076,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),Z6390,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7109 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z761,Z4312,Z7844,Z761⟩,⟨Z1542,(R Z5404 u120 120),Z1542,Z1542⟩,⟨(R u110 Z2477 110),Z6526,(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3257,Z7339,Z3257,Z3257⟩⟩,⟨⟨(R Z935 u86 86),(R Z4720 u120 120),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R Z1737 u38 38),(R Z5787 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2670 u36 36),(R (R Z6735 u21 21) u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3380,Z7448,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3776,(R (R Z7580 u21 21) u85 85),(R Z193 u72 72)⟩,⟨Z1208,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1208,Z1208⟩,⟨(R u57 Z2074 57),(R (R Z6241 u21 21) u85 85),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2877,Z6878,Z2877,Z2877⟩⟩,⟨⟨Z608,(R (R (R Z4034 u8 8) u72 72) u120 120),Z7727,Z608⟩,⟨Z1420,(R Z5151 u36 36),Z1420,Z1420⟩,⟨(R u110 Z2378 110),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R Z3102 u108 108),Z7134,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z783,Z4512,Z783,Z783⟩,⟨(R u91 Z1584 91),Z5596,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2563,(R Z6570 u99 99),Z2563,Z2563⟩,⟨Z3274,(R Z7362 u99 99),Z3274,Z3274⟩⟩,⟨⟨Z1001,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1001,Z1001⟩,⟨(R (R Z1865 u99 99) u108 108),Z5851,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2698 u120 120),Z6775,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3471,Z7480,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3510,Z7485,(R u1 Z9 1)⟩,⟨Z1008,(R (R Z4763 u8 8) u72 72),Z1008,Z1008⟩,⟨(R Z1870 u108 108),Z5856,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u37 Z2714 37),(R (R Z6780 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3787,(R (R Z7587 u21 21) u85 85),(R (R Z321 u5 5) u8 8)⟩,⟨Z1219,(R (R Z4880 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2117,Z6264,Z2117,Z2117⟩,⟨Z2885,(R (R Z7055 u21 21) u85 85),Z2885,Z2885⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4044 u8 8) u72 72),(R Z7737 u99 99),(R Z639 u5 5)⟩,⟨(R u91 Z1425 91),(R Z5156 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2383,(R (R Z6429 u21 21) u85 85),Z2383,Z2383⟩,⟨(R u57 Z3117 57),(R Z7142 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z796,(R Z4538 u120 120),Z796,Z796⟩,⟨(R u91 Z1592 91),(R Z5649 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2574,(R Z6590 u99 99),Z2574,Z2574⟩,⟨Z3279,Z7375,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,(R Z7503 u99 99),(R u65 Z32 65)⟩,⟨Z1030,(R (R Z4787 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u101 Z1902 101),Z5966,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2800 u120 120),(R (R Z6806 u21 21) u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3860,(R (R Z7609 u21 21) u85 85),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4902 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2219 u108 108),Z6312,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2942 121),(R Z7073 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4160,Z7766,(R u74 Z698 74)⟩,⟨Z1500,(R Z5188 u120 120),Z1500,Z1500⟩,⟨Z2418,Z6450,Z2418,Z2418⟩,⟨Z3186,Z7297,Z3186,Z3186⟩⟩,⟨⟨(R Z825 u72 72),(R Z4588 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1636,Z5731,Z1636,Z1636⟩,⟨Z2592,Z6624,Z2592,Z2592⟩,⟨Z3302,Z7407,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,Z7530,(R u1 Z89 1)⟩,⟨(R u22 (R u6 Z1112 6) 22),(R (R Z4837 u8 8) u72 72),(R u22 (R u6 Z1112 6) 22),(R u22 (R u6 Z1112 6) 22)⟩,⟨(R u37 Z1971 37),Z6010,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2831,Z6827,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z3974 u8 8) u72 72),Z7644,(R u74 Z508 74)⟩,⟨(R u27 Z1368 27),Z5022,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6350 u21 21) u85 85),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2974 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,Z4260,(R Z7795 u99 99),Z739⟩,⟨(R u22 Z1517 22),(R (R Z5378 u36 36) u120 120),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u44 Z2453 44),Z6494,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3233,(R (R Z7324 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z911,(R Z4680 u120 120),Z911,Z911⟩,⟨Z1656,(R (R Z5770 u36 36) u120 120),Z1656,Z1656⟩,⟨Z2648,Z6698,Z2648,Z2648⟩,⟨Z3351,Z7426,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z175,Z3710,(R (R Z7567 u21 21) u85 85),Z175⟩,⟨(R Z1195 u85 85),(R (R Z4856 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z6136 u99 99),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2866,(R Z6853 u99 99),Z2866,Z2866⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4012 u8 8) u36 36) u72 72),Z7679,(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),Z5085,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2362 110),Z6398,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7116,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z770,Z4412,Z7849,Z770⟩,⟨(R Z1551 u86 86),Z5411,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u121 Z2519 121),Z6540,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3263,Z7348,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4735 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1761,(R Z5807 u120 120),Z1761,Z1761⟩,⟨Z2677,Z6744,Z2677,Z2677⟩,⟨Z3388,(R Z7453 u99 99),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R (R Z7489 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z1014,(R (R Z4767 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u101 Z1889 101),(R Z5865 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2738 101),Z6785,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z343,Z3816,(R (R Z7593 u21 21) u85 85),Z343⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R Z4887 u8 8) u72 72),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R u110 Z2148 110),Z6293,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 Z2929 57),(R Z7059 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z647,Z4078,Z7743,Z647⟩,⟨(R u91 Z1429 91),Z5169,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2389,(R (R Z6435 u21 21) u85 85),Z2389,Z2389⟩,⟨(R u121 Z3137 121),Z7151,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4548,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨Z2580,(R Z6598 u99 99),Z2580,Z2580⟩,⟨Z3283,Z7390,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3603,Z7510,(R u1 Z38 1)⟩,⟨Z1034,(R (R Z4794 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u110 (R u101 Z1933 101) 110),(R (R Z5978 u21 21) u85 85),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R Z2804 u86 86),(R (R Z6810 u21 21) u85 85),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u74 Z489 74),Z3866,(R (R Z7624 u21 21) u85 85),(R u74 Z489 74)⟩,⟨(R Z1331 u10 10),Z4944,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2226 44),Z6320,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2946,Z7079,Z2946,Z2946⟩⟩,⟨⟨(R u110 (R u74 Z704 74) 110),Z4178,(R Z7772 u99 99),(R u110 (R u74 Z704 74) 110)⟩,⟨Z1504,(R Z5269 u36 36),Z1504,Z1504⟩,⟨Z2431,Z6461,Z2431,Z2431⟩,⟨(R u110 Z3194 110),Z7305,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R Z829 u72 72),Z4632,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1643,Z5744,Z1643,Z1643⟩,⟨Z2604,Z6677,Z2604,Z2604⟩,⟨(R Z3311 u120 120),(R (R Z7411 u21 21) u85 85),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7536 u99 99),(R u65 Z115 65)⟩,⟨Z1148,(R (R Z4843 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1986 101),Z6024,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2853 u120 120),Z6835,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3982 u8 8) u72 72),Z7650,(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),Z5033,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6358,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u121 Z2978 121),(R (R Z7099 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z753,(R Z4274 u36 36),Z7812,Z753⟩,⟨Z1523,Z5385,Z1523,Z1523⟩,⟨(R u110 Z2464 110),Z6518,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨Z3240,(R (R Z7330 u21 21) u85 85),Z3240,Z3240⟩⟩,⟨⟨Z925,(R Z4696 u120 120),Z925,Z925⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5775 u36 36) u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2654,Z6706,Z2654,Z2654⟩,⟨Z3357,Z7432,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z182,Z3752,(R (R Z7573 u21 21) u85 85),Z182⟩,⟨Z1199,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1199,Z1199⟩,⟨(R Z2058 u120 120),Z6156,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨Z2870,Z6859,Z2870,Z2870⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4020 u8 8) u72 72),Z7685,(R u44 Z583 44)⟩,⟨(R u27 Z1398 27),(R Z5128 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2368 110),(R (R Z6404 u21 21) u85 85),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3074,Z7124,Z3074,Z3074⟩⟩,⟨⟨Z774,Z4444,Z774,Z774⟩,⟨(R u27 Z1558 27),(R (R Z5547 u36 36) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2532 121),Z6556,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3267,(R Z7353 u99 99),Z3267,Z3267⟩⟩,⟨⟨(R u91 Z973 91),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1787 u36 36),Z5829,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2687,(R (R Z6766 u21 21) u85 85),Z2687,Z2687⟩,⟨Z3441,(R Z7460 u99 99),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R (R Z7493 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z1019,(R (R (R Z4774 u8 8) u36 36) u72 72),Z1019,Z1019⟩,⟨(R u101 Z1893 101),Z5872,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u22 Z2757 22),Z6794,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R Z348 u72 72),Z3828,(R (R (R Z7597 u21 21) u85 85) u99 99),(R Z348 u72 72)⟩,⟨Z1254,(R (R Z4891 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u110 (R u74 Z2161 74) 110),(R (R Z6298 u21 21) u85 85),(R u110 (R u74 Z2161 74) 110),(R u110 (R u74 Z2161 74) 110)⟩,⟨(R u121 Z2933 121),Z7065,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z669,(R Z4108 u120 120),Z7747,Z669⟩,⟨Z1476,Z5176,Z1476,Z1476⟩,⟨Z2403,(R (R Z6439 u21 21) u85 85),Z2403,Z2403⟩,⟨(R u121 Z3144 121),Z7166,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z809,(R Z4568 u36 36),Z809,Z809⟩,⟨Z1626,(R (R Z5713 u36 36) u120 120),Z1626,Z1626⟩,⟨Z2584,Z6612,Z2584,Z2584⟩,⟨Z3289,Z7397,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7518,(R u1 Z45 1)⟩,⟨Z1038,(R (R Z4818 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u110 (R u101 Z1939 101) 110),Z5988,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2811,(R (R Z6816 u21 21) u85 85),Z2811,Z2811⟩⟩,⟨⟨(R u74 Z497 74),Z3879,(R (R Z7628 u21 21) u85 85),(R u74 Z497 74)⟩,⟨(R u74 Z1350 74),Z5009,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2233 44),Z6336,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2950 57),Z7083,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u110 Z713 110),Z4210,(R Z7787 u99 99),(R u110 Z713 110)⟩,⟨(R u22 Z1508 22),Z5360,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2435,Z6476,Z2435,Z2435⟩,⟨(R u110 Z3200 110),(R Z7311 u99 99),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4658 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1648,Z5750,Z1648,Z1648⟩,⟨Z2621,Z6684,Z2621,Z2621⟩,⟨(R Z3316 u120 120),(R (R Z7415 u21 21) u85 85),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,Z7544,(R u65 Z126 65)⟩,⟨(R Z1170 u21 21),(R (R Z4847 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1999 101),(R (R Z6117 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2857 u120 120),Z6843,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3996 u8 8) u72 72),(R Z7656 u99 99),(R u91 Z541 91)⟩,⟨(R u91 Z1383 91),Z5065,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),Z6370,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2982 121),(R (R Z7105 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z758,(R Z4300 u120 120),Z7816,Z758⟩,⟨Z1533,Z5394,Z1533,Z1533⟩,⟨Z2471,Z6522,Z2471,Z2471⟩,⟨Z3247,(R Z7334 u99 99),Z3247,Z3247⟩⟩,⟨⟨(R Z932 u86 86),(R Z4710 u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1712,(R (R Z5783 u36 36) u120 120),Z1712,Z1712⟩,⟨Z2662,Z6732,Z2662,Z2662⟩,⟨Z3375,Z7442,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3757,(R (R Z7577 u21 21) u85 85),(R Z190 u72 72)⟩,⟨(R u22 Z1203 22),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R (R Z2062 u72 72) u120 120),Z6164,(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨Z2874,Z6875,Z2874,Z2874⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4028 u8 8) u72 72),(R Z7702 u99 99),(R u74 Z602 74)⟩,⟨(R u27 Z1402 27),Z5135,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 Z2375 110),(R (R Z6410 u21 21) u85 85),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R Z3099 u108 108),Z7129,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z778,Z4468,Z778,Z778⟩,⟨(R u27 Z1570 27),Z5592,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2554,Z6566,Z2554,Z2554⟩,⟨Z3271,Z7359,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4751 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1857,(R Z5847 u120 120),Z1857,Z1857⟩,⟨(R Z2694 u120 120),(R Z6770 u99 99),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3465,Z7466,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3568,(R (R Z7499 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z1026,(R (R Z4781 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1897 101),Z5938,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u22 Z2771 22),Z6798,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z406,Z3839,(R (R (R Z7603 u21 21) u85 85) u99 99),Z406⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2172 44),Z6306,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2937 121),(R (R Z7069 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z674,(R Z4150 u36 36),Z7762,Z674⟩,⟨(R Z1495 u85 85),Z5181,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2411,(R (R Z6444 u21 21) u85 85),Z2411,Z2411⟩,⟨Z3158,Z7170,Z3158,Z3158⟩⟩,⟨⟨Z816,(R (R Z4576 u36 36) u120 120),Z816,Z816⟩,⟨Z1631,Z5727,Z1631,Z1631⟩,⟨Z2588,Z6618,Z2588,Z2588⟩,⟨Z3294,Z7401,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3635,Z7523,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u22 (R u6 Z1107 6) 22),(R (R Z4827 u8 8) u72 72),(R u22 (R u6 Z1107 6) 22),(R u22 (R u6 Z1107 6) 22)⟩,⟨(R u37 Z1961 37),(R Z5994 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,Z6821,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z501 74),Z3884,(R (R Z7632 u21 21) u85 85),(R u74 Z501 74)⟩,⟨Z1355,(R Z5016 u36 36),Z1355,Z1355⟩,⟨(R u44 Z2242 44),Z6340,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2954 57),Z7087,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z728,Z4246,(R Z7791 u99 99),Z728⟩,⟨Z1512,Z5365,Z1512,Z1512⟩,⟨Z2443,Z6480,Z2443,Z2443⟩,⟨(R u110 Z3204 110),(R (R Z7320 u21 21) u85 85),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u22 Z894 22),Z4668,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1652,(R (R Z5764 u36 36) u120 120),Z1652,Z1652⟩,⟨(R Z2644 u99 99),Z6693,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3326,(R (R Z7421 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3691,Z7559,(R (R Z164 u8 8) u36 36)⟩,⟨Z1183,(R (R Z4851 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R Z2032 u36 36) u38 38),Z6126,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2862,Z6847,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4004 u8 8) u72 72),Z7663,(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),(R Z5078 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),Z6391,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7110,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z763,Z4378,Z7845,Z763⟩,⟨(R Z1547 u86 86),Z5405,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2481,Z6528,Z2481,Z2481⟩,⟨Z3258,Z7340,Z3258,Z3258⟩⟩,⟨⟨Z936,Z4724,Z936,Z936⟩,⟨Z1752,Z5789,Z1752,Z1752⟩,⟨(R Z2671 u36 36),Z6736,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3382,Z7449,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3780,(R (R Z7583 u21 21) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1210,(R (R Z4875 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u121 Z2093 121),(R (R Z6242 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2878,Z6880,Z2878,Z2878⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4036 u8 8) u72 72) u120 120),Z7728,(R Z616 u108 108)⟩,⟨(R u91 Z1421 91),(R Z5152 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 Z2379 110),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨(R Z3103 u108 108),Z7135,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z784,Z4520,Z784,Z784⟩,⟨(R u91 Z1585 91),Z5600,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2568,(R Z6572 u99 99),Z2568,Z2568⟩,⟨Z3275,(R Z7367 u99 99),Z3275,Z3275⟩⟩,⟨⟨Z1002,(R (R Z4759 u8 8) u72 72),Z1002,Z1002⟩,⟨(R (R Z1866 u99 99) u108 108),Z5852,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2699 u120 120),Z6776,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3472,Z7481,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3512,Z7486,(R u1 Z16 1)⟩,⟨Z1011,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1011,Z1011⟩,⟨(R u37 Z1880 37),(R Z5857 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),Z6781,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3792,(R (R (R Z7588 u21 21) u85 85) u99 99),(R (R Z322 u5 5) u8 8)⟩,⟨Z1232,(R (R Z4882 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u44 Z2119 44),Z6274,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2915 57),Z7056,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4046 u8 8) u72 72),(R Z7738 u99 99),(R Z640 u5 5)⟩,⟨(R u91 Z1426 91),Z5162,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2385,(R (R Z6432 u21 21) u85 85),Z2385,Z2385⟩,⟨(R u57 Z3118 57),(R Z7144 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4540 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),Z5655,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2577,(R Z6592 u99 99),Z2577,Z2577⟩,⟨Z3280,Z7376,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3586,Z7504,(R u65 Z33 65)⟩,⟨Z1031,(R (R Z4788 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u101 Z1903 101),Z5970,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z6807 u21 21) u85 85),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3861,(R (R Z7610 u21 21) u85 85),(R u65 Z443 65)⟩,⟨Z1307,(R (R Z4903 u8 8) u72 72),Z1307,Z1307⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z6314 u99 99),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2943 121),Z7074,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z700,Z4162,Z7767,Z700⟩,⟨Z1501,(R Z5189 u120 120),Z1501,Z1501⟩,⟨Z2427,Z6454,Z2427,Z2427⟩,⟨(R u110 Z3187 110),Z7299,(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z826,(R Z4608 u120 120),Z826,Z826⟩,⟨Z1640,(R Z5734 u120 120),Z1640,Z1640⟩,⟨Z2593,Z6625,Z2593,Z2593⟩,⟨Z3303,Z7408,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7531 u99 99),(R u1 Z92 1)⟩,⟨(R u22 (R u6 Z1114 6) 22),(R (R Z4838 u8 8) u72 72),(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,⟨(R u37 Z1972 37),Z6018,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2832,Z6829,Z2832,Z2832⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z3976 u8 8) u72 72),Z7647,(R u74 Z509 74)⟩,⟨(R u27 Z1371 27),Z5026,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6351 u21 21) u85 85),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2975 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z747,Z4264,Z7808,Z747⟩,⟨(R u22 Z1518 22),(R Z5379 u36 36),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u44 Z2454 44),Z6496,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3234,(R (R Z7327 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z913,Z4684,Z913,Z913⟩,⟨Z1657,(R Z5771 u36 36),Z1657,Z1657⟩,⟨Z2649,Z6700,Z2649,Z2649⟩,⟨Z3352,Z7429,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z176,Z3727,(R (R Z7568 u21 21) u85 85),Z176⟩,⟨(R Z1196 u85 85),(R (R Z4857 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6138,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2867,(R Z6854 u99 99),Z2867,Z2867⟩⟩,⟨⟨Z560,(R (R Z4014 u8 8) u72 72),Z7680,Z560⟩,⟨(R u91 Z1393 91),Z5086,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2365 110),Z6400,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3052,Z7118,Z3052,Z3052⟩⟩,⟨⟨Z771,Z4416,Z7850,Z771⟩,⟨(R Z1552 u86 86),(R Z5412 u120 120),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u121 Z2523 121),Z6550,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3264,Z7349,Z3264,Z3264⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4738 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1762,Z5820,Z1762,Z1762⟩,⟨Z2681,Z6745,Z2681,Z2681⟩,⟨Z3390,(R Z7456 u99 99),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,(R (R Z7490 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z1015,(R (R Z4770 u8 8) u72 72),Z1015,Z1015⟩,⟨(R u101 Z1890 101),(R Z5869 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2740 101),Z6789,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z345,Z3818,(R (R Z7594 u21 21) u85 85),Z345⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R Z4888 u8 8) u72 72),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R u110 (R u74 Z2150 74) 110),Z6295,(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,⟨(R u121 Z2930 121),Z7060,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z660,Z4092,Z7744,Z660⟩,⟨(R u91 Z1430 91),Z5171,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2392,(R (R Z6436 u21 21) u85 85),Z2392,Z2392⟩,⟨(R u121 Z3138 121),Z7163,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z804,Z4550,Z804,Z804⟩,⟨Z1620,Z5700,Z1620,Z1620⟩,⟨Z2581,(R Z6600 u99 99),Z2581,Z2581⟩,⟨Z3284,Z7392,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7512,(R u1 Z39 1)⟩,⟨Z1035,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1035,Z1035⟩,⟨(R u101 Z1934 101),(R (R Z5980 u21 21) u85 85),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6813 u21 21) u85 85),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u74 Z491 74),Z3868,(R (R Z7625 u21 21) u85 85),(R u74 Z491 74)⟩,⟨Z1344,Z4945,Z1344,Z1344⟩,⟨(R u44 Z2227 44),Z6330,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2947 57),Z7080,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u110 Z707 110),Z4180,(R Z7773 u99 99),(R u110 Z707 110)⟩,⟨(R u22 Z1505 22),(R Z5276 u36 36),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2432,Z6463,Z2432,Z2432⟩,⟨(R u110 Z3196 110),(R (R Z7307 u21 21) u85 85),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4634 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1644,(R Z5747 u120 120),Z1644,Z1644⟩,⟨Z2606,Z6678,Z2606,Z2606⟩,⟨(R Z3312 u120 120),(R (R Z7412 u21 21) u85 85),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R Z7537 u99 99),(R u65 Z116 65)⟩,⟨Z1154,(R (R Z4844 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u101 Z1987 101),Z6026,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2854 u120 120),Z6836,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3984 u8 8) u72 72),Z7651,(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),Z5035,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6359,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u121 Z2979 121),(R (R Z7102 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z754,Z4288,Z7813,Z754⟩,⟨Z1527,Z5387,Z1527,Z1527⟩,⟨(R u110 Z2465 110),Z6519,(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3241,(R (R Z7331 u21 21) u85 85),Z3241,Z3241⟩⟩,⟨⟨Z929,Z4700,Z929,Z929⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5776 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2656,Z6708,Z2656,Z2656⟩,⟨Z3359,Z7434,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z187,Z3753,(R (R Z7574 u21 21) u85 85),Z187⟩,⟨(R Z1200 u85 85),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2059 u72 72),Z6158,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2871,Z6860,Z2871,Z2871⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4022 u8 8) u72 72),(R Z7688 u99 99),(R u74 Z592 74)⟩,⟨(R u27 Z1399 27),Z5129,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2369 110),(R (R Z6405 u21 21) u85 85),(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨Z3089,Z7125,Z3089,Z3089⟩⟩,⟨⟨Z775,Z4448,Z775,Z775⟩,⟨(R u27 Z1559 27),(R Z5568 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2537,Z6560,Z2537,Z2537⟩,⟨Z3268,Z7354,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4748 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1788 u36 36),(R Z5832 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2688,Z6767,Z2688,Z2688⟩,⟨Z3443,Z7463,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R (R Z7496 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z1021,(R (R Z4776 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1894 101),Z5874,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2764,Z6795,Z2764,Z2764⟩⟩,⟨⟨(R Z349 u72 72),Z3829,(R (R (R Z7600 u21 21) u85 85) u99 99),(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4893 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 (R u74 Z2162 74) 110),(R (R Z6300 u21 21) u85 85),(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,⟨(R u121 Z2934 121),Z7066,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z670,Z4112,Z7759,Z670⟩,⟨Z1477,Z5177,Z1477,Z1477⟩,⟨Z2404,(R (R Z6440 u21 21) u85 85),Z2404,Z2404⟩,⟨(R u121 Z3149 121),Z7167,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z810,(R Z4570 u36 36),Z810,Z810⟩,⟨Z1627,(R Z5716 u36 36),Z1627,Z1627⟩,⟨Z2585,Z6613,Z2585,Z2585⟩,⟨Z3290,(R (R Z7398 u21 21) u85 85),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3620,Z7519,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1039,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1039,Z1039⟩,⟨Z1958,Z5990,Z1958,Z1958⟩,⟨Z2813,(R (R Z6817 u21 21) u85 85),Z2813,Z2813⟩⟩,⟨⟨(R u74 Z498 74),Z3880,(R (R Z7629 u21 21) u85 85),(R u74 Z498 74)⟩,⟨Z1351,Z5011,Z1351,Z1351⟩,⟨(R u44 Z2235 44),Z6337,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2951 57),Z7084,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u110 (R u74 Z716 74) 110),Z4226,(R Z7788 u99 99),(R u110 (R u74 Z716 74) 110)⟩,⟨(R u22 Z1509 22),Z5361,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u44 Z2440 44),Z6477,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u110 Z3201 110),Z7312,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z883,(R Z4660 u120 120),Z883,Z883⟩,⟨Z1649,(R (R Z5757 u36 36) u120 120),Z1649,Z1649⟩,⟨Z2627,Z6686,Z2627,Z2627⟩,⟨Z3317,(R (R Z7418 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3670,Z7545,(R Z139 u99 99)⟩,⟨Z1180,(R (R Z4848 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z2000 101),(R (R Z6118 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2858,Z6844,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3998 u8 8) u72 72),(R Z7657 u99 99),(R u91 Z544 91)⟩,⟨(R u91 Z1384 91),Z5066,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),Z6372,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7106 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z759,Z4304,Z7817,Z759⟩,⟨Z1538,Z5400,Z1538,Z1538⟩,⟨(R u110 Z2475 110),Z6523,(R u110 Z2475 110),(R u110 Z2475 110)⟩,⟨Z3251,Z7335,Z3251,Z3251⟩⟩,⟨⟨Z933,(R Z4712 u120 120),Z933,Z933⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5784 u36 36) u120 120),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2665,Z6733,Z2665,Z2665⟩,⟨Z3376,(R Z7444 u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z191,Z3763,(R (R Z7578 u21 21) u85 85),Z191⟩,⟨(R u22 Z1205 22),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R (R Z2063 u72 72) u120 120),Z6166,(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨Z2875,Z6876,Z2875,Z2875⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4030 u8 8) u72 72),(R Z7703 u99 99),(R u74 Z603 74)⟩,⟨(R u27 Z1403 27),Z5141,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 Z2376 110),(R (R Z6412 u21 21) u85 85),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3100,Z7132,Z3100,Z3100⟩⟩,⟨⟨Z780,(R Z4500 u120 120),Z780,Z780⟩,⟨(R u27 Z1571 27),(R Z5594 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2557,Z6568,Z2557,Z2557⟩,⟨Z3272,Z7360,Z3272,Z3272⟩⟩,⟨⟨Z985,(R (R Z4752 u8 8) u72 72),Z985,Z985⟩,⟨Z1860,(R Z5848 u120 120),Z1860,Z1860⟩,⟨(R Z2695 u120 120),Z6771,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3469,Z7467,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3570,(R (R Z7500 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z1027,(R (R Z4782 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1898 101),Z5946,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2774 u38 38),Z6801,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z429 u10 10),Z3854,(R (R (R Z7604 u21 21) u85 85) u99 99),(R Z429 u10 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2175 44),Z6307,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2939 121),Z7070,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u6 Z679 6),(R Z4152 u36 36),Z7763,(R u6 Z679 6)⟩,⟨Z1496,(R Z5183 u120 120),Z1496,Z1496⟩,⟨Z2414,(R (R Z6445 u21 21) u85 85),Z2414,Z2414⟩,⟨Z3160,Z7171,Z3160,Z3160⟩⟩,⟨⟨Z819,(R Z4578 u36 36),Z819,Z819⟩,⟨Z1632,(R Z5728 u120 120),Z1632,Z1632⟩,⟨Z2589,Z6620,Z2589,Z2589⟩,⟨Z3296,(R Z7402 u99 99),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3637,Z7526,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u22 (R u6 Z1109 6) 22),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u22 (R u6 Z1109 6) 22),(R u22 (R u6 Z1109 6) 22)⟩,⟨(R u37 Z1962 37),(R Z5996 u99 99),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2827,Z6824,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z503 74),Z3886,Z7633,(R u74 Z503 74)⟩,⟨(R u27 Z1362 27),(R (R Z5017 u36 36) u120 120),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6346,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2955 57),Z7090,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z729,Z4250,(R Z7792 u99 99),Z729⟩,⟨Z1513,Z5370,Z1513,Z1513⟩,⟨Z2444,Z6484,Z2444,Z2444⟩,⟨Z3206,(R (R Z7321 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨(R u22 Z896 22),Z4670,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1653,(R Z5765 u36 36),Z1653,Z1653⟩,⟨(R Z2645 u99 99),Z6694,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3327,(R (R Z7422 u21 21) u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3692,Z7564,(R Z165 u36 36)⟩,⟨Z1184,(R (R Z4852 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6128,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2863,(R Z6848 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4006 u8 8) u72 72),Z7664,(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z5082,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2356 110),Z6392,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7113,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z764,Z4380,Z7846,Z764⟩,⟨(R Z1548 u86 86),(R Z5408 u120 120),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2486 u108 108),(R Z6534 u99 99),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3259,Z7341,Z3259,Z3259⟩⟩,⟨⟨(R u27 Z941 27),Z4726,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1754,(R Z5792 u120 120),Z1754,Z1754⟩,⟨(R Z2672 u36 36),Z6737,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3384,Z7450,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3783,(R (R Z7584 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u22 Z1212 22),(R (R Z4876 u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u121 Z2102 121),Z6245,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2879,Z6881,Z2879,Z2879⟩⟩,⟨⟨Z618,(R (R Z4038 u8 8) u72 72),Z7730,Z618⟩,⟨(R u91 Z1422 91),(R (R Z5153 u36 36) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u110 Z2380 110),(R (R Z6417 u21 21) u85 85),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3105,Z7136,Z3105,Z3105⟩⟩,⟨⟨Z787,Z4524,Z787,Z787⟩,⟨(R u91 Z1586 91),(R Z5615 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2570,(R Z6581 u99 99),Z2570,Z2570⟩,⟨Z3276,(R Z7368 u99 99),Z3276,Z3276⟩⟩,⟨⟨Z1003,(R (R Z4760 u8 8) u72 72),Z1003,Z1003⟩,⟨(R Z1867 u99 99),(R Z5853 u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2700,Z6777,Z2700,Z2700⟩,⟨Z3475,Z7482,Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40543 ok40543)
