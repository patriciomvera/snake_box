import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770504547611443392) (lf 8781650074967428808752) (lf 57349)) (node (lf 17044242358287) (lf 9297870667660967264284) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362559533) (lf 1062947927880466446) (lf 4362559533) (lf 4362559533)) (node (lf 57731273482311) (lf 8707583855704349605900) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 6198790635083801870468) (lf 3408183) (lf 130857722298476) (lf 6198790635083801870468)) (node (lf 1368227) (lf 8264916056523206393896) (lf 1368227) (lf 1368227)) (node (lf 14295867593) (lf 999895882286219312) (lf 14295867593) (lf 14295867593)) (node (lf 139104396091621) (lf 8191147080333092323342) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 3288702989) (lf 9298023803242437673012) (lf 3288702989) (lf 3288702989)) (node (lf 981902380739747986) (lf 15972810803) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023603) (lf 990873288056635412) (lf 2023603) (lf 2023603))) (node (node (lf 828750302635278472) (lf 1116987275252531244) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497287824) (lf 693629117391912968) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 53332690034719) (lf 8560081958509419560968) (lf 53332690034719) (lf 53332690034719)) (node (lf 8658067565) (lf 9445795899922336022554) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 1335431) (lf 3195149) (lf 17180917830) (lf 1335431)) (node (lf 122606218076303) (lf 9297933718055750565916) (lf 122606218076303) (lf 122606218076303)) (node (lf 8389042221) (lf 990890334245060628) (lf 8389042221) (lf 8389042221)) (node (lf 57731273498665) (lf 1152998479011299340) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95118293082253) (lf 3293511) (lf 95118293082253) (lf 95118293082253)) (node (lf 6912598055) (lf 1080969474959999016) (lf 6912598055) (lf 6912598055)) (node (lf 745551) (lf 135804450734150) (lf 745551) (lf 745551)) (node (lf 13503516619794991923246) (lf 1062927584633421838) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283283) (lf 3359103) (lf 117110136283283) (lf 117110136283283)) (node (lf 34637904994319) (lf 1080987068354265146) (lf 34637904994319) (lf 34637904994319)) (node (lf 12618104422856248672278) (lf 1112519965682810988) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114389) (lf 8707863083279293595668) (lf 16712114389) (lf 16712114389))) (node (node (lf 837756402579759250) (lf 1135012668878323776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 134152768102578) (lf 1112516660436992008) (lf 134152768102578) (lf 134152768102578)) (node (lf 9371954918370892693662) (lf 1071931485487497224) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2089087) (lf 10738073632) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3375385) (lf 14898937936) (lf 1105927)) (node (lf 35736342732825) (lf 8486367050803601473564) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 16577151002) (lf 12953575611) (lf 12953575611)) (node (lf 128108474212521) (lf 8707863078881247084556) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387271) (lf 3539287) (lf 96216999387271) (lf 96216999387271)) (node (lf 7046832169) (lf 8264952087519248678956) (lf 7046832169) (lf 7046832169)) (node (lf 1941709) (lf 120952453726259) (lf 1941709) (lf 1941709)) (node (lf 9372026984762366017710) (lf 693635711173345300) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838725143) (lf 810731505474502680) (lf 5838725143) (lf 5838725143)) (node (lf 16040452263) (lf 1035951073020133472) (lf 16040452263) (lf 16040452263)) (node (lf 14832853203) (lf 9445372551661757775880) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 8707655920994969059354) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 1135033559599251558) (lf 18143888187405) (lf 18143888187405)) (node (lf 1368215) (lf 98415686500364) (lf 1368215) (lf 1368215)) (node (lf 123710025212065) (lf 8707908112678497615880) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881518900173848766) (lf 8781641058972081029152) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1188963496369373188) (lf 3326241) (lf 1153049056546455632) (lf 1188963496369373188)) (node (lf 106113677893777) (lf 9297915704756752678942) (lf 106113677893777) (lf 106113677893777)) (node (lf 8657575969) (lf 1112510064977739808) (lf 8657575969) (lf 8657575969)) (node (lf 16846266603) (lf 8559982882616152113166) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773261) (lf 3457383) (lf 97317584773261) (lf 97317584773261)) (node (lf 1044931881915957384) (lf 9298167914032467279916) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040845519) (lf 130849870561360) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731837104) (lf 792714903646765076) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 31337759285257) (lf 774711504548495400) (lf 31337759285257) (lf 31337759285257)) (node (lf 1369129474381414440) (lf 9372081019704308629600) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 139103053766869) (lf 84671522357256) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523833435) (lf 1153006175592775706) (lf 8523833435) (lf 8523833435))) (node (node (lf 88521223348365) (lf 8264898033328603856920) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 1153019920293822476) (lf 16711622837) (lf 16711622837)) (node (lf 1053968771944571042) (lf 81373255860236) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304359002353) (lf 11811815472) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 548869) (lf 3227907) (lf 655430) (lf 548869)) (node (lf 52231030431759) (lf 7084306414808068325404) (lf 52231030431759) (lf 52231030431759)) (node (lf 3959857181) (lf 1112473780288176148) (lf 3959857181) (lf 3959857181)) (node (lf 108203214782563847118798886) (lf 96766418878476) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7379454317793767399558) (lf 3522871) (lf 9445732885811436437596) (lf 7379454317793767399558)) (node (lf 6778331171) (lf 6862999535715749363752) (lf 6778331171) (lf 6778331171)) (node (lf 116561924391044) (lf 1062947930162167856) (lf 116561924391044) (lf 116561924391044)) (node (lf 139104127590573) (lf 78070694854670) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004497941) (lf 3506547) (lf 29139004497941) (lf 29139004497941)) (node (lf 59926672416781) (lf 1080981570393391156) (lf 59926672416781) (lf 59926672416781)) (node (lf 1531287651155091476) (lf 17180917879) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 1859795) (lf 1071938082557263892) (lf 1859795) (lf 1859795))) (node (node (lf 32437673615379) (lf 864790094165835828) (lf 32437673615379) (lf 32437673615379)) (node (lf 417811) (lf 98415418064904) (lf 417811) (lf 417811)) (node (lf 69825364451415) (lf 9127378952) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224768221) (lf 8117360113933724549152) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 872488965) (lf 3326221) (lf 1071977664975962182) (lf 872488965)) (node (lf 8191075032088930599054) (lf 7084360458003596869660) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900736126495326236) (lf 1062947928283119636) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1621361843598311464) (lf 1044912086343876620) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 918820095555379332) (lf 3342667) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503532199) (lf 1080980470076440616) (lf 15503532199) (lf 15503532199)) (node (lf 876611) (lf 135805256138822) (lf 876611) (lf 876611)) (node (lf 140203907735787) (lf 122055320911886) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136316053) (lf 3211649) (lf 117110136316053) (lf 117110136316053)) (node (lf 11142112670088899641358) (lf 1080987068756918336) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 135254360342678) (lf 8559919828922833928200) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980549813) (lf 720660607472500762) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983952621714) (lf 1035944472192270420) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93696104730989123072213014) (lf 1153019920025387016) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329693) (lf 127552476479496) (lf 70925010329693) (lf 70925010329693)) (node (lf 115457138711704186634616894) (lf 1062937480238071840) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617368583) (lf 3162395) (lf 17180917840) (lf 2617368583)) (node (lf 10625756967207516225564) (lf 131954818383900) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325103) (lf 1112516661644951578) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579048063144) (lf 666610814874189838) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 927828394321764486) (lf 3277149) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 31339370061833) (lf 7084387488397454164012) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906480269) (lf 122052099571763) (lf 15906480269) (lf 15906480269)) (node (lf 9372022478413690945710) (lf 8191048004439824875540) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429659287) (lf 774704907478728732) (lf 14429659287) (lf 14429659287)) (node (lf 131403384938639) (lf 131956697792612) (lf 131403384938639) (lf 131403384938639)) (node (lf 16846151899) (lf 666607516339306504) (lf 16846151899) (lf 16846151899)) (node (lf 13872528070710259515448) (lf 990876586591436826) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129505521677) (lf 1144052853481914492) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543157) (lf 9395658764) (lf 4362543157) (lf 4362543157)) (node (lf 123709958095008) (lf 5460875833932270125068) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023841377) (lf 8781650066171335786528) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1188972293469052932) (lf 3260709) (lf 122060555403356) (lf 1188972293469052932)) (node (lf 123705863905425) (lf 1080958479172468766) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197744817) (lf 135801497763888) (lf 141300197744817) (lf 141300197744817)) (node (lf 1958123) (lf 720654011073822734) (lf 1958123) (lf 1958123))) (node (node (lf 792721505079378060) (lf 3228009) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12550791341) (lf 1144046258291195948) (lf 12550791341) (lf 12550791341)) (node (lf 184724396580942) (lf 140746079264848) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007699) (lf 8560081965106489327636) (lf 1007699) (lf 1007699))) (node (node (lf 10330428896601853558792) (lf 1008898685172187176) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030849705) (lf 1117024664419237990) (lf 132503030849705) (lf 132503030849705)) (node (lf 139103322218709) (lf 8707556831907562078216) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599019) (lf 129752707727386) (lf 16980599019) (lf 16980599019))) (node (node (lf 720662262378037388) (lf 6641602569237720039448) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416524441) (lf 1112477078420455438) (lf 12416524441) (lf 12416524441)) (node (lf 7315726437) (lf 8707529812508821061644) (lf 7315726437) (lf 7315726437)) (node (lf 141304358904001) (lf 120958090969136) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 129749620490310) (lf 548871)) (node (lf 88521357615247) (lf 1080956280014962716) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389091357) (lf 81368558493716) (lf 8389091357) (lf 8389091357)) (node (lf 131407277777063) (lf 8707655913298387664908) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 221195) (lf 3309885) (lf 221195) (lf 221195)) (node (lf 10773132750418941853700) (lf 8412526037910170271784) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 56630687948871) (lf 16576544838) (lf 56630687948871) (lf 56630687948871)) (node (lf 9298240007368015970476) (lf 1044913185855422478) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 83418980732527781374738436) (lf 3408249) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234829) (lf 1080990366486544436) (lf 7315234829) (lf 7315234829)) (node (lf 16443482325) (lf 1071977669606621276) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897477251082) (lf 1144013271063314484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466515) (lf 12013600776) (lf 1466515) (lf 1466515)) (node (lf 105785658228184424664121374) (lf 1062924286098456584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224653533) (lf 87966299504672) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 106501) (lf 3260687) (lf 1071978764487606342) (lf 106501)) (node (lf 8191210140077751713934) (lf 9297969746852769595420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 1112485875318915098) (lf 4362592287) (lf 4362592287)) (node (lf 128108608659657) (lf 120955675049996) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1171471) (lf 3260753) (lf 1171471) (lf 1171471)) (node (lf 15503515783) (lf 1080989266169593896) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 135805658841158) (lf 1695949) (lf 1695949)) (node (lf 140203907735759) (lf 8560280120191559106574) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7822230218758660702340) (lf 16107307075) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819243183) (lf 1080990367291850816) (lf 12819243183) (lf 12819243183)) (node (lf 6241869907) (lf 6493893499862860808200) (lf 6241869907) (lf 6241869907)) (node (lf 991351) (lf 8560009910810986151962) (lf 991351) (lf 991351))) (node (node (lf 2214830107) (lf 131956428898400) (lf 2214830107) (lf 2214830107)) (node (lf 1515671) (lf 666609718650896396) (lf 1515671) (lf 1515671)) (node (lf 70925010329633) (lf 8191345235418162102280) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358887647) (lf 122056528871456) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9597689991) (lf 3293467) (lf 1071977664975962192) (lf 9597689991)) (node (lf 88521357631633) (lf 1080987066340999196) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325167) (lf 135800424022048) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 8559955861018387841038) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 3211615) (lf 79724190736521) (lf 79724190736521)) (node (lf 128104984289447) (lf 8265006130714777223212) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449747535) (lf 127555362160720) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363561) (lf 720657308937617428) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14429708439) (lf 1134992877669023772) (lf 14429708439) (lf 14429708439)) (node (lf 26941189365801) (lf 1080987070233313366) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810525) (lf 8191020976244990836744) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 1071941381092065306) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6241361941) (lf 7084252369413516525592) (lf 6241361941) (lf 6241361941)) (node (lf 4362543145) (lf 990890333708189708) (lf 4362543145) (lf 4362543145)) (node (lf 1859683) (lf 78074720927756) (lf 1859683) (lf 1859683)) (node (lf 70927023611969) (lf 8781713116566119088160) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 110511187370119) (lf 3457327) (lf 140752253354076) (lf 110511187370119)) (node (lf 8264866511433774596240) (lf 1080969474288910366) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197695649) (lf 12013928496) (lf 141300197695649) (lf 141300197695649)) (node (lf 68726792478765) (lf 8560009904213916385294) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (node (lf 12550791331) (lf 1080987067548958766) (lf 12550791331) (lf 12550791331)) (node (lf 184724396580942) (lf 14764925020) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023669) (lf 9932685332) (lf 2023669) (lf 2023669))) (node (node (lf 88520954929289) (lf 1116985076229275688) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751766673) (lf 9372081032898448162936) (lf 106114751766673) (lf 106114751766673)) (node (lf 139103053717661) (lf 720650712538939400) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816731) (lf 8560280126788628873242) (lf 17114816731) (lf 17114816731))) (node (node (lf 990878240020267148) (lf 8265006119719660945432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228341787) (lf 135799216062478) (lf 4228341787) (lf 4228341787)) (node (lf 15638241507) (lf 84671790792716) (lf 15638241507) (lf 15638241507)) (node (lf 141304224686273) (lf 130853695766576) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 14898937926) (lf 1106053)) (node (lf 122606352326799) (lf 7084324429206577840156) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362444829) (lf 135799618797588) (lf 4362444829) (lf 4362444829)) (node (lf 1108016365787996326) (lf 999876089399001100) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1206988891270258698) (lf 3547567) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 10773348927599370584068) (lf 7084387486198430908456) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 12027736550504384708614) (lf 2023494) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076833839) (lf 9530114062) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83418980840616371656237060) (lf 3539321) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 130304007577741) (lf 8265006138411358617658) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 1112516666208354398) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566565) (lf 8191345242015231868948) (lf 8389566565) (lf 8389566565))) (node (node (lf 102814874558611) (lf 1008911879311720512) (lf 102814874558611) (lf 102814874558611)) (node (lf 7852204085) (lf 1112511162878771208) (lf 7852204085) (lf 7852204085)) (node (lf 9371954918371161194702) (lf 990866690986868744) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153060609606975708) (lf 1044923081460072480) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1122437) (lf 3195157) (lf 1071986461069115462) (lf 1122437)) (node (lf 53328528793629) (lf 9297996768450533867548) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341883) (lf 135800021450778) (lf 8523341883) (lf 8523341883)) (node (lf 136905372803301) (lf 130851279847436) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961593105863866925062) (lf 3490133) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2751782921) (lf 9372080988917983051816) (lf 2751782921) (lf 2751782921)) (node (lf 1925327) (lf 655411) (lf 1925327) (lf 1925327)) (node (lf 140203773485231) (lf 8781695092272004923406) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1677910035) (lf 138554572242955) (lf 1677910035) (lf 1677910035)) (node (lf 105015240155279) (lf 1144046259633373248) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376087579) (lf 8190993954647226564616) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 96767358402586) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069845) (lf 131956697333860) (lf 51129237069845) (lf 51129237069845)) (node (lf 1466519) (lf 806241099718197260) (lf 1466519) (lf 1466519)) (node (lf 70925010214945) (lf 8560289124092278980616) (lf 70925010214945) (lf 70925010214945)) (node (lf 140203773386943) (lf 140748226822176) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11208351879) (lf 3178785) (lf 1071978764487606352) (lf 11208351879)) (node (lf 106113677910161) (lf 1144046257217454108) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362543153) (lf 135800424103968) (lf 4362543153) (lf 4362543153)) (node (lf 8255299691) (lf 6493947546356924235790) (lf 8255299691) (lf 8255299691))) (node (node (lf 97316511015049) (lf 3440993) (lf 97316511015049) (lf 97316511015049)) (node (lf 128104984289417) (lf 1144024268058640428) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302181903) (lf 129750358917200) (lf 5302181903) (lf 5302181903)) (node (lf 132507057856689) (lf 8191075026037589147668) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13745439023113) (lf 837756401773658142) (lf 13745439023113) (lf 13745439023113)) (node (lf 11215908654132681343016) (lf 1135039062526099552) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12839492374438441861148) (lf 9445399573259522048008) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1121531563521933496) (lf 999883785980477466) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506840682651) (lf 6346436649659320827928) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639513) (lf 1112511163147206668) (lf 8120639513) (lf 8120639513)) (node (lf 15772459235) (lf 5903624713299868942348) (lf 15772459235) (lf 15772459235)) (node (lf 70926620958785) (lf 999895880608301104) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 92919001391241) (lf 3244337) (lf 140752387571806) (lf 92919001391241)) (node (lf 8265006124671490523280) (lf 6641602578033813061672) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1153027620231119008) (lf 990890336124108848) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429788191944845590572) (lf 792711604440793102) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (node (lf 128655344107682) (lf 9297996781644673400884) (lf 128655344107682) (lf 128655344107682)) (node (lf 6107619411) (lf 16577708126) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 1062930883168223252) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349897) (lf 837764098355052588) (lf 101715631349897) (lf 101715631349897)) (node (lf 7084346957107568115856) (lf 1112467182413004808) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9298167940976811278492) (lf 792708306576998408) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2072701) (lf 8707863086577828479002) (lf 2072701) (lf 2072701))) (node (node (lf 52229017165851) (lf 6641539521041959993372) (lf 52229017165851) (lf 52229017165851)) (node (lf 16845889723) (lf 16577052686) (lf 16845889723) (lf 16845889723)) (node (lf 16443580645) (lf 720652911562194956) (lf 16443580645) (lf 16443580645)) (node (lf 9482770506747171700960) (lf 8707854091473201627184) (lf 9482770506747171700960) (lf 9482770506747171700960)))))) (node (node (node (node (node (lf 90117) (lf 9482761497348356702400) (lf 8707908134668730171440) (lf 90117)) (node (lf 52228882915343) (lf 6346436651858344083484) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362559517) (lf 1071955127135223822) (lf 4362559517) (lf 4362559517)) (node (lf 61029942616135) (lf 8781370831999322030092) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7379382255801213173892) (lf 3424567) (lf 140753327095916) (lf 7379382255801213173892)) (node (lf 1859747) (lf 8412490009113151242280) (lf 1859747) (lf 1859747)) (node (lf 15369674953) (lf 1112511165563125808) (lf 15369674953) (lf 15369674953)) (node (lf 132507057823917) (lf 8560081961807954444302) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161240211) (lf 3359091) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 1008916279774150708) (lf 7315267629) (lf 7315267629)) (node (lf 1744981) (lf 15973376110) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 999880487445594132) (lf 2056419) (lf 2056419))) (node (node (lf 828750302635262088) (lf 864786795630952494) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 434227) (lf 1112473779482869768) (lf 434227) (lf 434227)) (node (lf 69825498701911) (lf 8707655911099364409352) (lf 69825498701911) (lf 69825498701911)) (node (lf 8658067549) (lf 792721500045443104) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 1335443) (lf 3244301) (lf 999920069864292422) (lf 1335443)) (node (lf 122606218043535) (lf 6641611578635998052380) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389042205) (lf 1112510064172433428) (lf 8389042205) (lf 8389042205)) (node (lf 66527500754985) (lf 9395896332) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112710479126669) (lf 3162443) (lf 112710479126669) (lf 112710479126669)) (node (lf 11342766243) (lf 9298023796645367906344) (lf 11342766243) (lf 11342766243)) (node (lf 876623) (lf 122057803939910) (lf 876623) (lf 876623)) (node (lf 13503584176538449985582) (lf 1071934784022380558) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 86321931657349) (lf 3383707) (lf 86321931657349) (lf 86321931657349)) (node (lf 61026184060943) (lf 9298167921729048674362) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631447) (lf 630578719320277000) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114357) (lf 8707908119275567382548) (lf 16712114357) (lf 16712114357))) (node (node (lf 981871590655615122) (lf 1144019868133081152) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1098979476296319124) (lf 1062947927477813256) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9371950412022486253726) (lf 1152996279988125704) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726687) (lf 990879885126402080) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1006706695) (lf 3408153) (lf 15570108496) (lf 1006706695)) (node (lf 53330676293657) (lf 1080969474154692636) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 990890334647713818) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803273) (lf 5682263785514463297550) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938927759) (lf 3539291) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825541129) (lf 8486313016404165951532) (lf 3825541129) (lf 3825541129)) (node (lf 1679501) (lf 120958292295760) (lf 1679501) (lf 1679501)) (node (lf 8855513644349823500462) (lf 693635711844433940) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893331) (lf 109961364504600) (lf 10268893331) (lf 10268893331)) (node (lf 12819226767) (lf 131956429357152) (lf 12819226767) (lf 12819226767)) (node (lf 16846135515) (lf 5682263782215928414216) (lf 16846135515) (lf 16846135515)) (node (lf 66528306077753) (lf 8781442897289941483546) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2214830101) (lf 136355549151352) (lf 2214830101) (lf 2214830101)) (node (lf 2023591) (lf 135799081844748) (lf 2023591) (lf 2023591)) (node (lf 141302345490593) (lf 8781695088973470040072) (lf 141302345490593) (lf 141302345490593)) (node (lf 9408965512754617893054) (lf 9445723845626832846880) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1188972292462395396) (lf 3178789) (lf 1071986461069115472) (lf 1188972292462395396)) (node (lf 123705863938193) (lf 6641602572536254922782) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862469153) (lf 1112516662047604768) (lf 70922862469153) (lf 70922862469153)) (node (lf 1941739) (lf 8707556835206096961550) (lf 1941739) (lf 1941739))) (node (node (lf 97317584773257) (lf 3506535) (lf 97317584773257) (lf 97317584773257)) (node (lf 8560118009301034123400) (lf 9150620983040286703660) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14966972559) (lf 135805658841168) (lf 14966972559) (lf 14966972559)) (node (lf 1153054011731804336) (lf 96766955749396) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 31338296188937) (lf 810740301567524904) (lf 31338296188937) (lf 31338296188937)) (node (lf 97318524526737) (lf 1080990369707769956) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510733455517) (lf 8117261021547782684680) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523833403) (lf 120956614574106) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506840682645) (lf 1080956279746527256) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526441) (lf 806225706689396750) (lf 12953526441) (lf 12953526441)) (node (lf 1876069) (lf 8117234002149041668108) (lf 1876069) (lf 1876069)) (node (lf 141304359002337) (lf 999895880608383024) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 90119) (lf 3318163) (lf 120952453726278) (lf 90119)) (node (lf 86441664369572614550798358) (lf 900812294920142876) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389091381) (lf 792714901700608020) (lf 8389091381) (lf 8389091381)) (node (lf 108203214755541699262988326) (lf 8117360102938608271372) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7379454317793767399556) (lf 3440955) (lf 8707908158857985982556) (lf 7379454317793767399556)) (node (lf 3557138473) (lf 7084360464600666636328) (lf 3557138473) (lf 3557138473)) (node (lf 125358017413252) (lf 1062946277069520944) (lf 125358017413252) (lf 125358017413252)) (node (lf 9298240007368016167116) (lf 9530032142) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46731190542357) (lf 3539315) (lf 46731190542357) (lf 46731190542357)) (node (lf 368653) (lf 8486511179185817124916) (lf 368653) (lf 368653)) (node (lf 14832804051) (lf 17181892736) (lf 14832804051) (lf 14832804051)) (node (lf 1859763) (lf 1153002877057892372) (lf 1859763) (lf 1859763))) (node (node (lf 50029859659795) (lf 109963243552820) (lf 50029859659795) (lf 50029859659795)) (node (lf 1482931) (lf 135798813409288) (lf 1482931) (lf 1482931)) (node (lf 52232909938719) (lf 990866690986786824) (lf 52232909938719) (lf 52232909938719)) (node (lf 139105067180253) (lf 8191147090228696973344) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1409359877) (lf 3162383) (lf 1153042459476590662) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 900818891990007836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11658900732827557789724) (lf 1071955127537877012) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1621361843598295080) (lf 1062926485121794060) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 918828891648401540) (lf 3178833) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745419427) (lf 1080987067146305576) (lf 11745419427) (lf 11745419427)) (node (lf 876635) (lf 129754385449030) (lf 876635) (lf 876635)) (node (lf 132507192090799) (lf 127552879132686) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6641530511650192507012) (lf 3309953) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11142328850567662002214) (lf 9150593972437638709312) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 135254830145686) (lf 8707493781512778776584) (lf 135254830145686) (lf 135254830145686)) (node (lf 16443547861) (lf 720660608143589402) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 131955623592020) (lf 1286173) (lf 1286173)) (node (lf 1515699) (lf 806222408020246540) (lf 1515699) (lf 1515699)) (node (lf 53332690051105) (lf 129751499767816) (lf 53332690051105) (lf 53332690051105)) (node (lf 115457138711701987074490430) (lf 1071944679627030560) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4764852231) (lf 3195163) (lf 999920069864292432) (lf 4764852231)) (node (lf 10625756967207516225560) (lf 1135017067730141212) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325087) (lf 1062947928685772826) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052579047833768) (lf 666610815545278478) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927837190414786694) (lf 3293533) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 57727649128457) (lf 1080966176693501996) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 122057803939920) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 8559982885914686996500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546515) (lf 810733704497758236) (lf 10671546515) (lf 10671546515)) (node (lf 131404458745999) (lf 131956832010342) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967070875) (lf 666607517010395144) (lf 14967070875) (lf 14967070875)) (node (lf 13872496543863466164280) (lf 999883785980395546) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6241394717) (lf 6198808653873847435288) (lf 6241394717) (lf 6241394717)) (node (lf 3825639465) (lf 12013633548) (lf 3825639465) (lf 3825639465)) (node (lf 1153045214564941984) (lf 6493893502061884063756) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023841345) (lf 9445732852826087604256) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 84122371432583) (lf 3309861) (lf 127558113624156) (lf 84122371432583)) (node (lf 123708011454617) (lf 9150359766565317345310) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744801) (lf 98418102501424) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925347) (lf 87970459942926) (lf 1925347) (lf 1925347))) (node (node (lf 792721505079378056) (lf 3309929) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 15772016813) (lf 8265006131814288850990) (lf 15772016813) (lf 15772016813)) (node (lf 184724396580942) (lf 140754065293392) (lf 184724396580942) (lf 184724396580942)) (node (lf 811091) (lf 8707655917696434176020) (lf 811091) (lf 811091))) (node (node (lf 10330428900450345598984) (lf 1026913083681701928) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783057) (lf 1135043461646352504) (lf 106114751783057) (lf 106114751783057)) (node (lf 123709890928797) (lf 8781343808202534502408) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599003) (lf 130852219371546) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 1080958478769815576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711622825) (lf 806241099852414990) (lf 16711622825) (lf 16711622825)) (node (lf 7852597349) (lf 6493947545257412608012) (lf 7852597349) (lf 7852597349)) (node (lf 141304224751857) (lf 122057602613296) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 286739) (lf 3178761) (lf 130849266335814) (lf 286739)) (node (lf 122606352326811) (lf 9297915703657241051164) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362510381) (lf 98416223371284) (lf 4362510381) (lf 4362510381)) (node (lf 1108016365787996386) (lf 76971183226892) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1155085) (lf 3326269) (lf 1155085) (lf 1155085)) (node (lf 10773348927599370633250) (lf 1080962877890134056) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12027736550504854511682) (lf 573491) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9298226494919463764140) (lf 1062927584633339918) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980840616371656237074) (lf 3424633) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11879686285) (lf 9298194940028278063156) (lf 11879686285) (lf 11879686285)) (node (lf 14832803989) (lf 1153042462899437660) (lf 14832803989) (lf 14832803989)) (node (lf 8121131109) (lf 129752305074196) (lf 8121131109) (lf 8121131109))) (node (node (lf 85232590957988797898440714) (lf 864793392700719162) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482805) (lf 16577003528) (lf 1482805) (lf 1482805)) (node (lf 123710025162911) (lf 1071931485487415304) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527069) (lf 10737991712) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 172037) (lf 3293455) (lf 1153043558988234822) (lf 172037)) (node (lf 1318945) (lf 7084387479601361141788) (lf 1318945) (lf 1318945)) (node (lf 8523358271) (lf 98416626024474) (lf 8523358271) (lf 8523358271)) (node (lf 128108608659625) (lf 122055186694156) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 25840603750407) (lf 3293521) (lf 25840603750407) (lf 25840603750407)) (node (lf 8486285992611741450374) (lf 1080990365681238056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794253) (lf 140749501890630) (lf 1794253) (lf 1794253)) (node (lf 140203907735727) (lf 9445723835731228196878) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230220957683957892) (lf 774706001822973982) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702671) (lf 9298194946625347829824) (lf 11879702671) (lf 11879702671)) (node (lf 8255152219) (lf 639585919246123016) (lf 8255152219) (lf 8255152219)) (node (lf 1040503) (lf 8781370839695903424538) (lf 1040503) (lf 1040503))) (node (node (lf 51129505521691) (lf 1117015862554853472) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023609) (lf 806229005090111500) (lf 2023609) (lf 2023609)) (node (lf 70925010313297) (lf 8560280116893024223240) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887615) (lf 127554087092256) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134560903) (lf 3326235) (lf 1153042459476590672) (lf 10134560903)) (node (lf 106113677910173) (lf 9298167905236374257692) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325151) (lf 87966299349024) (lf 17114325151) (lf 17114325151)) (node (lf 7315742819) (lf 8707529813608332689422) (lf 7315742819) (lf 7315742819))) (node (node (lf 88520417992845) (lf 3277151) (lf 88520417992845) (lf 88520417992845)) (node (lf 128104447402121) (lf 1080969475228434476) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465167) (lf 135805256138832) (lf 5436465167) (lf 5436465167)) (node (lf 132507192074417) (lf 720657309608706068) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429642887) (lf 756691608480841758) (lf 14429642887) (lf 14429642887)) (node (lf 35737416622125) (lf 1080989269927690336) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725987057755) (lf 8559955857719852957704) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284712) (lf 1153006175592693786) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6241361933) (lf 900805697581842456) (lf 6241361933) (lf 6241361933)) (node (lf 4362543129) (lf 999876089398845452) (lf 4362543129) (lf 4362543129)) (node (lf 6913040483) (lf 8559928838321111941132) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590881) (lf 96762392526896) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110512261111943) (lf 3522863) (lf 127558247841886) (lf 110512261111943)) (node (lf 8265006124671624773784) (lf 131954818400286) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197630113) (lf 11812134960) (lf 141300197630113) (lf 141300197630113)) (node (lf 1639378441399517284) (lf 8707583856803861233678) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1812111379) (lf 3244397) (lf 1812111379) (lf 1812111379)) (node (lf 102266259734690) (lf 7084387492795500675124) (lf 102266259734690) (lf 102266259734690)) (node (lf 22549364817) (lf 16577691740) (lf 22549364817) (lf 22549364817)) (node (lf 2056437) (lf 990873288056553492) (lf 2056437) (lf 2056437))) (node (node (lf 88520954912905) (lf 1134999474738790440) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607917) (lf 630578718045208584) (lf 132504104607917) (lf 132504104607917)) (node (lf 9298167940976811344076) (lf 87970057289736) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816699) (lf 8707854079378573721626) (lf 17114816699) (lf 17114816699))) (node (node (lf 990879889489035404) (lf 131954818351128) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8254873627) (lf 98415820800014) (lf 8254873627) (lf 8254873627)) (node (lf 15906676963) (lf 8117261023746805940236) (lf 15906676963) (lf 15906676963)) (node (lf 141303956250849) (lf 140749300564016) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 15570108486) (lf 1204357)) (node (lf 122608365609119) (lf 8264916049926136627228) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389140525) (lf 12013699092) (lf 8389140525) (lf 8389140525)) (node (lf 1108016365720846502) (lf 1044912086343794700) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9887652997285959254020) (lf 3162439) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 10773348927599370633220) (lf 8412553059507934543912) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 98531217821735768159698950) (lf 120952453644339) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324271) (lf 990869989521752078) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 129754184654988) (lf 1080969476167958586) (lf 129754184654988) (lf 129754184654988)) (node (lf 1761367) (lf 1062971569863491678) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 8560280123490093989908) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073885339) (lf 1035933477075992640) (lf 120409073885339) (lf 120409073885339)) (node (lf 434197) (lf 1044909887320383496) (lf 434197) (lf 434197)) (node (lf 8265145767599913156766) (lf 999873890375827464) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1153060609606910172) (lf 1062937480237989920) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 10000375941) (lf 3227925) (lf 1153051255569743942) (lf 10000375941)) (node (lf 35736342749209) (lf 900825489059872796) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228243487) (lf 10335182874) (lf 4228243487) (lf 4228243487)) (node (lf 132506789388489) (lf 140746884644876) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593105864873598986) (lf 3424599) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26940786663433) (lf 6862999537914772619308) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925339) (lf 1466448) (lf 1925339) (lf 1925339)) (node (lf 140203773452463) (lf 9445777878926756741134) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080579607) (lf 138554572243011) (lf 2080579607) (lf 2080579607)) (node (lf 131404458762415) (lf 9298276011418640646208) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107586587) (lf 8559928836122088685576) (lf 6107586587) (lf 6107586587)) (node (lf 2089207) (lf 8117360110635189665818) (lf 2089207) (lf 2089207))) (node (node (lf 1946378253) (lf 1135032460087623780) (lf 1946378253) (lf 1946378253)) (node (lf 1564839) (lf 792710508217499660) (lf 1564839) (lf 1564839)) (node (lf 12987084341976450695200) (lf 8707863076682223829000) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445881521099734106334) (lf 8191345248612301635616) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 747680011046158471) (lf 3211553) (lf 1153043558988234832) (lf 747680011046158471)) (node (lf 123705863954577) (lf 9372062967922403770396) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362543137) (lf 12013797408) (lf 4362543137) (lf 4362543137)) (node (lf 13355992209000642732130) (lf 693632412638461966) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 97317584773263) (lf 3514795) (lf 97317584773263) (lf 97317584773263)) (node (lf 128105521160329) (lf 1080980470344876076) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449862223) (lf 135805524607056) (lf 7449862223) (lf 7449862223)) (node (lf 141303419347121) (lf 8707583860102396117012) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 18143619768329) (lf 864777999537930270) (lf 18143619768329) (lf 18143619768329)) (node (lf 11215908654132681343016) (lf 1144046261780856928) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12839492372788973043740) (lf 6493947543058389352456) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315186360) (lf 1044919782925271066) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86322065875085) (lf 6641584554839210524696) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 1044912086343639052) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 6493920523659648335884) (lf 15369789603) (lf 15369789603)) (node (lf 14167680482238421467200) (lf 1044931877553094704) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 110511187435657) (lf 3309873) (lf 129757942218856) (lf 110511187435657)) (node (lf 1335331) (lf 6862963506918730334248) (lf 1335331) (lf 1335331)) (node (lf 1153027620231053472) (lf 1112510066051481648) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1639378441399468076) (lf 792711605111881742) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10403094675) (lf 3162479) (lf 10403094675) (lf 10403094675)) (node (lf 128655344124066) (lf 8265006135112823734324) (lf 128655344124066) (lf 128655344124066)) (node (lf 14430150867) (lf 16577790056) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 1071938082557181972) (lf 2056439) (lf 2056439))) (node (node (lf 720660063086346376) (lf 954857688666898476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8855301943827497320616) (lf 806225706286743560) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9298154428528259072156) (lf 96766150443016) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68727732019293) (lf 8707908122574102265882) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 18144022421519) (lf 6862900449926877265948) (lf 18144022421519) (lf 18144022421519)) (node (lf 16845856923) (lf 990890333842407438) (lf 16845856923) (lf 16845856923)) (node (lf 16443613413) (lf 87970325725196) (lf 16443613413) (lf 16443613413)) (node (lf 9482770506747171700928) (lf 8781641067768174051376) (lf 9482770506747171700928) (lf 9482770506747171700928)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 8781695110963702595632) (lf 155653)) (node (lf 52231030431771) (lf 6641584557038233780252) (lf 52231030431771) (lf 52231030431771)) (node (lf 8389140539) (lf 1153019920428040206) (lf 8389140539) (lf 8389140539)) (node (lf 57731273252903) (lf 792710504929165324) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7379454313395251101828) (lf 3473719) (lf 8707863122861712195676) (lf 7379454313395251101828)) (node (lf 3020234787) (lf 1080958479843557416) (lf 3020234787) (lf 3020234787)) (node (lf 15369674885) (lf 1044933531652653104) (lf 15369674885) (lf 15369674885)) (node (lf 139104396091565) (lf 8707655914397899292686) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288702989) (lf 1035937877538422836) (lf 3288702989) (lf 3288702989)) (node (lf 1531274456545771540) (lf 16577839214) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2056403) (lf 1044916484390387732) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 1008901983707070510) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 806241099449761800) (lf 483379) (lf 483379)) (node (lf 53332690001951) (lf 8781442887394336833544) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389501021) (lf 792721500716531744) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 89070240841860) (lf 3260685) (lf 1044956066809086022) (lf 89070240841860)) (node (lf 122608365592719) (lf 1080959578549895196) (lf 122608365592719) (lf 122608365592719)) (node (lf 8388976669) (lf 999897533499818004) (lf 8388976669) (lf 8388976669)) (node (lf 66527500738601) (lf 990868890010124300) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112711552966797) (lf 3195211) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745435815) (lf 9371810772940340330536) (lf 11745435815) (lf 11745435815)) (node (lf 647179) (lf 135804584968262) (lf 647179) (lf 647179)) (node (lf 13503584176538181550126) (lf 1152999578523009038) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (node (lf 61026049777679) (lf 1135039059975962682) (lf 61026049777679) (lf 61026049777679)) (node (lf 135254830145746) (lf 630578719991365640) (lf 135254830145746) (lf 135254830145746)) (node (lf 16980549861) (lf 8781695095570539806740) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983952629915) (lf 123158725263456) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1098979476296319124) (lf 1112518859460280328) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843297) (lf 120955406614536) (lf 1843297) (lf 1843297)) (node (lf 70927023595583) (lf 999887084515360800) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 15838576720) (lf 4764803079)) (node (lf 10625612834976808796184) (lf 9298023790048298139676) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575583) (lf 1112510064575086618) (lf 12953575583) (lf 12953575583)) (node (lf 136905372803241) (lf 5903624714399380570126) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124972175) (lf 3178845) (lf 113810124972175) (lf 113810124972175)) (node (lf 7046897705) (lf 1080962878158569516) (lf 7046897705) (lf 7046897705)) (node (lf 15906611405) (lf 120954265763920) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762365821102) (lf 84672327663636) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10671562903) (lf 1008889889079164952) (lf 10671562903) (lf 10671562903)) (node (lf 16040583343) (lf 1144037464077221984) (lf 16040583343) (lf 16040583343)) (node (lf 14832853147) (lf 5903624711100845686792) (lf 14832853147) (lf 14832853147)) (node (lf 70926621024313) (lf 84667764621338) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 51129505521685) (lf 138554572406908) (lf 51129505521685) (lf 51129505521685)) (node (lf 2023575) (lf 98415686582284) (lf 2023575) (lf 2023575)) (node (lf 141302345474209) (lf 8781713103371979554824) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105473) (lf 8560289137286418513952) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740061028098481635332) (lf 3195173) (lf 1153051255569743952) (lf 9740061028098481635332)) (node (lf 123708011454621) (lf 7084324430306089467934) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268019740704) (lf 1062937480237834272) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943843) (lf 8781343811501069385742) (lf 16040943843) (lf 16040943843))) (node (node (lf 720655664502898824) (lf 3539303) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1044936280432255112) (lf 1117024660526923820) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 16040714383) (lf 140746078945331) (lf 16040714383) (lf 16040714383)) (node (lf 1153054011597586608) (lf 8117360107336654782484) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 84626873552489231146975240) (lf 864783497096069160) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783081) (lf 1117024664285020260) (lf 106114751783081) (lf 106114751783081)) (node (lf 139103053766813) (lf 8191047997842755108872) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255266875) (lf 122056126218266) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506840682637) (lf 9150341748868272947224) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526425) (lf 806229005224329230) (lf 12953526425) (lf 12953526425)) (node (lf 7047258211) (lf 8191020978444014092300) (lf 7047258211) (lf 7047258211)) (node (lf 141304359002305) (lf 1044931877553176624) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 155655) (lf 3326211) (lf 122052099571782) (lf 155655)) (node (lf 86441664369572614550765582) (lf 8412471988117571960860) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 3959791645) (lf 806241100255068180) (lf 3959791645) (lf 3959791645)) (node (lf 108203214782563847118569510) (lf 8191147079233580695564) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 106507) (lf 3195197) (lf 8781713149551467921500) (lf 106507)) (node (lf 6778363945) (lf 900818892795314216) (lf 6778363945) (lf 6778363945)) (node (lf 125358554284164) (lf 1112518862144634928) (lf 125358554284164) (lf 125358554284164)) (node (lf 9298240007368016167084) (lf 990869989521670158) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 892973) (lf 1080987067951611956) (lf 892973) (lf 892973)) (node (lf 121510330785941) (lf 999920075568562268) (lf 121510330785941) (lf 121510330785941)) (node (lf 1728691) (lf 120956211920916) (lf 1728691) (lf 1728691))) (node (node (lf 85231410240267290920763402) (lf 131953476108340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1532083) (lf 98415418146824) (lf 1532083) (lf 1532083)) (node (lf 69825364451359) (lf 999873890375745544) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719085) (lf 8707655924293503942688) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 73733) (lf 3211535) (lf 1044957166320730182) (lf 73733)) (node (lf 8191210140627843104910) (lf 8486313007608072929308) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11658900736126092673052) (lf 1112519959777230868) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 132506789404901) (lf 1071933684510752780) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 918828892453732493) (lf 3211601) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15503515811) (lf 9298167911833444024360) (lf 15503515811) (lf 15503515811)) (node (lf 745483) (lf 135805524607046) (lf 745483) (lf 745483)) (node (lf 140203907735783) (lf 129751902421006) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822122132367603810436) (lf 3342721) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11142328850567594819598) (lf 9298167925027583557696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 5460875831733246869512) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 87971265249306) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236565) (lf 131955757809750) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564857) (lf 1112467182681440268) (lf 1564857) (lf 1564857)) (node (lf 70925010329681) (lf 130851011411976) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358985967) (lf 1153009474127659040) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4764917767) (lf 3244315) (lf 1044956066809086032) (lf 4764917767)) (node (lf 10625756967207516209176) (lf 1080981568782778396) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325179) (lf 1112518860668239898) (lf 17114325179) (lf 17114325179)) (node (lf 9150666052578913616040) (lf 81373390077966) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927837191354318991) (lf 3342685) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 57728185999369) (lf 9297996777246626889772) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465223) (lf 122053777408080) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363565) (lf 8707556838504631844884) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429642899) (lf 864776900026302492) (lf 14429642899) (lf 14429642899)) (node (lf 8781505959783715618958) (lf 136355549610104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569883) (lf 81372987424776) (lf 14698569883) (lf 14698569883)) (node (lf 141303956283625) (lf 1044919782925189146) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946329101) (lf 6346382606463792283672) (lf 1946329101) (lf 1946329101)) (node (lf 3825639449) (lf 9396215820) (lf 3825639449) (lf 3825639449)) (node (lf 140752589668512) (lf 639588117598289932) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023808609) (lf 8707908125872637149216) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 110510650499207) (lf 3326245) (lf 129757136912476) (lf 110510650499207)) (node (lf 123708011454609) (lf 1080962877219045406) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 135801497845808) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056427) (lf 8117288046444081840142) (lf 2056427) (lf 2056427))) (node (node (lf 792721505079361672) (lf 3441003) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550774947) (lf 1008916279371497518) (lf 12550774947) (lf 12550774947)) (node (lf 22549241934) (lf 14764703795) (lf 22549241934) (lf 22549241934)) (node (lf 679987) (lf 8781442893991406600212) (lf 679987) (lf 679987))) (node (node (lf 88520954929301) (lf 1035920282936459304) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849681) (lf 1144050660901109880) (lf 132503030849681) (lf 132503030849681)) (node (lf 139103322218701) (lf 9445426594857286320136) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980598971) (lf 140747824168986) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084564) (lf 9371720692151699734552) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16711622809) (lf 1112485874513608718) (lf 16711622809) (lf 16711622809)) (node (lf 7852630117) (lf 693631313126834188) (lf 7852630117) (lf 7852630117)) (node (lf 141304224751809) (lf 127555160834096) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 140746078945350) (lf 548883)) (node (lf 88521357582479) (lf 6641602571436743295004) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362510365) (lf 81371846983700) (lf 4362510365) (lf 4362510365)) (node (lf 9076870068535266394278) (lf 9395814412) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1206980094170578948) (lf 3350935) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 10773348923201055637508) (lf 9297969753449839362088) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 12027664488512300269574) (lf 1466438) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9298240007367613317292) (lf 1071934784022298638) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 83418980840614172431630340) (lf 3449251) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 15906250925) (lf 1135039059573309492) (lf 15906250925) (lf 15906250925)) (node (lf 134705007206549) (lf 1153057309057876060) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131093) (lf 130851816718356) (lf 8121131093) (lf 8121131093))) (node (node (lf 87421711769747) (lf 131953878761530) (lf 87421711769747) (lf 87421711769747)) (node (lf 466997) (lf 990890333439754248) (lf 466997) (lf 466997)) (node (lf 140202833862815) (lf 1152996279988043784) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131228) (lf 990879885126320160) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3326223) (lf 1062977062656868422) (lf 9463472261)) (node (lf 18144022470681) (lf 8264979100320919928860) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341807) (lf 135800021368858) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803303) (lf 127552744914956) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961448981879698046982) (lf 3342673) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1384489) (lf 1117024660258488360) (lf 1384489) (lf 1384489)) (node (lf 1925325) (lf 140746079264838) (lf 1925325) (lf 1925325)) (node (lf 140203773485287) (lf 8560289127390813863950) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7822230220957885309060) (lf 131952938606636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 1117024661869101120) (lf 16040468655) (lf 16040468655)) (node (lf 6241869851) (lf 78074452492296) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 792718201510559770) (lf 974951) (lf 974951))) (node (node (lf 15944730714125) (lf 1135030261064368224) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564851) (lf 1112473779751305228) (lf 1564851) (lf 1564851)) (node (lf 53332555735073) (lf 8707854069482969071624) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358756543) (lf 129753110380576) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 1044957166320730192) (lf 11208302727)) (node (lf 106113677910169) (lf 8486529180390187106332) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 98417028759584) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 8781316789903305113614) (lf 8255283307) (lf 8255283307))) (node (node (lf 97316511015053) (lf 3318163) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716705222793) (lf 9298023798844391161900) (lf 101716705222793) (lf 101716705222793)) (node (lf 6375989319) (lf 129749620490291) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363505) (lf 87970862596116) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7895918115861830975622) (lf 774706006990356510) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 1080990369439334496) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492374438441861204) (lf 8707529810309797806088) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445854497302812360888) (lf 10335420442) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521223397525) (lf 8264843990133075312664) (lf 88521223397525) (lf 88521223397525)) (node (lf 3825541145) (lf 999897532962947084) (lf 3825541145) (lf 3825541145)) (node (lf 7181492323) (lf 8707502790911056789516) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590849) (lf 11811733552) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110510650499205) (lf 3178801) (lf 129757271130206) (lf 110510650499205)) (node (lf 8265006124671624773776) (lf 1080987066475216926) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869299194036617376) (lf 16577331248) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1639370194860933164) (lf 8781370833098833657870) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1812127763) (lf 3260781) (lf 1812127763) (lf 1812127763)) (node (lf 128654538801314) (lf 8264979113515059462196) (lf 128654538801314) (lf 128654538801314)) (node (lf 1728595) (lf 14899634270) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 999880487445512212) (lf 2007267) (lf 2007267))) (node (node (lf 101715631349909) (lf 1144006673993547816) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751733905) (lf 806221308240166920) (lf 106114751733905) (lf 106114751733905)) (node (lf 8265136760400524181660) (lf 8707583853505326350344) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16846119099) (lf 8781641055673546145818) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 1080987066072563736) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909018) (lf 135799216144398) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134706081112293) (lf 8559982881516640485388) (lf 134706081112293) (lf 134706081112293)) (node (lf 141303956250817) (lf 8191345257408394657840) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 15838576710) (lf 1335429)) (node (lf 87421577519247) (lf 1080958479038251036) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389140509) (lf 16577101844) (lf 8389140509) (lf 8389140509)) (node (lf 1908841) (lf 1062926485121712140) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 3211591) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154452519) (lf 9297996775047603634216) (lf 3154452519) (lf 3154452519)) (node (lf 15638012041) (lf 120958292295750) (lf 15638012041) (lf 15638012041)) (node (lf 69826438291503) (lf 999877188910710798) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 9298023806540972556346) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 1112518865902731368) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980582645) (lf 8707854076080038838292) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008776339) (lf 131954281414720) (lf 102815008776339) (lf 102815008776339)) (node (lf 958517) (lf 1044933528968298504) (lf 958517) (lf 958517)) (node (lf 9371954918371161194654) (lf 1044909887320621064) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1139548161054703836) (lf 1071944679626948640) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1155205) (lf 3277077) (lf 1153052355081388102) (lf 1155205)) (node (lf 53328528793625) (lf 7896071240443822080028) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341871) (lf 12013748250) (lf 8523341871) (lf 8523341871)) (node (lf 132506789388457) (lf 8707854071681992327180) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81605370723245044522893318) (lf 3473751) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825606697) (lf 7084360466799689891884) (lf 3825606697) (lf 3825606697)) (node (lf 128657491869900) (lf 974928) (lf 128657491869900) (lf 128657491869900)) (node (lf 140203773255855) (lf 5903651739295679725588) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5838675991) (lf 702645114417414168) (lf 5838675991) (lf 5838675991)) (node (lf 131403519221903) (lf 9372062987713613070400) (lf 131403519221903) (lf 131403519221903)) (node (lf 104576584825608357357961242) (lf 8707502788712033533960) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023655) (lf 8191147086930162090010) (lf 2023655) (lf 2023655))) (node (node (lf 51129237069837) (lf 131956831551590) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564823) (lf 1112485874379390988) (lf 1564823) (lf 1564823)) (node (lf 12987084341976450596896) (lf 8781650052977196253192) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445881521099734106302) (lf 8560280130087163756576) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1122313) (lf 3277089) (lf 1062977062656868432) (lf 1122313)) (node (lf 106113677893785) (lf 9372080982320913285148) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362477601) (lf 16577200160) (lf 4362477601) (lf 4362477601)) (node (lf 16040960235) (lf 693632413309550606) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417976457) (lf 3408231) (lf 88520417976457) (lf 88520417976457)) (node (lf 828759099802173576) (lf 1080981569856520236) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6375989263) (lf 130849266335795) (lf 6375989263) (lf 6375989263)) (node (lf 141303419314353) (lf 8781370836397368541204) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 18143619751945) (lf 1008893187614048286) (lf 18143619751945) (lf 18143619751945)) (node (lf 1369121227842879528) (lf 9298276029010826690656) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12839492374438441811996) (lf 693629114103578632) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523849851) (lf 1062934181703188506) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572230805) (lf 6862945483724127797272) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416622761) (lf 1044933529236733964) (lf 12416622761) (lf 12416622761)) (node (lf 15772475619) (lf 666609715362562060) (lf 15772475619) (lf 15772475619)) (node (lf 14167680482238421270592) (lf 1062946276331012144) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 110512261177481) (lf 3326257) (lf 130857453863016) (lf 110512261177481)) (node (lf 319523) (lf 7084324435803647606824) (lf 319523) (lf 319523)) (node (lf 1153027619828400288) (lf 999895880608145456) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 139104127639781) (lf 96766553096206) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 8486367063997741006900) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 15839158380) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 1153002877057810452) (lf 2023651) (lf 2023651))) (node (node (lf 828750302635278484) (lf 1035922481959714860) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8855234388183685070992) (lf 693629112828510216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9298167940976408625308) (lf 8117360100739585015816) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389615709) (lf 8781695098869074690074) (lf 8389615709) (lf 8389615709))) (node (node (lf 34636831121423) (lf 7084261378811794538524) (lf 34636831121423) (lf 34636831121423)) (node (lf 1126004372998078618) (lf 999897533097164814) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099008067021611234) (lf 8117288045344570212364) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9482770506747171569856) (lf 8560289146082511536176) (lf 9482770506747171569856) (lf 9482770506747171569856)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 8781713125362212110384) (lf 286725)) (node (lf 52228882882575) (lf 6862945485923151052828) (lf 52228882882575) (lf 52228882882575)) (node (lf 3959857197) (lf 806229005626982420) (lf 3959857197) (lf 3959857197)) (node (lf 61029808365639) (lf 792710505600253964) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7379454317793297612932) (lf 3506487) (lf 8781650099156684619868) (lf 7379454317793297612932)) (node (lf 3557105699) (lf 8264925063722461151272) (lf 3557105699) (lf 3557105699)) (node (lf 125358554317000) (lf 1062946276330856496) (lf 125358554317000) (lf 125358554317000)) (node (lf 139104127590605) (lf 8781442890692871716878) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 131954818580532) (lf 7315267629) (lf 7315267629)) (node (lf 1531287650685304852) (lf 17180917811) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056371) (lf 1062930883168305172) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 837768496401563700) (lf 32437673631771) (lf 32437673631771)) (node (lf 417827) (lf 1112485874110955528) (lf 417827) (lf 417827)) (node (lf 69825498701855) (lf 74772159971336) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768237) (lf 96767761055776) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1089541) (lf 3293453) (lf 1062970465587003462) (lf 1089541)) (node (lf 7010483411371519295630) (lf 6862999529118679597084) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11658630516849915559964) (lf 1044933529773604884) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1621353597059760168) (lf 999876089399083020) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 774704907479523460) (lf 3260747) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11342766215) (lf 131954818482216) (lf 11342766215) (lf 11342766215)) (node (lf 745539) (lf 127555362160710) (lf 745539) (lf 745539)) (node (lf 132507192090855) (lf 120955809267726) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108257235077) (lf 3473791) (lf 117108257235077) (lf 117108257235077)) (node (lf 61027123585039) (lf 9298122889031309770816) (lf 61027123585039) (lf 61027123585039)) (node (lf 1108007568553951382) (lf 76974940848136) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549845) (lf 8781713109969049321492) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983818403986) (lf 16107765904) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 134152566751380) (lf 1071955126732570632) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332690051153) (lf 122054918258696) (lf 53332690051153) (lf 53332690051153)) (node (lf 115457138711704186634747966) (lf 1044923081460154400) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1543626759) (lf 3490073) (lf 15972810832) (lf 1543626759)) (node (lf 10625756950164884652056) (lf 1008916278163537948) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114341567) (lf 1044933530176258074) (lf 17114341567) (lf 17114341567)) (node (lf 132506789159081) (lf 6493920524759159963662) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 783713206245908614) (lf 3195229) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7046766601) (lf 9297969755648862617644) (lf 7046766601) (lf 7046766601)) (node (lf 14832738445) (lf 135804450734160) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762097385646) (lf 8117261028144852451348) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893319) (lf 131951597060120) (lf 10268893319) (lf 10268893319)) (node (lf 16040452239) (lf 1035953272043389028) (lf 16040452239) (lf 16040452239)) (node (lf 14967070931) (lf 6493920521460625080328) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950943288) (lf 10335338522) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214830093) (lf 139654084034686) (lf 2214830093) (lf 2214830093)) (node (lf 9076653869361316282518) (lf 76973800554508) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140752589668572) (lf 9445795890026731372552) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023841401) (lf 8707863089876363362336) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1188972293469052934) (lf 3227941) (lf 1153052355081388112) (lf 1188972293469052934)) (node (lf 106113677861009) (lf 7822194193255813709854) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691323553) (lf 98418102419504) (lf 106115691323553) (lf 106115691323553)) (node (lf 16846282987) (lf 720654010402734094) (lf 16846282987) (lf 16846282987))) (node (node (lf 792713258540826760) (lf 3211625) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11745468579) (lf 1135039059036438572) (lf 11745468579) (lf 11745468579)) (node (lf 130856783569038) (lf 140749501890640) (lf 130856783569038) (lf 130856783569038)) (node (lf 958547) (lf 8191147083631627206676) (lf 958547) (lf 958547))) (node (node (lf 10330428900450345598996) (lf 109962438246440) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97318524493969) (lf 1135039062794535012) (lf 97318524493969) (lf 97318524493969)) (node (lf 123709890928845) (lf 8559982879317617229832) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114833147) (lf 127553684439066) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572181645) (lf 9297915701458217795608) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711688377) (lf 1112473779885522958) (lf 16711688377) (lf 16711688377)) (node (lf 7315693667) (lf 8559955859918876213260) (lf 7315693667) (lf 7315693667)) (node (lf 141304358969537) (lf 1062946276331094064) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 286727) (lf 3514795) (lf 127550328799302) (lf 286727)) (node (lf 88521357615255) (lf 8486258964412544385052) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389091373) (lf 1112485874916261908) (lf 8389091373) (lf 8389091373)) (node (lf 131407277777123) (lf 8560081960708442816524) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 122891) (lf 3277117) (lf 8707908159957497610334) (lf 122891)) (node (lf 6778429481) (lf 8264952085320225423400) (lf 6778429481) (lf 6778429481)) (node (lf 125358554316932) (lf 12013142086) (lf 125358554316932) (lf 125358554316932)) (node (lf 8855504637150434525356) (lf 999877188910628878) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83417800140907063963435012) (lf 3375481) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315234829) (lf 9298167918430513791028) (lf 7315234829) (lf 7315234829)) (node (lf 14295916693) (lf 1112511168515915868) (lf 14295916693) (lf 14295916693)) (node (lf 9224480056518695862450) (lf 122055723565076) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590831888008332066826) (lf 1135006071808557108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466531) (lf 74774777298952) (lf 1466531) (lf 1466531)) (node (lf 69825364418591) (lf 1044909887320539144) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719069) (lf 8781442900588476366880) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 1062971565098647622) (lf 1409392645)) (node (lf 8191210140627843072142) (lf 1080962877084827676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592303) (lf 806241100657721370) (lf 4362592303) (lf 4362592303)) (node (lf 136904835916005) (lf 1152998479011381260) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918828892453707908) (lf 3244369) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15503581351) (lf 9371954888128416448552) (lf 15503581351) (lf 15503581351)) (node (lf 12175328519692063621130) (lf 130853897093190) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507192058031) (lf 130851414065166) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957885309074) (lf 16107307019) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702695) (lf 9371954901322555981888) (lf 11879702695) (lf 11879702695)) (node (lf 6376104027) (lf 5682236760618164142088) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 8117288053041151606810) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143888236557) (lf 1035951069262037088) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515687) (lf 806225706555179020) (lf 1515687) (lf 1515687)) (node (lf 53332689952801) (lf 140746616209416) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358985951) (lf 120957017227296) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4765048839) (lf 3277083) (lf 1062970465587003472) (lf 4765048839)) (node (lf 88521357631641) (lf 8486511165991677591580) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819226783) (lf 87965628260384) (lf 12819226783) (lf 12819226783)) (node (lf 1925227) (lf 8117234003248553295886) (lf 1925227) (lf 1925227))) (node (node (lf 927837191354310790) (lf 3162463) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318121824393) (lf 900825490133614636) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 135804584968272) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 8781343814799604269076) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546503) (lf 131951865495580) (lf 10671546503) (lf 10671546503)) (node (lf 1450033) (lf 1144046260975550548) (lf 1450033) (lf 1450033)) (node (lf 16846119067) (lf 8117233999950018412552) (lf 16846119067) (lf 16846119067)) (node (lf 136905641238713) (lf 1062934181703106586) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237020685) (lf 6641530511643681980440) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639541) (lf 16577036300) (lf 8120639541) (lf 8120639541)) (node (lf 140752589652128) (lf 639588118269378572) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023808577) (lf 8781695102167609573408) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 92919001325703) (lf 3440943) (lf 130856648556636) (lf 92919001325703)) (node (lf 7084274890716363292816) (lf 8265006123018195828766) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197695665) (lf 11811577904) (lf 141300197695665) (lf 141300197695665)) (node (lf 1941613) (lf 8191075022739054264334) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 15772115117) (lf 8486511175887282241582) (lf 15772115117) (lf 15772115117)) (node (lf 184724396580942) (lf 14765416540) (lf 184724396580942) (lf 184724396580942)) (node (lf 111830139851395718072385586) (lf 81369229738004) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84122774184073) (lf 131952670801960) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 1144052859924365436) (lf 106114751766697) (lf 106114751766697)) (node (lf 139103322218653) (lf 720650711867850760) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816747) (lf 8191345245313766752282) (lf 17114816747) (lf 17114816747))) (node (node (lf 990879889489084556) (lf 1080962876816392216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1531963) (lf 98415820718094) (lf 1531963) (lf 1531963)) (node (lf 130307766132963) (lf 693631313797922828) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224686305) (lf 129754184122416) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 14764703814) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 6862963500321660567580) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389140533) (lf 98416223453204) (lf 8389140533) (lf 8389140533)) (node (lf 1108013067185963174) (lf 990868890010042380) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1206988890263601156) (lf 3375425) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 10773348927599102148612) (lf 9371756729744811786280) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 12027736546106338197510) (lf 974918) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 1152999578522927118) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371454885892) (lf 3506553) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218125) (lf 1144046258828066868) (lf 15906218125) (lf 15906218125)) (node (lf 16443416725) (lf 1044957171353976926) (lf 16443416725) (lf 16443416725)) (node (lf 8121131061) (lf 140747421515796) (lf 8121131061) (lf 8121131061))) (node (node (lf 102815008792731) (lf 1135009370343440442) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639445) (lf 999897532694511624) (lf 3825639445) (lf 3825639445)) (node (lf 140202699612319) (lf 9127460872) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153060609606975724) (lf 999887084515278880) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 10000343173) (lf 3178773) (lf 1153049056546455622) (lf 10000343173)) (node (lf 35736342749213) (lf 1080966175619760156) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341791) (lf 98416626106394) (lf 4228341791) (lf 4228341791)) (node (lf 132506789404841) (lf 129751768203276) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961593097067773902854) (lf 3391829) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3288670247) (lf 9298275998224501112872) (lf 3288670247) (lf 3288670247)) (node (lf 1794255) (lf 140754065293382) (lf 1794255) (lf 1794255)) (node (lf 131407411994799) (lf 8707908115977032499214) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237015) (lf 1135001672419401772) (lf 1237015) (lf 1237015)) (node (lf 97318524477583) (lf 1135039060378615872) (lf 97318524477583) (lf 97318524477583)) (node (lf 8255168603) (lf 8117206978352254140424) (lf 8255168603) (lf 8255168603)) (node (lf 974935) (lf 792718202181648410) (lf 974935) (lf 974935))) (node (node (lf 1946378261) (lf 1144037460319125600) (lf 1946378261) (lf 1946378261)) (node (lf 1466535) (lf 792710503654096908) (lf 1466535) (lf 1466535)) (node (lf 70925010313249) (lf 8781641045777941495816) (lf 70925010313249) (lf 70925010313249)) (node (lf 140204578824415) (lf 130852622024736) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 1062971565098647632) (lf 10134610055)) (node (lf 123705863954585) (lf 1135039057962696732) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592305) (lf 87968916832288) (lf 4362592305) (lf 4362592305)) (node (lf 7449960547) (lf 9445399576558056931342) (lf 7449960547) (lf 7449960547))) (node (node (lf 88520417992841) (lf 3375457) (lf 88520417992841) (lf 88520417992841)) (node (lf 128105521225897) (lf 131954818514988) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449731143) (lf 129754385449040) (lf 7449731143) (lf 7449731143)) (node (lf 141303419347177) (lf 8117288049742616723476) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1253401) (lf 810734804009386014) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 1117024664016584800) (lf 35737416605737) (lf 35737416605737)) (node (lf 12839366271999406669852) (lf 8781316786604770230280) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153058410315284664) (lf 990876586591518746) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521223397517) (lf 6346391613663047041048) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639529) (lf 999876091076919308) (lf 8120639529) (lf 8120639529)) (node (lf 15504023779) (lf 5682263784414951669772) (lf 15504023779) (lf 15504023779)) (node (lf 70926889394241) (lf 990888681219342384) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 110511187370117) (lf 3211569) (lf 130856782774366) (lf 110511187370117)) (node (lf 8265006124671624741008) (lf 1144046257351671838) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1153027620231119024) (lf 990888681219186736) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1639378441399517228) (lf 9445453619753585475598) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 5570256915) (lf 3309933) (lf 5570256915) (lf 5570256915)) (node (lf 128655344124076) (lf 1080966177230372916) (lf 128655344124076) (lf 128655344124076)) (node (lf 5839167571) (lf 14899142750) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 1044916484390305812) (lf 2007251) (lf 2007251))) (node (node (lf 101715094446217) (lf 810742500590780460) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607889) (lf 806222407751811080) (lf 132504104607889) (lf 132504104607889)) (node (lf 9298167940976811344028) (lf 792708305905909768) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9372081034554964132026) (lf 8560289133987883630618) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022454287) (lf 1144046256949018648) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325083) (lf 12013649934) (lf 12819325083) (lf 12819325083)) (node (lf 15906709733) (lf 720652910891106316) (lf 15906709733) (lf 15906709733)) (node (lf 141303419248833) (lf 8560280138883256778800) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 15972810822) (lf 1204359)) (node (lf 105014032031887) (lf 9150359765465805717532) (lf 105014032031887) (lf 105014032031887)) (node (lf 3557138461) (lf 990873288056397844) (lf 3557138461) (lf 3557138461)) (node (lf 66527500755045) (lf 1071933684510670860) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95117487743109) (lf 3227975) (lf 95117487743109) (lf 95117487743109)) (node (lf 6912548903) (lf 8265006128515753967656) (lf 6912548903) (lf 6912548903)) (node (lf 15570903176) (lf 120954265763910) (lf 15570903176) (lf 15570903176)) (node (lf 13503584176538450182222) (lf 1044913185855504398) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941189316623) (lf 131954818629690) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641372183) (lf 1071984262045827123) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114405) (lf 8781641052375011262484) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073901723) (lf 1116998270368809024) (lf 120409073901723) (lf 120409073901723)) (node (lf 101167217918100) (lf 1044909888327450632) (lf 101167217918100) (lf 101167217918100)) (node (lf 9371954918371161129118) (lf 1062924286098538504) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1153060609204256988) (lf 1153009474127577120) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1220741) (lf 3326229) (lf 14764703824) (lf 1220741)) (node (lf 53330676293663) (lf 8265006121918684200988) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341855) (lf 10335739930) (lf 8523341855) (lf 8523341855)) (node (lf 136904835899561) (lf 8560289126291302236172) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 87420906365063) (lf 3490135) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288670217) (lf 900818893063749676) (lf 3288670217) (lf 3288670217)) (node (lf 1810637) (lf 2023504) (lf 1810637) (lf 1810637)) (node (lf 9372026984762366017742) (lf 6493947549655459119124) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080563219) (lf 774702708455473176) (lf 2080563219) (lf 2080563219)) (node (lf 11745419407) (lf 9372081002112122585152) (lf 11745419407) (lf 11745419407)) (node (lf 14967087323) (lf 8781289765007005958152) (lf 14967087323) (lf 14967087323)) (node (lf 2023639) (lf 8560081968405024210970) (lf 2023639) (lf 2023639))) (node (node (lf 6241361947) (lf 1117019161089736806) (lf 6241361947) (lf 6241361947)) (node (lf 2023615) (lf 76970511982604) (lf 2023615) (lf 2023615)) (node (lf 141302345490653) (lf 9445732839631948070920) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099733975230) (lf 8707854082677108604960) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740061028098481635332) (lf 3293473) (lf 1071984262045827152) (lf 9740061028098481635332)) (node (lf 123705863938201) (lf 6641584558137745408030) (lf 123705863938201) (lf 123705863938201)) (node (lf 8657575985) (lf 990879885126164512) (lf 8657575985) (lf 8657575985)) (node (lf 15906726115) (lf 84671925010446) (lf 15906726115) (lf 15906726115))) (node (node (lf 97316510998665) (lf 3424615) (lf 97316510998665) (lf 97316510998665)) (node (lf 1044936280432255142) (lf 1080987067414741036) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7449731087) (lf 130853897093200) (lf 7449731087) (lf 7449731087)) (node (lf 1085498367919587504) (lf 792714902975676436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 31338296188949) (lf 131951999713310) (lf 31338296188949) (lf 31338296188949)) (node (lf 1369129474381430828) (lf 9372063005305799114848) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709890978005) (lf 693629114774667272) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615707) (lf 1071941381092147226) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230797) (lf 7084306412609045069848) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 1071955127001006092) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 666609716033650700) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002361) (lf 1071953475719970864) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 110512261243017) (lf 3359031) (lf 140753058660456) (lf 110512261243017)) (node (lf 811043) (lf 900814494748737576) (lf 811043) (lf 811043)) (node (lf 581699) (lf 999897535378866224) (lf 581699) (lf 581699)) (node (lf 130307900350637) (lf 8117360104038119899150) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (node (lf 401453) (lf 1080969475765305396) (lf 401453) (lf 401453)) (node (lf 14430134419) (lf 16577822828) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 9932767252) (lf 2023635) (lf 2023635))) (node (node (lf 828746454143238280) (lf 131952939237420) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8855301943827497320592) (lf 806229004821676040) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1826911) (lf 8191147077034557440008) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 8781713113267584204826) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52229017165839) (lf 1080950782456741916) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362559541) (lf 1044933529370951694) (lf 4362559541) (lf 4362559541)) (node (lf 1892455) (lf 8560009903114404757516) (lf 1892455) (lf 1892455)) (node (lf 9482770506746634698944) (lf 8707863098672456384560) (lf 9482770506746634698944) (lf 9482770506746634698944)))))))
set_option maxRecDepth 524288 in
private def p38776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x480e2df859ea403399c6fb91ff1add35262698d491d1547ee2698e8aa3eb1c9c3cb4d499a92128c80e867711e2247443b84cb23ea117c1af831d019a034c8fd51ff80a2034406451fb90ee132c22f835f063a033406891faa3fb072c2ac51fb9ade16e48fcc8ad09e547d6251901d0cee23c448e887708be47be15f83609a93128c80e867711ee235441384d3094a35246e691c10132468c0dd802f03563a3472d91f71c913526251901d0cee23dc46a882711e2247443b84cb094a47d48f791f11a46470404c91a3037600bc0d58d8b1aba35248fbc0fb0f3d47c602880d7019147be8f8805123de033a8fad01d1c2a47ce01491c0a3e30d3c07680cd23df0c7422f835ea3db10a41f791eb8cd20bea8f4ce1d0996129441091cd013201440e380c901ae3e6a8f3c1c701314786267902f23c206ac0df81d11e9e3be48f2c0fb23c7152c0d151e18942156446488fd116213ca8efc677203947762b791db95aa02844d051d38946474c81751d9898e034c8ebc1e5015147562518f9b23a70c1c33b51d18b3e2ca48e7c6a90dc1473641088f1094619dc6c88e1d239700a404b51c9857e471e27991c586c2470e8c388b2a383128c8d251bf8e7e1cec2d151938b4a464c2bc51bd876e1c2c30a51bb8da61b0a8dcc095103e208448d891d109220540c7800d00c546de06d91af867a032a8c7c219231d464e8c984cd235e16cc81051b18052018a8c9d1b1232546d67cd91a31bed46c626684d109a646bc2da91b0a36708641108f28a363407c25984b10b4a1ec42cf8e8b04323e4a8d7c4bf099a405a8d6c1af22fa03cc8a7484f91fa213a87ec6c50daa0c6a106c6d50d8904fe0c88193027e43f410651ab8f62167a8d4c039010d469e16090eaa2a323bc47b891b11aa21244139150a34b466404b51a38f0a0c440e991a18cee428404c519fa2e2232a8cec46b08e20f1a8cdc391071e00928ccd0a10ced465e83485b51f6146560bc8082a32713348c8c4cf203143a601482cb21d1463e1a380cea31b1de433b518b90061acc3fe5189868e032a8c3c8d510f5461610c859aa307006c8c0c4c9015d45fe01f84bf0a26122286ac4c521a945f6046802f038202528bdc08501060fa40be5179842a085c1e35177853e42428bac5b509e545ce017809b214219d28b8c8d511ed168626180ae8b3b168425b859c8d6312e425d859a8d531ac435484bca2df0534293512d8e76113489647bf8e761efa8b6c76d0f2d20ae415891b102545ae1d883ad046145a62e08578915322a42575167812e459627591639052225445a51619046018c8afc90d102d4576416915b923a23c23abc7390ead45664918920a2af14e4101818ea2ab098423d515381e6063a8a8c095000a063a8a7c18f229b429440f514b82a2452627d8528a28f227c486882ea28b0aa430b51438bde1c3a8a0c7390c7e1d52893c739224d44fe3828798a27b1144361513b841643f61d490fd10a937ce0e88df2a2731cec3b387baa26f247c45b487f901e05a23a5c3a90e9621fc491890ea26b245448949178e4a1e62407c80f122d0e9e1c583a687471d9c3cb422d87160f6c1d1422984520ef41165133923a216a422c9151089240645e88e192022382898c7390e460f843aa4843923e210a481c84102cd204640889030ddd44be2eb8616a25b1dcc3df512b902221fc1d4512982ce42be1d490af1081449e38e87549d7b072475e4847837a06bc76b480f901e211a892c38d0e761dcc38743a187160e821d2c38b0749448e3b387bca243050c0bf511f91fa20f23cfc54503450e7e1c5839e8f371e7c379879a9413282454584091531447639c871f21e1446e392879d22331c0c2fe51178e72445a44bc7270f3910be217846588ca0ea48578896a1df1ce4877447d8e7a0ab42ef861483071bcc382851882f7060c1d8817a88f711f41d6847aa22f0fac3908758a22b2cd45b587cb16d9444e0f191118a2615d2887c213221b03ec0d1510b83ca442601e80a8a20f0784475c03b015111be2378469078d202e40588eaa20b0f8c1719103877611da880c4c70076079c054475b87ce1d6a5b4c03d16d143fe43790fd922a220a87cc73921f143ee01e84c3015543e61f5875aa1ef0f8c1f48276a1eb23c448e88e6924f249c438c90110e143ce0a4818085cb0aa430c42e185c20ebc17250f187d61d62877c3ed0eb143b638f8752a1d700c418090e9812e439e1ae90e59042247443b50e3866a1b0a870c82521bf23f446450dd8bd20b1c14a50db89fa1c3a86cc7250e1d435e01682c700c5435633184bca1a7197425e50d185061c3a867c3170d1d43360b9812a90d7235443550cb8a8e1c3a864c04b218f0c8c05c50c58a9612f284fc031213e025a861c7850cf1025e0468096a1830afc85fc04500c51d5e38e87568173023c05c50bd8666032a85dc2d9010942e60428083216f0fa416f50b5923e241244dc91b113542ce43290b1923a2052857c92310fd42b602580b8a157207c854c91b1055429e0b883c6a14b246c42450a39096247441650a191ee2354413509f852a4276411909b921a219a84cc5e90ce9048e27b85208237046c0918024a12f1cf415483c6a12b11343b983fca12713940674b698986122a55ac3e504ba05f216bcb690c422ad2168c2d705a20f1a848c5d30c112b8e398873515c5) (ReplayFast.packedGroup 6 0x20a49294ddd87b611d2414d009203a134c268853f097e21143bc84cb0f0220a46ee8bf11d2a464e74b85bf2297480c3d88573229616626eec4d31bba134429f91e7108a1de426591e9239a11744e488271042235448e887b10b60d7c18e80cd03ea088412485a5232615cc28981e8905321143c084d10a7e12fc8f38779069e132c25180e901da01448f4845d239a272441388290072235444a88f710f622d433a835f0bc60c7424780cf0a2608840f4919309e5473629f8bc31c42387c2df92030f6215e42b98221044616648e681e8a3d313448f48f9c9bbb377473381c71b99494e8c89008a06322dc80984db201922de26884cf2061210e42188b6a4a303cc08743a38a7e480c1d1859ea16342c4478524f8596018a926c3ef05f1492e14182faa357170c8d552498dea1c0c3ce5247a05e468c8115245894a128c710903b234640aa691c4a50946348c6c891a31b15490e3d886c4a4831c743ce5113897e444a91fc15700bd48f615f8d90a47721248a9522b83ae48ac054523990ee223648e888ca46f2a741ff8a94a46b23c433b523387ca11d2918c5a90ab148be1f18476a45b129425088ef11ee246c46a8849104e063c002809aa45712cc0d15153894a12848a94d6f923621246b78190a45305cc0415227894a128c81c8e1f234640a2911c0192311211642290089e5312ec17d4ed18a06156a6fbc54b035137b611091f69bbb37741108ded1e5206ec6fb4ddd83563b446fb8ded0386152c8868ddc9da306ac0e381d3037607347ca8f2923ee3b4290dc8fd111d479e18383051c39477e44a8828908b21148fd51d382ae01826a4c4a5037602624e4c4a523cd21164e481f5099e134425284a1108a0864108903123a63d2c477891b1092477c6a48e18a3bf132c25284a101a635bc0c881bf036e408c8808ef49adf0fbc1a3866905f600840654d5d8f6214fc26381e70b7e15d48e68598908b21148c84b8b8da21eb43624845939207d417f84a3044221145c58f931aba06c47a78f530cee16e490d485d91fa21726aec45d0946484c22e903b0b72092442f8cb191aa21ec8f7484585fe27240fa8221196235bc22e91df1aba06c44224d5d8996128c7a78d5d0cee014406888f10196247418e922190ee0d7a422c4cb0946211433b8d9100a203448c4484588ba134426984a5094223bc47888f51236247447e884910b621dc4478191031e09141af8361085a0fc407980f5053a0f2c1968169108a21ba8efc9c903ea0bfc1a791df1bdb071c0d88deca3bf129425191df1bda46847a751df8946477c25284a111de475648d884903220d1c8d9c3ef22a319a418d82f69adf27240fa8cb10996129425091d51ade46cc0288347019603446fb8d49837645425c5ccb10f623524911845d05fe132c25192210cee409c90c8b8b10ee489648e88c6a44319a49105223939207d425284a123aa46cc7ca88ef11e206fc48d891d109220540c78005001a487e15f80629a9327241108d49240a32c290cc35f06c20c741659035242f1b44903c6690d89481626391e98a7e47862659214a39b14342944d4980ba0bfc658834f099612948e680ed123a21dc6a48f9b1c3a11740e3835f01320c7441380cb11aa008444891ec9a93132c251867723e623d46fb8ded11fa11740d8888f068e032c65ac02123d932c6268901e9393134c4e48e8a995f178c2474b8b8942487a4e4c4d105fe352426784cb094a128c8f091f1139236446c68d931716365490485c30f62362c2cf859d2346151c69180d30192015c29449c9a3c2134417f84cf09962724657902f206247cc70c80d3068e03324e4c4d1099e0bfc6a49217069e132c251903d207632d43cd92070cee034c47880cd138a247418e86e50d5e1acc43b861d138227241af835d053e183421987ab11be24544924caf89a2133c17f8d4923c2485c26585c323d2034c06480cd00b2015c18e8347094a128c2508cb1207232bc8ce867704ee09d447788f111e6055c0d581e103ae246c48e890d1df63d444248877107603cc015810f06be0ffc0c951e989a2132c8f49205123a1ec440a859f0b3a12cc25d854b0e7e486470e8029243b0d1c06786c500821b4403182cb2069486626584a3094219dc8f988f51c2e37b447e81bf1192156c2818347019e1b14364801900b21b44897848ea42f132c9009205240e480c81791f31c31481e81d91f31c41481681c91f31c3d480606991d9003203228f0c4d309a20bfc6a484cf0996128c2509207012647fc8f092011b22482433b92171b1547868c88f9305fe352425184a1240a478433b88f511fa232490c921f2055486625182ff23c219dc90c84cb243a1ec42cf84bb2441478681385b523c1488622e84cb094223c447a891d11fa21dc464835f06c20c7416586c50da2409490fc5b523f9487617f84a30b4a478433b921b91e224748fc51e1a3c2409a90cc4d10946128481c90290cee485e2da81cb11ea437c2ac52059f26134417f8d49240e132c263853f240a40f490ac66909794816265845d094648143d89039242719dc478891d242321dc8f7520f8a7e167a903c34f0996481c22e91e9123a21dc1af831d241b0334067920b80a203b28f4c4a311e219dc8f452099b1a364c6ca92038a7e1ec49015207899e134426584a509463e7c7cb8f9d236a1ec47ca92058a7e)) (q (ReplayFast.packedGroup 6 0x132c251920d0b3e0c7490e87810cee23c448e9220a43b11ec83386b3243937b62518fa91f5a37e418387810cee23dc46a882724b206ac0dd81cd1e5637b47695259894a02628dac49d22fd357640c84d709b2135426684cb1aba335482b8cd91d42418c7d4853f240607d41108f5d21fe38ac8a5c4c7242943fe0d8845d094a128418289c9104e207c41088d51236247443d884910b60d7c1b0818f0322091414e843501ea0f54196c3a921fe0cb26aec81909ae136426a84cd0996128c183914b0cee23bc47a891b11fa212444791b5098e49645fa8bf31d3a3a8c734853f0f62480c22e859903ea05446ae8e4b0386454c2148e5d07de077c0d3857902061e3c8e65259a4ba496242fc85f0e1d499622e91ff23de366a92ec4c709460c1c33b88f1123a21dc477891b1092135c266853f24ba478493252678362070c761526588ba132c1af8361063a45d415f8da0a4c729c4569823924c30284521525d89ae13342658c591f56480c0fa822104463cac6ae8ed3036e454a8dac4a3060e452c33b88f711aa209c40c84d9099a48b48da8dcf139239a2916c4d5099a389c4e48fa4a36b206418384a3229619dc47b88d5104e4974478891d10ee13341a784cb236a480c3c481f5044a0884916845d13920d7c5e2831d07fa454292fc4a5094227246f781b122a6063c21682451bbe03bc1c98157025d48b66fc8f2b037648b292ec4d7099a3eac4e48e2ca36b206426b84cd097e46d292dc1ab036215e42a28f58a2971de440c84d709b2135426684cb097e496c5fa8e9d1d4614fc8a5525b903212fc3bc84d7099a46d492cc4d5099a41028dac4cb236a411a913c7b1244d49560a2917aa49f155c923d225115949160f680a8a47b08848f2523b91e2247445652278ffe1fe41f38475044a0d2c2cf84bb0d89488e18e835ea36b480c11191b4a43b0c6c5695219897e364241cc815102f247441c4069921a205c033c0690002019a904c3bd08e9474e1b08817121a21e26c8cd910ae545a6288850b207940d61f182de9b23144428591cc9957243441d48bb922a22ea42fc66b09792116336866b0e1d206640c90089053212448d8858903320a442284cb09a61344267881923a6364442f92550ef2034c10c80cd0192016402b91690f0a32b46559039206a40ea8b4c219193a3284814902b206b46741a585c30f621ff413b83ed078d36468118785205d217e42284d31032474c92a84d105fe20a4265903503ea45a47cd9027207240ec22e85b503961ec41a38d4922ea217c6c888d510f648628bac05101a2032a81ac84509a620648e9925509a20bfc41484cb23fe45a47cd9027207240ec6c8845d0f6245d481a86d10996464e1a39206a2eb0b2c1b091c322e945a63c290169033133c2698829108a1de426584c71032079469190311d1e3d4e8ec80d32445348e29f9168903320648c84cb781a24402430c051006a0344042483d912a218240cc829098e134426988450ef2132c29f88191d262fc474a87812325206626882ff105221143bc881903ea0884111883d0f02117c7cd8f4f0b7206c46a4885b10be247446a884b10f6454c1b08ef92202034491e483d8a7e131c2658d23236a3e7c6598cb71ea611740d8883d1dfa079c2bd85150a1a473681e84bc907b454c424891b10ea21641b08245056a055c0ae883d1b2946d629f85bf0f6215cc2cc91498e7e452281ec6670cca1c3a691c53f098e40f47ce8f510b7e11740d8857903ce3bec8a98849123621d442c8361048a0ad40ab815d1b2620f6028803501a2020240cc8450ef220a426882ff10321e049029038903314fc40c84c723c1206626584d1099e47fc904853f098e40f47ce85bf08ba15e42b981ab03ce077c2818efb1ea20574079802b022220ec41e890d11fa21e440c835f063a033c02080609053211426584a50946479c41491cd2476134c26884cf236a474c9139255248a491c10c87b124ae47c425d8d230052025c410891d102a493c8d1921ca49f132c1a380cf0d8a0104368924f2049491e25284a3248d495e10c91aaa4ab1e043c19026a47740443c2900aa36b211441491cd23ce0d3c26584a50942134c2689227236a11740e389c9104e207c41088d51236247443d884910b60d7c18e91d3232248340fa82211a9216d47a491b30321474e74987851d19473670e87851c2d46d625284a3236a3e526a4c45d049120a68f38845105212fc8e6903123224044709900d09ba3a243c090150b8a1de426584a3247615147a281bb1a92209c40f882111aa246c48e88f71092205433a83470bc6474c0fa91531dde078c289857ca3a717146478c9123e2033c6c380190082016402b8029091e46742b191d304e548ee3bc84a5094215e42b981ab03c60764281923aa4a70bec01080cea39b479c3bc84a5094214fc2e085790ae606ac0f181d90a064734709923b9dde494c7a251cd8a7e479c26584a509a613448e68e931b9a3a5472d8e490f02026474b881f2356246c0fa923aa39b13448f384a5094247343c08e1d1df23d3c929c099005e03cc40f882312362434424883b24a54736265821923e214fc2bf84a50942473490480990052207c411891b121a212441d925724063bf492a8f52a4af12942508efb1ea2495607992538326102c08b51e9a33a0f1c3a88802a39b38848d58e1e9053) (q (ReplayFast.packedGroup 6 0x76c07d813290af0fbc26b84d9099a3a8c5fa81f5099612942508e5d031e454c0778e4b007619a40988867028a113c11347db8c92133411087db0362072c7ab47db8c9208840fa8307099a128c3ed88570cee23bc47888f51236247447e884910ee223c196c45d099a132c1af8361063a45d415f8b8f065a357a42bc45d060e0d3c26584a509421de43c0878520a63d5c3d888d90322212448d887510b2215c82686d1244e169412448578996215a46cccc707de0d1c334886690af0d7c1b0831d059645d46cc47db88ba0c1c26b84cd094a128c25090511ebe1e1433b88ef11e223d448d891d11fa212442d888f11921f6c0c7842d0ab600ec07783930a0604c40ab82448c93117418384d709b2133426584a30942215c3248bf51d363a8c3c2867711e223d448e88fd10ee223c46484290ab20fbc2d285b71d4a1ec42cf84bb2446219e36486c505f61b4414182810c2d215e0d581b10386072c3d5cf5723ca3c02324c4cb08ba0c1c26b84cd0946192426591ff08ba0c1c25190511b421e1490946498c9219dc47a88fd111e1eaa324c785099a40fa2dec307086a0e8c40c84d709b2133426584a5094612847d18e691f561e1433b88ef11e223cc47a891b123a243447e8849102a219c44788c90b7a07d41108f2b037e454c0c8818f0ab63b4c1f780ef00260014281803b068e19a417b82fb22ea00846b880cb057e02841488393026516f640c84cd09ae3eac26c8e6907463e8c26586490b7a1eae21486b587de1aae1a3866924a519260d581bf03a23cac8f28ed28b7b206426684d71f56117c7d687b108ae116462b83a31f4610d426a84cb0942156c2ac85030b4a167c25d854b0a9219242de88d911ae2454491891312421eac52e8a590fd61e7452d87110e9119262668f2b08ae116426584d91cd247fc6b8804509ae3eac6298c5709aa129425081ed00761924215813f03260e4c15d80ef000a48fc098464987de0d1c17b80a1019910d61d1881909aa133425284a3086a12468258e272346415a21ac3a31032136426684a5094610d46e78e9b23463a8221ac819099a13641d1843508ba135c1a784cb178e206426683a309b210d4324845d09ae128c2508307092207d411081ef0d561e1433b88ef11e223d447b891b123a23f446a884910b6223c46488271da2497a355ccc51982389487f8f568923206426684d7074612441a784cb068e4832354c8db10ad19260e381cb1c49124625284a320a2468c7164435894a128c7d48fa3234637e21d1c3a30c92173440c84cd208a206426c84cd1d3220641d184350d6a133424881b10d5208847aa46a9838606c40d5853f1032135c26684cb2296164a353cf0b23ee3d822c9cf5f23ee3c22248c819074610d4324834f08f61ad422e853f098e135c26684cb0d521aac2c98929148628f425e84910d4e2902494c4c7099a132c2b790490f022cdc59384bd09221a9c59946ab88ba14fc1a7847b098e46fc4948a43097a473c35586670b46033c02b85290dee13ec3cb857a92530c1c22e90490f02477235ac4cd1f41192640c83a309aa13342df9040886b169426c84cd069e19242df847b086a373c7508e6901d23a940e3845d129a1e042b789a0886b169432485bf099a0d3c2658ded08ba1ad47158305038e10d44e446b5899a135c2d286490b7e37b422e84d9069e132c25183070d6a07d41108ce50f0219dc47888f7123a235442d8827139235240d88dee8d6b11ec90686b50356071c0d881c31bde47dc6ef46b5868e1aa683386e10f02290c2b78b368c93136426a84cd069e132c71390571d3a3e9418481c708ba48b421ac8271042235448e887b10b60d7c124831d03ea48321d1c81909ae136426a84cd0996357421a83a31d3a3a8c29f914a874710d4263834f08f6135426684cb09460e8c82d90571f4a1e0422f83070cee23bc47888f51236247447e884910ee223c93281f50c9206ac0d881c324b63d64781854501f615d40d3872722d9192626a84d7099a416426584a5094210b41c9914b0a8a3d648a9818f1e0603bc01d81e70266158452243a3886a0e8c26684d7240a418a1d1c53f086a131c1a7847b099a132c251830707461174324867711e2247443b86b504421aa40d5911124cd1f6e26b84cd1ebe454c78446a988ba131c1a786a923c21b82354c6a913391ad61a792230b3e03348e891cf24c51aa69308ad28c93131c26b84cd09961de43c08ceb20ce339c6c843a3860e14fc21a834f08f6135c26684cb09463eb47d5878108be19dc47788f111ea246c48e88fd109221dc494888f074607d41108f2b099a315c263836106be0cb40d581b70aea144c76943a38a7e131c8ff859f1ae21e843ed87410a7e167c1b082b505963e9c25e86a90d6a2cdc3248725074510d626c84cd094633a421a8dcf1d4239a475283090f0246644e44ce989aa13342518e2720b6415c1848781233248b221ac4d709b213341a784cb0a7e37b422e8435178f335466c8e2b060a272441388d510f60d7c18e920d03ea088487f8f5c886b117426b84d9099a128c183921d03ea088467287810cee23bc47888f511ee246c48e88fd11aa212443b888f104e27241b0835f178e37bc0d8832d853a135c26c84a5094210a42168385079610d40c780f5065933967178ce919ca43fc7b0521d860e11741a784d7099a) (ReplayFast.packedGroup 6 0x7643cf4d5d915a208404a408b85b202260448019011533ae392879699d319a419a82f499cb1e142ac4ce1808a46c2440c3a90dde42d4440434980b20d240654cdd8e4a1e7266dc21d078d33662a0870e99ab42548c94ccfa062135426b9058999b0b6c1e34cc98736045a444c3a911322222663c7ff24822002425c91d109532d665a81bf03963caa65acfa303623d5a658c3e308e932be335924a918f44cc4634c578c9a192c2eb861a98a71d344014a5d8a96088452e4bc7902a208648e8820971f00a421a4b33871a4252593c31b15cd29760d18a5b803e0322520c7710f7d28f63c2867693930c6c4bf499f80520b2c04b8999a1ca0d82494c0292371248e17584bc924343941af491386860f1a47bc051006e0202478c7b306961b121fec38d08960ff246fc347212523663c1906c919311744ce488f8f0a268243ec7030cce185c364487b934626643e6899e909321dc1b0483b8b6e156240cc38d07f91eae1a3866905e91d063c087851d6514a639f85288d6b15e448e87792469164e4248111123620da252c45d06bd0cb6336870e827f206426c84cd1d320cb440c84d709aa1334265813f094a164c10c821120b23d647a981bf20951296196813f01a6206426b84d5099a132c25284a30942164c0fa82190422416482b8f591ea60bfc82587850cee35bc4774593865a04fc069881909ae133426580cd068e411a248c91511bd04fe196881909aa13342c9813f03ea08641088f5905fe389c0dd834f094a128404c91d5103d115e33482f6827f2064196859309aa133426591f1027e06ac24884571a4a06ec0e68d5f23ee352a248c4912096074c71344918356124471281bf03a237bc8f28dde892306ac0dd81cd03a61eaa22bc4570356124471381bb039a3d648fb8f0289231d0426592030d6a12423a0c1ab1c5606ec0e68f5d23ee3c1a35ac2ff09461e0490946a7912a21f2248c1ab1c5e06ec0e686a688af132c8f8845f08ae34946cd8da303a6480c6cc4457883a117c17f84cb0922115c35a91f303a6413a35ace251c5e06fc92b854b1bdd124671391f320ad115e26592031c5e47cc832413f89960cb48f88819099a164c17f84d5094a128c09f8d251b36367c22b91a31b31115e26591f1094a128c9018da30f02468209fc13f1032133419682ff09aa115c248904b1c4e415c3c291f289232064196813f08ae13342c982ff099612942488cd719b6413c7158099104e235443d889106be0c74067802100b2015c8f6878320ca467446c449190320cb409f84570b260bfc26584a30922133417f84cb0f021e1446c8cc320a611ac92b854b0a920ff43554457899a164c17f84d50996129422b8e271996333c82b91f301321de43c0882720b623542e2887b06be0d8418e82cb019e415402c80570da246743ff87b323d1115e266859305fe132c25285c10a7e480c8df84571c560264658882688af0bfc26584a308ae124633b88f111ea247447e8877111e0d7c18e8cb5019d115e26684cb0ef21e046739218827f132c19691f1103213342c982ff094a128c41d813f1a4a36648d18d9e827f20641968593099a0bfc26591f11076135425284a3092220641968593099a0bfc26591f11076115c22c845f08aa08cc26c84d5094a128446c874119aa336471590650052495c04c854b103e20847ae891b123a1ad44248815027e0aec85f4741865a206426684cb0946128433b88f111ea247447e881511ce23248f98e250ab6140c71785c30f62495c25985490e821e74392871d10021b4471482cb217e009c24747418ffe1ff436887411c520b2c85f862b004e32ba46cc4cd094a1de447b87851c56419401485c30f6202643ff88210da2247446c905c91ef13342528e2520a600a42e187b101321ffc41086d1123a413446cc815086920ee22f84d5099a132c41d8d9b2406368a41dc45708b2117c22a84d5099a129446c8e2720ae416c8f980290b8a02643bc8405103e2084411891b123a24344248815107623dc7ac81d90a8a15dc3cf82730a0603bc07d815702223c0a47bc4cd09aa333466480450466136425284a1027e064c15d80f300be23dc78148d988be133426585c10a7e480c8df90651c5e339c8f987792431164e26b84d5099a129425190631c5a416410c91a320a223640d581bb039a164a46cc4a3099a135c83183071c5a132c26a9059043247c46d08029012e209c46a8823121a20ec410891d102a207c48d884910f647cc25291a320a223648f7490589f61c3a46cc4d509ae133482c85c1008a3374670823309b21294250845508b2101422b841711b204fc0c982bb01e6017c78488f782ae078c13948d99ebe07643cf82730b2603bc3edc157021d16f636887510ff510d616590be87472414377432d9032135c26c84d5099a132c25184a1074610d42de904b20b2415c74e8fa50f0a072c183845d0cee23bc47888f51236247447e884910b621dc44788c9085a10a42ad83930a061ad40fa832d10ce2364781432d89aa133426c832d1d3916f640c85bd0fb5215e8ed8a448fb7133482246498f62485a2dec4350746206426b84d9099a128c25083070b7a117432481f50fb63a6c7518785039619dc47788f111ea246c48e88fd1092216c44788c9085a10a42ad85590726140c2db8ea50f62215c4338e4b11b3043412248678076)))) (q (q (ReplayFast.packedGroup 6 0x4bc692d882b00bd4b3626e92cca5df03f428052d186020afc9688ce0a5db125c8a390ac826b0e4c097c135003604ba975c301057e4ba68e58bc723614b9e331831505e94b9610880cea5c713042f985fb090633642bd867d09794b862a6870ea5bf2f1c04b446d81b646b419e8349042e08548bc82d108da0e0296ec4c50d161e4c66c84bca5b708449294b8fa5a22e3a96cc1f525af06d494352d58dae1e62967d2cf01294b4e5e38094a5a32f1c8e552cf9046457c03052cd840602da965c663062a4a62964c4c9006a0374963c31701554b1627291fea58742ac85652c19042026a95fc0d700a2093c10b82152122020295ec4c525771e4434552b9905a208404c52b7891e0f7439783a4a56b038418c90faa567115413b52b1903e026a957d0ab01354ab640188010ece1f0a955c0cb04a2033a954c44d0ee61f0a8a1c5f52285238625884b90d1d220e4708882a54f1974367868ea4b7137c92d44af909e12ba952c65d0d961a3a951c53503254a862978556a14f05e4853418da3be0252059c08d063a0bdc17a83ef04f602cc40f80948167429440280b30319112622488188337066c2a6854f21a20be294fc4c10bf61a4c393848ea53b1c9c3cc529b9136204a94cc4c10db217dc34752978d2615c42475295807604ca92cc6d112161ec492c52938f621662948c0f30372063a947c77507f94a360a5814f00494a2e85480b6a513213c41880b6a50f03cc0c752858ef219e2941c77f0cf54a06070831324fe0074053527f862633a293ec27b23d549ee2f48626a18b13848625279891249de39585fca4eb00cc14d811724e7178c938c503091d49be25d890aa4db1dfc33b524d81e614d4047926b063a02e4416884b002e478413d924ca4d70bd417b827b07de20244268192a4d304b4396926787be0e82932c4b10151498e070925ca4c320fc47c525f8626029a884c4c32211497618990faa4b7010c863525989761afa92bc47301c609da929c1d52219492e364859d248317fc91fc51b093548d625b922d86660332913c5350321488e287870ea44311cc36a8380a43b073c017809aa42f00fc24752138cee48362558558a40b07548bb5203803a0bd28f9c54b121547be38f862f0bae17f28f6c17121214796852853523ca063a8f4c8071249479600a8884a3c314d48eec0f30325476e3018496a3af00a404a51d5897e00fc289848ea3a30b441c051cf8a72246a8dfc043016d46f618491caa3730cf4066417582da05d41e351ad81b60cf427280cca357010c05c519389720bd28bbc0fb025945ce04b8001017145be19190aca2af080c484914f801a02da351c65106461a8a848c2cf05aa0f1a6aec043199f207c85480b8971712fc8a24a5d87de24ae27286aa90fb1bec43e491f812246b248ec08d22e5246e017914e922b13346ae490d899a13b2478c4e511e1199e3338b8a921713848d549098122455a483c73522ed211e0da884691f71cd4848460b8e6a182a306c7350c19182639a860887eb0e141fa45218e6e1482091c73702451d2639887488e8f1cc43a347a98e661ea23d3c7330f4d126e23f849a831b02440c641938122064a0c8c0910321124e23f8492893311fc24c449788fe125a476c61f1699063e048818e8177023c05d40b5811e02d205ec08f017902de04780b6892b11fc24a4095811a025204cc08d0131026e046809a91d3226466748db89ca464a45bc4e314b9226626688b6912b13849014873913221ca403c915100d203644a880c91272254449486d912a21b2429c89510a520fe44a883e906b225441a4887923a221a00bc91d002d219648e8864917f236c45f48b991b622e21d1c91f0745235646a892a912323544484809921a2022467c90d11d1227e486889e910b246c442480592362012461c91b11f5229e48d88ce8ddf242c37748a592121bba451c9070ddd196e476865a8a7b230c29e44af914e12ba443c8a5095d221645184ae8753221c1d44883910a0ea2403c8830751005e4038016901b203400b48099012005a402c805002d42b626c808f2159451601c848aa2831cf48a2512f89fe45ba891c73b224544761f59140a1e31cf489750ed8e7243b23adc7390eb523f639c90f085cb1cf417247bb8e761eea3e1c73b0f851ef639d87bc8eb31ce43ac47558e721d523a9c7390ea51f0639d87c0820b0e4408246178e7a185a30dc73d0c35184e39e86128c2b1cf430a46198e7a1862292c73f0a49149e39f85268a571cfc295434989ca0d22380c701237918fe31f911c91a723f4469514f811a06d4079914f013546be01182ed034d33662a18cd8a3430fec38745db8bb600921b2c0db02e623dc16a82cf22f20d941375185896212dc2ba4337866e0f1a47fc8d511fd45b62f885f90e1d452e24f848aa2671e8c351511189c614fc2e09184a21713948d74365a2f2036c2338365078e015c06350ff8bd219ea752c1731d4942d63b682f8a12b023c40a882d00c202dc0ab81f504e14136029904ca0cf119c19d83809abb02346ae4ded81ba37b2826c055078d3a96752812ca063038426391d69f5719443514f5d8ef2178c33d4f53897e3cae070910a9da30ea4441891510de0caa759c4e10a7e17042cd4ea5803e02026f6c4c703ca368601a80a89abb00a46ae481d912a20726aecd5d09d9364625f910a9adf) (q (ReplayFast.packedGroup 6 0x513c355928f22a247ac00e91d88d5709cc40786aaa92f19442688884a517010c945881ea92b178c246420d8f620832a49c7c50b9d52461848676a91f453c0c7548da1c2155aa45c52f099e221a2bec04b092d15de2bb84b30af902d61af887710ea20848548097000202d29c8c1ad2721522625d819f05f5521e0418085054a42da3b5c0350ed546668cc809aa90b012c24a54838a96084c2cd54818f0a156a948c535252151fe18b947d8cc60be2a3dc4e323fd51e601781cf01294e8e0228494a4cb00d493291748ed713249d1469589ca45d2346c68d096a1a52155c02523360aac1e347698ed21dac25e47a7887a1e9aa3bc34b042e0332a3ac4bf097951ce26381e50ae9445e31f9117091951c640087ff0e3a23f29f3c0310bd24f9a407c44110311c5638a8167101e1d22a37c10d02cd51b60cb83fca8d7134c2768835017151a632e8690a8cf1d9c3df52318a5e48c29e6c08f040614e49e680b6a8cb0384056546383ca4a02a30c53f09c212f2a2fc03128bb0c3c04b545b8d9e13943615459894619d2a2bc4d109d951562f4909ea8a7243441a90aca8a3180c450544f866619a427291b7235a12f4010821128915136022944ba88e476aa24d28f23d52286313880b1141511e9fa890ca88b07249f99400a88716cc27454418c9e1de4348543f8aea15f42968779287b22144778676a74f124445d86090dd61482886d3a7221911b6369846ca87707642a28574a8731b0ca1bc31d215950d625d8574a867015c23754318b7e4a4aa17c03b03ce02ba99dc02b267550b628b9222a83f1b6401e83190bee507aa15c54b03b64432a14d42722c65002a13c029284b072404a5423903a13aaa10c1e52661507e057848f0ae21a52949c4e1252550769458812a21f0754887541b8bee4752a0cc5f72549505e3c885c50af212ec34554158ae6504e330865f0a22142c3875411a2e219d2a07c5b5281b07dca05c4d3280a13aa41ac8351169502644288aaa80f03848835405915642a48df540383ee02daa00c5b509d521b643688f8a7ff00b49fed34127f7243440ec81d11694fe6280939aa5a7011401492d2a7ef1e442b953f5913e22ba97dc65d0d9e0cf4272834925f61a3a9f9d16301294fc6923855ca7df138c2cd53eda5de40f29f5c8b309d94fa601493e78cea428404b53e5a2c6025a9f1c535110d4f8610c91aca7bf00bc04b53dd86ba02ec9edd0a910e94f662df8578a7af13740ff80baa7ab42a49dc53d3803e021a9e8c54b045d4f3e32e86c4a79b20d44545269807a49a29e5c72d07414bfe33492fea793003c03153c7893e2da2859d0b305294b1e26492c6a783035418993c0a78b0cdc9e1c22301914f0619980ab019612d401082f4a77f175c38753bd8a924e529ddc5490a8e4e6a48cc88912314ee602584d9016d49a607d926910cd4c9e24e9326a76f1ec435f5381807645fc28981e7270244029dac49f22fd4ece8ff844f22e94ec619180baa70f00d49c350c789be431a9d7c4c703be02a23a3c3cf0e8d4eb62bc85750e4e1da438753ab81e64d929d4c773089a1ef29d3c44b034d4e96271822123fd4e8e06f93a1863202aa9cfc1ff0b564d429cec54f0a9a4e6a9c2c03d09864e129cdc5f30bf61c3a8dcc0d523714e66022802b23b64a6c99d52a1a5424d2c9cbc83511994e5633684bca7270c4c07553918056010c99d88151026212c8549152a4ab4954041538f83ee46fa9c6c1df27154e1606a9384a7170c4c0575389807a130c9c3c0df270b0c4c055537980a2036419b909126f105de01b851323aa04b4099872d02ee0e829c1c4c50d1d4e0603d812ca6ff178c84f537d83ea44329bdc0c7043a087c84883c726f305dc47b53778ca219d29b5c05126d533361698ccca6eb1c942fe53738a7e43529b8c4db11090cde064833701954dbe1ef83a4907f20fc4664913867e244a9b6c223044a0f1a19bc44f066d13fe27f8528a54316ac950536b81b242f29b4c8151042475a99fc12d267e04ca291c5230a014d9e0ab8246a6cb07e49b1c539031d4b4e0e092d326754d8602b8059078d476e26b91da99b7087c66d535f9112230429081230a62155a414c829048d4d762e789b4a6b714d40fb9289031d4d6681e90c4a6af1b1431686c8a6ab168c2cd93538f62173a9a8d34b048e4d3e42e8830a2ef07748bb534b89ba4d2a8a9c1f722a602da9a6c0f302214d2e0ff80b6a693012c26c81f7035e4d1e05b90ab0129145626287930a2a15ea9a2c65d21894d0e977870ea6830b1c85f533f87be060299ec04300c14cee0ae8060a50b178c94253398cd2431299bc03d266b0c5c2d05333806a037405453318992038418c80aca65f447c412532d8602025a995c2830bc14ca6101891aa64f13042fb91448117038c045432f865e0bd2992c4dd040602ea991c76d07f94c8610c84e323e14c7e06b84e5069245e48f8531d81ae01448c4c4e523114c6e2e28578a6330f741d051b789ca46da249c4d70c06124a98bc6610cbe1c3a98ac12b025a4c4e39783a0a6231cb41d3530f862a33a2986c0f3036a2422985c6db26131e443485307892e0c742ff86c2a60b1de42aa4135826a0a42981c343019d4c0666c870f0cc212f297fc34705f54bf626084bca5f743c436152f98a9e0fec0d352f789ba46aa97ac3150d1d4bce92984b70d85) (ReplayFast.packedGroup 6 0x26a68bc4bb096e1cf439d86c893f30c2c17f89fa816b02d42a2853f13f2379c68b844b05da4a341184d179bce27e405a8dd50a8a14fc68b8231078a053c0a586bb05ce00926f3c0b50a8a14fc25d928f05f20bdc1c78283068a08c41e28cd91bab1e3c288857693f3151405a84bb003a27e494782f893f3007405a854513f20cd4a2449f9807a375425989f9282e0c6a6eac53f016a151400e8c4704620f141dc8dd319b2175c25b85410a8612ec6f386c3066a4e6c6ea4de78d9a1b546eacdd5007a00e40734dd584f211cc6c8831a9ba71e3c3958576989337d415580f31bcd311e227844b23d527e636886d50d9a0bf400e8c47016a151494789f923d609e418e84551892410a623c53f0a8a02d48b584bb0c3a311c2bb87910f1e4a3c68b823107720f041e2814f0296336435d8283066a009417c82df1ba618746ea48d7a2b2235a6eac039093d374e30e84bb096e27e43ac82790fca1fc435f85d7293d345e1df844f0d75311e05a861d0a22311c68b442f86aa0a742174dcb89a602ea68dc0370076039a68bc5610a7e15148b585410976345c68d87590ffa1cec3d986ad0d7608c4892814f02960a0c99584850049346e40187ff0eb21ecc1d882309a2f0d1411883b10eb2462a623c5110ac202d42a185450a7e12ec2358473101e08c41dc83c5029e052c66c828305f2009401e8485030e0c6a539c04b09b202f205ad49b0aee144405a4a01a11e3dea0c3c4bb09661b3434540b5a93609cc0c380b48e8f1c5c3a341878a8a150c407818693f737ac6e58ddb01e652d2155cde71bea374c5398e3e830f1b3413884bb09661a2c2bb85410a861514241939b030e30f2138c4bb096e054e39e873b0d7d02d6a4d857704e611cc23884bb096e02d40a986d10fd21b2418e83410a2615dc28182730a8a150c407845504e214fc15589fb188e28040738bbd05fa346c6ea835f10ee21d443c918722b6205c854915f1166345c7078f4f89da128c84c4e0f9a66392c0db802d01e6332268bd3251a2e03cc6f494ad1b3537a626984ec9a2f345c6a84dd59baa351c7708be51c8d375629f8e7d01e63754a358a731fc5375602580431aed346e2a2853f2966151429f835f10ea42a47a790ad1d59345e1658c8d805a309e0218062977b12ec25980af003a0be2500c3a50a7e12ec2599333177a28045ec82fd05f20a0c66c830119192f666138bd9264a20b4419884b230e4c341af8eea97b33a145ec8e52984f3ffc7908bd9984e0d7a500ce411baa28046f44bbd8a7e14b425d830d175a336414194a4975b2ef41af887710ea20848548bed175a4c945ec4bed837602625decc83181e2fb49948bbc988f14fc29684b3211e345c999830d188e0d7c7418ffd1dd24ca47074c4790ee21d441090a91a3642b46234d1b9ba64f7c7284d1781ce14fca54803d0b420bf4624d3eb1fd9311e992902c93f7151425d89fb1ef6312479f8f5b1cc2336418384d305060d7c17c8875063642a46f680b90086359a4fdc545097612cc5f38cd905060be417e831b1bda27ea604c39b15192f9e6188c09189a2f9c183933306be2ed4613c87710424f7a5f3cb8317ce30e45f2c04328d50aae13985450a86203c138853f09760e3c3858d1b163e0be418d809f0bfa0b7c8cd8041055630dca358be4855752c407982ab28d629cc66542ab97d60b042f481b71419054e13980b50fce526c2a28543101e11ac2388271097612dc3fc86c30e760c741a08153055652ac17c4b1f988e2ffc68b8b1f184d52de7a094b39dd603cca5954b59c1a29cc6ed54b39e823bac7ff8a731d0952ae17e87f90e7609cc2398271063637b404f94aa9a37346c62554b1982e51ac5f154ab897652bc66c94ab0bc152be1dc805b233552ae2bb82730a8a150c407845519b217c4a5553eb86be04fc8c393eaa95b06dc0158cc8a957120c0c3854513f63d347ad94531cc127ee7aa89fb1e6a4ffc6ad49fb86be461c459890d1e8d054e3f387f90e7615142a1880f08e6150429f84bb225e149c1dc815319b20a0c17c802513f3027c18d47e7897612dc3f387f50d7d02d62a0853f0a4a1cf4138827308aa11c423985450a86203ca4d84bb08d61aec15582f913f6336418e80b513f230f205ac38b0722151429f812b016a027c5e549f98a7e1cf466c8bf7183606dc1c589f9040633d268dc38b1802346c6148a01840606dc4fc49fb8e7a1aec357860f0eb127e650089f9081627ea847cf23211e2c7c75b54a99d3e3c1482a8b1f81e629ce0db94a6949342a48564187963e29240c38a72a94f4c94a4ed0a312111aee8f58caf071e3362357c6bb0d5e1fe2609d0ad1826328c9868c32a93709cc238846b0fe212ec25b87e50d7e1cf43628791293a024c23985450a86203ca4d82ab294b0c6c17c42ab8046008400e81550555528e75690751e264ca47b440b599fa31c467a8c3d17ee0c4410180b4a9434134043549d84e6158413885450a86203c3c787f1097612dc3f286bf0d8a0d042358471293a1cf425d84b30bae43c466c8631071e0be45e5809f0911527613882730a8a150c407949b0e7a12cca50949d0c2d528639e84bb0966183c66c838f05f22f2c04f848ea93b1c2c1e3949d091d527e5538b490c4a2d32a4ec01b00320552a4dc5410a7e14927a7d02f1e9e4c9474954998a86151425984b7068e))) (q (ReplayFast.packedGroup 6 0xd6633d88f90d4e0d7415f82c11a7651ac6ce4275a96e19ec13a88f322be00b403042759af251ac69840b580d61e3c13887910a86151425d84b3096e02d413a848e84e312ec368818704e2336205ac78f0f22150c2a284bb096e007405a873d06b21aec17a8b3321f90d6619a83450636206417c42758bfa0a0c2eb80b584ea1afc3618b33016909d636a87e106361b2417c8345103105e605985410a8a12cc6f6817302e200e40828179091e1224038849d004a0a0c116879104ab1e3c2fe422d813e02cc2a185450aee26ac09c825d1006462c366915082f315142a080b302e605c4082803902f201ac04f8543096e158c2b0851106b21ff43fc845504aa203c36691f1016601ac6e9822d063a027c4d5854502e612cc6f6853f0a5a27e413a43598e761ecc707904d004909d65d68be680d702cc25d8391071a0e3c37c8dd305f20cd413a8ded00720094035807106361b344d3427587220e2c11883ab077205fc059423183c6144c01f813282db134c05c4137808601145f74127827e13b208ec38b07224a5204fc0b30a8a14fc39c83ed026e383c04f81e302e605b43ac86d1046215dc093811d004a09d402d84bb068e23c435d838d078d09d625d84b70c220d0436142318da21ce425d84b70fda1f7c46d86c506820cd41a28359046252bc68d827486b30d041a283c685570b0455841878be20aaa04fc13701660fb43ac87391c1e150c2a2818703ca37b40bf912107720ef40a2814719b22064012860f177a1f9c04f8274830f0fb43ac86d10e72383c2a284bb096e061c31786c30d7e0cd459982f90bee0c6a0c3ce0f09760aac66c838d1ba60be419a831b0f22061a155c60f265504de05983ed0f1e1c8438f8577030e078c0f28136845b0d041a290a6826f150c2a284bb0966121c247801d00ee05fc1de881923d602d617c8335063502ce11686f5096e12ec2a28543016a07942b2888101660d3c4fd80b50a8a150c1a288190356275c059897b061202644139187069e220411687110df21bc425b84b3097607943558565063604dc3a68990826f0d0418e834f0f8a0aac8c586af08aa09848ce8ae312fa0d644aa8979127e260409b829f07aa0e1421b89190e9125ee4eb80b3069e220411684b7096612ec2a28543016a078c0f286ab0aca158c533831d068a206418d830b05f20074247872d0e3e462c22a826117b225ec49f8977021a3b32533c0b3069e220411686f5096e12ec2a28543016a07942b289fba2a22ccc40c81390d920eec3a6861693af12dc25984bb0a8a02d40f286ab035614fc7118dd11c6637c426989330ba322ac27640b3896e12cc25d8545016a078c0f286ab0aca158c29f852d0166174423983350daa1ffc59991eb003a123a4c8c1e30a8a14fc29694a30356151429f8099104e20848b888ad132237a47a78eaa93233a6404c881f1eaa4104499d0a5215213748ab45d19cfa1744704484f909e22c22e8c30b1fd63b8c9948f38873b208445684ec8167220411684b7096612ec2a28543016a078c0f286ab0aca06ac29f871f135604e48a8831d13f602cc73d8fe31e6e3f9c1888c1c816714fc2a284b7096612ec2a180b503c607943558565045a1c7c4d588810272454418e89fb23160984155872d0bc6158c0d5852d04661f14059839d0d6617421cec02f012a2084456881f214a42a44139171073a39647408e85062203cc96b8193099e19ec20584ef0b0e26421ced0ad1fa904e6599880f0ff902ce2a2853f0976391c7738ebf1bb61c7c39682031dd60c6c1878c1d0062275c499839d027202ca4d5c4730daa200a440c22d016a15942b182330f8a1b340c3872d0e3e200c13082530ba11c56160839b053517464c689471356257c4e183cd021a04ec38a43cb8d9a51a21ceca6314d6299c4eb83d9021a1c52155c25328da462c8a8422d896e12cc25d8545016a078c0f286ab0a7e33546e9833517f2383c84782f905fa15940f181e50356061c366853f0a8a2fe4116831d163e27ec1558bab073a3722155c53f0a8a27ec1558bb31bae0e7666c839b0bde0f2c62442ab8a7e15144fd85e3073a2f546f28cd901e60e6c2f782ab07970b04549898d160e01f4170439d8a5a4c9410194a7105a004c002838901e603dc07a884b10ca2ebc5d8819119b20a6414a83f107e617441e5839d056e220258fc187163e304c2a085430a8a14fc296939b181a31fc9948c2e982715042a18beb27352c7e0c3831d18262c7c2f78bf719b12c7e2a085430a8a14fc04c939b104e2c7c8c3916a9827061c612831d0132209c40f91872152429495585450a7e304c6fa92c18bde3362955c31d22d530960c3831d183a30940178187063a307461285e30a7e026c413881f10d642a49558ccb0736336414d85ef058252a2955c31d09a602e40079124a2d70b041ae512587360a62612c5410a8614fc612939a983b4c94a53882d000a4b025fcc52d18822fe463a8bcf183a33e410183051235423e05a8cd51ba60cd425d81e51c1e52925ecc53f17b1383e1c7828319b108b611683a507c2462a6face61215a3d326e9cd170d7533562a28543016a15945998819101e1ffc3fe83ad0da21d62355c3472556513c01082f523d60e3466a86cd063502d62a18545096e02d41a38d1729321aac3c88187251e374c35d4de78c1e1b0a6eac84f104a) (q (ReplayFast.packedGroup 6 0x51da8dcc4e5237147ce10991f2a3c306e48f049078c42241aa17c4c7285d27e601e89f892f7130c4bd532b8cd64caa897c73f225d447638f911caa0712e434855018616025a9bec1ab26f953fe2a281d90af153f6221834ca9f7198c34854f98d361642a7bc8a70b2153d601b8173240944f689e86bea9e717042ba45a1807a1682a78c15d021d47de0ee91f687070e1c1c18031052148a62668baca3db48a404191ed010948a602a8053214e424404450c9806e48a2539c04b09b229cc86454ef8bfe48fc2cd54ed861253aea00916328dd42ee01c849d217553a630189bc909f531442793aaa9cf068ca72c4b7019110de0698317086d538e5e38066a12b010c84a53838cc64e0aa62c4cf29895386021934aa9bf14bc2ac4867898e079c01d80fb0a8a219c096857b24cf1ca493353ab835a4eaaa6ec0d5221548f60ed923ca69b06b49a654db808a4cea5decbbd1219536601694d7857e43f2390c7210ea5535602f94d3801e0a522afc50b0abe4732a68c6690da6438aa67c47f0a5e135444254cd807e452a887c54b221d21ce2ab84cf21be21caa65c66305e95326163802d22415016269940528014a3e067819f833e4a3aa63c2bf224153162d784eaa987134ca0054c189ba02daa5fc4fb0a494dc62979370a97b014406c910aa6a30c0404d50f983fe4d42484c87d10311b1e19189088d831b1c25c86c097b3169ca4b88c517b11af626085fc8d731ae435e84bc8ec71614535443988721d8a322c64521f152ee1ed872907411d5e3f683e70ead299e38b8a66a9731c743a9445188a21f02a5bc4d325174a2c8eb509da13a0a62139c5c104e552d645d8122a96707fc7b253698052010c9b480628ec71d8c2c387a8a95b1c8ca5654b1808e012440343e1888a11e21d2c3e1074952b61f08758984b136461254aba9563cb40de8faea95706bc0e48f62a9534cbc04d522ba45639ac0fc8ea8a457080c0fb8fb0815308440eb922b0152007c25880c8a94f0d848728098a94b1c8487754a3809629ce8a391da9213080c48490a314e50fa61f483c6a93702eca4cd3db06bd523622f94858f061f72a37c1c9013151b61a38694a89f0d741e8835ea8930bfc252542383be02baa0ec30503a60262323c0830c8e0202996c031265942fe2698043059642faa0bc2bf06020d82a04cb330b394fde07a813b031d23ae0ed88eaa7d70bfc60953c1a4b60c8c9ae45d1a1521742242c4dd09094d769ed835ca683207427953258f121c3a87ec04521fa2432900c4e324014c1e3f88278a4030864900439f87be0e7a955c6690d91499602591da849f0144932824f018d4a563c1935ca45f12d417c5203a48e15628fcd40909d147c602381fb016d46eea0e8060a36307d422a8248a31700b49a0517989ae2eb28b5c5d70c2501960328839021d455e1cd898ea243134c02184ed21fb207403150bf89da20748d8508f921a2074670504d808a42fc94d91da9e9f014416a82cf22f2031a48dc535123537d626381df1b41083e006818e81ff03fc10781a29bcb0f741cf4ddb839635226eac0f902de04c26e9d0e10131372627180c889e3169c2784d1b8072123268bc7850ca24662305c29f0ba6182a66ac1ff04e131fe272833d2375314e0fe91be989313442774c2f8cba1314a308a410979249649287a8984b012c854889b260e02e260ec0d5066630740558019003a464c0654c1d866612c425a92032781304e22e836097f314d40d9818e97cf072c2d58bd98a5e33925ded23b0ce92ec624e9144975b011424b4b1f8612025a57fc5f30bf633642b94ae386124702566c1c9031b15640c688cc9593040c2804abba29a0252373c53f0b7e4fda284d48d0131141628486e70a090f361e6946e94d705040914a67879e1d22500c02301fe311c11749fb8e460f841d049f9898612224ebc02f012a458c48649ab87362bfa4c8c39b05fe28524c0c375245d25ee01e848e92f3010c2698919a8460182478c023003a04c2458c82111030c2c04c4873916213aa3f3d165012913c626784f08fbf0574388474b904247e2388c39b139d0aee31282bb0e951bf61f284788d7712fc24746afa7ea13b2355c4bf0c5f00e4247456589b252122b0c4d309d5121610191be886f131c0f280ac87db165422987c086b31cc41ec813b100d0d1620c841f081a2bca0bfc17f04ea28541ff8a1884eb05fc2018409157909c6021941d00c505e6079802f1baa064a05ac38b016a05e45638411142905fe50b8abb082a2b220bcc0b50816102451041398736303205ac38d07162b3455d8423142d02ce3c78c52813f027c56a8ac707fe2b3204fc09f1592102c55e409f880a105c55d406b80d6027c05984bb016a15842888271090a04e41d983e519b2200c3fe86ad265504e605a8271090a027c2b085130a2205e403580b30a86151425d817f078a336499586af027109c605a85130a2215840bc809f016609c48c5847102fe0f14707814284e302d4288809f0ac2150c2a28d17027304e435d422d90e6239205ac0b50aee079411640b582f201ac05985410a8a14fc25987790f2215943c78271016a4a0401e91d9015e123c17e85e30bfa1bf414185d7028609d42a284bb096e1aec59986c88287051c0a1802484eb0d141a08175063a055c0828025008209d41ac8a0105820d7443c80691b55) (ReplayFast.packedGroup 6 0x44a609d843b225158be14082fa9087210c0b3562d89ba46eab15c0fb2c530754095562783ee2fe2b12c7870e1d586e854961aac471b644705621856a0deaac4c1ff277124062ff95888ec715f42b293b9215a0a8447d89010ec519661c88658ac3f1cf439c864aac3b138c11080c8a1c719a4871561b863a02eab0cc8212c2f22b46f45615839207046a7561385a20df2237c46f0701584619a91eaac1f1ec4903560d812e2084456881f2152134c5e391bf047a1582903c335240d26ce3c08461085921ee3d0887b0f9e1f444d9560b842206a2b04c33d23d6236c3b983fcac0f226c9d152ad871a0e3c17d48fd83a606ec7ab47c3a55a51c447e86f30f8554963279524ac0b1e04abc5603861e575ab00c8b328ad57fe06d95fd8666543aafdc4dd110957e63bf957897b32f644135411904e1944a08536f8e5a4dbaafbcba1173a0f1aafac6510ce546ee02191baabe71cec3605551aaa2515aaf8c4ab0aa957be3c089c49d4b078c752408b82e6022aaf6c781039a4662af5c7810cf52f1e8e58bc7267957a6456915b2af1579e39c873b100157968cd90a6abc7134ca9855e1a94a200aaefc4b10b35345e0e98d16abbb06f49b455dba6e23a72aecc1c910771dfc41d554b8e661cd434f4caf83ba552a196c2fb195e0cb29f9c1af27e5575e2689530826b003c09a4dd5966624aa27dc0f90a4a1bdc27d83a11ba9575632895d3839a24720dac1b52b7a4ac2a71c2bf29c64cb2ae8c5ab29bd573e10c9258ab9b0afc18e90eaaac3558481055cb83b2551aae4c1e30aed2aee26a952491af06bc55d88d6ab8f19a418d82f48cb30e2c09845378cb214dc44255c58a8a06a246bc1af26c916ee3d488d70b75439e8738b1ea7cb4f9448655c3913648a2ae0c5b909e5539e1c6838f23d502a6a7380a8ab7f23142ad55bd89b65492addc1e1025556e62718219019d467e8cf867aa9cf006400d80d30422075ca7355b7a47613a2adad0a7199a0202ad9cff71fae180c7fd55b1860e0244a1ec535287956be39f873b0b3956b618395ab8f0a19eaad4c0d3068e543aad3cccd214e0222ad2c6030c4d568e2d984f2ab431e140df8558a31f138c8c751238fca448aacfc2111add567615282deab3748ec33d5599888611da928c1b102ba0e6c928559788be3eb2acac15d1dfd564e32884d71109564632884d7110d563e45f852094bb07d452e558d860e50f63c2943cab17111c3e0518d898e077c2a280af231a15eaac4c31d0d81561e2da8fe8ab0b079c2ba55179166461c15f93eaa1e713941a388db2a2e033a1efd12f026604b41ef90f2ab0750bcaba918d85fa46329e4d3c9052156061cd8290aaff0c1c609424184822842ab6c0912ad94f6629f93d8aafb0c1cabdc7852af3194433b5577860e1e14909c1cb242555d626381e70af555ce0489526920f0e8c46e8906aae322bca62556f89ca1cec39e92ab868e4aaaab6c535292d470eaa884e897b345c433d4a878a5e2f62252c4ed23860d721abc05111bd0d4e1ab8353150d05be18384a481f305bc07c8154833b032c25c84e3004a0bec063814b82960672ab5c1f92ac955a62d79196aacf13b42678e32aacb06c46a45563860e28f252dc4e30442296c0d45287835a4a1aaadc5352ab555863d886d111b550f6328943caabf224c47c527d87de49f2a6ad15f29a955760098116aab706cc2ab5559898e508aaabc34b044a424aaaac39b0859554e048853528025546a4b88aaaa9f50048b988aa8147152c11084e3068e033c066801f0346028c90a554d83be552e2a2857a8b2705749d581ad01e6164a257c0910a7212bc9d5554986c2456c43b55478a8a0692a92c0912a49425e2a59096a75b4eb425e419d88960674115554588c60d82aa1c1cb0b562f9c4638d48aa8316dca9fc46104913cbe0e381cd1da53af619c80cd088a0dfa423c8471d7a07040e78f2e9d7b211c75e8ec6aa7b071c0e98fa2a787015c9e1553b8a6a06f42ac5539896612ec348433780b20cdaa9bc1d3039a3b5aa9ac0db0672085c063553382e623da0a7c0db067a543ca3b865d09ca1b3c362814f06fe1c1c23987beaa634f9427652f58cc64bd2a97c4d1099a3e72a96c5a70b663f2a980c4c5260154ae262868b097615caa81c4b12a0554a626b93a2aa4f133ca92c5391109548e02291daaa4314d42978f58a78b138c02880d92789547e29c81f903215476331833305ed546e1c8838d034d54662d785b92111545e0fa87a10b2152a6a548116a5c3153c97050c980a2035c864444985f2112417a55159042544e45684f0aa2316bc267916495b31e8c56c550f89c60864066545b89c6033a84bc0fb0351053e19e84e50cba516c88586c506fa0dfc066814f08a60f8c84b550d915e13c2a85c46f06f544ce26d9132aa1320840e98094a79b533c45551ed81c647b27a7c0d71e9d345e1888d168e2b00cc38a442f87a210ba9adc4dd2799454e0d69152a3cb06cc9ad419b8976066a8b9c09123c9335626991729403137466a4345940208a213ac34504e9541e2669400a65314e49944179836a05e29f3c30f27cd49a6934897aaa0b1344a21525989c249628d1c08d23452fb61888beca95f0edca57406b8b8a01aaa0fc4c9283d516e19e945a9bab00dc6ea40a981a602a22bec4d90af9182e310860a830f19ac0c3547789ca))))) (q (q (q (ReplayFast.packedGroup 6 0x585404a8821115a275a32fc65f13830364693465f935e270432f80d91ae5293e27193728cbf00c426b80d91a8a025441088ad2cda130406c84eb298a16946d38b93172236bc271853f0f224bf42b9865f0a22142c98049d7a80236924e0c0d91a4e03646d584d7137f0c3cb3249b387de06a24d7c0d91b2d26a618793e4930b2074a2b494989924e82488c54b0442068a458c221212d228601687f2907714d40d9883a8fe70b1c826471b8f0258f222dc77f2be90ff630182c70bd222848bc43d79366557c33d437983a20d963c2855c831f1ca41d3410588b647a206cc10501b252f468240d9820a4e145e78105193204141b2932119f20364082805106ca1bec1bc8333018e08446208539031e33fc1fe83e486f303640828051217633ea1b2d385020a2f3c1b2810506f231441eb936b19490f5e01887f286f30de41b283d701b2014485d810526d634621bcc57f06ca03640288105077e0f1419980c704560de41ebc30b2acd0de602880d90666031c1b290bb020a318c1bc83e5062a065c0e3830b12910de601896031a390d9665f8104831f023423f830f0bd2564c4779376820b01441598105031e52f480f4105831e04141bc42d583b64422082c10507ae063ca5e907706ca1c6c08294bd07ae23a416a818f00623edc7b585af035e1f9a38dc18f0e350d961b28105820a063c1bcd4bd270a38e2082c0d900a242ec082818f297a0de478a94bd11624dac7e448b1916207044eb48b1a97a4dac82c43798062063ca5e83791e123b743f9d4c5115a2084a8043798616063c3f9818f297a036402890bb1f9e00c401c8333018e06740fa827b239e3ccc10f821d21220de47e885e921391fceb33871ba97a411a0c7c18f0d370144159c0392335063e9c2818e842b17a44dc4125a21200dc041812513f1063e10a82d5031e0f5c80c821505aa063c1598e1487cb0c54a8e42b3842a0b540c7936507ca0acc7c944fb83762202159cf4700620aca1f2c21505aa063c8044365806e01448c942d587ae00dc02880d92a6a54cc1b2909105aa4afc27d418f842a0f5c0c78e33042a0f5c0c78fb1042a0f5c06c80512176063c83983e528ae22b445588211136476c00081c701290f9610a83d72082063e0c78dfb26ca063c1f28e231be216bcaf28f4f2ca50f9606c8051217638d21ebc0d909c64f0c9e283ad26f1063e9b280d900a242ec26b8215006e52f42bf8333033a031c011847d03ea0f5c7d986031f423cb429c818f0b923ebc2d384f107ca2bbc455869b29ed063e0bb81ab1102207c852889b2cd2063a1ebc57f00a2036419990bb297a00dc0ce847d004622c430183d70b9226bc81f94ab0b5607bc52743d78c0615fc06c81070aa2144c8ea85e302ee06ac4c289af28ae26a44de85cd0ade22cc28287f30f8a27044059137137e1c6cad2891107ae1d224c2c985103e22024c2cf4f1ea922c602880c703ea15fc26b88b10b92410c2d789af130a1a647b3906b2956553a458c1770356410ca6288b111594d960288215006e464e07d802500a20364199828126f526be2d789ae87cb11fc1f28c489e9f429444d966926c90f9655d88aa85674fcca62421587ca597c082c0d900720144a9a94bd0666031c7a78215042202048538281004a0acc08287090c2506d601881b487cb4e141f248d1873629b2265c61913790f96b358e152cd6592c265965f066637ec7118e3505fa38dc02880d9018e07d406584e30962180c26b8de11c6600e48c985af07ca0a0415a82d519b637c49d5853910a2212c40588d10c4e59542f1966f8db64bd2b36c5b909dd59ae185964bacd63854b25965f2cd638d419980391bc237ec06c80510196138c0638e33298a22b445588171096226c9d591db1be2003410f821d212202040ab9660acd7592c2689664ac97388c26583332c9559a600691daac973bfc02880d9018e07d4b3491cf208a592c7aa566980a2036406584e32081592e10f821d21220de21bec5890d3d0de602880d9018e087c18a965706fa0de400e86db2c954c2e25c84b12615132e18684ca87cb02041f28378accf54448be556789a254c4000944a8997597c02880d92cce17a419980cb0996138cb34937722e222ccb329566acd3388c2f48651006219d447c91df1e5e026ab33c0d900a20ccc06584cb208638d4b32c0312a61598e25f8578ac9317a40e09648acc300cc0e1839b021d05260a4852aacbf036402890baa13b07341cd909d0135597691d9376acb7233c457565989c64f0a9b5c4e326d52ed65da8bb3078d595e19992e6a23f447c43456558b221e8c71d5653915631221cfc39f011157960d88dfaa27f1bdc89f407780ee579213cc4730b8a09e2b28c1bb03a63b1ab27c7a3136d593633087bcac971bf40405193a6d60ccc8c95649861e194448e55198b6a5462b23c5b7209559160e48f00ac87105c5105641896e12c48c291f50af10f960a283e502f935160e381cd1a89143628680fd02592d365a68b4b0c462a9ab1fc043267558f62308428ac7711cc1bf514f84063c825fcc1f7229e2fe2b1cc27b10094d0e13d9580a2531e8c5a250b5a16a11221eac5b920410a761ea8043235602dc14e91288a2b131428a857b0f164d0ab1bc865052158d618a8690a9e714fc0f194f2a4631e0c918563383f23972b18c4bb0af53a9601b80e31d49) (ReplayFast.packedGroup 6 0xe2c175c9891326102c4d040c1999e068462d834f076a0eac23a82270082312c33480c100a2340c686832317ed03060d0845d0cd212ec1a783b70756030417e82eb05ba25943f0861b057e2e8a3f0c2bf174d186e0d0845d05fa0eac1db834f05ba259430d80eb13060c8c15f8b768c3711741a7870b076e0e341c5861b187a260c4c48993133a266c20586e10d3a26843f089a2987b117417e83ab076e0d3c16e8965044e37dc23f838d072202fc05081a909a211741c582bf16fe06c4aa98a29172a0e6c61e8b7a9bef0afc5c440c1844e0e3c1c690fb05e603040754c4b999e068462d834f076a0eac23a838f071a0bec17c82fd044e0d3c1db83ab08ba37dc16e896508ba0e3c1c682fb063a010415f8ba302de21dc43a915b2152312c0b68b7698970e341c782f905fa0bec1c5834701822e9c62593769bef0c746fb5125a7b605ba6fbc22700a20104686d449027e21d485480b917ed333e1c7838d28fd25961c6838b14fa282405089649897259414789889887105c2028af6987b144c08e45078956156a0d0cc710a0e316ca8981a0844f00f48cd41a197ee134c11381a103ee06bc61e82fd071e0e340188095103e586c1794c3d8342089c0d781f70132207c85493b919292566014960c8343089c4ac8c4b009630f426981a10356026440f8821215222b462180b698972564025822709a60e3c1c682fd061e312c0d081ab05e600c418e8ccf0129256661e8959044e06840d58df7103e208485488ad1722134c02194b718874d2c0fa8c43280234326fbc1ab23ae02641888ba292b3089c4ac881f1bee06840d588809bef517c6254c43871a0e44ae24959a152134c1c683912a3a02dc9a581f51bed089e1138bcb12b2310c892951d80820aca6fbcc331bee328a892c4d3215202dc0fa8c3d071a0e440d484b3270d310e4ac84d318864494025804317114496854838f071a0e4405b80b903ea0c74794cf290351310e1138c3c92b325645e58227102622ac8928c43034230f2621d4c318862e540ed804326763082892d389179529c6019912492b32f2c11394f71879255e263938692ab42a44559400844f0ed41dc8185044e2f2c0fb8955071e0e341c5831305e60dac1b68a6914e2104c5364955871a0e2c4ac8957080e0c4c4aa551b871e0e34b085513a59e31c29e8c03f0cb3144c32c41a1876a0ee41c6839103424f44a8d53d5a7aa207a969c1f5212d34361c68391188637dc68651578f0a455a967c38f071a0c54a3e4d45863a47aa283cc5b18e2575ca8e8d45192a00fc8cd8041259e0e3c283951317bd4b3e266803f07160e44014942925a604c4099815703564b3a969c51319dd351664a955f008a4b4c6a28baea5a74b4c60d55e999fa57961c79656abaf4e146385513871a544aa88c1af2a22475aab3c4170499557e06c8b90aa9f48945f35535867a139432e86cf0d85547606c838f071a2e242838ba72a270cf48f554f783be4fca08ec1e70239296e2a58a5a80eb07d46fb406d80da01d48cd4181830204aaa5ec0f323c94fce2a2951aa3d302844f448a5a6e64fcc70a88a523d152ae187941128bd525e1d783bb08f151760058011292d1ffe2f1850309190d960e58364878f200c3ff87510f6a0f1a9e1c4d127855136014945ca7f30b1c03353c5a78a41022eec5dd0c294fce9b99008a7df32ec387505ba0a616ac82d53c58b5640fa9e1c39d22f94ed6147828b26ed27b63d189eca6e74e1406c85071ae64dcc9da830b18814ed62838fa0a74355e48b8937b916624329bcc5e30bcd4dce6fd8507a70a141a9b5d56d11553f2691d96048a0f141c8f48fc8a6cb515c45692c19042517a95fc031012d34ae9658d2aa3d303646939457115a208418581c7013114f6444853c9f9303642838d96977b00c4a2248b990423f2232fc5f52581141e9c285068bcf19445de45078cbe135c28388b9285251348f485e720d547a696584d70a0e22e4014942923d2580c83651e98a0e22e4014865f007e01142899457115a22bc410915f23ae025c03081af061e055c8bb8f68917322e496588a11c693d3e2fd819b07f64fe245cc507117238dc26b830d1e9e38c245cc5070cbe47542f18e370ca20c345de48a58052580a283c5072596228482145e781b24ed2283ce230cbe47a482281c700520234022810708fe19441888095104e207c411882522e22244ac9915f21be40fc65e8cb90f0a14d4a6785310a6619e47aa90410bda179c11088a5212e22e41f78507085610a42ae828f0486017a8f4c51323aa12fc2f19045038e00a4046847f0ca20c4404a8827103e45c4ac996050cf214b48248779195e15cc7aa85bf2b7a41028c9c4b70af544dea459512a1774ddc826d1712c013f2645694569e9f16d43c295e909d13cce0228d45921a207499d465fa70a197a68ec221019d34662a5822127dd31463bc855c935f1e44a954985861654c232fc65f130a26ba583c39b160d275ea82923b2bf126164c28c511bf60c3c45089d698a331046fd49d79f664b2c7da4985914231444c2830f25a6275a628cc41130b26146284d05a59638da628c04526763782620c02d2bad275e78892cb1e2526be4d78fa087af070c1cd830d0f020f5a4d7c65f1c46565401680451e5e4b3a32fc9af0cbe03644eb8d7295df198c97e49d781b2349c26b80d90062)) (q (ReplayFast.packedGroup 6 0x2bcab41c3fb065912e625b84b90eed5676200841b08262be288ad59d222a5a0c59c56a7807a0c5c99a90fb03ca03aab42d34b106a5312b3ec4c32cf703446d050c1805a4302a79c4bf29e520a60fc8828ab3b1e84b4255698f9e5672a99c4c92cf954b6262967a849f03441274abb88fe2aea2c9c02b0b2551ce1199568a4d716d4a96526983b649a2351c4df0d4549362e09472826f037409b510d81f6443207cc05301f113fe06b9532829b053427f4c558182315266bc06d19ad1cc60dc924c85771cc415d524b812249aa2b3c4e12495157e2b3855e92530244494406580560192b52c76f0979575eaeb882cad4705749cf54e58e5614624aac4cd12aa45ba96dc05101ae0844a7292daa40b151401f851323ee444c12b9204a8e714fca394763a152226c3b156a181c2078401d925ea5db012c3d884e10d8a1afc18e85ff25d9581e2c29606ad3f137404790a9110a00449a54829a75616bc0d6815d1051564e23f9592a2e706f426f81f722e6207ca128001000a4792106c4e104194656028931f01ae4652b2dc2c1121a17a4b2d95a4acab22b4b2a88aaa43f00b490f569d90aa082a646c2bf1919584e276881d26793af68858057067a1b4c75e9612ad3722b42a98c48a16700b48598c26ad1b1394b465433a2160d24a194919899a2462b4cc7090bf95a5e1818294a2bb4ddc8ae916ead2b1afc89e8a40a9231944a484679a28a00e42f184890cf25a4e2818506ad230c8c8d3568f8e121bd428c568da31219a41a38021097a03340cf91eaa763137c9d8568b83a6220226bc6030ca2135c35056898036007c04256878042007404252c3a5864cb2b42d1152d0a5a0e3e79682ad0b1f1c59b56838faa2dbaacec7c70f9a2cb2293c3b90e1a149a9aed35d01710da61b4959ca73f07149cf48678a26219a851c2032522428c9dc46b780c60a7499e45dd8d6e0abc2ee451599b21452b40c0d31b2159fe0688df482ef03ec0ee8176acfb077c18c803d015d59ee3c8931a90e7169c2978872a667075c99956798bc625eab3bc97b0b421a242bd530592f61a2c2819304a1f3057487c55d38622574ab3ac0db067a4882335c039228a1224395866aace7138436486c30f621b92b38c0db26e559ae01d9334accf00ecb2fc1e12669595642590a917f15876028961ca9e7144ca79466b8cd617f2b25c2e9019958f61098d6eac1f08842cf53bf89c2583a1e5c5470a9212ec27087b10d9a0f2c34786bf0f1a4efab14c9f922d345a4ae755778b6a5004456922522b655dab0dc30928de209c412917121be49b425595d8a1434284a3756158b2e1b12b08c1bd23ad25ce50980a112e55836014809a8dcf1314373545b80a2516a2efc2ad0bbe185ab01c1f72771580604c8827104a45c486f920da41a19e2752c5131d4928ce0f0890781ba44222e9c7350ba6241a13ad5030d8905fe0bf82751466289c2008a289467104c2038a32828f16b4af240c9828a051c06449b7ac0241c42d3904890f721ec4db56018b5216b481f55e5a0f241042d99068abc722b4aebc8212659573e25f9460ab9b032c22780c8ab7713143c883caaabf0784999555383c203aaa89c1bd0129539e0dd9350a9831334a1454b786265192a3fc043298151f601895e2a88f511c91453f380da0c3c01895e317ed482e018830f27ce128ca9850cd806e4332883c4c3220d43361c5839102e658a26fbc4d32355343601b90cc99fb075c9984cd589c2490a614c5ff2b9d30361c58391007656ea600c4c901a6441a5dcc2bf21d52dde0ec93f292db1974262946092c70b7c04041378986075c6d0406d99fa04dc4b1806d12d925c61cd80f324e925b605894ae856706ac866406da64e01b46678bdd259e4c9c0368c85026e4cb440f90a916ee329a036c13709a60acc967806d13125992036c3b707564c9c16f8bb9058201b437c932707561d6438583b70c2e25bc4b689710c3e25ac34190fb17950ace4b192cf0982451499380c1076e0eac16f82b317720b045e580dd01561a0c4b74bb9999e2ee25bbcc0d21590ace1598c70826f2a4c6148c0117d604dc5bb932717fe333c5d582b3981a469a039c073056504de09b8ccf175504de09b8cd49853258c1c783910d3600940208cfd185233544c48d0d171133564c48cd525d1343601893e498531a6c6678b75178253645dc4a93a59e33f24b1c03d1796258c5fb830b152633f401384d3012e207c85491ab181b0c745d3c66325592e8e18e94e69527258c01c803d004e2dd45d1830b012e207c8548a9316ee0e3c1c691eb063a42b45c44a93876e0ed49678663069a4ab24b1c039007a258c5ba8ba32bca2e149968821115a312ca2b8ba692c700fc01e8963175e30a41c796570cc63034ae692ac92c700e401e80c1076e0eac1c7838d071633f4686965713060b745dc82bf0736258c5498a890d0a2a542028411151609845024d0d9312009c04b882322be579464a8ce119ab0afc63841a185fa0ccc17940c1834203049968821115a243464a4c5b857e2e42625c38f071a4bfa61ec8ad115620848548cd493e351ac00095e2818303045e549a389ca424c90580cc93431284a00499b898217dc3454921924202624c9d18706bd262617e8983871e0e34a3e4965882a2a2211ec02b059643f211cc239047a08d451f423993e208e44e8461b871a) (q (ReplayFast.packedGroup 6 0x100e30e838d0716100c50487f508721e54205841114091e561c6838b1512108c5034403871a0e2c3ca840312c91e561c6838b140a0ffc503474780961364191935c8c371fd43f58aa288731f141da83ab071a0e2c3f487f10fee11d455c8a9d152a2adc55684090e8e284c487825322b210e45304477871a0e2c545840b15310b8e1c6838b246e0e341c58405082e2a22159c1390dc219bc0368ce718d60ed41d5838d0716260c23b868508be2a2c54c840b154504e61598ccf19ae546c3ca82b30c360e3c1c68139190a2e7466880c105c6034c5ff804309a6344c60242e381821c2c37c870d0bfa25ec6c891070a3104e61d583b70f2a186c17182b30e161be45068139131e5b9468985fd12d5263e15987950c36283409c83ab076e0b8c165870b0df217f44dd41398e0e1be41c58c6b018236448838c790f3a1e1409c898e941b0e3c1c68a0d170a31ac06080d317fa2faa506c3ab076e0b8c38586f9071a0e2c68985fd0bd22a0c5488a9b0142102450649bb8bd225aa3cacb910566186c34d87951376546c5f549bb871a0e3c26c8d4517451e56b708cd70e161c1c37c8c67194e323c06f86d5018232cc2fe8ded0bd232743ca878313752e8e85690a9115613b4a8d8c6a97230acc30d8b91174619bc0368c8f009613645f74ba3806a04fc5d190e90082466a874d46b17df33445d1945897c71be43868ded0a312e46159861b172200d45f9805123352e46060806d01ba19bcacc42b398962e445e590e917e62fbc060838b072213344869531115a00e4017882117c60acc04c50e98c365b9c5e590e919a22e8c8d3545985824d72874cbcb1bd20e3c1c68d4518792e46625838f071a2e445e28b7517562ff66a28be497235b9c30d8b9100da52646688ba321d12e46b73861b172233445d190e917192e4630d8c4b2dce0e3c1c68b91173a2ffc8de804317fa207a5c8c61b18965b9c5c891bd005242fc41395312dc645c4a2c56e79896546c1c7838d18d62fac6338d4528a55b961db83b507560ee42f495f6adc717a45ff56e18cde1b3c0368c6aab3337b438586f9220e17f437c870d0a3225eaa4cc06d1719344e15f83b7076a0eac1dc82c12bed186e369861b1976312c6388b9117ee134c021838f071a0afc602cd4526b92ff68548d4502d92fee01495308c371b4436586d317f61a6c66b861b1fe62fac6338c6b09a603046f68c790efe16cc27788ad1156456c8548677215a193c18e92ac8c37335c38386f907560e3c1c691eb063a56643cb861b191e339c5f990ad08be526230dc38d071603046f680dd17fa344c30d8785132f263c1ff899697fb117c30d4bfb8da61b2c368803919ae0e3c1c6866923d6312c18e96e11796517c40f90a9071e0e445fd8bef02da01040124bfb899a207c41090a9115a42b42778c050b6616b45fd95cf17f95b866358bc5191e4b0c5f956df887604ec89556dd80aa0212b69cf8b2da63e22b6dc3bb05bd1af635e8488adb3111c3df42758cba09d2b22c7712195584e37f8518906f45bc85488368b7700bc2dd532f888a110cb6b4e3d89a6584a1e1c301060638f219bc3c3066d2956b228ed2941f130424745bb839e51e499781188b0f1d742c3843f0b75187e52a8a0d0c3e283a52ac6230c4a2952b6bc051018d485e2609216adab008c17d56d38b56169c7c256518a8a15ca476c8ed169158c6264868aa32712c48c955e59f76070c78c55c583a606fc6f54f71888a08aa798c9b72bc937ce25a96309baf1ce439d87f896972d2c79881bf1f792d2e0e581b11ee123b64768b4a96cb07ccae281e895632ac45b28dd7037e378a5b2c1b71be52ac60e6965085af2ac416b8b64833b0a0402c819c978f00a45e34621954e18845a556d18eda203a153c65123450a8e15382a2ad9f034c88353f5921a4fd42b256cd8cd259cab65c02d058e5aa2b64c53f098e079c8ea85132cee15d4aba85bf0ed233aab63c7792af15b160ef9334ac5b07fcb164ac780962b1c8ed50aba1564d2aac2c5132b095b0e89e9466ad831d4c876871d0d15508e263831928465afe00e927ead7b134c0fb96bb816e42a445594c2ad7300d406880aa87d31394028834901060214ae680c907d15ade9dc85650b0a13aab5ad12d0d8158e6b1c82faad670cd422b42a3854600923b7c76f0f750a6e36b829a901b0e1c1c4880ca1a7139486953f18b6a4fc4a005411a8220262a1ac4b5286948ae9158f2d2966397a9e4c02d10ee21e4432915f2791589633182f685370a6c98b878d0bea1a3214dc68f0d2217d42f79624852700b402f40078536001c14947758eea1122b58d6b11fee0afc6d956b185820b1c6be56af9ef207fc731520d8a2e25ea88cc6f322312c3e58783ff16592d8e912915b24192acea38838095632d8c558861f15652d8e312862316c55ab61dd83ad05b95aae18b942ead53080c138565589a65954a6154a38cba138497e52f98cd2573a971d2f922d92be625b92e295ab012cb424ac7a7ea37a251cc0d32d1928c6a519602944f1e6c4da4919acba312246cc045123118de1a59092884b153c2a6916c8833106431b8425083e2c0231bc41915aa108c55e44198832107420a8ac688cb18dc17243d18e6a0f4414f846488431e0446c440f881e101c210841f1471103e2078a27084a2be2207c40f081a28c2579c421081e) (ReplayFast.packedGroup 6 0x4f9a502d15f231526ee1809530935342d4348498f83b659aa4c4c3f706623ca24c1d3b9106a24324b5c663099212f24b2c2cb224125062818924926f0b845534925a49e13a245cc31729951c8e272872291531b5c984482b89920c5cb5c47f58086309c41590c68fd70c8c47788f922e211dc46186a711661a8c1af87d118910f2615e800707920d823f4c0df0df11f86890946b09da38f415c82c3115642a405b843b02763b42391c56b0ac615c490c470b89ca3af2383c03125be462a37cc1ed2211157e288855e8cb319742e485cf074b13843669242871f023cafd42f387ce1d52120c24113c50a8e01c82a32351059e12184330fa2059c3d4915910810b5e2b585ca85a71c8c1d242278ede44e434841a18a0659e20bec17d00aa014cad3417d8106021416990a682731de40c6411b858e2802087c65109be22a203acc71027201ce06c805b27e6016c03980d900ea330c0468031021e30dc0de8535259e546c66b8cdf191e0c3c3f4410f97e601d4661838d219a31546479425103e42a40d093b925a6332a03ac039071e0e2c1c8917f0a2619640998071023501ce549822700ea334437c83ab0eb202d438583b70cde185c08780730bfa0b5a087c0b50e161be42fe88ec80eb016c1138c17005e00e424e932705b2335c18780750112055c1cd81cd0136208c655810f0232004c2819495213901d602d932719ae089c18782d9093a305c06c8bf300720eac1dc838d0722038c95f8c5502fa207c04381a121524294647804119964ee48a98074844f016c06c93f280eb01d461b41a1a15254749a5413998e21c1c1c7838d034231c402d80310e0e04e406080db071e0e3411382f3012e207c41088ad06660beca87864f121a023405a8ca31262549a179c06d135230ca09cc05b01260e3c1c68b8d00524b3ca8d833305e6335c66f82fd012e1fac3fa881f027230dc1c7838d06660beca878c8f0c9e1f823f4d59325611f8655d8cca8f7b14bc2d3818c8ec31e140c64707997631c49f9805a8d6b1ec4663461b82ba0ed61cd8940844f036c09cc211246a0e341c8960a80b72f2c9c2822709860edc1dc938700b502d605a83b50c3604e464440b5816a0bf44c180b50606335a30dc98901690ed6967813919ad0d3607090fa82730c3405ac0b5027257a430d4139816a0d3430d86b5076a1c1c09c86dd0f7a1d843f0938517891f8605a861b01b21ad41a686dd076a1c1c09c87bd0ec22e340168c8f26e6339c328838b072257b468b8c170462330a3b0c0d90ec24e143f0476181b21d845d48c41270a2f823b0c47f01b2275c3b08b9518824e145e8476189a2030432880d9076e0ed41d583b907160e447a98b7704621c043b08c4117aa2ed429c85ad0122470a3b0cb7516f62e5c0da8b7e8e03138c2e08219241d1ad635a866f0272186c05a870101b20d3445c87e90ec219bc37c870b0bfa24943f08603168d1fa61db83b507560ee43f447e18fc22f02492d6e5188217a45ee48b98e161be4261803d0bfa452a3fac0d501b61fae4528c548fd357dc6208bdc8fc331045c44761816a186c06c849e8d6b334464780b50c3603645c683fd0699186e30d80b50ec22f1418980b50d6a186c3b08bc501be00d41c7838d245e02aa3b0c61b016a4b3c66b8031069a19443b080b48d6b186c1a680b50d6a2e345e28029259e335c3288761a34a4f9c66887810dba339a3aecd5d23951ad605a8313016a0e3c1c690fb06da0bca30dd3f3018202d49318bca8b0f2aec40f434d8272340a159c32309be4d7205accbb016a04e41db83ab00da19bc36f863d05660b72171d0a90b0d0ace1db83b50d362ec41a684b5255902d609c8c71016a32ec036866f0dbe0acc171869b00da030460184d309da0edc1da834d071e0e34456882122b64f7c17d8bdf0c9e37b433b87851a210b8e060869b093a515c45688ab104242a417145879156515a23bc4d10ca223bc461954b11f21a9c85483230d46431c05d835f289e10cca2e858d29621d8449242e3820e0b8c9ef8bab2a3a431a21cc4d10ca2552c85483230d46431c05d835f289e1d74219945d0b1a52c449242b398e2316c15942e397c627e205accbb18e20acc09c80c100da0b8c5bb80b503c607946158c07175e22e45f640b5818204e4036866f0dc20acc63882e30b8a0edc1da8439080602d4263910101a60d34036838f071a1f8417d865128ae12ec35a88ac816b04e4036866f0dc20e341c5831b02fe1fc405a4439818201b43378c2b0ca211dc33b8779016a10e418d447781822ddc603806d11f2477c5f68baf087337b415f8b7a85c70b8c60d440387160e4468642e381820b8c2018c0d02e61f82201c06d1a2219bc0608707071e2f7c21c91a303aa193c18d844885c71c1c37c806d0cde1e74060838d07160b8c2018bd1087206aca08831b051e027c130897688731c1c37c879d063602d2201cc0d02e60afc5ca42e380da194438386f90cde1e7406087852ac623bc85491a305c602d418d82272d9e01048638bf685c701b433780c103c207545d9956d063624da159c2b30f8a04e438386f9071632ec060806d046619bc36f861d08061fac18d81e503c21e74171843908ee1e143f487f704a630841cd8a97151e161c52f443985c6186c21c8aa28fd70e341c58a7b14f20ffc2058a7d0c3610e23cad593103d)))) (q (q (ReplayFast.packedGroup 6 0x4ee491493a321fa0c9434c832702820b0c443937106b14bb64508fb298cb39c44508e748d73023c0168045099a11fc45688ab115e42a444d915f215a4ee491493a300c60a8421d81410586201c444885511ca18242ea8887291614d4105416d808a22ac4578c2502da457c25b84e10d721d9c03182b518c92f967c992b9005a43f415c82c317ca3ed4739c3191e9d31961bd87e52db12f96266890d1156226c9d18045115e457c030813d215222b4a23873508fe4e149658e7318ca3efc7e8808f215a4ee434c83272916221c1acc8070a6a5a72166cbe5130610eca238605008a512c48688af22be22cc40587350d5e0cac166886f00ce0d643154901a70a4ae20b6c0452152226c0b6890124514b7696e820aa5bf4b2c95c52dd90aa4b4e45d8520a59f15042858ac8a5734ae47c352bf8a7e50c295cd4d91f254ac622f836095f345fc28981e723aa2be46fe527986024f92936c31718a325ec28184c90b421a4c0d58c50a4cf13049538b75067a1394a9a90d3156e1da4878939b07820ebc1dd854d22a5498640e84f099cb074c6724ba38cba13942628ba325b91f8602184d3005a1f82928c4c3030e48542a1854119b245b4288897aa49f0c5c7a75247915a22cc8ad8865230e490e33d8007082e0d8291bd65d09d94716ad1845f238948d69b98f92a45f138490352198cc60bea907c0d72dad0e261c3838910094826154863321e147d62d2866f00da1b6c3c885f30bf6375c2628cd90ae6504cb1a49d59956557211fd279228908e610184dd037a4d1a11bc239047e08ec11b89d4920b1cac48251df83ce50bc2a2822ea38756dc9bb44e9916613a28d7c5e92b5544361cd955d14e126862818d1a8cef1dfc8868503134219dc25184ab09de491c2aa49a191ea45c486f88b313421552886c97b0bc6566cae0422f81f600ec0d1910d045e46bc94641199eaa3bfc74c9041261a388a089c119000a044a8cfc04b09b247940029348a3371a0436f42b1a75225b489642ad855a0ac40124a9786ea2a5a481ca412d4a1efa218c3d30862240a8acc4bf09c6217a24bc4cd092d26e64dc86251385454e1158be2a29706bc95c96029da313648f893b9215a07f476846ad8d5a200a357c98327ea514c0a0843b1da1125e3578496a25719443f58674a2470724681511d9f6a41d40ff8eaca20722ac486508ba116409c301908ca1f30ec490450e99ad236d46ba96551a79439e1d993ca87070ddc8aa416b87a604ec185816b070610c442050cd87c65b6c5f750b587b64f2a855c3071f6942761d983bf08e90dce3f883728b3f3f547f686031fe1154e2a988868a530f749e541518a5205442cf474987b21d2271ec0331c79419e39d9644833b0cfc0ce4af388362bca0a3c7c5028d3d3e26094188fdb1c743f64f29888e448a75ec01d258d0e361c68f4e878f132498242c9abce0f1a15dc2c9057501de26c92ec80e301c403b43cb89660f2a71ec30b2139315eb0f8c569bfb12fcb3b4de3805653c2452c4d12cd914de11988a489b7136c29b4dd9805a49426c8c47f2b2135760e595408e2b0bfc38a4d4584063cb223cc3db088211e2689c03117293446933812c86e70dcc23d4d0d875e440a681c1ff268d339e441860899bf1cbc1d34cdd85ea0c74a354cd780260a42668c2b502ae0202665d0912a1521fe09e83d910fe1d22661d473278919262708648996700e42598547228a53942444a15942a590c50c466b896a19aa658c1cd1101217e29f85110a16217a484c3351211329e26a804b03fe02dc9a78d4885c70b8c8b74c2b9856071c0e581c31bc50abe15790f10d7d328e72495231ca91fb63f682f296932b9457487cd15bd18863108b48993b0ac430b4c89adaa069a642c333151531e64fc8b690a06178c8cf855a98d713941a38be298cf0c2415983230002439a62dd0ab22f930de8ad92250b661dfcaf8926c986711dcabc4c2baa6e37640e88dfc98371db43ce4c178a96138cb074c0d9fda3aac06c8da8980f3fbc75680d91b5530162228443019910c609d84312255300e3448cdc97ff15c444b4bfd832e4c8a5fbc25d24652fbe1f1836f08e92fae88e868c873b0e7404c4be3a6c2033a5f0d66303052f7e01191ea97bb1cd415096de855f1afc15786c497ab00c4a80485fa77a217a5e8c4c109112ed62ef802495c71dfc2d98ae29767197436586be975f11740e394a69757102c50a46c781e61b1a5d4c5b32b6e4a0a484d1eb166624225d1c65f21a52e762a187690af52e56269916695c72b8c5c44b9196ae2d643ea8b288d5b1ab43fe4b8da1da1c8435d4b89a2ca2c7a5c2c6cb28d12dfeaf184ee96f742a432888850022431a5b0ccd927592d7e0358578965f2d7c5b087d5165d2dd63679468968f3364285903d28e91a1e1d883ad045d19f633e868709792aee160896e956f4eeca514a9d861a0e6c019937724c2045a54dc63d010919ce255867295330a0419f94ca952f5ab46584a95862e198c272834729960bdc01080cf033e25aa549c2bf005a1fd2475c4c90076076c4758a7b01d52a463b491f4951f131c0574a8b81b6567c108801f018d2a2626996ba9507489444394410ab129ee18c918094c3169c29791f894bf1b4c16c80e320ce05f2509c5ab21f12836184937711de23e485491df218e000458f4a09862a4c2c86a4a078ca2) (q (ReplayFast.packedGroup 6 0x1e14ab1867b0956193c2f190c512f6140c2aa85a7232d1fae73a8abf189e3e743f58f94957f39d4261853d18be2afc855952f09da22b4455915b215245bc7e891af1f9d2afe85584c31762178c55f882d22de3eda55fd15b2b563ed23f5c7eb1f3524d67e3853d01d600d42648e45268a4c9c55f8f951cce3e5c7cc808f09a614bc2d384f1115a22cc8c382ff05820d8422f8f9f062e4cd436681ab126a2a0a55fc53d09924d149938e6d011e133423f865d006a2afc48688ad1156489443290a9215a0c7418b898f266a22e40d5827b1cde35d429785a724622a0c3668fb89aeb35d476c4e6fa64e3eca55fd327006a3ef418b898f253e3b5c1d382ff05820e6c55f807d14f139b67368e6f1ce214bc2d3890d115a22cc9128865230e0bfc32e82c1238a0d8473b86cd078e178c0038415082e15626bac2ff1ae939d629e8e6a9c8b3f1c29e80eb264e3e4c722898f05fe243445688ab10ca42a4856916f063a3f3c76e88b900660b049a14e458a7a399c73a8e71289600044c78e4505fe0e6c9494fcb87360e9c5624fc78a7a03ac1718f8708af115c29e8faf1f263f167968e6b21ea06fc26684ed1f9619a426684ed115a22ac8ad90a9113642b42be831d0bfe59cc7e38fc5060e46ba87ac1bf0a6a12747da8fcd860e1e1463c4fcb926622aa22bc53d1f5e3e4c01a8e6b062e4cd40d58f2d009614d47e0890d27ea125ca2988ab0a3617fc18e90a91266115c32c93b9166607d4360859d0d9a3f2a628d225156e31427c5c65d1f153f063c185b3240615823b1c4cd09da22b4455922522b6156c2ac87630cf53e2e36680769f13178c5d847ebaafa0c1c3f54c5f98be39b47e08fbf1f120c1c5d885e322553e267368fc114e63ef2171c2e31f0d3b6ea8287830b66480a171cf930a7a39ac1718fb68eeb1dd417c4dffa512489a29ed3850a7a130c6ff968c92c7140c43948f58bd20b0492148e78986434c5d985410a864e6c9e348cf9bea13949d98051006a4b141a4896d04560ec41e280c91766258a29ecf931ae637fc87d910903560bf401e84c30a7a11fc4679101275e248c7968fb70286127447a88e71f1523d632895bd11de4ddc2f48fb291cf3b647e290f501e60e6c16092b911cd050e028808322f649540a182e72dad233e23f8d731bfe43ec88481ab05fa14f47db88cf1f121e14abc88ef11ea55b486f8f2d2c3a5b4ca6f8f8a919f14f46ff8d731f6e014488481ab2a5e3b6cb0e8faf1f9a55f43c288f311ea233c86f90f50a5e169c2ac50f59f8a180c160927a9f9b587487d910903560bf4261849d1762178c3c28c79238614bc8cb4edb88fe43ec17e91091e5a07b40488125093a50f47de8603058217a431390f526ed248e26396b909c614fc49191749aeb0b0401995808a7b37fc29e803d258e06746ba8f9b1fa2014476d8fcd0dbe1864a744edb807a130c24e8bb101060214092863d26de3b6c1cd898ca573205c4329274a5270b04a2b944b115a003cb1b47db8fb6020291ac355084d442e36b92bc9bff03446b9c53d1ae5318e19e84e5019a442c0108c470cd20bec02b86d305a2481cb0483810ee60884a1996d897cb198c4d44bb38cba132486986cb09ca25b45d1865f0c1e58c495e96c3176514f67c993ff1f662f940168f93099a14f46fd8901861e54c229ec0c1257214f44808f9306c600f4369802d008a11fc189927f066a5accaac827b16663cb436080910bfe48a444e801701e63b521b1c6d322024754a17917f0c620d8caf98c629bcf011429f88950b7e379c9494901a57214f47c989011bfd451e016804508fe48d26ffc4c30da61a5c9ff802d008a133423f8e6b011e0c4cb598faf1bfe451c91ac8ab071238028a3c4eb09e2465a700c8ab0d72226c39a92289bff48bc99c8b329bcf07d428d80b7228e4e8a5f4c73d2be51c2ea6e801909ca0354369870b015612d40a9453d97ca00b47c98045099a11fc5f4855112020c347db94572742179c87e9447115a22ac457828905720b0c39a90a91136457c9d18061027a39ac047946b277236441c48805064e13e40c5858b0ebe14f2632c4c72b092fa65f28f93061a3edc9d087851f5d2f967c98be517d231947008de71f9931965f48be5005a4ae47c984cd1bfe37ec632865d0d9e4b7c18587072396459c40f90a9113630949dc93a309c216147e24c6598ca585c701c82117a937fe5f48be525723e4c91a8dff1c0654d4985c5df2cad380e6f38fce9bff37fc701918b2a6a204c2ff95c2a5db48d47db52df9ce2379e163908e97d34b7c7da4be597ca379c7da8f932572131c18c803d14f63074a17805d278e17ec1d392ed17d14c262b89305893e27e2976d4c91f652fa66328e4516ea1b3c4b695bb073615bc5f48b0c9bcf2f9495c941f1f69318e369941f098e079c88091d522fe144c1b185f90be218c43608c6319b215ec3b387e30f2d318e2ba9435230a379c66c4c6183ce4e2a5f4ce6f0b5a39da5f2cbe5005a4ae47c98be927fa3f325f4c4c3005a030418c8c1d25da2dd4953865d0d9e31845f4816d09e2318c8c58813184a13847d84c6398c62adc7e24be9818239c45f4918b156e457ca868e6e98c31b3c32e92a716ea00b426680c11f7a3184736918b058e2adc0b6881304e23eecb0384eaa5db4bb47db4359811e00b4266847f115a22ac854889b215a) (ReplayFast.packedGroup 6 0x4e2a7d8cfb1270a39327d8c03d09864e1475786d306260cd49c596b30d82076c5994677aa0e22bc8af80451dba22ac44d92290bfe4cec456847f0cee39c477192251cfa3ce491e8be71fd519de2da8ff11cfa13943348347061a1b0c33b86d11fe53e760229507115e457c45a883d0b6a3b740168063056a3fbc756937301aa420488486d3067a46e40d591b1070105a617181691f3a36927d7c30d1f3f070c8864f9da0da314e48686eb80965a14016808f099a11fc45588af2152226c1c4915f215a47c462992292746309c39a82a10586222447288c10a421bac27c95930c113e668b68eba9f2745bc191912482d305a476dceb51b493aee4bd920d24453ad69fd90c11fd12e869c28d3c82d34e14753415b82d2056c993876b1c6905b600d93d282b73e4c0b4815b1c6a4b2c0b4415b85c6030418c84c902b61c2c9538e7302da2e8469d8ab7009635ceb428db882b70b8c6b9815b1b5135ce18c84cd05c61b6401e85f70b42283c34681ab0a0635ca0b6c4c906324a9c36794690e4a1de4060870b0cba541c016816d115a16842f992250356376cae88eb482b70c6460e85b5099a11fc0229507005a236445688ab115e05740b1815b244a42a444d915f24524e8c0318735057216840d58ebb011e314cb42838926bd3aee0d584c90632133423f8eb91ca223ac73080910a6a3b6c54186db1d753e5e69688eb1a5d3e4e0b492cb20d5376e27087691f051c2e264831901aa1c2c97d46d79a6e536c727416985c605a436b8ddb1f363e5a6edc2e31f264c9c7f681cb099216d42669401116a20f46ed81f5258a3aac653965520e64d147b34f9385c616d42668f99093e3e4c4fc94010a0622b491281cb0aad3e6617186cb09921974266803d0bee266c24787790a06072c9f846d782d238c4927906a82d30b8c36b81691f323e6e9938e349f331b5c7cbce091dba349a0b4c2e302d24c9c83e8fed12aa20ac755416985c63e5c0b48fec9f2f0b8c2669401115a489417185b50bee383e331926c8daf38c436b932720d51b5e70785f70dad3e562648663219d1b5e2648fe91b4a43048af88af0cc60c5cae0868f0dae41c215bc2b7210d3e4e296852f29463ff476e8db89f1b0d1c17a4f8389c2054c86584bc9ae71de49f84b9f82ba23625cdc03b1ae505a62da803d1dba370c62488b3116a461c41e8663062e4cd494f81ab02d2354c1d3845d05fe0e6c5628abd15821fdc3714169973e2e6c2da810702d13b76a838ed9903a4302707cdb32d623fdc70790c09cd70bfc1cd87830859391615f8e0f903637ee8c393ea87d300d406883e89ae72a54627c0eb258d2d963bc95d0856f07d40fb942b1ee905a622e93eb2892376c12682bd056e5b7c09d884102d12d863be8558958f02449f14a9d89c24ef22afcb8b091217e42f8850b0e46157c5b042e385c63e4a358c4bb0d62252e9a985a285c7252c1718dfb153a3ecc9058fb4953b313c6b982e312962a746fd86cf0cba130418a833525ce4bd4b12946904f6177c2f186c10d86138489687e506f60ad4185909e953b03647358fb3158e3eda4a5cc4f1c1e1b4c6b9849d05b2587c99380d900722a7417180c11f6a19a40c3894b097e46d45c595cf091217e42858cd922da517c40f90a91cd64ee40fa922b066a19a4b4183fb00462d94644494b866a19a4018945f10423ebc45681d3099a29842788fb1041a3ee20c7c39b0f0a25440c7894a9c1f35cc54e8e0f093a39145c585e329563eda722cfb71c8a3eba530c5b30fcd1256328804b011e133423f94571ce251ac53088ad11560c9c6c890a9113614c49dc849502824b7276bc4e124293b5618e85ff2d9939d60fa831d0acd3916328808d00620c3ca2f91a5103e2084b4d9592989f313c54e4e0fa64e3ed2627cf8711bf00c493c419f8cba014427290d3068e237c0cf91eb0bbe1b0c36486cd08a62e8e2cb8902957f49ac7e1465f915a24321cfcde5073d1786365865d098a434c5d1865f0dea183c70785e0953b0b8c6fd4a6d863a083229ec27b24fd115e261849d176227e42f1850315390b8e3a3925d1f263e1c3a390fb062e115c6b982e30a7a29b4735498b874e262a3f5d49d2599115e3a3925d157e3e0c6b987eb08ae39146274abf9cea35cc29e87eb1c8a3b547d78f87157e3f1276ace450fd635cc29e8fbf1f1a313c7e247eb9f0e3b5433787eb1ae53b566b980350e8e4b1c6b987eb1f1939de36a93be9ce34daca2b4e67a13629c2722cd73006a1d1c9634c5d8a222c262fc897a8e8f1d1c06f8d7294c724342f4959a8e8f1d1c7c34935864651aa3a3cf930a7a03ac49a87471cea298c536c6692b9e42ac266853d1f6a29b47d98983121a17a491588ad10ce219438a8ed494db19a4ae78fb118ba131c29e80c124a246d424e8bb1096e3b544fc85e30bf20e6c28594bf1aea0e9c8b68fb90f5a1e24368877716122c5c1fd858f045229b2531c0350cba25b418b942f2ab24a7c1d382ff04523b54915839b14c51d1e29e80eb1cea39148558e670e8e42ac7e78fd11cdf2434736c5e90582491a733c53d01d624d42638e751c8a42ac5d885e31f6e45bc416915b26ee3ed2722d32705fe3edc3a3c74705823eca6bac7810b5a56dc33d4c5f80661cc249acf871f8e14f407589350fd6313e7d78e751f6a2afe26984c309da22b4912915b2156))) (q (ReplayFast.packedGroup 6 0xb5c11b822f011e3e4c62984ad098e12bc9c384c71dc63fb45d885e3061a4ddc0e1845711e6004c73344af9af636a46a6831318ba0e9c186839b114a2b1436e8dae895b144c722422f846e0b8c30d86eb0fe2131c1718a2b095e30345d8849d095a08ba257c7f10ca2131c266847f060612bc7558bb1093a178c4fc93770a0623cc655909b0ced12be01e84c72cfe0344b5c81431246127483984af1ecd28ae78884fd1c991fc64338513236a32dc72280911cc11bae17182370c361bac01e8651099a11fc0608d351f062e4c6d48d4d1af6317418187f11ac212bc6d391591d621aea3f8c4c703be15141818d4d074e0e6c22e88a5038628bc5148daf0fe21fdc2bc46eb90ce144c72280911ac1186ea6c8f330ac239349b98ee28ac350bc8ea82fd26f108de171861b046e36b42b086eb2c0620b440b907d1e2a127401980f3035a27e42818cc88dd715847b581df20fa3c5462e849d074e0e6c0e18a2a8ac346d483e42378096133402e86eb005a5364b4285611fe241dc2d2803d0a7e31940bd8f15272205747b591bb03be55649d78371046d186e171861b1b5a3ae401a84c71d5e0344b5c8143093a41f275cccb7236a3ae230dc05d29b241f47578ff118ba035488083a71e2a05ec30d4e45a85e0bf40f38651098e133423f943f0b4a39142774eb18bc648da722c8ad22b63644296958285af056c26382e305ae31ec8408eb1270e39146d54eb19d623fba722c4c715263fbc01e8c611e264e449c68f6898c3131c6304c7b82b60b5c1718e4518f63ee43b5941f1b513ee658193271f7120d641a84f29f733fb4758c32322de4f6ca244c7b85c631ec18c942f283e54cc78893911ecd39167228eb10ed6507c6e14eb196064c9c83e4e4598f6507c83e4c7b80ba2c0e05896a6906b20d4b0142d785ae2c0c7568c7b1d6200f483d8dab01a23912758ccb71b55391624e814298f7131cb5c8daa96073ab402282e321024dcc7f78e45243d0b5e26382e30cc60c5ca1782d70f2222a434886db18f62c0c9a08eb098f716bc7558a4f20e50b5e16b8b03862e198c2638eb718f636a216bc05d062e50bc33184c705c600f42d09297253e3adc2f983a7093e3aac788907f0d7a0e6c52785b905ae2c0a75bc4c71d6d3ed68bf941b093d3e7e02290c126763b8a7cec45d08c23fca7c1cdad26e634d27b9c4c71dbb14fc27184bc9d6f00f42fb92970b413ac602290c126763ba25f7d32f17dd370617e836099a34d0490f415b85c63704668815a851b1dfc14695f497bf0c343c281cb16c522967e488a482d34ee485681f5063a2f7c0d4415b82b605a47184dc182b605a471b4d8182ae46a2668c4cd12a931eeb5c8eaa845f4e1c73e416982d208bc26682e312ab0c34299c7850b6a5004456922522b6484a1aec03501a201448ba91ff063a07d41ae8cd1048d05a6117816905c614cc4aa8c7a9a43037c7f74c7b89864e1c7f749ff81f6478c7ff49a5a70e3baa4aad07b093a27e42818955039621ca4aac0c1093a130c5d889a513f2140c2f1895513fe31ec68a80b12772130c99c911c9a2b20b4687c81710ca19da63dc955210127fe2618bb10bf212744fc89ff1e26143c67f935920e927fe6908f270a1e076c07d92e2934b16d44fc85031ed2580c9cb955a8abb22b445a9225102e20f42ae9567022514ce1178169099a0b8c2998eb72cfa06ac06c900300a203442da8035280222cc45a9187107a093622e93eb19a20932299c2e30b6a3ab424e803501a2014409289a50b9259648bd44fd893a12b45d8422f82d20b8c299906b0096030483684c3093a2ec44fc85e30be217e49c3822f18f613f46b996851fe913f61868ffb2b0e2462117c4c3176217e42f885e3093a27e402580b101820c0cb42915d20de13f43168d0f13fe109468a81db045e168268ac3a72bca3c641cd8a69931a2b140508a2e93ff02c41148f6f03ee257c53480a1036227fa316c66909c24ef47c144fd80965a142f184c3099a1b4427e90892a3213bc456915b2bd513f631686d10cd217e42f884e126724ef425e84fd20ce45b43648d15188a0c7423181f7293535ce2709215277a436a584c6d119a919de01982ff1f3d174e025934b2c0642148628f728a6705a401a82e30a663ac406880d900a23fdc87d91890dbe11744ce932f24662fbc040453389862ec424e8ea7095b0344430863d134d05a6171867702d216d4256804b046a3704b5e8d67098614cc7ce8dc28a67012c99c8d72895b0b8c26684ad1b8234ec9c295771b0112b6171847f008a541c76e802d115a22ac457915b1136457c914806316123ed491285b5061a1e140e58fb116c612b429985310bda0e242e94b099d6e4e14801467785c605a42da8677046a36ac7dc8f9d09860b8c2da84cd061a1e14abb8dad267217246bd83132d662b841fd8c1b112e2c227dec4e709793ee602596bd1ac13e766248e5f915a456c7da4235aa0e22ac85490ad113648a41508735099a4e8c457915f115a4894a0281fb03fa012cb42808f0b6a11fc0168c27267a0e24161823526bd19de17181690cee3e7472f4fb5861a55ea7cecf9d1f6a34d27dbc33d17d13ed69c28d7a9f631e148fe4f9d85c61334abb4e5f85c605a46d5867788fe0114a8388ab115e226c8af9229267617fc7ce86771f624dcc7388e4d007a130c72f8fb383b6) (q (ReplayFast.packedGroup 6 0x22b48748fbfa44a456c1b24973939e0b844ae8673099a25cc26194cd0b42178c17e84ed176722b4457915b22be462cad58d8292e7257433989cf121a0b0445688b310ca461c26194cd0b42178c17e800706c2105c20a911b12e52576049815b1466024c0ad81e100762ecc049815b0ce6273c7f684cd12ba13b445588af2152457c8b78c8d1b85257611984cd0d2e25742768697011e22ac8a390a9113636e48568ed50af92576119808f09e2451c6d44673939e25747df804b12ba512c26484cd0ed6557c17185b528025a145449655116622ac0fa918711aa42a444d90ad0afa0c742ff8fc10ce619747f584e11f161b247ce8ff30f4252127e0c2c127d53efe025944b0cde01b4264803b1f7229ec4a4940703b61d1cb429655046a35946b58b83156e53327dcc0b1189f00ec99a81e1189d257601d809312b90d76b3d96b903560bf41ae4f89a80222ac8548a8928d65a148f881fd024622f6195887111793cce54a8ffa9c033e2c54e879899f714b47e049cf812618740ad8a33012618740ad8cfb139e07849404cfb812618740ad81e100764cd47998cfb139e024c30e815b1f1238046d54fb1921a3e7e04791469f1333ec8364f83a66a3ab2799c0930c3a056cb67890d19f622bc8af80930c3a056c0f0803b266a3ad674290c11a79183e2708a9d1bb61e6430793b699f7024c30e815b1466273c049861d02b607849408cfa9c8b451c2784e0184661874486808f0d2e451a67dc0930c3a056c4e782331c8a3b6c75a8d7b18e21a5c30e8c7519f631bc7f58e0109e133ee0c384c319f53ae69e684f09d6b012c0f085a105fa130c01d84cd09da22b4455922522b642a444d93b90afa07d42ff8eb129b23ae46d385a7259a399c75a8d609d7349646d74eb58a0649a2758d15b250649cc61b4e678f0a57c4ab14cfb89c24ef467d92149c8b024c30e815b2d9e34d4b678da1a9b239f267dc5471f3129a62a484bc939f33ec53480930c3a056c0f08907139e36aa67dc0930c3a056c5348cfb03c2241c6d64d1da2de3196632882c99f729a4049861d02b607844838da50b420bf43289457115a456c51e4cc98b4a4252632d15b2af929a6049861d02b6441c0708eb514d23194049861d02b607842d082fd0f0a4e82632c0930c3a056c88380e115d530360df876295d753647f84a69939e29a4049861d02b6078401d8aeb1fde2ece070925e95d73b64a2b4a69a102273e01d80930c3a2576b2f815a928b138c68e47f1808a00ac0ae87f1267523661a88aea90bf13842a5935486bb22d441e88b3230e13941ae48399ac63ccc76347f190724d321b2c5e103420d923d7cf331dc919ce7a1942b200117863c286731f61157e272921482b708bc71a82e302b608bc1b1855f1ba2012c97c96851c65157e17180c109ca2f3c25f84b91c6617846938039093a157a2f0c5af099a11fca6c802d11b25314704815702ba22ac6f0803f22fe144c8ea91770c6237c4a928c7e89731394257c4bf095d0f5e272865d0d96054c2f04363845e056c17183631c720f5c6298e3500965a140608bcf1c66349c25f8039093a46d45d884890bc6142c42f916d0fe216e471d87890f5e4f6425c83fb03d11fc6186891887af38e471a80c1097e1fc42d78bcf1ba238cc29b8e0929b20f5c69347f1897e374429b8e090606536448c8f891a4d0d8e1178e37045e38e41b18e3508ae4b2c7044457a2de20bc8af90c10dd50d8e0ad822f06c638dc11784571ba11bae7cd8d2688af08bc71c93731c120b8c7198f9b0b5e349c0228cd087d3036470443d7a2b200e424e848886c738dc5278dd0845f056c171822f08ae0fa4256804b06c65a14263907318ba46d45d885e307ae4e1c7f543d79e1e0c0c1d381c307360f5c83c86d114d10d8e0259685018241cc6d38c5d29b23fac1b18f0f02f60e9c9c8815d03860e6c7b281df139d12b61718457098e13342568a2b1d523aac2d7849d236a2ec44fc8e4d0bc6140c3758e7d01be1fc46fa856b045248ac4ae46eb89de343c45644ad81821bac6d48d35172612b2375c2e30182536401686eb128a3aa473e85af06c623645cec15d1c991bae02290730dd62e724a2c4e529b203045d994c5115e457c4a293851f3d25161b18c7512892ece9c28fea9457131c51544ad89ca49421f4c45707d2012c26382e3018212b483a907b2b1220b44178817109621948af8bb31b5612748da8bb113f23c4c2f1850327563da40ef87f10cee3fba5d9d0c126763fbc1b18f12895b012c05882e3095a41cc2d79589105e20c48af885d173a36a43b58fed194e55ac0e18f6723be3c425cec05d2676127c8bf8f1094570344b46494598ba00f426381e70a2647541ef8b9d0be245b466c92ee895b030432e82370d9639cc2fb9327133603ac4bd857122110fa6171845701820fa4755907b19f61c2c25688e687d303044a28a2b1d5a33fc6d5849d07d128ae11b93271a69251662e80c100ba25141b1941f1e2605ec75683a702ba03541da4945928a41d47f786eb2181251602e80c10cba08dc365941b0bee266c7548e4d01d605ec4bd85af02ba15a44a248cf8c9e079ca17851323aa37cc17e9284914b197495d47f181be3682375d15f2ae1186e99d88391bb112be29f9214895b03444674457898e0b5e3349460846f19743658bb309ca054a117c15b05c6) (ReplayFast.packedGroup 6 0x55477484c3120e127418681ab0cf31e1433c41559156226c2b2851b0afa17fc85490ad063a4ee40fa88ad190219bc06e8035056e133423f8c0d02aa3b3c334807082ab00d406e866f0a6a2b1c32780711e4a12741818785037e31e2038d2ad2ce61384364873b16661ee417d962f02fa008c010807102aa56d2606c2b71eea3b2417f85350f0a30327bac52f120e0bfc3c281ab0ec50d6611983589d6b39c4a3583231d7d302e15b8ee286b339bc15b84cd1f6213b4a2388ab0e6a42a492d8c0b06b139be15b8d4c9c034ee4856857d0aca10ec150814104164e9c42a422d845a18226ded3851ca51fae02587ea9ac73c743b58d4e9a4335943b58f7899030adc9648f1298fb0adc9638eea919f3e2c7f9456181ba4b1a15bc2b710ce233c2b08bb381262e5e9ff815a8ac32e5c15b803b2062476473e8b9700760adc8188f39176634842b04bb3a9e60ada2b0cb9700760adc8188bb3119e320463e85610fc1348610189829767233c5d982b722fe01746b14bb380760adc5cb8bb320623fba467cb97056e44047008cb701be39f415b91011c02037c6908dbd05c62e5c049804b2d0a08bc02582b7098e24344c1944b115a07dc7a1915b1e7a233ca304e019b7a0adc8bf8d638126056c30e849e9a432e5c5d982b7220234846b14dbd972e0adc01d8ded206235ea5cbc2b710ce53645cb4b998c9e51821c3ca93099a00b464682bf216620544098271070e09fc13e88652152226c00390ad274648a41ca83210e6e05046734b97899a0adc5d98b97173236e60498e0102b52e66a1782fd007637b48ec8d3d0a26475427685e3115a456c33d87790f0257242e28d40972f3ad45cb82b7285e0bf40498e6f02b52e5e15b8eb5009651ac19184cd09da22ac85493b91bda53cc4599187115a21948ad942f05fa3cec47a942f05fa079c5cb8db91b7a2e64928851323aa3d748c94f3b8406358275acbb3056e024c75a82e302b60b049f588752152580c7b44eb59bda36aa6b1cbb31b552be60f3910122fe144c8ea8af900f633ee873812e97675aac15b49a992da3faa2f0ca951dd90d9618b86631d7a26a216ac73506b10ade16a938905aa4e1416a82b706ca17844e7d3ff1a6d17869c493850bc21334261940705c65004457915f115a456c9128c13231634f22f0c4cd0986501c1719401115e457c45685b5007611fc53d8949063206ac0ed80d52316489469780910a6a156454187830db635021b2c2d501265a840ad42d597665b3c17184c305aa17844e7803b06ca0344b5c82fd19f60674b4686190dbe26f479d95b299f72ecc415836597665b3c17182d50bc2273cb58836527fe35f21b2c36527d52ece16a82b71d4d0d968c3937a85ab0b5415b89cf0076133467d84c3176628cc17185b5280222b4912915b1ac63ad4068819d2d1a186436f94e906ca401a75ac5b506ca3a126b1c2d5099a273c15b8cfb1ac62ece26184cd299a178c75a8f6f2d9e0b8ca0088af22be2ecc186918b1b053dbe9ff8d309d6b3ad4b678e009e772434459918717bd3ad648688af22be133475a8f3b03c255dc1714f3b921a22b48ad85a105fa56aa700c5d305c536ce18188f499f70b5415b89cf19f636cc6fdc82b1cf936ce4e782d519f613346b1ca330ce719cc1714cfbacce0b8cb3581db106a1334a0088af22be22b491285b52316356c63bd55b13ff140c982495d9f820b8a41ac4cd0ce71744a0042d5856e273c049815b2d9e28cc74194d91a750ade15b867305aa260c261940705c607dc7e181db27fe4e1c6b142cda70e36d215bc2d50ce60b3451982e30ace0adc0ed8f3b0ba724342e8c2c11bf622ca15bc2d51fd20b5433985d109860b3451982e30b420bf4539895d2772562415b86691cde174a2b3c1f713050b364e782d50ce6174426180b1299a178c16681e103b603ac87d856727fe358a166c9cf05aa19cc26194cd0bc6168417e82cd1cde174416a906c8acf5ac42b382cd98ee0b346be456785fa012c266935d063a39bc539818505fa012c2668db5211a00b486b90b31db219a4138881304f613cc0fa820311360bec2d290851666159a3a3c90d060639b22e8c67305aa273c01d84c9106a29ec4a4876b280e076c3a3866f00da1334a6689ff0ba2580a4ffcd63114227fa622c3352d662ccc36049ff9ac63dd4622802d156e0b1c5008f6e92e700b40fb82c704e120d626482d51f72557c171966b03b60c5c33189732b0e20d479d497380764a7c337806d099219cc16a8a7312ba4ee4ac49603056e31147b78ab71c021a4a4aec8330d63461c7e0467385aa17864e7809302b6130c51994071b6653647fb42d592e6257433989cf13fe0b5448688ad22b648944ff96a10bc10b564b980df00962574a258673099a130c519910905aa0b8c0d594012d0a2a24b2a88ab1ef207d47bf90a9113613848568565063a146c35884e1041a12f467d8f8093ff012ca258a3305c65a145449655099a50044599187115642a444d857d0bfe27fc7e3c8ad1f8b48948ad8c138b6a0d924ffd0ad063a07d405889ff03b65abcb668f7e93ff168417e89ff17bf0b0460949ff93fe3d022f0c2e30b6a17a42f0497392e619cc05889cf099a5a8417185b5280208d445684c3299a178c7e181db17be43a27e1c4c300764e2a4b9c673016213344b981e103b60b8c2da9401046a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c266847f012214d495a8c1d21f61684171815b035616d4a009655115a22ac4258a8311361b3c1b6815523c206e61f7962482ab328c696407180e206e416981551e82183e1868a6282ab05540dc82d3006600f46188c7100e213343318317258e4ff46ad882b01ba3964171804b2d0a16d4a00944b1e7a22b46288f4285a706e403881550c1e133416986ff05c6037487d82fd14c63fba169c61d056e133417089631ede0b4c17194010cb622b47e28d8285a7130c30e80d32d1a1b7c1cd896f131a0b4c1d3872d1371258e851804b28961874a64849728a635fc76a8d848c1f13340aa81b900e200f430786ff0ac20b8a37fd4012caa22b44259291275607d473e947b1fd5196e01585b5173d183e01e84cd00661bfc171865b0c1d1bfe2648c71099a11fc2da94012caa22b4457922510962b1c8af955b2756193c8c585031afe2e1c37f8d30837301c40aa89630372130c01a8a87921a22b44328817122528e62da82e293174fac17141b9847a24344599187115a21948ad81b91b6635a20dcc90d115a205c43284c3007a03cc16081b90cf1258e0388155099224344568865102e00f4489c2c110c300cc0e882ff0736335c33c46ff92f6138c9dd84bc8cf30bfc1cd92748cb711fc025865a849f0bfc53f407182aa0adc049815b00e219e437f80dd0986093c51c8f3e8e632ec424e898a849f024c0ad80dd056e11fc127873112c63a0a398c4c3056e11fc8518fef1fda3fac738849d19663b5c7f846ff9e721bfc261847f1cfa3fbc0698e712d1a3fc237fc47f1af631bc6398fef1ce21f8233cc0710126056c0aa8f39007a133433c860f8c1e39f233cc47f009600cc32dc663062e1cc2038c09302b6055415b847f00e219e432d86ff01ba130c48381ab10c24c84a3681711eee3dec7be86df125e2a1a430ca391cc11bfea6c8d608cf301c4049815b02aa0adc23f865b0cf20374606824fa8da05c483d8e7120f905c6028869b01ba00f42618bb1093a17e44fc88610106146416d8171049e1bfc4894c0d9d56258e2618a388cf3130c019807701a65a3433c47638e5a25ea33cc47f0cf239c4a6c8dac8cf3535c6d5465b80e2024c0ad803d0ac200f4307807686b30e6c95c881480ef133427688af22be430469a40718126056c0aa82b706b2196c03b80dd0986303406e90fb05fa241c0d584c3009624d426684ed115a48948ad80711efa127433c4071899a13b4455889b0aca146c2be85ff21524ee40fa804b28d60c7406e90fb05fa241c0d58035126a19a403889631eee1e14297876292c7133427688ab113642a448381ab009624d4119849d13f2258c7004c0d9ef628e65d8849d0736262e2fc898a8ecb07443c2956309561d8a03bc4c3007a536403b473b8ca6339a03bc04b126a13346b38d6b1ad20c0c33484ed115a22ac75890a91ada4ee436880770cbf3cec6b2465b8126056c964835902aa012c49a83170cb63d3c7b5465b9ace00cca63435982aa197c1ac804b126a133423f884b158e47843b285e122050d660dc90a30a6a012c49a84cd08fe0d622f0d0a9113642b42be831f0baa1824248865a86b313b4a3588ad11560c7c912884b158e226c94886530afa159430488e3117e29aca404155856e024c0aa835905c6056c2f0873b1c8e20d60f6967c8e770b8c049815b09861334a0088b3230e0adc5ef82fd2d7239322f0c4cd280222bc8af82b7106a462c6a343c7858256921acc155056e0d6477183c7121a22cc8c388ad10ca456c06e861d056e4b2487d85e10d2e180c36f89bd05820b944b745e185fa23d451c43c78bc20adc39d84c3056e2434457915f09fa034cb4683c71e4e22846aa45e1856e30346a38e4711421782606c2b7181a243227ed0c11a590d660aa82b708fe0d6401a92c909fa3bac6388c0f1d7e3ba47238e71093a465477644fda5920adc23f8c7d19023b2c27e8e429903037429a8e710986241c0d58d532d1a32047924d539ca2320624e8fcc98fb0adc7298f2309fb130c27e4359856e3b8c0aa8359078f0adc23f94d91a8634b42618e7101a65a346ab4359856e0d64a6c8d5486b305541ac806d056e0f1ca2b8c0d915e457c8608d2d007a183e06992c6878f0adc26683c71db213b21e3c4c91aa6355c606803d0bee19744cd848f0e4e183a1acc2b71d8a0f1ca2b88af22be0adc1ac80451a990f1e15b84cd14720f1c27688af22be30340228358981b354c3658d569473394c79388b9898628e21e3c2b71e1e14d415b84cd08fe169c27888ad115e4894563915f0c9e0d640228d530bee0f1a1acc2b7243e35320aac2b7012613340aa82e302b65004b2a88b30d623afa0aac15506b200d406e88b921f60bf463e8a638f0a298a45cc3590096512c30e890d28a6125c455831d0bfe42a43a393b901ba00d415b88b925925b3479348b9a58e453c7664359856e22e41ac873ba7fe351a1acc90d115e457c02584970bfe51ac18e88ad130619bca25861d099a11fc1ac8203158e1cec327967329b2355a45cc2b7117253246a348b98096512c30e82b7099a11fc48693f528a6125c45688ab115e146c18e85ff2152457c9dc81f506b22b1c966864f0e7622e4b398f2691730c5c45c82f7003a3af499a826328111ceea648d5086b332346a1415580960adc23f835919023ad426684ed19020adc456922522b6) (ReplayFast.packedGroup 6 0x167e9c38d42836f167c14481b7009a186c39883190cbe228460e8e648e634e14731465f8c3a159a30dc28900e2131c0498f2b02b5167e2cf82e3036e011402e804d056e024c117861d0c36197c015933b02ba205440b8865278e0b1c2f1870b8736598437fc013052d197e4508ece8c37167c049822f0c3a0b8c0db805d00da013403882b70c363b346268033058e280432f8f788c37167c049822f0c3a159c144459f85123d4c03841b780da013427e8071036e0a242cf861b0ed60364731461b9ad234bc38593731ad5167e144859f12ae01c22cfc07109fa01340db8093045e1874025828905c601b46b48b830ace35ac8ed889f278e17ec2f988af19b257045048d6c8acf0c64367927f0a77177c622428989fa013479c41b79bda07946ad93311ad1013602681b7012308cc5d9404d809a0a240db859f00e2131c9c38233012608bc48688ad10ca456c15b847f270a0c4c4dc80f3035a00cc18685e921324ddc53884ab1a7e003c37f404d89fa06dc2cf8b7d109e0a24119809100e2024c266822f121a22b445988ab22b623fc44d85670c361cc4328944b1b22135c3018493009e013429d869f087a0ca4969886e8e633a1c49190008c3736142f3c651061a42622b3c4c70cd251846bf946d1d010a262b381b780e2131c17181e5296e01c417184fd036e5a0473e41b78fe201c4171859f09fa0a240db81e50b420bf42638feb1a461de49d08ff0836f13f42cf82e30fe206dc14480710cde133430d8fea851303cc39841b780e20b8c0f285a105fa012c3f88ded09fa167c263847f036e3614328945726b622b46bf915b0fd106de0798ded0cd2573c0db87eb1afd0a1600b82850512179a3f8c07105c6079426394b716f9186e0f284c70c351fa6b638d228c3749342708de71522348a2cfc071098e167c9c3807115061fa430d88e7134a167c30e8ba113fe1fc24d2c1ad01e6580c9c887eb105e42a46dd889f115649942b295c11b8a146c95f8dc691cf186c2cf87e9150613f403884c7056e239c4d28d5491cf0adc6de9603140a20ba30dc59f0fd218745418071056e1dac18c88e7278e30742fd83a713522e0430d861d22d62c1469f4b8180e21fa42cf83190b421dac30e84c726122dd24d4c1ad01e60c643b5960327221fac41790a9113e22ac93295c11b5a25b4add8dbe91cf167c18c876b0fd22a0c0368071056e30744738d2d1142462c72a915f2b7622bcae08e5691cf0c643b5861d098e0adcb01882f2152457c44f88ab24ca570447386db0f2256ec24f8691185a504c4fc48e7a31635622cfc4fd1fde1fa430e8a8309fa01c40d88b7d11ce37ec07996030fd620bc44f857d1352167a473cb7d09fa01c454187e90c3a01b415b93c70bf60e9c5c08f6f11ce2e7c30dc0450c352e7e30e916b1b0a2c161cd8603093e2c12473c96d11ce2e1c4148c8297032c0c0384b7d89fa302a3f4ca8304661fa2541c2e300e23d4c27e8fef2d023d4c6f696a6906f133427688b3230e20361818bde8fd3024c0ad44fd89fa36e232fc49f2c5113f6a6c80712d0213343f484ed1156226c8548ded09fa34bc0258935277215946b581f50a363acc32f44fd898e37b40f296810b420bf401e84cd09da22bc8af88b3230e22b4432881722b60adc40684fd006603cc47a81b7073634ec08b8c5d0a060e9c4bd89f90c7628ba406c091099a13b4455889b215222cc8c388ad10ca205c8ad88b508fe012ca358935277215f42b292cd063e0c840fa82010a3620dc07988f504ff1cd40198805101a09fc30488e511120e5c15e800706c2178c1e9848f0a06045241bcd571d6635423f4c8371ed21fa40384839893e2a9a41bc071007a01b426382b70fd23c4c07981b702aa06dc07996811bda34f45d2803307361fac6dd924d0a0645a408b88371b891fa6b408ded069e5a9a398c1b70fd51be65498f268daf0bf45ef407180e23d8c36b8731056e20d439882e30ace01c475346d78e620b8c03882b70fd2243445588af2152457c3d786f90dae580c41c47af8f5e35f253cc8ab2b811fa6049873102b60b8c03887e892c713948e647e9921a22cc8c3834f0c3a5ac49f547318fd2130c0388731270e3fa2398ca7912c61fa406e8071056e133427688ad1166456c432918721f60bf4261839b11ea1cc48354a7992c61fa42618071056e13347638a79270e3b9253cc907183e308c61080dd21f60bf40d584c309da22b445988ab22b621948c388f51e362ec424e81710bc617e42f889f91c9e44ac4998f1f1ae63c624b1c7e900e2037487d831720d91fa693187e88d6b2a7435a47e980e23b6a1acc3a714f10b4e01e83170cc64a7c26185f7091e3e54349818325a9055615f90c105fe0d62038c2b7012601c40aa896305c6056c3f486f915062e7c26694011156226c85488ad10ca0d3c15b82d30cb62df45c08d2f24ca15f46b5860524fe3b4413d82c5072e00cc2f48296973f3b3432d8d6895070adc0388963099a0b8ca0088ad244a024c0ad861d0b6a1fa463b4a6387de5aca4dcd3ff1a591be606a86f892c7498c03846ff866a19a4925415580e20adc04984cd0ed60c640aa92b5183a0b8c0ad94011156226c37f865b05a51bfe95a82e306323074337806d0ed613246978b8300965a149328d211ad62adc95342d39a8608d4721415580e20c643b584c9056e)) (q (ReplayFast.packedGroup 6 0x29c032811301520b8c0aa861d2d62462c450881b230e41b49f58f3282ab0adc3a387ae82270adc7278e7f00660b04261803d27fe34dc09b82e301c30bfc1cd93eb038621dc4328cd72571029e026809302b60384026809302b602a40388065014e04dc69b40a780ca0134049815b015201c4a6c8e7e80e3019402684cd00e2029c089834f01c20b8ca0088af22be462c0aa876b180d0556266804d01c20b8ca0088af22be462c4568817244a187401e84c3030a0adc5d08a7b12920c640d580d51f2e00cc1cd81551a7e512c301800d022e140c4bd85fb22d60e9c58886db06ee35042308afc82ab4d145ba8b651a7103860eb80e12211044e05380710986019402684cd02264ccc1719401115a22cc45a881710ca461c41e8155105639f402684cd09864ccc339415589864ccc17185b50c3a00f415b815501a20144b3d81ab28da067436f861929d209348034155807a130c74289131ca5044e053806d00e2187401e84c300ca013415b84cd02be0b8c2da9401115a22cc457881710ca461c8af918b038a08d47e08d4703960e6c01981131b0a0554301800f001a045c281897b0bc645ac2fd8a71074e2c4458586e30d021fdc589841b15f9044e5c3934521a635fc2a6854f022621ca11ac03d098635544898d82838b00f42618d31122634b20afc0a700e2019402682b70152075c2d083171d0a34f411e8e5282274e6c93840a78c1e01c602680650126056c03881d7015200f47c14071809a075c88480e1026e02a40388da10c3634fa038c04d03ae168417e8137015200f426182b7099a01c469684ed115a48947588d4123e634e42d3852f0f0a07442ac4071809a075c88480e101523682032c0a7012601c40ad82e300960adc261803d02be071411a82cd0ed629ec0d582d500ca512c6db40658066012cb1f815d058e20541cd881710ca019408980130a0659e414b42d59e3e22846b142cd80e20b8c049815b02be0714025944b0ba63fea11ac2b7211a3c745399399059a3fe20e2c15f007a130c053809300e2056c171804b009a0adc0e282d5046a4d143b5831914f64a9c78c8db10356178c019839b092358fc0ae82c7102a019443286fe846b0134053815f038a130c11a42d58986024c0ad82e3046a4d142e98ff4846b4ce484241c580e22b54171415f814e024c038815b05c6012c02682b7099a2a24a009685289607d4455889b0afa159439a8605046a07141a782d502be3c9c3b58d5685ab0d3c171809302b607d428d82350096512c15b82d502bf22ac85490ad03fa057c45e8a6a85ab130c16a876b268a354216ac85f1e410716171809302b622cc8c3804b289607147e08ff0838b024c0ad88b30a36461c261895d05aa4d147f5415f9156023c025847f00660e240e290a90b6a15740af8ed085ab217c7ff40a7814e024c038815b0096125c30293f5121a22b4432881705c6260c0fd81fd28d622aca259685056e130c16a8491069e197c9c38d4e89233f1c48642d58986024c038815b121a22cc8c3804b092e187417182d509222034ad94491812601c40ad804b092e181448688b3230e22b4432881722b60b8c4c181fb03fa4fd4a3588ab28965a1402682b709220c0c32f8ee48923426432790c511ea3fd216ac90d115a456c9128c1305c506de41b8eec814f024c5cb807180e2013402581d701c20c4ca3280a7096a007466e4071809a01c40db93ff05aa04dc3078d7c85ab06dc3a38070836f12440db87651fd208cc025808f08fe00b457594571156511c1c482d48ecb12440db8fe90d2e0134119808f228e568c2788ff323e63faa398c3fb02d11246a6c81b780e201340eb81b7026e16846be82fd0922361430dce5f28ad124615b8d47009a133434b861b09d622b445590a9113642b49dc857d08760a84195886f09221e140e888fb16c5186e2d985a71fe647cc6bf41b7809a04dc0388da5009a075c2d082fd026e39bc26684ed115a456c02589350ec901c603894c9036d0556a258d8480e301c402681d7036e055499b8fee82ab08cc026818502aa012c0478935211a43048a3881309e2167e854889b1c0106de038804d03ae00f409b81b700964cdc27ec9351b8901c603894c900e2013415b84c3007a04dc0aa8db51b062a1c6aa4289915a08be40b886510c1055602681d7266d01c634b804d03ae08cc03884c3007a168417e9339266a05547ff8ff91916321c1174155a0da00f426182b70512074401590c1057e0e6c0aa8815002658da144c08f1c8a3c82117c6b909e101c602681d7007a04dc03881b7a66a360a038c04d026e00f4261869703ae023c15b84cd08fe4ce499a8dbb1b6a35540e885a709e214bc45688ab110a48945b085e0809b0a240db804d09fa01c4263822f0b3e3cac5d9459f80e213f402681b7051208bc2639387270a34ba117c4c701263964b4082e3045e024448685e91ab622b4b5c8a2b22b60bf49bb8f4285130a249ff861a85130a2402581b7009a13f403882b70126167c7a982e3045e5a14486944b130622b4455946b27ea125c767843b03f6205c43286050cbd167e144804b036e013427e8071098e0adc049869728c60b8c1179685121a260c45688ab28d64fd424b843b03f6205c43286050b3e197e39b90a90096023c23f80330bd20e241958ed110de057c1cb82c511760a5c00981230229) (q (ReplayFast.packedGroup 6 0x5ac0ab817302923c3c0e783510a0616ec088839701e244ea1a8c49d1a361094564916c82d70c6c8a889eb03a61e141f7867b085610a4147816a85ab14d40bc80f307de58e2166c54f0e6109fe13f80e0856f0fbc13d921884ff169c0188301172909ce1fd942c849b13340188b8881c301340708e08847b013470440e1809a38c403b804d01c238d402693271c6d08d602590a9113602e473a93b8838b16cc27788ad175230dc2f189a0834b0c6c56f40e18cde012c0478697009a1334276946b115a22ac18e831f06422194854889b277215f42b285ff0e6a05040708bdb0cd259cc71f8eb90a3a194c32a860911ba044c47241238966151c8b68bb081c301dc18184cd09da22ac85493b9113615940a0857d115a012ca35831f02b608cc34b804d08fe12740d28e01158e194c07086090da2238c45f8123186e38ea0d2c4cd09da22ac85493b9113615940a0857d0e6a22b4432804b28d60c8418f808f0d2e013475c851d0ca6195430488dd11ca2f24089c303074622241cc85ed057a001a070c66f009a0c6c56b407780ee35ec07095e31bd10386089807781c201dc0d5891480ef03840148077009a02c40738697099a08d40d28ff91fee3d3c17e81c4846b00a426694c105c608d427585a52a12425211ad4c11f3d069601484cd211e2434a9888ab06a22922070c0770d2e0134266815b046603847088e0b176e2eec35c84eb09e216cc4678e0c81c301dc0268e310d2e056c119804b011e133423f8c8d005a0afc8a38815102609c427890a91136167c05c8bad27460804563831f0baa178430486e92b1e238a03bc077034a06ac48a80e0838b472c4ac9167104233241714077809a02c40738077034b01346938d7b00961334a2f8031103e2e2485480b9063a36a46d2866915c6169c6d78b091b4d055644d804b08fe16042c28207071e1cec24d4113809a349a03bcc53099a0b8c0708029061e01dca2f40e1809a53647044091861254c203bd16710423322032d6bf271501360328077007a131c9c6804c80ef01940268155022601dc032804d03be151415b809301c25a0417180910cde37f463d85110c3a05ec24f83a7278e06940e18b9f02ba274a0d2ceed1142351a048c06501c25a040d2811300ee024c1b180911b06401c01587f281230194089809301c25a041b1861d278e178c171804d03be168417e807701222434b2e8d84834b0b8c03b82b70122351a0aad67f01c3038403b8e7c822701dc070804d00ca044cb3f8e7c8227013403b80e1034a02a473e407780ca0554b40804d2cfe077c2d0807701260d8c0898077012601940aa968106c61874026967f03890556032804d03be00f499a807701c205540328ded01260d8c7568065121a01340ef85a105fa39b20aac07702aa18740e2c6df05c2127c1608aa682ab0384032804d03be442407580771d5a019402681df0b420bf401e94f70a8a131c26684ed29b222b45bc8d3f1a76456c3288c5d2af246343bc850b1a4621147de407780ca01dc6f682e3009a59fc07084c7095a05549a28ea9036f16bc2e884f282ab038403b80651bda12b4171804d2cfe077c2d082fd098e4ce475485af09e639b4756407780ca01340ef91090a8a131c03b8154834b01940268545098e077c88481558abe03aa03bc04d015201dc070c0e1009a01940ef9336822718749e3849f0d060b0449b40e181c2044c7f740e180ca03846f6809302b6012c24b8605121a22b4432881722b64fd445582e3130607eca29843b2d0a512c02681df006a2a3c17e84c7056e044c32f8eed1dce2e6484c411380ca038402681df1bda024c0ad890d1166461c17180350dae2a3a070c11301c23fbc30e8065093e27e428882e1056e0b0478983a71811044e070861d05c2012c0588065009a077c2a28983121a07d445684970346456c2ff801b151e4ebc17e80eb0c3a077c2a284c7278e178c24f867b13f21de42bc85c50e421b945a640e180ca01340ef80b1221203ac2d082b701c2044c0aa8fef009613f4032804d03be131c01581a52c7a1704691924d042603bc0a6859d0a063ca41398157267a205440b839b0229069601580b100ca01340ef8545098e133427384bd05de551c0fa818f857e09c20aacd550df23baa089c0e1056e3c4c7f78dab00ca01340ef85a105fa00f4a7b8545098e1334015907b19fe31740c382bf070e09c42f181f5091e069428591a081c305540708065009a077c2a280b1221203ac2d082fd098e044c7f89457115a456cabc96050ef24c6c7f9411380ca01340ef85a105fa00f4025808f0a8a131c266847f126a044a070c2b701c1055615b80e102aa1a5c6bd8c7318de1f820afc5790a164c920aac04d00ca15140ef85a10d2e0bf401e804b011e131c266847f022751ac2768321063e22b445988ab116a205c43291872152226c05b857d0aca07d40a081a301de09fa070cee3099a13b4457915f21823532053c1d1031d01c629785a7240613c2032c0e127120384053807100ca4e144e740e1809a019403880a7022603840aa882b01a200f4054861d28da067484586df09950556261804d00ca01c4053811301c25ae417e80a905c60adc48685e9115a51b48ad886526ee06dc38a8ffa81c300f4261804d00ca01c4053811301520b8c30e82b72d6205546be8d4f006603820aac04d00e2) (ReplayFast.packedGroup 6 0x38d417d8077069e0d0c0ad8075009a11fc6e88e311a4e2f3c04782d90072038c22b808b23da5a24b438e391bc2194489b8e330436029c4c481f085f70d0c0268e3500ee0d3c1a1815b00ea01346938bcf097e0b6401c80e323da2e2cb4384890bf217c4285870f07f219b419882fa891753bc3614459aade11b2063c0db07ca595c19980210196031ca8182112645115e369834f00ea0b6401c961f14bd109698e8dd08793375446d4077809a01dc7048343899a00c44c2407791be01da0b5c05101ae10920aac7852d26468a070c7850a0e468a03bc16b02b601dc02683a501c2055416bc05d07910556070804d06860134693804519a20554549851b1ba2444471b8e330bee198c2d6910b1c75038625f804d0606038401c8e3517962f3c24e8bb10bc6457416b8dd0884b57340be416b809a05ac71a4343a9b234a20b5c34302d50f263758e36874b013471c4343a9b2056c0268bcb179e349c01c849d05af035c0be824d8686085c907416b809a38d403b816b00ee013471c8dd108ae38da0b5c04d01c238c424e8303009a133423f81c51c7237445e4865122de023c619882d2152154cb29407782d60e9403b8fed05ae09341e48fee85af00c42668fe905ae35ec98e82e32b0e10860e487e685af00c4266942905c60f247f78f4f05fa025c8b3881f0b4e16cc44d8feb05ae3fca1e4c4cd137d0f0e01c849d063d01de1d280771cf90e9646f816a87470c04b32439980721274ab7831e864314e40bc8a5d239d0c7e25f84e50912122c28885f1168d0b5e6148bac82d701dc026816b1c110936337806d07ad05ae0ad8169263a03820b4c04d1ba1055626690c125364e8a078c81f114e43ca03bc07701e205540b48fed097e05ac16b907282d74cb440f90a9277207d4266804b01720c744118cab104e2244435830125a212fcac492cd1b5241ec1718f67007219742a281d9240a32246b78f1107de03bc0e6839b246a19e20b4c24d1fd90556078804d1c6903c603b80f102d612fc9938039093a46d45d8848902aa142c0b484bf05ae41d20b4c06d1fde33fc789932d060245b4994881f07323da20aac49d097e00e4244850b176246d40aa816905ae3faa0b4c49d097e00e4244850b176205a417180c105ae4cb4018881f269242a467c8f65059a45b20b4c4cd061212fc5d885f10bc6127401c8489236a4c9c025804d265a00c4413881f171245c485490a50b4a19d433d80b9277212ac3278779063a07d418f853f09c205a411a95af0b3602d43db8904863f142c2f885f91e1e33d467c916d19b22f8416681ab1eca46cc8ee415582aa31c463a8ee322da517c1879329103e0e6479c41558bc6012c0478697099a11fc184932d0062209c40f8b89230e21ac854889b071202e49dc831f0642161424d8735079205521ccd0a9059905ae0788077264e05ac13fc04d1c6d05ae0b584bf05ae0134719416b897e2ec42fc85e3236a4c9c02684cd1c120c0c0b58d750da238ea0b5cde106363f2a0b4c4e1009642a444d80b927720c740fa86c324823aca078c07701e205a413f8031073205ac6bd439985fa3d3c7f7416b82d6472a13fc0770062517c1878d7b02d7207c85493b903ea226c26689592746459c171851b0b0a3acc7f5416981e201dc0b4806d097e4b44996881f215236ac32e86cb13361e2c3c981870c5a369c9dc81f5009656249668b9305c6358438781031add05a6184947c81e3013470480e1809a5364693407781e241ac07880e100ee3fa4993906d009a4c9c1e1849d0096023c266847f04fe4cb40188827103e2e2444890a9113616946778cf320d202e49dc8669030e138418e81f5046a0e8c3dc87b720e2048c2dc859b05c6146c0a6849b0bfe1b0c0b48f632b8e09ec0108281100a429c07991a91e1a18f4a168d1a82d34ee40fa910f23c605a4786842103560fbc0b5427f899a012c34b8cf119da4cb40188827103e2e248c390a901724ee418f832102aa0af422c836081e303c47f680f101c201dc13f93271fde31c402584cd28be207c41090a9113622b405c93b9063a07d463a8feb07320e8e27086d10f62199c36081230bfe48fc2d14399a8863fca1c3c1f524a509fe07880e104fe01da1b1c1d3246109fe2d393271fde00c41878b9481e3038413f80f1099a012c996881f215202e418e8201049a41ec839907f05ab19741d2424d899a0246018809081e309fc0708077264e03c4126831d2585093610090750c92420a100c3010062044e2d98b9481e303c418e90ad258220b2078c4cd061253ac171849d038a03c412685a51e624cb440f90a9277207d402580b906420c7c44d8827112221ac01884e11a12342c6838309093a023c34b847f0cd24ab40c382350f6e048c2cd851b029a126c1b18f6d0a6a080416a88851e2e194c32a942d0c12346c46e88e522da13d40894363a77207d488791e302d23c5c0d583ef0f0a05ae1cd842a81e31334184804b049a4cb4413881f104620948b8886b112242a465590df01720c7c19080f0822349bc66a40f1a152012c047847f00620e242d286d1099a53ac171804d0cd24ab466a8cf901e206f429a82d51e1e05cc088850329010446368849d00724c9c68d84890bc612c433d86c50d861de43d991ef0c661ab423894a081e31b443348cd519ee33e495693b900624c9c02e8f65059a)))) (q (q (ReplayFast.packedGroup 6 0xcac0b482c50cba0454005804b068601344869453092e22cc18e85ff1c66382446a8f8b09c238ec36485b306510cae0b482c50016012c030861d2d0a0b8c0c580610016045427888ab113615f42ff90a9215a0c742b293b90b1e07d402592cd116623541c08865102e5a1417185a702d20b1432e803909820d0c0268e091be20b04a4688611c76378436692f2858b0184162800a86531e84a46400b822a05a41a18061009a13340058329098219bc0368bcf1ba238cc8699321268a2adc29682e31be218bc2da81b312810ca61d484f11156229c45991870a5e169c2bf84c10aa219bc0368bcf1ba2382402882c121e61b3471d85c71316139498f80d7075a25a448183eb07c621ea005c34300c201340058dd11c7238cc06c94572642382445986b105c5002e08a816906860184026847f0b4e14bc27888ad116622ac9128865230e202c44d8bc9179a374471c944b0926002c331851d09b60fa4a258001001e180c26082c12b4a18a42f185e50bd618bc4088503121e15543bc83290faa3704349432994ce0bfc1484115868601346938115009605a4194832b0d9e0cc417196850cba0d0c0268e331f16138471d8c2514f10cc6195833100c10cae0258343009a0cac1719685071e38c2195c04d068638247188343009a0cac1c7c96d1c650cae03082c100960d0c026832b09e622cc455918721524b346f8854503b254b417f92b11c750cae26285a50b5a38ec3668791114a01ac2b985fb2226120c1d38b071bc10ca60308115058b012c1a1804d289638e211ec5e3141d04561a1804d0752045411e8343009a109208ac115047b0b8c1a18061009a243445991871f82382208ac343009a38e46e893211c66018448688b3101601341a188ad1c120b04ad288ab1136124c39b944b001a002c000860311fe205c30e84cd08fe136c28e811501ae1f142d687a30dc61a944e389b1063a0fb490741158bd617942f18bc91c62382440886ab23aa0b0448785031bc218a45338749022905a60b480610bd20e3c48688ad1156226c459880b10ca0d0c0268747047a0ca41e893f50afa1cdc302832b16e61abc162862b079e0c34003432b80c20e3c11e83d106560b8c1d2890d1156226c2be860527ea1cdc025946b063a17a44568747065222cc4058865068601340718bc90d5e0b1431583cf0e8a001c71d82fd0daa58ea195c04b28d61d1c2f4890d115a0ca4455889b0afa18144c1843b065621bc45d913527ea050439b808f215222cc4058865244a133423f85b52b123e2429086ed0a621abc4438555058a1dfc338862b14ce001a1d2c061071e17a43a3832906860e921e8c343009a349c1d4c0d91ba10ca648688ab113622cc47f88ad22b6133430192650ca2512c1e895f508b6135c34f804f0ef610f43d48927065108f60308747068608f21c7c343009a38dc1d4834300c201341fc8e391c6201842f4890d1156226c459880b069e0d0c026847f1a4e2f245e680d90cd23744ae7945327ea260c2be8e330a3a08242c586010c0a0e3c19586af0caa21c416288a30e8618aa1fcc90d115a456c2f343d1921a22ac44d88b311fe133430186512896124c34f858928b90ea61a18061009a38dc3a38e088713131432e86cf066a0c5497a94cb16ea56ec39285df050608b21c0c4cd105a227445696b68673130486242f191620bc4a2d43318c3a062a17dc4c10f221714a9c8dd7282a1a4216bd11122921b9a161c4710eb10a162fd85f30a29062e071818a845b0cd4b598ddb2d69029e06d80a6843722acad1418b8d9e0cd418a8ce92d660dfc2ef846708e6438c36084e10ee61efa0adc5df0d8502ce229863680c3018410d40a7a35a46dca3b834909ca0844010890880ef08b4195406180c20a140c5406180ee4b2c0c5834302b608cc030804d1c6e12547184061831602cc053834302b653cc2bf802d008a4fec030806305860ae40478045009a133423f8e3717922f346f0945728d655440ac88ab064e226c1d493a309f2563a146c53f01b64f84a8784e30e024bf419c964c831702cc1a1815b00ee0134aff8dd08167062c0598285814e0d0c03b834f009a2f245e687e084ff171425f81d90a8a50ec2bc850b0f1209e60c3870e831701dc96580b3011e029c01680450686056c119804d099a11fc13c8e4117a62f5caa8945728d6448445688ab064e0c9416190a911364ee49d1814107521aa4105818b050909e605980a7011e133423f9447121a22ac854889b215a4ee49d186990b0a162c8fc40b381664b2c03b40b3868601340598e3682d30d0c13f413d8b8e26c2059c0b300ee0d0c0ad813d069e01d40268bcf08da38e209ec34302d102ce053802d008a0d0c0ad823300ee0d3c02684cd08fe515ca2390fd116622ac45782b511fe226c8af93a300c204f405982790f8a1b742398dd101b624bc1c0899d07120c741e884331f5509e6a2b88ad22b600b487e804d1c7638c414695f8816701dc1a1815b014e0bec022802d28ae22bc8af806102ae43f4456915b276a01346e882d701b611cc13c85c5131a078c05983a685f71b7416bd457115622cc47f8651009a11fc6e88e331c7644ccab9831d151637c210dc04d068638d2063c315018d029e1a1804d1c6a01dc1a180a7009a0b5c69540a780ee0d0c02689c1068601340538e35093a349a053c343009a) (q (ReplayFast.packedGroup 6 0x11cc7148f5b20aa0c6495a820316961252239c4d9001611cc95a8def1a4a5b2c713447388e6136400584971ae25b2c79644978d9e012c005934b105e457c44f918b0afa34942ff8319188911ce26c800b1b363d644b98fa487ef1304a6685f3007e19742708153055e1edca1683ed893e2f4208dc0b10016046c71492b511d5046e26093450d9e1974005811b256a34948c583871025046e05888eb1bf2349408d8e2687530adc19884c1299a056c03a805b09b2002c6368d79069a00b46138271156e204c0fa8fe3215253841018f851e6e4e74929433180160cc41d442b780b6012c047800b08fe0fb426b847309d600bca3c881f104642a485290ad063a0fdc15b8f5a87ef0fb4005805b02b6093c26b847309d651e440f84c1095a138424b83f6895b42a4856831d0d9e197425644eb9e0a352c76184db858e5772239c4d702b6016c1f6824f0d9e130432e800b268a0fdc26d81cf28f2207c41290a921be42b418e849720aa0c2c918847320c1125ea3c881f215242b418e882521be208c8af81cf0d9e197400584eb23160c2c9188da308e711cc18a9621092d13ae005918b1b35136e0058f05079e352a1fbc04b09b2002c1fb94791046457c26d918b1f4e316c82a44db9b36316c6b844d782b6093c0c5815b00b60fb412786cf0096023c23f84d7108e00c404a881f104642a485290ad063a136c22d8031056e3cb222dd0a90cba116c2708c2489b7002c769919f1d85135e02d83ed0982012c26c800b268a0fdc26b8c5b1f41135e26093450923002c82043f794aa3b4c78180311a050ade07991e1056e20221f6c15b00ea130402d804b00160fb47f28cd31e0a38a43b58319256a36749538fa702ba2adc9cf905487db056c03a805b00160ea41fb83ed256a388a1f6c4c100961364005849109ae0c641f692a689af377c6fc94bd1bdd0fb600583ed1da6316479690a3156e3e921f6c04b09b2002c1f68033297a357c61c815d156e58b47ac43ed816230646ef84db007a0fb2248c6cf0982012c005934509ae00f418c8a7b254e06ac2f18491001635c4769802b23160b1c1cd881510ca14f414b44918096136400584db073612446cd852f0b5607fc9a5882f1062227c469857d0b2217fc3d083350d811246019849089b7352c781811b805a046a26bcddf1a4a37e4b518e26870f42a461293b9096e0e1a265cf5b04724152256c6c30bbe4c3a24aca631bfd116e025800b2696580c7ac43f780160cc63b58e2280b7056c005807500b63f941988e9e80b719bc02d83f708b6002c1e78d3288b70ea40ad807506630c5419843818d9e139419e93cf0cba054c26090d32a6a2adc1c08329241243c452083c1075e59d48a943f78752002c06c8e98879f0c2c38343438982197494f868f0d261b341a143a982b6093e0058fe082b7002c81f800b2086056c1e7803d062e4cd4963824f03c2002c17f82c11f4202c41a780eb001606ac22e83a91f1641046618ca687530d3c1fb915500fa29f2127c3cf062e056c1a7800b0752127c12743a98cba00f418b929f258e130400580dd08b64d141d384250b920bfc1cd83a91581116e32e831700961364005847f084a317c7aa442580163bfa1e7c15b01620d3c0058425093e0f3a212c15b0656002c212845b05824cb4413881f230e4ac4824865d215242b418e86cd05aa4ee40fa804b0016309425b8494892f0bd4347827b26fd1256820934b259a3e849298f5488e34caca168a0e88b7109401c832b0982002c0e98099104e208c4358cab0582218477f442586020caa127c2e1069a093a1fbc34f22aa0e9417f8ace879f039c1fb415b8016410c0058e99079e19bc02d843300161094272865d05fa0d1c0ad94ca879f002c821800b1d3219bc02d83cf086713040cf4425971e365a1fcc5b71f410f3e005834f069a1304366830107f21a0ca6683cf1b323c04829839b27924ac21e7c00b171e368c1e78d4a87f3130486984e50cba3e341a3962500424a3a1fbc2e1069a259a1e8c3d1104d0fb6a578ab687d303ec01243cf85820744958845f247239aa02dc05b071f002c74c4381a73a12f202dc05b07020e3c1e793851c6d0f468c39544879f002c715905d1fce5b3c7d4946d1b3e0b2c22e91d323150e3e1c0838f00164e14715438f8702002c7158f0720ba413c7f3803d098651b46cf82cb005610d41178814869b0e3c1a68d9c8753330c7d043a59f3a565c7c24381952a0caa1a6c38f058235e21a1c7690f310cae0058e2280b7002c1c0832b06863a8417e800b0cba1b3c01f805b09824a7c9538b750be637441a685a10ed6376c74f8e9b1a6639a447581ab1d3a462c72e852f102a07e44258a6303210d0e17e800b06850e3e15f82c71fc90e0617e800b06560d0c750800b09824a9c2f18dd1069a1dac7348e9f1c9634cc0ae802b23160b1c40a881710ca1c2a1a1c05b183a38ac198d535029e1cf4933432b80160cac005833105fe3f9a198c2ff152a3822195c2ff1cf50ca61dd90f122790bde25d8234858b0c241ce421ba86e1b120d1c51319b24fb4a3a4169893e03b44d341158a6a5682030c66114d1002e03093ff001503e624f8966809b0c5433192e705ee008c14083f70346332c07c81f280170d0c0268d27022a05a41a1804d00160b1432e832b06521b3c7198f8b09c238ec612821a8653) (ReplayFast.packedGroup 6 0xc426785a7288a459c17182fd029d0ce6a9a861d2615080601383391c2a080480b44d7991a3a2a100c02700e636241f48e8b265a207c85484d3040246ac18e84338866406216ad02d05aa40da19cc073004e0ce46c58e8d09ae3f5a19cc073004e385426d833909d63f5474584f52c32584227ad2cb1e9913ae6bb92cb1b1d136e23c802729923a2a23cc0271b110ce6013865d08f2136c19c8fd889b7009c26d84c1268a4b2c81644db89824d146c694c91d1d11e60138031099e136c6bb8e791fae010c2d384791fb63d3c17e916689b7009c2658d8b1d1a135ea6492cb2049132e2d384cf00620c2c8b344ad808611e693090d688670b548104073886601ca1f4d51526590e0e42d8859109642a4a4742d98a222d1a158c03707d101ce20180271d1601cc15884c90cde01b41c186cb062e3e545c285f50bde18b43bc803505c61dac0138fd5266a06ac18b84792b7640641ea82d888f351cc80c82d983fe0bfc22e8d4910b6216444690a9085206e46e542b1804e3a2c0398383045a0ac401882e3004e0c2c04b88251042217445682d912da530c80b42d9838e40647ea81ff0b5e3522158c3152d660b64365833506f61104973801d00420b8c013819f07f60ac432c84cb09c24efc87183d508f21bf4256808711e218c494e868c85630c54b5982d90d960cd41bd844125ce0074010865d098a22a49c182b10dfa1b04318808689970c2ca398d12895b30ac0f9830b143511b62dc85af20650e0e20180271d160e0c013901a870701cc2368027095a132401a831701564cd47ea831709920bfc1718027070625b4add847b07aa3e742e68ad087070b8c337806d004e0e0c9a284cb079611ec1ea8f9d0b9e2b42265cca12caa30d21c1c5c928e62b7c36683831f3a2b42256c07305c611b401384ad06160bfc70244ad9faa0b045d78e1488db01cc337806d004e1b3c3b58389066a0c54b598be925ce00742ef828321c61b04270950311c21dcc89687790f1a1f949cd846d06f601f435e850f1c2a30ac80b901900621ef224bc3af08e912567eb96551e6901ce964807283730c740dc4473863a07d46e5446d8d9e0cd418a837e88d325b480c40ad87360734056445b8b5a4062039c0730807009c8044073804e01cc70a8fd523f60e8a1fbc1bd1e6908b60138e1480e701cc0718039264e08b21ebc4cf09a63a3a116c6cf0982197419a831519d24a7c5ba837f0bbe0a0c11687e50d810cee19d87b308d22aca1e5c65d09c20f2c25e43b982e6475428981e31d4a14a409743ab89820e9c39785fb0c5d0e461cd8cb11c7a2754411438b80660e6c38a911f022d0d9629a8e5c865753cc1424275898a151486940ad99ae045a02dc4c9062e016c0eb80ac80b713241b24027804e0d3c03a82750712016a13ad2cb004d093e2d8953e847313940a9846c833f1b3c19a8315188a5acc599920704ea588cb68920906f5056e0df8dee804f009c11c819f2cce009c11c815b1736067a0adc02702b5063e365865d09c2054c2648ccf062e063a0cfc24f0655063e54e91432549009e2628027031e1514869838e831f009c127800b031e381c54a8e7a83030e441c583b9075606020c7c24f004e063c0cf800b152a3a620cfc4c5001619746e78d25178a00b41eb94611c52389c21a84d51026226c5d685ff09ca19741a386c90d861b341588c2f08a624aa0c7c027049e002c0c7865d098a51846f6882b062e39a472e82291d3a56ec0fc82ff0805063e0058dcf178a0f5c262819e804f002c7f0824f07ee116c0058e2303be002c18b93352306009c3cf81f51b2e13640c7445b88b60caa1fbc24f07ee2c0c19543f781621314127800b0cba0cac6f6946104520fdc1e7847287ef002c127832b0cba1314a3080b11bda08a47ac8fa505fe07dc1fb44918142256a239cded05fe0fda22dc0352d890fde01a83f72669100e1d2847b12b6299418b80e887ef0c5c01a92c72b7645541d28a64879f07fc6a242b7839a06ec761424f88b6002c74c82b702b6093c23983f7264e0c040058403001612440ec85452a5a410c77f904900620b040e683ce8923002c248840383c6100c65f82848923002c820800b1eaa4ca477f447380163e841fb845b049e002c74c804b0922575c9a5445b856e10ce993843287ef0adc4b6815a850b00e40b981e30a1a144c8ea852505090ade00582b71fc10f3e04d83a9a1ca4ac21c3ccbf27dd0ade005932d1046457c6cb82bf19c1075607d81d5262908e6005903f00163f840ad8425047251e4411915f001643046cb42398656493c02d418b88c616dc124415ba64e016e02d800b207d046e01781c1255e4d2a02dc15b0016016c0258075056e046c0c5838707521b3c1fb8031099600c4025800b08b608e41e78d5e88b7366c26d8f58875335e41a695dd1e6d0e1e1d4845b0d9e19741c3881f17a9116e260934500961364005803108b641548918fa688b700c4260934500961364005845b22460f3c6b8445b9b363e9416381c926d10ea626094cd00ea13640058c6d1af20d349ce802926d24df41384331a08208e47aa418b82b6016c08d824f0d9e0cc40c5800b00620ea440f845b1f410ea6a8994251e590cc6260934502b6016c08d824f0316012c26c800b092200c48918fa082370adc0ad807500b6012c26c800b06620ea4367811b07ee))) (q (ReplayFast.packedGroup 6 0x1f144d892f5122e1db4b12836b06ce150409c455d898253ea2acd2cb004e41f2179c2f3224e17ec346428b85162c3229dc7c50a7615722a0d1310a81114626f938e849f07fca70934f049d0dee3e2855916b6115489c845117222fac1bd45818ede1eec3b884bc8afb11ec7ce8b288af3002c80c4567aa4214e47ab421781ae085a2aec22715d1085e3e08451042e5b5a2accb5b2b162ca22aac315044d154e01390468a9f44e45ad436397aa43841b145439c0622b2175c26305d5150656f853d961a0a2c555441f96b629d42c78b50881b103450e8ac508122b2a206c53d083e103457b453d946e101c517445b8016116a29dcae50f9e2b4a250c13909421f643e88b6c894304e459c87cd166910460c684a114c10bae1758410881726544e2840b131914c63e087bb075a1bcc3aa45239362270c3e689c68a3b111ca334515896e2e8a286c4b72d29048e2a481228a0f55bc631436f86de43321fcc5b307f113a62bf8cc288af127422b44cd898a22a21ebc4bb0ee90ede62584e8866f0edc19b438d899a0f5a080c547020106660cc838c89fb023c5bd416787a6059a15dc713057513d61828bae89d7009cb3944e9aade31aa151c0550545043e047810e866f0f0419b425f84c6097c04441018202148a26dd3f105c5132e37a87030f310d4e1a988d9153d12b62b785ca88db0b8c7c84469837607347604411966e290c2088b1a80e701cc234846d2c8e3e9223cc3cf2c6639a2209cb5708262d62039c07320b63eb2236c5b10b523e8a234c5b924d616b47dd44339386271c3e389c488632d6c5ac87cb1651105e3ac87fa880b26744ca84051389104e3e38b5a881f26744e187cf138d100e4e289c30faa26721aaca4314220d5451243f788a6240a1e5c21f0c6d0e26597956916ba1f2c59541a781f64b840d3435993d62b145728add0e2e21fa1a1c45f16510ce619c8b0f16450ce619c841708162c6219ccaf5080a2bea175cc43162a0ffc592423985d6265c2028417130d075e0eb8e2503a2377a0ebc1d3039a3c020adc8fd02b638920a9c40f14422eac50b413996b62d5c3e78b28813f28d450d8401147d027604e809f15e62c042038b1c813b1154ace809e80e7546455f40278272493c0a98027027202744b6900d00e6361c016900f058e0ce47448a011f225084b53409d8826054c01380731b0e403c163900b0272197418b8a9503ae3d140df84331fa60b841fb82ff14063bbc4b0839b013a08da0ebc02702a63a2409c831700e6263c77781d10712054c0138139131e3bbc32e84c9218a40340398d87008601940eb8a131f2108de94f835882a701cc0138d89004e054c09c82390686054c09c82390cde01b411b80732d4d0d0e337806d046e25b4a10942306320b8cadd942f08da11e41a183cf281508e609c8153067201cc11c96a6868739244148e5a840311742d791c6833f00ac4b2418fa05a3d344148ef682a7080409c819f0992197427084bd0a8e063c09c866f00da067c0a984c90cba138425e8547153a00b4013803d0796100c4b28ca90685100e01e866f00da31a41a143cb8272009c19c84c9033e2a74337806d007a197427084bd0a8e2fc41a1d39b062e0d0a0a9c4c90cba138425e8a9d0d9e0c640a983ca833f0ce409c8073004e067c92784028827493c09c440387ae00b420196b120463a341388a0104060b8c01e933503ae3d22201c2e1005a132401e8431062e0fdc87d85a10806098c20985a708d239e42568fda88d30afc17f8a8088273a3c7ec89652059067e013833907ae04e40cf90231d1a104c7399024882700b416382711402080c1718cfd1e91067e209819f08d111e6747940d1e9511a62b3813888671b3c29d8ce8882704e42648319254e2dd4367802706720e0473985e307ae00b4b59833519d201943b68bfd04f6177c0eb89170d820b8c3f287e30b6a0dec21982b5052e0a541cd84131c923bd40ff8a6e886721ac2744431862e0e221fbc03b09924604aa980aa87970f2c1fb427584ea2a7a201c0eb24890fde34789172a710e2687d85a103ae03aa1c0c03b03b6460219cca95027108ee11d8430827304e420142d58f8a171a13acaad0f962aba116c7831aba11840fa89b30851080601380731b1104e603980271b12009c70a8139004e0804116865d0d96133c016899b1e9e1e4417e91670b5a4082116c02708d204e2100c22d099e0802116c13900e6009c16a8275045a25b474790bf1fb108b67ed822d1d2109d6262866f00da009c869827512da14b42a185411e9632947ec902d27364cb48d392eb299a207c18e80411dea429496c909285ab04e411cc66f00da0e22116c04325d508061858bfa829f06fc49941398272009c80b4139840208b40a7802704720b5409c85b3068e10ca09cc03109ca009c1c083390d9619747ec84c102724d141fb4381804e0ce47ed42d5847208b40398201029e11e42728027058e0b542da85b305c60e0418091a707464ba418e84a100824b94adc90931e9607d40de892887033f647f9821923e61b341e442d585aa0ce63a5932c85ab009c7ec84c1268a3cd43a596108473132c116414f8062053c19c865d09ca1b3c337806d05aa08e417185b5039204e697e899b0a5a04e216ac33d0cde01b401382d50b661b3c272865d09824bf41c0852d0d161de40e9818c829f) (q (ReplayFast.packedGroup 6 0x140caca82bf20123bfc02282931a1e205213fcfa11b2e40fc8048045243e553c40a4263903e42a441388ff230e04b209ac157026906960148acc82e3014c7118d97201200a48de82bf008a45820a1d5951b2d014e24e805313f2140c5b4837b0286241c519813701ba37b40d5856721f60e7c0b88183180640fc3c2855b118a3a6449991571d89050e24e805313f2140c1bd81a5207e049474c814308da05560ff95428287012c0aa8fa0824b1274261803901a20144b5c81250285069624e805313f20dec2818b690bf217c42f191b50686142c0d28e9903aa40546478c9108da3bbc81e8cd922da07fc3d687890eee0fec1d3822911a107567d0804b2696345477f41a589ce130c0ea85f90be2178c1318c8f19220692131c4c304c6316462a8cd9108a12f2131c04b26963e4c4168d0f1e1107562fc85f117e62fd40d2d16d19b24e520aac1cb254105260e683908107014406b8082825b32e465e8e99008e411a029ce2306f60694181841300a605240ea817300621ce48248cbb1d32402477f874d163e4ca440f88251eaa42a485290df22de411c09682cd207e0d440e7815483ab0dec0d2830300a6052420987390072412465d8e9920121d443a6932d0096207c41290a921be45bc96690471eaa09fc166903f06a2075428181d701c1052624e85270291014e711849d134e32ec2098303034a127402991b5171600c42f185f9163e209c40f9171214a4ddc096d049197e046413f904680a70c0c0d2849d00a609a413380790062193458f85e3104e45c433d877910064122029c1a5082604b40299048825b127481f812d0c9a178ca2f882722e256b2096c503207e00e415a82db025a3a64804803100960754198412d860600c458f8827104621ac6558031015a3bfa029c49d034a0c0c0a4803909121234259841f2c3e192c043816d055a014c2808c57233a45b43d6880104c60c6c09681d71439107e24e83030292104c15a849d00721224258903f197e3a64804803121d6012c6338331063a411c3338350829300e439f8149297e14ac897848d07620ef402985e32942009415a827b213d104e0d2849d01ae269a18fd03f1c4640248238eff0a5e0234ac9881f2439069624e81a501d2269a0d2c1a506061a6c24e8b8b0bc646d401c8cbf1f42388c77f831f038224743289046834b0dec20183030b920692201c4e91f410f66879904687a70c241609454874756b4436800682e35b3c0b8437591660dd4455437b8af241021a1c49d236a0d0a1bacc33230e23fc21c429f86062722023c3090ca20c8c26f8a0d18ce431c351916f2762513c350829f0c16011c21f888282bf07942e28c5d097e061c928806b02be46121a1c03d097e5ae40688142822f045c41f855a85d701ac90a42bb97b22c7a145c89712f508c61cd8efe844f2d34821413989822bfca9541098f8a0a2c11881090b9a009c89c81390f46271c131826d14b22ce416a941b0f260e9c20a8b168273002c3e2828b0462089c09c42318b5a009c3e2828b22722d6c3d181658016009c80f410985161f140848165044f089c34490fb0b42098c2564227807a283c2b485c682cb04243e285cd0212009c3e2828b227205943d189c704da098c134825b167229644fb8a7707a604ec2e382330a0905960058139804e04e426783748213009c2d682270f461f1409c81090afa11ec1a18f8e8213009c2d682270f461e9439989b100161f141459139027205943c982bb01ae1d4c2508eaf04c2096413394bb14a2107c53a89f5161a44bc10181091ade08c476742bb8f8a52e41758b57094217cc12c8267220a2d4c53a89f51556189409d90051a3e0aec6e14165804e16b409c828b0f8a44e400589b1044e1e8c11987a50e66132c175805d01ae3404a5c8b570942098412c82671a1a53f4a5d8a5114ea27d430a8af1161a042409d83d916aa2f74420816485d71f14a5c8b57094209641338d0d220a29d44fa8615155604ec1ec8b550c460a7c3068d1f11050a2e14582ea86cf002cb328e0485d716b43e2802705e6173401385ad05e613043e282d5090e0d9c3e092a90ede562c1d6868b08064f2c17543759fbe0e8c70f4367a22a09b421942f38f8a2d6411383670f8e1d6c5ab428b8cc6266a09cd2cb02721f1401382f3227217342d689b106ea0a2c3c987c50ea50dd62d689b10cde01b43e2837b051712841b8837515be2aaca5d828a86f7132c89f873922621c743f6870f161a2ca43b683ff16410bce01381390b5a1f142e687c5044e0d9c3d0841307ce119c1794139a59604e43d185ad06f5121e26087c50e4243b4355849f090d089e3e28b5b2b1644e4113437b84661f14013837b0a6244e44e3826304d2096c1368a5913ee29dc59c83d302760b54282c5510ad22d3c08588430a0914c6013837b09821f1429e85310aaa14ea298c5310e425b044e382631be514f601382d506f514ee4e3826d22290dee3e2837b0a9e119a1b3c7c506cd04e609c861d0ab104e618a813888cf1f144d8837106cf10c4113c531172104e695a85ad09821f1401382270aba0d9c3c981390ade15a43a9853b08ce38e229dc94f081e09aca5d8947025e26340848f1488cf09b4185853a827313043e282270aba1e4c56f89b10272119ca5d89810a7904e63e2875302710d9e01385ad09821f14113855d0b8e) (ReplayFast.packedGroup 6 0xdec029809102be00246f682e30b5e531400588b3116a461c41e8023093a0d0c74581ff2d0a0104abf845d056a3604125402380a60dec0af8091001237b417194c51166461c06081a1042a44040f3938110ce47548bf8513004603f488c807b025e1cb41d083b3075a2064196831d02dd0856a6288b5107a22cc8c388ad10ca456c00585af1d1607fc6a481c31b663bda0d0cded05c6531445a883d001616bc26180d12cfa5ae4b3f835d13620bf42b5897b0bc62464ab58f50833f1bc4b09415f8122014c1bd8009033e057c0058d8903420b8a0afc00b2d02362474590210086002c64a8c992d023a2c49a815f203d067e9e3819f05c6531400588ad1166456c4329187034236cc6c741a1a98a22cc8c382bf2afd067e2f184c3099e5a040f285a105fa0b84005819f09de2464456915b0cf61de40d08d951b2617145af41a180160afc55585c51d2e532481b419f80165a0426785a50342406c6c4917f1de2067c74541a183ca168417e848309da48ec10a400986f6014c048810d03420152001c003001244da10ac97b1eba15da0eac6a30b1a4ec20d0c4f1115a05b6912915b2b5a06847334169858217a4b4b409186f6014c08c84cf012105560058ef0825b0b0c3fc412b8bd2534c86b411b8016408208cc00b1c2904362d380558016405a029d04500a601541a682e1107103a61cd8f0080df074c037405581d2014c02a8a331bda042e82185e900ff410c81f8eff2b5a21b438a4079898600e44fc968f047d01be6e98ce480ab0154029806f02aa01f410a904280df0154029848300de01fc03d8abb208501be037852500f20c0c821831b05822a1203cc30300ba18fc294810c80df1bdcb4c4055807203a4029810b1a362e2c0378055294a046202ac08702da015403c86170dea1c0cb478119295a1d641f3962b02560eb41174119a93e410a03cc621208501be02980e90072042c8a284b1171619ac181837b023205cc0378079216e521c154811a8233014c01c91170216346ca5f8b8b0606017482188ed22820aa4b4782df020e0f740ea410b80a6042c37a85d702d2046487782268233014c0b48e230216175c37a85e3007203a4041816d044e52b4876875907ce0eb4096917f0b8a12fc1818031163e209c40f9171214a19ec3bc94ff023104b62eb9119007204b4b47962b025608be5ff831b10320272096c03901063a643358489096240247118031163e209c40f918711fe42a4a1c812c82d300e40b484bf0912140c8bf85e302e3388c01881491dfd05a608585d700a619ac01c80e906f605c40b9968f091212c40b4417180a600e488b810b0e1205c4b47822f02420f7415182de845f041c292830300ba075618d835882e300e40748053222e042c38485250cd612242948170823b00c415d410b80a64464335803901d208fc93b85fd26ea12c425f86f70e5a1c7c29281710216089c8b5811d06520abc133826910061efa085c10b044d05c6258830300ba0dec9048169021b0c6c56d89eb158a04341ac4169860605cc0378079290e046e361831e8197014406b94870195042e64e9141235103a61bd805301d2127c7d0810b22fe05ec0a189f2821717242748b4281e34cbc5fb40e981d200f4029837b01e252fc08d9109021626b42b8856b275e26c42c2858312be271c599845308163774202411b9f4203c408d848300fa055682185e90555046e06880f10236144c28180d116d2178c74c81d52011046e81f81551d3103c601e80f1221243ec08593af2202046c4ce845d1f41046e1b790f91ee22ad44af808100a211e2085c5c902e103c682183071f4227e403d807d12f60b04542810b014203c4120812f216a2a82085caa913c62a1408580a1142103c62128eee81d3014c0b4805306f603c40748e230612144ca5f822f1d3240247d08eff0096046a117c69b0612142c2898511097e410c65f90091f423bfc9ef81c1104e207c47f90a511364eac7aa8545045e09fc4b1904684ff135404686510c060df4ac9422f997e29342498723208d03a6078803900a60dec11780e91c460c2435d904320123e8474c8a73009607fc8a5904718b6257c7aa8eff0d0e0d140ee93cb026508be71180f100a60dec11785a5061200e435d85e3097e410c7d0827f27be209c40f9171214a19ec9d587792ca23d52117c0f100a60dec184805100721aec2f1904320123e8426a822f04ff3bfc0bb8f5500620f4c00988d6845f4f7c0e0881f123a229c255865107b103c61bd85c901e203a40b8c403136103c61bd903f1c4601448048031011a100c29780f1163e1e5482340f189aa14bc01880f1163d053e29781c90b56142208ed0f124125b72029c17100a60dec08e8d97029e07942d082fd2d020afc1179015191e324474493c102be404a117c2bf03ca168417e9681071e4f048248cbf1976057c823414f845e4024b67802d057e0c0c1c793c109aa078465f8cbb207e411c29781870f0a09fc2818517285a069c7aa814f037e56fa0d3c3fb034d09fe93496a91ea908be81f9009008a0afc01e84c31dfe08bc40a921e823b05c4029837b04fe31746cb803d055a475428981e70be20f7c08e9049197e3364aba92ef0f120e1a156c2bf18ba05ec7d09595055a0b344bd85032b2a3bfc2c98f5503be0e9c16dc1c30e210b3632089e2855b3e845b489f90bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x20c70e40ad9bda0462027c53908fe00c427d91cf02f206d4413881f104608141f9865710d6202c44d8cab009e124c27b80ac84d70244822426386060c04715422fa04e2c7c10bc81f2152209c47f91871936098c81342138fde4c1a09ec30707360b042f483a2806f014406b803702e6191a084c6e5004e1b8a065c827045e207a03cc0270da24192027c6030c52189c24991db0e26147c007804f0dde0a441cb888880b70c144904047808e092c7f0804780b601e40659321008e042499085788197032c10a80788197016c013804700f2002c0658e15264e134c005901f06460c2c61e84ef055e116a03cc05b264e01e401c80470f8a2e3410980271d32035c0289321042e148c2078d0d04d640d404040798426016c02387c5027a01e40658dce80f34c9c0138078827b035c990813c80f31f1422f807901ae4c8410b899d0b8e1d6c2914079860a01e474f421380b6011c0658e23264e099c0138e2d20be0c0403cc2c107524cb202dc07900b602420a6c30106360e9c22f81cd073626441308abc80f3411402dc04700f2016a096c5b300a9016e096805b049504e6018830f28be47048b2412d80b63f82041c0390016385c5e08bc313ae020c8ca8e1e8107002c0e284d31b9901fe160904280f337b406e807e80b70c1c023878100b61e0422f87c506360a7c0418ae715a601e43ab851d04da2d22041c31b053e2b9c56994bb2da24554206407f8f8a1e6caf7407983b2084caa3963d0a8a170415d814d0eda59042cd405b808e1f143cd8b26808f01e408d808326420a2c73e804701ba016c145804700f2020c990807f120e130c6f6812d1d5a3a2c755965b1d5d04b62e184e10f6204e43348341025a1afa145c2c3010601e402380dd00b6002c269808f01ba04dc6f6807f202e002c49884c31e8e407429a87852b1a271480f911b153a0a2a162c47f2b61011e02382c2855f002c990901f044f3a2cb48901a808f01e40058e1500f2002c023802701064c8411342698a0609a2113ce8b04fe0c8ca2b83051879011e1618079012201e408c808300f20abc023800b26423a2a023c11b001609dc1648227104e207c8c388ff2152011a131cc9f04c5011e0058c971926405c02382c485930c2477984bf05923bec19189f08593138417542c5a03e13843d888950cd211cc36242af855e0b0e1258078855f020c03c800b055e53cc80b42af80f2024403c811900f209de0e991a309460b12131c047205102e60058f4680f33f8405c80dd00b6412405c8ded010640fc822807900ff03742618a330b8637b401a849d176227e4395819f0306146444b870d02fa0ef41dd846b059101e65198ded00f225ec2f1807e80f337b409b8a3301ba241c0d590fb05fa3bfc03c87850b86140c0c18483112e098c29a855b1196231444890a5252207d413b84552aa909deaf0827684c73d6c2f48b6681733f8471180b901060b0c0d582af0a7e54b413142af85860abc04142c3810602e499093270aa60c1474c8099103e42a48b79691201d02e67f080b91c450abe0ad910f03ad02e605c904884c706ec0e68f61221e3c2a05cd04501064c8474c8083055e0c2413181bb039a0b0c328832309be0aa405c8001163e4694413841d13250b0e7af910f1e110aee29f82132c7a53fc0a695de84c70c24990826301310ace990825383a60c2404c8253208d0abe822808326420c248f990091eaa3a640dd82ae825b185c37a8703249204b466342af8f62170c26c8105013207d440f82f712150aa61918305105a20cc8ad9187292210741af42858132094e40f90a9104e45c4abe8ea122de404211ac4d9046904e608882530d69020e00480830197037402d408381060464065412f8016387a065ce23010700e40049327004e19bc065806d025e0a147f985c50f22375c09c85130a161444a0992bd090617cc9cd8cd917c2435404184e6850b4c9c151866f00da002c14284c11932408477885c50f2204e4a7f8503282607341578f468547002c80d4285a3aa05cc28981e319f60a12097c0cb05463f5400580cb80121304154812f01963b847f98c7118da00bc2e2879105f604e4a7f82fd0a063cdc0e680f3073652a2065c2a905660022041c0d70106097406542b3825e13049938cbf209232ec8218eff0b8a1e4409c94ff0a06504c0e68f55055f4af407985e3071504be8ea81730a264f440f185fb065604bc1d983a085533f841548009098200e49938027208e410c1338e9901ae402430189bd055b45ac309968f091d0aae0189350855305cc0049327004e411c82182671d32035c47b900905ca53a2133d32704cd0a8e00582a3203104f6798813c8547002c1f4901684ff002c80f42698bc60522133c323234e410a12bc04b06020b041594105a7aa0262038c4dd0b5614bc5f38071118a1944b4f407183fe14bc5f381cb118a233485488a72d3e20f49a591f10176164432a824900921e9c21e8104800707242d784cf29d61f9c03886710005032e028808301960214a4390b909ca483c1dd82570f8509061258fe080130024120824b80163f52120c0091fc108fe29785a700dd08be8c388ff2152011a113c30927bd08560058e8a8363137429c81b1070655920eacded1c4506863cd89c482bf075427e40539c3a008c77c40098012014c048c00b2039008e01881488013) (q (ReplayFast.packedGroup 6 0xc1415b80791e8a32448078eef01e614e4160839b257221dc04281f525ae214403f884c810b093406b96d7063a0cfc1ad90a72565020e413882300ff21ac655867880f3035c03585c5097e1e44a7f8eff060a411c65e904319723d5403f804e80d717140b981e30426042a01bc00100a2035c01c8047016a01ac24e8037010a18f45d8848d0962067c0b5406b80024c8402380530dbe23a40358fe100f220ac7f48ee31fd6074427888ad1042220470440799fd24b6c27f8a3302e64c8401c8feb0cc657142d384f10a5e22b449288211096140c50786830a5223c409882f901de0fbc95188811bd501ae000804700a61b7c41580012642011c02986df11d201ac03c8083025e02240418e33010602b40e88de0815b13c4459880b0a5e169c01c89250a06283c2f18f9b078e3852041c3052a620e74005802f03a63bca03cc06b00024c8402988e9008e1b7c96d8079010602260058e1681074b6c03c8083037e37c2041d2db00f24c8427f8173007238cc33185a709e214bc45689251096140c50786830a5204c447880ef05f20fbc9518df080f30c14005839d03a606ec7a4406b80d606d40298039008e1b7c26082ad0756388c03c81f12012410c8238603046228b203cd03f060a01ac0da804700a61b7c2608001264200e41d580310136209c411886b195601e482a89131e0501e618281b50062026c41290df01ae0844b6b833f049a011c36f81092642014401c80b50a5e32fc853808106d240d41d890f704de14ac2d287ef0aae140c507868303320272035c00100a64b6c0ad8e23207e011c36f866309fe119499092db219205cc08480392a4201ac54c82df206a0ecc1ee8079007202d43c3919b08e101e62608693013a120c1f7813101de3d540c9914d110101ae99092db008e1b7c01c8683141e01e40fa806b208101e627f817300a2035cb6b82a505ce40d4012811f04dd01ae823900920863d54440881f214a226cb34936280a74c74000c00104963f84000c04700d64c9c24e80790dc2020c00080531bda46d45c582ff0bc6002c7498e491d2a57546e64053808e01ac03c93270dc2020c000849d007202d407080dd120e28cc5b489f9073e18f42fc8639033e060c12f808902fa1e7412e87fd0f6a113419c810d1d5100063e2849d264e00e400580011bda12fc8da8b8b23ce12242f1850300a602b40058e1f177e11dc9bb40ad941a008c77d4001a64e127401c80b5000203744838a3316d227e41cf863d0bf218e40cf81830112097c0be879d04ba1ff422682388003002c8f38091001638540058277045e40a410b800101320aa4863408380d6127401c8083015a3a6c6f684bf236a2e2c6e78489006209a472540ad80d64c9c0418ea1060e12743c2811d120e04dc0d580ac823b01ac99380831d4201e4751957d11de3a2423f86511b9e023415995da810701ac08e8083093a00e425f84890a062e2c2f18ded02e1020e08e804700d64c9c03c86e1093a00e405a81b501060374483813716d227e417f863d0bf218e40cf81830112097c0be879d04ba1ff43da812d027a402a096c12d208904f68288f011eae1b1c825412d8f0a548463c408380f201ac993812d010601aa08ec07900d64c9c51991b5023a04b6808900b04a6384a08ec06b236a28cc041c079264e020c7168e251a3a38aa041c3010106413c83181d30509020e1808253198a3304828916f01960aa404c4079808e01ac24e86d100f2020c0968ded17160bfc2f180470da24c9c0058e931b9a047474b412da64e1e6c24e932701c203744838b691d5a18f408d87410112097c096845f04ba2cb2070d3271ba2002c74982771d19020e03c804700d61b44993813f093a02d400580e1010637b48f38039097e12242818b8b0bc637b408c800b027a407408ec781023904f60118efc8107011c36893270f3602d409f80e1001612741028083207632b470e9027025a03742618b6913f21e0c4da85f90be235cc2e340838016127499383070106130c5b489f90236178c2fc85f1033e35cc0e28d752045038624e91b5264e28cc00591e70106038481d90272886458ca0e40e1893a46d49938a330016479c041827720563284096818709de22b461e8821063a2fb48a8813d1e9102b61b28c7880f301ac24e93270072011c05680e11bda12fc5c584890bc617e42818e23074e0c6c17f86d1029201e4783839b029a25da0a4c031012e209c8b8867b0f02052478540e1815a01ac07080470da24c9c3cd849d264e40fc71190451dfe03741cf915681c302b40da806b093a4c9c01c830101c102b651980ad1c4504f613994f4815b01ac99391b5060228cc02386d1093a00e4056815b01c3026441290df104e45c481f80e1208902b68878f31207e4114820852f00dd01ae023806b0dbe02b409e8e8b001602b209ec0390ac20464005901b2d22407a085c5132b9102b674c804700d61b7c01c80ad0ac2388a056c267208d01ae035810b015a009c035810b00160464519901d0016405c80d813d1de1042e03581d5004e042c82241b58356241c0eb410b821601ac5198e2280d7011c013813f02120c040da820500d6002c1ce81cd1de10816005901d001609dc80b41b5804e41141808031012e209c8b8918710d606d2035c5c500d6444a0dacdb3208503860e995ad0ffe0382041c00b1c42) (ReplayFast.packedGroup 6 0x44c01e800b069e11b4075817b275e04b406e8b9d076a39220a3c139021609fc00590170006002c042957d022323bc8548110827303c40058e1502724804060800b08da138c62e96c9074e05ec64c8ef122b205741cd897b13f218ec4f741398272034ca87831d01a643ec17e8085000619bc09f82bf094904e6085811b8016405c001800b08da021480f84d12aed042e97c810b0006002c745802d298d042e08d800b0216405c00180850606002c236800b2ac2130c01e8003010a118c7589210823756a4085c11901e3046c078810a8223496c745410b8216000c04283090052025c40f90a90016085492d901e81e31384257810b000602141848029012e207c854800b042a2e5480b811114721b44078410b8216046e0018085061200a404b8821115a0d3c337811f08b6002408d86d1113213b208fc00b232213ba023c003069e02143378147008e3cc2085c09302150446001808515c64082085c10b09c6021400191bd104e461c005834f0222030407682e3203e32641a48bb9282e0c7422a8463023e03348108a3926da1ec409c87790b790446042800304fe12e410c802900162ee418e901715c6408436881108217000c0428309188102160058d89012205bc085816500060d3c15f803d0016198c18b96a71ee650bcaac968105c6063c005817102ba4fe404288150b5e205c6ec8f4a82e3002c0b88ef482cb05bc08581318cc604c2085c165000605bc00582bf007a042c0b99023005a1fd49638e8d01a60b8c09ac5af0269042e0b7800300da00f415f84c9001605cc650802d0fea198c18b8e8d253e138c030896b021611242a390d082e7000c15f8173007a000c1a784c9189e00b4005912128ae0a247244173807a134496380d305c6545ca00416f82ca000c08c84d102dd05c617f820082df00a44dd416b88be505a09ac45d05fe4722033c2bf243e04d4033415b8e661cd435241558da647420a6cc4712110526973836d17c904f6185897e826f036ca8740a7898a029a098c3171d6d000e125800301c104be2c384fa81130c449ef400381124e1400140dd874e14443b140038112000c02a800b1d1600f4261938d1ea60b8c06e812d82aa002c9c88f4682274754a1785e305fa42ea06ec03d18c1022606e81130232000c03a8089023e04b40868054825b0b8c00590192a223d1a08fc4b900a90476005920b2035044e0058e8b01ba0464005802702264072078c4d31bee03c48df410d897e15142af40a78f221b6c05340dd800601d406e805502320434171811d00164b2c24f917f203e4f0c0aa411d85c6002c13f85372039043608f92cb093e0474474866f001600a42bc810d22fe002c64284690fcd047e005901f00164d9480e411d81b6596416b828c81bb085408e80912596037208ec1190227134c089410d8b5a40740869020822700a4480410d8b4a1e4436d91f5257a375ca0989ae8007000c1254085810a13ca085c03d266a0c5c331896b253e066a078c31d03ea0442001c00301c3002c6c440a78cc658d2001c0a7000502e614182f4815b4b8492940a7815a4e1407080ad2ce24dcc05c80a701e257f471940f19cbe13c2070c0e1015902e69c280e12ce24dcc05c80a71c6e127cafe93730d2e15441999657018e0f9423e86db25523cc42e38b4515da1a745a040e1a70a029c70a40b9814e4e1468240ad815a02e426880e105c6397ca0040e18016498c70a40b9815a00a468b40ad89a2029c056800b01723a2c06ec00b2992406a05cc091023217dc36c803d063229ec4bd868d0356140c3bc84da815b02e400580ad256a3734a648e1a8173002c96580ada4c63872053d457115a20840e991d68007000c13f402b807e485c5e885f7093d000e0158003270a0462001c02b014e0b8c05b800305c600a40e480ad0016406473b9020816f009c04840a784fe01d4044c459014d00ae10a827f004e0244015800b0086134c04480dd061e472c40f90a9235602dc18e81f5017208fc80c40dd8052002c1878113204100ae005802b1c2902e636a811080df0c4403740ad8b661dfc2084089842a134c01582e31472046401484208057498c0158215281e0b8a015c075011200ac7b580271ed100ae05c802b05c628e432d815d12f202b205cc00b05c602b402180b9207223ac77d40b98986009c6568ef9039649a428185170a1e4a849ac902e816b009c80e40ad9d2a009c7494089817200f4261808900160b8c056938b03b6304460a80b51df64ce477a40b58396093c03840ad9f663922044c2e3005616d432d815d12f23a2a042c81d27f1020e297969e80ff0c54b12407988f61e6c42b406b80a22fbc078808080a755f419188f90d4e05ba027c7c5008f1b44004403780a2088417882b0800300e4023800101ae014401b84bf009e127454d8bb0809f00dc25f800101ae011c08485c500d6014c36f879129fe01e47ea8ded1c124c847f58ee3005e073402880d700723fb47f88c7318de3ce4185839b1102013c0798823056a32ac3ed407980f200dc023810900a61b7c000932111d2171425f879129fe035c0358ded001638541828469073901e67f08037008e04242e284bf00a61b7c3c894ff0002035c990806b1bda00e403c90551e063d6471381cd005e0bfc16080f30106026a03ccded1c46171425f879129fe035c0358039016a))) (q (ReplayFast.packedGroup 6 0x742098c13105a50a7e25d850c8527312c283428185020cba145c3af066d0a1e2a68ac8809b2e9c026422d839608b20e8c1d11cd50a1626f84fc837319441888a3c832317ec28b9216817b42a485280bd03720642045c49d0115037e1e78192816f0afc3fa409b8622026a00bc0b7010a037c1198017047e0a14119817b028605a40d6c1df04c60b6a00bc10b0086023c11981f708a220b4417915f050a212c40b810b005a050c0b4829301e606b46f19287050e129c00b40df853e219c6fa80df04820c8c34b816903be08cc13181c307361174514828b14450a7e263823f03ee137c9c3824106461174146c2ff29350a2ea7e8443092d0a260168043057e4bc2142d101272650ba131c4c7074e1ca4397954c8007000c13140e9800603a20a1c0030285075e00181d68507000c1a6427f80060e9213bc0032a4109ce0018cb484df000c52a426980063cba133c0032b29097e001953c84bb000c83142538006417a126c0031c59092e0018e2a847f000c7aa4231800632ea117c0031bf1089e0018dee8433000c717421780063c1210ac00319c5084e0018cbe840b000c82e4201800640420f1c00320ad07560019064838b000c7d441bb80063f9a0dbc00318d906d60018e248363000c827419f8006414a0cdc003209506660018e268327000c7d2418f80063c220bec0031e0105ce0018dde82e3000c60c416f80063b4a0b4c0031dfd0596001904682bf000c82c414780063eb209ec0031f4504e60019048826b000c65c412d800632f2095c0031ead049e0018d5e823f000c7f2411d8006410a08dc003202504660018e128227000c804411180063242085c0031b2d03c60018e0681c3000c71440c180063a6205bc003207e000c7d0808500063a647a980b71526090205bc0031bda365a05ac003207d02460018fa0810b000c71140798f0601e202ac86502d1002e0008f86800702dc00180910002030402a82e301e2002c0708085016a042c1cc901682170474078c00300aa0464a3680b5801602d474540dd89ca08844a58d18816b02d405bc0b700a902d605a84d312aa0372070c00b01223f5206ec00b01223f5406e9017016a002c269800301e2406422e84ef03fe22d40d8883d1e8e09240bb81c31de1037602a800b0cd2573c80b40b58006024400082e28123002c02a80b50122002c187800301b251f4745409180064e2408c405584fe002c02a406da6220e9c28886aa80ab13440018055012219bc993806d01ba000417180e115f2144c085811107aa16bc3739018822313cc459918716fe3f0470d410b9c0a0c2c1b340e181ba024402a800300020b8c99384d10072038441583172ab23f5480d8e8b1e8e0b0417f832303ee4f72070c00300020b8c26880e1149e042c01880f1000600041718b7f0fce070c76f410b800600041718e051c3606dc70c40e181c23852078c5af203103861138fd481bb0244001876b1c2a150ca2b409181220374328830d209a19d206ec0e100aa03c408581130006178c355830d0dbe515c456915b2af21de406e967d124615ac004845b05e503764599187115a456c328800300020b8c06e81111d21044e2f48fda821740740018039097e127424485031762178c8da830d0ca2000c00082e30cea23cc655909b1faa19dc77840f180aa4074085936501e217a470d410b800612fc5d885e3203a03c6a558e1481c3407402a8003097e4d949c38e1480ab002c80b800b00aa407a042c3090109015600584d10006015406c800105c603840858bbd01e1042e00180e110560152078c003264e000451c82e31c36044c70240e18006015406c84d100020b8c07880e129d6479c1878fdc81e3015400180d121f603640008039221201ac17e84d105c603c409286df119103c6001800105c614cc7ee40e1800600041718e052aee387202ac05504fe0384001800101e2046c005800301c60c54085950520421b6c09e411b801622b44108bd500060004085d2b51c29038600180f1264e0384085800b14720b8c73c8e9102271744624410b85c613445de82e309a2500445991870226002c08d83170216002c76f83810929046e0858e048227046417184d1001650044599187115a21949128a3900064c9c0888e0f0bc61c547ea41119fb6042e191944881c303c417180e10016000c3b58e1481e309fc04880f105c6000c00080e324ba002c1538e1481e303c4005810b1fbe3a5481c84d32aed042e005901d0216134400580f1022239e4a768dcc822303c42da8c49115a2084a2f800b1c0a2efc18189d706e903c613f80f12712000a085c4d10b6a13bc7df88ac81e313445de8118810b16d404240e189a22ef2042c74b28dd000e00180e0808f42a40af4003808e000c042866f024e22bc8af88ad10ca0b2c181802d0255011e02382a281bb0c0c84c404781e2046402380dd071a000c00584ed115e457c26b40478216139445c80c1008e55bc92840478006002c261803d01ba0d3c042866f008e047c456901706063ac400486d12041042e08580dd0006002cb40846d026a4062085c0dd113209fc08d80d301525b3c87d910905fa06ac261803d0006002c04284ed115a456c40b88652afa3d2477982bf12e10376078800b1c2a051c26381390216000c005808504fe03740f285a11a460bf43bc81112af10376042800304fe) (q (ReplayFast.packedGroup 6 0x244120826b0606059408582bf2afa1174aa4406184d609040548113027e0b1411f4055800e021402a8437012209044158663062e293ca17817b02860bfc120810b057e0dec0b289d905c25ab426687c113da04e202ac007010a20ac12082ff000e021401e8055099208c41098663062e2a6494f806509c62bbc03085470a9643441eb40658482042c15f80910b92330c54082dd07c61174568405584820004600802382d20bfc1cd8130800f001c120830902ca008c048932d140e209c08e917126ee178c15380b5097e47545d8814329c6042a003c241004609ac0039327023a0b0427a809080470004003c24102164cb4411915f057e33840894005800a024c33480b100620c3c003857f2b9e02d40118055048200040738b1f0216209c40f882300860afc8b89187215242948af805f00ca04e410d85c323e61ec408e82e1047e17a433a897512d214d40de93f706c208d432a816680cb0014018805504822c7c011800102160afc4139187061e4ac202ac0230cd2001cae780b5000a0c3c73b81390efe0154085944d104e45c403290ff023901960028669000e573c0118e7702720154085944d104a437c40f889b2152209c4488043016a1dfc19a84e1061e00c41188213011e534436985ff0c22044c917847f09b24ee485687b9093610ec0e98065047e14d40bc81150ab605a42d2850302ea0622032c51b028208cc2bf8185221e520c10581690b4a2154a5a837880ab02d43bf830f05ae0adc17b811c804719a400395cf016a0014048945f104e207c8b8918710d642a401182412c36086c6d9811c80470014048945f103e19a400395cf016a07241878e7702720fe40c6877f047e580499c85e903760472003c005061e00c409a812d0cde0dec26e80230216010ca26875d104e207c411882510d62244854915f1956437c9a5848528fe08fc0fa82070412015405a852f06c6074c3c281390ab6001c08e8065009d001e2f482c7052a001c02f827d072a42bc1e64065869e0dec00280230216513440f90a928fe1374187875d00864d2c242823f03ea209c4358891104632ac1038055016a14bc03785850412226c34b808f0c3a044ca67849b0ca60a8403b405581220c3c09a812d097e47dc6b795cb02d2006c07783ef039a0e6c93a842708561e04217402386f6001418780310462084c01c80550122000407182d7066a04742f48023016a0adc297882710d60d8c03781390b4a1b54910833b056a0b3c8488295214e09ec946925680470dec02a809105ae04742f48001066a001418786690cde12fc1dc8169265238f4011823f04f6140c0ee81d923d650ec317919307f617146754055800a517c0ff881f21524ee408940058cd20154ae784e1000a021408580b5005a130c02193bd2672485411f852d0a8e0194120878501d606fc1188213030e3e648b6816912f603cc1cd8503022d019633480552b9e02d4042866f1cee498c92e81390b9e02441fc877f05750156002866f010a0dec085804300aa090418182bf00ca02d4038804f01d70b0c08e4071816a04e4798816c80cb0dec02a8241060613740858043057e4d7418e802d00ca01c4b54823e80e307940858241057e08c4109866910ce098c2a28c8907f605a407f839b0a564b3c03882e105a501c662e827880cb0dec02a803d0cde02c404880eb05ce07fc9d7804f04520baa02ac4c3007a042c09a812d0626498c03296b3012206ac1f794e1105a093c42580712a3e02d4aac823e800b084c0ef82f9069e19a4ae784e10462021400080b50986024499c9215022608fc09184d90096500c8f2811d105a004c002805483bf0be41a7808500020dec04881ff02264ee4416922503be2f9c05a41df869e0004048866f02260dec0ff93b91066461c416886522b60c0c6d9811d236a077c0b442f984824e24042421b89c204e43d881390cd21b4410d8112856f5a2c05a41bb896a12cc27090a90da6044c85682b7037508d6021808f046a0be49f44235a7d2128c3ae41898cd2023c23f8105046a2ccc8f5827b11e220141c9818908550be618e84a902f10bde2f48bd8831b14d40e485b70efe57640c688c5000a4294b1342f3804e09aa056d2f728fe0c740fa80b901590bc60e3871a85d70b84141895285cf02c407580b1275e037c114847b04fe256a172c47b0f3629120ddc04b09b242a444d93b9215a07d418e848a80f306ec0e2845d036201e40ea42b38f3611ec16d885683bf0004027847b1f3a077c0e1800101620acc1148a65092227f20efc1c303be098c1cd8a2881bf0acc06f42e38e4243b44bd416d82da117c42442db8f021e140cf42d788ae0002169c49f15190b363c283110136466441284ab21be3392164cb77097e50ec0ee866505b105e601780f302f249f440242c38bd2487c85895ac83bb151425e41b3836620ec463818a826712fc01f851303ba03ec6578d1102650aee3cd830d08c22b841b88b2c856f29b42e740479186011a159c1f729650ac60e0826e855f127c4a1426984d20252107d311074e1cbc4bd40bda14a083c05e4237958e20b4a014131807a198c18b813105060b8411b4285860a583211dc53505090136053804c80cf00b4033404789be011a0a4c3150291069e37d81a6827704ec11d42ad88322852154c027009d0a9617f944e85471a6c1e141d188be) (ReplayFast.packedGroup 6 0x1fc1b6836b25ea178c14c83ff15a5008e007803b09921dac4a48319070229ec0d5814904f6024404684df004615fc0968135047e042c29a81f7070602f40218451005a35744318dff23ca20bc09c83f1080e100407b80f5113e59bc12285e302c60a5c15c8889118214842b281128047023426f827701be008c85480bd237e049a011c37b118a21642d5824908365742007c08d04820c8c00784df004600cc023942b03ea319405d404780660904046957d009a014c4778047032500ce0078023131e09aa011c241011a008cabe804d00a623bc11d8f2c804702341208323001e137c135823f2cd60784048845d03ee0a32006c5350ca2137c11b810f001a214cb13400f8482008c0488169073611740e582ff011a0c8c26f800f10c621a484d90a9214a486c43c90c7276247c45fc842d084e0a9402481fd0efa0e141fa888b025a201a007c033073611740e582ff011a0c8c26f9449293621dc43a81f703fa07ec44690a9118610b421390c702b61df41c283f5001e01244458291057a201a011c05f04d60904000802280bf0904026c001011a55f447790a924b6042a00ac01523c9012e42280b90e1d00ae046804b005601dc0b4810b0052017c120925b105a20840269513284e08fc8878090809b012c085808d00be090492d882f22be00a403b8169009a02d408984352836047202fc04b00ee05a4026805f1f6a02d202fc05f047e012c0858029008604d4096808d09be544c0de9347104207dc05b405f8096042c03b8169009a00ac04980b10a9603ec88780e501220c5402f80b5284e209c412889110ba0c2c11681390db625fa02fc077026605a2026c0c7009a012c0858029005604cca7980e7047d013604684df009600ac03b812d026a09ac05a810b02d219440218029010602440e4942722e64a2c413881f104608fc0fa88912152457c84b91ab07de0c9402687850622017a041c08d0096042c014807702d200ac047910f047e14d4a89881f2b26044a02fc429085604ec147805e809b0c4485080a680970234065807702d20134089808b023a012c185808304d617a49bb80eb11dd020e065869700ee05a4026830b01c6044c045811d0c060c5433182810c3225f2026c30b02260134135809100ee05a48a5823f038e0264082882703ea45c48fb80ac809b0244109807702d2137c0658093264e047401880ef016a0724a378083104e207c412837b112242a4852889b10ba2fe411f80fb0a96044c0258603215a0414116849b063a07d409c851b0db60132077d327023a05dc0898a31047d039e04893490225032e0468241000201dc0b4812d026a0244073826b141a0c2406585e328de475405a40e7a64e044c12b811c816f00a40218077102a20b435b402b82160234063830b00560dec289803f09be00a4021807723962f1c40f882302ae42a48af9177259a4d2c6138c3f18760a72015c30b0056023413591cb104e45c4056c1b9016900ae04680c70d2e024c05880ad09820644a0d837b0462084c01584e7022602d42879317016e0bf494c829b01ce04e44db85c70b02593a05bc4df011e472c3ae881f1136533c34c9178815b0234063819106f6198c08e82c7042608c4014804309be02dc86b8a0104e20904409809104060c5485480ad047d031e03b81688107509440f88a72152137c04140a78ca20c4486140898dbe002203bc1130112029c0858077264e047400281650096031c40f80eb9136476a063c02f020e09a2041c5ab0a5e07fc04194f927ad029e053805d000a01dc083809102ca050c1448240814f01dc04980b100ba0394044805d020e4b2c048815d02f60aba044c26b000a0594044802f1a2d022603b809122fa208c8af80892c7e042a044c26b011201dc048800502ca0c3c05a84bf0ca207045d885e312390226135800500ee024408e964902c901de04680770086029c12090c7105a208404440a7822604b409a808d09be031c03b802f011e4b2c1358651014e0c3c40f875d178e226cac98327064a05640b0952922f246949f4888909f2181c38c875f0ddd031e08e802f039a025403b80431046457c86b40a7a89a01da046c165000b00141794089839a0a1203bc10b00ee009c0b28077264e047400080270226180c08383ab07360c2c18a866315860a0430c407780ee09ac0858089103e226c328802f1a2e574c05a85e3097e2ec40899265023901de135800502c901c60e9876080cf09749b9820080cb09349b9811880c303040b2800700c20194135807100ce0242038c0711ea60212038c1130ca20ccc6428137047e04bc1bd4065800e0594032800700c25084042830b00c2001c06c8165014e0c541f28a4f259604e49d4837b093e2b62033d3850a6d01860039385000e02d40b2808500c209ac29b80910ca20234199813702260deca67881f2d150186003816500c201969b9811280c3001c06c81650666031c1f281370db61b64954849f06f604e42e38f312251001e120805504d60c0c003808500c25a0404884c3007a117403280d12d7232dcb3d834302d201b403586df13550196048845d02160afc1b0887710f2205c432915f00ca05a40bd81431bb206b411f406583ce144c0334061816a0594003808500aa018404884c3007a090403280d12d7259ec092819d00d6044c08e86df0c32180c22e8b3080cb)))) (q (q (ReplayFast.packedGroup 6 0x152c25f807f801a01f62af804880f70884271922c80ef01244a2833d001901be3b490d880d7012400695a9004e463c01087ab27c20c6a031c0850052025c41290df016a54ec11f406182721dfc1794037806e1f5c3e88ab880ab236c2a585970791014e52d93a9182d01361a39189019a008402b8c47291208aa01cc04909ca0032000c0390001011e2718048807303640244037954a1f245514035805a011422e91d300c500c6002805d02f62a5c018845d048100c6002826713a2070c0b4402599be0c340b4802503860242012c04901a205ec048839b000a099c8f487de801f0b6425f866503b9002e11381b304310016012810b0016012400680050a0651b4023400b80920034a36800d0466003c2e787b1009200d400587ef11b5002e013804901b20c6c00580150f6201441198039000a00c428b803703de0ab450c812913f64c4c98c812108ba287c2de8087176a047c241861e806b1ec43fb88da801f003402480512aae08cc013803909ca0364002803508f611d491987b107b60f8c60b8087010209cc24080d1001e0c6c0f78897101e054a01ac2330092003401380d9000a01343cd8727112e1eb460d8183182e51b4139800b063607bc04f8a19006a05fa026c2330092009c06c8005006200dca36823304e6002c18d81ef055a286450d80358252090c4e64031809203640028cdf006207cc005831b055900c602493a500a50096119810b0092001406c8031196e013401a80d1098e15c4055806b1246001466f8049046608e4028802505d25b5a012c14b05da0092018c0050a26001402480d90016140c04281c700620154135809b097e209c4119171230e21ac655806f00c236cc7d79377042e05c4151818e80df012406c824080ab009c02a40618bc617a45d8811c80bf1394199828b217a0a4c06680210299014e41a8048802b071c0e581b480170c2c17f80f0800f073c1374005800a012400a800500c20214024800700160364120805303920aac413880b05e6017c160811c80bf00e408e804900a219a41ab834701b200042f483d304f6189c01291eb0bfe13ac0a540538092036400080908017001c0298039093a122424684b1096a021424e932700921a6c01c80d900020144018805f036e002c0e49425104a2174006834706ae4d5c0fa80b300da33347f9808707f24d9a02fc005265a0c04413882522e2217403085e3009203640008051068e0d5cab7935703ea114c666808702ae01b403781c90316017a037c14725060712036c7b1009d017e0e482470b5604e43d8837a800f001c05a4053800a0124030805f000a001c0308027009203640008241012202d41798053024a013c042961b0271014e002804900a203641d883c105be00e4003806109ca01b4029808101a200040488cc3016a0bcc1bd80850a5e01ba036c3c5077a0ec434d8039294205141ab405f84460d5a029c07b0191001e25f80390912127402983bd0762012406c800728da0edc946827b0482047417983d30109014e01c84bf0912127435580490d360364000805100da0efc02f852b00a601dc3e2807d01121e4457f407d897e00e4244849d0d560eec87883bf0d36014427283cb069602cc34a86c909761764a1a85730f1e068c0f44077897e00e4244849d0d5601b41dd90f10092014406c8109000e0d2c05986c0800f012406c800680bf138c112930280a701b4029805f0b7e01dc25f80390912127435583ad00920364222844f08a6112c03e807f01121a548a8407f8fde4f2c045407d80121e442fd841680bf01dc02480d9000209fc2e6822500bd01de02480d9000201443e285cd2aae001a036c039097e122424e86ab00920364000805100da1f1423d827f02122e3459a807700fe17346e484e30a7e516c03e94750bba2a845988623023901fe02480d900021f1423d827f166a128459487d3000e01fc59b40778092036400087c508f601dc25085150ae6001c03fc7250ece009c3cb40778092036400087c508f617342ca84e30a7e44543b487250cfa1e5a036c039097e1aac024869b01b2000409c805300ee14ac115854502ee0a1c03f80830f2217cc2fd806d0af6065c045808d0cfe4bf4062806b04710236a81809d213a4c02045c6830fee0272041c0490a8a036403b8039097e122424e855f011101fe02480510a8a00e425f8489093a1aac34d80d92ca215d43c4878f0f22065404485db2ade1c3a03bc039097e122424e86ab09c614fc2df86e728ea15cc2ec825480bf012406c8ff30002051c0288dc928b6034418e8219038e016a029c04901b20d5c003404d898e59ea024c0050181011e0028061004e02d4135808506f60c3c0a7404385e6003201dc537023500ce86f8be68057138c110964b1161008e01092fe802f00140138060802b0344028918900c100360308005801a02d40028165001a00ac0588016802319bc1a782330aa21e6c23d8f9d111d003e3828549001e05442cc400f8a925a92006c02b010a003c931800f27120034046810b023a2284089400d801e4b2c135800d001e083c9c48313012205a40bd814307360c344f4400d812200347e1800e801b076c11f8023011a09ac006801109be00540064023801e00ec264876b12920c641c08a7b0356052413d80910046042c11f802d0086023426f853503ee02f46ff886307de) (q (ReplayFast.packedGroup 6 0x127a04fc05d013d031e02e817a810f0174043408180ba020203dc07b0215014e029810a80a30144085401181960042062c09d24a100a625b80288187027443e40b9933e0262007cb77001d001e2a88006816308cc15840a1800203a203cc0950161002e00580988007000c04c40718002075a037c001156101b6000826680af04fc04c404f813a1b22019c09d006501360008216809300040be4045800205ca020c00102dd00fe0008168803701ac0388f2c801f12fc04e80b903b21514164800f03ba006c081848f0af61994037403b8216014405b4035818e030a015c0b700190006000811280170c0411740018132003400080910016130c0158035017e0bfc002805d019a020424f8a7f0142282c0e580b48057005c006809500561924027402b8016005c0008091006a0bfc22e802b03560042015c0010122002c22e8035001a00ec0c380bb0986005c01f800500ba02bc01582fd0de6069c1398010805700ac01f81811d7650b47cc89f907be03f431d8631053e1402015c03f0302130c54e942d1f32040407e933e8023034403c400b80020244002805d013e0afc005808101f1002e0068045006a005c12581b500020244002805d013e002c02780108017011401a8017049606d40008091000a017404f80b7012a19a401082f5017a192401581f5001500d601f800101220014022805d23aa45fc2898035013e0afc020863b0c8225ba020c05d013e12fc0708041049a027490a853f009100d6a1782fd0002024400282bf0069011604c80010122001415f8301002e015c0068043009a011202bc0010122001404c83010e0e0472022c06d0271000606280010109010602b83fd049608f402040018002042c02292eb0131035e15f809880db01b436880aa806f00dc13a404d87a246f2024c04d0091008e011804881ab0c84024405580aa0122018cedd0091004e009803080db004c036408980260222015c02b0091034e00982e4809f004c0274079802601e2068c0130565033e00982a88013004c00440cd80260a0a065c01304fd03261db8048818f301402440c5ad9e0122061c01324650306b408048817f5a3402440bd8092004c4d140bb9896012205cd59f0091028e0518048816f462402440a981520122059d477009102c60099150815b0d2402440ab91b60122053c92b0091027e00980ec813b1394024409b8026042204cc0130481025e00986e0812b0d1c024408f802611ea046c0130635021e00982dc80a30144024408180260b8203dc0d7009101de069804880eb0334024407184420122033c2110091019605f804880bf030c0244059818a012202bc01301e1014e0688048805b00b443b887910ca5352020c2cb28a2548a019d2ab009100a60249615019d00663d58048802b0e2400a87d30f9a1f6459f4015802a1f443eb8b70802b2cec3e48b3c80270034024801901220054024809d008603640858029035e025441290df00260dec00686691cee573c09c883b0169004e024809d008603640858029002a14e4029800d012207e40d788d7123e02540098169104e2094334803310d602d4187804122fe475408e863118fd014e029800c802b005411f40538092006606d8018809709dc0cd85390255010602480d90216027401490dc807755bc024401980be00560248097009200542a284bf0abe01dc03880d902164bb4032801900ce00ec046801d86221c1a00cc049002a151425f855f01020ccc038834f00ea0364b2b83e5062a198c00e83fb253e012c28583ec802b005c02c8015003201ca00ac04900ee016406c810b00860054020819f00ae0862020c04901b2042c02c80770082010c00a82db0f3611842e78b2d06ee2d62020c0590f36014c02081d5252a06c2029c04900b2169403984e300a501060248059008201ec2e5404180b20b6c5134015802a08bc020813c802b097c00a822e80cb0194024407180920d3c03a807108b20032037c56d00dd01c6006804900e215142af84bf00e1020e5c880830fae1f4c59a4083966e1f645b54071803201c4006408181020122038c04900e21b4c46d8059225a020c1b896b281070a4c024407180e21b4c006407186f60124041805900e60d3c03a80d90216003404880b509ca0cf4030852f011e069404280d52372087c0aa40598092016404d800d004e026400c80d9021609ac1bd8085012202d4274852f005201c202cc049069e01d404d800d0daa0cf45f484e5011e009c04c80190b92036406a94dd23720d24a19837f00b2087c04382d128e20fac24f87ad1006300c924811d0c2e23b201dc0490076019a04ec0770109026e024810d001902660248097842246b4006408d8092023410240598092016405f846e811f01241d883bd043a2f8a046c53704a5022e12582050e0e0802043c04919b62f8a041c04902224dcc7db8214810304449b9821480cf019c0244077a70a0122029c221019a0cf402940578396010601482cc803f012403581f3116d0066024854b0442138c03580d90216020403b801f008224440d5800d2372037428d8019093e1b4c87185ff010a00a404a881f1136126408940198092020403b805700d6152c00680dd04420cf48a491b9004e007c0d483ef122206ac010801901b2042c24484b5041a0bd417e8085005202544138891012204e4178826a8103) (ReplayFast.packedGroup 5 0xad44cc960c8043000c00c807700d606642d481b4803700040058de50671002e00180190f8a002c00d806b00f601dc04c800d0b8e3cc40108015010644b435983530052019c05340298006003405a87c500c2018a010c0030032006c13080b50006006400d806b0f8a3cc42e3807700e21e0c529401b801e000406b801b0016017406389e713ca1f544ef401b8f8a023a007c01900a600ca005c0190f8a00c400582590041002e00180190062017c04c87c5001601dc12d825100ce01bc1aa809b0c86292c51d87d7148d002e00180190062016404c87c5001600cc2e580530986003c15f803680170064018805f00ca1f14006800b013e130c03e866905c6165c0148635009d002e00181f5000a014c09e80410036002c48d804680631f140188045225a029c00640338032027c0194045806201ac3e2800d008a1ee417184c300fa02ec06481870e9e419a022c095017900e600187c503da1e0c0694033803201ec06840318f8a003405580330c6a026a015c7c5012e294452b87c914b100861f383e0801f003c2c040198056003400c8021016d00ae0159109011a000c038803100561e0c4a88685129d00c600b8003009200ac3e281b1221206d400181cd05b61e6c4a8402b800600ac17e81ab009600c40da960d104e461c0b58098806301440138001009600c40d5809908be00e418e805b0f06026422f8045033209342d487a303a21f74449892c8073000c025800103e607c4033803900e90146001804b0002014404e81f103e6019c04a80748047008c05b40518f06000c3e280970341012e00181ab05fa02643e28017014a02fc3cd809708be014403580a9009601a43c1893b12722cdc1328b590b52015c0f1958d02bd01a600180170f3600040d880a1041e0b6c58a40518006005c3e28010807f000c16a4031800601ac0f94025804a10c43eb87d116dd00962188b390f922cda009c15d00d1003e1fb912d014d000e0288013001e027c02e8001018e009449f80170005009600980170119004e028800f00ba00040638099041e01b401f8013057e00c2009c00f002e00fc884800100a2004c04081c5004a27e4320897a8063005c25f89db13961054211840913be279c4ee808f06e60bbc3e28031001101b601e84bf007e02ba02ec06d012100fe01f800d0462084c062403f897e014402e89f90ac601fa007c09900d60304021800d007e0dec1098085001e0c2406a823e81b301ec01d405181a201ec015c051005503460028090819b00141198001018e172466189e080d311741b0806910f1022e368808a8197027c023c005045d00d60358047127a00d44a6405d80ba))) (q (ReplayFast.packedGroup 4 0x24035805c800f002403580d10006024c004806b0002027c00e813d000e00540f5805d00150076004806b00ba000c00080b1001201ac049809f003300540f5800b803600d4004c0170006002c00480990032017404082bf019a024200cc01b0016002400c830b01720472005c005001601ec048400b8016002401d80888013002c004800d0da204e200dc00f08ba026200ac003003d003e048800f002a005c00cc00b00d602240428077015202b401180b3012a2ccc0618818802b002c0358014801f002c048806b001e005600680cf0271003e006809101b2002c048800d061601ac01380090136024c045811d003a044a005c00300161f1400b879a8017000c3e2800f003201dc00b801504c209b4005898100e2110422380790055003e3e28015292e002c1f18087001d0056001801500160ad4000809908be006c03881f1148a1e0c02481b5025600bc182899929cd006e001809908be000400c87c500ee005c13981ed01a600e43c081b0802b006c01f801480370054001806b2925005600a801b0032003c04f80a300190056001801b00161f1400a912d000200cc0398339007a130c29492b6802b002c3e280148037002c3e2806b003644b400ac0150c8a009200dc003003201dc0388099003600841828021003201ec04c845f0016) (q (ReplayFast.packedGroup 1 0x32c0e58018800b0034001801b0132010c183800900d6005c261800b001e001499c807d04e6015400886d1057e004c1b0804d0bd200b2005c00f000a) (ReplayFast.packedGroup 0 0x60004004806b000e003c0058005036a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38776 : (runProg 6 (evenMask 217) (s38776,get4 s38776 0) p38776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h18 h30 h36 h38 h44 h56 h82 h85 h94 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3315,Z7680,(R u1 Z3 1)⟩,⟨Z735,Z5071,Z735,Z735⟩,⟨(R u30 Z1502 30),Z6158,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2597,Z6943,Z2597,Z2597⟩⟩,⟨⟨Z188,Z3574,(R (R Z7830 u44 44) u108 108),Z188⟩,⟨(R u85 (R u65 Z868 65) 85),Z5320,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u98 Z1749 98),Z6475,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2790,Z7113,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u18 Z1107 18),Z5606,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R Z2112 u97 97),(R (R Z6645 u44 44) u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2938 121),(R Z7266 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4810 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1252,Z5967,Z1252,Z1252⟩,⟨Z2386,Z6825,Z2386,Z2386⟩,⟨(R u30 Z3173 30),Z7396,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3373,(R (R (R Z7781 u44 44) u99 99) u108 108),(R u65 Z26 65)⟩,⟨Z765,Z5100,Z765,Z765⟩,⟨(R u30 Z1518 30),Z6210,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2651,(R Z7008 u99 99),Z2651,Z2651⟩⟩,⟨⟨Z287,Z3649,Z287,Z287⟩,⟨(R u27 Z954 27),(R Z5369 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1879 37),(R Z6580 u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2829 u56 56),(R Z7149 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z495,Z3880,Z495,Z495⟩,⟨Z1156,(R Z5689 u56 56),Z1156,Z1156⟩,⟨(R Z2193 u44 44),Z6704,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2975 121),Z7284,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4857 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1355 u82 82) u94 94),Z6016,(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2433,(R Z6861 u104 104),Z2433,Z2433⟩,⟨Z3211,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3432,(R (R (R Z7798 u44 44) u104 104) u108 108),Z88⟩,⟨Z789,Z5143,Z789,Z789⟩,⟨(R u91 Z1580 91),(R (R Z6268 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2689,Z7028,Z2689,Z2689⟩⟩,⟨⟨Z332,Z3724,Z332,Z332⟩,⟨(R u18 Z1002 18),Z5436,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z6605 u104 104),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2854,(R Z7179 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u27 Z531 27),(R Z4738 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1187 85),(R Z5769 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2307 101),Z6747,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,Z7340,Z3052,Z3052⟩⟩,⟨⟨Z682,(R Z4896 u8 8),Z682,Z682⟩,⟨(R u91 Z1390 91),(R Z6066 u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2465,Z6878,Z2465,Z2465⟩,⟨Z3262,Z7477,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3475,(R Z7814 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨Z817,Z5206,Z817,Z817⟩,⟨(R u30 Z1622 30),Z6328,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u101 Z2734 101),Z7064,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z393,Z3789,Z393,Z393⟩,⟨(R Z1038 u82 82),Z5492,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1998 101),(R Z6623 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2909 u104 104),(R Z7230 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z579,(R Z4784 u8 8),Z579,Z579⟩,⟨(R (R Z1227 u8 8) u56 56),Z5852,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2361,(R (R Z6772 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u57 Z3117 57),(R Z7376 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z708,Z4945,Z708,Z708⟩,⟨(R u91 Z1424 91),Z6098,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2537 u97 97),(R (R Z6910 u44 44) u108 108),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3292,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3321,(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),(R u1 Z7 1)⟩,⟨Z744,Z5077,Z744,Z744⟩,⟨(R u30 Z1506 30),Z6172,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2616,(R (R Z6975 u44 44) u108 108),Z2616,Z2616⟩⟩,⟨⟨Z192,Z3579,Z7836,Z192⟩,⟨(R u18 Z887 18),Z5340,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6482,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2797,(R (R Z7137 u99 99) u104 104),Z2797,Z2797⟩⟩,⟨⟨Z471,Z3840,Z471,Z471⟩,⟨Z1111,(R Z5628 u56 56),Z1111,Z1111⟩,⟨(R (R Z2143 u34 34) u44 44),(R (R Z6651 u44 44) u108 108),(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,⟨(R u121 Z2942 121),(R Z7270 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z630,(R Z4827 u8 8),Z630,Z630⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5994 u99 99),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2394,(R (R (R Z6849 u44 44) u99 99) u108 108),Z2394,Z2394⟩,⟨Z3187,Z7428,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,(R Z7785 u99 99),(R u1 Z36 1)⟩,⟨Z772,Z5116,Z772,Z772⟩,⟨(R u30 Z1524 30),Z6222,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7012 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R Z295 u69 69),Z3670,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z971 91),(R Z5386 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1883 37),(R Z6588 u99 99),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2834,(R (R Z7153 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨Z501,Z3888,Z501,Z501⟩,⟨(R Z1169 u21 21),(R Z5734 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6727,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2979 121),(R Z7298 u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4871 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1377 27),Z6026,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2438,(R (R Z6865 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3234,(R Z7465 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3441,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u1 Z100 1)⟩,⟨(R Z801 u8 8),(R (R Z5153 u36 36) u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1590 91),Z6280,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2695,(R Z7044 u99 99),Z2695,Z2695⟩⟩,⟨⟨(R Z348 u69 69),Z3746,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1006,Z5443,Z1006,Z1006⟩,⟨(R u101 Z1941 101),(R Z6609 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2858,Z7183,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z548 91),(R Z4753 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1193,(R (R Z5775 u36 36) u56 56),Z1193,Z1193⟩,⟨(R u101 Z2316 101),(R Z6755 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3075 u44 44),(R Z7364 u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z686,(R Z4903 u8 8),Z686,Z686⟩,⟨(R u27 Z1395 27),(R (R Z6073 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6884,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3267,Z7481,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3493,(R (R Z7818 u44 44) u108 108),(R (R Z167 u8 8) u36 36)⟩,⟨Z821,(R Z5218 u56 56),Z821,Z821⟩,⟨Z1641,(R Z6460 u99 99),Z1641,Z1641⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7074 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z403 u104 104),Z3795,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1070 85),(R Z5505 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6627 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2924 57),Z7234,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4792 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1234,(R Z5863 u56 56),Z1234,Z1234⟩,⟨Z2367,Z6776,Z2367,Z2367⟩,⟨(R u121 Z3136 121),(R (R Z7380 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z718 u94 94),Z4953,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1428 91),Z6112,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u18 Z2554 18),Z6914,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3299,(R (R Z7667 u44 44) u108 108),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,(R (R Z7773 u99 99) u104 104),(R u1 Z11 1)⟩,⟨Z752,(R Z5084 u56 56),Z752,Z752⟩,⟨(R u30 Z1510 30),(R Z6197 u99 99),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2627,Z6979,Z2627,Z2627⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3603,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u18 Z904 18),Z5346,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1782,(R (R Z6572 u99 99) u104 104),Z1782,Z1782⟩,⟨Z2803,(R Z7141 u99 99),Z2803,Z2803⟩⟩,⟨⟨Z481,Z3859,Z481,Z481⟩,⟨(R u30 Z1115 30),(R Z5643 u56 56),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u98 Z2160 98),Z6666,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2946,(R (R Z7274 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z642,(R Z4837 u8 8),Z642,Z642⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6002 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2406,(R Z6853 u99 99),Z2406,Z2406⟩,⟨Z3198,(R (R Z7453 u99 99) u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3386,(R Z7789 u99 99),(R u18 (R u1 Z41 1) 18)⟩,⟨Z776,Z5125,Z776,Z776⟩,⟨(R u27 Z1559 27),Z6248,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2676,(R (R Z7016 u44 44) u108 108),Z2676,Z2676⟩⟩,⟨⟨Z300,Z3692,Z300,Z300⟩,⟨(R u91 Z982 91),(R Z5404 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),(R Z6596 u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2840,Z7159,Z2840,Z2840⟩⟩,⟨⟨Z509,(R (R Z4035 u8 8) u56 56),Z509,Z509⟩,⟨(R u85 Z1176 85),(R Z5743 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z2281 37),Z6736,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7303,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u30 Z674 30),(R (R Z4885 u8 8) u56 56),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1381 91),Z6035,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2445,Z6869,Z2445,Z2445⟩,⟨Z3245,(R (R Z7469 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3447,(R Z7806 u104 104),(R u65 Z115 65)⟩,⟨Z805,(R Z5174 u56 56),Z805,Z805⟩,⟨(R u91 Z1597 91),(R Z6316 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2703 37),Z7049,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z380,Z3752,Z380,Z380⟩,⟨Z1022,Z5457,Z1022,Z1022⟩,⟨(R u37 Z1961 37),(R Z6614 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2890,(R Z7193 u99 99),Z2890,Z2890⟩⟩,⟨⟨(R u91 Z557 91),(R Z4766 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1202,(R Z5819 u56 56),Z1202,Z1202⟩,⟨Z2329,Z6759,Z2329,Z2329⟩,⟨Z3096,(R Z7368 u99 99),Z3096,Z3096⟩⟩,⟨⟨(R u30 Z690 30),Z4910,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1399 27),Z6078,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2488,(R (R Z6894 u44 44) u108 108),Z2488,Z2488⟩,⟨Z3274,Z7486,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z176,Z3540,(R (R Z7822 u44 44) u108 108),Z176⟩,⟨Z825,(R Z5264 u56 56),Z825,Z825⟩,⟨Z1651,(R (R Z6466 u44 44) u108 108),Z1651,Z1651⟩,⟨Z2762,Z7078,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1079 85),(R Z5568 u56 56),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6631 u44 44) u108 108),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2930 121),(R (R (R Z7258 u44 44) u99 99) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z596,(R Z4796 u8 8),Z596,Z596⟩,⟨Z1241,Z5872,Z1241,Z1241⟩,⟨Z2374,(R Z6785 u104 104),Z2374,Z2374⟩,⟨(R u121 Z3143 121),Z7384,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z722 u94 94),Z5005,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1450 30),(R Z6136 u99 99),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u98 Z2570 98),(R (R Z6925 u44 44) u108 108),(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3305,(R (R Z7671 u44 44) u108 108),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R (R (R Z7777 u44 44) u99 99) u108 108),(R u65 Z19 65)⟩,⟨Z759,Z5091,Z759,Z759⟩,⟨(R u30 Z1514 30),(R Z6204 u104 104),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2645 u99 99),(R Z7004 u99 99),(R Z2645 u99 99),(R Z2645 u99 99)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3620,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u18 Z908 18),Z5352,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R Z1789 u36 36),(R (R (R Z6576 u44 44) u99 99) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2819,(R (R (R Z7145 u44 44) u104 104) u108 108),Z2819,Z2819⟩⟩,⟨⟨Z485,Z3864,Z485,Z485⟩,⟨Z1137,Z5656,Z1137,Z1137⟩,⟨(R Z2166 u108 108),Z6676,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2951 57),Z7278,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z650,(R Z4852 u8 8),Z650,Z650⟩,⟨(R u18 Z1322 18),Z6012,(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨Z2429,(R Z6857 u104 104),Z2429,Z2429⟩,⟨(R Z3207 u94 94),(R Z7457 u99 99),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3413,(R Z7794 u99 99),(R u98 (R u65 Z65 65) 98)⟩,⟨Z781,Z5136,Z781,Z781⟩,⟨(R u27 Z1566 27),(R Z6264 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2684,(R (R Z7020 u44 44) u108 108),Z2684,Z2684⟩⟩,⟨⟨(R Z323 u8 8),Z3713,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u18 Z992 18),Z5417,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1896 101),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2847,Z7168,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z515 27),(R Z4713 u56 56),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1182,(R Z5749 u56 56),Z1182,Z1182⟩,⟨(R u37 Z2291 37),Z6743,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7336 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z678,(R (R Z4890 u8 8) u56 56),Z678,Z678⟩,⟨(R u91 Z1385 91),Z6054,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2455,Z6874,Z2455,Z2455⟩,⟨Z3257,(R (R Z7473 u44 44) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3469,(R Z7810 u104 104),(R u65 Z126 65)⟩,⟨Z811,(R Z5189 u56 56),Z811,Z811⟩,⟨(R u30 Z1617 30),(R Z6320 u104 104),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R u37 Z2714 37),Z7056,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z385,Z3760,Z385,Z385⟩,⟨Z1034,(R Z5472 u36 36),Z1034,Z1034⟩,⟨(R u37 Z1971 37),(R Z6619 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2898,Z7197,Z2898,Z2898⟩⟩,⟨⟨Z567,(R Z4772 u8 8),Z567,Z567⟩,⟨(R Z1222 u8 8),(R Z5848 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2353 u38 38),Z6763,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3102 u108 108),(R Z7372 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z701,Z4937,Z701,Z701⟩,⟨(R u27 Z1404 27),Z6084,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2519 121),Z6902,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3283,(R Z7655 u99 99),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z184,Z3547,(R (R Z7826 u44 44) u108 108),Z184⟩,⟨Z829,Z5314,Z829,Z829⟩,⟨(R Z1655 u94 94),Z6470,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2778 u38 38),(R Z7109 u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5596,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u57 Z2076 57),(R (R Z6636 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2934 121),(R Z7262 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z608,(R Z4801 u8 8),Z608,Z608⟩,⟨Z1248,Z5960,Z1248,Z1248⟩,⟨Z2379,(R Z6821 u104 104),Z2379,Z2379⟩,⟨Z3158,Z7389,Z3158,Z3158⟩⟩,⟨⟨Z728,Z5060,Z728,Z728⟩,⟨(R u85 Z1488 85),(R (R Z6144 u44 44) u108 108),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u98 Z2581 98),(R Z6938 u104 104),(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3311,Z7675,Z3311,Z3311⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3316,Z7682,(R u1 Z4 1)⟩,⟨Z739,Z5073,Z739,Z739⟩,⟨(R u30 Z1503 30),Z6162,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2600,Z6944,Z2600,Z2600⟩⟩,⟨⟨Z189,Z3575,(R (R Z7831 u44 44) u108 108),Z189⟩,⟨(R u85 (R u65 Z875 65) 85),Z5321,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u98 Z1752 98),Z6476,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2792,Z7114,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z450 65),Z3833,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u18 Z1108 18),(R Z5610 u36 36),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z2117,(R (R Z6646 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u121 Z2939 121),(R Z7267 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4815 u8 8),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5968,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2388,Z6826,Z2388,Z2388⟩,⟨(R u30 Z3174 30),(R Z7425 u99 99),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R Z7782 u99 99),(R u65 Z31 65)⟩,⟨Z768,Z5102,Z768,Z768⟩,⟨(R u30 Z1519 30),Z6212,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2656,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z288,Z3661,Z288,Z288⟩,⟨(R u91 Z964 91),Z5371,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1880 37),(R Z6582 u99 99),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2830 u56 56),(R Z7150 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z496,Z3881,Z496,Z496⟩,⟨Z1158,Z5691,Z1158,Z1158⟩,⟨Z2209,(R Z6722 u99 99),Z2209,Z2209⟩,⟨(R u121 Z2976 121),Z7287,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4858 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1356 u94 94),Z6018,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2434,(R Z6862 u104 104),Z2434,Z2434⟩,⟨Z3219,(R Z7462 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u1 Z89 1)⟩,⟨Z796,(R Z5144 u56 56),Z796,Z796⟩,⟨(R u91 Z1584 91),Z6270,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2690,Z7037,Z2690,Z2690⟩⟩,⟨⟨Z334,Z3741,Z334,Z334⟩,⟨(R u18 Z1003 18),Z5438,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z6606 u104 104),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2855,(R Z7180 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4741 u8 8) u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1188 85),(R (R Z5770 u36 36) u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2310 101),Z6748,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3067,Z7341,Z3067,Z3067⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z4898 u8 8) u56 56),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1391 91),(R Z6068 u99 99),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2471,Z6879,Z2471,Z2471⟩,⟨Z3263,Z7478,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3488,(R Z7815 u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨Z818,Z5209,Z818,Z818⟩,⟨Z1626,Z6336,Z1626,Z1626⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7065,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z396,Z3791,Z396,Z396⟩,⟨Z1040,Z5500,Z1040,Z1040⟩,⟨(R u101 Z1999 101),(R Z6624 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2910 u104 104),(R (R Z7231 u44 44) u108 108),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z582,(R Z4786 u8 8),Z582,Z582⟩,⟨Z1230,(R Z5853 u56 56),Z1230,Z1230⟩,⟨Z2362,Z6773,Z2362,Z2362⟩,⟨(R u57 Z3118 57),(R (R Z7377 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z710,(R Z4948 u56 56),Z710,Z710⟩,⟨(R u91 Z1425 91),Z6102,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2541,Z6911,Z2541,Z2541⟩,⟨Z3293,(R Z7662 u104 104),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3326,(R (R Z7770 u99 99) u104 104),(R u1 Z8 1)⟩,⟨Z747,(R Z5078 u36 36),Z747,Z747⟩,⟨(R u30 Z1507 30),Z6185,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2618,Z6976,Z2618,Z2618⟩⟩,⟨⟨Z193,Z3593,Z7837,Z193⟩,⟨(R u18 Z894 18),Z5341,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6483,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2800,(R (R (R Z7138 u44 44) u99 99) u108 108),Z2800,Z2800⟩⟩,⟨⟨Z472,Z3841,Z472,Z472⟩,⟨(R u30 (R u18 Z1112 18) 30),Z5633,(R u30 (R u18 Z1112 18) 30),(R u30 (R u18 Z1112 18) 30)⟩,⟨(R u98 Z2148 98),(R (R Z6652 u44 44) u108 108),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2943 121),(R Z7271 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z631,(R (R Z4828 u8 8) u36 36),Z631,Z631⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5996 u99 99),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2395,(R Z6850 u99 99),Z2395,Z2395⟩,⟨Z3192,Z7429,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3382,(R Z7786 u99 99),(R u1 Z37 1)⟩,⟨Z773,(R Z5117 u36 36),Z773,Z773⟩,⟨(R u30 Z1525 30),Z6226,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7013 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R Z296 u69 69),Z3689,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z973 91),(R Z5399 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1885 37),(R Z6590 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2836,(R (R Z7154 u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨Z506,Z3891,Z506,Z506⟩,⟨(R Z1170 u21 21),Z5735,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6728,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2980 121),(R Z7299 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z671,(R (R Z4872 u8 8) u56 56),Z671,Z671⟩,⟨(R u91 Z1378 91),Z6030,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2439,(R (R Z6866 u44 44) u108 108),Z2439,Z2439⟩,⟨Z3236,(R Z7466 u104 104),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3443,(R Z7803 u104 104),(R u1 Z101 1)⟩,⟨(R Z802 u8 8),(R Z5155 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1591 91),Z6282,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2698,(R Z7045 u104 104),Z2698,Z2698⟩⟩,⟨⟨(R Z349 u69 69),Z3747,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1008,(R Z5450 u56 56),Z1008,Z1008⟩,⟨Z1958,(R Z6610 u104 104),Z1958,Z1958⟩,⟨Z2886,Z7184,Z2886,Z2886⟩⟩,⟨⟨(R u91 Z550 91),(R Z4755 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1194,(R (R Z5779 u36 36) u56 56),Z1194,Z1194⟩,⟨(R u101 Z2317 101),(R Z6756 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3076 u44 44),(R Z7365 u99 99),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u30 Z687 30),Z4905,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1396 27),(R (R Z6074 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2485 u104 104),Z6889,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3268,Z7482,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z172,Z3495,(R (R Z7819 u44 44) u108 108),Z172⟩,⟨Z822,Z5219,Z822,Z822⟩,⟨Z1642,(R Z6462 u104 104),Z1642,Z1642⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7075 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z404 u104 104),Z3799,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1072 85),Z5535,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6628 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2926 57),Z7235,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4793 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1235,(R Z5869 u56 56),Z1235,Z1235⟩,⟨Z2368,Z6777,Z2368,Z2368⟩,⟨(R u121 Z3137 121),(R (R Z7381 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z719,(R Z4962 u56 56),Z719,Z719⟩,⟨(R u91 Z1429 91),Z6122,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u18 Z2556 18),Z6920,(R u18 Z2556 18),(R u18 Z2556 18)⟩,⟨Z3301,(R (R Z7668 u44 44) u108 108),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R (R Z7774 u99 99) u104 104),(R u1 Z15 1)⟩,⟨Z754,Z5086,Z754,Z754⟩,⟨(R u30 Z1511 30),(R Z6198 u99 99),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2641 u99 99),(R (R Z7001 u99 99) u104 104),(R Z2641 u99 99),(R Z2641 u99 99)⟩⟩,⟨⟨Z247,Z3604,Z247,Z247⟩,⟨(R u18 Z905 18),(R Z5348 u56 56),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R Z1786 u36 36),(R (R (R Z6573 u44 44) u99 99) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2804,(R Z7142 u99 99),Z2804,Z2804⟩⟩,⟨⟨Z482,Z3860,Z482,Z482⟩,⟨(R u85 Z1124 85),Z5645,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z2161 98),Z6670,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 Z2948 57),(R (R Z7275 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z643,(R Z4838 u8 8),Z643,Z643⟩,⟨Z1307,(R (R Z6004 u44 44) u108 108),Z1307,Z1307⟩,⟨Z2415,(R Z6854 u99 99),Z2415,Z2415⟩,⟨Z3201,(R (R (R Z7454 u44 44) u99 99) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3388,(R Z7790 u99 99),(R u18 (R u1 Z43 1) 18)⟩,⟨Z777,Z5127,Z777,Z777⟩,⟨(R u27 Z1560 27),(R Z6258 u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2677,(R (R Z7017 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z317,Z3694,Z317,Z317⟩,⟨Z985,(R Z5408 u56 56),Z985,Z985⟩,⟨(R u101 Z1891 101),(R Z6598 u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2841,Z7162,Z2841,Z2841⟩⟩,⟨⟨Z510,Z4195,Z510,Z510⟩,⟨(R u85 Z1177 85),Z5745,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z2284 37),(R Z6740 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7305,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z675,(R Z4886 u8 8),Z675,Z675⟩,⟨(R u91 Z1382 91),Z6038,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2449,Z6870,Z2449,Z2449⟩,⟨Z3246,(R (R Z7470 u44 44) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3449,(R Z7807 u104 104),(R u65 Z116 65)⟩,⟨Z806,Z5176,Z806,Z806⟩,⟨(R u91 Z1598 91),(R Z6317 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2706 37),Z7050,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z381,Z3754,Z381,Z381⟩,⟨Z1025,(R Z5460 u56 56),Z1025,Z1025⟩,⟨(R u37 Z1962 37),(R Z6616 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2892,(R Z7194 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u91 Z558 91),(R Z4768 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1203,(R Z5839 u56 56),Z1203,Z1203⟩,⟨Z2332,Z6760,Z2332,Z2332⟩,⟨(R Z3099 u108 108),(R Z7369 u99 99),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4911 u36 36),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1400 27),Z6081,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2490 57),Z6897,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3276,(R (R Z7652 u99 99) u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z177,Z3543,(R (R Z7823 u44 44) u108 108),Z177⟩,⟨Z826,(R (R Z5273 u36 36) u56 56),Z826,Z826⟩,⟨Z1652,(R (R Z6467 u44 44) u108 108),Z1652,Z1652⟩,⟨(R (R Z2774 u38 38) u56 56),Z7079,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3813,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5587,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6632 u44 44) u108 108),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2931 121),(R Z7259 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z602,(R Z4797 u8 8),Z602,Z602⟩,⟨Z1242,Z5953,Z1242,Z1242⟩,⟨Z2376,(R (R Z6786 u44 44) u108 108),Z2376,Z2376⟩,⟨(R u121 Z3144 121),Z7385,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5017 u36 36) u56 56),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1457 30),(R Z6138 u104 104),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R u98 Z2573 98),Z6926,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3307,(R (R Z7672 u44 44) u108 108),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R (R (R Z7778 u44 44) u99 99) u108 108),(R u65 Z21 65)⟩,⟨Z760,Z5095,Z760,Z760⟩,⟨(R u30 Z1515 30),(R (R Z6206 u44 44) u108 108),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2646 u99 99),(R Z7005 u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R Z272 u38 38),Z3642,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u18 Z909 18),Z5357,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1791,(R Z6577 u99 99),Z1791,Z1791⟩,⟨Z2821,(R Z7146 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z486,Z3866,Z486,Z486⟩,⟨(R (R Z1147 u82 82) u94 94),(R Z5659 u56 56),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨Z2170,Z6678,Z2170,Z2170⟩,⟨(R u57 Z2952 57),Z7279,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z654,(R Z4854 u8 8),Z654,Z654⟩,⟨(R u30 (R u18 Z1324 18) 30),Z6013,(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,⟨Z2430,(R Z6858 u104 104),Z2430,Z2430⟩,⟨(R Z3208 u94 94),(R Z7458 u99 99),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3415,(R Z7795 u99 99),(R u65 Z66 65)⟩,⟨Z783,(R Z5138 u36 36),Z783,Z783⟩,⟨(R u27 Z1570 27),(R (R Z6265 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2685,(R (R Z7021 u44 44) u108 108),Z2685,Z2685⟩⟩,⟨⟨(R Z324 u8 8),Z3719,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z995,Z5431,Z995,Z995⟩,⟨(R u101 Z1901 101),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2850,Z7169,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z518 27),(R Z4715 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1183,Z5750,Z1183,Z1183⟩,⟨(R u37 Z2294 37),Z6744,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7337,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u30 Z679 30),(R Z4892 u8 8),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1387 91),Z6055,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2458 u44 44),Z6875,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3258,Z7474,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3470,(R Z7811 u104 104),(R Z139 u99 99)⟩,⟨Z812,Z5191,Z812,Z812⟩,⟨(R u30 Z1618 30),(R (R Z6322 u44 44) u108 108),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R Z2722 u21 21),(R Z7059 u99 99),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z387,Z3763,Z387,Z387⟩,⟨Z1035,(R Z5477 u56 56),Z1035,Z1035⟩,⟨(R u37 Z1972 37),(R Z6620 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2900,Z7199,Z2900,Z2900⟩⟩,⟨⟨Z570,(R Z4773 u8 8),Z570,Z570⟩,⟨(R Z1223 u56 56),(R Z5849 u56 56),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2354 u38 38),Z6767,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3103 u108 108),(R Z7373 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z702,Z4939,Z702,Z702⟩,⟨(R u91 Z1421 91),Z6085,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2523 121),Z6905,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3286 u56 56),(R Z7656 u99 99),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨Z185,Z3550,(R (R Z7827 u44 44) u108 108),Z185⟩,⟨Z830,Z5315,Z830,Z830⟩,⟨(R Z1656 u94 94),Z6472,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7110 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3818,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5601,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R (R Z6640 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),(R Z7263 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4804 u8 8),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1249,Z5962,Z1249,Z1249⟩,⟨Z2380,(R (R Z6822 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3166,Z7392,Z3166,Z3166⟩⟩,⟨⟨Z729,Z5061,Z729,Z729⟩,⟨(R u85 Z1493 85),Z6146,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u98 Z2584 98),(R (R Z6939 u44 44) u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3312,Z7676,Z3312,Z3312⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7683,(R u1 Z5 1)⟩,⟨Z740,Z5075,Z740,Z740⟩,⟨(R u30 Z1504 30),Z6166,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2604,(R Z6973 u99 99),Z2604,Z2604⟩⟩,⟨⟨Z190,Z3577,Z7834,Z190⟩,⟨(R u18 Z884 18),(R Z5323 u56 56),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R u98 Z1758 98),Z6478,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2794,Z7115,Z2794,Z2794⟩⟩,⟨⟨Z455,Z3835,Z455,Z455⟩,⟨(R u30 Z1109 30),(R Z5612 u36 36),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R Z2139 u34 34) u44 44),(R (R Z6648 u44 44) u108 108),(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,⟨(R u121 Z2940 121),(R Z7268 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,(R Z4819 u8 8),Z618,Z618⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5982,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2389,Z6827,Z2389,Z2389⟩,⟨(R u30 Z3178 30),(R Z7426 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3376,(R Z7783 u99 99),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z770,(R Z5111 u56 56),Z770,Z770⟩,⟨(R u30 Z1520 30),Z6214,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2662,(R Z7010 u104 104),Z2662,Z2662⟩⟩,⟨⟨Z293,Z3663,Z293,Z293⟩,⟨(R u91 Z967 91),Z5372,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1881 37),(R Z6584 u99 99),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2831 u56 56),(R Z7151 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z498,Z3883,Z498,Z498⟩,⟨Z1167,(R Z5703 u56 56),Z1167,Z1167⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z6723 u104 104),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2977 121),Z7288,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4861 u8 8) u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1357 u82 82),Z6020,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2435,(R (R Z6863 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3221,(R Z7463 u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u1 Z92 1)⟩,⟨(R Z798 u8 8),Z5146,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1585 91),Z6272,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2691,Z7038,Z2691,Z2691⟩⟩,⟨⟨Z335,Z3742,Z335,Z335⟩,⟨(R u18 Z1004 18),(R Z5439 u56 56),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u101 Z1939 101),(R Z6607 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2856,(R (R Z7181 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z544 91),(R Z4744 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1189 85),(R Z5773 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2311 101),Z6749,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3070,(R (R Z7362 u99 99) u104 104),Z3070,Z3070⟩⟩,⟨⟨Z684,(R (R Z4899 u8 8) u56 56),Z684,Z684⟩,⟨(R u91 Z1392 91),(R Z6070 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2477,Z6881,Z2477,Z2477⟩,⟨Z3264,Z7479,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3489,(R Z7816 u104 104),(R Z165 u36 36)⟩,⟨Z819,Z5211,Z819,Z819⟩,⟨Z1631,Z6337,Z1631,Z1631⟩,⟨(R u101 Z2738 101),Z7066,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z401 u104 104),Z3792,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1041 u82 82),(R Z5503 u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z2000 101),(R Z6625 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2911 u104 104),Z7232,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z586,(R Z4788 u8 8),Z586,Z586⟩,⟨Z1232,(R Z5857 u56 56),Z1232,Z1232⟩,⟨Z2365,Z6774,Z2365,Z2365⟩,⟨(R u57 Z3123 57),(R (R Z7378 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z712,Z4949,Z712,Z712⟩,⟨(R u91 Z1426 91),Z6106,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u18 Z2545 18),Z6912,(R u18 Z2545 18),(R u18 Z2545 18)⟩,⟨Z3294,(R Z7663 u104 104),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R (R Z7771 u99 99) u104 104),(R u1 Z9 1)⟩,⟨Z749,Z5082,Z749,Z749⟩,⟨(R u30 Z1508 30),Z6186,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2619,Z6977,Z2619,Z2619⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3599,Z7840,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u18 Z896 18),(R Z5342 u36 36),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6484,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2801,(R Z7139 u99 99),Z2801,Z2801⟩⟩,⟨⟨Z475,Z3854,Z475,Z475⟩,⟨(R u30 (R u18 Z1113 18) 30),(R Z5634 u56 56),(R u30 (R u18 Z1113 18) 30),(R u30 (R u18 Z1113 18) 30)⟩,⟨Z2150,Z6654,Z2150,Z2150⟩,⟨(R u121 Z2944 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z639,(R (R Z4834 u8 8) u56 56),Z639,Z639⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5998 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2398,(R Z6851 u99 99),Z2398,Z2398⟩,⟨Z3195,Z7431,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3384,(R Z7787 u99 99),(R u18 (R u1 Z38 1) 18)⟩,⟨Z774,Z5122,Z774,Z774⟩,⟨(R u30 Z1526 30),Z6228,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2674,(R Z7014 u104 104),Z2674,Z2674⟩⟩,⟨⟨(R Z297 u69 69),Z3690,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u91 Z977 91),Z5401,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1886 37),(R Z6592 u99 99),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2837,(R (R Z7155 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z507,Z3892,Z507,Z507⟩,⟨(R Z1174 u21 21),Z5736,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2276,Z6731,Z2276,Z2276⟩,⟨(R u121 Z2981 121),(R (R Z7300 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z672,(R (R Z4879 u8 8) u56 56),Z672,Z672⟩,⟨(R u91 Z1379 91),Z6032,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2443,(R (R Z6867 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3239,(R Z7467 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3445,(R Z7804 u104 104),(R u1 Z103 1)⟩,⟨(R Z803 u8 8),(R Z5168 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1592 91),Z6284,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2699,(R (R Z7046 u44 44) u108 108),Z2699,Z2699⟩⟩,⟨⟨(R Z350 u69 69),Z3749,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1009,Z5452,Z1009,Z1009⟩,⟨(R u37 Z1959 37),(R Z6611 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2887,Z7185,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z554 91),(R Z4757 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1199,(R (R Z5783 u36 36) u56 56),Z1199,Z1199⟩,⟨(R u101 Z2320 101),(R (R Z6757 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3089,(R Z7366 u99 99),Z3089,Z3089⟩⟩,⟨⟨(R u30 Z688 30),Z4906,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1397 27),(R (R Z6075 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6892 u99 99),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3270,Z7483,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z174,Z3496,(R (R Z7820 u44 44) u108 108),Z174⟩,⟨Z823,(R Z5243 u56 56),Z823,Z823⟩,⟨Z1649,(R Z6464 u104 104),Z1649,Z1649⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7076,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z405 u104 104),Z3805,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1073 85),(R Z5544 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6629 u44 44) u108 108),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2928 57),Z7236,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z592,(R Z4794 u8 8),Z592,Z592⟩,⟨Z1237,(R Z5870 u56 56),Z1237,Z1237⟩,⟨Z2369,Z6778,Z2369,Z2369⟩,⟨(R u121 Z3138 121),(R (R Z7382 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z720 u94 94),Z4965,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1430 91),Z6124,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u18 Z2559 18),(R Z6923 u99 99),(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3303,(R (R Z7669 u44 44) u108 108),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R (R Z7775 u99 99) u104 104),(R u1 Z16 1)⟩,⟨Z755,Z5089,Z755,Z755⟩,⟨(R u30 Z1512 30),(R Z6199 u99 99),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2642,(R (R (R Z7002 u44 44) u99 99) u108 108),Z2642,Z2642⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3613,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u18 Z906 18),Z5350,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R Z1787 u36 36),(R (R (R Z6574 u44 44) u99 99) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2805,(R Z7143 u99 99),Z2805,Z2805⟩⟩,⟨⟨Z483,Z3861,Z483,Z483⟩,⟨(R u85 Z1125 85),(R Z5648 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2162,Z6672,Z2162,Z2162⟩,⟨(R u57 Z2949 57),(R (R Z7276 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z645,(R (R Z4845 u8 8) u56 56),Z645,Z645⟩,⟨(R u30 (R u18 Z1318 18) 30),Z6006,(R u30 (R u18 Z1318 18) 30),(R u30 (R u18 Z1318 18) 30)⟩,⟨Z2418,(R Z6855 u99 99),Z2418,Z2418⟩,⟨Z3205,(R Z7455 u99 99),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3390,(R Z7791 u99 99),(R u65 Z62 65)⟩,⟨Z778,Z5131,Z778,Z778⟩,⟨(R u27 Z1564 27),(R Z6260 u99 99),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2678,(R (R Z7018 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨(R Z321 u8 8),Z3696,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z989,(R Z5412 u56 56),Z989,Z989⟩,⟨(R u101 Z1892 101),(R Z6599 u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2843,Z7163,Z2843,Z2843⟩⟩,⟨⟨Z511,(R Z4355 u56 56),Z511,Z511⟩,⟨(R u85 Z1178 85),(R Z5747 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z2285 37),(R (R Z6741 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7334 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z676,(R Z4887 u8 8),Z676,Z676⟩,⟨(R u91 Z1383 91),Z6040,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2450,Z6871,Z2450,Z2450⟩,⟨Z3247,(R (R Z7471 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R Z7808 u104 104),(R u65 Z117 65)⟩,⟨Z809,Z5178,Z809,Z809⟩,⟨Z1606,(R Z6318 u104 104),Z1606,Z1606⟩,⟨(R u37 Z2708 37),Z7051,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z382,Z3756,Z382,Z382⟩,⟨Z1032,Z5462,Z1032,Z1032⟩,⟨(R u37 Z1969 37),(R Z6617 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2894,(R (R Z7195 u44 44) u108 108),Z2894,Z2894⟩⟩,⟨⟨Z560,(R Z4769 u8 8),Z560,Z560⟩,⟨Z1206,(R Z5843 u56 56),Z1206,Z1206⟩,⟨(R Z2350 u38 38),Z6761,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3100,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z698,Z4914,Z698,Z698⟩,⟨(R u27 Z1402 27),Z6082,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2499 57),Z6898,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3277,(R (R (R Z7653 u44 44) u99 99) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z180,Z3545,(R (R Z7824 u44 44) u108 108),Z180⟩,⟨Z827,(R Z5294 u56 56),Z827,Z827⟩,⟨(R Z1653 u94 94),(R (R Z6468 u44 44) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7080,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3814,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5591,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2064,(R (R Z6634 u44 44) u108 108),Z2064,Z2064⟩,⟨(R u121 Z2932 121),(R Z7260 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z603,(R Z4798 u8 8),Z603,Z603⟩,⟨Z1244,Z5954,Z1244,Z1244⟩,⟨Z2377,Z6790,Z2377,Z2377⟩,⟨(R u121 Z3150 121),Z7386,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,(R Z5038 u56 56),Z724,Z724⟩,⟨(R Z1473 u21 21),(R Z6140 u104 104),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2578,Z6928,Z2578,Z2578⟩,⟨Z3308,Z7673,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R (R (R Z7779 u44 44) u99 99) u108 108),(R u65 Z22 65)⟩,⟨Z761,(R Z5098 u56 56),Z761,Z761⟩,⟨(R u30 Z1516 30),(R (R Z6208 u44 44) u108 108),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2647,(R Z7006 u99 99),Z2647,Z2647⟩⟩,⟨⟨Z284,Z3644,Z284,Z284⟩,⟨(R u27 Z941 27),Z5361,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z1860 98),(R Z6578 u99 99),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2824,(R Z7147 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z489,Z3868,Z489,Z489⟩,⟨Z1148,Z5661,Z1148,Z1148⟩,⟨Z2181,Z6692,Z2181,Z2181⟩,⟨(R u121 Z2973 121),Z7280,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z656,(R (R Z4855 u8 8) u56 56),Z656,Z656⟩,⟨(R u30 (R u18 Z1325 18) 30),Z6014,(R u30 (R u18 Z1325 18) 30),(R u30 (R u18 Z1325 18) 30)⟩,⟨Z2431,(R Z6859 u104 104),Z2431,Z2431⟩,⟨(R Z3209 u94 94),(R Z7459 u99 99),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3417,(R Z7796 u99 99),(R u98 (R u65 Z68 65) 98)⟩,⟨Z784,Z5140,Z784,Z784⟩,⟨(R u27 Z1571 27),(R (R Z6266 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2686,Z7024,Z2686,Z2686⟩⟩,⟨⟨Z326,Z3721,Z326,Z326⟩,⟨(R u18 Z1000 18),Z5432,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2852,Z7173,Z2852,Z2852⟩⟩,⟨⟨(R u27 Z522 27),(R Z4733 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1184,Z5751,Z1184,Z1184⟩,⟨Z2299,Z6745,Z2299,Z2299⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7338,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z680,(R (R Z4894 u8 8) u56 56),Z680,Z680⟩,⟨(R u91 Z1388 91),Z6056,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2460 u44 44),Z6876,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3259,Z7475,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z141,Z3472,(R Z7812 u104 104),Z141⟩,⟨Z815,Z5192,Z815,Z815⟩,⟨(R u30 Z1620 30),(R (R Z6324 u44 44) u108 108),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u101 Z2729 101),(R Z7060 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z390,Z3786,Z390,Z390⟩,⟨(R Z1036 u82 82),(R Z5484 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1973 37),(R Z6621 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2903,Z7200,Z2903,Z2903⟩⟩,⟨⟨Z576,(R Z4777 u8 8),Z576,Z576⟩,⟨(R (R Z1224 u8 8) u56 56),Z5850,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2355 u38 38),(R Z6770 u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3106 57),(R Z7374 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z704,Z4940,Z704,Z704⟩,⟨(R u91 Z1422 91),Z6086,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2525 121),(R Z6908 u99 99),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3288 u56 56),(R Z7657 u99 99),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z186,Z3551,(R (R Z7828 u44 44) u108 108),Z186⟩,⟨(R u18 (R u1 Z833 1) 18),Z5316,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1658 u94 94),Z6473,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2784,(R (R Z7111 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1095,Z5603,Z1095,Z1095⟩,⟨(R u121 Z2096 121),(R (R Z6642 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2936 121),(R Z7264 u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4808 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1250,Z5965,Z1250,Z1250⟩,⟨Z2381,Z6823,Z2381,Z2381⟩,⟨(R u30 Z3168 30),Z7393,(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨Z732,Z5062,Z732,Z732⟩,⟨(R Z1496 u94 94),Z6150,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2589 u82 82),Z6940,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3313,Z7678,Z3313,Z3313⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,Z7685,(R u1 Z6 1)⟩,⟨Z742,Z5076,Z742,Z742⟩,⟨(R u30 Z1505 30),Z6170,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2606,(R Z6974 u104 104),Z2606,Z2606⟩⟩,⟨⟨Z191,Z3578,Z7835,Z191⟩,⟨(R u18 Z885 18),Z5333,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6481,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2796,Z7116,Z2796,Z2796⟩⟩,⟨⟨Z459,Z3839,Z459,Z459⟩,⟨(R u30 Z1110 30),(R (R Z5613 u36 36) u56 56),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R (R Z2141 u34 34) u44 44),(R (R Z6649 u44 44) u108 108),(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,⟨(R u121 Z2941 121),(R Z7269 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z621,(R Z4826 u8 8),Z621,Z621⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5984,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2392,(R (R Z6848 u99 99) u104 104),Z2392,Z2392⟩,⟨Z3186,(R (R Z7427 u44 44) u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z35,Z3378,(R Z7784 u99 99),Z35⟩,⟨Z771,Z5115,Z771,Z771⟩,⟨(R u30 Z1521 30),Z6218,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7011 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R Z294 u69 69),Z3666,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z970 91),(R (R Z5378 u36 36) u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1882 37),(R Z6586 u99 99),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2833,(R (R Z7152 u44 44) u108 108),Z2833,Z2833⟩⟩,⟨⟨Z500,Z3884,Z500,Z500⟩,⟨Z1168,Z5730,Z1168,Z1168⟩,⟨(R Z2219 u108 108),(R (R Z6724 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2978 121),Z7290,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R (R Z4864 u8 8) u36 36) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1358 u82 82) u94 94),Z6022,(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨Z2437,(R (R Z6864 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3233,(R Z7464 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3437,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u1 Z99 1)⟩,⟨(R Z799 u8 8),(R Z5150 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1586 91),Z6278,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2692,Z7041,Z2692,Z2692⟩⟩,⟨⟨(R Z347 u69 69),Z3743,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u18 Z1005 18),Z5441,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u101 Z1940 101),(R Z6608 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2857,Z7182,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4747 u8 8) u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1190 85),(R Z5774 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2313 101),Z6752,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3074,(R (R (R Z7363 u44 44) u99 99) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u30 Z685 30),(R (R Z4900 u8 8) u56 56),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1393 91),(R Z6071 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6882,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3265,Z7480,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3491,(R Z7817 u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨Z820,Z5213,Z820,Z820⟩,⟨Z1640,(R Z6458 u99 99),Z1640,Z1640⟩,⟨(R u101 Z2740 101),(R Z7073 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z402 u104 104),Z3794,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1069 85),(R Z5504 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z6626 u104 104),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u57 Z2917 57),Z7233,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4789 u8 8) u36 36),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1233,(R Z5858 u56 56),Z1233,Z1233⟩,⟨Z2366,Z6775,Z2366,Z2366⟩,⟨(R u121 Z3132 121),(R (R Z7379 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z715,Z4950,Z715,Z715⟩,⟨(R u91 Z1427 91),Z6108,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u18 Z2548 18),Z6913,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3297,(R Z7664 u104 104),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3337,(R (R Z7772 u99 99) u104 104),(R u1 Z10 1)⟩,⟨Z751,Z5083,Z751,Z751⟩,⟨(R u30 Z1509 30),Z6188,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2621,Z6978,Z2621,Z2621⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3602,Z7843,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u18 Z898 18),Z5345,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z6570 u99 99) u104 104),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2802,(R Z7140 u99 99),Z2802,Z2802⟩⟩,⟨⟨Z480,Z3858,Z480,Z480⟩,⟨(R u18 Z1114 18),Z5636,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u98 Z2152 98),Z6656,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2945 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z640,(R Z4836 u8 8),Z640,Z640⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5999 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2401,(R Z6852 u99 99),Z2401,Z2401⟩,⟨Z3196,Z7432,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R Z7788 u99 99),(R u1 Z40 1)⟩,⟨Z775,(R Z5123 u56 56),Z775,Z775⟩,⟨(R u27 Z1558 27),Z6246,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2675,(R Z7015 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R Z298 u69 69),Z3691,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z980 91),Z5402,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6594 u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2839,(R (R Z7156 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z508,(R (R Z4033 u8 8) u56 56),Z508,Z508⟩,⟨(R u85 Z1175 85),Z5737,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z2278 37),Z6732,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),Z7301,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z673,(R Z4884 u8 8),Z673,Z673⟩,⟨(R u91 Z1380 91),Z6034,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2444,(R (R Z6868 u44 44) u108 108),Z2444,Z2444⟩,⟨Z3240,(R (R Z7468 u44 44) u108 108),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3446,(R Z7805 u104 104),(R u1 Z104 1)⟩,⟨Z804,Z5173,Z804,Z804⟩,⟨(R u91 Z1596 91),(R Z6313 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2700,Z7047,Z2700,Z2700⟩⟩,⟨⟨(R Z352 u69 69),Z3750,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1021,(R Z5454 u36 36),Z1021,Z1021⟩,⟨(R u37 Z1960 37),(R Z6612 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2889,Z7186,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4764 u8 8) u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1201,(R Z5813 u56 56),Z1201,Z1201⟩,⟨(R u101 Z2322 101),Z6758,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3093,(R Z7367 u99 99),Z3093,Z3093⟩⟩,⟨⟨Z689,Z4908,Z689,Z689⟩,⟨(R u27 Z1398 27),(R (R Z6076 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6893 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3271,Z7484,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z175,Z3539,(R (R Z7821 u44 44) u108 108),Z175⟩,⟨Z824,Z5261,Z824,Z824⟩,⟨Z1650,(R (R Z6465 u44 44) u108 108),Z1650,Z1650⟩,⟨Z2753,Z7077,Z2753,Z2753⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨(R u85 Z1077 85),Z5567,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6630 u44 44) u108 108),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),(R (R Z7257 u99 99) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z593,(R (R Z4795 u8 8) u56 56),Z593,Z593⟩,⟨Z1238,(R Z5871 u56 56),Z1238,Z1238⟩,⟨Z2371,(R Z6784 u99 99),Z2371,Z2371⟩,⟨(R u121 Z3142 121),Z7383,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4987 u56 56),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1447,(R Z6134 u99 99),Z1447,Z1447⟩,⟨Z2568,(R Z6924 u104 104),Z2568,Z2568⟩,⟨Z3304,(R (R Z7670 u44 44) u108 108),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R (R (R Z7776 u44 44) u99 99) u108 108),(R u1 Z18 1)⟩,⟨Z758,Z5090,Z758,Z758⟩,⟨(R u30 Z1513 30),(R Z6202 u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2644 u99 99),(R Z7003 u99 99),(R Z2644 u99 99),(R Z2644 u99 99)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3614,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u18 Z907 18),Z5351,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R Z1788 u36 36),(R (R (R Z6575 u44 44) u99 99) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,(R Z7144 u99 99),Z2806,Z2806⟩⟩,⟨⟨Z484,Z3863,Z484,Z484⟩,⟨(R u85 Z1131 85),(R Z5649 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u98 Z2163 98),Z6674,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2950 57),(R (R Z7277 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z647,(R Z4847 u8 8),Z647,Z647⟩,⟨(R u18 Z1321 18),Z6010,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2424,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2424,Z2424⟩,⟨(R Z3206 u94 94),(R Z7456 u99 99),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,(R Z7793 u99 99),(R u65 Z63 65)⟩,⟨Z780,(R Z5134 u56 56),Z780,Z780⟩,⟨(R u27 Z1565 27),(R Z6262 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2680,(R (R Z7019 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R Z322 u8 8),Z3708,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u18 Z990 18),Z5415,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u101 Z1895 101),(R Z6600 u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2845,Z7167,Z2845,Z2845⟩⟩,⟨⟨Z512,Z4363,Z512,Z512⟩,⟨Z1180,(R Z5748 u56 56),Z1180,Z1180⟩,⟨(R u37 Z2290 37),Z6742,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7335 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4888 u8 8),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1384 91),Z6053,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2451,Z6872,Z2451,Z2451⟩,⟨Z3251,(R (R Z7472 u44 44) u108 108),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R Z7809 u104 104),(R u65 Z125 65)⟩,⟨Z810,(R Z5188 u56 56),Z810,Z810⟩,⟨(R u30 Z1608 30),(R Z6319 u104 104),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u37 Z2712 37),Z7052,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z384,Z3758,Z384,Z384⟩,⟨Z1033,(R (R Z5469 u36 36) u56 56),Z1033,Z1033⟩,⟨(R u37 Z1970 37),(R Z6618 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2896,Z7196,Z2896,Z2896⟩⟩,⟨⟨Z565,(R Z4771 u8 8),Z565,Z565⟩,⟨Z1212,(R Z5847 u56 56),Z1212,Z1212⟩,⟨(R Z2351 u38 38),Z6762,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3101 u108 108),(R Z7371 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z699,Z4922,Z699,Z699⟩,⟨(R u27 Z1403 27),Z6083,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2516 121),Z6901,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3280,(R Z7654 u99 99),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z182,Z3546,(R (R Z7825 u44 44) u108 108),Z182⟩,⟨Z828,(R Z5309 u56 56),Z828,Z828⟩,⟨(R Z1654 u94 94),Z6469,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7081,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3816,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5594 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u57 Z2067 57),(R (R Z6635 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2933 121),(R Z7261 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z605,(R Z4800 u8 8),Z605,Z605⟩,⟨Z1247,Z5958,Z1247,Z1247⟩,⟨Z2378,(R Z6820 u99 99),Z2378,Z2378⟩,⟨Z3155,Z7388,Z3155,Z3155⟩⟩,⟨⟨Z726,(R Z5053 u56 56),Z726,Z726⟩,⟨(R u85 Z1487 85),(R (R Z6142 u44 44) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u98 Z2579 98),(R Z6937 u99 99),(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3310,Z7674,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R (R (R Z7780 u44 44) u99 99) u108 108),(R u65 Z25 65)⟩,⟨Z764,Z5099,Z764,Z764⟩,⟨(R u30 Z1517 30),Z6209,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2649,(R Z7007 u99 99),Z2649,Z2649⟩⟩,⟨⟨Z285,Z3645,Z285,Z285⟩,⟨(R u27 Z945 27),Z5366,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z6579 u99 99),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R Z2827 u56 56),(R Z7148 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z492,Z3875,Z492,Z492⟩,⟨Z1154,(R (R Z5668 u36 36) u56 56),Z1154,Z1154⟩,⟨Z2188,Z6693,Z2188,Z2188⟩,⟨(R u121 Z2974 121),Z7281,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z660,(R Z4856 u8 8),Z660,Z660⟩,⟨(R (R Z1354 u82 82) u94 94),Z6015,(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2432,(R Z6860 u104 104),Z2432,Z2432⟩,⟨(R Z3210 u94 94),(R Z7460 u99 99),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3420,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u98 (R u65 Z70 65) 98)⟩,⟨Z787,Z5141,Z787,Z787⟩,⟨(R u27 Z1572 27),(R (R Z6267 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2688,Z7027,Z2688,Z2688⟩⟩,⟨⟨Z331,Z3722,Z331,Z331⟩,⟨(R u18 Z1001 18),(R Z5433 u36 36),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2853,Z7176,Z2853,Z2853⟩⟩,⟨⟨(R u27 Z524 27),(R Z4736 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1186 85),Z5752,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2304 101),Z6746,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7339,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u30 Z681 30),(R Z4895 u8 8),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1389 91),(R Z6065 u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2464,Z6877,Z2464,Z2464⟩,⟨Z3260,Z7476,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3473,(R Z7813 u104 104),(R Z162 u8 8)⟩,⟨Z816,Z5195,Z816,Z816⟩,⟨(R u30 Z1621 30),Z6325,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u101 Z2732 101),(R (R Z7061 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z391,Z3787,Z391,Z391⟩,⟨(R Z1037 u82 82),(R Z5490 u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 Z1974 37),(R Z6622 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2908 u104 104),(R Z7229 u99 99),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z577,(R (R Z4780 u8 8) u56 56),Z577,Z577⟩,⟨(R (R Z1225 u8 8) u56 56),Z5851,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2356,(R Z6771 u104 104),Z2356,Z2356⟩,⟨(R u57 Z3111 57),(R Z7375 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z706,Z4941,Z706,Z706⟩,⟨(R u91 Z1423 91),Z6094,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2529 121),(R Z6909 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3291,(R Z7658 u99 99),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z187,Z3572,(R (R Z7829 u44 44) u108 108),Z187⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z5317 u36 36),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6474,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2786,Z7112,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z443 65),Z3824,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u30 (R u18 Z1106 18) 30),(R Z5604 u56 56),(R u30 (R u18 Z1106 18) 30),(R u30 (R u18 Z1106 18) 30)⟩,⟨(R u121 Z2106 121),(R (R Z6644 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2937 121),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4809 u8 8) u56 56),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1251,Z5966,Z1251,Z1251⟩,⟨Z2382,Z6824,Z2382,Z2382⟩,⟨Z3172,Z7395,Z3172,Z3172⟩⟩,⟨⟨Z733,(R Z5069 u56 56),Z733,Z733⟩,⟨(R u30 Z1501 30),Z6154,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2594,Z6942,Z2594,Z2594⟩,⟨Z3314,Z7679,Z3314,Z3314⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38776 ok38776)
