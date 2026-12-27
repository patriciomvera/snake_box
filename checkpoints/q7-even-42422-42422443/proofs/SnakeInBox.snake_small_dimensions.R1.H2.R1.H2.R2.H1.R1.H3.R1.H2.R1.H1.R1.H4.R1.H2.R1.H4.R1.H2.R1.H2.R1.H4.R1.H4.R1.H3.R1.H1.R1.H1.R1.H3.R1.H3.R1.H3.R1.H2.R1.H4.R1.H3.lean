import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s26968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136355549151352) (lf 57349) (lf 57349)) (node (lf 1450159) (lf 1112518865231642718) (lf 1450159) (lf 1450159)) (node (lf 6510272537) (lf 8781695136252470034526) (lf 6510272537) (lf 6510272537)) (lf 2023639)) (node (node (lf 1237139) (lf 1144024267790204968) (lf 1237139) (lf 1237139)) (node (lf 4362543157) (lf 6493974574551758274586) (lf 4362543157) (lf 4362543157)) (lf 9371954918370892693662) (lf 9445881521099733975230)) (node (node (lf 51131384602653) (lf 1144052859924365436) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953575583) (lf 8707755003485306273824) (lf 12953575583) (lf 12953575583)) (lf 9076870068535266394278) (lf 3391797)) (node (node (lf 12081004712) (lf 1112519961656279088) (lf 12081004712) (lf 12081004712)) (node (lf 15638012041) (lf 999902477678149692) (lf 15638012041) (lf 15638012041)) (lf 132507192090799) (lf 3539315))) (node (node (node (lf 10134560903) (lf 9150359763266782461976) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381430824) (lf 6936696422425988169736) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 14967070931) (lf 16980599019)) (node (node (lf 116560313417874) (lf 1117024660526923820) (lf 116560313417874) (lf 116560313417874)) (node (lf 1531963) (lf 9445525683944693301274) (lf 1531963) (lf 1531963)) (lf 53332555735073) (lf 141304359002361)) (node (node (lf 10551960982613777399830) (lf 1071955126732570632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 96718788228421268288241712) (lf 8781650066171335786528) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 132506789388489) (lf 3547567)) (node (node (lf 57727649128487) (lf 1062952878165819452) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 8781713131959281877052) (lf 1695823) (lf 1695823)) (lf 141303419363561) (lf 3309953))) (node (node (node (lf 92919001325703) (lf 9298122867041077215256) (lf 92919001325703) (lf 92919001325703)) (node (lf 1532083) (lf 9445525674049088651272) (lf 1532083) (lf 1532083)) (lf 121510733455517) (lf 68726792364093)) (node (node (lf 2214797321) (lf 1117024661869101120) (lf 2214797321) (lf 2214797321)) (node (lf 68723839311931) (lf 1044919782925271066) (lf 68723839311931) (lf 68723839311931)) (lf 7181492323) (lf 3318163)) (node (node (lf 18144022470681) (lf 792721503333777440) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602264933595545776) (lf 8560181059691454447664) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15906726115) (lf 3293521)) (node (node (lf 15637881001) (lf 1071965570952183878) (lf 15637881001) (lf 15637881001)) (node (lf 184724396580942) (lf 8781650087062056714310) (lf 184724396580942) (lf 184724396580942)) (lf 2007267) (lf 837755302262030364))) (node (node (node (lf 147337511141380) (lf 1117002669220626460) (lf 147337511141380) (lf 147337511141380)) (node (lf 1515699) (lf 999873890375827464) (lf 1515699) (lf 1515699)) (lf 69825498701915) (lf 9445872513900345000124)) (node (node (lf 10404369013426366930962) (lf 9150593983432754987092) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103915996946589) (lf 8560081971703559094304) (lf 103915996946589) (lf 103915996946589)) (lf 16443613413) (lf 3162395)) (node (node (lf 123705863938201) (lf 1071955128343183392) (lf 123705863938201) (lf 123705863938201)) (node (lf 15302557900) (lf 8781650074967428808752) (lf 15302557900) (lf 15302557900)) (lf 139104127639781) (lf 3424613)) (node (node (lf 7315365933) (lf 130849266335795) (lf 7315365933) (lf 7315365933)) (node (lf 1810645) (lf 1071984262045827152) (lf 1810645) (lf 1810645)) (lf 8389566517) (lf 131953476108340)))) (node (node (node (node (lf 548871) (lf 7822122132363240767512) (lf 548871) (lf 548871)) (node (lf 1433767) (lf 5903651732698609958920) (lf 1433767) (lf 1433767)) (node (lf 8120868889) (lf 8781713156148537688168) (lf 8120868889) (lf 8120868889)) (lf 141303956185273)) (node (node (lf 14161207443) (lf 9150548923247225389096) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 8117288053041151606810) (lf 4362543129) (lf 4362543129)) (lf 53332690051153) (lf 70927023841401)) (node (node (lf 121506840682651) (lf 806241099449761800) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325179) (lf 999887084515360800) (lf 17114325179) (lf 17114325179)) (lf 1908841) (lf 3424567)) (node (node (lf 125356406571176) (lf 1112497972228702268) (lf 125356406571176) (lf 125356406571176)) (node (lf 876635) (lf 1153024867290447932) (lf 876635) (lf 876635)) (lf 140203907735727) (lf 3187075))) (node (node (node (lf 1368199) (lf 1080969473886257176) (lf 1368199) (lf 1368199)) (node (lf 97318524493969) (lf 8191075019440519381000) (lf 97318524493969) (lf 97318524493969)) (lf 16846119067) (lf 17114816731)) (node (node (lf 2080563219) (lf 1144024268192858158) (lf 2080563219) (lf 2080563219)) (node (lf 12819341499) (lf 8191201130125690634266) (lf 12819341499) (lf 12819341499)) (lf 8657838113) (lf 141304224751841)) (node (node (lf 122606352326811) (lf 806241100657721370) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197744817) (lf 8781713116566119088160) (lf 141300197744817) (lf 141300197744817)) (lf 136905372803273) (lf 3260743)) (node (node (lf 57728185999369) (lf 1153024870713393212) (lf 57728185999369) (lf 57728185999369)) (node (lf 6375989319) (lf 999907975236288582) (lf 6375989319) (lf 6375989319)) (lf 132507057856689) (lf 131953878130746))) (node (node (node (lf 110511187435657) (lf 1117024659184746520) (lf 110511187435657) (lf 110511187435657)) (node (lf 11363716799950966136882) (lf 8191201120230085984264) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 123709890928797) (lf 141304224768189)) (node (node (lf 10268893321) (lf 131955758268502) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311925) (lf 8191345245313766752282) (lf 68723839311925) (lf 68723839311925)) (lf 128658297356515) (lf 3178761)) (node (node (lf 10625612834976808796184) (lf 1112497970349654048) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9445602263833815416992) (lf 990888681219424304) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16846282987) (lf 3195229)) (node (node (lf 128105521160329) (lf 120954265763920) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698586323) (lf 9445795924111591833670) (lf 14698586323) (lf 14698586323)) (lf 2023635) (lf 963856091828633628))) (node (node (node (lf 95668115996806) (lf 1080981568782778396) (lf 95668115996806) (lf 95668115996806)) (node (lf 2023609) (lf 1152996279988125704) (lf 2023609) (lf 2023609)) (lf 105784551419033653416149022) (lf 2089087)) (node (node (lf 981871590655615122) (lf 9150593984532266614870) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9298023808194401697964) (lf 7305757417884556427296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 57731273482311) (lf 3211553)) (node (node (lf 123708011454617) (lf 891811144321777712) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027736546106338197510) (lf 9445777897618454413360) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9298240007368016167084) (lf 3309929)) (node (node (lf 1548461) (lf 140746078945331) (lf 1548461) (lf 1548461)) (node (lf 122609976631495) (lf 1153052355081388112) (lf 122609976631495) (lf 122609976631495)) (lf 16712114389) (lf 131953878761530)))) (node (node (node (node (lf 73733) (lf 1080950782188306456) (lf 73733) (lf 73733)) (node (lf 16040583343) (lf 693629114774667272) (lf 16040583343) (lf 16040583343)) (lf 6376104027) (lf 1121531563521933496)) (node (node (lf 12147990675) (lf 131954818514988) (lf 12147990675) (lf 12147990675)) (node (lf 12416622745) (lf 8781370839695903424538) (lf 12416622745) (lf 12416622745)) (lf 8657838175) (lf 70927023808577)) (node (node (lf 12684894365) (lf 1112497968739041288) (lf 12684894365) (lf 12684894365)) (node (lf 1581121) (lf 1153009474127659040) (lf 1581121) (lf 1581121)) (lf 1621353597059760168) (lf 3522875)) (node (node (lf 11745435815) (lf 135802303152188) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 8781641074365243818044) (lf 1925325) (lf 1925325)) (lf 9372026984762366017710) (lf 3416479))) (node (node (node (lf 1122313) (lf 8265096191712208519192) (lf 1122313) (lf 1122313)) (node (lf 7084346957107568115856) (lf 6936768480020026228744) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12839366271999406669852) (lf 9372081034554964132026)) (node (node (lf 14429659287) (lf 1080987068354265146) (lf 14429659287) (lf 14429659287)) (node (lf 16845873339) (lf 9445579727140221845530) (lf 16845873339) (lf 16845873339)) (lf 141302345490593) (lf 141303956250817)) (node (node (lf 122608365609119) (lf 98416626106394) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557105825) (lf 8191201142220318539824) (lf 106115557105825) (lf 106115557105825)) (lf 9150634525732254580904) (lf 3195211)) (node (node (lf 15637749927) (lf 108859637760070) (lf 15637749927) (lf 15637749927)) (node (lf 16040714439) (lf 1153030364848586822) (lf 16040714439) (lf 16040714439)) (lf 1085498367919587504) (lf 702645114417414168))) (node (node (node (lf 900803498022609030) (lf 1080958479038251036) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1515701) (lf 9445579717244617195528) (lf 1515701) (lf 1515701)) (lf 139103053652125) (lf 141304224653533)) (node (node (lf 12416393353) (lf 131956832010342) (lf 12416393353) (lf 12416393353)) (node (lf 103916399665309) (lf 8707863086577828479002) (lf 103916399665309) (lf 103916399665309)) (lf 15638241507) (lf 3326217)) (node (node (lf 88521357631641) (lf 135800424103968) (lf 88521357631641) (lf 88521357631641)) (node (lf 14295867593) (lf 1071953475720052784) (lf 14295867593) (lf 14295867593)) (lf 1941613) (lf 3342685)) (node (node (lf 15704899756) (lf 122053777408080) (lf 15704899756) (lf 15704899756)) (node (lf 981902380739747986) (lf 1062970465587003472) (lf 981902380739747986) (lf 981902380739747986)) (lf 2056371) (lf 963857191340261406))) (node (node (node (lf 113261375897734) (lf 963880282023968798) (lf 113261375897734) (lf 113261375897734)) (node (lf 1564839) (lf 8781641045777941495816) (lf 1564839) (lf 1564839)) (lf 123710025195679) (lf 115457138711701987074490430)) (node (node (lf 1286173) (lf 1144046261109768278) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 8560136014899087638560) (lf 4362592315) (lf 4362592315)) (lf 108203214782563297027211302) (lf 3375401)) (node (node (lf 8265006124671624773784) (lf 990890336124108848) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1035945575865450695) (lf 891816085681651772) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 9298240007367613317292) (lf 3260781)) (node (node (lf 15906250925) (lf 999920069864292403) (lf 15906250925) (lf 15906250925)) (node (lf 1108007568553951382) (lf 9445732885811436437596) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443547861) (lf 117661167124566)))) (node (node (node (node (lf 4764803079) (lf 9150341748868272947224) (lf 4764803079) (lf 4764803079)) (node (lf 11215908654132681343016) (lf 8707556831907562078216) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14967087323) (lf 8389615675)) (node (node (lf 14295670941) (lf 1080981569856520236) (lf 14295670941) (lf 14295670941)) (node (lf 12416524441) (lf 8117360110635189665818) (lf 12416524441) (lf 12416524441)) (lf 6510321745) (lf 70926889394241)) (node (node (lf 990895282853224602) (lf 999897532694511624) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738221944865) (lf 8781641058972081029152) (lf 35738221944865) (lf 35738221944865)) (lf 128108608659625) (lf 3375425)) (node (node (lf 15503581351) (lf 999902483382517820) (lf 15503581351) (lf 15503581351)) (node (lf 128657491869900) (lf 8781650081564498575420) (lf 128657491869900) (lf 128657491869900)) (lf 9372022478413690945710) (lf 3383707))) (node (node (node (lf 9740061028098481635332) (lf 9371900836136794882072) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8855301943827363070096) (lf 8191147077034557440008) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 123709890978005) (lf 70926889492573)) (node (node (lf 14429708439) (lf 8265105220901695832128) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 8707755000186771390490) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1153045214564941984) (lf 9482770506747171569856)) (node (node (lf 14966579351) (lf 1071955127940530202) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 9445579739234849751088) (lf 141300197695665) (lf 141300197695665)) (lf 7315742819) (lf 3178833)) (node (node (lf 12416589993) (lf 1112511167039520838) (lf 12416589993) (lf 12416589993)) (node (lf 1958095) (lf 8781641079862801956934) (lf 1958095) (lf 1958095)) (lf 1007733) (lf 1116976280136253464))) (node (node (node (lf 3020136453) (lf 9298023790048298139676) (lf 3020136453) (lf 3020136453)) (node (lf 516153) (lf 8707754990291166740488) (lf 516153) (lf 516153)) (lf 9298167940976811278492) (lf 139104664395965)) (node (node (lf 32437673631771) (lf 8265105231896812109908) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472885) (lf 7305703374689027883040) (lf 139101174472885) (lf 139101174472885)) (lf 15906709733) (lf 3260685)) (node (node (lf 88521357598865) (lf 1112510064977739808) (lf 88521357598865) (lf 88521357598865)) (node (lf 125358554317000) (lf 8707854091473201627184) (lf 125358554317000) (lf 125358554317000)) (lf 1639370194860933164) (lf 3277151)) (node (node (lf 1417261) (lf 129749620490291) (lf 1417261) (lf 1417261)) (node (lf 14832804051) (lf 1062971565098647632) (lf 14832804051) (lf 14832804051)) (lf 8389599349) (lf 864790094165835828))) (node (node (node (lf 97317584773257) (lf 1080987066475216926) (lf 97317584773257) (lf 97317584773257)) (node (lf 2023591) (lf 8781650052977196253192) (lf 2023591) (lf 2023591)) (lf 9371954918371161194702) (lf 141304358887615)) (node (node (lf 4093878299) (lf 9298276029010826690656) (lf 4093878299) (lf 4093878299)) (node (lf 4228341807) (lf 891800692518862880) (lf 4228341807) (lf 4228341807)) (lf 128108608413863) (lf 3178801)) (node (node (lf 12148121769) (lf 1112516663121346608) (lf 12148121769) (lf 12148121769)) (node (lf 1035945575865442438) (lf 8707755018878469062716) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 13503516619794991923246) (lf 3285391)) (node (node (lf 1360121175547961382) (lf 1112518865097424988) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 6510272597) (lf 8781713149551467921500) (lf 6510272597) (lf 6510272597)) (lf 974951) (lf 1117015862554853472))))) (node (node (node (node (node (lf 155653) (lf 138554572406908) (lf 155653) (lf 155653)) (node (lf 16040468655) (lf 1153057309192093790) (lf 16040468655) (lf 16040468655)) (node (lf 8120885273) (lf 8781713150650979549278) (lf 8120885273) (lf 8120885273)) (lf 2039929)) (node (node (lf 1269907) (lf 7896161319033439420456) (lf 1269907) (lf 1269907)) (node (lf 3825639449) (lf 6936696432321592819738) (lf 3825639449) (lf 3825639449)) (lf 9371950412022486253726) (lf 9445881518900173848766)) (node (node (lf 6241624093) (lf 806229004821676040) (lf 6241624093) (lf 6241624093)) (node (lf 17114341567) (lf 8781541979780278698016) (lf 17114341567) (lf 17114341567)) (lf 9076843046387410583718) (lf 3424565)) (node (node (lf 15302230184) (lf 1153018270220443696) (lf 15302230184) (lf 15302230184)) (node (lf 127556839325832) (lf 1044938474622943292) (lf 127556839325832) (lf 127556839325832)) (lf 140203907735783) (lf 3252619))) (node (node (node (lf 11208302727) (lf 7822203197156533583896) (lf 11208302727) (lf 11208302727)) (node (lf 1369129474381414440) (lf 7305631303900850290696) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 16846151899) (lf 16980599003)) (node (node (lf 116560313417880) (lf 1135039059036438572) (lf 116560313417880) (lf 116560313417880)) (node (lf 34638710399003) (lf 7305757414586021543962) (lf 34638710399003) (lf 34638710399003)) (lf 70925010313249) (lf 141304359002337)) (node (node (lf 88521357615255) (lf 1112519958971924488) (lf 88521357615255) (lf 88521357615255)) (node (lf 96718788228421268288241696) (lf 9445732852826087604256) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 132506789388457) (lf 3162439)) (node (node (lf 57727112241161) (lf 1062952874139287612) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465223) (lf 9445795918614033694780) (lf 5436465223) (lf 5436465223)) (lf 132507192074417) (lf 16107307075))) (node (node (node (lf 110511187370119) (lf 9371909843336049639448) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466515) (lf 7305757404690416893960) (lf 1466515) (lf 1466515)) (lf 139103053766813) (lf 114852675792889672658419772)) (node (node (lf 3825410057) (lf 1135039060378615872) (lf 3825410057) (lf 3825410057)) (node (lf 33539064504365) (lf 1062934181703188506) (lf 33539064504365) (lf 33539064504365)) (lf 15504023779) (lf 3514795)) (node (node (lf 35736342749213) (lf 1112485875721568288) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595545760) (lf 8707755012281399296048) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16846266603) (lf 3342673)) (node (node (lf 15637749897) (lf 1112519963132674118) (lf 15637749897) (lf 15637749897)) (node (lf 184724396580942) (lf 9445732873716808532038) (lf 184724396580942) (lf 184724396580942)) (lf 2007251) (lf 864776900026302492))) (node (node (node (lf 11745239175) (lf 1144024266984898588) (lf 11745239175) (lf 11745239175)) (node (lf 1564857) (lf 1044909887320621064) (lf 1564857) (lf 1564857)) (lf 69825364451415) (lf 9445872513899808129212)) (node (node (lf 102815008776339) (lf 1080990368634028116) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100905971869) (lf 8707655924293503942688) (lf 139100905971869) (lf 139100905971869)) (lf 1941733) (lf 3195163)) (node (node (lf 106113677893777) (lf 1112519960582537248) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 9445732861622180626480) (lf 1630279) (lf 1630279)) (lf 132507057823917) (lf 3408231)) (node (node (lf 1450157) (lf 130853897093200) (lf 1450157) (lf 1450157)) (node (lf 2007253) (lf 1153049056546455632) (lf 2007253) (lf 2007253)) (lf 7852433461) (lf 1116991673299042356)))) (node (node (node (node (lf 548883) (lf 8412417942723020161048) (lf 548883) (lf 548883)) (node (lf 1564847) (lf 6493947543058389352456) (lf 1564847) (lf 1564847)) (node (lf 8120967193) (lf 9445795942803289505896) (lf 8120967193) (lf 8120967193)) (lf 1153058410315284712)) (node (node (lf 10537345171) (lf 1117024660258488360) (lf 10537345171) (lf 10537345171)) (node (lf 3825541145) (lf 8191075029336124031002) (lf 3825541145) (lf 3825541145)) (lf 70925010329693) (lf 70927023841377)) (node (node (lf 12684861595) (lf 1112485874110955528) (lf 12684861595) (lf 12684861595)) (node (lf 12819226783) (lf 1044923081460154400) (lf 12819226783) (lf 12819226783)) (lf 66527500755045) (lf 3506487)) (node (node (lf 1368103) (lf 103359462211635) (lf 1368103) (lf 1368103)) (node (lf 1486246157188972610) (lf 8191345264005464424508) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 131407411994799) (lf 3219847))) (node (node (node (lf 1630343) (lf 131954818351128) (lf 1630343) (lf 1630343)) (node (lf 106114751783057) (lf 8560009900915381501960) (lf 106114751783057) (lf 106114751783057)) (lf 9224371956933029675162) (lf 17114816699)) (node (node (lf 10268893331) (lf 900825490670485556) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 8560136011600552755226) (lf 105016045559963) (lf 105016045559963)) (lf 70925010214945) (lf 141304224751809)) (node (node (lf 10805829783) (lf 1112492472388780058) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744801) (lf 7305757426680649449520) (lf 141300197744801) (lf 141300197744801)) (lf 132506789159081) (lf 3293511)) (node (node (lf 10920940896786848227366) (lf 1153057306910392380) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7449731143) (lf 1044943972181082182) (lf 7449731143) (lf 7449731143)) (lf 141303419347121) (lf 131956428505155))) (node (node (node (lf 110512261177481) (lf 9298275989428408090648) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685090997) (lf 8560136001704948105224) (lf 12685090997) (lf 12685090997)) (lf 139103322218701) (lf 139105067049149)) (node (node (lf 88520954929289) (lf 131956429357152) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723839311901) (lf 8560280126788628873242) (lf 68723839311901) (lf 68723839311901)) (lf 1876069) (lf 3211529)) (node (node (lf 10625756950164884652056) (lf 87966299349024) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 581699) (lf 999895880608383024) (lf 581699) (lf 581699)) (lf 1958123) (lf 3244381)) (node (node (lf 8560118009301034123400) (lf 135804450734160) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14698602707) (lf 9445804931310846591046) (lf 14698602707) (lf 14698602707)) (lf 2023603) (lf 1008892088102420508))) (node (node (node (lf 113260302041222) (lf 1080987066340999196) (lf 113260302041222) (lf 113260302041222)) (node (lf 1564851) (lf 8191345235418162102280) (lf 1564851) (lf 1564851)) (lf 105785658228184424664186910) (lf 70927023726687)) (node (node (lf 981886983952629915) (lf 1080990368768245846) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9298023808194401697948) (lf 846764696245076000) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 61029942616135) (lf 3244321)) (node (node (lf 123708011454609) (lf 1112497971423395888) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 8781713125362212110384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8855504637150434525356) (lf 3539307)) (node (node (lf 1941677) (lf 140749501890640) (lf 1941677) (lf 1941677)) (node (lf 122609976631447) (lf 8560289170271767347292) (lf 122609976631447) (lf 122609976631447)) (lf 16712114357) (lf 1008911879311720512)))) (node (node (node (node (lf 1105927) (lf 9150296712871999160344) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 8117261021547782684680) (lf 1450033) (lf 1450033)) (lf 6241869907) (lf 1153058410315186360)) (node (node (lf 14295474323) (lf 7896161321232462676012) (lf 14295474323) (lf 14295474323)) (node (lf 16711622837) (lf 6936768489915630878746) (lf 16711622837) (lf 16711622837)) (lf 6510338081) (lf 70927023611969)) (node (node (lf 14832378013) (lf 98415418146824) (lf 14832378013) (lf 14832378013)) (node (lf 35738356260913) (lf 8191345248612301635616) (lf 35738356260913) (lf 35738356260913)) (lf 1621361843598311464) (lf 3277117)) (node (node (lf 11342766215) (lf 990895284127760444) (lf 11342766215) (lf 11342766215)) (node (lf 1794255) (lf 9445723861019995635772) (lf 1794255) (lf 1794255)) (lf 8855513644349823500462) (lf 3441021))) (node (node (node (lf 9740061028098481635332) (lf 1080980469002698776) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8855301943827497320616) (lf 7305703361494888349704) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 12839492374438441861148) (lf 2072701)) (node (node (lf 10671546515) (lf 1117024661466447930) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393243) (lf 891797393983979546) (lf 138001394393243) (lf 138001394393243)) (lf 141302345474209) (lf 141303956119745)) (node (node (lf 10671579287) (lf 135800021450778) (lf 10671579287) (lf 10671579287)) (node (lf 141300197728433) (lf 8560136023695180660784) (lf 141300197728433) (lf 141300197728433)) (lf 9150666052578913616040) (lf 3244363)) (node (node (lf 97318121824393) (lf 135802974240838) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695943) (lf 8191345269503022563398) (lf 1695943) (lf 1695943)) (lf 1153054011731837104) (lf 810731505474502680))) (node (node (node (lf 900812294115631238) (lf 7084387479601361141788) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16443187381) (lf 891787498379329544) (lf 16443187381) (lf 16443187381)) (lf 9298167940976811344076) (lf 141304224653501)) (node (node (lf 101715631349897) (lf 136355549610104) (lf 101715631349897) (lf 101715631349897)) (node (lf 139100906021045) (lf 8707908122574102265882) (lf 139100906021045) (lf 139100906021045)) (lf 15638241507) (lf 3178765)) (node (node (lf 88521357631633) (lf 990879885126164512) (lf 88521357631633) (lf 88521357631633)) (node (lf 15369609417) (lf 1153018270220681264) (lf 15369609417) (lf 15369609417)) (lf 68726792478821) (lf 3162463)) (node (node (lf 128655344124076) (lf 135804584968272) (lf 128655344124076) (lf 128655344124076)) (node (lf 1744981) (lf 1071977664975962192) (lf 1744981) (lf 1744981)) (lf 1859795) (lf 109962706681900))) (node (node (node (lf 10805715081) (lf 7896161313535881281566) (lf 10805715081) (lf 10805715081)) (node (lf 1564823) (lf 9445723832432693313544) (lf 1564823) (lf 1564823)) (lf 123710025162911) (lf 141304358985967)) (node (node (lf 2214830107) (lf 1117024664016584800) (lf 2214830107) (lf 2214830107)) (node (lf 4362592303) (lf 8707709967489032486944) (lf 4362592303) (lf 4362592303)) (lf 131407277777123) (lf 3408175)) (node (node (lf 8265006124671624773776) (lf 1112510066051481648) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 963883583378350214) (lf 8117459208518689669180) (lf 963883583378350214) (lf 963883583378350214)) (lf 1957999) (lf 3309933)) (node (node (lf 130304812916909) (lf 999920075568562268) (lf 130304812916909) (lf 130304812916909)) (node (lf 1108003719927611542) (lf 8707908158857985982556) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443416757) (lf 16107765904)))) (node (node (node (node (lf 4764917767) (lf 7822194189957278826520) (lf 4764917767) (lf 4764917767)) (node (lf 11215908654132681343016) (lf 8781343808202534502408) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14832853203) (lf 8523833435)) (node (node (lf 98966516727954) (lf 9150548925446248644652) (lf 98966516727954) (lf 98966516727954)) (node (lf 16711622825) (lf 8191147086930162090010) (lf 16711622825) (lf 16711622825)) (lf 8657838173) (lf 70926620958785)) (node (node (lf 1302559) (lf 1112511162878771208) (lf 1302559) (lf 1302559)) (node (lf 70922862567473) (lf 9445723845626832846880) (lf 70922862567473) (lf 70922862567473)) (lf 132506789404873) (lf 3408193)) (node (node (lf 1035923583082487942) (lf 999902479355985980) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1810637) (lf 9445732868219250393148) (lf 1810637) (lf 1810637)) (lf 132507192107241) (lf 3408255))) (node (node (node (lf 1188972293469052934) (lf 8265105198911463276568) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 434227) (lf 8560081958509419560968) (lf 434227) (lf 434227)) (lf 139103322218715) (lf 70926889492541)) (node (node (lf 14429642887) (lf 1080981571198697536) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 8781541976481743814682) (lf 1548349) (lf 1548349)) (lf 140752589668512) (lf 9482770506746634698944)) (node (node (lf 14966841503) (lf 1112519960179884058) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695649) (lf 891809488611885104) (lf 141300197695649) (lf 141300197695649)) (lf 8255283307) (lf 3211601)) (node (node (lf 11879653513) (lf 1062958375723958342) (lf 11879653513) (lf 11879653513)) (node (lf 184724396580942) (lf 9445723866517553774662) (lf 184724396580942) (lf 184724396580942)) (lf 111830139851395718072385586) (lf 1134990678645768216))) (node (node (node (lf 17985404932) (lf 954873082634993692) (lf 17985404932) (lf 17985404932)) (node (lf 466967) (lf 8781541966586139164680) (lf 466967) (lf 466967)) (lf 9298154428528259072156) (lf 139104127525053)) (node (node (lf 10404224882845128286226) (lf 1080981572540874836) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557073053) (lf 792721500716531744) (lf 106115557073053) (lf 106115557073053)) (lf 15906709733) (lf 3293453)) (node (node (lf 106113677910161) (lf 1112511164489383968) (lf 106113677910161) (lf 106113677910161)) (node (lf 14228750536) (lf 8781641067768174051376) (lf 14228750536) (lf 14228750536)) (lf 1639378441399517228) (lf 3318163)) (node (node (lf 4094042157) (lf 129754385449040) (lf 4094042157) (lf 4094042157)) (node (lf 14832804051) (lf 1071978764487606352) (lf 14832804051) (lf 14832804051)) (lf 8121131061) (lf 109963243552820))) (node (node (node (lf 96767761850504) (lf 1117024659587399710) (lf 96767761850504) (lf 96767761850504)) (node (lf 2023575) (lf 8707908112678497615880) (lf 2023575) (lf 2023575)) (lf 8265145767599913156766) (lf 141304358756543)) (node (node (lf 6241361947) (lf 1117024664419237990) (lf 6241361947) (lf 6241361947)) (node (lf 4228341791) (lf 8117459193125526880288) (lf 4228341791) (lf 4228341791)) (lf 131407143526599) (lf 3211569)) (node (node (lf 15369347241) (lf 1062947930162167856) (lf 15369347241) (lf 15369347241)) (node (lf 15638012103) (lf 8781541995173441486908) (lf 15638012103) (lf 15638012103)) (lf 13503584176538449985582) (lf 3309935)) (node (node (lf 1360147564766552102) (lf 1071977669606621276) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 8120885333) (lf 9445795936206219739228) (lf 8120885333) (lf 8120885333)) (lf 2040055) (lf 1135030261064368224))))) (node (node (node (node (node (lf 548869) (lf 139654084034686) (lf 548869) (lf 548869)) (node (lf 11879702695) (lf 1112518865902731368) (lf 11879702695) (lf 11879702695)) (node (lf 8120967253) (lf 9445795937305731367006) (lf 8120967253) (lf 8120967253)) (lf 8658034793)) (node (node (lf 1728659) (lf 9150539916047970631720) (lf 1728659) (lf 1728659)) (node (lf 8120639541) (lf 7305631313796454940698) (lf 8120639541) (lf 8120639541)) (lf 1843297) (lf 9408965512754617893054)) (node (node (lf 10805813403) (lf 1112473779482869768) (lf 10805813403) (lf 10805813403)) (node (lf 12819325103) (lf 9445624766435030515744) (lf 12819325103) (lf 12819325103)) (lf 9076870068535266164902) (lf 3506485)) (node (node (lf 15302295720) (lf 1153019922709741616) (lf 15302295720) (lf 15302295720)) (node (lf 745551) (lf 1062952873400860732) (lf 745551) (lf 745551)) (lf 132507192058031) (lf 3408249))) (node (node (node (lf 13355786375) (lf 7895990173451506008088) (lf 13355786375) (lf 13355786375)) (node (lf 97318524526737) (lf 720650712538939400) (lf 97318524526737) (lf 97318524526737)) (lf 14967070875) (lf 16980598971)) (node (node (lf 2080579607) (lf 1144046258291195948) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751533025091634) (lf 846761397710192666) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 8657838161) (lf 141304358969585)) (node (node (lf 10805829787) (lf 806232304564568090) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421873) (lf 8707908125872637149216) (lf 106115691421873) (lf 106115691421873)) (lf 136904835899561) (lf 3211591)) (node (node (lf 31339370061833) (lf 1112518862949941308) (lf 31339370061833) (lf 31339370061833)) (node (lf 6376005711) (lf 9445804925813288452156) (lf 6376005711) (lf 6376005711)) (lf 141303419363505) (lf 131951864864796))) (node (node (node (lf 110512261111943) (lf 1080987066072563736) (lf 110512261111943) (lf 110512261111943)) (node (lf 1482805) (lf 846751502105542664) (lf 1482805) (lf 1482805)) (lf 123709890928845) (lf 114852675792889672658288700)) (node (node (lf 10330428900450345598984) (lf 1144046259633373248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064504349) (lf 1071941381092147226) (lf 33539064504349) (lf 33539064504349)) (lf 15772459235) (lf 3547567)) (node (node (lf 35736342749209) (lf 1112492472791433248) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933595480224) (lf 8781541988576371720240) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1941739) (lf 3227993)) (node (node (lf 101716705222793) (lf 120952453726259) (lf 101716705222793) (lf 101716705222793)) (node (lf 22549364817) (lf 8707908146763358076998) (lf 22549364817) (lf 22549364817)) (lf 2007219) (lf 109961632940060))) (node (node (node (lf 11745353873) (lf 1080980469271134236) (lf 11745353873) (lf 11745353873)) (node (lf 1515687) (lf 1062924286098538504) (lf 1515687) (lf 1515687)) (lf 52232909938719) (lf 9335178535360133824700)) (node (node (lf 120409073901723) (lf 1117024663211278420) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100905906333) (lf 8781442900588476366880) (lf 139100905906333) (lf 139100905906333)) (lf 2007269) (lf 3440927)) (node (node (lf 123705863938193) (lf 846775148047990832) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854511682) (lf 8707908134668730171440) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 139104127590605) (lf 3539303)) (node (node (lf 12685025453) (lf 130849870561360) (lf 12685025453) (lf 12685025453)) (node (lf 1761367) (lf 1071986461069115472) (lf 1761367) (lf 1761367)) (lf 16980582645) (lf 864793392700719162)))) (node (node (node (node (lf 1204359) (lf 7822131139562495524888) (lf 1204359) (lf 1204359)) (node (lf 1958063) (lf 6936669400828223897608) (lf 1958063) (lf 1958063)) (lf 1549304248956256280) (lf 9445854497302812360888)) (node (node (lf 12147957907) (lf 1080962878158569516) (lf 12147957907) (lf 12147957907)) (node (lf 12953526453) (lf 8560009910810986151962) (lf 12953526453) (lf 12953526453)) (lf 53332690051105) (lf 70927023841345)) (node (node (lf 14832345243) (lf 846775145363636232) (lf 14832345243) (lf 14832345243)) (node (lf 17114325167) (lf 1062937480238071840) (lf 17114325167) (lf 17114325167)) (lf 57731273498665) (lf 3522871)) (node (node (lf 3154452519) (lf 103366106153020) (lf 3154452519) (lf 3154452519)) (node (lf 1695949) (lf 8560280145480326545468) (lf 1695949) (lf 1695949)) (lf 140203773485231) (lf 3375485))) (node (node (node (lf 13355901063) (lf 1144024266716463128) (lf 13355901063) (lf 13355901063)) (node (lf 132503030849681) (lf 8707583853505326350344) (lf 132503030849681) (lf 132503030849681)) (lf 1810525) (lf 16846250171)) (node (node (lf 10671562903) (lf 1080981570393391156) (lf 10671562903) (lf 10671562903)) (node (lf 138001528627387) (lf 8707709964190497603610) (lf 138001528627387) (lf 138001528627387)) (lf 141302345490653) (lf 141304224555201)) (node (node (lf 12819112095) (lf 891811142845382682) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171361) (lf 846773492338098224) (lf 106115557171361) (lf 106115557171361)) (lf 136904835670185) (lf 3342663)) (node (node (lf 11879653543) (lf 108857020432435) (lf 11879653543) (lf 11879653543)) (node (lf 7449862223) (lf 1062958370958999622) (lf 7449862223) (lf 7449862223)) (lf 141303419314353) (lf 136355548954691))) (node (node (node (lf 110512261243017) (lf 9372062965723380514840) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685090997) (lf 8707709954294892953608) (lf 12685090997) (lf 12685090997)) (lf 139103322218653) (lf 141304224719069)) (node (node (lf 10805780617) (lf 1117015866312949856) (lf 10805780617) (lf 10805780617)) (node (lf 95507501207548606221221916) (lf 8707854079378573721626) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 59930430972003) (lf 3227913)) (node (node (lf 10625756967207516225564) (lf 98417028759584) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 680003) (lf 1044931877553176624) (lf 680003) (lf 680003)) (lf 1925347) (lf 3277149)) (node (node (lf 15772016813) (lf 122052099571763) (lf 15772016813) (lf 15772016813)) (node (lf 14430134419) (lf 999920069864292432) (lf 14430134419) (lf 14430134419)) (lf 2056419) (lf 131951865495580))) (node (node (node (lf 113261375783046) (lf 1117024659453181980) (lf 113261375783046) (lf 113261375783046)) (node (lf 1466535) (lf 8560280116893024223240) (lf 1466535) (lf 1466535)) (lf 105785658228184424664121374) (lf 115457138711704186634747966)) (node (node (lf 981886983818403986) (lf 1117024663345496150) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9298023808194401632412) (lf 8117414157129253093408) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 57731273252903) (lf 3277089)) (node (node (lf 7084274890716363292816) (lf 98418102501424) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 127008023060679) (lf 9445795912016963928112) (lf 127008023060679) (lf 127008023060679)) (lf 9298240007368015970476) (lf 3178861)) (node (node (lf 15906349229) (lf 140746079264848) (lf 15906349229) (lf 15906349229)) (node (lf 122609976533143) (lf 8707863122861712195676) (lf 122609976533143) (lf 122609976533143)) (lf 16980549861) (lf 131954281414720)))) (node (node (node (node (lf 1543577607) (lf 7822176175558769311768) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622121) (lf 8191047997842755108872) (lf 35737416622121) (lf 35737416622121)) (lf 6241869851) (lf 8523849851)) (node (node (lf 14295670931) (lf 1080980470344876076) (lf 14295670931) (lf 14295670931)) (node (lf 12953526425) (lf 7305703371390492999706) (lf 12953526425) (lf 12953526425)) (lf 70925010329681) (lf 70926889590881)) (node (node (lf 121508719763613) (lf 135798813491208) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738356162593) (lf 8560280130087163756576) (lf 35738356162593) (lf 35738356162593)) (lf 132506789404901) (lf 3309885)) (node (node (lf 15503532199) (lf 1112510066856788028) (lf 15503532199) (lf 15503532199)) (node (lf 1925327) (lf 8560289152679581302844) (lf 1925327) (lf 1925327)) (lf 9372026984762365821102) (lf 3539325))) (node (node (node (lf 1188963496369373188) (lf 9150539907251877609496) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8855234388183685070992) (lf 792708306576998408) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12839492372788973043740) (lf 68727732019293)) (node (node (lf 14429642899) (lf 1144024269400817728) (lf 14429642899) (lf 14429642899)) (node (lf 12819325083) (lf 8117459189826991996954) (lf 12819325083) (lf 12819325083)) (lf 140752589668572) (lf 141303419248833)) (node (node (lf 12819095707) (lf 1062947928685772826) (lf 12819095707) (lf 12819095707)) (node (lf 141300197728417) (lf 8707709976285125509168) (lf 141300197728417) (lf 141300197728417)) (lf 1925227) (lf 3293515)) (node (node (lf 128104984289447) (lf 1112510067527876678) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040845519) (lf 8560280150977884684358) (lf 16040845519) (lf 16040845519)) (lf 1153054011731804336) (lf 864774701003046936))) (node (node (node (lf 900812294652502150) (lf 7896071240443822080028) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1548469) (lf 8117459179931387346952) (lf 1548469) (lf 1548469)) (lf 8265136760400524181660) (lf 141304224522429)) (node (node (lf 828750302635278472) (lf 138554572865660) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916399599773) (lf 8781713113267584204826) (lf 103916399599773) (lf 103916399599773)) (lf 15906676963) (lf 3195149)) (node (node (lf 106113677910173) (lf 990890335050367008) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369674953) (lf 8191345257408394657840) (lf 15369674953) (lf 15369674953)) (lf 68726792478765) (lf 3211615)) (node (node (lf 15704998060) (lf 127555362160720) (lf 15704998060) (lf 15704998060)) (node (lf 6241820755) (lf 1153042459476590672) (lf 6241820755) (lf 6241820755)) (lf 1728691) (lf 1008900884195442732))) (node (node (node (lf 11879456905) (lf 9150539910550412492830) (lf 11879456905) (lf 11879456905)) (node (lf 2023615) (lf 8560289124092278980616) (lf 2023615) (lf 2023615)) (lf 140202833862815) (lf 141304358985951)) (node (node (lf 33537319477275) (lf 1135039062526099552) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362592287) (lf 8781496943784004911136) (lf 4362592287) (lf 4362592287)) (lf 128108608643271) (lf 3440943)) (node (node (lf 8265006124671624741008) (lf 999897535378866224) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1035941177416278150) (lf 8191246184813662093372) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 69826438324271) (lf 3342701)) (node (node (lf 15906349229) (lf 999920071542030428) (lf 15906349229) (lf 15906349229)) (node (lf 1108007568553853078) (lf 8781695135152958406748) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 991351) (lf 131955757809750)))) (node (node (node (node (lf 4765048839) (lf 7895981166252251250712) (lf 4765048839) (lf 4765048839)) (node (lf 1369121227842879528) (lf 9445426594857286320136) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 16846135515) (lf 8255266875)) (node (node (lf 116558702772370) (lf 1080987067414741036) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622809) (lf 8707655920994969059354) (lf 16711622809) (lf 16711622809)) (lf 6510321697) (lf 14167680482238421467232)) (node (node (lf 52229017165851) (lf 1062947927477813256) (lf 52229017165851) (lf 52229017165851)) (node (lf 70922862567457) (lf 8560289137286418513952) (lf 70922862567457) (lf 70922862567457)) (lf 132506789404841) (lf 3440961)) (node (node (lf 1384489) (lf 1112511166368432188) (lf 1384489) (lf 1384489)) (node (lf 1941709) (lf 8707908141265799938108) (lf 1941709) (lf 1941709)) (lf 141303419363565) (lf 3539327))) (node (node (node (lf 1188972293469052932) (lf 1080981568514342936) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 483379) (lf 8707655911099364409352) (lf 483379) (lf 483379)) (lf 123709890977949) (lf 70926889361469)) (node (node (lf 7895918115861830975622) (lf 1080987068756918336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026805) (lf 990876586591518746) (lf 35738222026805) (lf 35738222026805)) (lf 140752589652128) (lf 9482770504547611443392)) (node (node (lf 8191210140627843104918) (lf 792721498770374688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 8117459201921619902512) (lf 141300197630113) (lf 141300197630113)) (lf 13355992209000642732130) (lf 3244369)) (node (node (lf 15637815465) (lf 1112518863621029958) (lf 15637815465) (lf 15637815465)) (node (lf 184724396580942) (lf 8560289158177139441734) (lf 184724396580942) (lf 184724396580942)) (lf 2023669) (lf 1143997877900525592))) (node (node (node (lf 17985536004) (lf 963880281889751068) (lf 17985536004) (lf 17985536004)) (node (lf 516119) (lf 9445624753240890982408) (lf 516119) (lf 516119)) (lf 9298167940976408625308) (lf 9445872513900345131228)) (node (node (lf 10404368998033204142098) (lf 9150548947436481200212) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472877) (lf 8117360113933724549152) (lf 139101174472877) (lf 139101174472877)) (lf 16443580645) (lf 3326221)) (node (node (lf 123705863954577) (lf 1062947929088426016) (lf 123705863954577) (lf 123705863954577)) (node (lf 15302492360) (lf 9445723854422925869104) (lf 15302492360) (lf 15302492360)) (lf 13429788191944845590572) (lf 3514795)) (node (node (lf 59927477755949) (lf 129750358917200) (lf 59927477755949) (lf 59927477755949)) (node (lf 1745107) (lf 1153043558988234832) (lf 1745107) (lf 1745107)) (lf 8389566565) (lf 963869285968166964))) (node (node (node (lf 1204243) (lf 1144046257351671838) (lf 1204243) (lf 1204243)) (node (lf 9076653869361316282518) (lf 8781713103371979554824) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9371954918371161194654) (lf 9445881521099734106334)) (node (node (lf 4093911069) (lf 1135043461646352504) (lf 4093911069) (lf 4093911069)) (node (lf 8523341871) (lf 8191246169420499304480) (lf 8523341871) (lf 8523341871)) (lf 131407143297191) (lf 3309873)) (node (node (lf 15369412777) (lf 1112518862144634928) (lf 15369412777) (lf 15369412777)) (node (lf 13490512009) (lf 9445624781828193304636) (lf 13490512009) (lf 13490512009)) (lf 13503584176538181550126) (lf 3359091)) (node (node (lf 11879702695) (lf 1044957171353976926) (lf 11879702695) (lf 11879702695)) (node (lf 5839167513) (lf 9445804943405474496604) (lf 5839167513) (lf 5839167513)) (lf 2089207) (lf 1144037460319125600))))) (node (node (node (node (node (lf 155655) (lf 7084252369413516525592) (lf 155655) (lf 155655)) (node (lf 16040468655) (lf 1112519965682810988) (lf 16040468655) (lf 16040468655)) (node (lf 6510256153) (lf 9445804944504986124382) (lf 6510256153) (lf 6510256153)) (lf 113643749955258445950943288)) (node (node (lf 10403111059) (lf 8486466136592473571368) (lf 10403111059) (lf 10403111059)) (node (lf 4362543145) (lf 720660608143589402) (lf 4362543145) (lf 4362543145)) (lf 6510338141) (lf 2105473)) (node (node (lf 103914654638235) (lf 1112477078017802248) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325087) (lf 990879885126402080) (lf 12819325087) (lf 12819325087)) (lf 9076870067985174806694) (lf 3359031)) (node (node (lf 15302295724) (lf 1153018270221000752) (lf 15302295724) (lf 15302295724)) (node (lf 876623) (lf 1071960072789819452) (lf 876623) (lf 876623)) (lf 140203907735759) (lf 3449251))) (node (node (node (lf 1237127) (lf 9150368770466037219352) (lf 1237127) (lf 1237127)) (node (lf 106114751783081) (lf 8117288043145546956808) (lf 106114751783081) (lf 106114751783081)) (lf 14698569883) (lf 17114816747)) (node (node (lf 1677910023) (lf 900825490267832366) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665754) (lf 8117414153830718210074) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510223393) (lf 141304358904033)) (node (node (lf 105014166282395) (lf 1112477079225761818) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691323553) (lf 8781695102167609573408) (lf 106115691323553) (lf 106115691323553)) (lf 128108474212521) (lf 3227975)) (node (node (lf 57727649128457) (lf 1112519962461585468) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 990900775847329862) (lf 7449747535) (lf 7449747535)) (lf 141303419347177) (lf 131952938606636))) (node (node (node (lf 92919001391241) (lf 9150593950447406153752) (lf 92919001391241) (lf 92919001391241)) (node (lf 1387141674337476658) (lf 8117414143935113560072) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 139103322218709) (lf 141304224768221)) (node (node (lf 10805780631) (lf 1008923977697722454) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 1153006175592775706) (lf 68723570860085) (lf 68723570860085)) (lf 15772475619) (lf 3383707)) (node (node (lf 53330676293657) (lf 891811143248035872) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 9445624775231123537968) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040943843) (lf 3178845)) (node (node (lf 128105521225897) (lf 120958292295760) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430150867) (lf 8781713137456840015942) (lf 14430150867) (lf 14430150867)) (lf 2056439) (lf 954848892573876252))) (node (node (node (lf 13892968593) (lf 8265105201110486532124) (lf 13892968593) (lf 13892968593)) (node (lf 1515671) (lf 1071931485487497224) (lf 1515671) (lf 1515671)) (lf 105785658228184424664186958) (lf 9445872510601273245884)) (node (node (lf 837756402579759250) (lf 1080987070233313366) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7084401006900703232156) (lf 9445525687243228184608) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1892455) (lf 3490079)) (node (node (lf 123705863905425) (lf 1112492473865175088) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027664488512300269574) (lf 8781695110963702595632) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9298240007368016167116) (lf 3178857)) (node (node (lf 15906250925) (lf 135805658841168) (lf 15906250925) (lf 15906250925)) (node (lf 6376054855) (lf 1153051255569743952) (lf 6376054855) (lf 6376054855)) (lf 16712114405) (lf 1008908580776837178)))) (node (node (node (node (lf 1196166) (lf 7895918115857467949080) (lf 1196166) (lf 1196166)) (node (lf 16040452263) (lf 7305604282303086018568) (lf 16040452263) (lf 16040452263)) (lf 1794139) (lf 1153058410315284664)) (node (node (lf 14295441555) (lf 1080969475228434476) (lf 14295441555) (lf 14295441555)) (node (lf 12416622761) (lf 8707583863400931000346) (lf 12416622761) (lf 12416622761)) (lf 6510338129) (lf 70927023808609)) (node (node (lf 121508719730843) (lf 891811141637423112) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325151) (lf 1071944679627030560) (lf 17114325151) (lf 17114325151)) (lf 1621361843598311524) (lf 3359035)) (node (node (lf 6912548903) (lf 103362079621180) (lf 6912548903) (lf 6912548903)) (node (lf 1794253) (lf 8707854098070271393852) (lf 1794253) (lf 1794253)) (lf 9372026984762366017742) (lf 3391869))) (node (node (node (lf 13356032135) (lf 7896161310237346398232) (lf 13356032135) (lf 13356032135)) (node (lf 132503030833297) (lf 8781370829800298774536) (lf 132503030833297) (lf 132503030833297)) (lf 68725718605853) (lf 16846119099)) (node (node (lf 10268893319) (lf 1080987067951611956) (lf 10268893319) (lf 10268893319)) (node (lf 12685107355) (lf 8781496940485470027802) (lf 12685107355) (lf 12685107355)) (lf 123710025212065) (lf 141303956250849)) (node (node (lf 14966595743) (lf 1112497969947000858) (lf 14966595743) (lf 14966595743)) (node (lf 141300197728441) (lf 8117414165925346115632) (lf 141300197728441) (lf 141300197728441)) (lf 9150666052579048063144) (lf 3162443)) (node (node (lf 11342766217) (lf 108863664291910) (lf 11342766217) (lf 11342766217)) (node (lf 14966972615) (lf 1071965570347958342) (lf 14966972615) (lf 14966972615)) (lf 1153054011731837160) (lf 139654083887171))) (node (node (node (lf 756688309946753158) (lf 8264916049926136627228) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 134702859493557) (lf 8781496930589865377800) (lf 134702859493557) (lf 134702859493557)) (lf 139103053717661) (lf 141304224719037)) (node (node (lf 12416458905) (lf 131956697792612) (lf 12416458905) (lf 12416458905)) (node (lf 95509714830349899919622172) (lf 8781641055673546145818) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1603345245998456930) (lf 3260681)) (node (node (lf 10625756967207516209176) (lf 87968916832288) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 811075) (lf 1062946276331094064) (lf 811075) (lf 811075)) (lf 2056427) (lf 3293533)) (node (node (lf 12483674284) (lf 122057803939920) (lf 12483674284) (lf 12483674284)) (node (lf 14698569875) (lf 1044956066809086032) (lf 14698569875) (lf 14698569875)) (lf 2056403) (lf 1116978479159509020))) (node (node (node (lf 113261375897744) (lf 1135039057962696732) (lf 113261375897744) (lf 113261375897744)) (node (lf 1466519) (lf 8707854069482969071624) (lf 1466519) (lf 1466519)) (lf 105785658228184424395685918) (lf 115457138711704186097745982)) (node (node (lf 981886983952621714) (lf 1135039061855010902) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9298023808193998979228) (lf 8191201133424225517600) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 108203214755541699262988326) (lf 3326241)) (node (node (lf 8264866511433774596240) (lf 135801497845808) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 127008023044231) (lf 9445804919216218685488) (lf 127008023044231) (lf 127008023044231)) (lf 9298226494919463764140) (lf 3195245)) (node (node (lf 12685025453) (lf 140754065293392) (lf 12685025453) (lf 12685025453)) (node (lf 1108007568553951430) (lf 8781650099156684619868) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980549845) (lf 1135012668878323776)))) (node (node (node (node (lf 2617319431) (lf 7895963151853741735960) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605737) (lf 8559982879317617229832) (lf 35737416605737) (lf 35737416605737)) (lf 6376087579) (lf 8389615723)) (node (node (lf 14295670937) (lf 9150539918246993887276) (lf 14295670937) (lf 14295670937)) (node (lf 16711688377) (lf 792718202181648410) (lf 16711688377) (lf 16711688377)) (lf 53332689952801) (lf 70926889590849)) (node (node (lf 14832607389) (lf 990890333439754248) (lf 14832607389) (lf 14832607389)) (node (lf 35738222010417) (lf 8707854082677108604960) (lf 35738222010417) (lf 35738222010417)) (lf 128108608659657) (lf 3350935)) (node (node (lf 11745419399) (lf 999902477677985843) (lf 11745419399) (lf 11745419399)) (node (lf 1925339) (lf 8707863105269526151228) (lf 1925339) (lf 1925339)) (lf 9372026984762097385646) (lf 3359103))) (node (node (node (lf 1188972292462395396) (lf 9298113859841822457880) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8855301943827497287824) (lf 8117360100739585015816) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12839492374438441811996) (lf 68727732019261)) (node (node (lf 10671546503) (lf 1080980471687053376) (lf 10671546503) (lf 10671546503)) (node (lf 16845856923) (lf 8191246166121964421146) (lf 16845856923) (lf 16845856923)) (lf 123709958095008) (lf 9482770506747171700928)) (node (node (lf 14966579355) (lf 1112518860668239898) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 8781496952580097933360) (lf 106115288670369) (lf 106115288670369)) (lf 7449976939) (lf 3342667)) (node (node (lf 128104447402121) (lf 999907980940656710) (lf 128104447402121) (lf 128104447402121)) (node (lf 1827023) (lf 8707854103567829532742) (lf 1827023) (lf 1827023)) (lf 1153054011597586608) (lf 131951597060120))) (node (node (node (lf 900812294652559497) (lf 9150449837458353291292) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443220149) (lf 8191246156226359771144) (lf 16443220149) (lf 16443220149)) (lf 9298167940976811344028) (lf 139104664527069)) (node (node (lf 1269787) (lf 1144050658216755320) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 6936768493214165762080) (lf 139100906021037) (lf 139100906021037)) (lf 1876195) (lf 3244301)) (node (node (lf 123705863954589) (lf 990879886938439712) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674957) (lf 8560280138883256778800) (lf 15369674957) (lf 15369674957)) (lf 1639378441399517284) (lf 3244383)) (node (node (lf 15704998062) (lf 135805256138832) (lf 15704998062) (lf 15704998062)) (node (lf 7852499029) (lf 1044957166320730192) (lf 7852499029) (lf 7852499029)) (lf 9224480056518695862450) (lf 131952939237420))) (node (node (node (lf 11879587985) (lf 9150548917749667250206) (lf 11879587985) (lf 11879587985)) (node (lf 1368215) (lf 8707863076682223829000) (lf 1368215) (lf 1368215)) (lf 122610245099679) (lf 141304358887647)) (node (node (lf 51129505521691) (lf 1144046261780856928) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523358271) (lf 9445579730438756728864) (lf 8523358271) (lf 8523358271)) (lf 131407277777095) (lf 3522863)) (node (node (lf 8265006124671490523280) (lf 1112511165563125808) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1035945575462789254) (lf 8560181066288524214332) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 13503584176538450182222) (lf 3211631)) (node (node (lf 1433647) (lf 1112511168515915868) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 9445777921807710224476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040503) (lf 131956428898400)))) (node (node (node (node (lf 1122439) (lf 1080958478769815576) (lf 1122439) (lf 1122439)) (node (lf 1369129474381430828) (lf 6493974564656153624584) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 14832853147) (lf 17114833147)) (node (node (lf 116560313385106) (lf 1080990365949673516) (lf 116560313385106) (lf 116560313385106)) (node (lf 9150449853405299277976) (lf 8781442897289941483546) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 70925010313297) (lf 14167680481138641207360)) (node (node (lf 10551960982613844549654) (lf 1112518859460280328) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 70922862469153) (lf 8707863089876363362336) (lf 70922862469153) (lf 70922862469153)) (lf 136904835915945) (lf 3522881)) (node (node (lf 26940786663433) (lf 1062952873400696883) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906611405) (lf 9445777904215524180028) (lf 15906611405) (lf 15906611405)) (lf 132507192107185) (lf 3277185))) (node (node (node (lf 110510650499207) (lf 9150548914451132366872) (lf 110510650499207) (lf 110510650499207)) (node (lf 1482931) (lf 8781442887394336833544) (lf 1482931) (lf 1482931)) (lf 139103053766869) (lf 68727329366109)) (node (node (lf 1253401) (lf 9150593972437638709312) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 999883785980477466) (lf 35738222026781) (lf 35738222026781)) (lf 6913040483) (lf 9482761497348356702400)) (node (node (lf 1318945) (lf 806241101060374560) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 8191246178216592326704) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16040960235) (lf 3260753)) (node (node (lf 12416524425) (lf 1071965570347876403) (lf 12416524425) (lf 12416524425)) (node (lf 22549241934) (lf 8707863110767084290118) (lf 22549241934) (lf 22549241934)) (lf 2056437) (lf 810733704497758236))) (node (node (node (lf 17985536028) (lf 131954818383900) (lf 17985536028) (lf 17985536028)) (node (lf 93696104730989123072213014) (lf 990866690986868744) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1826911) (lf 9445872513900345131196)) (node (node (lf 10404369013426501156891) (lf 1080987070099095636) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472861) (lf 8191147090228696973344) (lf 139101174472861) (lf 139101174472861)) (lf 1908965) (lf 3490073)) (node (node (lf 88521223381137) (lf 1112518861070893088) (lf 88521223381137) (lf 88521223381137)) (node (lf 15302557896) (lf 8707863098672456384560) (lf 15302557896) (lf 15302557896)) (lf 1639378441399468076) (lf 3391845)) (node (node (lf 7315267629) (lf 135805524607056) (lf 7315267629) (lf 7315267629)) (node (lf 16443482325) (lf 1062977062656868432) (lf 16443482325) (lf 16443482325)) (lf 8389566549) (lf 1008905282241953844))) (node (node (node (lf 1812127763) (lf 131954818482216) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 9445795890026731372552) (lf 1515577) (lf 1515577)) (lf 9371954918371161129118) (lf 9445881521099734106302)) (node (node (lf 6241394717) (lf 1144050660901109880) (lf 6241394717) (lf 6241394717)) (node (lf 12953575599) (lf 8560181050895361425440) (lf 12953575599) (lf 12953575599)) (lf 9076870068535266394310) (lf 3375413)) (node (node (lf 15369412781) (lf 1071955129416925232) (lf 15369412781) (lf 15369412781)) (node (lf 128106595147913) (lf 990895278289190972) (lf 128106595147913) (lf 128106595147913)) (lf 140203907735787) (lf 3424627)) (node (node (lf 12819243183) (lf 1112516666208354398) (lf 12819243183) (lf 12819243183)) (node (lf 8120967255) (lf 8707908159957497610334) (lf 8120967255) (lf 8120967255)) (lf 2023655) (lf 131956831551590))))))
set_option maxRecDepth 524288 in
private def p26968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8436580dd000e00da053c4a7014e0e6c24c82a301ae0e741d3838d00561924097806b00e201dc03981f7094a0e6c1c68bfd17f62d745398c8503be30e45fb4649894a2c6a31bc07709e3081c03644cd825e320a151c49901ae0e8c1cd84a51775047e008803681af029c06b811e82bf27cc580411f8932047a0aac12f026e2a1208fc39b07460e9c242838f071a2ee433b847f025e129c57d40d7814e0e3c1c6848501ae11e433b847b0736129c08f40d7894e0e6c05383e907da18040af839d074e0e1c242838f071a035c08f847f0cea19ec24c839b071a2e444fd8bf9163200ac035807103c201dc03981f716b629c40088c3900ba2fd436d837b0eb60dd43b986fd033213d42ac821d04fa175c265819d04a6061208fc3a7093204bc58c40d7873612141c7838d0cee11fc08f849902aa03e406b4155825e04dc544411f893204bc57640d7870a0e341c784850cee11fc08d8c5f01ae0e6c1d283a7070e12640aa81e10ab6017c31b86db0da61d6c3c486fd0dc2037c151867707361a1c1c8838d02aa07842ad82c1023e04bc56e820d049316942ca4155825e2c5a08fc391071a087c11181f7031a16640fd836d0dee1c843ce866f116a218c0aa81188153037c07080a90492047a14dc67708fd093e324864f0bad091e012837d06e9057e24283a7014e0e7424c83a5071e0e340af867708fe11e409781390276129c015824f0c0200ac15d868707220e341cd8957162e255427884fd06da09f4266827f065e01942ca85a500f62b743cc829b05fa19c43cb8246853722d410a8881008e0a6c416840b11ad091e13f82bb0dfe1c64191827f12a60aec125824711551e6645488a705ee19c43cc832289e30e6c0158391071a0dd42cc837d03ee081c51384f115b9093e1cd838d190a2c520afc02b090a0e9c053839d09320e1c1c7838d073627ec5fc84a7163204bc23d806b00e20fb41f4807700e607dc5ad8a7103be004461c805d17ea1b6c1bd875b06ea1dcc37e84f909ea156c10e8633033a11fc19a85fd0cea19ec13e85d70c12093c14f815f03d20bba643c1e90305317e3b687730f121d6c37086db18bd27de362805c814f0e7405349f583de08c24f9c64103c2040c4f8c55b04ba017a3a7c4810e9d1da6195833b04f91c36121800e8d8b09742ad44f183be30e2266c06d0b0a1fca053c39b074a029c061c499094e2c4a053c3a507360e346478c8d0056321464380c300da01ac103820f191600ac1d28499014e27dc4f98a6b18e60df4069805081870e941cd8077191601cc644838d191e32340158c85190e029e00881a707460e941d3838709322fb44f889f503be017461c86db0daa1d6c3c587730dfa1da43658559044600dc01e84cd05e6029c00b80c30816097c289870d0d8a13c2647c3a3074a12645d94c8d874a0e9c24c8bee991712645aa4c89893229aa61cc011034e30e2643c49917d5321627b837b06e9320e1068070828f02fc0a38055033a088a640c20d00d931fe3ad86fc98fb04bc23d4c7b8e861d441de8385086131e663c8c7b091e12645f84c7b98f22f542438bdc98f31244252849b179931de0e480d100a931d61cd83e106b530b61cf8c2c98e704ac096827c8b0f12841e244818eb61dca14cc29901a911f6240839308f915fe2c3857f073131c605a83f08e0f17f418487068d0317f434042d785ae189432f4c6f8106003a636c0fb15b931ae25784588e6f1cdc1c54c6980ba319e1de8c658dba1c5c3a14c6380ba1b5c01b86cd8f061b32309c5fb0c2531863c5876e984717ec61147658eca08ea153c0ff153108f611e82a68f331c643cbc7990f2d317e02d800301b93176391876c983f306c3694795878e0fca38fc71f0e421e52381c7870e051c3e3cc870e908f03ec50446f1851e072a372c1950a0506ae0d5825f183e1bc2124c25f108e1b9211dc23b0491316e2fe861f0cf9316630f865e8f0b1c043c24c578296315636a878b0dd12b2e56580f316291df62fd85eb05261832363c6c70efa16ea629c4c30a051d9638d87018f221c02383c62b0d011b7e363870704bd1b1636287648d871b0c36f42a5847a0a92628c61f0cfd313e2a281d08ccf107c07446638cce16fc3314c4d8c0202c41e383f0989717ec2f38830988f17ec6234c498bde199241dc25f183e1c621a4c5fb10750d161a482630689311e14d85e90c21311646088fd0d1a23fa621c11307c21152094c1291883020c07443398532072a194c339065209f2360c6c10ed130fe14b8612909b097c37ac6f5108f1e1c38448438bf60a6c309483f8162035241ac1950a0920c614d861087f320c441a883f07f2211a14ec29d0c2520ee14e861090630ffc41d83fb10610ffe1ff8405105d20e6426884307f620e261ec1990986140261dc5e70c1530e602e8c37843a30d636a878b0df5305e035806d00a6014405c830b0532305a619c6d918631de43a64c2f8bda175a616c545073130ae29f83989853033404d41278556049c0734c27884a0e62612c019006d308e2f2860e9843080403647238f121c8a60fc7990e0d30760e180528197032c13e4c1b8f121b8212ec7730eb61b6a12dc25b04ba0c8a045c08b001d30661da8596982f17fc0ca827c982b0c2431582b898270ee403845078332141a608c1950a01303e0e381b504f9303614082bd0641) (q (ReplayFast.packedGroup 6 0xe841cd8c9a999b220402e4c97841a152c0eb8c950b2a04dc60a403d8736325a01dc03d000200ea661c01100ba069c61c86d503ee1e2c03686cb002600da65fc1f7187132f605f8174997709cc19f4c97992e114a657c3df07b2057a653c3870ee615642658ca387c20d82650c6d90dda053a64bc3df07b2254a635c54d07312ed61068ca492af106463546ef8e2e1bba4a9c15f07311e56300879482bf15242a385d682ab1d341d0838703b605544a983a7074a057c65e8957199a325c0978677191a2c541cb8ca10022017436a878b0d962ed44f98ca6976b0e8410680710b2a004c2d08cd31769325e1c38cce991b04bc14d49578c7618f45db4953975a19045d3415f82aa076c10983a1070a0e9c65e815f063203f445586db0da61b543ad87890f161bf437086e9043e07dc4ab8c95023604dc57e84a1156a254c06f415f870e057c57d4afd863205320aac74d02aa0e6c57e8c97175a18ec5d884b30c66323264bc633074a2efc31d8bc3096632360898b0587c2117257ec633083212bc0898458859b1da413e86090d7d09161c88185048a32fc166415583b60e840aa895715f22ea445580fd06321b6c36a875b0f161bf4374821f03ee3384036801f1986294a4abc1db07420e9457e8319115603f436d86d50eb61e2c37e86e9043e07dc582806d00de007c08d895714ad2c161d28cbb15f905561cd874d0c6610640aa8bad0c762ec4256879987c2114a0aac39b03b6084c1d083a7195e1e645808bc7063222ac36a878b0dd22c1403d8155194612ac08d814c960b2c0418c81db11561b6c3ad86fd043e07dc36a878b0dd232bc1d0801f19ad1e661cd874d0c762c140aaccaf03b60e840aa831911561b6c36a875b0f161bf4374821f03ee1e640374b058e9a18ec1cd81db042601ec00f8155063232bc1d08cd9115505561d38419074232345828b0302aa1e7425686770da611e43c48c9699cb06740c24ce384a209f2670caf9197703f465d4cdb843e05340fb811b00e132ee109807b003e0e8466d8af91752017c18c86db0daa1d6c3c586fd0dd2087c0fb8071023632ea66dc01f07420e9466d8afc99bf33745d783ad175133761d383a51781336e18c805f19b31b6c36a875b0f161bf4374821f03ee335e3cc807098b310646448c5908fd335621185490731334e0d3803699a302fc04e429b89620a6a332c5c10b9a1992667cbbf13e62eca666c387179227cc5dd4ca1870e328452c4ccb8cee1652664c5e50cc9331e2578c438736310a662c5ef0bad1c4e20c8c9a859f1e2c3bc854b0df61c4c10f82cf03ee32fa661c4930182053a65fc2a103ad122e2458432956f0e143b687730f121d6c37086db01ba000c030474d8e9a2adc5b84cb9819a014255bccb90e9a076c55b83a1197e03e458a8125156533060fb8311043d32fe5d689fb14a532f61c38bc713e62ee265dc493029932e63a68b710e9a2adc07e8af8996f0f4c21a4cb5826e2c6a657ccaf026e03f407c8a84995f03c407e810301f22bec58d8a84956f076c3a6838700be1b6c3ad87730ab62eb2416c7170db91e7607c805e8f33046c3cc474d8e9a046c1d28385105a04bc0928b750f3a32bc55b4c5f841a235a416c74d02360e9c64183a5070e20b45ba8b7915d204dc2ad8aa3070a03cc62f482d874e320c1d2882d15fa1e74659c7730eb61b6c455495781820522376c7790dd920b64ab882c99631bec10f495786321d3408d83a7190603f402f89570da920b63a6811b070a20b40aa8caf81f2317a3a4c78b0e9132b63c486e11957037c654c20d12a532962a58594992f1b8430084190272046c1c28155041a254c06f80f108aa0f6c1f94c8f841a25524abc78b0dd21e66253814c8e9b0e9c6418957074a0e841c3879916ea2df45bc8b7b0ab632243b88b730ef21d346478ae9162a27ec5214c8f874a2dd41c284a1086603c407b88a915451e661d38c8312ae0e941d08387192e2c543cc8a59191e32864f98a548f330e9c64183a519421e646524ca3841a01ba650c3a71906255c6514799874e320c64b84b1074e0e843cc8ca10f1619dc365847f072e27ec0088ca7841a01c42ca80130b4200dc0d38bc4994b27ec5df4ca393f62f22650c9fb178d325e1d38c8312ae325a64fc76f0f161cec64ec4a70789326e2a583989933106423f4c9784260e8464683190f321e2c37d821f03ee32560378c9380e2324600f807a8f330e1c3b7855b0f31323e52b8a5b14ba322620c8677191132361d283a707420e1c5828afd1606057c33b8afb19171064644c4ad08fd320e0ec8c8317fa2dea641c1d903ba2f1c5fec20d0a9607425fdc10108652c6e0418666962b007c039806a92af0e1c4ab855b0ede1e2c39d88b493f7004437b4957874e2f1c5bc831b16f20e843cc878b0df6087c0fb8071001a007c52c801100ba1b6c3ad871512aa03c408180f9176e199c55c4955859e254e15088d78a96075a45ac4a507891e661d086d50f32017c00f80fd00d601cc58048ab81fa017a454c083084a03a2453c05f11031b7438b87430789218e5be867716f51e761c38bbf0f3a2dd2416c38716022ba43cec1dd0ab51e6636a876f070e156c52c87978022017237bc38713ed19c630085fd090519be30085fd08f1193e09d830d00e119262d18592854706fc02a40d780b61b4c36a87890f16) (ReplayFast.packedGroup 6 0x4bc58a8a4503be27ec319825316fe0b3607d88a915490a2e0aa83a3006601fc5c283a307420ea45c0812f162a291400c83ab170e077c00889fb00be18cc36d86d50eb61e2c37e86cb05162dfc31c8b89096219dc6468037072e069c4e48cc0851718cc129c3a307420ea45c083ab170e26444c684af048b106401e41fb819a05ba019c07f02aa0ea41d182450066046c0978125157e27a407c838500be02a665686d28067055403f824507520e8c1d08b15006603c40fd80a901f22c6c50841fb83f6040c5e641fb81e203e4081828a815303c405480f916362afa054c253074232240fd80a884a703c407c8b1b158507ee4f4863b13f5067e1288180815303c407c88aa80670e8403f8b1502aa0e8c12289e907520e1c0198a6114ca02a40c6c9f314bd02a61d08b15070e3224534863b13e100ce0198155074601fc12289e9075202a40c68bcd17b219044fd418d82aa01fc01980a9074609144f483a1031a276c4ef8bd100be1b6c3ad86fd0e2a087c0fb80710052009c4aa863d17ce1da437a418d82aa01fc01980a9048a27a41c3819f074627a41d0863b0c821bd44e38bd5065632342128423031902a61d1824513d20ea41d080a9139e274c5ec89fb00be18cc31d86db17ba1d6c25986fd043e088c0fb81a700e22f5c01480270b421da435d8679059902a61d1824513d20e842578419191219c405489db00be1b6c3ad86fd0e2a087c0fb825312a902a64f483870152067e2ad876f059e1dc2054c3a3074218cc31d89eb007900ce1d0807f162a05541d1824513d20e1c01980a914be27cc53240a982aa01fc12283a313d20e8458a803307520e1c0fd815500fe09141d189e907422c540198313062e0c6c188813f07520e1437a89fb13b227745f38011191a017c21286d30daa2b0c3c4878b19521b8436580a9033e309237ac3a30c661dcc3208be7002212c433b805f0d761b542d0878b0dea2f7a3b9c3a317aa0044258867700be1aec36a85a10f162f3c37ac6cb138900ce18d83a907460e840198a61191229a2019c313062e0c6c18883a907461bd45ec8bdd13f60044259805f05821b4c36a87890f161b843658033157e042458d403387460ea44e889cd003204fc1c280328deb0c6c1d183a1095e1064644867117ce27ac4fd82538c6600f2122c3ab07520e8c1c38be517b604bc4f98bd3048a03c407c86f4848b0e1c1d183ab17ca07741d083a917b604bc58a8a670022017436d875b0ee6156426586d50f161b2c36987890dc21c5437e89fb0c762fa44f98bd3191619d433d8419095e11ec31989e713c632ac10f822303ee06740388029004e0614122827d04a6114c63583c70bad32ae1d483ab07462f6c257801913c2279409f838506220c5c1608313195600ce054819f006602fc089817099572b1408486f4992b06fc068804e93db168430486b6939316845c149c5834e30923aec20d170d01fe0aa83a300fe2bac1d48b810eba03c407980ff154a32d45bf475d82aa0e8c03f8b8503be0eac5c383a917020e1402f86d30f121b843ae811b026e32ac552428b91522af203fc28b02aa0ea41d1838700fe07ee5e689f317b101fe0aa83a3051633ac18c83ab04260e840fd815507460a2c67583ab070e077464a811b026e01fc32089ec80ff27244e2807f157932560aa83a307560a2c676875d84260e841068c948dcf1d743734ced870e27cc5e94ceb870e2c344f98b0699670f84658c4df06c1325e201885491572c6c56346f596362b12145c1550516121465884ad0746084c1d086f50632076c07e8c97115532c61d483a304260e845ec8b0903be03f418c8ceb192f1b6c36a875b0f161bf4374821f029a1e660fb811b19290a2e0aa828b0f3127a60ec8bfc8f331e641d483a3070e2f745ec81df0c761b14675479987560e8c10983a108321bd418c879903f727644ee81db11561b6c3ad86fd043e07dc0fd8c948f330eac1d1838703ba1e6408d813713d218ec4f6ccb30ab527a64f689e900fe2b1a3ccc1dd0632084c1d583a307420e1c64a847f03ee1e6431d855b0ede1e2c658479997d227ac2c48c968deb0e1c5868b1103ba18ec2ad87730eb61b6c02f80f101f232d454342f9870231d2145c15507560ea41d183a10f3227645ec89dd17ca2c3464481fb823604dc03f8ac2831b0ae462f407f81ea0c641c281db11561b6c36986d50eb61e243c586fd0dc21ba410f822301ba037c0a4818d05f201fc145825f0dea07ea55bcc6b0bad1e661c381dd0f32156c3b9875b0db6055455b8ceb87520e8c4558b08956f05540ee83870f32156c3b9875b0db633ac1d183a11912046c09b88ab150e03e455b4ceb87560e8c4558b0e994f132c2ac479982aa0e6c31981dd07520e8c3cc8b0911561b6c3ad8ca68f3310643cc4ce987a612742184ce7818200ea670c11d19b3124c667c0c10295320e3a4873a90c704dc454474d8ede1e2c39d415582aa2de43a68ccf16e618e45be8b71074a2dd41d38c8310c612c466c4b778dba1c5c3a1858690c705545b883a7074a2dd45bc874d199e2dcc31c886316fa2dec6418633074233840978c8d162a0e5c521801100ba1b6c36a875b0f161bf43658cc10b422ddc0d38c39006e07dc0098c1299831aec660859499c32dcc66ccae919af1284669c0ff114d333e0aa8b71074a2dd420c83a716f6))) (q (q (ReplayFast.packedGroup 6 0x89a1a6cc1b082a1c2c1a7800b069a03842dd8d338e220a92644c40f082a3104552479f8022016a0e2c1c507420e1c5c2879f191204bc5c083ad07522e1c5b8802b1a621e5c5228073190134c636d84810ab2340e2658ca38736328a644c1c507422e143d08b15165a2914019866d0c6607141d0802b00e2044c6448b81075a1d72644c39b12ad2c161bd8c7490fb080411b47a983be1e5a3d2c0c7019e09f238fc3b106e5134e26984f3099107ee03b8207077201ba0e2c98d13221e7c0e281fb0f2e291403980cd0dc31bd40d781bf18e507ee0e2879f024a2a940978b81082e046c08986d30e6a07ec242815d096611b42348b8907ce19ac5b88b8708cb0ecc0158c8083f72e144c6899103f614dc5c3820d11ae0ee415c862f0c4a00f20fdc6db0902156c319839b160907160e282130f3e044c5c2899103f612cc2578b89170211943cb8a45162a01cc00f839307720ecc0348b870b662dc40fb85370cd60d2c681857b0eee1cc420b8aa50cce03ac638870711e111960fd84af096612140e2821302261b4c39184650946004c0158b711a060d9a232c6d317022e245c28991170e16cc29b866b0dc22a94333841f01d631c438387af10fa23c4232870a8dc31b4c39a882d082e1cdc23687a50f5e036438387a883f71e7c08986e10f2e291403981fa8dc307143cf8113170a1b4c416871f170e3224370866699131c8c1068aa50772304c009802b16e20d2c6988b81082e1cdc29a88d713e23222698c4191a5711ec1f283668e3f1b6c240882d085a04fc29b855b0ab218cc2ee871f03ee34ac333841f001a11641c680708e3f1dec63f821f043a15ec17b82870d1a1854191871f0c8934ae55281f71a562e0420b873706962dc4697c3b3005601c2695c419076e11fc4ab89f10722075a66ec605114132ae041809c98870f841cd8c43191b34741b0841b083a135c2eb4c898b32139c1f3836a990b0f9c1b34c5989ee0dd260bc02b0ef130361d9802b00d52ed61a5870a93b30e6c1ae49c9804a003a3d0c3a100ee01bc035820700562e1c1d58b708f3f2e140ef81c48f230ed462c478f803e305a195c5c706551c5e1d187168cf30e8c1df466d83be27ea303c1e31a5517e61dc867885370ed414d440b877232321ffc40b07fd13be2fc84ee8beb17d430345f78bee19b21b5c34b06d50d961a5836486d30d2c1b4450b8a16234a1b3c34b06cd1e2e1788c0c8f1304144e447878efe32aa3c1c3b917691e061db89d88eff0e8c66e477987623212390c3b519111c4639087108e671e1c39947098f0e1c223b0c7870ec11cc63c587308ed71e443c7475f8f221d7a3adc75b0f411c563ad87148ea71de43cf47458f061d12393c7830e4d1c2e3c4870a8e6b1e243a945bb8f0216ea399c77f0b7514f63b5853c87171ccc1c547318e620e2a397c73507151c2e397838a84bf1c2c12f47098e12097a372c5ff0dc931c61e68c7098a317f46284c538bfe314a14ec5fb053930ee2fd8c3a987f17ec61f48318bf620c261ec5ff187920d62ff88348cfb17f433e46858bfa1a1233fc5fd0cfd18462fd86108c1b17ec306460b8bf6182a341c5fd0d05183e2fd860e8a0717fc28145078bfe141a27fc5ff09fd30462ff8c108a0317fc28045058bfe14121f7c60107dd0fde30083f687e318041f843f58c020fd265dc3b9197534b60f58c4e989714946254d2b80ee0804092806f072a07420e2c1c516e22cb4694c077184300ac1d98c208eb31de43ac4d2783c60742692c27d019e348e128809a9a43078c0c14d1f837a060a68ec39b07be13941b04d1b87620e6268cc66b11fd32b620e8cac9a2f18144004d15819a089e0dd804e838b2cb46598991131a044c0d9c077019a1bd40e281b318e6089c0b64d13871a0e4c22a432780ee04943338173001a021c193833700d23446102827c8ef71d6c3bd4d0783b2341a687c4d109ba175a686c39b1a170e0c1ae4d0983c6341e10081cf03a20e542a782b900dd32ce1cd8363196633fa682c66b0af5340e1f283e7170231f61db8419095e31f2278c3b909e1089e6398077064e089c13e802700d133e60668cf89a0318940ea4cfd804233f267fc38318e933f6011827c99f333e404e4cfb89d6143a67cc00d009d33de1fe80348e2f004467b46d18e2e1b4267bc05b0dbb1b7438b8743077d33d6084866699e712541e04cf18bda197a677c54b04060742676c38519d719042194cdf8032047a664c0c1093a053a660c01902a907060e0827c997700a4107806c996b04cc13e4cad8836175a655ccdf07520eac5ed41c9839209f2654c0fd01f22a1a645c6bb19921af2371c78b0dc52bb62a681d693b3109409b89d8954f2bb407980ff154d2bb657680fb150530560d3803a95931b2c36ac78b0da9271600889c493e3090460a49dd880e10d24ecc0e913a3003403549cd81f2040c56449c9824a2c6a4aac6290d0122ae320855a915300440d3805d186a088a06bc01101ad1dce61a821e8edf082c13e46fd852a32ec06a46f5803e013a33cc6790422165215cc241060e0ae21f9c0fd07e51b8600684a3841a304a1f9c10301f22a22195c5cd0a92140c2cc4317894610ca189c24105710b3e30083f285170c6410f42538daa1e2c3658155818200d203fc54f0bad00ce0aa83a300fe00cc5c2828b01e20e8c1d083a91702) (ReplayFast.packedGroup 6 0x1c6d88b811b7a37060428dbf87d20f426dec98d1322153c69f4dbb86c636e61c18db789be328a6dac52b0ad536ce6068071040201ea668c09115d603fc2168aa502320244575848d023a36c40a5807d19a11c4603e80dc8b771c442dd4db1823a105c06e4daf804e00a413e4d5b873a356a6d6c38f0852109c6d5cd3f06c134de1d58d36996b04d465a4da99b320e626d3c5590a6a0e6215bc083131a264415a82b7001e33f406881bf04a2061404f83dd1a7d36965648cc0995704346554da3805e09f26d0c5370ab1360e0798d828d6f14fc35b4d85810635646204d5b89c6356a6acc37d07c2027405080ad19030a4406a4c59876231624c7c5eb1b090b361f3836481230b3406680908e9704bc1db8b148a5b0f9c296874b06c905be03983b9197631cc58a4091859a35644c78091131a26440b746ad80e6007c1a0c3b9190105be039801f009e0e7427181af037e31cc58a806902da05bc1ca82ff06821ad435685669b3f12cc22c4d9d89ce0de231bc3b90c6d0d961d584eb06c9366e04189c89b33150c2a085d69b230e7c6c8474b8e4e1d2a6cbc20b00e132262cd853f09b632226c6c4d919450b361668d8c9b2b1cc43aa4d93873a0e626c8c56b0ade19442da4d8f88520adc0764d8d9b1202426c5c39d09b20d726c4c39d1ad9361e27a84c89b0b0a4c3074d15810a0f42378cd15006d0b36166837b0de1360e6378aa49913134c6444d8183d6060a6bfc41d083e0c4a6bec7971592047a68ac19d03051bc61668d29148a2e0c596809109c61bc468a4d7b998a2e1a68acd1518711bc60ec8d2d0412061c37881829af335d46514d77824a01c26bac39d09aa13841aa8cad08b615841cc433780ee07ec1038cbb025a04ac6398c0f066e08da662c20d1a5932261cf85670cae32b41cc40a9824a02a22d3cd7513890b36048839d131a2644271836107060b345c3853f0772166c26983990ace0f2466242cd948a2dc41d58d7716fe0244271839d06c20f4c00883e3059a1e5c02d81d901f62a942a28125015210a42b7856b0b4e1982166c0190022263c36986d70db21c8c3668c3106ce00d41f38401170204bc1668c89086135de6b880909ab714fc0f88d5a9aeb2b243cb4d738a8a079c3d04d7189c6328a6b7c39d06fa35b6271835c9ad703343ae498f812207ac4c74cc58c4633126b4c4e306c1359e036815300e10c26184862b0d0935962618500931f263c0484d6383a207dc10e4d6180d6009c13e4d5f878e0fc26aec53f1ab7167c2b54d598122355e1008d2c931f0e744c74d55882a03826a9c4110861032e06980ca8a5b10442964d51905a016a695c72306d134560fb8d2c9a0f0c141894c2788d22ed63ac8728931f138c1b08099030d262e39186c88f430e742d484d90ad51d860e1804e8ebb0df401280508e6f18bc15c40b784fa02cc05b800e8abb18cc2ae4733833a087237cc6390abd1ade1da8c268c7f0c4c576457b89960d72296c4870861104e31c855a85ef0d6c028829b989a0dca0e2c3e70d921c8c1b340df81f6017a054c105188102460e28b7f170a0a6c06f8385012204bc0928b81154a0eb407d8b8700be0494552811b0151069638e83228123037c1d087a1165a00cc01580710eba07145bf8b8501be1e8459683a1162a2914336863917120eb45c084b1006600ac03881f705361e5c36d8c7f043a087c188819d070e12042ac84cb131a264410582090f4a0614007809102e1037e5c2829b038a2dfc0d2811b025e04945c08aa5082203ec06f86d300bd0a6e0ef8d071659037e0e28b7f01f62e1460d8d3901be14dc10dc2a118be2e1a0d2c1c516fe2e1468a8b2d03be06943cb8a45162a007c03980cd076e0ee41d9806900a2013c5c08b8716e207dc0ce84110a6e0d2c5da872f0eda1be43bd855b043615ec2bc86330c720c4433484eb17122e0c295852d0d6d06965c281c516fe345459681df131a264436d86d30dae1b6424087230d9a30c40d28b8707722c5452282f705360e2429a820d18be304c00680130056009c0148b71138a2e0c31f841317121ccc07880fb154a0ad46924733838a2dfc399843288270ee42094733838a126c5bf463f877218e45c484138b42164c27383688537156c385863905362e2217bc34b16e200ac609877903ee30e45c141a58db612043698d15165a077c09f85370ab6156431c86350c7e2ed458a8a45082606940fb80710e6603ec1a641a58db61dec63f857b0af230e410e821f097e069417b83230e3a1d842674733954a1b4c5da8723001a004c0158b7106961c2c207841101d22e040b28d2a88271b4c5da86db0ef631fc416898b131e1cdc03581f7005615ec2bc821d043e2dc425f81a505ee0d2c191870b0e3a104c3994bb5876e0ecc5c08b7108222ed268ac1fb00ee2e1c6838d511a2a018407880fb154a31041c9820100dd345603b8011148a007c68a4d518a6e20b4100873780d201bc01583b716e22e041a584110e6d0d364c5898f1a7634e417d834c9a9f0ecc01581f700e1341e03b86071a0d353620a80de9a970f742eb4d4989f613226a3c55b1a8b0e242194d43820a32aa6a0ccfd001d34fe26b84e50bad34f6243843286d7139c1b5429b881e104414d8b809a73306c20a8d3901b934ee60d841501c234e6005870a9a6f13ac1b44d358af21dec395434f804a)) (q (ReplayFast.packedGroup 6 0x17f42cc4e43872e07523cdc64d0be2115a30ac30b060e235a2fbc6150bee19143b5879a9c83123c1e1c3a5078523a6025818491c30e5c1c7859d0acd17d62ed85f48b1f17fc2fe858e91bb02ec05a800e87f30fe41ff88d991b210041fe88e091b3237420388e887ff10241ff840311b13446051809d047e344271fccfd00a938f629b83a70e15092633b82489c77046c1f2846e9bc7378c1e04e3983be156a71bc111066a05c271ac0fb082a0372719cc330861117620883a50e61115e22b838f08b938c624c83bc9c5f03cc0ef805e8d8b1b14030478f86fa1e3a716c54503a938ae1dc8b149c530f9c3ab4e27855e0752712c01906cd320e04182af01d915c664183c08ad315a41c885709c47066428046238c42188c1cc4e21842204b40374e1f86fe009462c4e1d87360e6270dcc4b188e0d7a418c6bd0d7617944184e198a96349a70bc02b076601b22fbc6150bed38563128313060a34b2191c2f50645384e2bf867e891710442454e1188320ed41cc4d1f89be347a707c3b5193538361df83870ab1382e1d383be9bbf0d2c6ef4c198cee3062704c4cb0a21381e00c8e059c0a34da684c6071a1138166ea86789c0703fc6e98de08d0b0c3c3424e018c66114a575caeb18810cde2d18336864f04241934dcf8832373a6ffc3970ad50ca601383289bfb150c2a08d4b87c6352a6fdcdf51bf331946f04df7905a31ea6fac0111be703fc02d4df19bb60ef26f7c0fb082a10c2094c105025137b62fd852e9bd70edc097806a9bd319442598459072e159a6f2c6d51bca1cec1de4de78a8615041ef83d90bad379600c86d30dae1c8c3668367080200d26f1c70b0e71378625083bc9bbf34dc29b838a9bbb1ce41dd4ddb8da21d0a6ecc67708f9375e2718d0c9bab1c9c39e4dd398ca016a6e8cc83086d373e1db847a9b9b34540af4dcb89021d041df4dc98022371e33c8c6500b936f620a87309b730e8c1d283a715d22dec5958b751b6704bc0fd42a381a20a8a6c5c4ad08b1360e27c827c9af736e463a4d53837e06bc0078d11810209f2674c6330add334605f809e992b325413e4b878c0a22fa5c2c13900d5264621189909707108c2108a4497031204397438b8e4e0e2a5bfc3811b152dc61d889528f1f0ecc01283750f1e0dca2fac2850be92cb622c84550bde18842eb4aeb860e03b217bc01f06fa0ecc17b483b90760c82552c429084e291626a84e10bad18c633a86309323153c1cc498d89be06123ccc37d18e90d4e1f38468843702e41fa41c9836e0722048ca450436366c10d83b3148a0244575898d13222a940798227165a0d4c36c805f03be35bc5c2435396e22dfc0488aeb148a1e6424e80c901a202fc5528415003e086c1d9835306ea26444c680f30dda30c40a5843102360f4c038819906be09f426f821118791e665528b7116fe1054048835315d626444c68a4504360ecc1138b2d01e6007c02a819d001e01f43cc8d8917091e660ef805f0db61b4c63f8c1b043a1e6406e4b7186a631d2430c41710bb0eb4385435384360df45224227803e01d41a982268eaf03cc20b811d08d21d543ab86e30e4e03740038366856f01ac15b806c9017083c108827c8edf33146c84227803e01d4113463582360a8406d455384121dba296c139027609f21a9c06b00da034406482b78616344210dca45003e31bc15b8b7f043636245c2809115d603fc552811906a6105402f86d9186233a4522801f06be137c272852d01920d24430885b07f6217400783cd879a0b3a296c35f00aa05f4051434d891a354a10dca45003e31bc1a68001056e2dfc0488aeb148a12741c08b8301fe2dc455284150436138c1ce836107a610c43a387231a6e35ea10dc2b716fe2a94048834d000600045758a4507022e0c07f8b8506a6086c02f4353948a077c59680751a11086e20a809115d603fc5b886d318361c8c0708d3704350d365b882b716fe14b40488aeb093a03fc4c6899100b61b64618834d09c60e741b083d307ba0f8c2188d99081e0e621a6ca45003e31bc15b8b7f01222bac07f805b0db230c437686d3183612744c68991154a105421883d319a22e041a6838f084610846d5434d856e2dfc0488aeb01fe016c3698c1b0db21bb46188a45093a2a9420a843107a633445c08b85086618e45c4863507ae04643918b710a5a0e045c1801f1b060d4c5c3814b023601ac03a8049165a202c019855306992e1e1e98b71017e0ff404e836500fa02140408b8701ba0b3c33b811b0905360e522801f073236cc1b0452d948a0e045c1809115d603fc1a583a1071a0edc1dc8b81170e10441f3852d06ca0f4c39283610e62138c29b8b84856f291400f809115d6360c63a8b71056e29141cd8d1d003e26344c88ca309ae32b41cc8db39b7a021400742b7948a0e045c1809115d60e4c1db83b917022e1c1f383650e4a1b54371805b000636c455282b71b0b043404180ec948b02445758a45002203046c28b7f01fe127402d86d70db21b343768cc102962dc408d83b3005636ca6e2c0111b7736ec6604dc38056003a0e2ccc100320ea40e24c81814204cc6404d859b0a31d26ddc6cb07d71b543cf43d187d60f426c2cdbb16e202446e1841f021a36126e1cd1d07360ecc522801101222bac4c68991154a03cc1f08ca309ae32b41cc805b0da61b5c60d86cd02aa) (ReplayFast.packedGroup 6 0x2bdc6b68a5100f20f0c3a58b9a80f335b4528822715ee033439c807902522e94039801f0dea1d743b0883516fa2e7c2da816f89d61ffa094c22715ee35b452880731ada29444d589a902dd01e66b68a5100f2165c5d24079844e2bdc6b68a5100f21c8c066812917460d3c5be8b7f173e34dc1b2801307ce37ac5cd434f9ada1d745284129844e2bdc6b68a5100f20334094834f16f904a629b834b1de638f45cd840f082a04a455842279ada29441138b9301fe1284714873b0e721b546cc87231daa016c5d181d903be00040028b390d56347c5d28b9f1c7a34dc20a8b7d1b362ac2714c2270b0e2e4a6ccc0ff135626a436a87491daa07641ce8d6909c60f4c1f183dd086e33a66cc8ce8844f35b452884a71ae22e8c63a879907022df45cf83a3077a1cec39c8c610e463c0c1138419083e2e6c7148ab09e070edc1dc8b9b059a2e92113cca3099635b452889ab1352387429a855903be089c59c4f01874e398a77ec5b7097a232a67bccf706cd21761d2885c99c732146714efb882210ca77ac41f07313b060d38ec10dad17a62f4860a92a70f6421c89529adb35b45d1801101223bf459c8e8b0daa1cec77a8e4117353bd60088d6d17463bf459c8e8b0daa1cec77d8b7d00623bd401583b303be024403d812f00e207dc7058c39174a1de45cf4efd9df62df40088efd00ba07641d9802b0402003c03881d1039e020c77fc54f05713bf60488ef50daa1cec1e284a700ee2bda77dc0111df62ce404883a31dfa076477f4efb9ada2e8c0088e8b0daa1cec33c8b889deb35b45d180911dea3bec5be8dc903b23bfc0ef8b389dff1aac68f8ba51c0e2e7a77ecde500b93bee6b68ba306f62e7c77d8c2116713bee0ef8ef9987207dc70b4ef581223be477a46498a96192277cc0111ada2e8c77c805d1d16076468f8b389df3137c1ae8ef78daa1cec74f4ef59ada1fcc2db86ab0b5d2b2600889c515923a2a779c34b08220ea43854d6d812235c45c98d6d16fa0e8c00c8499077a1cec39c86d50e46308c5cd8ef31bea2bda779c79f01f62ac4778c42502513bbe1ce83609ddb00646114eeb80321b4c3918c229adb0ecc6b6457188620e942b84d6d9ae22e4c0488499073a26ac4d480111ad20f741f183d31b320e646b6805d0f3e076407d8ab108521984522856e9adb1b54416873b18f60ef407880fb074a2ac44318b9a9ad30e746b4473786fa0d6a072c0e50e6d217624b83bc81df020c0774785878e0fba2fac41110b9165e00f807509e10cae0ef8d6d17450c4e19583128b23165c1ca85908bb7176c3c285f49c33020c0734c85805e003a611c3a919091aae1018e1887e70fcc55345b98e321c3c38e8703047616e415245db8bb608ea14bc6ab052e308a774c1150bd53b9e2f2860a847b186411e430d861a1a0a0d2c7090d320692752c4151d4a307c02f45eb8caa1162149c5eb05261842772c5ab1dc7194c2b64ee18cb615b276fc3971905088e1118c3500bd19ee2f48348826319ec098847e9dbb0a7442180569db739d402f4ed980e605be0b780d3037e1bd276bcde10e761b5476a435388220d4a76ac0ff00bd3b4e12581bf03013b460ed810300bd013e028852b009d3b3e0088ecd80ba3b2e36a873b1c15196632c85d69d9309f42a982a9039d3b1e15780e69907042c6414ec5833a3aba761c31919913b063668ce69bb700646ed4ebf876600ac606837302360f942344ddb9bb619e275ec6d50dc6016c0018db09d7707640e84eb98a9616622bec02b0e8215f43bd83890aed3ade1038e169d6b1df461d81849d1f0eac7474d35875634d474744ff898613fa759ce9b055e020c1cb80ec9bb7376c01b411f877e376c08f4c258cf2376c66f498b803230944c58d36986f30dc02f4123810e048c0744eb182022bf2757c255030131660158c589d5b042c4314eab82220cd41774ea9835e0602753c0810192027a752c0fb01b930ce619805e9d470edc035457d87661d0439c877b0e6a11b4233811b07ca01c41bc81f709ce15f20abc16502ae3032750c07102ba01b21e1c48907853a7e1df80a7078937fe1c78dfe89df190429b86c4831f063c25f84ee8c93081c3244e9d874e0f0274dc2af03a53a660f581d4984f00641f38c2706cd3a5e20a80f701b93a56080848d082233aa749c0fd00c13a461c0835c9d1f00641b44e8d8c66155a745c1df00b939c618f8e709d1313542708cad08a53a1e0ef86f69d0b004407f8dba82eb01ac0ba802700521da2741c0b907e13a0628a8c3c9cff04946064d51886635443a84e7d834e047a734c4a7018239a273dc12f181939e61bd84df06b939de60f805a9c6738cc02f4da386f60d72016c02d1b4539d663286789ce710641d784789ce312a40a74e6f98ce016a1a1c02b07660dca14ac295068539b605882ce9cd709cc13180d49cd300ec366873d07891f3e3e787c707f61f22733c3691baa0efa732c3a31cc7129c1de4e6187360d8272fc1170145397622385ef8bde1972047c08f001d396e1f883f89c9b090411f8e4c85db04541764e5991ae27c42ca4e4587c2391272bc8d713e21662055c0af0156003a722ce53083610741c783611a7e08347224e5582260f840504e538482317a728c1151c9f195422b4e4d822a0cd432a82ea9c97044c22b4e498dba0172723c4fb06f139161cb83930bfe)))) (q (q (ReplayFast.packedGroup 6 0x4147ef4ff58c763dd27f9c77b1fe31d047054fef833a30927f6c07712770804723423180ee34241988201046124e649c893b04f93fae0f28cee973f00941bb44f589ea2e7a0fec1ad03fa08c27f4c5370aad07060e08e0a9fcf06f47a74fe5847e09041734fe38c76200a7f0c41114913f7e0418d24931f14cc4c781849fbb1cec6308f748d7b17ec2fe86bc9fb710bc2ab4fd99fb605da22bcfd908ad3f6e05681729f7307647dc4fd98cf61afa177c1ef05dd13be08184ee8c931a140b844f7876213dc3244fd780560dca7eac0ff062f18e418b4f6d9f7604747b6442584aa109267bc01919ed3cde0868f3680ff075c576807e990f070c6434fd381e6374a7e8c44705d500de12a80369f9f124c7aa4fcd8aa6038a7e5c1db1f913bee2468efa9f933d240484fc7803e01cc60e4fc58b4219dc19a86ba9f871b5439d8e409f8303e40798af29c9f045c72740eb821203aa31acd2f0c6a073a7dfc07b08c93dfe0408f7e9f7b069c4c54e7781e639dc7ddc0f31b613ebe1d38fae9f73132c7284fb78a9e074228ec51d0b613ed61d28c029f6709340514fb1876e04bc0384faf8a6e15e27d6c11b18190a36035800d01360a340b64fab84a2028a6eec3a71bb937567208dd518452d5e5ab8b3d09d62d6a7d4c6010bfa11f27ccc1dd1f3105e60bc80a28393072406580568eef105c39887768e4304bc3904fa789d6144272bc20d1cae2ff27d2c12f041a34ba7d1c11104aa028a266c3b7099933d60928cf49f4306c40c24f9f8e7a39027cec48f0fed3e6e3a6855e9f3319042af4f97800e05527cac081001d3e4e3918eec9f230c6c5884f8f9f0e00ea7c6c6e31b613e2e29b83ab0e153e2629b83ab0e613e1e0ce8f4e99cb0c0c341403799ca00da7c2cf4f0121395e0f48e569f0737c46604f8189fa0de27bfc08302793df624c83c49ef70204764483f823611b2148cb9b01420274148883e9ef30a144504d8b8832362a7bbc1dd0c823dd629b855a8e6707dc3998f4e9ee712b42294d4783ba19040808d469ee3004c0364f6f89963d227b6c14b00fa334276fcedf1ad93dae1dc85fd0bfe083475c4f69863203d457e84070291348e0688d229ecf105c6ca8f329ecb105471e4f638e723902043c087001d3d861d183a5167d3d7e2508b549d2f1b8c74b4f5d8192020404e4f5b803e128a7acc3e500020d9a7abc1bf035e09f2076c10b01d93d561f38f32851707741454d2b8e7200046954f5385463d4600780810aa5038e0368395076e003c0eb8069016702cc0714f4f83d23aba7a6c11d15f9360e0f48bfc80cb08240324c77892e030a1bfc37f18ee360c1ba4f4b83d2075264ac255022e01240514065803e04e40328c94833f06fc0cf4f4983d239427a3c7f5009220f27a2c2551cbd2bf607a8afc9e8708446974ce3821a0aa404180a1026604d46714f2187663c82455c1dd11553d065cd800e9e7f105407b84309e7b084409d8c129e77018c0074f39882a37840e0ce3d0e7106c60d881c09e6f107c22d4f35855e07a40e74f33823a105c23444258106042c04d40eb883e03aa077c42501dd3cc659683989e5f0abc09e4f2d9a5e073c071c30701c604f2795c0fd0299361620f8d849e53007c3864f27847e061a378c0130de13c9607e8103160d2e160138b849e47105407d843285df0954088833105dd15b61c783970ad90ade01482b69e4317fc300802b06f12abe55780f902062b3a557caaf01f62e42553c0f101fa2a9c4318b8a9e3f2bd40818b189e3b10542088a149e370e9c1d28bee9e330e9c1d18a5a9e2f04b460746f5819a1bd278ac3a3074a295a789c3a707462c0a788c489093e2c8a787c5ff06f13c3607f834c9c4b0eac7124f0b874e0e8c5dc4f09882a104455f41d38a8a08040e94f078a8a080474d4f0584860904076476b824a2c541c980a88de71dac3794f0387a638ca4e8c109024a27443334e8f89d63a3a770c11708b53b1e041810b04aa0282752c01f197301cc65c4d0783aa341c0e84c11830e30442b74e99826e0aa2528c111024a2942749c73b0785394612a8186881b18142064e47876e04bc0374e29876e01c2713c24b031135866398d609c43180405c827c9bdb17fc6f64e1582221e940b64d05875a34122dcc2c30b7113be0f084ee8eaf0ea43ab4d599ab231d26f4c0fb1d49309e1d48c268bb70e7c6f44285850a176a098c4b1026136660088e928f3b07843ce43ff817e0ffa684c0771a11063e286818e9adb07a47134d438762391a638c4b31ca1307e0f18d1e98230b4c70a4ba587723882327c3b70c9d2e8e2a28e98973f153426444d38a8e134a5cdc60118e1095e2eb8257030d2e4e1cf8ee081b7307c06d4b898c66116a5bec31f043d2ce632d810e9637320c15781e51c852bde0668d429563130c28c8c1094a3020c76349ab883226a625784548ebb138c0c14597995a116c319855e8657137c1af42a9821a2c6a113c37d06b9043e20f810f08b5049e083812683ff079415481ff039d06ce24983e7075211a203cc079171104a60ef8ed680f301e439d8e0b02522e9203ccd6d14a2007c1138af700e637ac5cd83a500f22e4c36a89ab13520e6c17b848f16fa0ef41f387390e460d9c000805b01e206cc02e81d9073635b45288b391d160cac5d1838109c633142a28d90869f003404e4079844e) (q (ReplayFast.packedGroup 6 0x3b2510ca211f0a3482114c52d045134860088fdd1a420244015870d1e4200b2690c0112056016c36b86cd0db6120429b81e10ab2132c6908ce6944300447ee802b076615cc25b8a21208a40ac823904b209b0de40f782551d5e2ac40c3504b80563d02823c0910232078443587cb045e213a822c02b18dd40f600481549fbb00ac38683b31e4214dc03a83e119460e6c2658fdd083238742628dc1201a1dd4416805b01e203f422d864b012140362ac855703c218cc77080909fe3106425684530c9a40f27eecfdd0eea20b402d80fd005a02427eecca3099631d41bd839b07c214dc2b98fe90ab218cc0f08091022e0a4422d8379072e30f47e04f85826e3fe2116c22d18193c1e6b28c3d001e09c47bf8d2e9a770f4c7634d3583c23fd268fc0051ec92046002805a845b08b4697422b981a34bc116822b1022050c4144a21892612745e64501898e14024ecc6d90dda052c08d8ff88ecf137c4ec41ab829e052c14382f503550eee08d8cd883470eec0d1829706c601d469a81a300ea0a5c1b18a211af6289c1dd81ef144a28ac1a582011ca23d3c79a84cb033a28247d38f650ecd288614b807503460eec5108a2b09d60d8c7f88a271a3e34d68218a2c9a3f0eac0f084ef0c8200047ba8c5d06d10eee7f38075052e068c510904500ea0a5c0d18a2503c2137c1dd45d987c232021ddc3ab1946289c32084990775068e14b8c1f0346372470385d915e237240ec8e0b0e7a292e3668cde8bb307842ec41a3852e01d458581a30122411c1b18ddf149635ec58341a3852e0d8c03a82130346410c58641a3802213bc0d18b069903020c154810d190232aa525c411082a2c247568a868bb3355c59242979a6a0d8c03a85d9183e292c7f88d1f03b234ec705873b0e721b543918d370002016c7ca82971e0e211a69dd04314f5347e1d590351dae29b2525c3ab06960d8c705873b0e821ce436a8f890d821c8c2078cff1a3e078469d84cb1f0a03fc79c805b000234dc8068a4a9f0b29b45238f871f4d34ee69d80ff00b6000469b8f49149534ee7a48a469a3f40d476a8a6c8c8b382c39d86d50c8a076468f464580be3f9c7ca45d99a6a01d460f8a631fba297c32280ff09d60eac03a85370bb207640f080911f0a3944100819d09963a6c0e7851114220a8469d87668bb3176476a4e6381fa398c02f4ecb9d96017a824c83509fe060a69ac3ab208234d2746c5371c16070439d840f18c23a3422d4233840207941194d359aae34d2813c39d1ae6138c6854dc58cd61cae813872a9a6b01d46e28fe71fe208040f28e9b205634d4008834b00b61b4c3918f8b1d1e2b0420a8bce9fe30d8c67f4d359a6a2f427eec3631d8b01d467f4dc5812203f46e24233822e31d41f08ca30736148426884dd0a4e32b4119845b05b2192c749c0850141196e1ce81170cb631d41f08ca31aea375e1c9845a9a6b37d45ef86d30e463a3a66fcec519bd1cfe34f87530e7d343622e8e928de736842408ff087773f741dd46459aae299230dc38306b5176629b834b0da617642fa83b714c1176629b84eb07560d2c36d86d30ef61c8c7c585f50af234dc20a8a6103ee004c508850f826e01c20d1c42d07560d8c58584eb1d1e1c943958c610ef61b046eb8b0d0a6e377c69a857705fa186c68684cb1fd2143c28885590bb21a240d181e10c8a1bcc0fc50479aae2c32822cd57145938061cd8d1d1cc2132c26b8557195a3802821c3831b1110de3198436a08300443ac503f89963a3281ec6230bad1c9e3938eec9f07379402e4f7388323dca114c071045201aa6c9c5451b251d662538f828e530eac1f38eed0cd61ca43ac846681df04dc077431783e63c1a07bc41501ee0c5a6efc0190756377a732c34b08220e2e1c58eec852b39ac14a41bb8c723fa203ac1bb00ea08c60f1823080eb007c03a820101c511be36a873b1cc9079e1d5866b09220f9c23741d383ce074a81dc6d50e7621727e9cfd310b940e639f83c2a06f1db42ac4f9f859a1c9e3938f9ea06b0e9c72480011c0940ce2e7865ea0630f9c47340b181620fd23a6c74d1b412e161db8b84a03b03fc80e502f8892027a4fac20113e93fee0928ffaa05b0cf42598176a05703cc07f8abca05303fc55350278ef615da812c0ad0279408e23983f08cb30a84174464b8c9619627e0c1e503a13576088825505cd34061ed80850139211e42380ff01e6284a566cd0101f2040c5664d01955a03ec5c745699f822ab407e8a8e8a830b8404f440d894a1032297c1b9035a09f2283c50701fa040c58b450795e603fc5c74297945a03fc53742399a02341a11ac5a90ad215ac6ae8239046a150414b85070a5d40867ae80a1048609f24d4c419022626a26f2c3a31bc9407e0798252a03b03cc566501b8106041404d5019962e03ec547501785a60282731c6d50e76398a721cc83055e390a80ac65b073e15ba423c847144d404e0858c40a02308fc0c04f9581fa03fc523402d83fe3d3c0d68f4f037209f40168f949a430674690425384a6016a807c863143540366418a16a01719dc652c20319493a6e64183971d354026079814b18aa016a803ceaf01213fe61008d2e99df3fe467750058d562c0a801cf4f15e9400619982329fff129c5174ffd9e9e01e27fdc10702d93fe610388d70f06079431582b89fef040c07c8abc9fbf) (ReplayFast.packedGroup 6 0xa5c6e1818c852f090412c4253802239dc079800704a50a1603a8903002209b4135826104de0a1449c82071a5e1d6449642858016355c49a418d80ea248414b890e829f010c0c6814f07861cec03a8285057a355c48e42bd8e9201d474a8b1b12190a160c6814f074a37ea12cc20711ad06361208d84829f010c03a8917092e0e9400883bd0e761b5402d80fd1636264a021c70d005625a4021818d029e242425b85d504de0fdc4b48975127e09ac1208d85125204f408e83e710e209643e8414f808625d40c68485127e09040a789711b0a24a408e8417184d053e0218975074a37ec49f4043927e010c4b88f29121203544b480f5874637ea06ac02b0e19026e012870c808706341358261047e090c2568347130a035402180bf205e026a021c043031a121449f82411b0a24a415e8965063a03d414282c30892053c37486d50f3a35a44bd42c390b20b1c42942bd84da09ac13085cb048208fc08b8fd120410a16136826b04c2172c11f844d088e408206ac261031a12b42e2860f130a09ac1a38419127e1744137890901aa030403d87b50f721a5c34887bb0f7a1edc2258e1280873ca403d804284b300fc386404384b2010c3864259927e0984137823f1212035406087b28087171413085d504de08fc01282cf0fba1f6c02183810f66184420187e2831b24fc0c682bd094e09ac13083470d0e0cfc15d893f048208fc3f387df05861fec30c85e105be0b6c14285510c861e4c3c687030e1e08ec12c82a485bf1f2c07f80f312e208cc4944285847e1f7c34382410fee1ac40ea87f90a960a1428485b08587195416f897101fe1f2a15ec93f031a090411f82bd12ca0b0c1a68971094203fc3f387df0f960bc414084430ff60b943ea845108ba16e43c5445d8ba2171412086870cba15840ea4451927e0d344b884a1031a03fc3e582bd12ca0b0c22187fb05ca3c9a221c23f0fbe0a0412087e712e217442e2826b04c2110c3c586870c721a5c346897b0fee1fe43fe860d0b3619fa221c5e10ec90d3615e8965022e07a47f242c3894e1faa15ec93f031a090411f80fd069a0af43f287d90fd60b0c16384ab0942125c02f87ef130a25c44ba86db0ca21144221848112f63dd4707897e857b24fc0c684a7048208fc3f382bd0fbd0d36120823f0f821efc15e87c28523035404d4233883e3c12114c01f001d0636794807a8017068c0c6800b04520e9c29b80750466097452a80ff13e63784521873b0e723ab436a8a0f1a3e016a12ec0751af508ce1d380751bf635ec1df8ecf0e76078436a8b730f3e3ab4116c0f3156908ae12e8da08453002c0c681a30a6e01d41148a5710ba1cec36a8d7b14aa03fc408845c84530e9c03a8dfb002235ec5d9885d1fa61cec55a86d50f3e06ae07e8b1b16e5002e005802b031a01d438681ab04563c0439d87390daa3e14423805b00be00140f0822d1eca08a4523422d80561c3403a8229141908ae0d5802b0e1a117c1d38dfb077e1cec36a879f04522a9a0d5c02b0e1a0ecc79083a70a6e01d41f08ca307363a6420c8e9709960efc39d86d518c21b8c6d0855703b20784319845b01e21e7c02d8a0d000606aa005c233001606320a0c02b07660aca005c02b1e4201d438681411e021cec39c86d500164114423805b00be00140f08e3d005a3f84523400b8ae63c0439d8c610e7214dc1f08ca31b6232042658da103c2292450680f30015050601583b300220d3463b84b71d3a1cec3a086d50ef61e7c02e81d902820de42738faf001e07dc0408f2c828303c403a829107ba31341f880b9045a08ac0a08878869b00441d383e119460e6c26583bf0e761cf436a86cd0f3e03c481e8e8c85673d047eb4233831a0dec63a80750466191422f83a71bf6382c39d86d50f3e3f9c553423386f631d403a864500560ecc1bd837509ce3f5c63a807518ee3a7439d87410daa1dec3cf8faf01e207dc1488d2f07ba3a0a0d5c2010c6900260048e3c831b068c03a818d14a6004411981ab19fe2e9c6fa80ff09de1b4c36b86d90122306c3668c311d5a07bc12a8ab3082a3f545d88333093a055421980070c6619646aa41ab8466068c0c681ab1fce02420d5c50900ea294c00889ad136214dc10980fd03c2016c36d86d70db2120436686ed1a6a2ec41598ba7018212740aa8ce7002e00540d542b387c2328c1cd8419095a132c2ae84528467068c0c6807514a6004429b8ba9046602446bd8ba71bea03fc36986d9001630c45598d3b069908ce29b80fd03c23c1c02d8d31174d063603a8a2112260634119822983de08a2119c18d00560ecc29b857300ea29841d682331b62297c8228a1105660f94826423380ea244c1d98f2106f608cc7eb8a5f07ca0acc58d8a10831b0ecc790853700ea02447b3875114c6063448983e119460e6c20c8dc10996387480684c50ee23fc43a98a6909520c7431d86050d3d1d4603a837b1f0a31d45088a5f0c8212747918751105a1e727b3c1e101fa14dc03a8a611e0e297c1f08ca309963204508800b206d3c1e0f080fd0a6e3a543a387510bea20b4002806084533abc0d6c02b07663c840d681b904513a5e1f08ca30736045c20c8dc11c3a116c262864a9b6300ac1d983e11946045c1488f0706f1348626583d306bd002e60d8861001636c2159c48d023a3d9c799800b1d2e1d52076c0830566))) (q (q (ReplayFast.packedGroup 6 0x2bcc39d86d51be90a962dd8a4d054a2e3c15981a5074a1f5455687dd8cb217123edc12500ee30323ead04504d516ee1358585804a0df465c42b385661d2c52642b3854a2e3c3ea87bd0f3d0a96152861903490a961d2848f04d60e6c22f82b3149a0ef43a086c100560ecc1528077166a2c145ce800f034e2e6c1bc84e708db382465142a584d63d8c01583b30e6a0e9470b8c0d13a2046c55684171d7e11a4236837b07ca19a465183790b0a1e0c61e426b96f20e8c13582a515e616ec8208a4c8b772bcc1d184a7077a1cec39c86d50e46016c02f8001184606942dd8617810608a22ddc1d9134a268400f819f1ea2166c260c1d11dfe073a152c26b16f20e8c1a589a3133e1f6c5c78717149a12641de873b0e721dac36a87490dc61c8c556805b082a3c8c00080030e62037407084310bbe185c1b484c105f60a941ea85ba8fb709ac5bc87db0e2e29323edc113073609ac4d289a10fb61b5402f81d9194603341f087891a3a135c6808cad1a7e116c31082388fb72de41d1873b077a123c3a581a484d726944d0826b149a1f74333c0f10fb615a428386671b0a348c1838d408fbb09ac52680f116f21f74566839b18ea03341f083811a02028c4d4809d1eba2e741498e5b034a00347cf84b3174201e431b860500e616dc40047dd84d61dac526426b96f20e8c1358af30fba1e245c78e311de21ce47c981a48fbb09ac5798acd07360f844d4872703491f6e041856886ff00941bf43b586963e2a124c3b504911f660ef88a68fab141c7788acc8f97220471747bd8daa0bde39d8f7c84b3083409b859a834b069404887bd1716096436a873b1d3e161c33c82f684b3069412c8b99133a266476c8aef13d23b523dec25917320ee44ce899907363474651866d89ae32b464d42f796ea2bbc159c07305ed09660d2825900ea2cc212cc091074e069412c834b056619b45bf8381172e1d9c5c583bf0e761b546308f8900be10bc3de466d834a077c5bf8b968567096404881a5133a26645ca86790e761ce436a87231a6e00046e38e8b03b22e5c627801f0eba06fc7a84259834a2dd46b781a516ea0df40128091074e2e5c0ef82b300aa19b46d084cb04b119b66e58090856706945ba829b06fa15cc0d782b31aca0fda159c1a516ea0df40128227071a0aca14dc37d004a070c26f805504b3089c1af838d0535069652481a5172e096433687cb1716171455480831e7634b23e5c25914920044336805d03b206945cb87cb073e1514696856f00ce3bd411c47cb834a138c5cb466d81221b5439d81a5172e382c3ec456d8b5619442b68750834b09640d281df16621aac5cc807700162bba179c0851a7d06965248091034a0964008805d0daa1cec1e28077094e2bba0d2c25901222924008805d0daa1cec36b86cd132e266c03d8b31027e1f2c5ca8c391152069c1e28e4905e6318c01d866d002e005414481a48f971b5439d80910cf22dd401587791c162e6212cca4904b21f543e587d9998a2e623e5c7d517322e5c3e5809100223bdc74547d581220e745cb83a707362e2c6fd8aef0faa342459847d583be1f623ddc3b90f750ca62788cbb065109660488259166229243ea8b99183e2e547038c2116e91f5612c87cb8d562cc212cc091149200443ea87cb172a09645ba8e17181a07dc0928c3903b2077c5cb84e30a8a08e42b747d99d9e02423eacaef012229243e58b950fa3069c73447cb8f9607640ef8b9709be36242a28db50eb91f2e04880111b8e39245ba83a706f631645cc47c18a6e2e046d047bf863e01e23dec5371c711eee2a5820d073201bc07288d68b0b161474047b983c2076c5b6416d819a04440b647b5880620aa3d9c60511a51e4e6418a948f1b13ac29b83ab0af11e2e3b88c448ee731143b987718d221dc23b9c68911851dc634b8900851b01ac03781970f4a0a346b04765883e043422a41998b16066428040ed885203b20d9cc23176a06ca3acc0831ab11d4e191810e8ea319446cf4571891210442b84703986240e2358c4a71be2055234fc3b50b32164c33b85b68cb31b5439d8e308c8b01dc0d146438632052230cc419198d183e1da900a8bab32bc2ae45d183be3b5436d86d9090230c420983891fa9172e25088811be9171607d879e8b730e9c718459b803e38a2191c1170106405c6c240af828a0c8a056c0ad015e01aa2aec39b1c211176036830b00d5114607d805a88970904221c1e3039d0fde01583b306e90d361208243024a0414073433f876a332a119c10904650bc629f839f1c210b7e6fb879e857b08fc1218e5481df03bc15e4291873a0a4215ec2bd0486003c01589bb1e522474163c2c703b23722163c26d04c208fc16340ef847e090c03a800f005603bc48e89bb00223e0c0ec8fef03010a4626c8da280871c3415e80431e5224744ae802b04d626ea021cf290086077c130826f047e090c16f873b0daa017c078829085bf19e406a8c9d128d0b1e0c3818109be072a020c041001d0b0e1dc8c13192201ba15ec24117450a5e3b9805e850b09047164259834e376a0c6c3890869053e0088e4881df09040e94043808603bc120870d0056251c0d1825912c103be0218243029e370c0778297031903be135870d002609044db801101de407c496426b874641020a7c043029e09ac137845f027a0e94121828504a6) (ReplayFast.packedGroup 6 0x28c412982a88aa7024442e87390e6a0e9422f84a701ea2cbc0d98f5505530aa454940f5812206cc2a980f514620e0400f8c1c81eb03fc2a984a10f3e03d436a8b2b0e760dec62c87de8aa703fc599855314622ddc3cf4553836616ec00f8b2b06960e8c6f0873b0e721b543918df31daa000469b8b37198a161a0d9c85903662cbc0398ad7012212842a98b2b07460ef442c80910aa62cac1d1834b03662cbc0398ad701fe007c4b389650e761ce436a8ed503b2161c1ce8d6909c60f4c1f183dd19d21ee22c3c1d9008e2ff459b800f1eca020c549455390b201cc56b801f03662cbc4b3896506fa0d0c43881a507d20fb42c3873b0daa3b540ec82a30aa61f922c3c85900e606cc59780910b0e2b5a438c0911c8206cc597841110b202441d2807315ae03fc39d87390daa1d246f98ed51df6001438585551ade011a42cca31012206cc597849910b222043cf4859946202440d98b2f00f603ec5498ef1010606943938dc316550b7e24c82de90a710544ee8f22909b126c31c8f22891718e4245484b883a34fa0d9c1b301210a9663582a483670e6c63a83e110a60df41c0804916562ccc65583a31526213456b84a701e60ef40d9873b0e72069436a872308320edc02d80011a6e212a429cca309960f8463a839b12ce2594518807b0022044c30c81a5074a214c59583b31aea123c720804718d21cec0ec8c6117fa347426b8b37195a2e247f4485380f6213630c81a50e4e01cc51842a9834a123c1d282a9109a28c439383bd16561cec1d9802b181a1b544e8845d0f3e03c43f8cf7f1ab10aa615483b3068630344e88b9b021a3562154cb2b034a0f9c3f8821b0551213600f85bb109a0d0459b484d834a2cac7cf83811665212e64d8b36908337d407f8ca0906f189c33e47e583a23edc1c88d3f044d153669381e31f6e0e442a68d3f1b56175c2f9818683f321340fc47e3877230aa3dcc4a11ba2378238cc22b00bd1b9e3178d068dbf124c0d9c417023a0ea47aa81b30eaa001c7c645d388e6086a21bc5d30b9a10aa1e1c3a91cc90dbe425883707f6210205dcb9b001e0dbc05d83f486472e0c6d44321970637fa12fc6331f3506a61d78712824306a41918b5d02422d1c5a983a304be2b9c07a8de114821cec1c086d51daa36240e187e284bf0e8c1e18b630e961f9452041a982420c8c1bd829118b22db45b7853716ba0f0c5b18b530b6612641d381a915ce12f43d589f31e7201e47568aa083530f0c5b18ef10e962a843ee8a4082430c8c5ae812115ce2d4c1e18b631de22a840d48a410f7a17120d4c3c30e962d8a090cb6906462d7407f812116da0e740d4849d16a636241be8b470746378439d87390daa1d24391805b00be00040ec8d3716de138c6b4853f0ade0f4c21b41a986462d7407f813f07862d8c52080111bea1b5c36c86cd0dda127406081550296004c08d807b1d4504865b48b5d0786261c4c187b9148237d436c8c310dda1b5c366801101fe1274060815519ce33240a58017002a06a417a86df04be1c643738321024220ae3208f228f731ee45ae813f093a154477e47b98aa22d7407f813f06fa2d1c5a985b7097a129c1d18de10fee1cec02586d50fc6017a191c3c316c6186463a83e108320e6c5738d710f72045c22d8323154203cc6db85b70f9a325403d47b99ae22db41e18b630c322b9c65184cb00f203f43dc805f0db612046d08b6f0ec3152c2ae43c3878620ac52087611ade2d1a288c12516290f0e4158a410a222d745a98489074a1d845a38b6d06fa0d0c75283e515ce0f0c39d87390e921cd474a8f0d1e6601e41e98ec715410f0e2888b5d07862d4a415cb530ec22d1c01583a50a222d74718873b0daa17146378aa0902329141ae45118ec22d1c2888b0516d114465a98761168e14443cc8a408a2320445738761168e117c008802b0f120ecc5508e410e761d0436a86c100b603e403c85111736095472a451186f2139c65184cb1f0e1442408c81115421d845a3879904a62902408c761168e043409f87fd8106356415447fb9cd640923f5ce3d1bb91d863b08b52838b00440e247618fd61c9c520801f0d5a03340398b6f1f3e1d845b447eb891e0f9c1d48ae70eae0ef4550873b0e721b543918367000237cc02d8b5d01fa1fac6c247f98e9a3a723f7c15f0ab91fae15780788fcf084460947e59c621cec39c86d50e463bb45b18ef10b8a2a823f1c7b91ff91dce11f828f04f91dc63b98c450ee223123efce9d166d1f560158e171f6201ea3c7c37d004a01523b9c6690ee51d461cf8750815f0a2405741fd83c607f237ac4a11e210ffe1ff88d88ccf020c57545d9884237022ddcf290f1d0f3603986f4816b02d41e6457d808625322b4c0ef13b51116222895285670eb42be42a5872e2cb2135c6270731023624e8e32808f011c048408b87ba343a023c26b056629341be8c7504d60acc526837d004a0a944d289a10cce16ec02f81d90bb2011c02a81af07ee15a40e88bfd0a01011e1598a4d04d600941be89a1134a0a94333808d008e022c3e2408d8566293413580251342269415286670b76017c0ec800f011a06022ecc4df03860d7c0c4809700a916ee5c786d50e760a942c38af28ad30acc52689a1134a09ac1be80251ea50ace1528af3094e0f1415280310e761b541598b8f0f3e17642b442b3854a)) (q (ReplayFast.packedGroup 6 0x1a2142c4191dd1095e10687d4847309540508e511d5e02140408d3f0a5e0c9415682e6832334fc12b40ab8156077c0ed80471e92077c05581db008e2c3411c84df03222c9211cc1df0156076c02381d112ba257c69f41d18a9e0ac47a54191816e0214007802b160219e439e86cd138a28b47a783dd1d8e010402940ab89c602aa05bc085016d047e1f48378817b3c844a440b7822e09541ed80a0815707640ed8f490a8a02ac1ce856e815715140e88ba3060a251414282390306061c147819104fa02dc04180ab11ba009c05e402d823e00b454082df023e076412242df83be2a3a122c545073a2e8c2718c10844f117409e411f823e2a1a0fac89102f621fa017c02f09fa0dd208fc02d1502249c49281f5151e047c54286790e761b54630805f01e20b7c1cd8d1d07c2328c26584d70b2d047e0fa8a8f023e089c08f802d150207d4547805f0f320b7a113c6db0daa120439d83bf1d3e0e1c653822683eb07d45428d6f023f047c546802d1502282403d8ef883eb00b454086790e761b546b4805f07c21b0a01ec3b90079047e08f8a85150e07d46e48a0883eb07d40168a8109be0e043b3835d150e0b7c77b805e823f047c70f8a91005a2a0454383a716fe2a3c5828a8905be196402f41f596fe2a3a08fca09023e2a3c0168a810f521b5439d8a8706f6382c62c8a90823f28240168a8700f60dec49389250f2e1f4c36a81f50e76047c7058a910762322208fc11907e61f12016c02d00ea282201ec4490882113c01e402d89ee2a1c0088927124a1bc4542802d00ba1b5439d8e0b15220ec438d8a8f1c920f141d289fb090a2a2c319811f048a2a2238dca87002200b402e86d50e76382c6ad8a90805b00b46ab8a8e805b00440f0802d15051bc65438e070de111161ef84448e0b16442ca84c70a051bc63558a9089ef2a1c03a8a090de22a0c54680111aae2a3c0f084f700b91bc67f38a8c89ef1b5439d8e0b152213dc6f28a84805b249c49286ab005a3d3c5488a85033a262a361c2df0e0a0bfa16fc3f303be0b7c7b7873b0e82318463f85590a6a3d3c0f4819d1ac50b7e7be8a8884b7105407d849906960ef439d86d50e921cc402f85551e45047e08f8cc504b5047e12d811f074e0e941d080431e262c844b186c305be0f4c1ce83239dde176419146c381e203ec4318a90860719046a8425b80221264666849900860f1439d87390e7a1b5439186cd0f3e1714081825b0d86010c39e86cd0e761b543cf85c504b603c41818780823f047c24c83bd0e761b543cf842d0de21c161f9870189c63d22378c11f09320ef439e86cd002231a40ec808309c61bc4007411f808612640088c69077a1cf4366873b0daa1e7c2e2825b023e040c39c872306061b0e04186c3034a3bb46e18ae88d87109405f8f8e84b710b4547825b03be2a0208fc499077a1cec36a879f01e21cf4366801118d2076421680430106047c1548d8f001e004c37880351a7e02fc2f0c3dd0139047e24c83bd0e761b543cf80f1002231a40ec842d1d66080408f430381e200c4216804300f6218c12dc1d9124e0fcc66f802d1509047e008811f199a2b8c0ec81e100ca2ff47a48ae50996137c29b8e0b074e16c439d87a30daa31843988fdb0f3d047e008825b03b2076c0ef804717fa3d3c7a48b29033a137c55883a71bb616c408f8b010fee004c1d98c0d096e11cc1bc425b802233320e4c30312a902de18580b6836f1784164823a8197108c23c40c585121c1438086c30e36096c0624053813a027c12a811880a301440118021039101460288053036e032a248c4910e510f0e29b83c2925b1d8c163490989ce3eba0b1c16311851d8e100844a858f25b4794890901aa0b1c4b4426184da09840e590108ebf0edc257812f1931133e62e8da0897f00447de42438daa38ba115c22b0f2d063e0c784bf0ec61d7c267423f847e090c614432389c20c8a467cadf119e2b72494c39106b508b61168afa923b0c0c340490d83be3012180c6b50b6d0bfe80e9018839f0c0417f88d8832f003c0cb81ce835f06bc0c149019596240407f8a8c920303ec56542b784f20ada46cc01f00d11b963728468919f12342448ada88d311a44674879871a375a061c48f018521c650980f9148d216608180648fcb0e341c7847e8fbf27340d24727805e0ec47c045bb8346288a2c3cca90121154e1c683748a17142c55580fd1519142e07c80f315e111a628588d081c700a407142a98552265407e8958855303fc0818944840b00a41028068836714dc4f940f583b607845af406581220aa40d2806515ae154c59787891526105c651839b01ea28c40d983a50e4e123c1de8b2b0e722c1439a83b30056303470b811b08d2135c3dd83e51c460de22a9c2a9034a121c07a8a310022019456b81b301220e9439383bd16561cec36a84511cfe2a4a154c09100ca2b5c0d982a91cf636e2154c0f51462019456b8ef1152618643ee8b2e81eb019456b874b01ea01941e68ad681eb02440e18b33035e06fc0d2806515ae06cc4b389651db231cc59b8c0d1f3e2caa032c0f5165e06cc4b389650122129c15481a50aa62cac1d183bd0e761b541db8e99152603cc3cf8a31003e3a8c22e806500d9154e15481a50122129c0d98c0d0b76046c09b8a311526030400890088553024407a8b2f0366117c2a98b2b0f32) (ReplayFast.packedGroup 6 0xe8c50f8a2f01561d9c5158dc7107f148c00080f11baa137c5148ca30f77218c42347679c0a00043e242a9817a1eec02182a91286067c57142a98ece0e8c02180ab107e138c38081eb033e15142918d91055120fe594903516491f4e07d802c8ecf0e8c5bf83810ece2b8c0558dc70a46000417f85071baa3ab458f47bb874628b450f807b0156138c7248523000203c465188471baa1e04514479b83c20192381cc6508a11b9e1d18e308c571aac05e85ba833f007c0f58d2d033e3d42307c5a50c1d14f6699853c89ef1b9c0ea44f1882212243818432888b340c6d041d7840e0ee403784f10c2a152c0eb80270b46303c6528cef046e18ac09b8329123900f668e839b07720d741ad84d7007a111427b478b9fd61eea05ec78b017a1e6c41f87d30d5600647028dc9184a07840ce90028fa71aac3e9483f8f161aac05e801900621e6c4258e05107d212e8218b24907f410c59447d383462c9a3cdcc1f0f150a0e29682828f171e2c3cd8ae3017a004433c8dc70e7a07640f086cd0fa51e6e6b8879a902319e439d87e18daa1ea23cdc0bd0f361e2c00883a3010e38c46f28c690e7a1e7c0ec86cd02061f4e66f80648f171e2c05e47c58156371a3cdcadd0f1702ac6e4475b820633aa3a9c51706b51d367898b030e9a0efa05ec031017a2b6403d80ab0f2e1b5439d875315fe36dc7be8afa8ea702ac3cb86d50e76069c61c83bf1afa07dc1d08f70846b07c41ce84e31a1606f411a40bda00a3b3c0d180bd0086382c39d86d50f3e355c58081e115d208040e88f35005a03ec12f8afa8b7701d42dd8a2e8ea3041470c474580e62362395c4b70fed1ca65d3848717510b163f487cd058a1f8238dc3d908a91a863508c508d03255413586808de30e8c73342a78dba03cc15346dd98da00b22c1c5830d7d1b0e0158e17076607dc48483788d3b0df41a1468587461a1234bc3350d7d1a1633c8d2b1b8d196607e81e100bd195e5a68b3b09d62d42324c26704ee072a23fc2cf017211fa2f7c13f205117ae08a85ea83e707cc7724285895a0a12071c20901c517a6188878a8bcb0ea47e7424583d60912156c3cb055900be1d8802e8bb703cc7b64529875e3a5a005c13f00150c9e1a58f88846708cc19342818a5217a20adc06d02b601c20dbc281036d16ae6d2805c8b3f0edc66a459788320f7c1ec84c28613170c819420384060c222b6c8a1114a1a3c44e456b8c3e1794350865e8a5f07a4769408795ba126456d40218042021a292c0b92045148e36e805e850736bc038423b850608ea284c39d09c615aa261c991156d115e1ce8810887f0e741ad443b83a2097a21cc4df1e91103610682c28627076c0234223863203f411143098a96235c7e089f10625059e0b38a1084bf328c05b8d3e84731074311845a82cf03c40b3802d108e03f450689051206328c1f0839b044b02dc69f84d70c96107422d416782ce089450981030e0228320b8c335025e05c20b3c23901e208945098103141a286418481670d0e09542848f4903d23d3c29185251ef222320b3ca19143a127c31c8a1906123d240f48f4f0a46059a11cc0f1044a284c0818a0d14320c2412f840d143a127c11c85b703d2059e12a88a3113a1f5c0b3816b014635743128e5c84732414481833103de0bbc6ae82390c4a17ba206c1e904aa0cd448289031aba3aac3128f491a7e0f747494309920a240c0ec81df14163d240e88d3f07ba08e212fc2251426040c5068639143a18cc117c25503d23aaa112c0f11b6e097c50582251432328c30c84cb142a0e941848a1d19e61cec630822f0abe18cc31d82ef141908be50c80f100b207841178a0c8613328c1cd83e1120a240c25984550836212a112c25f14162414481839f06122874259833d0ea215b42d585db0f3619441c983970832107465684c308ae165c2c9822502ed0c261f0825f141612941cf8905120626a450a8e410e821d6c18488791af231d2184ca170c0a1a1c1cf86330cae1a74305866b1436167c29f88d311e60e0c21d8d1a84bf24144818d711432077c65183e10736186468e84cb09ae28546568e4104be116a176c8f311ea1a5c45e422f942228641178a0b03be39241d28e87073614bc50a422f942e2844198864907be19642078419083a10fc21c8a151c821ce439e87350e8a103450e86c308ae0d242d286b90d0a0c240b9822f05d91b0e03b902c881b123c1d283d30d0e181420685e9117e02fc47c868d107e05c232cca110c920f7c1ec839b142e241448185eb143a17a425286050cb2285425788f3119a16bc5b883828bd712cc2f54659942e1a1c30285e90d0e117c0e886ab143616bc33e8d188c930e6c50b8c71143a1294302864908aa116c2578633142a39043a0875b0d3a19ac3558a1a8c930e6c48289031919165e25986bb08ae19222c1c5830d7115960ef8e488ac330ec2f48e6089bb319c74544d187360e04748835b09a213741ec8cad0c961162267c2cd03be133a2a0c4eb0e563a3a297c63312ad13f62a281ed172513de1ec8cad1e610dc630085ff06e1113e00c8c23075213ac6e243598736106c20e8d0f06b20f7c1cb8d871959112665683d902be3872220c5610aca0e621edc54101390dd61cd83e10ea50c961b184eb09fe23ea173c209189d0b7e138826303950ab623b8e82851f01dc67a8125001a))))) (q (q (q (ReplayFast.packedGroup 6 0x40c07f8ad3008e251c00d442b86920a0405b85730b620e8c1b184eb1c0a004c0008e4903b241240b788d100963abc6378acc86930a0405b80ef074608945b28a050a460bee0ec81db008e09547a4852f03a23aa426b8d4b1d4e3b22140cd8903d609143ae804518dd08967028e0b0002374a05bc075016d02f61f08c751e8a01347a740b781de02f41b180b716d625f476c801b044a03fc07e80f316b201941ba8a9c844b0d8c077897d1db2006c1dc83a3044a347425383bd0e761ce465186d50e46135c02d8f59128108961b180ef12fa3b6400d83a316b2378439d86d513d2017a05bc0ef017a0d8c05b828105f62fe4112804701f203f456a8789003508961cd80f1140e03bc65183e104490bee07f80fb0206006c56a8947008d0a0607780bd140e0bec140843b17f10bee07780bd07461ee4023428181de02f4446801f140e03bc1d18c090a46076417d8ad50a5e3d4474d40b781de02f41d18363050202dc02381db0a4603e407e801b0f1210aa05bcd1d01de0d8c1a480f119460f8405b837509ae3d147ae82cf019a006c0798937077225021a4c2f91a3a0d8c1f08c75022e02dc7a28049069239b43e7428181de02f46c1804709d2011c2838103050113a60ed8eda885724dc76c428193f23b62076c0ed1a963b1a05ecd71017a0a044c0819e85030e741d183630e0210ac140801a8857019429f8d6907a60e7427180fd0a2218cc27489730b9102f61d18363017a1c0421585670036148c3b58aae8acf148c25ec0ff01fa2e42215c1db134e067a05ec39d07460d8c38080bd05033b642e3842a817b006c29f8d89073a2dfc6b484e307720f8c05e86230b9219842ce858e817b1f8c29f856711c2144414084bd068a02f42f780ff01fa125c03c8b87171917266b483e3003e0ee429f839d09c6188c330859d0bf2003c6a9856f812a0612288c56f03b2148a215ced907721f8c3a585c90a2210aa4a4c1db1cc5251e0668424928b3d24023494389b60e0a1cfc39f167125061f08cad1b9a3872453c39b114d24fe1f0893d8472097a49cc8010092212249ac41b14891fce1c1807b0fe50bce0e88f4905e6003a493cd83008d0da600f83691eb5238e2598c428cdb39841dc866c91bb152c1dc8e56885310a4054476791ba0fd22a1c4b108f514ae1c08fc68a13150c3b344db9b12136c0f58545030614ac2844835906a0f321e5c3cb07dd118e67d83fb11c5002633c87390e461d043bd83a309d614dc70283650aee118c00442fb874603ec17d87b983b6148a30ec1251c5514f603a8a4e89d303fc3dc42fb8cf21cec37186d507460d2c07d84151b7a114400080030de238d407084e90c3a0bec29e491d80ee2472492c30f0fcd24760fd8ba519760ee4092820292131b4c76a4907823634e2381c70307791efe3df8b8d00ee0cc47f789f4866f3dac19b490587c231c20b8c7a502e11d16320818d13e501461c0807300a2082c096874492070e0446548fb8022159247cc54b067d23361d188bf83be148a453c3b9007a20fc1c148a38b020e62448ce0514e1212e7028a3e907f347426984df08920d82329c56f0ca616d23e2c4a100351efe03a8a6c82f303340bc8cf88f771e943c6cfab1a211d9e21183988a1f0edc287474d8b4a3062080c1011d851d2603a8a708dbb0ee464d46b79a061fe2315c1ed202917ee63a8d8d070516ee05e8121063a0192298c64117f50bf63318fe28553068c53e427f9eba09f40688fb2817b0c643df401b8c56006c56c82a9160209fc57d801b017a288c17e801f0a96128c2ae8369801e18547bf42fd803602ac681874c84ff006c05e8a23003e2b640558499078a1cec36a805f01f609fa154c01b055235c457d42a980362b640558499078a1cec36a805f02061c0457441f99d5a00b407d88a6833707bc800401b80361aac05e85bb0035023e24f8e6e803b17fc2fd85308037007400d83b90086023c6518d1d0736250c336408f803a02f450f801f00360e8c0438add077a1cec3a4808f05522b8a047cadd073a1f8c6b4840f07a610c463786dc803b006c00e801f011e066c68e80ab0772010c65184cb09ae19e439d8c610ab214d470e8f6b1959066e0558dc700020e8c0fc819b0553096c13fcc6f005907e61d1852301e2218c6c183f2811f02ac1dc808f1b8e000468e839b0746010c65183e109c6135c291895f01e232b46ea823908aa116c58f8d3f04be12b4184408f8156371c00083a3011e37542918b1f01e2218c17f408f8746010c1ce87e30a7e35a427183c907c619e429187390e460da427384c9011e066c07d802d0852175c6ea895a83373754589408f8d6e167c01685d701f6256200ec0ab00360e8c05e8043120e00741c187c50a4600040788dd5145200f43dd401d81560e8c41f87c4803702f4154884b003e0e8c0218767128624f44a08ae50a6e382c3a0877b011e2b842758e051f3e1e342bb8001003a006c56f81f705fa39241db806d192607e40ec813b027209fc824827d1eae066a446c4df190d1d9e15483a30156224444687671b8e382c29180010e7603c46ea8c61163a368443184cb19462402446c88d0cf2371c1cd873b000231846ea8b2119460edc20c84cb1b4d224605e884b003e023e1c081c300aa137c047835e911b0e8c58c8dc704b6148c000802d1e3e37547568b209097) (q (ReplayFast.packedGroup 6 0xe9c79c43cf9e42338a1acc37b06b10ade13b82b682c3112c2a6405782ca058402b408981120f4213cc103065909a604a803f001d072e134827903950cb655180fb16e50a7e00d8af88497216459e41bf8c5e0f3c2eb40d3837e092c19680d3053d141e479850711e906263be8843031112ae25586f5092a2c4a2b3c8cf092e3d7a29fc801100a1a24401453d91ee23d434688bc8a231fb43f482c11005141e34488f689ef1fb44008691100913a64038c9710ad136e187868089a7020c6428fde88df18047874463903e22842018898886f129424c8bf688530ec42148f4288573fdc0484429861e0c2c2ca43df83d6061a1e6c8f711e61a4445e43c9824a128a0bec63d02f90e8e0158e171aee01ea1cac02b0c6d0d9e63285c486cb0f9423343499bf6006a113c22700d50c4e3de8450858f01f40074135894204d2154c3df0891096e18c8f2a8463297c2088d3c83e3210c75a41ef81f6214a0dec1250ea106be2288df3005905f624d8f22826b03fc76a86db0db231fc376831f19b5023607f808c81db04cc09a81af196a3d5c71340e7886e0e6200ec01d012101667bf800e803b16ec7c88ada80130f9c45c4001803a0d8c6bd800100220e8c72480010012039c0768c25033a01640f08f4f0462068c5c840ed8d56016607380011b92016404b40e781ce0b1c0048001003a0d8c6128717033a016402380fd003635ec1188b5881cf0b1c0008011074639240ed8059008d00261d1800100121c5c08183631bf6006c07380591a110026163800881cf0004408806500b3000400883a3077e392439e81d914950026000801107461c5c1df8e4902061cf40ec8a4b008d0006000801d1965000633c80ed0e761b5402c8001003a0d2c0738749034607042078009148e1e740548a12801319140d1801d0576307c10087bf1c8e002453540e781da1cec36a80590002039c684817c837302a4214838f1b5a0f2469f8d0a82fb0d8c00d81a30cb214f2073c0e70002318402c82ef0c6608047a48fc1099614d42ab40e787460164000801d0346248c073825b143503b6355800080b30004109892d003a016448f86ab04020aa42a68d0907ba021412a81110141039e109892d03de095407684d7030d01660f88d6909c63624109892d00b206f42d487a11bda37f202cc01d06c60e0a000ce75003a0e8c1a5836302fa000402c81b9003635ec073822582ce03ec43840e781e202a420781c1024a020c073834d056a31bc01480271a4a3dac49141b99af63e5204bc1e103be019202cc8bf0f36017a000c17d0372016402e8001012e0d8c00e801b1af607a45fe8a511e92059c26f80fb112229b20ffc0fb02cd025e00e80ff01e6059c1ba8ead044901662a8801d074607640ef805917fa025c70587410d823d247a784cb09be06747d38a3a837305f400e83a3117e017c02d81d900023d245fe84df109628ea0bec01d06c606e40be81ff058e011c08180f914de1e240b342c786c600740fe42259baa29aa0ffc1ff00bd05f60dc80ef003a05f4380822484bf059c05480ed071e134c26b8d0a844b247c0e88a51143203ec12f8a6e837300741b181b9003607fc02f80fd1f2a17ec02341ff83fa0c4c51e41fd89c60e7426d8d0a83730d8c00d801d02fa03fc07981670e020dd4537417d80be00740be8701087229ea0bec1d9003a08943808bfd14f902f619880b7840207fc11881fd1f8206e41ca8d60812f29f42b28a3e803b01d400e40419bf2196200ec09703860f3404b81c3008200741b1801b08de19647a78064812f02f404b83630746007402080b700ca040c07c81e10cf2392439c80010e460d9c378817d0c321e241f38a9a82fb2a6430e8b56817b007402080b700ca078476d40b7812e044404c409780820d8c00d8097016e019204bc097003902de02080b7017a185c15340b780820d8c00d84a704aa0b1c1d183c10e761b5402f81d91d5205f406480d1016e08944bc8ec8816f09547548041058e02dc764417d84aa01041638f4903a205f44bc8225016d05f626b8d3f1a96021404f40b79b06260204bce750cb1010602081c3079a01041d1801d03be0d8c00d81c305f2371c45f80011e9e0d22020c041019a025c07880b706ca10ac65183e1014605f41e6442b803a077c6e3801f00e637ac0008dd517d50d9604b80f10082033400e81df0cf21cec630836508560e6c65183e10f12132c05185590abe05fc29a863309ee116a215c01d03be025c020868509d60d9430b86ad155d0d9607880988083025c05b801d06c6006c021804101e603f407881df0cf2371c39d800118c20d2468e839b19460f8426584d70abe18cc22d8f37125632b21a4cdd50bdd01061b1801b01e6010405e8348808300740ef9035017a01046c18ace8083020c21280411e9d0d2630b8900816f0d8c1d1801d03be3b5c00d809701e2040c373873b0daa3a2c0008099003e01cc6f58dd50349026606682551e92028c1aa8ea4812f233400ec075003a0be400e8ca309ae0d8c05b857309fe132c14083e1073634741a480f10b6203bc04b8a05195a007c22d800f18de0214569864b01f2011a04bce0b0e721c8c3a086c109d6118c1b2401d850202dc077842b0702070c26f801d1d220d7c1c78183030a076412a8251012e026471f8667159a3b2a215c28106c60d242158bf301f6) (ReplayFast.packedGroup 6 0x1465838ba7092640c201dc2f900762c1c1c08037096e124c465403b806e121c25b8902806f00dc01d8b5f00a225dc4968121015a07044718b54838302b451c81211efa1cec36a87970b8a076404b8a9b066a03d61578d5c815b28e40008b3f125a2b7c03d80c301821edc1d9802b07c202b41e7822680a3000405d8b3e807700dc02881c105c229dc2b48c05007600045df83b30056004450084451806382c766873b01ea1b540238a5106da2b442e28bec87ff3e646908744838300dc028800105c20ffc27c81c100750b6e1d9802b0c06144c6af8d9c83830ecc015800f17360de406a8f2103820e6c16d8c43194630f475042db876600ac2a58783088a326c2148954838307045f8844503be29ac76782da8383077c0e081a513e6040c1c38522838310b40ef8a5103d2360c3d382db03823b3c78e44f994ae0e0c0ef81a700220d640fa8565014e0d721ffc03705c201441ff44459b061e0c10684a318be19cc6bb82b887ff29d43d486d50e761b6c240801103be00045de89fd13fe0ffc7be8565078a0ec45f58387090a347401e8e0106aa0f64224843582be35221eac54b1cb10b8601b800100760b845df838d86fa00944e48b9b0e3e2e7c1b9838d06ba2ac4066878e85c300042c2807313721e8c0ef85970fae1dfc5e088bf038203c4207817903d202a41f087de807700dc028803b17fe2c7c17087d114ed0b8601b803b00022efc1be8b1f094e232c3cc84b6807700dc028803b05c201ec06187f303be0ecc1ff83d5145229e425386b687ff30047678a7485c300ec02882e087ab077c661435991021ea2170c07b08ca1fca01dc03706d200ec05dc37d01761a7201dc0010086006c01d89b90efe252421d81a4817331341af405180a200dc0008315167d0146028803700020b8401b80b900a20be40008b051786295c0088565120a00ca028c03700a2000418a8bbe80a30c5402842db97de073453c4051806e01440008bb314ae07363de87a880a30a6c01b80b9000226dc4dc8050818712dc06187f6817300dc05c8adf00022cfc5af802b0ef22d841d381cd160a2d520e6ced70872025a05cc0b9006e00045e18b231406243402183b300561de460383a71dae2fc417c835900f6387470b81cd0fad02e601b80b905b50b865828bbe85b72c7c0008bbf182e300c1d382db160a2fb216dc001177e128407f8e6f00220a6c53b412983be335a05cc037017204a417c8001160a2f0452b82d583be3b3a094c39b00860ee460b8001137220fa05cc03705aa000403d804305b604a41bd8f21076600ac1a183f7181a117427c80b91c42182426f81b10a6504a63bf801b02522eca16dcc1700750b5601b829b0077006c0008bb30f8a077c6694037807636dc01b423d960a35ea01bcbcd00762f6411e82db17b614dc16a8bd91696077c1708a610f52004436d86d709021b346d084cb006e2ea418ac37b028102ee05d83f685c3274c4e7805085b72d2c01d8bd9182e1ab45d48a610f52004436986d70db21c8c3668c3105b606940198641020633dc21a840f01523c2216dc6cd09be00de00c8036847b00ec16d8bcd17b22d2c58481df1daa1b6c2408f77012236842658c8704790b6e5ed82db16962c240d28319179a03fc5ec81df1daa1b6c38a8641191d0b6e6c18bda807700ec5ec8bdd05b62f6c5a589d3139e0c5417081a503be03f402f86db090211121b6c65507360cd42f58c710966107420d86bf1a7e0a4c6238184862b274c4e7843a85b700ec5eb8bdd1b0606945a589d3139e0b6c53081a704460b864718b0885b7274c2cb8368845f077c2e3403b80762f6429b8bcd045e0b564f981a4845f2d2c0ef8bcd17ae08bc16d8a610b4e30e45d481f7076600ac6bb8d67157e07a416a42db8ae62f5c2c28ba909d607a441a889e845f2d2c0ef8bcd16123b5436d84811ede368201dc22f17b62d2c5eb8bdd1b062f341708b0917b206940ee863302060b6c53087a9034e00442d38c390db61b5c36c86c5175207dc24086cd186214d41d885930b2a3e643a2856b0d46132c1e9835f06da0ffc01d42e1834a2f345ec81dd1daa27cc36c83891862127429842d581f62142117cbdb17ba08bc16a8b4b17b22f5c0d281dd0a960b6c53085a718722ea40fb83b111ae16541d189f085b7274c2cb42d597b22f340d28641161212dc24e88f4845f08bc5ec8b4b03be0da411ec07b0b8d06de24e82bb05b60b5417088bd116222bc18a81b70dfe1c3c363823d07aa3cfa2e3c1e90fad14f63b8816b0a7d098e34388f504c614f43448c3f11e5098e34388f719ca316c131453d8d0e14f4131c26305d916fe1368d608b773c844e14365906e19f4314839885670ecc015866b074a125439c836505661cd40fb84e71a5e38ec1bc45a99e12105c55e4365876600ac24a83ad0cd61d0439c82b30ef61cd42738d0506f20e241b2459d80e61a0c186812d11b11506348888e879b0f342a0869b0d2623fa2a0c3cd118a1a3c460408f9aa20e1404742638d0619f413185bf0c1912f63fb88010d1e20120fec28103f90eae1d58540833f3ca40cf41d79ed6075a120c4bd1e3d06fe12081be831330ec0c444ab8d0e12aa15bcd29123909b613682b68b2f3ca476c458f884236fa11dc5e3047502262108088864b15cc192454d8736165a111c1db0445112e662869e87a3))) (q (q (ReplayFast.packedGroup 6 0x3240a08f21076600ac06a8157008a3a84637800f04123d441058b9b019e1e341bc83510a02039c71140d183d23d3c0888261039602867a482f304aa0d5400680a0819300ec01b80ad874a0efc39d86d503be148c3cb848f113a07a40158c6f0449027e1dd8c0c80af12cc08a83350a5631c433d817680a33bac3cb403b807600dc0288b0d00ae027c5d681c514ca124c1f3875715860f8400f839b0ad2277c1ad8cab019201240688fcc813f2c342b48b0517be1e64532807b034e339c3678c0d0dda046c66c80f315860f841e74057807600dc0288057175a2c345e8848d096e0f9c3b388e680af02ec0c9405180762f9c2b489df00a2238c5e84051807600dc02884df013e0e0414d80d703860d7c5d6878507ce121c473805710d1027e02884df14ca0c545d68eed0e4a1b547e5879680a3014404f80ac81af040c07d8047128e2b0a056cbad17be277c2cb8be507ce13ac41a876711d5027e2c2805197be1044532801100a22eb41a583a9138a169c36581db0daa1cc402384510a6a35b4561405197be15a44ef802b00a2076c179804680a300ac1d98a65187207dc69783a302362b0c1638de8808b0ec40158444807700ec0288045013e02b401b81950f521b5c36680d7176227145f140d781ae02440ee83e109661ea436b86cd0db612041cd8e610996157c6d0817b0c6627142298e4517c1035e06b8bb117c62b2453440d79c9a0cd425986bd06d902b60288045013e02b453489151226238a056c03b00a2011404f80ad0122077479083b30056035411880d717c508c606a82279e42238a056c0ad14d22454489836c815b077c79083b30056035405680d7987207dc7508c42813f011401b809f047602440ee80d714be1904081805f0db230c411840d7806e00ec0288045044e069c04f823b0122077461c81f704d20ecc69783a3023616a421580d7157909a63d486d918621044243875a84773c8401580d505e507d601582f2813f00dc01d8051008a089c04f809103ba09a40d3823b0c820e0c46a887f03ea199470d86e484d300dc01d8045032b294c1c183e70ece232204fc2270706027c0d3887f0c92386c1fa88c903be234c43f81f508d2065419c87b4813f294c1f3825511921e145cd80b1013d08ee5648ba6844f298c5e781df0f52104436d86d918fe30c42148bab090e1d6c04881110e660ecc01583a31d422b0407d886a809b040c1ff404580a20e3401b803b00a2089c3b3804d19460112056cbe313aa0db2022c037007601441138767009a02b411d8183030e011404a800e8477077c44c889507fa033440f40ad806e07640568ba70e5210440f48091018b040c06240ad807600dc02882270ece013405683e70fea09a447440ad819a07640568ba70e52104457b8ab301f603147d18090818b30cc3ad40ad806204fc1f38513107a236c1498407115a239c25a86b30d52031445d82c911dd01361aa84e5009a0d540bd83e7015a02fc7a3417b976226bc4d988e2815b0f9c289883d11b630ec20380ac809b01340bd823b03ba401a11dc899112a0ff440f80490fad05ee066817f0996118c61d8611067607a40bd40c5907a236c45688bb018a08ea0bdc09102f60f9c41e88db115a22ec20382c911ce1aa4477446383d20244289817b974e1ca42088f990e9e1d6a026c04d189605ec0ef84628a5712cc32a86968a3f225440f83fd1131144e1f3883d11da102446d42279d4a014601d803700a2089c28983e10325144e03d81931a3a0e6c73084cf89ae3c841d9802b00da03540078cad173606de1cc819906f1064e0db8192844f01443cc805106fa00dc25b88cb036f124c2438b0680a300ec3f9805107c23ca40288e61099600ec01b81b709262c2c4a8829f099e2c3c1dc8d1d09ae1d9c4a041b780a20e6c1ad8e61007600dc0db88df0fee0124422840907fa23cc47385e70c22099c1fa41b783be007c7948e61099606dc14f834b075231bc0168513082e1f0458741b7873612ec0ef8e61044e26cc68e84d7195a06dc1f28d150bae191c79b845b1566045c08e8e2f0122315457e41b7803e0e6c1ad8e610ece22643fa817f0092397c63780910b0e06dc559422787360d6c25d81df003e39841f382270ece22643fa817f0092397c41e809108120c6447686b31175089e7a088da836f3d34093cc5500bd014601b80510f0a089c24383d3096e077c473812707ce0a7a028c4b7007600dc028848706d2077c3c388df0f5614ac0db829f0a3e2eba0dbc411036e2c3c1ebc3270e4a0b320dbc7ab03be227407f8ed510d61b4c36c83b50e1630c44f089e50a7614e43ad843307ae06dc048452b97c22c2c28fc5370bea2422289c01f0f063d6c492805880a3007c25b8f4100a102ce059800e89f31e14463403b862a00ea0c9c07b0e55049e208808c8077137c6518037007613e409387a90db230c436984df03262e9c39484110eb63f220c9c7231dda00da093c4df14a6049c6518a5e824f077c48989150822121c28986d30e8e017c3ad80fb0122284412a8083084a049c00787a503260612289c73507ce0ea42088487076a119c53386690f0513e601d803700f613e46bd84b709261fda27cca25053e10a677587a885c3152c1a0820d0bf2009c1618f2f11ad089e25b8050807714ac01d41c1804a0e04625851f0aa63a42056c4b311cd) (ReplayFast.packedGroup 6 0x26e012838d01360322056c0ad0f1d050604180730282034c25280830d0e05ac0f881e903a2007c3a58341096a167413183cd0cba0b64272818682d70e040c4414181061a1c331880301061a1c33180d302820df446a414180021a1c33184a511ea03d425a816b11860c6c778832c81a7020c34380730282064431c81df03260e040f880d303d205ea0c9c68703123b7468b8bce8323050403980830d0e200c0bbc1e903a2197479485bd02ed050603981408313070c26f898e82f71a1c3098cdd179d05060a0808282ef170c2e0819082db0b741e641638c0a07a40c488011142234c479804b02d6222c10b88c082af1294302873f1169050634382fd0121034606888028217150445240f590de059447a40d182c621ba064c3af08de0bca041c74b010502b60e08e1a813b0f0439d86d500022ee4768870116f5020e140803680af30d410c4037806e000c02b8b4f074a020c5718001168602740568a3d00f600441298a9d0d62004c1d9806b021a1d62056cb4f000202ec5a1409d8006015c5a7808315c600dc1d28b59013a37ec51e409d80ae000c0418ae316b203fc5a78001168600dc24b83a50d3a0f9404e8a9d1e663af43aa409d8002366c5a1408380ae000c0908083096625f4064408380ae000c5a7803716b201e424483a50b0a28f400883bd0e7631a436a81d90f3e11440818a9d1c86011a03ccb4f00022d0a02bc09d006e015c03c8003010601ec0568e17181a0c2c06180b1822e1fc2056c001003628cc0568253167a0dd454a40ad8042006a041c0370006048403c8057013a02ec49680ad07361954000896b010502b600d8001167a008607f8497074a3b5c73784f10aaa0082050c62f05d5027604e80790006027e496802b1e420bca04ec09d006e015c03c8003024224140908335074a00045198b3d091e0044718873b18d21b540ec845101ea2a5204ec003024201e402b8073071a000419a892d12d60334370816c80af01e4001812100ae19541cd896f125a020e1f0811710f224f202bc057006e000c0908079010601ec51a8adb1692104407f8df50da61b64376809f076a0b845a8408395b6020c05d8b3b09260f9c1ba809c81072b6c5a484b70176123407f8b3b07ce020c04ec757152d020e085808310ce02c43c2809c80af000c03c8121006e015c05089051691028651a80a1015a0c5459d40ad88220d2c01d8eed0a6a14dc3928b510daa083475d8796814310444b7892d014207d459d40a1969a28d46ef8d8316a1015e0018079024200dc4b7892d01422d24259811509a201cc02b40a1871a0cd459d83e7019a0444039816d1ff6086c54b80fb0f9101e60018121006e02b403c80a100ca025c1d2814f0a4603f450f40a180ca02ec00080d115b101e60a080a1015a24b41138097000201e45194141815a028425980731f39039e2ff8376815b0284032809701ce2b6c07e80ad146a01ec6cc86d90dda050404fc09f167505060e28a34815b2b6c3cc806501fa025c02f86d30e6a1c8c1cd8b3b0bca2a5c056841f059a1b745a840e7896625bc064c92d188502b617c8b4c81430324056806501422b74068d03b0cb1032606483a500ca025c050814f146e01940508001071a2cf2064c09700ca2d242088487018902b60328b4915b6104404b848d0189028604b84110912031204cc7ab0fd5011612a801f03d214bc0078ea91ef500ee1d4838a80470f4c1ed4003806e00ec00185690046011404c801b091e00041d28c9d12921cec3a180470dc61bbc1f0837504aa176c55c4099800226f44718bc8808b011401b803b0006008c2b483a50132006c0008bb7137a0bec76b4099874a00045db848907821cec36a80cd1da2011c12a8111084a028c55c83d301f615c2022c0231af6011203ccfc30f2d01160118003006e00ec1d28001176e29642448011008a39bc08184df128901160008a59002226f42b48e6f1c9237ec07d80ab03722ae2011c0230f32011402cc07b076600ac606845d00b101160118b050076000c0118569006e39043a086c11e420ecc015800f17360de427388e3181629fc0d3846c804702ec001803b008a008c01b8047074a0f0439d86d500f229bc0ed879680f33b44023404580563c84001856905e5008e01d848f006d00860028d0c800700ec0108045006e008c00d885d0e76077c37183a5092e13740018fbb1dae000400f803f06d2003c35b8083157500fe6378ab4804702ec0224021806e00ec022838d074a123c1e0873b03be1b5402f80f10042033465183e11a02028c1f7817f0a3d00861d2848f07821cec0ef86d500be03c4000823f00f22eec4da8ea501422dcc3ce8ab515ee020c0108c6f1b1e348c0118cfd007e31243b482b50a2101e60ef83a507821cec36a805f01e21374002823f019a00042088ed10fd6026413c898916f62bdc041901b004231bc2f983dd1a46202c67e82b500fd011601d804500f6030c6bd807b01862c14651839b1a3a133a022c03b008a000401b83a500f223ec52e4079806e00ec02281df074a0c5447d8e410e76148c36a80ad18ea1e2406881670f3a01e2056c4b501590116022803b006e0c5400084df0192390439d86d51af629547688f49148503261d288fa808b00ec01b804500020e0c1d281df11f62444487848f0a46232c2598a55037203ec50740458462)) (q (ReplayFast.packedGroup 6 0x36ac3118452830f06b468e841907363c841d9802b04023fe40f1854d030226446358443026e0ae416882d302d902ce01582011ff234a4059844282eb19bc2a6415188320e6c1d7854d09860fa40ba858e826312bc20c839b075e15344c884c31356114c1f481150cbe11ec739813102a21a841fc417f87360f84651903f08b505ee1f08f4481cf1804073416d88b621e42378cac802f0e6c1f08764802b005c00a816d02f60004519817f04ae28e20bfca0b082a331451e8489018a360c032417b998a28f40bd817f143e12840b48ead00c905fe6628ef102f728f451c848902d23b7c032416d802a005c51f817b147a05b451f81b300ca05fc7568a3882ff28fc0d980650042294450f417b802a005c0008a3302ef4114122416d82da282a00bc015002e0004008817700362ddc6f9417782ee00441898a9482ef3bc47b08001085a38c46fd873b00361b540de879f055e092a00bc015002d02866d58d3f07c610d46a5401781423efc00b40a1802e00ac266801701420d0c10680a3876600ac70b8d2f1ace04ac0ac81768143005c1068017076600ac790892d1c2e34bc6b3815b025605640bb87271a8631cc0bd824d01460d441ee83e31a962dc431180a082f70bdc42c83ea813f303470b83b3005611c429281b6810f10b40434017802e027c032849902d1005e822824516d6005c54e4179873a15140f68d9306422e0c3294177973617841f840e9856600da05bcb9b07e2109c07440878942021a00ac01502c200043558a5b016e006c005902714b102de4968d09066201dc48880b682db105407d816c82eb00341bc416d8932041e1d387eb000a39ba00ac01502c2041a03cc62d00f105ae4838ff882c308040158f21001e02140b041638b9a18fa0a0c3dd0bb1041e496810682171e940ba4107820e002c00d8d09020e002c00d85370b721cec630810a820f0e9c1a48001085a050408383830b721cec36a879f01e2040c196804713120494620839d154a0d72083c14100020e0c2dc873b0daa1714083808f125e0e74685843f09aa074c1588d4a820f16e439d86d50f3e03c41988077000210b4092878102e6041c25a41419a120e9c3ee8001040235cc0f28e9b1571041e083833100ee3fec09290131c32033c1c9838f072e0aac2df81f31379042e17786330281023e0008ab9002f0d9c70540158d5600540b18017125a172c0088499011e2c840858af51d5a05aa085c1e10215023e0158f21082203141798af4802f24b42e5801107663c84594839d0932005c5908f85035e00b441680fb18f60f4c1914017802210b4720873b0daa1e7c0d78317048100563558163003600044df89c10f8a00446fa80ff0dae1b6436a86cd0dda30c439d816d178e023c0608ce702aa3324718814b002e005417a828719da20ea0b6cdf5105a03fc63d83d31dde10fc26c838282d71ef40d7416983c203620b2c6e90dd61b8c3668f9701b9058e0b18d29000201dc0b2800100220e9424486070e062aea0b2c93b1781058e4968157866e0ada062c1e1018905062ab8fb90ab5023e24f8639011d042e062838518d103d6694802c80f318bc1cc404f80f2013c3568079050216c2075c3af1321013608181db00be1b6c36c84811862013206cc9f30712031206bc3e11c95034e32086db0db21204618818d1155033605a800e8193076c0ef804680e71c9c5cd8c84809f007c03980cd009d02b62db8cc50b69026e2408f988107076c14b4079850201e404d80c901061a1c0b5837d0d0e2d9405687b280f3026c03c80c98b0a0322056c37d0159034624f849517d9032604180c901361a1c0b5807303e2200400086051789032604d80830d0e032417c8bdf0ac2042a064c09b17a2020c34380d7019205ac24d816317bd032604d8bd101061a1c02386630c7a0c6c068409b81921e6404181690136032434382f90ac234741cd80d3022a03d4319895702ca05dc0a0868702ba000429e8b410e0e181445980eb10da21ec06c8a9481eb020c34382f90ac205040008b41094a1ecc30288f3009203d447e40d38282019431d868700022d042528157012e181406982bf114223f416b88b282d30324041868705f2158404d8b4d021718140398800813701cc04d86330106032434382f90ac21d2c0bf853e8137020c064868705f21584039874b02fe026c0ef81891005026e06487990136020c0648033094a0f0439d8c6103be340c2af409b810601cc04d863b045e024204dc17b013605ec03980830192061c343874b02fe0be42b0880303be05b422387671002042c16e81690a3d042e343874b02fe042c08a817883131f5c16e84f682db05b444e41878106032417c86870ac201cc0bd8803090a1d2c0bf83cd05ba077c2b6417f8bfa165c2ce417b8192020c34380731006347432f86250c4202440bd87f7089a111c73081d502fe0b120bdc0730192020c34382f90ac23474242817b0cbe187c25e417b80e6200a0bbc68708b20bb40e4850682cb18cc34384850d2a1a6434584591182072447f40f5888e3d12064c0731ad6020c343816b00e607c406480f5028300044008605168103d6041868702d603245a48b4d0c7218140f888fd02ee198a069c0f51dce23cc0b2886c8193020c34380d302d6050431981f101061a1c0b584a50e9612d413185070bfa165a056c29d0159) (ReplayFast.packedGroup 6 0x54001815109ba0e9c78c8a790436286a0a8c05d000600143f58a791d5a286a0a7c015000601740a783a70f9628ba0a7c01500ba000c26e83c1000a1cec3f586d51c5e28ba095c4a5006e2c142d840ef80ba123c2538a28814f017424c84a7144d02867ff805d8142017400a80030706077c3d4814f06b21b6c1c380a7090215ec2ac40a181de0e6c0e480a081cb0e6c79083b30056385c697807b02ba04ac0a981511a8632b4224845481430664077839b076600ac0508015034e017400182130aa216c401b868706ca15840db80e503ee06f411087e10df506f601583b301aa3474343839b1e4217a431182f30cbd06de343807b097612f20ccc0ef00ba00541d9802b04261f5420c8e1d03320de41f4839b1e4234740d8c0d5098503be1d9802b014200540d3805d0006084c2a881df002230e43d488a9029e0d640fb86db06220e1c37b8485014e385c69787d509021b042ac86330d3201ec0958c79099600dc2d8836105b6160c35c8379055a15fa061c2131f7d028600a800301de035400a80030f521b5439d83c50022077c72483a51d9a030c02e8437036206dc0508bea836f000c0e6801483633df45fa40a19e420284205415187360fc4156871a8187030c00a800301df077c0f840c380860054109807b00ba000c2a8802b1e42385c10685b10186086c48087cd05e6046202ec151002a000c0ef801100ba1b5439d80ef042615441e284a5006e06c42d0877f077d06c60008e41178506462d0803682a3005400181df0022017436a873b01de00040d8819109be03bc0978151095e347463e855d1cc23ea43ca83c704de057a0a8c191002a000c0ef801100ba1b5439d80ef000215441df8151078a1bdc24286331f8a126445a8bba8323005400181df0022017436a873b01de00040c881b1993a0a7a0c8c0150006077c008805d0daa1cec70587a90daa1cec00085511efa22d40a88e9f17720a145e540ef81de064460b8003002a1ea436a873b03be053c1e283a509322c145f7419186f600ac00180150f521b6c63f81df04261f540fb821d033a137c195856f001d056e64e801a81df000c16a8014811f0e9c1598cf28007000c04780ef0379023e04780031af5023e00a800301de023c0008bc71b060546019822e811f005400180ef074e00045db808f1dbe08ba077cd891286000e00180ef02ee0054790821302b629dc0a881b7160a29f42d881d482b703bc00a8213013e054600a80ef000605dc0158f2114de3df439d82f318de1b54064822500bd016600a821300b104c61f081130f750396750815b079902860a0838f08460282068c39b0766005410987d50a9a106407584af0ebe04c410584530c9a19fa001c177002a00ac001820d0946360c46b80c901ca1e5c77b86dc800700ac7908177002a03bc001819105e608ba001c003002a06c410983b31e4203bc3ea8419041238742808d1d02a1000e00a81770362084c2d8802b1e4203bc1168191000603441e0873b0daa1e5c17980c8845b00540bb81b100563c8407782130faa07dc179822d01920e9c61c8c08836306c418a422f8022032472441b181de0ebc00a821306f6137c1af83710faa00ac1058343001e0fb40d8856e845b03240088c691d9a12645fc4105824a1d440548105056a0e4c1464227974634b461683051afd07ae0f58ba31a5a36041ef82e7060a1dca10dc137181906e624c81b88407185410141f388a6193426141c381f2059a0c4cd2d07be09447a84183874e0e945b041618402078c7a784c11ff103a603b8e46802b05840c18015146e0e6c0e48161030600045198015146e0e6c4968a3f074e34740f98e790b620efc0c480e9147106261d9890b031106de68e83b10736152c64d841d036d060e0c181c304330e6c0e441f5873624fa0f8c7970daa1cec36d84811946132c706411f9e4200ac1dc839b1c221f543f7858b023d072672286dc8387060c0b081c300022d140e485fb168507261d3800112d624b40e9814e838724b40b0818303e62c140e481c303e107ce5828f2109c635a46f381eb0edd07c65b585b116be07560748e0a839305840c18b050aa216c40e48037160a3474343860b0aa216c479083b3125a0f8465183cf09ae32b470e853503aa2d9c5b08a9f094a18141d284170f5a378a0eacf21125a3b3c0e9c43b012d07260b0818303872c1479083b31a3a062649684190faa38740cc8150813f00ac1d98b050faa106470e819906f20fa4790839b07c218640c4807b013d060e0b080150306070c5aa83a513d2053a0e1c01502c2000459e82570307058400a8001167a24b45ad83a703862d64705814f0e76076436a879f0522138c4b9870100ca060c07c80fd05be192454c84d315b9070e0b0801516b60e9c0008b3d005625cc496814f03830bcc04b41b7883632b469f8d48830f04544d54161802a05840c38d7b036d02f603b80bd1a1106f60008a58836f000452a4187925a058400a81b7030e02ca086c10d0ff906de35581b71aae29ba0dcc48f14d506de538800b1a52289a0d5c14101410586355816083530e6c20f86dc832b0e6c0d441939e2e05ca0b0c015125a05846bd8f0b00022ee40a78e0b0e761b543cf8193176e065400d81ab0459065603b8234832700044da800b03c22bec5b98077017906461d38fb4831b3fcc36141898736)))) (q (q (ReplayFast.packedGroup 6 0x9f200ac00300e6013c00d84a7003e01640948001002a0f1439d86d51c5e00fa00ac00300e6013c0028369000601cc027801b094e00141dc80590002106400a8671078a04dc39d8243125d005602c81df000601cc027801b0086001464f801480b301cc001804f0036001402c89e919ad0166002807300020ee44b58003009e006c0218b3d094e0f1439d86d50cb2019402ac11703e900561cd8e110baa14d46538e60800b00146b8800300e6013c02a800500b2000400a801b168a2f1c64e873b0daa0dd47178aba80b3000c039804f00aa005400d8001168a2dec019894880ab000402a8d71000901561d38003000a01cc0278043002a006c02a8b43137a252421d804680ab0014039801500aa01640ef86f280b3000c027801b008625ac25381d30ff1015668180048083016425d401580061e64002c001002a000c03a804f0036001459e8f0b008225245b9404180063ca400189b5008900160008015000601045bf800500ea2d142dd804f00363ca402a83a10efe327439d86d51da205e45bd40558006010400a8075000a2d1402787c5013901060008005002a000c03a804f00362d140948bc6800b000400a81fd002a000c03a8005074e013c00d8ed70192025c5a14005800200540018f290e020e9c0018075009e006c70180051dae01044de80448083000c027801b01fe1f1408381df07a2103c3c94015802a02ec001401580e6010400a804300060df401280e700aa01745fc8b1716b20e9c25383c10e761b5430b804505fe032402f405d80aa000c0208073002a017457180ab09320f1439d86d500be185c17f405d80aa000c1be8025075e0dcc0398247094203fc02e85b1001e232c42f8473012634bc61e835e80bb010400183af00860df4012837307da0174073837e80ab000c1be8025075e0dcc1f480410086039c02a407380ea000a02ac39d0a12115a020c585000500861ab85f10985005600a855100060df401280e700ea0fdc2738041030601540398b6116b600845724073800601d42b383c10e761b542a880370d0e12e43a0877b18c2010c29b82b31a6a15e404c8adf16aa01940fb84151daa06ec6978a9b03b2132c0764041800601d41be8043002a00940738041070a0e9c5ad8ae5094e03140394041800601d41be8043002a00940738041010e2b742538e9d0e761b5432c8072810f14dc001837d07ee139c03a8043004a039c0438e9d0e761d0436a877b0af207dc28782a70382017a020c00300ea0df40218015004a039c5ad8ae5008201ce179806480b31a1c01b4015802a084c2a88003004a0ecc02a803700b20e9c1d28f1b1642077c09a4059802a15441098055006e1a1c25c84ab00060df4021802501ce0f0439d86d518c2077c02f889d00b2023c7fa82f3034901660f4824080ab000c1be83f70d3a00942d8851d0a2a02e402a401583be000c1be8059074e005458c80730c2e2b3a039c4a70f95017609d820b1a5d005624c801480b3000c02188bf0c2e0df401280e705e60fca00ac3a7009a334c0fc8af48007005402e800101863c5402c800314aa0e6c1d087128007126402e80c3002a3c54068805d0002005451180ff0005005605080c3074a016400a805d0426027c06b891b123234740728073042204c2050c05900ba02840dc8fa5014d028606183a500b2017404f80d714d6000c05081fe81af027c7d2805881a33bc40ff8003802a1f6400140c380b2000402e80c301a2123c24c84a7094a295c52a801b0e422972068c015000201740618911121e016400181df07821cec0a886d51dae036402f80df0036097c52140c380b2086406180d100b200ac02e84cd0371034602c80150426010c07780a71a3a047a061c0590432027c00a800303be0f0439d86d500be0354790802b00b2017405082f30449028601583c8813f0054061805980b20174001855101a20e9c1d28f1912462484050809e81a3034402c800100ba03ec06b848f0932295c30c8a5481af0164068805d002a084c001855101ae04ac0dc40d781f6035c24c801504261f54790861901e2121402e8917094a218c104820b14e605c443840fb890a000402e80ef01f6129c51140fb876e010c00a821300f601740018f21181a063410d847707d2035c078884707360a9470e40d7802a22fc00140d180b2000402e80030aa2248c52d8921013e123c050c49914f20344538409f8142016600a80010006077c02e821300b20e9c1d2892114f2220402f809f01e203ec807405980b20054000800303be017410983c10e761d0436a8c6118fe1dec02f80f1029e0e242ac855b0bba18cc217815107663c8406a80d703ee087c0c782cb02fe293a06bc3b300561f5475080d70746105c0b340d781ae29aa0c7c0150002000c0ef821d1f5e14340c7417f83ea29c20a7c0150006077c1e0873b0daa017c26e8005000201743f5892314b6248401582f318de070c5274059802a000400181df00ba01641c28389081e0f0439d86d518c2017c2ad842f029e41140a8cd7b14a9053e078817f108d027e52d8a71013e29e202cc01500ba000c109855100b2053c1d383a50066293c5178a790faa03f418c81f70105053e00a805d000613741e080050e761fac36a8a4f0cb228ba02cc01500020174001814f08be0e9426e80050fd6016452d414f802a084c03d814f00ba) (q (ReplayFast.packedGroup 6 0x46638080908203076c6cc40f98182330460a8065052205fa022c22101f2040402280ef0332035c0c68e2f0db21bb436d8c7f03be03cc04881190516088c0fb819d0256096c7a6811b0b3605c2095c319003e0a5c2cd811b02723da40a480bf028e10043c783810b6221a43ca8864820303e4110819e81f303bc06b80f3033208840988183007e030400880f90e02063429b81df1c5e1b1436d86d70db218cc24086cd0dda36846608c1519c239c4265806502fe05c40bc82570a9e0ac4211863081f301ec048811906321ec437e87c28067022c07c80330202063c02241018036004408040f9811600cc09580f903aa011207cc12b0066053c07c80ff02ee3d2426581df0e3105de1128044829f04ac01981cd008904ae02980328203047c07f849d003601ec0608df50dae1b6436686ed198204aa07cc7010067024412080f9012200cc08f8285036d00ce064809100be1b6c36986d909021bb4618814f093a0404758811b031205f401981771a8e08ea0bbc17d063212747bb81c1036605dc2cd41b38e6a06f404184111de60f9c12f418983863ddc09a414f84323ddc0dc40f98122090407c814f0036063c0cf414f83fa024412081db00be1b6437680f91ade053a0bec1db00be1b64376849d04b6046c697817783ee0a020a7c02500f61274606811b04b503e6018801100f6016c36b86d90d9a1bb407c811f093a3304060812b80ba3eb40a540f98022016c36c86ed020207342be81888117022c02780e1822209540e88f491e9e07a426f84e509ae09840e585d71a963a4a054c7230f0e1c2c29b82a50379022e0bb80a9031a0664098809103ba14dc027803f0f52004436989f718360a8c07080650116411406b40e18e460ed47768e25081e05c41f283b7025e150a045c04f007e066411081830056003c03e80e1082e05c4097808b0faa32fc0bf40e181f2038406e82c10236353c04140a98122013c0d98135034a08ec3d486d91862190410481d5020604ac07380a9081e32dc6d6412b8f521b6461886d70d9a1904008820903aa20ac0be81ef003a121c0958c150032053c11a82b7012506ce04881b30536094c0db41b38122013c12881b3038509460648091020600443cb86db0da61b5c36c84810e461b346188f7704a200cc0e0801919ee38947768035037a10047788431082a03b2128c09101921e5c36d84811eee094482280ec84a300ac3cb86db09023ddc2b482250da6306c0818415001e01f406e811b1a5e07dc7a88251186e30e40ce898d03910ade097808a856b08fc117818882ef05dc0fe40eb81d6328c63a8d8d09aa0e0c65683b31b25062627181888567044c6518c751b1a0e0c1d98d7483d7093417441898312009c0f542af83be1aac00d42a780360a9c0e142ad81fe1f4a153c025007e174401741819eae0602152ceed038106463438190854718ec3208178853b077c0ff86390936017c36d86d9090230c46a284128537013c00d40538872014a14cc10d1af50a5e249849d02e1000e00187c68527204c40683fb101d0a361c885490a8e352c1b0402380fa008a143cc5700bd0a1624e816885072c6c048428181fe0c6404140539dbe07a47a78f4903a2098432481cb09ae34fc14c8d4b010a014a13ec0c1093a210213cc4a9093a05e20f0c1e1012100ee1a5803a820b0d34082426d87520d4a022cf29008902f63b180bc83af394c0eb410d8f120432132c26504d909be1db828284d318cc1774175883205d2131cc5b0cfa18a4229425f8aea119a075c4e107c63bba045c1410962022c3f286751a1e095a045c37b06b60d74075808a84af0dec27a8d4b06bd094e00884ee803b19040f780348003000400e424b80023c22123c0010e5109160008656848700042c3424180023c9211fc001122508ee0008be4846b00045f0423180022752117c001122908b60008932844b00044ef42218002272a048c0010121087600089ae84330004587420b800227aa104c00113c507e6000894a83eb00044a741f1800227ba0eac00113cd074e00089d2839b00044a841c980022f7a0e1c00114c907060008bac837b00045ec41bb80022f9a0dcc001161906de0008b4e834b00045a8419980022d220c7c00112dd06360008bd0830700044e3417f80022f3a0bcc00117a905c60008bcc82cf00045ee415b80022c220a8c00114c1053e0008bda826b0004533413180022f4a095c00117d104a60008b4a823f000456d410780022b0207dc001162103be0008b0681db000456140e780022b12072c0011261037e0008abe81af000455e40d180022b1a061c001142102ee0008ab28173000454b40a780022d32050c00114c5027e0008bd6813b0004585409980022f8a04bc00113ad024e0008bae811f00045d440878002294a039c001175501960008ba680bb000459d4059800226ca021c001176100fe0008a5e805f000453440258002289200dc001146900561d7841907310016000804f15b5000e42d804910110006002800300e6013c1b4800300e6013c02180050036000436a873b000601cc027815a800300146628073000200545a180251da2249a012c00300e6013c0218005005e006e1be8025003500be0008005002a33143b08bb6802b000c039804f000a0da40018073009e010c00a802506fa001400dc71f07da039c0178f3d0546) (ReplayFast.packedGroup 6 0x24002806718de04f2033c39b0e6e398479483b7083212b40998e1d08a619bc262864d0bae0214114400587361cdc00f800507360d6c1c080751ad23d6c0744009800602441cd873700ea013c1a2800101f6010c033807107ea12ec0b38493001101c603a8121009e03ec2cd81f701fa020a033c07507360d6c1c087370ac202b4027800300020d1445b88c107f6101445d85d31179000e1cd835b070201d4027800300ce01c405680a5026e0e7c01b40a58006019c1cd8075009e01c473087371e5204f41db84190732131405285d31dc207c468a864a814b01d40278003027a10641cd806700e207c4794845308aa0b8c172818080e319540878f730279019e1cd835b070201d403380710c0a029a038c07507360d6c1c08687015a39842658737009e360c3028235013a01cc03884fd039101c608d81df1b421db43ba8735105a079c717809f026e041a033c39b0e6e0d6c1c086870ac201d40568e6111ca019c2b08075015a013c14f809d064a360c10c406780ea1a1c05684a911e6174c47683fd1271000e1cd8737003e000c002c59b019a0edc20c83991b9e120c256858d026219fa001c39b06b60e0439b801f07ea000c00283f9009201ac08b8d1280970f3407440059c9e1582001c39b0e6e0fd4063839b00ea013c25d8655021e1a1c1ad83810e6e3984794801f000a000c03381cd02ba02940788879009601c2052c075009e0734052406787361cdc1ad838100ea013c25d8655021e001400180490d0e019c6b480e9006e0ee416183010d5e1604274843d1c39029603a804f09761a1c79481170cb6215435a803680cf0e6c03a804f09761954087868706b60e047308f29003e03c443c807101e608b4025cd7501d2083c13f400580ea02e400280f30189000e1cd835b00ea013c25d86550d0e0aec1c087371cc2000c3578105006d000e025842d00ea013c0018067014a21dc2048872814b0a2417a8145015e02940fc81f5053e027438e8709031606842768c53110d019e0258049019e0dbc1498817105e177c17a8215104a04447a3400380960124067842d00ea013c0a9815d02d60a4c40a8143042a000c4118833087a019c2b188a30b6105ae201814510e9057614f83e702b5054e06783fd07f60dbc14988190bbe0bd410a8827109204462b185b10b1215cc2fb8838819f033c08883fd07f6206410b8820822304442018897042e2212088c815042e206a067c0cf0222102444182171125044644482171135033e40b82171039031e03a804f0976195400f806b022e21e2062c075017204a400286df00b9024e07381a30175022e6fa86d90dda022a01fc6ab0065008e0058092801b00cc66281c3055e00fc0068033018e33140e18151090e1044067811b0046009425b80ff1f7e0a1c02f8e3307fa1b4c36c87350dda30c4235814d0866122c33483110c6600bc2d286ba804733140e18125018607fc232811b02ba054c0ac80c51bd238cc42780230121033e66281c302a21044117823f181a34bc7a18207041e031403d809102221e94212878d03fe3c0a063c151010e01b43a38cc50386121c208875b011b360c048406d841a152c1d483e7090e0ee420887230e6a09b4233811b0cd201c42cc801306d50036019822f047e00fc0b58177018e32ec085800d040e16943a68eb7065209242638237051a1464281400d804a127465d8ead018610540ff8cc5038608bc11f801b03be02341e9820d076e01bc036811b0a5a0034143824d19a1031e0bb8677045e08fc0bc807b025e12c42058e3708fa108406780c71cda202c3ea4179845e08fc10385a50e9a0cfc26383910a920a346a5835b0a2e06ac1c1417782ee0242085ccbb076e04bc2588ba5021505de66281c3041a183c47c801b0faa16841c1804c82d700bc66281c3007e1aac00d82a71de20a720a7ccc50065051e0ef818c827314dc1d541338b9e108c098847f08f104c6211826a820b15140f68ee281f314dc68240e98b6200da022c537089d00ce0198045044204c407480650346191408280d700ca068c03a803f1aae063429b80f91fda05c207cc417007503a6694813101de002c6ab818c81bf08ec0d181c0808b00cc0228d5701d202a406f80111bea1b5c3668cc10126002c0e040e98066355c07c849d01fe03a4095c0750386002c09a40f99aae011410c81b901f204ac120828282573e1403a80250022056c243841106060a0a07cc075004a06e400882ad005a03e436986d91862213407d812b09de02447fc8141183610547908213125a046c09d8d4d01ba0a8403e833304020794576819704de093c0f5412b837203e4369802d055a14dc0ad83ad02d503e603a8025002206ba074c0c113b237d206fc075026a068c04340a98432068c14f408b893a333a022c077042624b403a8d571a120cc402287db024a3bc43a882ab040a38540ea8225045e074c1e18058808b355c684804503aa02f2022c075008a08bc05e4045840203a41258d29008a03b405d83c301bd01160088077066227d40ce820101d234a4022834b003202a43648747007209a40f740459a52016405e4033811600cc0228617008a0664077813100f600fc060801101f206340ef87a90db61b5c24086cd1b42330460a84cb00ca05fc10d8c0d06f60d0c0998d5f06bd03e601f801101de03e436586d50202))) (q (q (ReplayFast.packedGroup 6 0x941cd807700ce054409a8537075a19ac02580870766385c3ed836503ee030c3d7877701f1012e017813500ce054433583ad0a6e00840128077047e08bc1a5804b0466030c20b88610e5e1db43bd8d3501f215dc04881f709d6045419880a11fb2064c11b404b869600bc09a806702a219ac1d685370042009424283e70096103c20b80c3021204941478123016e0c34478406f87ce012a033c00f00bd018e3118c2e80bf008401240139d8237d2007c063001e004c3a583b700be10642578c7d1c3a0e6c313867f04e6193c01582cf0f2a0d6c1b08453030e0e0c26c830880c7004c3af8032801f018c03384b1076e017c00780d502e9003e05a8795004e003a026c05d00ca01340e0406780c604bc25880130e96019a034cac90469019e7d483b70066106468e839b00520fa40d84063896204bc6e7805f802600ca014ccb10c35004e2668bfd041a04bc62f8013071e102c7788027005636cc1db88dd03d20f544f880ad0a36120c3ca832a80270edc64d83970b3e1334014802b1b661d2c009892d031e017c6858c53041a112a02fc421072e017a009c74b00ce00346628421072e167c266802b00c6004c1108183031a0194564805f02fd018e6628421072e3bc407280bb01da08b4564805f020d004e3a58067001a0044266801308a21b5c3668e7d198a10841cb859f0e96018c112856900be0722031c74b00ce003400884510db230c436d848108420e5c2cf812f03be01a4031806f00e2017c426820a80e321340f8405f9a1e0d841ae8d4b00be1322037c4b11bb1018e2668029005636cc3a582311a16025c2658c530df2112c04c8063021501a6266802700560b3a033cc7d095e0bc420c84cd004e00ac097839b059e1e542e181870f22114a02fc4fb09e60e0a02cc0331ee616ba027c545044e30b40e889350c5500be0178021008203ea025cd9508cd010603a804e80430104000802107c200ca010c021011901060108091001a08fc117804b008204ac1dc80548083006c020802f063e012c0e181df027e01ec006802101220164254805f0db61b6463f86ed16fa39c40a681f7017e046c034811707c20d3a020c04b027e01ec0068021012205ec32a839b022e0f846518c750532393c6c587fb008230341c14059801a03cc14c80c280831484020404b82320086010823f045e012c006839b1a3a19b401ec03d077234741ec82a906aa10d4453404b804200340258d710255012e010800d1ae2008400d8319001a34741cd822f047e04fc0e181dd009632c41b085b10996135c65680590df631842af86330c76114c01784ad01d1016600d81dd043e07dc03d80a1026a038c70b850502de021a025c021006f0f840064021806e0082024cf2100b100de1f0800080430aec09f8017803e003c042808100020254637870d07c600cc1dc83691ed63d6c1068c5f0c2a3d5c0b181bf00420612004c3b90402099461081d7040601ba002c32f13d9000600283b91ad2000403a804f003e00dc265835f06fa0da46c18bfd041a3d6c02482590122235c0ec800f0236090c15c89f100fa02d40658009090a005c18c8169036d00de0028d69000200dc024c0750332013c0a3801f06d2360c1068f5b04b2235c121800f0236035c150805f00fa036a01bc0051ad201d4027801f06d2360c5fe8f5b04b2024412181d9001e046c03e805f1bd21b6c05c809b01d9005e0048127029900266f4802c800b000401940038cee0642000cf2900ea013c1cd8e6106b60e04000826704e609ec00180ad0ac20d1c68e8d6909ae32b400483b91c3a057c04480048013099c03a804f04e60d1c05680090d0612ec025400984f60edc04484c2800b00dc25d86810799000e1cd873706b60e04730800104ee314c13d827304ce3ca400f800307720d0410686dd0a96012413783cb0b32164c35386a507f1000e343839b06b60e0403a8003095a03a42718e6080071a1c000827b07360d6c1c08e611e5201d400180e9076e106404481f280070e6c033400187360d6c1c087371cc23ca403a801f000609d400283f500020024343801701d2019e3288e88802f0e6c39b835b070239841388c5304ea3ca400f83b9042224942cc8397098a114c326894080130e6c39b835b07023984001827118a6007c03a80ad00120844492859080130e6c1ad83810ac201d405680010e6e007c001800507ea013c13183f90092073c22e8017079a344c07d804301a2059c07886de8003007c001800500ea013c00084ba800b0edc09d8d9680030e6c000873706b60e04730800304e2314c79480750d0e12b4002830b061e002407483b91d71002613a865a800b0e6c256800100061a1c13a835b07023ca403a801f0fce196c074400180060e6c1ad838100ea007c0028001095a00243f38d6901d1002600084ad000a0e6c1ad83811cc201d4185830709c6235c0744001800a024403a804f000212ec09d8070800b0e6c1ad83811cc201d4027801f0d0e0d1400080ad0ac212ec45b88c100120292001c39b06b60e047308075009e007c00180050d0e0d1400080ad0ac222dc460808300ce12ec052cea300921024414406780ea013c34383450002019c460408380ea013c34383450002230445b800900cf101445e400980ea013c3438345097611d41db84190ee2188c2f684410cbd001603a804f003e) (ReplayFast.packedGroup 6 0x14019820d1ca60ee40078049005611946978d67014604b40ac83431a861c9c3c68351001100460a78005800600140058799003a000c002800b0f32012400a801100790056002803b0006002c02480150022008a00ac00300160ecc015845d181a043400a8ca30996012409f80f30032078438c8465007100160028021006233fc00280210062005c00ec003009203540754017802e001409f8021006200f470b81f7076600ac22e8c0d0006012400c80910632032402b81008033035429480b0802f001409f8021006200f4606811b0766000c02481a70462005c0e487a9021a015436c850b01221bb40608642802f0ecc0018049009d00166b88017000601240088017000a02740d387990019005e001829f008233fa002c003009200140558041057a005a002c0d50f32000c0248005002f0acc008c3b307c20e6c089823901aa328c0158d1d00aa310c26b84b319e205b2002c0d50f3204341d98003009200f470b805503ee090c61b4003800a000c0108031007a0d8c00880171976328c11e81a918a6237200bc011000a000c0108031007a0d8c6518d71047a132c27f8029002e010c3ff4017802e01a411d4017897e00bc0e44011806600140018021002227a42d54005801e01040068017006627a4002805102e100166628041001a003c0028387075200940de85a70032027c31c804502cd0016020800d002233140078d830122040c03086d30dae1c8c03686cd000a06f467b80d280330104006801113ed005e0208cb2800b0104006800f1dda0092001c001001a008c0018d71047a06e4564809c800700040068011003200f401180ab039a15f407787970b4e1b4c36b86d9013a1c8c3668c3109be00cc662828d1dda06e401a815b006e2e14016884d03de007407d86330122000c2d0833f000a202a000c57d039a00041f0801f05e6005a023c0ff00c9001e003804c8007001c0014045800e064200dc0070035010e0038244807f001c161403d800e01ea01dc007036d00e600381a48053001c2d84025800e04a2011c007023d005600380b88017001c02e400987ba0f8c0128d4a800f355c0048007001e074c05e4007800e00e414f800902b6084c49681ad007e0582003c03900160054011820100ea003400880f300b61b5c36686d31836055400381e30c6900560058039001200ec04780150ec2019200ac009011e081c00a8075001a0044079805b0db230c40248213125a03dc24e80431bde00a412483d3070624a201dc075001a03041038011001603cc02d86d90dda305c697811b02960524242831100760a5c13c85a5009619dc418819b191500ee00582071a5e046c01c804901e6005403a800d0022016c36c86ed0182052c24286d70d9a1b4c60d86db0902084c496803d02aa001c06e83891c01002e00a800b007e00ea01cc213125a00fc03a800d06c600e4116802d00a63a1445380d680730d8c01c80468053168c103804b0e9a09242798391051a352c3a9400980120114014806f008f1aac0544009808a002412e8032808b117c0594029802a00fc014802d001600ee35580e6805300fc0148d29017500a6014803f042624b400a8075001a00ec0e28537005a055c0734029983e00fc22f805f008e01d400680bb038a00b400480e707ce00541cd81070706011409c80d108c200a425984f8801301dc0044047807e017c1cd840f0dba00fc00a80e7001603d201cc075001a00440798dba802b00e46948067006606e403881bd083200e41cd801500ea00340608213125a3c841d981410a52328c1f08b05008e13140e4806308a6016425681bb0ac2181418e8849052a2302038c03f01da01be0798075001a004420b8ce1023a0592033c03f01da00e40158075001a081c1ca8c130372046c0798067037a105c67086e90dc61c446e14067807e03b401c8395037203cc03a800d040e00ac609811b011606540c6403980ea003401c81c1037a003c0dc80df1d0a1d840c6403980ea00341098039125a07040e28157037100e611d8067082e01d400681c100663bb4248872d03761b4401c85ad19fd00e601980df09660cf403a800d0382006403b8225042624b4762887d00ee01d400680110071019e01f80ec80bf092c0b8841701ad008e01180a8801300fc0044053807e024a01cc19d038e06d401c8c731979012e1dc867300a500fe025803e80a715242ca40238046037a025c075053100de01b800f026e103201bce99007d00be0ef822a804b01e403f401b81c2014a006c00d00420094017801b026a0ee41cd823f045e00dc1b0811318ea08e41dc839b041a326c750841b0056343c1c1401b803600be0068021004a08fc1178c428037019c0a883ad0ae6003402582b50736006c0e181df0042009401b84b30b6600bc335805f0186105c1b084cb0f820d2c3d7808707660d9202fc2990019012e15a81c3001a080402f8077051e385c03b80c3010e0e6c025878b0269012e033815107520d2c20b804b005e01dc29b866b076a0c9c3b687551a6a024408a833103ce046c0b9848500dd012e02580670b5a16940108151014204d401280770f12030c20b82011c2e0f5c043404b80420094025833d0402008401280771c2e08dc63a8ca30a4e0e0a025c021004a0e6c03b823f00ce012c1dc8337072a07ec1038cbb09b61c12025c02f0042)) (q (ReplayFast.packedGroup 2 0xfc03582550422009c7d04007800a000c020800f000208f40198065029e091c4f481c101b20052002c001182e2c140194001800e0014001800100e6002c032829f00260082000c007000a00ac0198001006200f41a04001800e00340108000800f01040088005000600241c18007002b006c04840098006) (ReplayFast.packedGroup 1 0xa000c003829f004200c4000823d000a000c003829f004200c401e800b043a0004024803300ca011c1dc827d01160c6408d809109be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26968 : (runProg 6 (evenMask 217) (s26968,get4 s26968 0) p26968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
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
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h36 h38 h44 h56 h71 h74 h82 h85 h98 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u70 := (R u6 Z247 6)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s26968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4898 u8 8) u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z6680,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u44 Z2230 44),Z7844,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5381 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1395 27),Z7295,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2433,Z3260⟩,⟨⟨Z687,(R Z5871 u56 56),Z687,Z687⟩,⟨(R u91 Z1585 91),Z7458,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2642,Z3564⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z6488,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u98 Z1860 98),(R Z7707 u104 104),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2836,Z3841⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4963,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6782,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u101 Z2313 101),(R u121 Z3136 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z5503 u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1447,Z7342,Z1447,Z1447⟩,Z2450,Z3291⟩,⟨⟨(R Z750 u7 7),Z6022,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1628,Z7481,Z1628,Z1628⟩,Z2685,Z3620⟩,⟨⟨Z996,Z6522,Z996,Z996⟩,⟨Z1958,Z7730,Z1958,Z1958⟩,Z2890,Z3891⟩⟩,⟨⟨⟨Z175,Z5034,Z175,Z175⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6828,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2362,Z3178⟩,⟨⟨(R u44 Z583 44),(R Z5747 u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1504,(R Z7373 u104 104),Z1504,Z1504⟩,(R u57 Z2499 57),Z3326⟩,⟨⟨Z778,Z6303,Z778,Z778⟩,⟨Z1654,Z7656,Z1654,Z1654⟩,(R u101 Z2732 101),Z3694⟩,⟨⟨(R u82 Z1030 82),Z6595,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7789,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2932 121),(R Z4756 u8 8)⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),(R Z5154 u36 36),(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u91 Z1378 91),(R Z6858 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2385,Z3207⟩,⟨⟨(R Z643 u5 5),Z5799,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1543,Z7430,Z1543,Z1543⟩,(R u98 Z2584 98),Z3441⟩,⟨⟨Z816,Z6342,Z816,Z816⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z7680,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,Z2784,Z3778⟩,⟨⟨(R u6 Z1115 6),(R Z6621 u104 104),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u98 (R u74 Z2161 74) 98),(R Z7813 u104 104),(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,(R u57 Z2953 57),(R (R Z4834 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4912,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z6764,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u44 Z2239 44),Z7849,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3096⟩,⟨⟨(R u65 Z447 65),Z5394,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1400 27),Z7301,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2437,Z3265⟩,⟨⟨Z701,Z5982,Z701,Z701⟩,⟨(R u91 Z1592 91),(R Z7463 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2647,Z3575⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z6500,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u37 Z1885 37),(R Z7711 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2841,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5008 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1233,Z6788,Z1233,Z1233⟩,(R u101 Z2322 101),(R u121 Z3143 121)⟩,⟨⟨(R u27 Z524 27),(R Z5550 u36 36),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1475 85),Z7348,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u44 Z2454 44),Z3302⟩,⟨⟨Z754,Z6246,Z754,Z754⟩,⟨Z1641,Z7486,Z1641,Z1641⟩,Z2690,Z3647⟩,⟨⟨Z1009,Z6530,Z1009,Z1009⟩,⟨(R u37 Z1969 37),(R Z7771 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2898,(R Z4499 u56 56)⟩⟩,⟨⟨⟨Z185,(R Z5051 u56 56),Z185,Z185⟩,⟨(R Z1330 u10 10),Z6834,(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2368,Z3188⟩,⟨⟨(R u74 Z593 74),(R (R Z5764 u36 36) u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1513,Z7383,Z1513,Z1513⟩,(R (R Z2537 u81 81) u97 97),Z3351⟩,⟨⟨(R Z798 u8 8),Z6316,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1658,(R Z7661 u104 104),Z1658,Z1658⟩,(R u101 Z2740 101),Z3743⟩,⟨⟨Z1035,(R Z6607 u104 104),Z1035,Z1035⟩,⟨(R u121 Z2096 121),Z7795,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2937 121),(R Z4760 u8 8)⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),(R Z5168 u56 56),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1382 91),(R Z6862 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2404,Z3211⟩,⟨⟨(R Z666 u69 69),Z5820,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1548,Z7435,Z1548,Z1548⟩,Z2597,Z3470⟩,⟨⟨Z822,Z6458,Z822,Z822⟩,⟨(R Z1788 u36 36),Z7684,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2801,Z3799⟩,⟨⟨(R u85 (R u82 Z1126 82) 85),(R Z6625 u104 104),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z2207,(R Z7817 u104 104),Z2207,Z2207⟩,(R u121 Z2975 121),(R (R Z4845 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4933 u56 56),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u71 Z1194 71),(R Z6771 u104 104),(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R u37 Z2278 37),(R Z3102 u108 108)⟩,⟨⟨(R u74 Z491 74),(R (R Z5469 u36 36) u56 56),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1423 91),Z7305,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u44 Z2441 44),Z3271⟩,⟨⟨(R u74 Z709 74),Z5996,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1606,(R Z7467 u104 104),Z1606,Z1606⟩,(R (R Z2670 u36 36) u56 56),Z3596⟩,⟨⟨(R u91 Z967 91),(R Z6504 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),Z7721,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2854,Z3875⟩⟩,⟨⟨⟨Z141,Z5022,Z141,Z141⟩,⟨Z1248,Z6818,Z1248,Z1248⟩,(R Z2351 u38 38),Z3155⟩,⟨⟨(R u91 Z548 91),(R Z5689 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1482 85),Z7352,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2471,Z3308⟩,⟨⟨Z760,(R Z6262 u104 104),Z760,Z760⟩,⟨Z1646,Z7638,Z1646,Z1646⟩,Z2697,Z3663⟩,⟨⟨(R u82 Z1019 82),(R Z6571 u104 104),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1996 101),(R Z7775 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2908 u104 104),(R Z4733 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z5098 u56 56),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z6838,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,Z2375,Z3198⟩,⟨⟨(R u74 Z605 74),(R (R Z5779 u36 36) u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1532,Z7389,Z1532,Z1532⟩,(R u98 Z2570 98),Z3359⟩,⟨⟨Z804,(R Z6320 u104 104),Z804,Z804⟩,⟨(R u98 Z1749 98),(R Z7665 u104 104),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2753,Z3749⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z6611 u104 104),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R Z2112 u97 97),(R Z7805 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2941 121),(R Z4776 u8 8)⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),(R Z5269 u36 36),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1387 91),Z6872,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2412,Z3236⟩,⟨⟨Z671,(R Z5834 u56 56),Z671,Z671⟩,⟨(R u27 Z1554 27),Z7440,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2620,Z3508⟩,⟨⟨Z826,Z6470,Z826,Z826⟩,⟨(R Z1812 u97 97),(R Z7697 u104 104),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2805,Z3814⟩,⟨⟨(R u82 Z1134 82),Z6653,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R Z2219 u108 108),Z7836,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2980 121),(R (R Z4860 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4949,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1222 u8 8),Z6776,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u101 Z2304 101),(R u57 Z3112 57)⟩,⟨⟨(R u74 Z504 74),(R Z5484 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1428 91),Z7337,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u44 Z2446 44),Z3280⟩,⟨⟨(R Z721 u70 70),Z6010,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1620,Z7477,Z1620,Z1620⟩,Z2677,Z3614⟩,⟨⟨(R u91 Z980 91),Z6514,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7725,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2858,Z3881⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5028,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1253,Z6824,Z1253,Z1253⟩,Z2356,Z3172⟩,⟨⟨(R u91 Z557 91),Z5725,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1496,Z7367,Z1496,Z1496⟩,(R Z2485 u104 104),Z3313⟩,⟨⟨(R u71 Z768 71),Z6286,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1650,Z7642,Z1650,Z1650⟩,(R u37 Z2706 37),Z3689⟩,⟨⟨(R u82 Z1026 82),Z6584,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z7785,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u57 Z2915 57),(R Z4748 u8 8)⟩⟩,⟨⟨⟨(R u6 Z264 6),Z5146,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R u27 Z1363 27),Z6853,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2379,Z3203⟩,⟨⟨Z621,Z5789,Z621,Z621⟩,⟨Z1539,Z7425,Z1539,Z1539⟩,(R u98 Z2579 98),Z3376⟩,⟨⟨Z808,Z6328,Z808,Z808⟩,⟨(R u98 (R Z1759 u97 97) 98),Z7675,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R (R Z2776 u38 38) u56 56),Z3754⟩,⟨⟨Z1095,(R Z6617 u104 104),Z1095,Z1095⟩,⟨(R u98 Z2148 98),(R Z7809 u104 104),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z2947 57),(R Z4827 u8 8)⟩⟩,⟨⟨⟨Z396,(R Z5294 u56 56),Z396,Z396⟩,⟨(R u91 Z1391 91),Z6876,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2429,Z3246⟩,⟨⟨(R u6 Z679 6),Z5850,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u27 Z1564 27),(R Z7453 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2630,Z3545⟩,⟨⟨(R u82 Z920 82),Z6480,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1817 u97 97),Z7702,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2829 u56 56),Z3823⟩,⟨⟨(R (R Z1169 u7 7) u21 21),Z6664,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u44 Z2224 44),Z7840,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4886 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4899 u8 8) u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1178 85),Z6688,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2233 44),Z7846,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3052⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5382,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1397 27),Z7296,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2434,Z3262⟩,⟨⟨(R u6 Z691 6),Z5966,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u91 Z1586 91),Z7459,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2644,Z3566⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z6489,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7708 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2837,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4970,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6784,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u101 Z2316 101),(R u121 Z3137 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z5504 u56 56),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1450,Z7344,Z1450,Z1450⟩,Z2451,Z3293⟩,⟨⟨Z751,Z6024,Z751,Z751⟩,⟨Z1629,Z7482,Z1629,Z1629⟩,Z2686,Z3642⟩,⟨⟨Z999,Z6523,Z999,Z999⟩,⟨(R u37 Z1959 37),Z7731,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2892,(R (R Z4035 u8 8) u56 56)⟩⟩,⟨⟨⟨Z176,Z5035,Z176,Z176⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6830,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2365,Z3180⟩,⟨⟨(R u44 Z585 44),(R Z5748 u56 56),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1505,(R Z7374 u104 104),Z1505,Z1505⟩,(R u121 Z2516 121),Z3337⟩,⟨⟨Z780,Z6304,Z780,Z780⟩,⟨Z1655,Z7657,Z1655,Z1655⟩,(R u101 Z2734 101),Z3696⟩,⟨⟨(R u82 Z1031 82),Z6596,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z7790,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 Z2933 121),(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5156 u36 36),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1379 91),(R Z6859 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2394,Z3208⟩,⟨⟨Z656,(R Z5807 u56 56),Z656,Z656⟩,⟨Z1545,Z7431,Z1545,Z1545⟩,(R u98 (R u82 Z2586 82) 98),Z3443⟩,⟨⟨Z817,Z6344,Z817,Z817⟩,⟨Z1765,Z7681,Z1765,Z1765⟩,Z2792,Z3786⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),(R Z6622 u104 104),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u98 (R u74 Z2163 74) 98),(R Z7814 u104 104),(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,(R u57 Z2956 57),(R Z4835 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4915,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z6767,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u44 Z2242 44),Z7850,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u74 Z486 74),(R Z5412 u56 56),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1402 27),Z7302,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2438,Z3267⟩,⟨⟨(R u74 Z703 74),Z5984,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1596 91),(R Z7464 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2649,Z3578⟩,⟨⟨Z936,(R Z6501 u104 104),Z936,Z936⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7718,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2845,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5017 u36 36) u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,Z6789,Z1235,Z1235⟩,Z2325,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z541 91),(R Z5598 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1476,Z7349,Z1476,Z1476⟩,Z2455,Z3303⟩,⟨⟨(R u71 Z755 71),Z6252,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1642,Z7634,Z1642,Z1642⟩,Z2692,Z3649⟩,⟨⟨(R Z1011 u18 18),Z6532,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 Z1970 37),(R Z7772 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2900,(R Z4659 u56 56)⟩⟩,⟨⟨⟨Z186,Z5054,Z186,Z186⟩,⟨(R u82 Z1344 82),Z6835,(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2369,Z3194⟩,⟨⟨Z596,(R (R Z5770 u36 36) u56 56),Z596,Z596⟩,⟨Z1516,Z7384,Z1516,Z1516⟩,Z2541,Z3352⟩,⟨⟨(R Z799 u8 8),(R Z6317 u104 104),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7662 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u101 (R u85 Z2742 85) 101),Z3745⟩,⟨⟨Z1040,(R Z6608 u104 104),Z1040,Z1040⟩,⟨(R u121 Z2102 121),Z7796,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2938 121),(R Z4761 u8 8)⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),(R Z5174 u56 56),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u91 Z1383 91),Z6869,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2405,Z3219⟩,⟨⟨(R Z668 u69 69),(R Z5828 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1549,(R Z7436 u104 104),Z1549,Z1549⟩,Z2600,Z3471⟩,⟨⟨Z823,Z6460,Z823,Z823⟩,⟨Z1791,Z7685,Z1791,Z1791⟩,Z2802,Z3809⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),(R Z6626 u104 104),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z2209,Z7833,Z2209,Z2209⟩,(R u121 Z2976 121),(R Z4852 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4934,Z88,Z88⟩,⟨Z1201,Z6773,Z1201,Z1201⟩,(R u37 Z2281 37),(R Z3103 u108 108)⟩,⟨⟨(R u74 Z492 74),Z5473,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1424 91),Z7332,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u44 Z2442 44),Z3274⟩,⟨⟨(R u74 Z710 74),(R Z5998 u104 104),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1608,Z7474,Z1608,Z1608⟩,(R (R Z2672 u36 36) u56 56),Z3602⟩,⟨⟨(R u91 Z970 91),Z6510,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1895 101),Z7722,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2855,Z3876⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5025 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1249,Z6820,Z1249,Z1249⟩,(R Z2353 u38 38),Z3158⟩,⟨⟨(R u91 Z550 91),(R Z5702 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1483,(R Z7362 u104 104),Z1483,Z1483⟩,Z2477,Z3309⟩,⟨⟨(R u71 Z761 71),(R Z6264 u104 104),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1647,Z7639,Z1647,Z1647⟩,Z2699,Z3665⟩,⟨⟨Z1021,(R Z6572 u104 104),Z1021,Z1021⟩,⟨(R u101 (R u71 Z1997 71) 101),Z7782,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R Z2909 u104 104),(R Z4738 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5127,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u82 Z1348 82),(R Z6848 u104 104),(R u82 Z1348 82),(R u82 Z1348 82)⟩,Z2376,Z3199⟩,⟨⟨Z608,(R (R Z5783 u36 36) u56 56),Z608,Z608⟩,⟨Z1533,Z7392,Z1533,Z1533⟩,(R u82 Z2571 82),Z3372⟩,⟨⟨Z805,Z6325,Z805,Z805⟩,⟨(R u98 Z1750 98),(R Z7666 u104 104),(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2758,Z3750⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z6612 u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2117,(R Z7806 u104 104),Z2117,Z2117⟩,(R u121 Z2942 121),(R (R Z4803 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u71 Z384 71),Z5277,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u91 Z1388 91),Z6873,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2415,Z3239⟩,⟨⟨(R u6 Z673 6),(R Z5847 u56 56),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u27 Z1558 27),Z7441,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2621,Z3538⟩,⟨⟨Z827,Z6472,Z827,Z827⟩,⟨(R Z1813 u97 97),Z7699,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2806,Z3816⟩,⟨⟨Z1136,Z6654,Z1136,Z1136⟩,⟨(R Z2220 u108 108),Z7837,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2982 121),(R (R (R Z4864 u8 8) u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4957,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1223 u56 56),Z6777,(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u101 Z2307 101),(R u57 Z3117 57)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5485,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1429 91),Z7338,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u44 Z2447 44),Z3283⟩,⟨⟨Z724,Z6012,Z724,Z724⟩,⟨Z1621,Z7478,Z1621,Z1621⟩,Z2679,Z3615⟩,⟨⟨(R Z985 u81 81),Z6515,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7726,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,Z2886,Z3882⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5029,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6825,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2358,Z3173⟩,⟨⟨(R u91 Z558 91),(R Z5728 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1500,Z7368,Z1500,Z1500⟩,(R (R Z2486 u104 104) u108 108),Z3314⟩,⟨⟨(R u71 Z770 71),Z6288,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1651,(R Z7652 u104 104),Z1651,Z1651⟩,(R u37 Z2708 37),Z3690⟩,⟨⟨(R u82 Z1027 82),Z6590,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7786,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u57 Z2929 57),(R Z4749 u8 8)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R Z5148 u36 36),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1365 27),Z6854,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2380,Z3204⟩,⟨⟨(R Z639 u5 5),(R Z5792 u56 56),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1540,(R Z7426 u104 104),Z1540,Z1540⟩,(R u82 Z2580 82),Z3378⟩,⟨⟨Z811,Z6332,Z811,Z811⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z7676,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,(R (R Z2777 u38 38) u56 56),Z3756⟩,⟨⟨(R u6 Z1109 6),(R Z6618 u104 104),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u74 Z2150 74),(R Z7810 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z2950 57),(R (R Z4828 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),(R Z5307 u56 56),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u91 Z1392 91),Z6878,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2430,Z3247⟩,⟨⟨(R u6 Z680 6),(R Z5863 u56 56),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u27 Z1565 27),Z7455,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2632,Z3546⟩,⟨⟨(R u82 Z922 82),Z6482,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u98 Z1847 98),Z7703,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R Z2830 u56 56),Z3824⟩,⟨⟨(R (R Z1174 u7 7) u21 21),Z6666,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u44 Z2226 44),Z7841,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4887 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4900 u8 8) u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1180 71),Z6692,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2235 44),Z7847,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5387,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1398 27),Z7298,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2435,Z3263⟩,⟨⟨(R u74 Z698 74),Z5968,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1590 91),Z7460,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2645,Z3569⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z6490,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u37 Z1879 37),(R Z7709 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2839,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4971,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1230,(R Z6785 u104 104),Z1230,Z1230⟩,(R u101 Z2317 101),(R u121 Z3138 121)⟩,⟨⟨(R u27 Z518 27),(R Z5505 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1469 u21 21),(R Z7345 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u44 Z2452 44),Z3295⟩,⟨⟨(R u71 Z752 71),Z6234,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1634,Z7483,Z1634,Z1634⟩,Z2688,Z3644⟩,⟨⟨Z1006,Z6524,Z1006,Z1006⟩,⟨(R u37 Z1960 37),Z7732,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2894,(R Z4175 u56 56)⟩⟩,⟨⟨⟨Z177,(R Z5038 u56 56),Z177,Z177⟩,⟨Z1307,(R Z6831 u104 104),Z1307,Z1307⟩,Z2366,Z3181⟩,⟨⟨(R Z586 u10 10),(R Z5749 u56 56),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1506,(R Z7375 u104 104),Z1506,Z1506⟩,(R u121 Z2519 121),Z3339⟩,⟨⟨Z783,Z6308,Z783,Z783⟩,⟨Z1656,Z7658,Z1656,Z1656⟩,(R u101 (R u85 Z2736 85) 101),Z3727⟩,⟨⟨Z1032,(R Z6605 u104 104),Z1032,Z1032⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7791,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2934 121),(R (R Z4758 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u71 Z334 71),(R Z5161 u56 56),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1380 91),(R Z6860 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2395,Z3209⟩,⟨⟨Z660,(R Z5811 u56 56),Z660,Z660⟩,⟨Z1546,Z7432,Z1546,Z1546⟩,(R u98 (R u82 Z2587 82) 98),Z3463⟩,⟨⟨Z818,Z6450,Z818,Z818⟩,⟨(R Z1786 u36 36),Z7682,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2796,Z3792⟩,⟨⟨(R u85 Z1123 85),(R Z6623 u104 104),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z2170,(R Z7815 u104 104),Z2170,Z2170⟩,(R u121 Z2973 121),(R Z4838 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4928,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z6768,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,(R u44 (R Z2249 u36 36) 44),Z3100⟩,⟨⟨(R u74 Z488 74),(R Z5439 u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1421 91),Z7303,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2439,Z3268⟩,⟨⟨(R u74 Z704 74),Z5986,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1597 91),(R Z7465 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2651,Z3579⟩,⟨⟨(R u27 Z941 27),(R Z6502 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1889 101),Z7719,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2847,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5020 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1237,Z6790,Z1237,Z1237⟩,Z2329,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z544 91),(R Z5628 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1477,Z7350,Z1477,Z1477⟩,Z2464,Z3306⟩,⟨⟨(R u71 Z758 71),Z6258,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1644,(R Z7635 u104 104),Z1644,Z1644⟩,Z2693,Z3651⟩,⟨⟨(R u82 Z1016 82),(R Z6569 u104 104),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 Z1972 37),(R Z7773 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2903,(R Z4711 u56 56)⟩⟩,⟨⟨⟨Z187,Z5055,Z187,Z187⟩,⟨(R u74 Z1345 74),Z6836,(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2371,Z3196⟩,⟨⟨(R u74 Z602 74),(R Z5771 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1521,Z7385,Z1521,Z1521⟩,Z2542,Z3353⟩,⟨⟨(R Z801 u8 8),(R Z6318 u104 104),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7663 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u101 (R u85 Z2745 85) 101),Z3746⟩,⟨⟨(R u85 Z1072 85),(R Z6609 u104 104),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u121 Z2106 121),(R Z7803 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2939 121),(R (R Z4764 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),(R Z5187 u56 56),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u91 Z1384 91),Z6870,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2406,Z3233⟩,⟨⟨(R Z669 u69 69),(R Z5832 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1550,Z7438,Z1550,Z1550⟩,Z2604,Z3472⟩,⟨⟨Z824,(R Z6462 u104 104),Z824,Z824⟩,⟨Z1799,Z7686,Z1799,Z1799⟩,Z2803,Z3810⟩,⟨⟨(R u85 Z1130 85),(R Z6627 u104 104),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2214,Z7834,Z2214,Z2214⟩,(R u121 Z2977 121),(R (R Z4855 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4943,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1206,Z6774,Z1206,Z1206⟩,(R u37 Z2285 37),(R u57 Z3106 57)⟩,⟨⟨(R u74 Z495 74),(R Z5477 u56 56),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1426 91),Z7334,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2443,Z3276⟩,⟨⟨Z713,(R Z6000 u104 104),Z713,Z713⟩,⟨Z1614,Z7475,Z1614,Z1614⟩,Z2674,Z3603⟩,⟨⟨(R u91 Z971 91),Z6512,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1896 101),Z7723,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2856,Z3879⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5026,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1250,(R Z6821 u104 104),Z1250,Z1250⟩,(R Z2354 u38 38),Z3166⟩,⟨⟨(R u91 Z554 91),(R Z5716 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1487 85),Z7364,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R Z2482 u104 104) u108 108),Z3310⟩,⟨⟨(R u71 Z764 71),Z6282,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1648,Z7640,Z1648,Z1648⟩,Z2700,Z3668⟩,⟨⟨Z1022,Z6580,Z1022,Z1022⟩,⟨(R u101 Z1998 101),Z7783,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2910 u104 104),(R Z4740 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5140,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z6850,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,Z2377,Z3200⟩,⟨⟨(R Z616 u108 108),(R (R Z5784 u36 36) u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1534,Z7395,Z1534,Z1534⟩,(R u98 Z2573 98),Z3373⟩,⟨⟨Z806,Z6326,Z806,Z806⟩,⟨(R u98 Z1752 98),Z7673,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2762,Z3752⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z6614 u104 104),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u44 Z2118 44),(R Z7807 u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2944 121),(R Z4806 u8 8)⟩⟩,⟨⟨⟨(R u71 Z385 71),Z5282,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1389 91),Z6874,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2418,Z3240⟩,⟨⟨Z674,(R Z5848 u56 56),Z674,Z674⟩,⟨(R u27 Z1559 27),Z7442,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2623,Z3539⟩,⟨⟨Z828,Z6474,Z828,Z828⟩,⟨(R Z1814 u97 97),Z7700,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2821,Z3817⟩,⟨⟨(R u82 Z1139 82),Z6655,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R Z2221 u108 108),Z7838,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4879 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4958,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6778,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u101 Z2310 101),(R u57 Z3123 57)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z5490 u56 56),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1430 91),Z7340,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u44 Z2448 44),(R Z3285 u56 56)⟩,⟨⟨Z728,Z6018,Z728,Z728⟩,⟨Z1622,Z7479,Z1622,Z1622⟩,Z2680,Z3616⟩,⟨⟨Z989,Z6516,Z989,Z989⟩,⟨(R u101 (R u98 Z1937 98) 101),Z7727,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,Z2887,Z3886⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5032 u56 56),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6826,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2359,Z3174⟩,⟨⟨Z560,(R Z5734 u56 56),Z560,Z560⟩,⟨Z1501,(R Z7371 u104 104),Z1501,Z1501⟩,(R (R Z2487 u104 104) u108 108),Z3315⟩,⟨⟨Z773,Z6301,Z773,Z773⟩,⟨Z1652,Z7654,Z1652,Z1652⟩,(R Z2722 u21 21),Z3691⟩,⟨⟨(R u82 Z1028 82),Z6592,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7787,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2930 121),(R Z4750 u8 8)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R Z5149 u36 36),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1372 27),Z6855,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2381,Z3205⟩,⟨⟨(R Z640 u5 5),Z5793,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1541,Z7428,Z1541,Z1541⟩,(R u98 Z2581 98),Z3380⟩,⟨⟨Z812,Z6338,Z812,Z812⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z7677,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,(R Z2778 u38 38),Z3763⟩,⟨⟨Z1110,(R Z6619 u104 104),Z1110,Z1110⟩,⟨(R u98 (R u74 Z2152 74) 98),(R Z7811 u104 104),(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,(R u57 Z2951 57),(R Z4830 u8 8)⟩⟩,⟨⟨⟨Z406,(R Z5309 u56 56),Z406,Z406⟩,⟨(R u91 Z1393 91),Z6881,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2431,Z3258⟩,⟨⟨(R u6 Z685 6),(R Z5869 u56 56),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u27 Z1571 27),Z7456,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2639,Z3550⟩,⟨⟨(R u82 Z924 82),Z6484,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u98 Z1848 98),Z7704,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2831 u56 56),Z3833⟩,⟨⟨(R u85 Z1175 85),Z6674,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2227 44),Z7842,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4888 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4910,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z1184 71),Z6704,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 Z2236 44),Z7848,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3074⟩,⟨⟨(R u65 Z443 65),Z5392,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1399 27),(R Z7299 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u44 Z2436 44),Z3264⟩,⟨⟨Z700,Z5972,Z700,Z700⟩,⟨(R u91 Z1591 91),(R Z7462 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2646,Z3572⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z6491,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R u37 Z1880 37),(R Z7710 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2840,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4976,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1232,Z6787,Z1232,Z1232⟩,(R u101 Z2320 101),(R u121 Z3142 121)⟩,⟨⟨(R u27 Z520 27),(R Z5532 u36 36),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1470,Z7347,Z1470,Z1470⟩,(R u44 Z2453 44),Z3298⟩,⟨⟨Z753,Z6236,Z753,Z753⟩,⟨Z1640,Z7484,Z1640,Z1640⟩,Z2689,Z3645⟩,⟨⟨Z1008,Z6528,Z1008,Z1008⟩,⟨(R u37 Z1961 37),(R Z7770 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2896,(R Z4355 u56 56)⟩⟩,⟨⟨⟨Z184,Z5039,Z184,Z184⟩,⟨(R (R Z1328 u10 10) u18 18),Z6833,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,Z2367,Z3187⟩,⟨⟨(R u74 Z592 74),(R Z5761 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1507,(R Z7376 u104 104),Z1507,Z1507⟩,(R u121 Z2525 121),Z3341⟩,⟨⟨Z796,Z6314,Z796,Z796⟩,⟨Z1657,Z7659,Z1657,Z1657⟩,(R u101 Z2738 101),Z3742⟩,⟨⟨Z1033,(R Z6606 u104 104),Z1033,Z1033⟩,⟨(R u121 Z2093 121),Z7794,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2935 121),(R Z4759 u8 8)⟩⟩,⟨⟨⟨(R u71 Z336 71),Z5165,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u91 Z1381 91),(R Z6861 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2403,Z3210⟩,⟨⟨(R Z665 u69 69),(R Z5819 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1547,Z7433,Z1547,Z1547⟩,Z2594,Z3465⟩,⟨⟨Z821,Z6452,Z821,Z821⟩,⟨(R Z1787 u36 36),Z7683,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2800,Z3793⟩,⟨⟨(R u85 Z1125 85),(R Z6624 u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u44 Z2175 44),(R Z7816 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2974 121),(R Z4842 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z4929,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R u71 Z1193 71),Z6770,(R u71 Z1193 71),(R u71 Z1193 71)⟩,Z2276,(R Z3101 u108 108)⟩,⟨⟨(R u74 Z489 74),(R Z5460 u56 56),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1422 91),Z7304,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u44 Z2440 44),Z3270⟩,⟨⟨Z707,Z5994,Z707,Z707⟩,⟨(R u91 Z1598 91),(R Z7466 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2668 u36 36) u56 56),Z3589⟩,⟨⟨(R u27 Z945 27),(R Z6503 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1891 101),Z7720,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2853,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5021,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1243,Z6791,Z1243,Z1243⟩,Z2339,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z546 91),(R Z5634 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1481 85),Z7351,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2465,Z3307⟩,⟨⟨(R u71 Z759 71),Z6260,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1645,Z7637,Z1645,Z1645⟩,Z2695,Z3661⟩,⟨⟨(R u82 Z1018 82),(R Z6570 u104 104),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1995 101),(R Z7774 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2906 u104 104),(R Z4719 u56 56)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5095,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1346,Z6837,Z1346,Z1346⟩,Z2374,Z3197⟩,⟨⟨(R u74 Z603 74),(R (R Z5775 u36 36) u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1524,Z7386,Z1524,Z1524⟩,(R (R Z2565 u18 18) u34 34),Z3355⟩,⟨⟨(R Z803 u8 8),(R Z6319 u104 104),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z7664 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u101 (R u85 Z2746 85) 101),Z3747⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6610 u104 104),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u121 Z2109 121),(R Z7804 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2940 121),(R Z4765 u8 8)⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),(R Z5188 u56 56),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1385 91),Z6871,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2407,Z3235⟩,⟨⟨(R Z670 u69 69),(R Z5833 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1552,Z7439,Z1552,Z1552⟩,Z2618,Z3475⟩,⟨⟨Z825,(R Z6464 u104 104),Z825,Z825⟩,⟨Z1811,Z7687,Z1811,Z1811⟩,Z2804,Z3811⟩,⟨⟨(R u82 Z1132 82),(R Z6628 u104 104),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R Z2217 u108 108),Z7835,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2978 121),(R Z4857 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4944,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1212,Z6775,Z1212,Z1212⟩,(R u37 Z2291 37),(R u57 Z3110 57)⟩,⟨⟨(R u74 Z501 74),Z5478,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1427 91),(R Z7335 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2444,Z3277⟩,⟨⟨(R u74 Z716 74),Z6006,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1617,Z7476,Z1617,Z1617⟩,Z2676,Z3613⟩,⟨⟨(R u91 Z979 91),Z6513,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1901 101),Z7724,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2857,Z3880⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5027,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1252,Z6823,Z1252,Z1252⟩,(R Z2355 u38 38),Z3167⟩,⟨⟨(R u91 Z555 91),(R Z5721 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1493 85),Z7365,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R (R Z2483 u104 104) u108 108),Z3312⟩,⟨⟨(R u71 Z765 71),Z6284,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1649,Z7641,Z1649,Z1649⟩,(R u37 Z2703 37),Z3670⟩,⟨⟨Z1025,Z6582,Z1025,Z1025⟩,⟨(R u101 (R u71 Z1999 71) 101),Z7784,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R Z2911 u104 104),(R (R Z4747 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5145,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u82 Z1351 82),Z6851,(R u82 Z1351 82),(R u82 Z1351 82)⟩,Z2378,Z3201⟩,⟨⟨Z618,(R Z5787 u36 36),Z618,Z618⟩,⟨Z1535,Z7423,Z1535,Z1535⟩,(R u98 (R u82 Z2577 82) 98),Z3375⟩,⟨⟨Z807,Z6327,Z807,Z807⟩,⟨(R u98 Z1755 98),Z7674,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R (R Z2774 u38 38) u56 56),Z3753⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z6616 u104 104),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u44 Z2129 44),(R Z7808 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2945 121),(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u71 Z387 71),Z5289,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u91 Z1390 91),Z6875,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2421,Z3245⟩,⟨⟨Z675,(R Z5849 u56 56),Z675,Z675⟩,⟨(R u27 Z1560 27),Z7443,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2626,Z3543⟩,⟨⟨Z829,Z6476,Z829,Z829⟩,⟨(R Z1815 u97 97),Z7701,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2827 u56 56),Z3820⟩,⟨⟨Z1148,Z6656,Z1148,Z1148⟩,⟨Z2222,Z7839,Z2222,Z2222⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4885 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4962 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6781,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u101 Z2311 101),(R u121 Z3132 121)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z5499 u56 56),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1446,Z7341,Z1446,Z1446⟩,Z2449,(R Z3290 u56 56)⟩,⟨⟨(R Z749 u7 7),Z6020,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1626,Z7480,Z1626,Z1626⟩,Z2682,Z3619⟩,⟨⟨Z995,Z6521,Z995,Z995⟩,⟨(R u101 Z1939 101),Z7729,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2889,Z3890⟩⟩,⟨⟨⟨Z174,Z5033,Z174,Z174⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6827,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2361,Z3175⟩,⟨⟨Z565,Z5735,Z565,Z565⟩,⟨Z1503,(R Z7372 u104 104),Z1503,Z1503⟩,(R u57 Z2490 57),Z3316⟩,⟨⟨Z777,Z6302,Z777,Z777⟩,⟨Z1653,Z7655,Z1653,Z1653⟩,(R u101 Z2729 101),Z3692⟩,⟨⟨(R u82 Z1029 82),Z6593,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7788,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2931 121),(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R Z5153 u36 36) u56 56),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1377 27),(R Z6857 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2382,Z3206⟩,⟨⟨(R Z642 u5 5),(R Z5798 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1542,Z7429,Z1542,Z1542⟩,(R u98 (R u82 Z2583 82) 98),Z3437⟩,⟨⟨Z814,Z6340,Z814,Z814⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z7679,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,(R (R Z2779 u38 38) u56 56),Z3776⟩,⟨⟨(R u6 Z1111 6),(R Z6620 u104 104),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u98 Z2160 98),(R Z7812 u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 Z2952 57),(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z5378 u36 36) u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1394,Z6882,Z1394,Z1394⟩,Z2432,Z3259⟩,⟨⟨(R u6 Z686 6),(R Z5870 u56 56),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u91 Z1584 91),Z7457,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2641,Z3563⟩,⟨⟨(R u82 Z927 82),Z6486,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1854,(R Z7706 u104 104),Z1854,Z1854⟩,Z2834,Z3837⟩,⟨⟨(R u85 Z1176 85),Z6676,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2229 44),Z7843,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4894 u8 8) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26968 ok26968)
