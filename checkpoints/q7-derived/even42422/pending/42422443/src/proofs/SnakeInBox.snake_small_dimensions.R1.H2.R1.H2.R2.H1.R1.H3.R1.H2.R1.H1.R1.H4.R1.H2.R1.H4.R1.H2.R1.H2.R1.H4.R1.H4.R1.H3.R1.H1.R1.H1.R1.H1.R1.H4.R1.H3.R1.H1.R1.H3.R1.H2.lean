import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s24490 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657945423896) (lf 57349) (lf 57349)) (node (lf 1342130966965370924) (lf 140749501890574) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 131956429430990) (lf 7305631310497920057364) (lf 131956429430990) (lf 131956429430990)) (lf 16980599019)) (node (node (lf 1206988891270258692) (lf 138553498501216) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106114751766697) (lf 16577593424) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159933780124) (lf 8781713113267584204826) (lf 123159933780124) (lf 123159933780124)) (lf 70926620958785)) (node (node (lf 10404369013426501156891) (lf 7084324430306089467934) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 855787295844221082) (lf 8707655911099364409352) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 13208400238163494748198) (lf 140749300564016) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3309867)) (node (node (lf 53328528793625) (lf 9372062987713613070400) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744817) (lf 8707863078881247084556) (lf 141300197744817) (lf 141300197744817)) (lf 70926083956785) (lf 12080734260))) (node (node (node (lf 1204363) (lf 105563719991326) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 846775146571595802) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761367) (lf 7305757411287486660628) (lf 1761367) (lf 1761367)) (lf 16980599021)) (node (node (lf 14161191059) (lf 9150287705672744402968) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 6493884492663606050824) (lf 33538661720085) (lf 33538661720085)) (node (lf 140202833862863) (lf 9445624766435030515744) (lf 140202833862863) (lf 140202833862863)) (lf 9482770506747171569856)) (node (node (lf 33537319477269) (lf 9371729710346070769708) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311901) (lf 720652908340822028) (lf 68723839311901) (lf 68723839311901)) (node (lf 1941613) (lf 122059079008326) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 8265006124671624773784) (lf 806225706286743560) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 581699) (lf 792718200033984526) (lf 581699) (lf 581699)) (lf 1007733) (lf 774704907143184412))) (node (node (node (lf 11074117765) (lf 117659287601196) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 1062947929088426016) (lf 130304812884109) (lf 130304812884109)) (node (lf 712729) (lf 9445732846229017837588) (lf 712729) (lf 712729)) (lf 141304358985967)) (node (node (lf 7822230220957885309074) (lf 9371720692151699734552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466535) (lf 6493920521460625080328) (lf 1466535) (lf 1466535)) (node (lf 8657838161) (lf 8781496945983028166692) (lf 8657838161) (lf 8657838161)) (lf 3293453)) (node (node (lf 10805813397) (lf 9298276000423524368428) (lf 10805813397) (lf 10805813397)) (node (lf 139101174472877) (lf 8781343810401557757964) (lf 139101174472877) (lf 139101174472877)) (node (lf 1135039063399416036) (lf 130856782774366) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178861)) (node (node (lf 125906229469349) (lf 1112518859460280328) (lf 125906229469349) (lf 125906229469349)) (node (lf 663561) (lf 999895880608120846) (lf 663561) (lf 663561)) (lf 8121131109) (lf 783720902490964012))) (node (node (node (lf 891803995751907463) (lf 105565196386356) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 104465417232550) (lf 1112511165563125808) (lf 104465417232550) (lf 104465417232550)) (node (lf 1794259) (lf 103364428267546) (lf 1794259) (lf 1794259)) (lf 70927023841377)) (node (node (lf 2214797321) (lf 9297933718055750565916) (lf 2214797321) (lf 2214797321)) (node (lf 12416622745) (lf 9445426594857286320136) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 9445804912619148918820) (lf 15504023779) (lf 15504023779)) (lf 3293467)) (node (node (lf 105014166282395) (lf 9298276001523035996206) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575599) (lf 8781442889593360089100) (lf 12953575599) (lf 12953575599)) (lf 9372026984762366017742) (lf 3375485)) (node (node (lf 10920724715757726105608) (lf 12013633548) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5436465167) (lf 14898937870) (lf 5436465167) (lf 5436465167)) (lf 2040055) (lf 1135023663659057236)))) (node (node (node (node (lf 155655) (lf 139648178307096) (lf 155655) (lf 155655)) (node (lf 4094042157) (lf 846775146168942612) (lf 4094042157) (lf 4094042157)) (node (lf 16107962577) (lf 8781370836397368541204) (lf 16107962577) (lf 16107962577)) (lf 17114816731)) (node (node (lf 94568470126730) (lf 139654083887216) (lf 94568470126730) (lf 94568470126730)) (node (lf 864788446912544936) (lf 14899634270) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1826911) (lf 7305703374689027883040) (lf 1826911) (lf 1826911)) (lf 141304358904001)) (node (node (lf 8043492070650799079562) (lf 6862999530218191224862) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004372998078618) (lf 8781496930589865377800) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1108016365720846534) (lf 8707755018878469062716) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3326257)) (node (node (lf 10625612834976808796184) (lf 9150666047623862812768) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557105825) (lf 140746884644876) (lf 106115557105825) (lf 106115557105825)) (lf 141303419363537) (lf 14362435670))) (node (node (node (lf 1089541) (lf 94569274638376) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 999897533902471194) (lf 59927477723173) (lf 59927477723173)) (node (lf 122609976533143) (lf 8191246162823429537812) (lf 122609976533143) (lf 122609976533143)) (lf 17249050861)) (node (node (lf 1220629) (lf 6862900447727854010392) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 666607512983814152) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8265145767599913156766) (lf 122056528871456) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162371)) (node (node (lf 88521223397525) (lf 8855274919476792344620) (lf 88521223397525) (lf 88521223397525)) (node (lf 95509714830349899919687724) (lf 9395355660) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13429788191944845590572) (lf 129755660517446) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293515)) (node (node (lf 303139) (lf 720650715156185096) (lf 303139) (lf 303139)) (node (lf 15302557828) (lf 10334978062) (lf 15302557828) (lf 15302557828)) (lf 2007219) (lf 1144000076588236828))) (node (node (node (lf 1351813) (lf 138550008840236) (lf 1351813) (lf 1351813)) (node (lf 1062952877965025420) (lf 806241101328810020) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6510256153) (lf 8781713109969049321492) (lf 6510256153) (lf 6510256153)) (lf 141304358756543)) (node (node (lf 10671562903) (lf 8265105198911463276568) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 8191020976244990836744) (lf 2023615) (lf 2023615)) (node (lf 15101321425) (lf 8707755005684329529380) (lf 15101321425) (lf 15101321425)) (lf 3244303)) (node (node (lf 103914386137229) (lf 7084360467899201519662) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084401006900703232156) (lf 87970325725196) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1135039063399366828) (lf 130857722298476) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342701)) (node (node (lf 8412490009117514285188) (lf 806225706555179020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1486246157188972610) (lf 12616957966) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16712114405) (lf 1080958477897957420))) (node (node (node (lf 756688309476966532) (lf 131953878499386) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130854635823270) (lf 891816092325429308) (lf 130854635823270) (lf 130854635823270)) (node (lf 16846151899) (lf 8707755000186771390490) (lf 16846151899) (lf 16846151899)) (lf 70927023808577)) (node (node (lf 101715094446217) (lf 8264952078723155656732) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711688377) (lf 87970057289736) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 7674737344151785357360) (lf 15504007331) (lf 15504007331)) (lf 3211553)) (node (node (lf 122606218076311) (lf 8265105214304626065460) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 8781496932788888633356) (lf 12819325087) (lf 12819325087)) (lf 9372026984762097385646) (lf 3359103)) (node (node (lf 97318121824393) (lf 1112519959240359948) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449862223) (lf 15972810766) (lf 7449862223) (lf 7449862223)) (lf 2039929) (lf 1117024658312331376)))) (node (node (node (node (lf 9518817198302440767492) (lf 117658213859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3020201997) (lf 1112511163684077588) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 7674584206371291693076) (lf 14430134419) (lf 14430134419)) (lf 9372081034554964132026)) (node (node (lf 1216014782356905990) (lf 5829873772398985314328) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1080969475564863656) (lf 15973376110) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 69825498701855) (lf 9445525687243228184608) (lf 69825498701855) (lf 69825498701855)) (lf 141304224686273)) (node (node (lf 1286173) (lf 8265105202209998159902) (lf 1286173) (lf 1286173)) (node (lf 33539064504365) (lf 8781587002582412951560) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449976939) (lf 129754989428796) (lf 7449976939) (lf 7449976939)) (lf 3424567)) (node (node (lf 10625756967207516209176) (lf 9372063005305799114848) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197695665) (lf 720657306387382286) (lf 141300197695665) (lf 141300197695665)) (lf 141303419347121) (lf 16912572540))) (node (node (node (lf 1409392645) (lf 105564391079976) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 1071955127940530202) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553853078) (lf 9445624759837960749076) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980549821)) (node (node (lf 83418980840616371656237074) (lf 8264852997332330070040) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857884217955877012) (lf 936823494652575752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9371950412022486253726) (lf 9445795903220870905888) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3318163)) (node (node (lf 86322065875085) (lf 9371810775139363586092) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187741) (lf 8191020978444014092300) (lf 106115557187741) (lf 106115557187741)) (node (lf 132507057873069) (lf 8781650092559614853200) (lf 132507057873069) (lf 132507057873069)) (lf 3342673)) (node (node (lf 55528894308389) (lf 1112485874110955528) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 10737680398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056419) (lf 963857191004717086))) (node (node (node (lf 1543626759) (lf 117659421818926) (lf 1543626759) (lf 1543626759)) (node (lf 4228259887) (lf 936847139790258212) (lf 4228259887) (lf 4228259887)) (node (lf 991329) (lf 7674584209669826576410) (lf 991329) (lf 991329)) (lf 9445881521099734106334)) (node (node (lf 14429642899) (lf 7084261378811794538524) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 9445399573259522048008) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025113761) (lf 114360215797796) (lf 123710025113761) (lf 123710025113761)) (lf 3178773)) (node (node (lf 6936696433977169445004) (lf 9150422825756193669166) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9298010295745849426076) (lf 7674584201973245181964) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 110620845065368920025317422) (lf 3309935)) (node (node (lf 6912548903) (lf 1112485874379390988) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 1062958370958917646) (lf 1925339) (lf 1925339)) (lf 16980549845) (lf 1008908580441292858))) (node (node (node (lf 92369178402950) (lf 136352327729216) (lf 92369178402950) (lf 92369178402950)) (node (lf 35737416622121) (lf 936857582130823238) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101288661) (lf 8781587012478017601562) (lf 15101288661) (lf 15101288661)) (lf 70926889590897)) (node (node (lf 828750302635278484) (lf 9150593952646429409308) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9150449853405299277976) (lf 6936714436824497684488) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307497681061) (lf 8781541988576371720240) (lf 130307497681061) (lf 130307497681061)) (lf 3178789)) (node (node (lf 999903581619609754) (lf 8855446067257749012544) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325151) (lf 8707754992490189996044) (lf 17114325151) (lf 17114325151)) (lf 62129856946257) (lf 3211649)) (node (node (lf 101716705222793) (lf 98417296834574) (lf 101716705222793) (lf 101716705222793)) (node (lf 14966989007) (lf 6493947549655459119124) (lf 14966989007) (lf 14966989007)) (lf 1153058410315284664) (lf 1144052853146370172)))) (node (node (node (node (lf 1335429) (lf 139648446742556) (lf 1335429) (lf 1335429)) (node (lf 7315234829) (lf 1153019920830693396) (lf 7315234829) (lf 7315234829)) (node (lf 14295916693) (lf 8191147083631627206676) (lf 14295916693) (lf 14295916693)) (lf 14020102025499227619388)) (node (node (lf 1204243) (lf 6641530511643681980440) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 630578715562180616) (lf 1532083) (lf 1532083)) (node (lf 105785658228184424664121374) (lf 8191246169420499304480) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141303956119745)) (node (node (lf 15944730714125) (lf 9150368779262130241576) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977629) (lf 130851011411976) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906726115) (lf 114362497499206) (lf 15906726115) (lf 15906726115)) (lf 3195197)) (node (node (lf 123705863954585) (lf 9372081028500401651824) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595545760) (lf 936830091722391566) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1085498367919390896) (lf 864774700667502616))) (node (node (node (lf 10000343173) (lf 95669054717996) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 936847139521822752) (lf 130304007577741) (lf 130304007577741)) (node (lf 794711) (lf 8781587009179482718228) (lf 794711) (lf 794711)) (lf 70927023726687)) (node (node (lf 117108525703317) (lf 7822194189957278826520) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515687) (lf 1071931485486956552) (lf 1515687) (lf 1515687)) (node (lf 6510338081) (lf 8707655926492527198244) (lf 6510338081) (lf 6510338081)) (lf 3178765)) (node (node (lf 10537361549) (lf 9371909854331165917228) (lf 10537361549) (lf 10537361549)) (node (lf 139100906021037) (lf 7305604284502109274124) (lf 139100906021037) (lf 139100906021037)) (node (lf 139104396091621) (lf 140751448047696) (lf 139104396091621) (lf 139104396091621)) (lf 3318163)) (node (node (lf 125905424130211) (lf 12013600776) (lf 125905424130211) (lf 125905424130211)) (node (lf 126458200121478) (lf 936838887815544846) (lf 126458200121478) (lf 126458200121478)) (lf 1859763) (lf 1144001176099864606))) (node (node (node (lf 11208302727) (lf 136351119769646) (lf 11208302727) (lf 11208302727)) (node (lf 3154436111) (lf 891811144321777712) (lf 3154436111) (lf 3154436111)) (node (lf 12691900407449786155032) (lf 96767358402586) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 9408965512754617893054)) (node (node (lf 1253401) (lf 9371657643955939688476) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 8191047997842755108872) (lf 4362543145) (lf 4362543145)) (node (lf 17248821409) (lf 8781650068370359042084) (lf 17248821409) (lf 17248821409)) (lf 3162395)) (node (node (lf 34636831121423) (lf 8265105211006091182126) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341883) (lf 6936768482219049484300) (lf 8523341883) (lf 8523341883)) (lf 132507192090799) (lf 3424633)) (node (node (lf 15503581351) (lf 1112497969007476748) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 13959299086) (lf 1695823) (lf 1695823)) (lf 16443416757) (lf 1135012668542779456))) (node (node (node (lf 1155085) (lf 136353804124246) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678124) (lf 13289021510) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101239453) (lf 8781650062872800903194) (lf 15101239453) (lf 15101239453)) (lf 70926889525313)) (node (node (lf 1269787) (lf 9298275991627431346204) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 8781388844198808289288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676901) (lf 122057602613296) (lf 15906676901) (lf 15906676901)) (lf 3457321)) (node (node (lf 18144022470681) (lf 9150666030031676768320) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862567457) (lf 114358605185036) (lf 70922862567457) (lf 70922862567457)) (lf 62129856716849) (lf 10603749406)) (node (node (lf 828759099802157192) (lf 122057803939854) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16040845519) (lf 8191048004439824875540) (lf 16040845519) (lf 16040845519)) (lf 8389615675) (lf 94568200896536))))) (node (node (node (node (node (lf 155653) (lf 123155503644696) (lf 155653) (lf 155653)) (node (lf 1342130966965354530) (lf 806229005626982420) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15034097870) (lf 7674566191972782178324) (lf 15034097870) (lf 15034097870)) (lf 16980599003)) (node (node (lf 774704907278172292) (lf 139653010145376) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132503030833321) (lf 1062963873282097232) (lf 132503030833321) (lf 132503030833321)) (node (lf 138553499271324) (lf 9445804907121590779930) (lf 138553499271324) (lf 138553499271324)) (lf 70926084087873)) (node (node (lf 10404369013426366930962) (lf 7895981169550786134046) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126004373065261234) (lf 8781442887394336833544) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 131407143526599) (lf 7674737350748855124028) (lf 131407143526599) (lf 131407143526599)) (lf 3178801)) (node (node (lf 53330676293663) (lf 9150593984532266614870) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744801) (lf 8781650055176219508748) (lf 141300197744801) (lf 141300197744801)) (lf 141303419363565) (lf 12483387450))) (node (node (node (lf 1335435) (lf 116558836432926) (lf 1335435) (lf 1335435)) (node (lf 59927477755949) (lf 1112492472388780058) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376054855) (lf 8707709960891962720276) (lf 6376054855) (lf 6376054855)) (lf 139105067180221)) (node (node (lf 10403111059) (lf 6346391613663047041048) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 7674476113383164837896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202833862815) (lf 8191291205416773091360) (lf 140202833862815) (lf 140202833862815)) (lf 9482770506746634698944)) (node (node (lf 33537319477261) (lf 7084360466799689891884) (lf 33537319477261) (lf 33537319477261)) (node (lf 33538661785629) (lf 792710503452491788) (lf 33538661785629) (lf 33538661785629)) (node (lf 13429788193594314408036) (lf 8707863110767084290118) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162443)) (node (node (lf 1008911880453079196) (lf 1112470480947937288) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1867988) (lf 891797393312530446) (lf 1867988) (lf 1867988)) (lf 2023669) (lf 810733704162213916))) (node (node (node (lf 1155205) (lf 123156845821996) (lf 1155205) (lf 1155205)) (node (lf 846773498580074636) (lf 1112518861070893088) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120885273) (lf 129752305074196) (lf 8120885273) (lf 8120885273)) (lf 141304358985951)) (node (node (lf 7822230220957683957892) (lf 7084333434206809341976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466519) (lf 6936642379230459625480) (lf 1466519) (lf 1466519)) (node (lf 6510223393) (lf 7674737337554715590692) (lf 6510223393) (lf 6510223393)) (lf 3326221)) (node (node (lf 103914654638221) (lf 9372062976718496792620) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472861) (lf 7305631306099873546252) (lf 139101174472861) (lf 139101174472861)) (node (lf 1080994218402152620) (lf 140752387571806) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3195245)) (node (node (lf 125905424130181) (lf 1071955126732570632) (lf 125905424130181) (lf 125905424130181)) (node (lf 745551) (lf 11811553294) (lf 745551) (lf 745551)) (lf 8121131061) (lf 810742500255236140))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (node (lf 130853696299174) (lf 12013928496) (lf 130853696299174) (lf 130853696299174)) (node (lf 2056411) (lf 8781496940485470027802) (lf 2056411) (lf 2056411)) (lf 70927023841345)) (node (node (lf 84122774184073) (lf 6641611578635998052380) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 6493974564656153624584) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 103365904662576) (lf 15772459235) (lf 15772459235)) (lf 3326235)) (node (node (lf 122606352326811) (lf 7896071253637961613364) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575583) (lf 9445525676248111906828) (lf 12953575583) (lf 12953575583)) (lf 9372026984762366017710) (lf 3391869)) (node (node (lf 10920724719606218145800) (lf 16577036300) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6375989319) (lf 1071978764487606286) (lf 6375989319) (lf 6375989319)) (lf 2089207) (lf 1117015862219309152)))) (node (node (node (node (lf 286727) (lf 86871887822876) (lf 286727) (lf 286727)) (node (lf 3288702989) (lf 891811142442729492) (lf 3288702989) (lf 3288702989)) (node (lf 14430150867) (lf 9445453623052120358932) (lf 14430150867) (lf 14430150867)) (lf 17114816699)) (node (node (lf 774704907278172292) (lf 138555109113976) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8855301943827497320616) (lf 1153043562411065438) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332690034775) (lf 7674638256163890004000) (lf 53332690034775) (lf 53332690034775)) (lf 141304224751857)) (node (node (lf 8043618172539944263818) (lf 7084360459103108497438) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548349) (lf 108860778528776) (lf 1548349) (lf 1548349)) (node (lf 1108016365720846502) (lf 8781541995173441486908) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391797)) (node (node (lf 10625756950164884652056) (lf 9298240000213807661152) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197728433) (lf 8781713105571002810380) (lf 141300197728433) (lf 141300197728433)) (lf 141303419363505) (lf 15033524320))) (node (node (node (lf 872488965) (lf 95668786282536) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 12013748250) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951430) (lf 108861583835156) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224653501)) (node (node (lf 46732801155093) (lf 7084261376612771282968) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 693629111150690312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9371954918371161194654) (lf 129753110380576) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3195139)) (node (node (lf 88521223397517) (lf 7822284272944942678060) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714830349899919622172) (lf 1152998479010840588) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13429788193594314358828) (lf 130855172161606) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178833)) (node (node (lf 11208532131) (lf 1112477078017802248) (lf 11208532131) (lf 11208532131)) (node (lf 15302557828) (lf 1062934181702746126) (lf 15302557828) (lf 15302557828)) (lf 2056439) (lf 810734803673841694))) (node (node (node (lf 1105927) (lf 98967723868206) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 846775147242684452) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 991317) (lf 7674566195271317061658) (lf 991317) (lf 991317)) (lf 140204578824415)) (node (node (lf 10268893319) (lf 9150548914451132366872) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 81372987424776) (lf 1368215) (lf 1368215)) (node (lf 17248821471) (lf 8781541981979301953572) (lf 17248821471) (lf 17248821471)) (lf 3260687)) (node (node (lf 10537312397) (lf 9150395804158429397038) (lf 10537312397) (lf 10537312397)) (node (lf 9298023808194401697964) (lf 6493992581253686394892) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1957999) (lf 140753327095916) (lf 1957999) (lf 1957999)) (lf 3162479)) (node (node (lf 8412526037914533249156) (lf 806229005090111500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 936857579513495566) (lf 1794255) (lf 1794255)) (lf 16712114389) (lf 1116987274916986924))) (node (node (node (lf 83572078723204) (lf 138550948364346) (lf 83572078723204) (lf 83572078723204)) (node (lf 1450033) (lf 12617932860) (lf 1450033) (lf 1450033)) (node (lf 14967070875) (lf 9445624763136495632410) (lf 14967070875) (lf 14967070875)) (lf 70927023743073)) (node (node (lf 101715631349897) (lf 7084387479601361141788) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416524441) (lf 8707583853505326350344) (lf 12416524441) (lf 12416524441)) (node (lf 1053968771944571042) (lf 8191246178216592326704) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3244321)) (node (node (lf 855771900802187414) (lf 8265105220901695832128) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 17114325179) (lf 7674737324360576057356) (lf 17114325179) (lf 17114325179)) (lf 9372022478413690945710) (lf 3383707)) (node (node (lf 101716705222821) (lf 1153019920293822476) (lf 101716705222821) (lf 101716705222821)) (node (lf 6375989263) (lf 17180917774) (lf 6375989263) (lf 6375989263)) (lf 13872528070710259515448) (lf 1135039056821846128)))) (node (node (node (node (lf 1106053) (lf 131951865233436) (lf 1106053) (lf 1106053)) (node (lf 7315234853) (lf 12013699092) (lf 7315234853) (lf 7315234853)) (node (lf 981902380739747986) (lf 90169885884436) (lf 981902380739747986) (lf 981902380739747986)) (lf 2072701)) (node (node (lf 1216014783430647814) (lf 6198808653873847435288) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 434227) (lf 17181335680) (lf 434227) (lf 434227)) (node (lf 69825364451359) (lf 7305757417884556427296) (lf 69825364451359) (lf 69825364451359)) (lf 141304224555201)) (node (node (lf 18143888236565) (lf 9150548917749667250206) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064504349) (lf 122054918258696) (lf 33539064504349) (lf 33539064504349)) (node (lf 893035) (lf 130854501072956) (lf 893035) (lf 893035)) (lf 3473719)) (node (node (lf 88521357631641) (lf 9372081019704308629600) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197695649) (lf 792714901499052046) (lf 141300197695649) (lf 141300197695649)) (lf 132507057660081) (lf 17046790270))) (node (node (node (lf 2483134469) (lf 123156577386536) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 1153019921233346586) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076798001593970114710) (lf 8191291198819703324692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980484285)) (node (node (lf 83418980840616371454885892) (lf 9150296712871999160344) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123072213014) (lf 999873890375286792) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1843297) (lf 6936768495413189017636) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 103914386186389) (lf 8265096202707324796972) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472891) (lf 81373255860236) (lf 139101174472891) (lf 139101174472891)) (node (lf 139104127639781) (lf 9445732879214366670928) (lf 139104127639781) (lf 139104127639781)) (lf 3227993)) (node (node (lf 88255274378863047984037892) (lf 846775145363636232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126458200178887) (lf 1153009474127265806) (lf 126458200178887) (lf 126458200178887)) (lf 2056403) (lf 1008893187278503966))) (node (node (node (lf 2617368583) (lf 123156980039726) (lf 2617368583) (lf 2617368583)) (node (lf 3288719375) (lf 12013830180) (lf 3288719375) (lf 3288719375)) (node (lf 794649) (lf 90170288537626) (lf 794649) (lf 794649)) (lf 9445881521099734106302)) (node (node (lf 10671546503) (lf 7895918118056491204636) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 6493947543058389352456) (lf 4362543157) (lf 4362543157)) (node (lf 141302345490593) (lf 8781587017975575740452) (lf 141302345490593) (lf 141302345490593)) (lf 3195157)) (node (node (lf 1302559) (lf 9297996778346138517550) (lf 1302559) (lf 1302559)) (node (lf 9298023808193998979228) (lf 90169349013516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 110621361578709332567638062) (lf 3482023)) (node (node (lf 11342766243) (lf 846775145632071692) (lf 11342766243) (lf 11342766243)) (node (lf 1794187) (lf 1071965570347876366) (lf 1794187) (lf 1794187)) (lf 16980549813) (lf 1008911878976176192))) (node (node (node (lf 92369178402948) (lf 138551351017536) (lf 92369178402948) (lf 92369178402948)) (node (lf 62125695688745) (lf 1112503470458011718) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101288605) (lf 9445669799132769419290) (lf 15101288605) (lf 15101288605)) (lf 70926889590881)) (node (node (lf 828746454143238280) (lf 9371954881531346681884) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1531963) (lf 7674584199774221926408) (lf 1531963) (lf 1531963)) (node (lf 15369789605) (lf 8191291214212866113584) (lf 15369789605) (lf 15369789605)) (lf 3227941)) (node (node (lf 999903581619609750) (lf 9150593972437638709312) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1581121) (lf 8781541968785162420236) (lf 1581121) (lf 1581121)) (lf 62129856946225) (lf 10201686040)) (node (node (lf 828759099802173604) (lf 103366105989134) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16040730831) (lf 6936669407425293664276) (lf 16040730831) (lf 16040730831)) (lf 136905708437688) (lf 85772107743256)))) (node (node (node (node (lf 1138823) (lf 94568603549726) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 806232304564568090) (lf 33538393350181) (lf 33538393350181)) (node (lf 2007253) (lf 96766955749396) (lf 2007253) (lf 2007253)) (lf 14020102025499227553852)) (node (node (lf 1812111379) (lf 7084252369413516525592) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 5460866824533992112136) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424395685918) (lf 108862389141536) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141303419248833)) (node (node (lf 33537051025429) (lf 9297942731852075089960) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311925) (lf 140746616209416) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846266603) (lf 8707800060372300988486) (lf 16846266603) (lf 16846266603)) (lf 3277117)) (node (node (lf 106113677893785) (lf 9372081032898448162936) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595480224) (lf 9932275726) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9445818464107209818288) (lf 1008889888743620632))) (node (node (node (lf 11074084997) (lf 98967589650476) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 1112503467907874848) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120967255) (lf 9445669795834234535956) (lf 8120967255) (lf 8120967255)) (lf 115457138711704186634747998)) (node (node (lf 117110136316053) (lf 8264916047727113371672) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515671) (lf 5682263782215928414216) (lf 1515671) (lf 1515671)) (node (lf 70925010329681) (lf 7305757420083579682852) (lf 70925010329681) (lf 70925010329681)) (lf 3195149)) (node (node (lf 12684861595) (lf 8855446056262632734764) (lf 12684861595) (lf 12684861595)) (node (lf 106115557138605) (lf 7674539165976971395084) (lf 106115557138605) (lf 106115557138605)) (node (lf 132507057823917) (lf 8781713142954398154832) (lf 132507057823917) (lf 132507057823917)) (lf 3342687)) (node (node (lf 99517413499043) (lf 9127780360) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575865442438) (lf 11006148622) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1728691) (lf 774711504212951080))) (node (node (node (lf 13355786375) (lf 138550143057966) (lf 13355786375) (lf 13355786375)) (node (lf 7449468943) (lf 1112497971423395888) (lf 7449468943) (lf 7449468943)) (node (lf 1794139) (lf 8781442897289941483546) (lf 1794139) (lf 1794139)) (lf 2105473)) (node (node (lf 18143619751945) (lf 6862945485923151052828) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639529) (lf 84671522357256) (lf 8120639529) (lf 8120639529)) (node (lf 141302345375905) (lf 129753378816036) (lf 141302345375905) (lf 141302345375905)) (lf 3195163)) (node (node (lf 52229017165839) (lf 8855446057362144362542) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341871) (lf 7305703363693911605260) (lf 8523341871) (lf 8523341871)) (lf 140203907735783) (lf 3449251)) (node (node (lf 8486285992611741450374) (lf 936847138179645452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465223) (lf 1062963868517138446) (lf 5436465223) (lf 5436465223)) (lf 991351) (lf 1144019867797536832))) (node (node (node (lf 147336437276676) (lf 126458870415456) (lf 147336437276676) (lf 147336437276676)) (node (lf 11216124835161333661736) (lf 16577511494) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16980385949) (lf 129752707727386) (lf 16980385949) (lf 16980385949)) (lf 70926889394241)) (node (node (lf 50031738724379) (lf 9372062967922403770396) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559963) (lf 7674638242969750470664) (lf 105016045559963) (lf 105016045559963)) (node (lf 16443547813) (lf 9445732861622180626480) (lf 16443547813) (lf 16443547813)) (lf 3162411)) (node (node (lf 35736342749213) (lf 9298239982621621616704) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862469153) (lf 8781587004781436207116) (lf 70922862469153) (lf 70922862469153)) (lf 70926084186193) (lf 11275427880)) (node (node (lf 3959808045) (lf 1466382) (lf 3959808045) (lf 3959808045)) (node (lf 1712209) (lf 84672327663636) (lf 1712209) (lf 1712209)) (lf 8523833435) (lf 95667712540696))))) (node (node (node (node (node (lf 286725) (lf 131951596797976) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 806234503185203220) (lf 1417261) (lf 1417261)) (node (lf 16107839694) (lf 8191075026037589147668) (lf 16107839694) (lf 16107839694)) (lf 16980598971)) (node (node (lf 85771370446980) (lf 136355548954736) (lf 85771370446980) (lf 85771370446980)) (node (lf 132504104607917) (lf 1071971072536854608) (lf 132504104607917) (lf 132504104607917)) (node (lf 138553096568988) (lf 7674584212968361459744) (lf 138553096568988) (lf 138553096568988)) (lf 116061638501487749844697152)) (node (node (lf 10404369013426501148690) (lf 8264916051025648255006) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9224227824150620029082) (lf 7305757404690416893960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407143526567) (lf 8191246184813662093372) (lf 131407143526567) (lf 131407143526567)) (lf 3211569)) (node (node (lf 53330676293661) (lf 9371954913417183887446) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171377) (lf 129751768203276) (lf 106115557171377) (lf 106115557171377)) (lf 132507192107217) (lf 12886040640))) (node (node (node (lf 1335443) (lf 117658348077086) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 891811142845382682) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609976631495) (lf 8781496937186935144468) (lf 122609976631495) (lf 122609976631495)) (lf 16980598973)) (node (node (lf 14161240211) (lf 6420178589958019465240) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 76974940848136) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699579551) (lf 114359947362336) (lf 140202699579551) (lf 140202699579551)) (lf 9482770504547611443392)) (node (node (lf 33537050976269) (lf 7896017206044386557996) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 891789696731037708) (lf 68723570810909) (lf 68723570810909)) (node (lf 13429734148749317144620) (lf 8781650087062056714310) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195211)) (node (node (lf 1008911880453079192) (lf 806229004821676040) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1736836) (lf 936833390257324046) (lf 1736836) (lf 1736836)) (lf 2056437) (lf 963856091493089308))) (node (node (node (lf 11074183301) (lf 131952938975276) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877965025444) (lf 1153019921635999776) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 794709) (lf 130851816718356) (lf 794709) (lf 794709)) (lf 141304358887647)) (node (node (lf 7822230220957885309060) (lf 8855220865286147522584) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564839) (lf 7305577260705321746440) (lf 1564839) (lf 1564839)) (node (lf 8657838113) (lf 8191246171619522560036) (lf 8657838113) (lf 8657838113)) (lf 3162383)) (node (node (lf 10805813389) (lf 9372080991117006307372) (lf 10805813389) (lf 10805813389)) (node (lf 103915996946589) (lf 7674566187574735667212) (lf 103915996946589) (lf 103915996946589)) (node (lf 1135039063399415980) (lf 8781713150650979549278) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3260781)) (node (node (lf 6641602578041397330052) (lf 1153019920025387016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876623) (lf 1153018270220419086) (lf 876623) (lf 876623)) (lf 8389566517) (lf 864785695783780396))) (node (node (node (lf 2751668233) (lf 138550545711156) (lf 2751668233) (lf 2751668233)) (node (lf 130854635831471) (lf 16577331248) (lf 130854635831471) (lf 130854635831471)) (node (lf 1794203) (lf 7674737332057157451802) (lf 1794203) (lf 1794203)) (lf 70927023808625)) (node (node (lf 88520954929289) (lf 7084333436405832597532) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526441) (lf 6936696422425988169736) (lf 12953526441) (lf 12953526441)) (node (lf 15369789603) (lf 8707709976285125509168) (lf 15369789603) (lf 15369789603)) (lf 3490077)) (node (node (lf 122606352326807) (lf 9298023803242437673012) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114341567) (lf 7305757406889440149516) (lf 17114341567) (lf 17114341567)) (lf 8855513644349823500462) (lf 3416479)) (node (node (lf 97318121824421) (lf 1062947927746248716) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731143) (lf 1153043558988234766) (lf 7449731143) (lf 7449731143)) (lf 2023655) (lf 1135030260728823904)))) (node (node (node (node (lf 548871) (lf 92369446043676) (lf 548871) (lf 548871)) (node (lf 7315267629) (lf 1112497969544347668) (lf 7315267629) (lf 7315267629)) (node (lf 14698586323) (lf 6493992585651732906004) (lf 14698586323) (lf 14698586323)) (lf 16846250171)) (node (node (lf 25840603750407) (lf 139654620758136) (lf 25840603750407) (lf 25840603750407)) (node (lf 1080969475564880044) (lf 15839158380) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69825498701911) (lf 8191147090228696973344) (lf 69825498701911) (lf 69825498701911)) (lf 141304224751841)) (node (node (lf 8043618171440365453450) (lf 8264952079822667284510) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 8191291192222633558024) (lf 35738222026805) (lf 35738222026805)) (node (lf 1108012517094375590) (lf 114361826410556) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424565)) (node (node (lf 10625756967207516225564) (lf 9372026976508780085344) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197728417) (lf 9445804899425009385484) (lf 141300197728417) (lf 141300197728417)) (lf 132507191877809) (lf 16107266160))) (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723149) (lf 16577151002) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553951382) (lf 8707754996888236507156) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249050813)) (node (node (lf 83417800140907063963435012) (lf 7822131139562495524888) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 738665108095483912) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9371954918371161129118) (lf 130852622024736) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227907)) (node (node (lf 103914654638235) (lf 9150449846254446313516) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557187765) (lf 7305577262904345001996) (lf 106115557187765) (lf 106115557187765)) (node (lf 132507057873125) (lf 140750776959046) (lf 132507057873125) (lf 132507057873125)) (lf 3211601)) (node (node (lf 15235063971) (lf 806234502379896840) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1153006175592333326) (lf 1630279) (lf 1630279)) (lf 2023651) (lf 864777999202385950))) (node (node (node (lf 1006706695) (lf 102266258800686) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 891811143516471332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 696345) (lf 87971265249306) (lf 696345) (lf 696345)) (lf 140204578824383)) (node (node (lf 14429659287) (lf 9150593950447406153752) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 8707529810309797806088) (lf 2023591) (lf 2023591)) (node (lf 15101321377) (lf 9445624768634053771300) (lf 15101321377) (lf 15101321377)) (lf 3293455)) (node (node (lf 12684861589) (lf 9297969756748374245422) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401697948) (lf 6936714439023520940044) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69826572574767) (lf 140753461313646) (lf 69826572574767) (lf 69826572574767)) (lf 3211631)) (node (node (lf 8412526040113556504708) (lf 806232303625043980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 999907975236206606) (lf 1925327) (lf 1925327)) (lf 16712114357) (lf 1080959577409585198))) (node (node (node (lf 92368171745412) (lf 123158187999296) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941189365801) (lf 936857579513495603) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569883) (lf 8191291202118238208026) (lf 14698569883) (lf 14698569883)) (lf 70927023743041)) (node (node (lf 6789122479188201341064) (lf 8265105201110486532124) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 8781370829800298774536) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 108863462883376) (lf 1876069) (lf 1876069)) (lf 3277089)) (node (node (lf 999887088878043286) (lf 9150548936441364922432) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12819226783) (lf 8191246158425383026700) (lf 12819226783) (lf 12819226783)) (lf 1974385) (lf 3408255)) (node (node (lf 97318121808009) (lf 98416222961678) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731087) (lf 1071986461069115406) (lf 7449731087) (lf 7449731087)) (lf 140754200477940) (lf 1135043454868357240)))) (node (node (node (node (lf 1138821) (lf 136349911810076) (lf 1138821) (lf 1138821)) (node (lf 4094009357) (lf 1062947928283119636) (lf 4094009357) (lf 4094009357)) (node (lf 1744981) (lf 7305703368091958116372) (lf 1744981) (lf 1744981)) (lf 70926889492541)) (node (node (lf 1216014783430770703) (lf 6346382606463792283672) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 483379) (lf 1071986465699643500) (lf 483379) (lf 483379)) (node (lf 69825364418591) (lf 103364830920736) (lf 69825364418591) (lf 69825364418591)) (lf 141303956250849)) (node (node (lf 18143888236557) (lf 8855211866882985787432) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860085) (lf 8781650052977196253192) (lf 68723570860085) (lf 68723570860085)) (node (lf 909419) (lf 140750105870396) (lf 909419) (lf 909419)) (lf 3506491)) (node (node (lf 123705863954589) (lf 9298276037806919712880) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 846758097832804366) (lf 141300197630113) (lf 141300197630113)) (lf 141303419117745) (lf 711652313336627224))) (node (node (node (lf 2483200005) (lf 131952670539816) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 806241101060374560) (lf 103915728511117) (lf 103915728511117)) (node (lf 712789) (lf 114359142055956) (lf 712789) (lf 712789)) (lf 9445872513900345131196)) (node (node (lf 83418980840616371656237060) (lf 9297870665461944008728) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515699) (lf 9126920200) (lf 1515699) (lf 1515699)) (node (lf 6510338129) (lf 7305703376888051138596) (lf 6510338129) (lf 6510338129)) (lf 3211529)) (node (node (lf 10537361557) (lf 9150539918246993887276) (lf 10537361557) (lf 10537361557)) (node (lf 103916399665325) (lf 8781316788803793485836) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307900350637) (lf 129756331606096) (lf 130307900350637) (lf 130307900350637)) (lf 3211615)) (node (node (lf 88255274414894044026257412) (lf 936847137911209992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117661570228358) (lf 792723697592205326) (lf 117661570228358) (lf 117661570228358)) (lf 2056371) (lf 1116979578335592478))) (node (node (node (lf 4764852231) (lf 125356003328046) (lf 4764852231) (lf 4764852231)) (node (lf 7449485359) (lf 16577232932) (lf 7449485359) (lf 7449485359)) (node (lf 8120967193) (lf 7674638252865355120666) (lf 8120967193) (lf 8120967193)) (lf 9445881521099733975230)) (node (node (lf 14429708439) (lf 8264852999531353325596) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 6936669400828223897608) (lf 3825639465) (lf 3825639465)) (node (lf 17248821457) (lf 9445669804630327558180) (lf 17248821457) (lf 17248821457)) (lf 3227925)) (node (node (lf 18144022454287) (lf 8855301942174068244526) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 8707601870102859120652) (lf 1564735) (lf 1564735)) (lf 132507192090855) (lf 3252619)) (node (node (lf 15503532199) (lf 891789696731340812) (lf 15503532199) (lf 15503532199)) (node (lf 1925259) (lf 1153030364848504846) (lf 1925259) (lf 1925259)) (lf 16443547861) (lf 1080969473014235200))) (node (node (node (lf 1155211) (lf 139650862661696) (lf 1155211) (lf 1155211)) (node (lf 62125695672361) (lf 999907980940656710) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586269) (lf 122056126218266) (lf 14698586269) (lf 14698586269)) (lf 70926889590849)) (node (node (lf 828750302635278472) (lf 9298239962830412316700) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124059) (lf 90169080578056) (lf 4094124059) (lf 4094124059)) (node (lf 16443613413) (lf 114361021104176) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 999903581552459926) (lf 9298167925027583557696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738221944865) (lf 9445624755439914237964) (lf 35738221944865) (lf 35738221944865)) (lf 70926084202577) (lf 10470121500)) (node (node (lf 792726454291169416) (lf 135802974158862) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972615) (lf 7305604288900155785236) (lf 14966972615) (lf 14966972615)) (lf 140754200477880) (lf 86871619387416)))) (node (node (node (node (lf 1204359) (lf 95668115193886) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 806234503587856410) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745045) (lf 8781442893991406600212) (lf 1745045) (lf 1745045)) (lf 14020102025498824900668)) (node (node (lf 10134659219) (lf 7895909108658213191704) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 5903588682303826657288) (lf 1466515) (lf 1466515)) (node (lf 140202833862871) (lf 8707755003485306273824) (lf 140202833862871) (lf 140202833862871)) (lf 9482770506747171700960)) (node (node (lf 33537051025421) (lf 7084333445201925619756) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221912093) (lf 9445804897225986129928) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040943843) (lf 8781587036667273412678) (lf 16040943843) (lf 16040943843)) (lf 3350935)) (node (node (lf 123708011454617) (lf 806221308240166920) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 1062930883167813646) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1153054011731607728) (lf 1116976279800709144))) (node (node (node (lf 1122437) (lf 102266124582956) (lf 1122437) (lf 1122437)) (node (lf 130304812884133) (lf 1112511164489383968) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272537) (lf 122055723565076) (lf 6510272537) (lf 6510272537)) (lf 115457138711704186634747966)) (node (node (lf 6641530511650192507012) (lf 9150359763266782461976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023609) (lf 5903624711100845686792) (lf 2023609) (lf 2023609)) (node (lf 53332689952801) (lf 103365099356196) (lf 53332689952801) (lf 53332689952801)) (lf 3244301)) (node (node (lf 88521223348365) (lf 9150593961442522431532) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472885) (lf 8191048000041778364428) (lf 139101174472885) (lf 139101174472885)) (node (lf 139104396091565) (lf 9445804936808404729936) (lf 139104396091565) (lf 139104396091565)) (lf 3514795)) (node (node (lf 125905692565667) (lf 16577003528) (lf 125905692565667) (lf 125905692565667)) (node (lf 663623) (lf 891809487940616206) (lf 663623) (lf 663623)) (lf 9224480056518695862450) (lf 783718703467708456))) (node (node (node (lf 13355901063) (lf 139649654702126) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221927) (lf 936847140595564592) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376087579) (lf 9445525683944693301274) (lf 6376087579) (lf 6376087579)) (lf 70927023841401)) (node (node (lf 2214797333) (lf 6641602571436743295004) (lf 2214797333) (lf 2214797333)) (node (lf 12953526453) (lf 8707556831907562078216) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564843680) (lf 130852890460196) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244315)) (node (node (lf 52228882915343) (lf 9150620984139798331438) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 96766418878476) (lf 8523341855) (lf 8523341855)) (lf 140203907735759) (lf 3187075)) (node (node (lf 1384489) (lf 999897532962947084) (lf 1384489) (lf 1384489)) (node (lf 6376005711) (lf 1071971067906097166) (lf 6376005711) (lf 6376005711)) (lf 1040503) (lf 1008922874092453972))) (node (node (node (lf 147337511018500) (lf 131956428636256) (lf 147337511018500) (lf 147337511018500)) (node (lf 132503030849709) (lf 1112511167710609488) (lf 132503030849709) (lf 132503030849709)) (node (lf 16980287645) (lf 130852219371546) (lf 16980287645) (lf 16980287645)) (lf 70926621089889)) (node (node (lf 10404224882845128286226) (lf 9372080982320913285148) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138001528627387) (lf 8191147077034557440008) (lf 138001528627387) (lf 138001528627387)) (node (lf 1099008066820260004) (lf 129754184122416) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195179)) (node (node (lf 53328528793629) (lf 9372026958916594040896) (lf 53328528793629) (lf 53328528793629)) (node (lf 96718788228421268288241712) (lf 9445669791436188024844) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 70926084186161) (lf 11543863340)) (node (node (lf 1342104577880981538) (lf 2023438) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7584096337) (lf 8781343814799604269076) (lf 7584096337) (lf 7584096337)) (lf 8523833403) (lf 98966247473176))))) (node (node (node (node (node (lf 548869) (lf 136349643374616) (lf 548869) (lf 548869)) (node (lf 3288703013) (lf 1112485874916261908) (lf 3288703013) (lf 3288703013)) (node (lf 131956429430990) (lf 87970862596116) (lf 131956429430990) (lf 131956429430990)) (lf 17114816747)) (node (node (lf 94567463469188) (lf 138554572243056) (lf 94567463469188) (lf 94567463469188)) (node (lf 132504104607913) (lf 1112519963803762768) (lf 132504104607913) (lf 132504104607913)) (node (lf 138553499222172) (lf 90170691190816) (lf 138553499222172) (lf 138553499222172)) (lf 141304359002305)) (node (node (lf 6862900449933387776138) (lf 9371720695450234617886) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126003273486450842) (lf 103363220307976) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 131407143297191) (lf 108864268189756) (lf 131407143297191) (lf 131407143297191)) (lf 3309873)) (node (node (lf 53330676293657) (lf 9372081014206750490710) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557171361) (lf 130851279847436) (lf 106115557171361) (lf 106115557171361)) (lf 132507192107185) (lf 14228217940))) (node (node (node (lf 729663413244969092) (lf 123155906297886) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 33538124849165) (lf 936847139119169562) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211661586583) (lf 7674737328758622568468) (lf 118211661586583) (lf 118211661586583)) (lf 17249050869)) (node (node (lf 7748434236364146507923) (lf 6641539518842936737816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 8781280757807751200776) (lf 103915996881045) (lf 103915996881045)) (node (lf 9371954918371161194702) (lf 9445669802431304302624) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9482761497348356702400)) (node (node (lf 10478020867438799962132) (lf 9297969755648862617644) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570745373) (lf 936825693675831308) (lf 68723570745373) (lf 68723570745373)) (node (lf 13429788193594314407980) (lf 9445732873716808532038) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260747)) (node (node (lf 1008911880453062808) (lf 720650710592782344) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1867908) (lf 999883785980035086) (lf 1867908) (lf 1867908)) (lf 2007251) (lf 1116978478823964700))) (node (node (node (lf 1220741) (lf 136350985551916) (lf 1220741) (lf 1220741)) (node (lf 1062946280693858444) (lf 1153057305031344160) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120967253) (lf 140747421515796) (lf 8120967253) (lf 8120967253)) (lf 141304358887615)) (node (node (lf 10268893331) (lf 8265006119719660945432) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 7674512142180183867400) (lf 1564823) (lf 1564823)) (node (lf 70925010214945) (lf 108862657576996) (lf 70925010214945) (lf 70925010214945)) (lf 3211535)) (node (node (lf 12684894365) (lf 6862999539014284247086) (lf 12684894365) (lf 12684894365)) (node (lf 139100905971885) (lf 8191075021639542636556) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135037413930598572) (lf 9445804944504986124382) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309933)) (node (node (lf 8412526040113757855906) (lf 98415686041612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876635) (lf 891816085010481166) (lf 876635) (lf 876635)) (lf 16980582645) (lf 1008900883859898412))) (node (node (node (lf 9740061028098481635332) (lf 105565599039546) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176731410598) (lf 1153018270221000752) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070931) (lf 108861986488346) (lf 14967070931) (lf 14967070931)) (lf 70927023808609)) (node (node (lf 88520954912905) (lf 7896017197248293535772) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 7674566185375712411656) (lf 12953526425) (lf 12953526425)) (node (lf 15772475619) (lf 9445579739234849751088) (lf 15772475619) (lf 15772475619)) (lf 3178785)) (node (node (lf 122608365609119) (lf 9371810779537410097204) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325103) (lf 103363488743436) (lf 12819325103) (lf 12819325103)) (lf 9372026984762365821102) (lf 3441021)) (node (node (lf 92919941079177) (lf 1071955127001006092) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302181903) (lf 15838576654) (lf 5302181903) (lf 5302181903)) (lf 2023639) (lf 1144037459983581280)))) (node (node (node (node (lf 286739) (lf 95667980976156) (lf 286739) (lf 286739)) (node (lf 4094009381) (lf 936847138716516372) (lf 4094009381) (lf 4094009381)) (node (lf 14295916691) (lf 7305649324896429572116) (lf 14295916691) (lf 14295916691)) (lf 16846119099)) (node (node (lf 1215997190170861574) (lf 139654889193596) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1080969475564880040) (lf 16577822828) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53332690001951) (lf 96767761055776) (lf 53332690001951) (lf 53332690001951)) (lf 141304224751809)) (node (node (lf 8043618172539877081226) (lf 7084387480700872769566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311931) (lf 114358336749576) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 122058407919676) (lf 1925227) (lf 1925227)) (lf 3473717)) (node (node (lf 10625756967207516225560) (lf 9298276029010826690656) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115288670369) (lf 693635708220506126) (lf 106115288670369) (lf 106115288670369)) (lf 141303419347153) (lf 16644137080))) (node (node (node (lf 2483101701) (lf 102265856147496) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 1062947928685772826) (lf 103915728511141) (lf 103915728511141)) (node (lf 1108003719927611542) (lf 8781541973183208931348) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980549869)) (node (node (lf 83418980732527781374738436) (lf 7895918115857467949080) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 846751500762988552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9371954918370892693662) (lf 140748226822176) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293443)) (node (node (lf 10805813403) (lf 9298023798844391161900) (lf 10805813403) (lf 10805813403)) (node (lf 106115557187757) (lf 7674512144379207122956) (lf 106115557187757) (lf 106115557187757)) (node (lf 139104396091627) (lf 122059750096976) (lf 139104396091627) (lf 139104396091627)) (lf 3293521)) (node (node (lf 1351717) (lf 806241099449761800) (lf 1351717) (lf 1351717)) (node (lf 6912925767) (lf 891800691847462926) (lf 6912925767) (lf 6912925767)) (lf 2023603) (lf 954849991749959710))) (node (node (node (lf 4764803079) (lf 105564793733166) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 1112497970618089508) (lf 1433647) (lf 1433647)) (node (lf 8120868889) (lf 7305649328194964455450) (lf 8120868889) (lf 8120868889)) (lf 140203773386943)) (node (node (lf 10671546515) (lf 6862900449926877265948) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 8781316786604770230280) (lf 2023575) (lf 2023575)) (node (lf 141302345490641) (lf 8191291207615796346916) (lf 141302345490641) (lf 141302345490641)) (lf 3326223)) (node (node (lf 12684861581) (lf 7084387489496965791790) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401632412) (lf 7305649320498383061004) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 110621361578709332567834702) (lf 3285391)) (node (node (lf 8412526040113757855876) (lf 806234502648332300) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695883) (lf 13288128526) (lf 1695883) (lf 1695883)) (lf 16980549861) (lf 1008905281906409524))) (node (node (node (lf 756688309476966532) (lf 131954281152576) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62125695688749) (lf 936857586157355078) (lf 62125695688749) (lf 62125695688749)) (node (lf 16846119067) (lf 114359544709146) (lf 16846119067) (lf 16846119067)) (lf 70927023611969)) (node (node (lf 720660063086346376) (lf 9371909845535072895004) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622809) (lf 6493992579054663139336) (lf 16711622809) (lf 16711622809)) (node (lf 15906676963) (lf 8707755012281399296048) (lf 15906676963) (lf 15906676963)) (lf 3326241)) (node (node (lf 8191210140627843104918) (lf 9371909865326282195008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 108861046964236) (lf 17114325167) (lf 17114325167)) (lf 70926084202605) (lf 3441023)) (node (node (lf 101716168319113) (lf 98417028366350) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448519) (lf 5903651739295679725588) (lf 14027448519) (lf 14027448519)) (lf 1153058410315284664) (lf 1144050654123114616)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (node (lf 7315365933) (lf 1071955127537877012) (lf 7315365933) (lf 7315365933)) (node (lf 1745107) (lf 7674638249566820237332) (lf 1745107) (lf 1745107)) (lf 114852675792889672658419772)) (node (node (lf 9961593105864873598982) (lf 6420169582758764707864) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1482931) (lf 1153051258992459884) (lf 1482931) (lf 1482931)) (node (lf 105784551419033653416149022) (lf 7674737335355692335136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141303956250817)) (node (node (lf 33537319477275) (lf 6641611585233067819048) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860061) (lf 129751499767816) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040960235) (lf 8191291226307494019142) (lf 16040960235) (lf 16040960235)) (lf 3178813)) (node (node (lf 106113677910169) (lf 9372063014101892137072) (lf 106113677910169) (lf 106113677910169)) (node (lf 7121298999747529801888) (lf 891794094777597966) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1153054011731837104) (lf 774702708119928856))) (node (node (node (lf 9463472261) (lf 138549740404776) (lf 9463472261) (lf 9463472261)) (node (lf 130304812916909) (lf 1112485875721568288) (lf 130304812916909) (lf 130304812916909)) (node (lf 8120885333) (lf 8707800032884510294036) (lf 8120885333) (lf 8120885333)) (lf 2089087)) (node (node (lf 99516339658901) (lf 9371702677753190219800) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564857) (lf 1062924286097997832) (lf 1564857) (lf 1564857)) (node (lf 8657838175) (lf 96768029491236) (lf 8657838175) (lf 8657838175)) (lf 3227913)) (node (node (lf 103914386186381) (lf 8265105209906579554348) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021045) (lf 5903651734897633214476) (lf 139100906021045) (lf 139100906021045)) (node (lf 139104127639725) (lf 130855843250256) (lf 139104127639725) (lf 139104127639725)) (lf 3277151)) (node (node (lf 99517145063587) (lf 9127223304) (lf 99517145063587) (lf 99517145063587)) (node (lf 126457663250566) (lf 846766893925957646) (lf 126457663250566) (lf 126457663250566)) (lf 1859795) (lf 1134993976845107230))) (node (node (node (lf 10134560903) (lf 131953073193006) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 1062947929356861476) (lf 61026184060943) (lf 61026184060943)) (node (lf 991257) (lf 8191147086930162090010) (lf 991257) (lf 991257)) (lf 9445881518900173848766)) (node (node (lf 14429642887) (lf 8486213928416270598172) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 7674539163777948139528) (lf 8120639541) (lf 8120639541)) (node (lf 15101206689) (lf 122056797306916) (lf 15101206689) (lf 15101206689)) (lf 3293461)) (node (node (lf 52229017165851) (lf 9298023799943902789678) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523358271) (lf 8781388846397831544844) (lf 8523358271) (lf 8523358271)) (lf 140203907735787) (lf 3408249)) (node (node (lf 15503515811) (lf 891811141905858572) (lf 15503515811) (lf 15503515811)) (node (lf 128657491869834) (lf 999913472794427406) (lf 128657491869834) (lf 128657491869834)) (lf 16443547829) (lf 1116998270033264704))) (node (node (node (lf 1269899) (lf 123159664394326) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126824) (lf 1112511167039520838) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16980386005) (lf 8707863086577828479002) (lf 16980386005) (lf 16980386005)) (lf 70926889525345)) (node (node (lf 828750302635262088) (lf 9372026939125384740892) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8254873627) (lf 8707601867903835865096) (lf 8254873627) (lf 8254873627)) (node (lf 134706081079461) (lf 8781587024572645507120) (lf 134706081079461) (lf 134706081079461)) (lf 3424553)) (node (node (lf 1318945) (lf 9371954901322555981888) (lf 1318945) (lf 1318945)) (node (lf 70922862567473) (lf 8191291194421656813580) (lf 70922862567473) (lf 70922862567473)) (lf 70926084202545) (lf 10604339230)) (node (node (lf 828759099802173576) (lf 114361222430734) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16040714439) (lf 7674539170375017906196) (lf 16040714439) (lf 16040714439)) (lf 8523849851) (lf 92369177608216)))) (node (node (node (node (lf 1335431) (lf 102265185058846) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 1112485875318915098) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443416725) (lf 9445525680646158417940) (lf 16443416725) (lf 16443416725)) (lf 17249050875)) (node (node (lf 10403094675) (lf 8264843990133075312664) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 6051162634893771505672) (lf 1482805) (lf 1482805)) (node (lf 123710025162911) (lf 8781541979780278698016) (lf 123710025162911) (lf 123710025162911)) (lf 9482770506747171700928)) (node (node (lf 18143888187405) (lf 9150368781461153497132) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311917) (lf 693631310173945868) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846282987) (lf 9445669823322025230406) (lf 16846282987) (lf 16846282987)) (lf 3375425)) (node (node (lf 864779649745649816) (lf 98415417606152) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9445602263833815416992) (lf 1153002877057400846) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1153054011597390000) (lf 711654512359882780))) (node (node (node (lf 10000375941) (lf 105564659515436) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 12013797408) (lf 130303739076749) (lf 130303739076749)) (node (lf 991319) (lf 8781650059574266019860) (lf 991319) (lf 991319)) (lf 115457138711704186634616894)) (node (node (lf 7822122132367603810436) (lf 9297933715856727310360) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564851) (lf 6051198663690790535176) (lf 1564851) (lf 1564851)) (node (lf 70925010329633) (lf 8707709969688055742500) (lf 70925010329633) (lf 70925010329633)) (lf 3260685)) (node (node (lf 103914654638229) (lf 9371954890327439704108) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557073053) (lf 84671790792716) (lf 106115557073053) (lf 106115557073053)) (node (lf 139104127590573) (lf 129757271130206) (lf 139104127590573) (lf 139104127590573)) (lf 3457383)) (node (node (lf 125905692598437) (lf 1062947927477813256) (lf 125905692598437) (lf 125905692598437)) (node (lf 581641) (lf 936845484885409806) (lf 581641) (lf 581641)) (lf 8389599349) (lf 1080956278874701864))) (node (node (node (lf 13356032135) (lf 102266661453876) (lf 13356032135) (lf 13356032135)) (node (lf 131404458762415) (lf 1112503468981616688) (lf 131404458762415) (lf 131404458762415)) (node (lf 1827035) (lf 7305757414586021543962) (lf 1827035) (lf 1827035)) (lf 70927023841393)) (node (node (lf 1677893641) (lf 7084324429206577840156) (lf 1677893641) (lf 1677893641)) (node (lf 12416622761) (lf 8781343808202534502408) (lf 12416622761) (lf 12416622761)) (node (lf 6913040483) (lf 140748495257636) (lf 6913040483) (lf 6913040483)) (lf 3277083)) (node (node (lf 88521357615255) (lf 9298194936729743179822) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575611) (lf 8707655913298387664908) (lf 12953575611) (lf 12953575611)) (lf 140203773485231) (lf 3219847)) (node (node (lf 26940786647049) (lf 9395658764) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 1153035862406725646) (lf 7449747535) (lf 7449747535)) (lf 974951) (lf 1117009265149542484))) (node (node (node (lf 147337511141389) (lf 136354475212896) (lf 147337511141389) (lf 147337511141389)) (node (lf 132503030849705) (lf 13960110160) (lf 132503030849705) (lf 132503030849705)) (node (lf 138553499271380) (lf 140747824168986) (lf 138553499271380) (lf 138553499271380)) (lf 70926621089857)) (node (node (lf 10404368998033204142098) (lf 6862963501421172195358) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 138001394393243) (lf 96766150443016) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892455) (lf 130853695766576) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 35736342749209) (lf 9298276011418640646208) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691323553) (lf 122055186694156) (lf 106115691323553) (lf 106115691323553)) (lf 62129722499121) (lf 11678081070)) (node (node (lf 1342130966160048162) (lf 130853897093134) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1513271053890756686) (lf 6493974571253223391252) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17114833147) (lf 105563317338136))))))
set_option maxRecDepth 524288 in
private def p24490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc1b180d502d5129625287d3166e1e6a252c4a5168e1e62252c1870f590be6252878483030d94344839c816f0be43c580b70be206043b945f1887a1ea405b82f902ee1a642f8443d82ee01dc0b68a66830305dc03b81810eee0d8c0b580d5087a1e2234cc2e70d3202e407847a985f2184c3c0c3d309051a66011801500360f3c0668da88be30be430983d308fd02de17c81770f161e1433d84a51be2061c0c28b630ee61dd406480b701e10be617c87810f090be634c82f902ee2e841ce835f0be21ea43ed839b0efe1e0c3ba833f03f61df23d4c1790ee517c61e982f902ee2e841ce836505920b1c0c9861301e21ea40888485083e17c43c7865d0f251ea65d082f902ee0e741b282c701e20b240c98bc10f5219746db87a69783005405c83a497430be40c982e905ce1a643c3878f0ee619743c9849d0887110c3c446998d321dda3edc3611be50be634c877709961e1a14ac29505f11a663c0817700ee05b424f87db0f121e141b1869902d61e3c06484430ee51f6e0bb8b6309461e040c983450fb619743eb85f58bc217d25b1c0770e3f0aec15b816a868b01dc1a240b780ee03240b5835502da12243c980b70bba17dc31f871f16631dac3b447818f022cc4265819302fe198c33a87930f1e178c6d24b318f02299e3bb878780ee1e1c62b815517811e1e03b815702b62e823c0c17700ee128c0b684cb0326198c3c9463b82e21f5a21ac45d02ba03fa1bec2c70739065604d80fe816f01dc06480b702d61e041b483630f060df43c241938c761ddc0c9807714ce1dd40ca816d093e1e2423c84350f0d299e31d8777032601dc62e807516c600540108111022a04646488c1f0332107405f463b80ee31745e2815d19f6055464884cd00ee31745e2815d19f60554648815307a60f3c6ff84ad16621e0c17a814719cd0bde3198482832701dc0c982f70f0a0d161b1839d057605aa17bcdfb178a064c648877500ee05b42448a6718ba0f4c1e784a50f26129c1ab80d502d60da41b687830efe0bdc17a825b03f618ec673877d0ed20d143b587811c071c7c1be41939bfe064c7014e0781fe38166b486b89c071e2c22987729c0303546fe4dff9bf61dd26fec40b085d37ee03b8c5d00ea2d8c1e98115023232446e28c1e9bf30db413082cb02d537de1f3805500fe37d66b78090894b05dc03b8023002a006c1e78df102da12941b8816b1b521e2c0c387729be31ddc0c1878a82ff1ddc0bf87728e1b1d6c3864b4783061e5259bc17f030e1eca0bdc47b0eea05ec3bb4b2180ee01d45a38b3702ba2c826f7c7850f1e19a43c94ded966a37a608a8bfc8bdf17842f74c058b0215f42bb8d3a97f317846c24bef86de15923abc5cf0ead2e4603a8de88fdf1fbc6f68dee96630dac6f847eb8bc617fc328417b82f61e123eac07700ea1f543f58b31022a2fe23f5c07702b6055c5c747d580ee2e44602815d17dd1d4e3a986750ce21f523a9c7eb0cfe1f6237cc7530df137ce1ce82b904c1128e03b84a302d937c603b82990c160c226f7c7db0d021f9a3acc75b0eb11eb60c087ac85630a5c1584ded8cce19a43e94de380ee0a646f14deb8bfe18d26f4c53d04912fce08a8bf28eaf14e431a470b8e161d5a0b8c1710fca19d43e941718ce61a043ec416d82da0b1c0b84de78316379635d875f0dd1378e1af83008e7f1d4c39f4de18bc2173417185ee9bbf1384286470b8eca1c2a6eec60b0ca91bde3ad86f69bb7175c1574dd980ee01d455d8abd022a2a6a6adc2991ab5375e14b82aa855f0a5c1574dd58422084c5af4d5b8c16356a6e9ccb904322d2a6e8c67b0fd922e610c85130a4d09962ff865284c7098c1628264888f22f422388b89b9f11940844dcd82c2057c0868299060616ac16842a9852e0aa26e5c2990c0a0c1a6e4c5e7019a102c2164da38bc217246d544e98b6213f21cfc29906010bb62f082ec83af17846d140f78bca075c274850a81df03dc15d80ee87370e7c15b839a85db0bb42e585f29b8f25dc4c6867f132126564bc89950cc6265a6e2c141083a12026e1c145008602126e0c0411b2d36fe09e8dbd80ea00fc0424dbb81ea059c168408780ea08fc02080869b7300fc0a580849b6f0ba42fa4db580860e9a6d8c5e11b6136ce03a8043010d36c617685f48fdf1fbc3f1866f0fad07e60fc82c70cad36be11880869b5b033407a41f98bc610b42d9865083eb07d415c81f89b570bb42f94da98192031c2548da787a6009a6d2c2ef0be9368e17785f29b430764270850a9b3f17242f64d9d8066087403e8d9b84ee366635d875f0e09365e03a80868e031d7437d46b18d621c026cac0e701791bd639c86f49b270fcc1344d918ebe1bf26c7c257012536366b686f09b17024c6b2cd650df9362623583d69ac300cc6b0807c9b0f145412a81fe9b0b171c2f84d8385d607ca390c75d0e4136062b985249aff144c2924d7d83da01b26bdc6fb0eba1ae26bcc055012535de2c28d7587e610126b9c0931ae30f140ff4d6f8d7235b63ae86c49ad703941684d698eba1b626b3c6db1acb1d7c3634d638e8e1ce43604d618366357e35e86f38eaa1bca6aec5e503aa0b426adc36b061135661b5860b0609070e0dc81c3004d355e17580cd085e353c07983f51aab016c1db4d5385ce066c0784d5183aa142a6a7c0cd08590df6169830d06f9) (q (ReplayFast.packedGroup 6 0x1eb604d80ac8d8b0fac682845f099201d41f68d0b07b21b1436c87ad090612042e887b702a6094c047804d0df62c123dbc45f0f9e37ac25647ad8222052c09c8c2118be0554533478b844a1e7401480310caa30823b4c07707ad0a7e3b4829e865701d41954769840a086c11187691b823322195c14510790a7e195829f0ee301d46e1476b89a61e2a195c29f02d20f6438c832a8e8b193c256471b807603ac0f780728e33135c20146fd84d6098c361c25310710cae5b5876b1796047409283eb18ca309c68b82ab88ca13346e2429f84120cac3618121022e0dd408882ab00ea0a7c1f583c504a609e4382875f0e861bf429387ad040231a4616846b05e6027c08643298c0a0c0a14fc075078a2f445d18b970a4e027c01f84650e8a04343a782f30e360ca414f841d01851bee01b80848657082415586c30ee20dd403a83c504f21bec38287030ebe1d743a186fd0e321b14293832b17a231a417983eb03fe1eb4005846b011e054c09c810a8d8705a464b8baf0f6e0fb43a18c9f0ebe1c143f88ca106ee1b0a3b8c253179d1d1e25984008d87094c13c42ab82d20f6436181110ee204843f28123165a01dc5b58b25013e11941f683eb021a2dcc5b684c9080e12042418589083e0aaa361c7690d860dd43ed875f0e0a09e41e28b370a4e1d1c39c86c100fe094c5924b3784a62f423edc3c50e861aec293807f16e11c5e17383968df70bd43ed832b0df61d7438b47db878a1f6a533c3c3032913462688402907b0214044804104891fc61ec85890fc313542034771968604943468c008ed70f1468d876b16d51da6111822116e11b0e3db876916851a1638e86c282d30f141f087710d0a2f445e385270e821d7436c83e107ba2f340b48baf02c62e8c3f0811b172e1fb6266845f1b891f861f083dd179a058c5d1815307860bd408047df823a01fa0b4c7470e721b043a2874f0e361d0c3af86e907c227d41ee8bcd07be2f4c0a983d906ea117c3dc8b2500ea1f7c088811702422e8c5cb8169013e00fc3f0810d17aa0bcc2638329031e0a7c06c80bc8fbf0dd43a1875f0dd2054c3ef47e18c8a117c0a584cb09021f8425346ed8e9e1bb23f4c70504f11f9e37d875d0e051f96091811716711f8620c842e8fbf130c0c6468587c20f7c3b883dd07b21a145e98bcd0f9e2f523eec5e7085d1f6e17a82008fb3117c25647cf88be19143e747d388be1f3e26584ac8ee308241068d088d0b0f143e785270cb60f741ef83e107b21f4c5e98bcd178e0ddc3428baf099a1f62342c3e10e861d7c3b886e9098e1a1422b819102421a345cb47d9828a117c25684810906192c3ebc5d10c691f4e1e287cf0a4e1d1c39c86c107c22c945e3879d00fe0474018811117462e5c3e8c077013e373a3e7c3e117a11ee6091807e8f5b0f1469187ad1a091ede1e28c9d19261eb611185268f5300ac03e479d878a1e12258c5e70bc612c23ccc5e70bc6129a3c9c2c10b72142a3c8c147034d1e3e08a863b0136381a36fc74f0dbd1e2e32284ac8f1309842b54787844a1e16383807c8f0308bc144476b8a4e1da66b1807e87070e0c1c982d08ea70a7414d80268e0f358c29346b785ea20f2349c7390e0d022e01080170115074e6ae82d1076e0ee40e983cf07ea009c208842c8d1b011c32ac41d074918ee018811f00f517ce036806b05d603c22f8c03d074d157601880811ac614922abc7390e8d12be02483a8895712bc1e584aa8a9b15742ab83d68947034421643358bc60dac6ee43018bc61952155c6050c6906ee14c8335055a0aac18080450376027c013417b80ee0a640bd449f8b12101a221c7530fae1fb433c87e8887b06a46b043458bc217ca1a1c6c50eba1aca0b8c63b02e237443f1433d85760adc0ba4193899a120a0c3c6c30e3a1cc20bdc369060105e63aa86b6816f02dc3c8817902f605dc1a18193073505e60bc817b02ee0cf40c38193832605ec0bb868702fe10f219ec781032702dc3c8817902f605dc3498187868a1dda0bcc17b016e05dc00a80210f0e061c3ba817d02f21e443c58773099611dc173839b073a0cf416380c301e1061e3c3817b016e061c0bb817f0f220d0c343839a830f02dc23d879082ff0f4c1e784ad0be2129a0bdc0b702ee0f4c03b83cf02f605fc0b68b630886129c2f381870fb21f943f8866f03261a842f985cb088a1f821aac6c705f31d7c3a1418782f605dc0bf8b630886127c03b83d302da0f3c25380d502d60da41aa848905f2128c0c384510fad061e0bf83d300ee05dc0b6817b079e110c25380d516c606140c3854d0d1711443ce454d81e211443d380b9088a1f7a251c7d30fa21f8c3f385fd0bb6115c225863f0f361f743b480f101761dac70187ce85f305ec0bb817f16c6110c24f8193079e0be41ea868b0ace1e34203878b0f261dfc2a684c319ed127e32d8bf90fdd110e05b8791094605fc03b817702da127c5b1817b0f0a064c346878f08861dca3c2c65b17f237ba251c17b02fe05dc03b80c902d602dc3c882c902da128c26581928947196c3c48dee85f301dc6fc417f82f60be43c28193016e0f4c1e784a30f0e12c43c986690bce05fc3c787890f21128e3dc87b70cd21ed42f0878902fd0be60bd83d3079e0be4256843c85f3132c21e417b816e05dc17c84a302f61e423c4c2ef1b091a6612d8cfe8be3) (ReplayFast.packedGroup 6 0x175c1584e7b8136046421a4e798422388e28a81a91c4539de16382649ceb1c8c39a43438686019a738c3eb1ce1104e0508412818b00940e440c1818a005c0604e738c5e312c1eb419582320652728c51704663942738c15d01211d8e3b186b88daf1ac436b4e6f8e6a125a736c6bb0101391601e8e449cd718a42a047658d821ae43588d6d0ec939a600580928e8b13e42f8464f806606a40408d7b1b0d074e2c383f70a2e016c01e8e45074a01b41da80eb01ca37240e9864f04be159a0f4c05b007a39142f883a500da039c27781e90a161d12733c75f1ccb1b1c35d807e8d531aa47304e63847236ca730c6b90101397e02484f90755397672782429cb735bc0404e598d4e1a942ffc5ff0cb1395e1b5860b0cb13956270850a9c1f0fb4707473f879a150a159c73f0565393e0248e4e9ca7102c2164e518b0e150a713c3ed1c4d393e27c83a69ad703ac6b547458e8a0ee2726c54708fa0eaa725c00b011d392601f80c29c8f010411880829c8b016c0354e438c8a129a067c0cf01a6009a720c6c7012138fe30985289c7b025c6b281fe9c7706a40ff4e3987f2362271bc3a51c6b175427e4e3380b6009a718c56d0a4936ee1298d8b1b7538be06c80ae9c5b13b46da4e2b992201a2714c0430109389e0268d8e9c4b039c0384e2384b607fa2b5c56b0956388627f8421054537ee28184ea825304a46fd4e1f89e613ec2de4e1d88d61cca70dc6450d45386607281f09c2f07c40384e1181ce384270ac03d1c27016c0364e1183da01c2707c04d04b6024a706c09f0211382e015807a9c13117439e4e07809a0242701c2250f5138061fb83b49bff01340494dfd8d7235b46e64dfb813e02fa6fcc46108c613cc2de4df380fa00040494dcd84a602526ddc51304a608026d7c60b06d60c0a6abc2571af11f3e0ae84350f6f002404845538a22095c2a9476b899a117c1fc84ac83e307a40f882d08ecb024c00581fe8ec735b43afc2531af11d7612980928eb701dc6e6475587f21eda3a5c0c91b751d162058d568e7b00c46f9449f87f2127a399c3f90ed518fe1fc87448c7b081c6ea41f98bc607e22f5c0751b5d14062ef85008bb7176c2f543b18bba18fa195c5dd0c790a8e1d083b085270a4c151432985320ca214fc32b07b60a7a38ec3f90f9d1aae3ad86aa8dc71c7437146cf8e3a1b3a391c75f0e4500463af80108dcb1cf437247298eca1d8a356c7550d591c9e3aa87328e231d7438846a98eba1aa2392c75d0e950f2639383c88e471c941e447138e520f22388c72307910ace38982b28d571c4415940118d560042357c6af00211ab635680108d531aa40084ddf80ee05b26bcc3e71af1128e20884a284cb178c1324dcf8bca377a6dcc0771b9d36962f08da49b3f17846cf4dab8bc236aa6d0c5e51b41042e03b810a820f01dc083410d80ee0432087c077021d19462f1865086130a64184430785320c1a32cc5e30cb1194e2f18652821301dc084408980ea0222041c075010517b62f085ec8caf178c32b40a7853a029a156c297055914362f2850c8a1317942844d518bca3542285c5e50a15021603a80849a9f179c6a7442b8bce10aa219c5e7086510b62f3842c8863179c21847938b5e1e4a3a7c0751b711cde3a787369be7046404d8e07010137c602d8d7d807635f26f5c049083613ec1d54ddd87ee0f5a625c46318951d460f881e902c2057c16847398e721d426e8c513043215726e1c6390aa5324602b805905a11bee1fc845f099a12a2039c075028a1bea038c071002601ca0e7c5cf0c69071e0e78019038d312e23085bc86570cac1f183e51a612d165a2812319212d165a2811d18951b8635886e08db71d7c36d4dc189da17c26dbc6b50d771d7c35d4da98992100a6acc2991ab1366622f84809b0b18241804d5d9b3209ea684c2e70f1603d267dc36319f605ca182c29906d20c12494c2f51251341643a886d0cce21c2681c299060933ee15d83968db31b64057875d0da1339e1ba827882d305a41ed83e717b11c2638e87089943184c60f4c9f881616f264ec03f0262027c0614c9385ea2b5a648c11716751d0e3a1875f0fd12f4e08b812117ed2f362c484089783037401680ae82d305a468344cf8e861d7c396449f899e127a369c75f0da51e2e163839682d32f043c5816917a618545e684d517aa0fac6934bd397a20fac6914bcd8c2a32445e683eb07d22f4a5e6cbcd07da3492648c3d919220fac24f8bd499230f6424f8d26983f307c23f4c5f8836105c59b4c21883a308262ec049074d308602383aa983f106c5e2c417168d2f063c58baf89920f64201483d8bce3802217c4a70bce035421746d58eaa1b523f2c09b02050c0e14c83028f1705a430987e51a3618543c5883c97430624539c6d90eba1b9a3c5cd1f08be132c23f84cb08be29cc1ec8bcb07da34743e786450f15064e22f81928fcb0f841ee87e517991bbe38e86ee968f2cdc1eb4b438bce37f259bc51f0a3a16f2582c375031927d60a0841d090d20f668b83eb17951fc61f083dd17991f961f08bd107c20f7c22f81690c260f6430a89f517a62f5426587cf0c8a11fc3c5ce01094d1b1612488de86570a7c68e83e91a2d0a7e1ef83dd1a4905a6135829f1a121e2c5b281690656324a0b4c169053e340c5e38d090f162d941e286c50eba1d043edc20d0a4d))) (q (ReplayFast.packedGroup 6 0x175c0e082ae9f8b17347e446ab9f8a03fa029c05100a61aaa252c1771bbe12927e4c2e306890d1e1a384849f8f16347974fc5878602427e1c5910c5615127e0c367073d3efe31985449f7b0f4c26682f7828e0bda733c20b1ccd3cfe1f78f3e9f77172c0eb4fb983b2099a324c64902ce12b27dbc2c708593ed66d28db100e1025e0ae84351ace025a7d9c33f07353ec625a83fe9f5f00ec15281ef03893eb613b82d904f13eae09c80829f5306a46c34e8d80663a327d3c6310b793e9622f83f1099212b27cfce2704ae3e7a268c3f109a13db61f58f6c9f47094c7d0c75d1f3f3c1c13b4f9780823e5a7cecb371e513e6e12982769f33010411d8d969f2f08ec0414da38a2a368a7cac2e105513e4e06e818a9f23007c07b83b69f1f0fbc6aa4f8d87de1c62284c4e10a113e2e01b8d968f230e243c84f898846239a7c3c6b104053e1609c8e98811f05540c686e90dce1b6c6b68095011e0f0c00480fe82bf028c0af81089f070a9c0e244f783ce06ac0e244f189ee13c42de4f8187ba0ffa280c38d0712167226fc1d109be14027bfc3df0ae20ffa3b7c20b00f91c4e3b783b08793144c10b82f507921c4c36f86b10206003c3684f7d848202227bdc20d0afe144c1ff84cf0a493de6112807c9d770dec75d4f7789de13d4625847e9eeb0f1411585249ee701ac1da8f71819a17ca757c05d1d5d3c8609c8f2088670fbc1f88432927b04743e7493380860eaa227c93d089e24ca75dc4c503212266150889880d33aec0344f6f807a0eaa7b6c15d1c0d3dae113808090ef10fc43b4f69828a02227b3c3710cad3d960a780829dfb1f7477e842c87fb0ff44214f639c3e12ba7b0c219042a3442611c2191845260e04d80311306040a7a6c299052e3d326acc147069d23366ac8566819703240ba40bb81762332063c0cb018e009a7afc141083a011c0614f5d87c2024a724c297053a39227aac1470c5a121a7a6c147071a18b41a647cf9ad235b41f587ce9e5b160c7954cbf83be2b2a65cce8b1e9a1b1c0018e6c996703440134b598a060eea4c1c6df0d7e0202466c5d9055d232e7aa8b58908f08b41158cb290832104672822719712106110821d197d1db642188410876211a2fbc5f71e5a1864394c7290ed92326466898311921144465498388ae114c4c148cd887210fc22088cc9eb70f8404a409780aa0f9c04b4b4d844a087c1118b4c9dc7170c7714f5987a20f2c7abc5e50bc615827aac22916953d4e02e83b69ea3011405e4f4f80c21d4a7a6ce8b1e97359c21a4f498a220f7c3884f478afe0ffa6fac04d1be93d1610c807e9e870f0457a4f41844a15cc29347b78f6e03fa79fc05b07693cf635d8f3b843201f2725c20d04a609e438287031b2235b47258eec9e730454112807e9e6f034c064806a9daf00dc76b4f358c721262799c14f046a0222383c70701013cc60978db89d9f061c1ff4dab8d821b3403e800101211b4628982028c07036c089809b015e1b446b68d691d9d1806235810a86b7180430183d686570d6c1954da384aa08021d4cda305da0ea22e3c6a50d46171c6d54f2f89ae101a796c5f706553cae28b85449e53117c793c3f907ad1c3e019822b00f9078e0f187668bd701042f546f98df21c3a76cced91c193c9675081089e4704bc790c46509013c7e2658e429e3b00fc0a580829e3704c47064f19828a3a42721c3f91c851c8e6c886bb0a260864391807f00fa03ec00282029d0315242a186011d011aa610881a90d513c5e23f8f158a36146420d84170b793c4e06f80ae8d9f1b3c398401181360042788c155012110f6108843c9e1f06a40d94f0d85f21492785c02b0a4a358c03e4f09806201f2783cd6d0e053c1627284e1004e0ee41db83f509453c0e26584829e03002c7764eff87ea372277ec3f5076d3bee23581729df3145c2b34ef78012019a233c46908ce3b4a77ac05507ce0242720c0e11c813bce28987229de30fdc5a34eef84ae0252776c513041a07fa775c2531dd3144c0ff4ee7821a3a7c0844d8f87da363a772c13901093b8e16b85da8def096c6bc41e38dee078a770c4830902174430085bc9dbf026c75e4edd8c160dac3294edb88ca05cc76cc3690219362e12d8d8b1c4521ee43b83af10f53b5e11c8d969dab096c71e4ed389de13d42de4ed19c4635946bc4ecf809a3aaa737c6db1cdd3b360aa8e069c83013475b4011874201540aa80111c8103a601c841d184202fc06185d701d2375a6b0c1dd09da35826c0c5111b013b2e2e784fc9d930b841564ec788221f72762c1351d87027c0864ec187ae043430683029d7f117c23f4ebd82ae117407f4ebb803e072a75ccd6501293ade0ad84b91d6b3a9c759c18b1d631bb43654eaf80be0b42753c3eb1d4d3ab607787f29d57055453380909d53026c0574ea782b602426b7c05507ce055408a80911ade01ea20fc62f083e1212752c5171c7301dc71c4ea387ea0f5a750c485021a3a7e1b483289d3b104c2de4e5189f2394274dc4f9184135ce12981a91ae53a6601b80849d2f1ac43574e95847e01040414e938a2e3772748c23901113a3e36a86dc9d1b087403e473d82ba1cf2745c3eb02ba02520dbc077013e02f40db80269d1302f42ec80be83d3181418241d383a607a2743cd5107713a1626c84829d07146c740c5190b7939fe2ec8dd69cfb) (q (ReplayFast.packedGroup 6 0x2af2050c419014202fa56ad02715aa0464561410181fa040400790d7878e080a86ac2b901e5434e0b082fb20f943460a38389046e18cc1a990231f92401a867c2cb057203c2866c2151a19430610a90c095cb42bc0928ae49d3b0ae474e50cb82aa025274ec2b704d11d6e3ad8108883f107c24286211d39030e01c809d01860a7416850c989ae1022863c423096e18e44c250c587a212125f1c3df17c536662648d98866f0cdc06150c384223322860c21115e142fe31985469e6b0fb422e815d1e6942f61b28566a1770434084836902e540be8178d0ca1670974859508b8716422a85cc11f010142de1c58290a16b0a5c14d81c4a167097c16850b189aa420a857c11f02462b0a856c15521512fe65fc85ef0b96121274fc7d11d8a3a7c81f4fd187e23f42062c22f027603146dc50ab9bca01ea854c2f50da2003c07e428d87160a32853c6371a0a19a4337887ea14b0e542ca828c8f030e243c0505da0ba1b02764c5d71d91428e02d83b8a14326f44dc82d0a13f135c241509d8bc6158a84dcba502322e627e3c3f31f8d3d461538f50a133009400c80c29ea33d447c150978ade1444383c615024a1c1a84ac1250101424e2f085e30d49424677a8cc6a11f069c06481a2a11b165426d508b8c5a1a8a844c6370d45421e28885710a4d421628885710a4939a612d87658eca01f226dc4db081138ae03e86c10d721ac46b68e691dd12f366b58e2a8bbf097c323856282070bd408e81031cc1177626a8bcc8a9f17742ef854ea107119409d8482a07f04d481f4ebf89923afa840c11900f541fe08a818aa0fb04bc81b4e09986a34bc7048c6ea0f715cc69b50338d821ce481950798ada14aa83bc4bf06f6063a7ffc57d1ffd41d6232810e9d7b045475e50738c2622e26cdcd9b1ef141c60a38486a0df310c08c8c7aa0db133422f863e9b470bd46d1506b8bce178c25550698d0e0992833c4b510f9419631686a68f5b045c06d82a10f59329e1bb8ca6a0c715f43ed4ba182ae2e8476f4f51804a3d42388c51107ca1c4281ec0dd2079195e1b28656a0c3189c7ce50198c1a0c1a6d6c11705ea4062170c4a3018602fc1708dac8fb7144c3ed48eb85ea045c4754f0388be3c0a82fc64b0c213b0e0a58484826304c4761505d8aae14aa776c741000a1c04776505b8c8a132c352505986360b5a82bcd911dd141560518026a0a70a5c14d81caa0a3053c122409d8072038c04e80bea09f07bc0f382d099cf088c673504d8a26084c71d504b8ae233fa824c5791a9140ce28a9032a08f00940e24ea1822e2c1264ec21f0aae144c64e8d7f841a35fa64ec6b10dea3c3c1398e3a868f327409884651e3a0d1c7505045801e02ca821c0c9014636e2820c139207f1194242503d8242064236cc0db1dbe044c04d86d8a077055c22e8496a07304e481bc465021540d677083d6a06709542a8503186c60e5a0c6c12303193b162328ec4a05f048c0928c02818b005c062502d852e0a6c0e64bf38246047c5f9502b87120d4a814c3d10a89409e08e81251575409610882151981408e11b86330a910eee2f283baa04308dc7df501f8a820f4423f501d842a2c1a80dcac715ae3b7c586501988ba055c0805017852e0a641a85015853a0a640864f81897a3e02809c3d10a8d4046767807a9baf175c6eb4f058bce03541684eb98c66051c0c94dc387d2370a755c0c901e137ce2d68f048d5300cc354401187ce00420dbc1131d55011602281b69b7708346dd46b3840e1aca4c1c3e11be5211e12d8eb88e7b117439e470b8232260a327c20b0c9d154e2b9855285af0b5c385464989a61922301c02d0c051f7e11687de89ef089442343b1807613da1acc35907612d661fb8b589eab13647aa4e1d82c63872807c043074902ee17080baa01b03345a144a38bce128a805c3cd0a89402628a8202911f18e443ac88d10ea19d4447500787120a42802c4651bb9400e232812f090540060cc8f309fff0dec13c4ffd86c2099a7fdc6331fdd2fbe5f785609ff305841bf81a2992332440354ff789c235427fac45f099a12027c1c0451f051bae36a86ea8fa304d43e84ff39b8206d27f8c4631da53fbe232813b0909386609682fb02c2041a70bce1700d638640364e1780b2015c6b58e169fdb09046cb45698ad2062c7f5c0090dd21b4c0574fe98972108c1f184969fcf164c2024fe589863e4a7f1c06d03ba06ca7b9c03700b60fbc7b94f0189860ffa395c72b1ada1cb46c882531e021d727f0c6f30dfd3c6e0268ea69d43052c04f84651d423c6a76fc1131dbd3f7e11f85469d53044c7544fdd87de10127edc5cb0bd93f661e38524968f105c2388b469faf13b41d14d73807a0e9235ac03f01051ace3598d6d0d6a36446b94d7184a635c43ae4fd5823e39027e8c4c908013b8e205842a9aeb16346ba4eb5843a02022b4c15b1d69025e04d80968ac715a41e685628e173f443858ee28c33136c20345db819a03c22e0c5f90c310b6e2e082db0bb53f4e03b839f060e0adc2d283449fa3170c1494fcf8d1e0ba45fc4fcd828e17f2595c07700ea2eb45958119173d3f0603b8fc0852b17e414a4fcb86de195a6fac3670611372e1f083399bea382a100c0770672372a081c7011ad208040fe83c7001e040a75cc3ed1d72388a6afcd5f036917f63168482876317f41d84fc985be) (ReplayFast.packedGroup 6 0x207c4e748618416004240fc049047a44a240dc4f90485202e15f82b505320a5c1a483510c560e723dccd6520991ece0898fe4820f041c3d7c14f1c511eae12987fa8ef3094c42741fb90c2219c18a887282673c1c6734107802228fc13582bf056a0e5c535801106ea004413582c1057e0984427825313f502ae021823f225100464d78a3f03f600444fd408d80ea02aa035c07500861d4a008c011011a055408a8dcb00d604cc083863b0d1a2682099c20521d6043c10c8a56821f08ac871406b8022023408a807f020e0f840aa86b91ada0244025807f0d7e1bb4261818b01b200f40354107811a055400881150d720f846b6809100961afc3768dcb057e0b0c07c816b05360a743bb80271fca011c4d0408d877a0234890808d0022041c08881330d7235b408786f785820afc15a82c32141043e14c829d009a372c7538153021e11ac5444133822218ec705807f134226fc099822d13650236008808d0d721bdc03b8107022201ec03f80290066081471990eb14991bde517870f143a43ac11782050f722882378c299053a41d2046cd6d07c20a6414e808d01223a9c0a986f11456016c37b408d8096023437b8a2e811b012c005870100220afc161910700ee05ac10c8ee9011a1dda37bc077220d1bc65128a5914e916be11890ea81f706a407ac03521e100464f08011057e0b0c88e874f02d6280c07a86f10782269401b8f330bd6365c5108a1d040a06a401a82a11fe503d688e83e11ada03d40ad8a292242447451780750b6a16a415f82b5006e3ccc7198a21144a1bdc518871d146618d41cc861506f221ca07ac0751dea381c51289a5015700dc7194011857e0b0c07c816b002202aa061d1130c050046799807502aa0a6406180370e9e207c2f58e3305ea292c5348a09035200d400840c382aa0f8406182f51366381c36586ed01f603d40a58fe5141103d64d98155056a0b0c07a8a0901da036c44840f5856a0b0c14b829d01e903ee17a81131412107472440c382aa0a6440f40ab857e0b0c07c816b02aa279440d82bf058603e40b5815507c20a6405587ab018626743bc881f1c0e03ec77986c68187044c4e482c1057e0ad42d78297083a030a3d5c0ab057e0b0c07c816b02aa202a055c2bf058603e40b58155056a05344e480ab119e267407680db0fe902ae0a689c9056a0b0c14b87ab09861ecc23c87af01e202ac3ca48cf829a27240aa89c321d6233c4e784c7097a084c42389eb13ba1c744f349c3845e273c0d480350022275c02d9106919f055487589cf0426241423c8d7283f728fc4d7912703f6270a40dc0f90532274c17a8117119e1a340a841fb9416271c0aa82bf05860b0407c816b0532207c17a89d3046e206c0fd881d04d2145c2c38fbe941727ec08a82bf058603e40b583e102aa282c77d8205046e01fc35c8d6d1ad2024400480fd05ea29aa77dd0eb02aa0f8408a8efb0d7235b46b480950122002407e81fb10353bee31d807b00fe00cc10a8a051496053480b4a0b822a05546e582bf058603e40b58299052e207c17a89b3046e40ec40d8373071607ec4e284c7011d272e0a98299053a271c4e5815b021e11ac4ee4107857e0b0c14c829d020e3bec80a49c3947e449c50582bf05860a6414e8a2b00ee44642328111021e054c0b98ea51386271c31d912b0d7d270e1f089c313ce096c04a86cb22571bb47f249c387c218ec6e586b91ada0254048804b220e096c4e14f278a2e3c9a50bc23321d5282e3468299053a27244f68a0307c201dc88c8465022204ec0878a0902a6085403f86b91ada3bd404a8a0b04b63a4c50b512985360a5c27c81cca24f26bc76b912585820afc15a82c307824282875c1ed21d5286e08881192232286a80bc633202d448e15082f510bd44861e089a4a23f0f044ce4e3385360a74719511d8272446288dc29b053a00e47194e498296392252cc46b021d28d609d9118935f28d405b8a59078226ba52cd10700b60ef452c45c18b8a170207ac03f01ea02f2041c2410105446623290149e9308ac3878d639ac64212006c00d1e9138fe2768e3f08fd445e373818aa22b394c24244e789ce142a7cac1a91f29444e20a900ea2230efc551510f8b22443a832c38b20c93fc62308ff0a21f18a42a446a981361aa224cc1571dbe117424c5009882a0e8a7cac09b05ea1ab437f900891bb083c46e483b90763e543fc48dd85ea402244ac8951f2a2372886c5d30561442e6c880051dd13a0e74190bea17300c485c5109a1ea1b5c36846e38dc63b7a737c45d1cde0652883c03d0ea544161e5810ea2070474880c0331ed543fe1de8cd0a1fb00f470b50fb877a34d281dc63306951cee1de8b788dc740ec371873aa1f30ef45b74969854225a287bc4151edd16ce2d98634a1eb00d409082a1015943ce0668430a01306a480450db8986436a878c2a10369357e09282a11abe0202267c4cf210943be10b90a8a1db1b8407e50eb807642d239ac20f16c9126636d8735093143a65b38117169114de29b83d6a1cf084410a8cbca1cb0e5426c81a6a1c7084452b42d19482290c168428d846e164414650e18422294a86fc633210543763169082a1b73b3c31d4fa78c4a3e9a86cc13b20850ff61fe8844a187086486148e186362382857cecf00f9409e299847e95cb0b9c0784419867a067a05fd0af15ca)))) (q (q (ReplayFast.packedGroup 6 0x204e0b18f30840303e41008c87023e272a100c45f01f204441828cb7099a080465e83890346058c6298dc50232304a100c125023a218207cc305196e03e46ba8cd081f303e45a9807504020b5c66d420181f22d4c29082010ada15ec66f8645060a32dc22f84cb10261a8c34e847f0722172c1a248138996117c721807514aa294c83086270b6e102c27e8932840303e45a98075060a32dc1008cdf0b16204c7998f29027232f4629901905ea21a2100c0f916a601d41828cb7119e3ccc7948cbd0a1e185410b85270aae1cbc46640f9860a32dc07c8cdb10921e0c66888670d761cb44e186b91ad21b0435885570402314c1fc88cf14aa294c22f821913ba15ec66f864509961f4c0a990a9211632f24eec78d07fe22e42598ca09387233c2b6858b19be233626083fe90cf3d1466d420181f20802424ccc721fe0c146ba8cb6840338e428e886304022bd23c1c58d1fb908061828cb71aea219a07cc3f90a2e03e462980771b1103e61828cb70a2e161c1008545046e32f41fc80f905ea21243c18fc1119921261828cb70a2e161c100854107f22122100c9c3060a32dc11b8cbd05ae01dc100878305ea314a4e1c9c30efa0b5a4e1c305196e161c1028f2b0c66439a4c1c1d70d41218662982ab1825212643083d68d6f13b4804453789a6386a182c983190e270c22f826b07f2233c182814500e63da40c98bbb15ea184c29b8253009a336c12280930c5a1b1c66f82f920c50c164c18c871386117c13583f916a6082c4ee8cbd04860f5c16b850f0a3e336c4248cdf0e66387418286b718a5212665e865b0c2a15f44248785108a00c43ab8c21182527764c18c871386133422f826b07f22954529814703261204319862d19b6091c66f857d108a0f5c2a6851d1dc2102c25349c384d601d45a9820b0efa091c7de82429307233c52a8a531306145c34689f31c72304c5a98c53006242045dd81551bf9260e4c18cd114aa294c66d857f13861cb435d89dd16a627ce03a900f13e3317c79449dd844a42e44e5c68d1825270e66888cf1e0126be7168f7a93070fe46d448cf97760fac66b83e1175e3342441c37b1c95219e1e08cd090c717c471a8d7290c329545298466880f1614203485d8056020237cc1551de90cde0a6809f066e3b12341c67520b1078614986f903c119f608e8125171d19ae33e866b12e619b44c8466b8cd61a0c4c0467d8cfe19f4332897690a719744394519a14e220a275c51909d520f616590d4903f415c363480b9da617c23b0c45f1c8620f438e47298c523cb209ec13d1d311c8e11080808823104406880a68d8744946f88695877a29e2003c6bb1e76001c39140ff8db603fa30bc0051b0d17e631990708a87082c531450d94a639e454844c7825e446216bc5171e51040e5468103224909ee16082b522520b5c11981f68207040c13d42919e1201fc50281111b2909ee7278a52820727ec1f0827b002216e4160829b05320a740d785f913c200cc26390e1035201f436086b90d6235b473c8a910a2e161c1488a6b020628ac03b80271c66012c28680930122093c0a991050ac9040e08e81030f9e0fe45444291871208dc1488d610a85040e01985b905820a640c082f50206284c3c1824f223614342b245f99d323fb46df812b14d6284c0c08a2a898f298c16082b5035e07cc4fd827b1d1a1ae46b6875f1c2629e21acc26905110b5e14d829709f2072a13dc3c1007a1bda0c1c7e704ed060614c8297224501961058211149100464fd801104a60192083c9c702aa272a032c065020e00440c0820d041627920c0c01100ca06042bf8a8c8303041c008826b00ca0b0415f82611072091c0d7824906160a5c425885704f6131c32d818110a61a5416b88588303185c185801104d620e414c884d052e212c15a84bd0306213c1a0818110b621742e0872906b1060e30b87031ada1c1435d8107030a060c03f8f5b138d131e13d86170e0a1aec008826b05820afc13082b5073a213c2fc84c68c2f1c0c6b687050d76041c4e6898313dd17e6083801106f6061403f89ea898f019400885f906f6290426389ee8bf301940088a971402131e1f0872b07fd09ee008827900ca041c0088a3f151a27844fd851307c21d94395800500020ffc0c18e3c80cb004414b881f0d86219c4d7806504f61b0434984c704ee215c41c884b0a7608f442a81b114a5131e12a88608657117c1eb427b919e1b0c40f8a3f002209ac03f8e8d0222045451a880b047a2872032c0110a421b0c1858867135e019432d862b0b0609ec2a588cf103e28fc14c8297108a21a44318857110e08f42fc85c513e2185c74687610d762cc4396832b1f02222432289f884f7094c42b4065919e1b0c40f8a3f002209ac15f82b505320a5c1ce8633146a0d34088807f0d7235b40328a3314020f8412990ca80cb207c467807f0d761cb435f86ed0d821a4c4d78a3f0022131c1bd83ff04f606441f081dd01b20194038899e935f00442c08a930022233c361881f147e0afc1618a35135e05ac38e89fb14562a241298115197126be00885791521233e08389e090cf004413582c1057e0982430c25313fd1b0e008810704d63974008881f10c209ac16082bf04c21b0c4f94861802228fc40f826b057e0ad41cb8375107d207e0838011103e082c10489d2903f041c0088861040e) (q (ReplayFast.packedGroup 6 0xa74387829096bf01640364a0b8a5a282a47ed0c51f7d09be106826e8bef19742fb48f9806e3d9240cc20b04dd12363b7820b1ab9122624490f30919205e40b88190cba205247bcd1104122d7a47ac3d30901124624886710cba23da477c3ed11db14444bd48d9968a343207bd0a3076a0fdc07b46658cca43a459f46658cca31840918c4c8ccb047408a8c94892b17842f1869c892323d447c866511f9123e2558d0f091b123424788ed092a23ca247c491091e23ba246c8d511a6123446c4d6182aa1f3c88b486990d23392673cd690dce065263bc51f07ad314e78a902712652fe67bf872d05f22bd671690848a7f117c03a814b1842107429f84811d86132c1ad81ce92cf056c75b8feb0329259623283248e570f843958f468117145c09c84650472161c0458ee70a89258e0ad8998927f181c32841cd9c3e3d8c2de85d9039924e66b1807e85d30ba45fc4927805e019a370c2f51b5a06a437086d09247145476a45a598ee056c5d544e98b4a13a2485c5c7051d241e0ad815518e90c961f783d68293052419247c1805e2bd2297c52f07ad1efe6438c528f7b057473746b59cf6359c7b6461d85423452267c4cf1efd186e1098e228bff056c0ca45a18136046c057432781ba3aa2192c2410d690c8e6e484a3063b070c66e431986320c74193832312c90c7618c892f064a248a18cc31d06420c64493436f8c36168430e427586de17fa139c96712c61254485426f9baa374a136c27304da1ef413787be84db09d413687cc84e71f243dd82730f81240e4818937120a125449f49039272240c24689069273123c248893899cb016c01e8e4500da37247fb90a299bf105c77849cb807a272a367cea70d9e3e0266ec03d00b601ba66dcb0719af077c07c4baf842a2eba2e8c6690ba109ee024827a8b830c542e0440787e6101a668c57f20f5331e2bf9048997b15fc8254cb780ee401236cc02d0db1154e1f685529943081c7d44c87813e3b6250dc11f1435317e0b3906c81a303447634a39802228e2541c103150515ae1fc856a98a701dc7604c1387a23b825f7c60707ad2bd63af8d8d15e92eee03a803d0462272a0cccdaf095504a62328047083a1f446e2819902511c461d08710975f08641058ce4971f00040028d7096631b042ab8dc1210913ae28184ea95eb077c1038e2d1e1d16de2db84fc94ab102429d8db494a715845f78d848cdb004c33683a494070dec68a49dd8a223d024cdc3f30e3126661f68eee932b12cc20149819c5225fe2018479201d25ee10c8e6892df14e476540a380ba028c1da80d51b7119b61d98f531ca5197e32f866d130210fc4b748cf81ce04fc0cf4841806601f227bc017003a01b200fc4f71081006600f801900d91b7e1b0836d034919b636f89950dbe25ea32fc65f132a1b7c467465f8cca19b432f897e92f719e44cd46df8cfe19a436f48cf8cca19744bd46df8cea26622e8c65d0cce25d22b4c2c30b7610b20cac4b91f2503e62b48b53008603e47728c5281f31a3460985d1190e15a45a9819519a203e466b8edf02ae1b7c36588cf15ea3dcc8488bba919f03e466b868d18261744643856916a600b488986d8868f10741a345d18ad21dc45a9456993ba0654668856909ae03e466b85d115ea3e342f8803d0e32331c1d283f30c0b108c20b841b0a1210ac43d845108a621e40eb88008ba30654668856909ae2eec07c8cd7119e2954529804d166202447b6815318a63cc483e8077025e119400b801d014a427c24083a70ba218142de8df314052cc65dd868d18260654668856909ae03e466b8a5514a61b1c36d8e7b18a601dc0978465213e057c24085d1082e10b41df8cc707de0ed477883b307ae017c27345699776321c3468c13023e15a45988af48ad31a3460980f919ae056c01e83a50972037420a8568966303e466b8fd51775290623281350901272e2f8805b1be6218a0cac0f919ae2904629845d13961a346098a69190e2eec026815d15ea06540398b52939703e466b8a4118a6233c5dd815d01221b2c3768b311395107e625841e966303e466b8a4118a611743d981950782321c5a9807315e9065601881951c0a4202534c1570f6629cc76f4a419e8629047c28b52948303a4609803d1482119403b80f919ae12d41fd88cf14aa294c01883ff077a1cb466386bb00b635cc2f8863b00fa01ec20b841b1be6321c1028111024a3bc42de8863197a146c51981d30b3a3efa52cc0dd1497047c6f3863a81d300f404f8135083a03a419bc3371fdd290623280771482336c2b88cdd07822bd41de8cc71bba14744314a4194823d0a524c1391d212906232807701f20ef4663805b1d2600f46b985f11c8a01b42778dc91d0d28ce3148e84825704ac74c453f9266022429f848494633b4c6da4a2f845a04942ae4a2980b613841db4a25805637fc510cf3d0d8d287601e85f1074a1754505c4e309f928262f884ed0d82155c6bf4a05844a094c7154a03877e331a4ffc51b079a016c6b9880b08160ed24fcc46b00ee3a8a4eec0311395023e261808e9387053c7be40f981f20c1466883c115ea00f42f883bd198e21a61fa805b076e3fdc03648678d2609e2430c01300be39541d348498ae6339a182c3f11b51080607787f481f30c1465b80f9022208045a980851b7a3ccc00b8c13197a046c0908c53190e) (ReplayFast.packedGroup 6 0xa84059844d0159043e03086c301da01ec360855707820e240818299052e3d340a389c5069a15ec83940ed805600cc4d6406b805625ea030c10f13c2010c0308085074a11e407640618ee2060403582c1058601842d78a511b6608d4686911d13ee28e415f82c305320a5c513816b02aa0bd4484874f0542283a0c0c0951b6608c411a8fdd14a234343a7911d141e0604513410f80221dc41de89d7223e041e08185211acd03b6204809581da298c04a820701f2041c0768095040a0b0415a81f70535041e0768095040a150c7c589e081db025413b859304f603b4083821313c9041e04a82770b2603b40d7810e81db09ec13b82b50b5216542f782bf0b6a16343298593012a081416082c305320a5c0838a9714ae2794875829b137e0a1c10a8d1103c20d2c1a482d108f6053407683551429041e148827b012a081416c90eb053609fc1438277047628d404a820503c20a6414b8349029a041a1aac0db214e2022083c2c3056a03b413d82bf04ee163404a821913ce26744e689c901b6271c0b5810704b62292148c27b012a081414c829706aa0a6c143834b04320a4214dc29b052e01240e2435584f60b6404a427b8bd603e413d8213012909ee2a782778dee025413b82051b6509de13b8a83012a09ec16cc219139d09ee04a8213150507861c481e084ef09dc13d4291842e274a13dca83012a17ac10c89e084ef025410290eb04f508ee2da85a90b26165431a41e185320a5c0a38348812b02542dc85a906aa0a442c981e121d62e3a0f0c23b03c2096c4fd41e1812a0a0c142827d05220d5413b87930b2a164c0318d95035e00ec11783a50b5216d431a82b50bde29ac0f082d885230a4453f4355852208ec1aa837713ee26d44ed850d14a2170e73c8d651c1d143604a823b05220ddc4fb835513b626d4015850d04ee0b0415f826904b620e2286c3ed04662a0c2888e6886ef0d5411d809504ee16d42d482bf056a0a6414b85930b2a194c2f7850d0092170c4f08377133e27142fd827d050a08bc4d986350c2a096c4ab894d061a254a2fdc23b012a42d413f828704b624744908669123d0dde04a850d06ee13b411d85c30a2215b478545c3812a153e2c98a8c8a1b0b0415a82bf04ee0d5416189fb214227843d486c10d6214321aac0950b7216a42f583551b6a164c27e4355812a17ac1488a5105220d544fb449389da03d21aac23b07da01ac0258d8a85230a441aa809486ef01246c3828320590d5636180f8852309dc0d7829110821b04358850d13f50a46148877100210a4688f823b012a27ac01e810313c21b0c5988290847709dc54841dd9e1a1d3204aca63012a09dc3c94095812a0ddc13b856d05820afc15a82c303ba0d542c78a9113f64284546825707da389c0268fa10d8e1b346b186bb05f21a4c13c87a913c221ac02084ed216a14ac6dd823b061e29aa1aac9fb03ba26e40ee804d04ee15b4548859700a6393c6b141dd86ee3e3c0ee835486af37046c0435584ee2a444fd8a79062703e465086b10d9a355a0eec377012a0b0415f827704ce0ad401d89ed216a14ec0ee8a9113f6165c5358257074a0c4c16c86910d360e5c038840303360f2c241431385320a5c425830d10990b6614c82971292253c18a831312ae11f447241e185320a5c1ab82d903c225344a9896112be0c342e1835483c30b6414c8297092625744a8894b03a20c3c2e281e089270a6414b86750d063454187894686af245c48c868312350d560e881e083bb02544f6803b216a14ec276856d047627ec5468a2b13c1025613b83770f260ad416081f71f1e07742b68a63152227ec1aa8a7880a7095c1f68fa0801b0f7c28887410e4a153c3a487091ada095c2a98d8f012a09e47d68357001a124c02985fb0e2527b601d905286ef09dc53f81030a4216621aac05507ce095c7d0427784ee161437b4277951a09dc1aa85eb13dd0d564f682770ada0b0415a81f706ee298c4dc8a7f13f601341f083551ac63e8a1aac86b09da35fc1aa875c86ef16245498a63056a0b044f681f704ee15b414d829713f627bc020886b038a13b411d825306ee29aa4f7c5b90b5213f46da49ed84ee149c13b8a7f13d701cc00846f78a421bda441c01114fd149e1f9897e84ef27ec13b852713c229fc129810307c2144c5028005000207fc382cd651eb91bde0818a7e8a4f149c13b912514fd149e13b8a5d14c609dc01e8a7f0b7216a436184fd074d09de2c6827714c512366e0852484ef16242c2856d151a266c29381dd1106123412982770e0a1c0c35d8d911ada1bda246ca0113de0dec24680310d1a27b2293c56d0b0a1624293899b151a0a6c14b8da90076072c27683a51b5a220e4f589c7139a041c4414dbd9af23c1c7ff4dad9afe28ac3a486851e1210744f64da98b0a149c6cac5a90b722e3e27e85f08a4f16242c2856d1b2a149c5464a2b9afe1d043a48d6d0e021a1437bcb8f1ef1149e4fd86f7009a278470186c10d72155c2898d691ada149c3098a930c2a29ac51a8a2b1eda2a24264845f0906051c0a68a3f036e284a6cac58d14c529762908587020629726c6cd911c75361e02490529acf16e46f8886292ff25fc74c4d6399ae1bda435c04120a51d0e12989f686ef18541bb87430a552196432830d10d535761228143828638a23dcc2530f721d7a148c011052e))) (q (q (ReplayFast.packedGroup 6 0x11a463b429d85760df2006c4cd0019029e2fd8d150632237c4708894801b0a7407380e5007a13443a983f507f217c41d280d109da103c03980a7025e058c83e819320d612ac305861306d6194c70f8ed31c2e196c2d780f90eba00343ebccf50f530ef4676400d80e6134410d87a913be2de45948b87001a2e123d4c4d10f522104668905c8f53134487d8d288ebb34446718b67179212446894753853a008407380e5007a17c41d2841b081e117c1eb80a70f32138c09787048e2b0494880471380ee119474945b38b4e16ca233c3e300aa056c0488eb1160911560aa86aa87630ae415683b08893119c1d340538ae6089402982570002366a05cc0b91aa500362b9800d210d111e223844908aa24d2169c219186d09de03b805720a906c616981b104ed0a061728281072d0cee16e833b072d1b9622f8482852b0f747d84127852a049c37287148ac31c7c81841d98ac207642b345858b0a13f20ffc22504a628142898005000207fc6b2875c8c7b0b140b9461784de206431e8b548bf7185c2fd469b847a15222fec593081112ee6108dc51bd637e2243c3e1215d110e1ee84bb0b020ffa1e2c989131619d44b840cb8d3604640658ada867b13642fe41a183420cf41a240cb8e26032c08c8c6e8197047c08c8c4d078a044405481250ea600c406587a90c2641bc10c807d0d82155c45c857b18fd032e08881250232047c62683c504d601843eb844309b2068c24390e50836064c06583711305110e08880a9024a046408f8c4d078a1d4c2218193077a31ac02d8df11c8a1e746b985f101ca445420d8ce516b213f2221c111024a046408f8c4d078a09ac03080a90ea61f5c0188fb508851f5e1c4837f144643f2221c81509821f5c26684428faf220443f867510d9110e26083350886213439686bb00fa08146ac8f3b1a21110e2b684430fad21361ff83e1175120566f787d7877a319c6f889ca8ea731843198eb921a20e2411b865f06a635642c88e571f8a31d463e888f18fd1d367678e8c878b1d343a9811f02323134018811107891ea63168c608f3b35cc20b841b0be2016c01e83cb07a6118c37b8e331be616f23c9c3dd0976061a1e2c79d175615fc1128f790f261b041e2855709191e761f08c7b0f2715fc1128f79030e1b042ab85f109da14ac3098193096a31d23c3cd9f1fb60eaa0c3cf79030e3d1a3a9c119024a31840888119023e3134018874d1d7214840818753040a01f435d872d0be213bc27a8c7507ba28b462584b514660ffc2c08c7e8ea7082c03e86bb0e5a28b475c86330a42040c3618483090a12cc78a8fbf0ada0ffc1f083dd174d1d3608c8c588e271d3408f8119189a1a6c05481110e262b54555803101521d4c0c98ad907d61e1c5028ad28f0f135c1c487910346423c19e80f28ea7135c309862d0c4a2b843a98adf0a2215bc3c38ad307121e440d1908f01e63e3415b833d0ca6117c1f88d99201a129a3a9cfc715a608942be879d14091c4e08c8ba90222046408f8c4d0e9a1d4c2a584d7024a17c427684090e3212441e5909f0e261a5467147138222046408f8c4d060a1d4c26b87190796427c7c6803d074a105c215854b211a1fac63a871318fd1d4e08f8119189a049408887531f8e31f23a9c4d708121c641e583f3213e1a54631474d823e04646268125022231ec3a6863318c11d3626b909f0e4b0f2c2014713896e18e44c2842318cd1c261298d9c8d370f0408f8119189a31bc7c6869a8e0b312c81a46f78bce17941d946c39fe2404a34dc3bf18cd1a56319862d0b2d1a0e4c889930cea25da32fc5871e5519666258bc48c6b0aec15b81728a6714cc1eb46178c2e24bc32e892c8c2f19a433189408bf725144988675128517be31988fc866f011c20e833688cf119c79345cd88be132c3b0847e8b8b144c10985248b770d6c3eb436386c605ca1a6c309069916be22f8fcc8b530c14687454f827238a22a1c25b04263b42286c0751395141e28883e10432096c3b2800500021c147744491844a36043a087491ada1a146c780011ef111ee09a84650fa2321c0b94433807a21a2202c21f19c50b8e10f81df05c503fe7b6815d08ba026c07f86c686ef0ddc47d866f11e10dde334868111e50d5e79b817280bf017c28383b686ab40cc3b7418383063282171c5731f3d0b6612b857f0e821d242ab800d0e4a1c24397855304f219bc7bf42d18d82155c1ab429b818e03c214cc5170b0e408214bc22b0f510a4e20d8b46852317c4270886284ff082c30b876e84f70d946c242778b8a0c6c149423b8b9a0b8c15740d781ae32ca0fbc40b1df9078674a84f91cbe3c5423e8fde830336cc8288e28821f0fbc2004107872a14da059c25b006608443b2406194c602cc346806081db03b453f406181da018453f40ed820e1a52030c03d00c202542dd82c31aea17c420283a5079a0f3c21983f10ea6012c2da82bf0cb2025420485b90b520ad4161834509ae135423c847701e201c40f684fd20420e6408780ed0cbe2802087c095021d03b650d8095102a12445228181151502ce07680b28303037475b410f8cbe2862076c0951fba0ad416082c3057e42841df8a788167220c2638a631106018453f80b3052e0a747af83c1134a04644d040b394c6018436180ed052e0a7403d86bd0daa043c7af83c1134a26b44d989a10136) (ReplayFast.packedGroup 6 0x1a341de8d0d047e0ef468683a100aa05bc02a83bd1a1a0e8408e90cd04e6333c3548c3284e7251c3e780031cc108fe59390cd164e2f5c5cc845d0ec505be5a88b77165e11744c14105877a145c082849700ea3a5411f804102223eac7b281451e521ca4686816f18aa31b46268c73097e119c5d2416f820a125c74a8145008208fc7b2872907360ef44e38f1d0a2e01d47948fab015634342f382cf057a0b242d185ab0bc628ec53e816f055a340c0ab827312020c44487463f8736208224bc63f0e750bce2188f88820b04144e641fd8dda0652082c3bd19ea18fc08289ed1d4a0ef469781fd0e7600dc1de80831a1a3a940648ca513ca30d20fec46507ce0ef4095812f14662d445be8423096e06a4103875f12a6094c36386cb078e364439b849703fa054c179907c820b18fc1de8517020a271403a8f291a5e0ef44e18d0d077a1f0410489ee8f831f0410389448f830ef43e041058c7e0ef439d8073006e3fb468689ff0ca63bd43658737041227bc4a98253078e04147f48c4c93ff0ef431f873b006e3fb4686851700ea3ca40398ccf18da328c10d86f902aa045c4bb49ef928a3142329c15b0ca518fe727863e93a7032c08e8bf68c7f0ef45ec89d301f200cc31f441f80624252050c03d01ce0504050841d184210ac20f49ed877a273a4f5c39b10611d8e17a870a8c7f1d8c3b7416782ce18fa4f2c1210972119a3e0c7c115ad277e018811f1cb63a9a4e9c3bd19e91be602a83bd1d4e1be463649cf877e2c3a4e6c3bd17b1272666d8ce2938f271c68649b5936a2c3a4e3c957194e322a4e2c3bd222126fe41b882d062a20ba4daccd719e926ce2838b18839b13e40e6469b83da1e02153c41d054d0c5e2bd8706800f089435d807d000a364417c87db0da20c5c003425187a2094213fc6bb1b2209fa153c22f054d148e091811f184905960738164863f148c18f903c839b18cc34d40c588ca0124117813b018a36e408584f3004a029417f81cc92c3107419b8e9e854f3e0c0a682a72131220e2c189608b8b105c72f45af8e5a0be42e241999d7204bc0cc45918c6616441c585af0bde220c78a469d8c52136481484951e2e15121c9c4171da6190434e86a307260d124d6c4d921bd107e27a84ef083d26963618484934310747aa499f88ca0cf24cec2a1024a02c23eec09b128d0596496871d028202840b287dc93270f04550493192621b1a4c8cc590d6a306a37dc3f900aa35b439080931dea093c0a985651c421bea128c0551ada1c8404982511de9180627690f68333204c26681630c0203440cc48a582a643ba2a4cf9900860fec74a8e5f09f208fc055847908fa39342f085e3114a152428b86a10b391abe02a86dd0d5e0f1c7c34985806a0e8402a8953078e1b724c1c0350db9175e2eb89328fcb35746d946dd8236026c0d482f50d5a1b743f2494780aa251a4bbc2f512d61b1a080c15505ea045c080431987f20c62258c2cf059205ac258496d94d22cca4a9c9530ebd25ae36d8d910201258628b8e6a845308147b282288e831c043a08af492bf130c267495d86ea40f24abc94d1a020de4671484d806a2132154c2dd0551254e10382531b1a1b1a07ac00f01e91efe04f87be92a30fe47ac87988267355c12b8132929f0efc5524327806a0c9a4a6c37514051e8e15087a2929715ec26084868ad7161c2b54623807a07b40e34547845e42da0e3c2331cbe13e420b8f150a8e18840e3456b846e188c795425182a6093c2b541278ec20e92003cd9105f21f6c0038ee90da209440934949841e388a4a3cf4b1ce125161298104928704e40528f24820b0bd422e815d1d161b1c36d8d911286041216cc2230be213b416c4943801e07f2042c111010925063078306926b0ef464d49319b223282497c5e5213908d611a8f6481ff046c07f40fb841e03ea496c45f1e3d072627c8548830709540ef82070305071e0e481c7035a17642de42df8bb20b7c15741d583aa373a490c6d52089247e71b85f088df01dc2378ef09083175464f41bb9e7e3e3c2f88d731fee372466e40c982963c7403a8465019104c608b88408193027c01f81310212321c0b986350192034c74481bb0179247648e8973087225b248ec451087e25aa48dc6630cd2222a05ac47908ee0d4a058c0b5000602c248cc9ff13f1245e74f8633207d242676e82d7066923f616f81c11bad23ee12488ba860336145f7830091e300c4065808091cb045473286f883b701640ed486187de0ed443083b291c338d41d348df99ae33e2202c38d0d4d08a611484048a4b048c116807e85b3144416c85248f170aec3c5413782062942041c137010522e638f8eaa914b0af41648396912b40941078b56911f223c67a8cd11a69223e6638cbd19f9220e2f085e30d3d220612a825b177d206601a88188e0f08b4383436b822a0daa436c2091b450cf60a3833c820f162c08345af846e3f0a0f0c4cb0b5d02ae05581e081ef016c07b478980621e2202fc3f700bd21ae1b2906890d301d430b484d841e3e52420c217215920661138d5e8e0f00c4383481584722eea3d6ca551b651d8626587608f1308b484b475d805e1eb23a9c1131741194e0ae8c4c8c170d8485e426586e209922fdc3e703fd11a636d8d9121dd115617a810086fb179416482cd0bc61e221b5c00f001635a46b684548633)) (q (ReplayFast.packedGroup 6 0x3d5c135806102d603fc68682270e262c3c5ec8c6f1a5e04740ae89771ed90e4e186830f105a443441b40ff81f2020c1e0808b1616020c1e080ff15490bf616b82430f7505ae14c85870a2e0e4a07fc0330782020c07f82110d1a1c4c03e86b91ad22ad456d8e7b159503fe04180ff07ee1bdc02f80330e260f0429081030a2e2ad41f08b1305ae117c00d801508920edc70083a7074a18cc75c868d0a0610a4420864b0c220bf4130816b1df21f642b684b32022032c6ec40ff80661c4c1e08083053203fc860807d08861ae207fc2990b0e1c4c290810301060e5c56c8d0f21821a3488181a901fe2b22224c21104861df2221cab515b624f4583439787ee145c7ab839385ae117c1cb844300363f0427a84ef0726188482f4443872e0b5c00d845f07ee145c7ab8ef90aca192c28183930c5e175423f849d1c010e5e16b802300360fdc28b8f570a8218bc31084eb072716f42128e008577020c04582b587822c2a0bdc031181d04de1b990888107020c224813701061c4c1cb817b0ad6236209bc393072e148415d82b5026e160c5a842b5810615ac04182bb00b605ec346861d1c020ad42ed84428c3b0e5c68682d70726020c389817b0d1a160c15181510f462cba2b5c299092d0e4e0418393089301d43ce8e92872705ec1cb808314721c4c224839311b111260bd8397190a28e404187130d1a1e741c98c030546054474987a31a19110e7228082881b1ba437386db1ada1eda1cbc3970a42040c0418075006e10341fb86f70891103628b80751bba3b5c02d8d73081a1abc7004397872e020c3898521020605ec2218bb117521a342c18b9b14d22f821cbc52102060e5c221856b0b07020c389817b05ae1a341c98bf30df515ae221839701061c4c290810302f605b448380830e2605ec34683930f3a2fcc0a8879f1d25110e04187130a42040c0bd844305ae03e434683930546054459986650f462d9a221c39701061c4c5bf8b3f0d1a25b21cbc521020605ec1cb80f90be21a341c981a909da301c40c8c94872f05ec5a4439381060fdc02d8d730be213bc700805f0dee21042b58e451b06385215dc08300b635cc7008dc91c8904060ad8b04811f0ae41cb40838116346407c808b179e020c0bd8935011e040404582bb18ce05541298f5b0d8e1b2c35d86ed1d1a1ecc5b781491855020e0bd808f020203e40458bcf010601dc49a85210206022c53d8b6f19da3a3412986b91ada00f42248f5b02b63482041c03701050aee0458cec811f022c68c808b179e022c08082bb02f624d46768d0718ce0dd408b8253011d0aee7c281010116090c07c8b6f0a2e38e4394844282030a642c18ed702f6022c15d839319862f2c5b58d0d18ca325c46c803301021b0435c86b11ad204021c9c68d02f603e401e83928b070a64074858285770aec5a782151975160e01e808b1dae05ec07c82bb0a2e160c5e58b6b184e325c817831101021afc71c86ed0bfe345a2c1c17b01f20e4e49a808b1dae30ac01a8b6f023e17c41d284ed082a08fc68342bb84221cd20bdc07302f509b66978c6f02ba38220f9c211176e08845da41d3842232d41108cba82f70e4c02d83f71ae635543ce8e0100be1bdc38984171d26074c15d8eb918be090c0bd826110160ad404a8a6303e609b20bdc6210a2e090c795855b0c2205ec1cf876b1f6d074e07681d28727022c3268d1914f62dbc2908103007a0e4c2c18eb9088603e22c1c03d0a42040c1c980a116de0a8c07c821108860b5c26682430f8e1f0c260861c888700cc108807d0d761cb46968d21088633b21c9c8830b06136431484f507260e92326c08b01da193230ec61d1861193653d8d73082e17c42c3803d1da6385c162825f0c9a373c2b146af80be0aee6e48cdd03e60aec216467d840e3e6a24bce451c2a017c6c1438184be191c1c0890a88830aac5d240c181ce308420e81411c4a23f406042a38562176427a8f6e847f0a8438a881912421af20b7c0cb0cfa2e52082cee30856118424240a18fda028207fcd7b05ea435c385408b82de021c082816f04723b5c03a8587077a0e8428b8f1920423c74794808b1a1a03fc5dc8ab117ae2e645d2802f009e0a8a07fc3bd047e03fc36386db077e406a151c45d0db903fe6268ae7194603fc601416f820a394408285170b0e40840b7423f9dea194c1de86f9194505be39d816f00ee145c79483bd047e433422082a317b111068178379883a245a151c3bd05461ae4040885d00660c440748af2854701541de8d6d194a3a9c697423f82de0ef468690cd139a0ef411f8125025230d211fc3bd047e1ae40408129062108fe232812f146601dc082826b00c2161c1de83ad1ada3bd46bc8153049e41f47988909002e158c2f283a7077e373c1628e17161d05be1de8d0d092e2cec6288227006604142c3851702de2d1462680810d721afc3768ba50e4235b41de83e700aa1be477a8d7907f2117c0a9824f0e3a159463984ff06f20a8c21084a9096611040c8416f877a343424b8b3b18a2089c01981050b0e145c0b78ba5047e1ae404080cb0fda2fda24bc68d0a2e05bc79483bd1a1a04142c386af023a125c37dc1510ee91abe1d08b51165e2c9c354c03501360bd40d4820f0d5d125e1de8d0d023a433418880810d7208fc5ec4311806600c4608423f87ce1bea0b7c3bd18de) (ReplayFast.packedGroup 6 0xf7449a84bd030e00ac018868d158900460b084df0afe0894422878d05da0f0425a887d048e08941ee84b51e8e1cb435d807f02221b6c0c380310052000c00882e11d7a2b6c209868d04fe2b3a209c46507ee09243168337090a268c14942e19bd600444d58abd1842107427684f305c2133c62584131de22bb2305c68d1595182625a874c89bf058426f83c11635137e0b082ed0c16183c2bf81f50c120f0454f821f09bd183e1ee83c1096a1364112857f0e9a061c49d8031049a268455f460b82c215fc17684d90bd212d410682491275182666b8aa4826f184c09b440f80b6103c20580f7004d0e1e26c8147071a10147aa8fbb034d0c8e4ae80311cda1ba20b0cd3506461dc40b0435b84c216f41fb8b370c820d6c1c386a28bd33d341c681ad89b2424c0d645b780e62de2286c5f100b635cc2868e010865143602d84a31b92143466e45a788b6272a286c1c3037e08343e4440589b218b4202449b8b4e16da0b0c2ed17b2177c5bc412d82c20bec096445b848e1f2222cc609165d0c8e176862f00ea0c8c326845919a229fc5408ca5161e403c20a8417083610747788c3508ca1b646374459994a18bc191874f01de17a440243238c5e01d4176860b19a234e422c805b0be235cc70083230a19116668c842307c6329425c8bd902b6403c77a84150d921b2c20e87270dda1cdc61a8fe90936257422d86371a1a18b422c460b8c5e182c24bcd730be236cc70a84970865182e31782ed0c1e36d4276860a8c5f0bb43178b79194a2c3c70186b91ada3c6c5ec465f8be235cc0e58432892f06fc24b464d939e3462317c2ed1ae62de420e8225194a30d4784811f0d7e1bb40ca815b17b1182e6528d190c162f620eacdcf03aa2d7a311c1211131188612387f885df0bbc07945e981c2037456344598972065406e8111031e116424183730bd21a7c26e461d8c6a3aaa307c205044623e4686460b80aa056c75386c70d960be439b8fd91fd118262ef8b98847f049411f45df87d607fa176c2ed19f1137e123891485db34bc0e88d2f05da36cc1de84df1a4238542a8c1bf0be1137e1de850d1a410bb66978d3f05da2dfa1aec05b1b92104418e42ed97c20ace1f081fe83a30f0458941cb807a016c722868d1ee23802029c0f521e9014611285730a22095c1f6849100a6363c2a98d5713323eb42a881d109be01441ae82b2835b18b46f58049071a0cf47aa84d908c6118462586a71c3e06b47e282ed0395174611285130fb6094c7768784839308cc0e445c584d601841198deb09f2171474045879eee407a2c1cccb1a160a8461745758be210cc6b9456b9fb6367c1d1444f889e40945b4456784aa082c13f87e888ab085422a4565927e194430483d68ac7094c4aa454180621dba28cc26310ad111e28c854119e90cfe223833e811719ac04585630d0219bc4cb4563811619ac4be866712f115062bb8d36825b04b40854145828a3a5228cc5810aea33fa10dcda7004e378c308413f84361da41cf40e7827e039c7a844eb942e188a24ec461128511ce66b8b18889f0c2c44a4449822a3582221c5e710810f6e2c585de878b0f6c3f840a786a6029a137c52104dd0eee1e88c5285230a447c7439787da248a166c2130dc1098616682c904c224ba067c0cf02e90d9e01181ca866b0cd41b38562872704740928bf484130824671820b16c90826104821516b50e1e305814886a30fac3de433f889e22ea178c3f700b607ec02f8d6b00dd0a960f782a5070e03ac17842dd93120b744c542bb85760cfc33c867f11150cfe438867110e50c6e68290a70a321a04446430f87ee016c0fd803b00de38040dc80d7209d0c2600b904685bb19744c642d78eb63aac08442bb910e221433a886e85531e2c572408380be020a138c3c504e2263c33f897484e319e433b867112e50906138880c83b321d448d885310e103fe07f81d884731a0c2e8898f0cc625ca0fdc5e70775076668a90a710e90196727806482930764130856681ff07ec432830f0636217a045c66b1b8e2624334897081073c147578e0080cb03fc0458d1900ca01d474984630a2e32dc04181490482053c31990bf04720c2411c82b706be376c1a9423986a20d3c16e8dda8107145c1fb8065047201d4749837d0d1a03fc686846108c6020c51883970236283a041c51700ca08e404180751d2632dc346894101fe343415480ff00ca08e404189b503ea051446d82f5072d0aa668689b503ea0aec4178629072626fc1548830847309ac03082388577271c4f540ff857603e403289c3067e019403a8517196e020c1e082d701fe2c1a19fc06501060f04290810315fe08e603a8e9307ee0b5c28b85870472197c7ab87291ce6140c529421b8c1e0c0a07fc21b156a2c4c4a28ada80cb03e407f808b1a3203fc0328b7882d71a34597406581fe020c0b582990c6626d40fa877b1d260cfc10e8a5f00c90cfe14c83f70a2e0df419f82bf058201843a1826110550cfe3bd8e9308c2118c16b8633106e0a6401987130a2e31bc769868d110615042b6833f0196426c3848c16867f20a4040880d0d720cfc2398449106219ec4194065840a019436142fd9b6e02020b5c03301fe020c686822702d626d40fa82fd072e047404084430d7111265ef87cf1a65110e5ec87cf1a5d0e5e3898c6e82d7020c1fb85170b0e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4137894a82c717c4276857b0e1e1b0435d85570e5a3dd4466413799ea049e006812705c215f42d34127826e2d4c09b8127001a15f410f845b09820ef44ec89d7043e00f42f883a509da133c5b989f1078a3dea09bc127001a15f4112845b026e272c26083bd149e2934112803d0d1a17c41d28c0f09da00c42678793199627c466241379b823a3436085570afa3dd4260874c824f2de4006857d02c605ac3468c11062217c42768f79193a1b0202fc2532099014622c8c32801b01cc028800d00ca15d43d48051001a0194727857521f20ef4014cd2b01f23a3436086b11941009e20a827e801b003467e800d00a200a45ae8d011786009c1fa8a6300b607ec02f850719fd009e1de8bbd004e141c6784027807a049a006c13700a200a40138a83170a0cdc6a583f500b6355427f845f03f6017c3248fb9198e3e440068b9d17da00c41ef8354801b331c269803d001a3522013c051026e00a40b2816717120fd46aa81a103c217c46b985d509c2395471a82490761003612b87cd12b6009c229800d1189068602d83f503f6278402f4167877a15fc4ea8b2516ea059c5b981e105b22d920b3c3bd0afe387459c81e118be2d941048249073e24a20b2c051026e0acc2bf8b9b02c7282426f4149877a2f3a09bc7ed005101460398cf516f201445ec811d80ca058469b405180a233d2041ce3f0755017e269808300be35ac22f816680a301445bc40838c8a016c2698cdd1c02017c2e384290705014669c808300a2068469d4051810600a40288bdd03c234340a4816480a300a404181e1044a3434028811d024a04dc2b9851104ae0fb4237809300023de43c286c10642219a09bcc71055630e2028c051044a134c03f86c10aae1a4c39c81630ae6095c4ee8553026e09e20b1c07f0d7a1b541fa816318e21a3461c8031013635542f88d731fee10547178cdc82c70fd40b1812f206e36bc3e9405180a20784686405180a207bc0a4c11d024a0522068c4d302c6204c097900301a2068c34384aa83df2f740b2c22505a201fa028c0510fda049461c8c2708de355a028c22500fe1ae46b680511aae34da028c6b91ada1b0439c869300a105262208b9880a334745368a7100a1020e01484d307f225440a48a830e3a317c0b2803d1aaa020c178850303de247a0b2c71d02a62f6c68d876102ca3bd47aa8c370d8e343424a80310d761c8a0a4c02904a2016c32283f9007a3554700850318be17c40a483a507aa147c883844284a309441c6862d0a6d09461128e1d1a1a12541288ba50e3a054c0b28b99083e1b0435c86b11ad243ba128cd0d044a094403f44959a1a38744e9816580720592128c6b91ad21b0435882251c3a094463288a50e390f9e1128d1904a3191426983e71bee01fc0a986b904a21cca237c2570ae6088436386cd05f21a4c4ee832104f106860b08bda820729bc541806113ee17ec4ed402980e600a40328575020643e45bc81038052148425e81030b0e340426c862903421a7424a846e8b0f01942ba83bd00ca0a7c690868d077a30ac6968d2b0062136431484b50af2404480180ca897b00a453f8d391502136431481a10d3a11be2c38f15103639aa202c0331d690bb61f08be284ff13b411f416184ae0fb428a820b04fe1d943638160813b04d404e40298052000c67e40298052000c67a83c105da1ea21e4c45d07910bb624b8afe8053000c5ae846f0006104c176800308de00a432f83bd096a24d45de815b0d1a296460a40298052000c68081a19eaa10142e5838d0c5a051c26c90031f760682237c00319e9085e1e5833c8053000c68082ed19ea00a4209865f0f5100a60148cf5042e264a209c3c115fd085e10c84d90492104a014ccf519c601841de802916b612d43ce8d730be2105c20d84ed042e0ef45ad89d109b2133c5b08ef104921f1a014c21919c600a43d443b98bca0ee2014cd730836105c2f885e9005213cc65e82610b7a11bc25e45e98be200f44e5891f079e28a225ecbc3097a31622a8c6930e7235b402844df844a3c2225ec93d0d721f7a209c4b5108510361238d5b069d0c7625c83eb08ba045c2068ea0813b3834643809d02e50b0616182c11e9d05860008d8e80070584001831d066f0ef4694431d866e125c18e435b996e14741fb846500ea3e646f58ef10cb2127219bc31d00062a0c0b082ed0cbe2e146b984170be217543ce8337198e2a3c6a58ef109b20cf425a8249175e1f1a19bcd4b0f3a0cf468882210052169a18ec161000600461e08b16800f1cac5e740038006058417684b507ba26ba001c161000643e400880070cbd000e003801102c215fc17683dd077a0c7419b8935097a3e043a681870e5a000c01886db1d7a303c0748c4e866f05842bf8225063a116c4e58010863b05841de80070afe0bb41ee831d126a12f47c081870e5a000400180310d761b6c3678ebd0a4a2e5c5d18337178d0c761128161002215fc70a85511089001e176800702c10b8643489ca800f001c25a872b1651001e11281770afe0f7425a8f47030e1cb401886bb000e01fa014c4d9007a0e9420b85f109e637ac346805b0bd209241d887c91c660d6c72a90a30946353c18e401182c20bb426f8011096a15fc1ee83c1005230842768f7a80532a740778a9b01ba2012008c16109be0ef42bf82ed0052004426e90668053) (q (ReplayFast.packedGroup 6 0x9e416cc25501f109e60218235160d095615080dd0ff9083e0218235159a2afc5618a49041e2aa455d8155108d07be0d38043046a2c6455a84c31efe1cb40f0cd9103dd069e3b88ae8820f05543d940bf8782018405f8107154a2ad40d380491bd6182c0e680ef15d226f412a80dd0ee60a320d3c1cd07f601940778ae91596069c06e84c31496200c0ad84cb1625041e55a8aa5039a07840248deb020e09561fd806516262c5c4de8acb04321cf456d807708ca337c1d24107839a07841fd8065020e09e458b8acb16362c1c289831683c307841fb83fb00ca2c4c58b89bd1596069c10c84d90e7a2b6c03b846520063c8c6ee86270a3a19620f0c3fb00ca2c5c56580f9034e1c3c70e871d03c21b0435c8adb0196054c58386b11ad211520e6c0a90c15069e58b80f9163600cc115894a817f0f0405f8ab4828708b420f40bf80c20f0434682d902862a940088b1907f62b2c0e680bf034d0736018807b0d821ac47278e7901f102fe05f811f019626ac4fc8f151ff5069e0888255017d050e58c83e1154a182c01883fb034e004416e856d039a14540a142dd9c9e00c41f08b13096a404424381110196081486083890c660d3c094902a834f0fd400881a71d72430478486c10d6207ba16cc3c113662a92168c22d15e1024e40f80928577045c0aa8f1108d21b1a159c75d0dae2372155c2b10836175a14fc1551d663b32146c9f1074909fe0658dd084f705542d241ad8712162c0d642799bd6117c1fb84cd0f32051c7fa8193082e27c43128fa7166e387c0118dfa820f37ac024845f099a0fdc3cc858b020e0e5449686450c3e416c21285c71c3e3f141b38f9c83cb3a741a241c7846e18cc0a389a4834f117c2668799099a01241198e5f09f2071c2e28f151c9a0a1c0f281eb03461d2c0d34271845608b4660426d8bce0ee20e6c237039a4084811863304f20f3428d826d1ff617bc0a3814d09ba08dc1c5828d04e237d41a54279a0161514814826d08fd09c67e48ddb1d3a0a2212ac633046e164426e8254825304a47fd82ff0836105c15782bd1da63a0a136c6f71e29095624183cb0dee1b0a128c41d148108f607080df17fd08ee251842d08da042210dc3bd161507be5838187929203e20b1c0f9016714540594143956a4074734413f8606183409f4133877e2dba08ec017074d00a62b9813280431d34664874d02f6061a003c0210286001c081811d0052086c87c4029823a008400381030ada07bc2cc862b00523ae44d684d913ea086c60d803101960a7c1de8ceb096a4042014c007020600840f78599023a0ef40b1802904371e7419e42099aaa140c43141f79aaa140c48f411d823a00840a18b78823b33d45ec800703de04742cc41ef83de00840038103071a050c04a8065028e18b410b8f55067a136420e841707a2118c1be81f703f7387c62e41f7881a091c350823b06a507be0038103133e0082028c42312d1008601080510f5233d4028c02100a105a602d90a303ee35ca010c5f11ae610cc6b9841708361e7402d803d000e02541fb81031aaa07ec26c85550a06156c77885bd0042008c30f861104363f4c35040738542108c4924051800e01442cc816900e6040c26c8629200627d40f783bd1a0e43e41de8221072601fc35c8d2b1ada17c47278d8f09da03e40058819185507be5e783bd02d1079e72780f882d3001c028859902063434039862909b2400c4fa8c3517b22de41108031019631bc04086c10d6205a44368d1c82d3032c733405180a205a40d0c07321f105a62db8051800e0194081820b00a20ef434683371a0e0ef42b68169024a0acc5cb4169877a00f403f86bb0e5a0e943b082951a41014600381030d1a019469a8d0d00ca082c03c856d02d20684092849500a1068626c807f0d82155c0d08bcb0742079c30990030b9a2e941e48bd683cf15b43ed41a180fe13641f381a10c26400c13641a18d82155c2b68dc10a55003600684de833b00c411f416b8a620f5a0b3c3dd05d9059612a8be882c718a426c8095047a3ae4280833d1ab2395c231846120261a842f084f0827b0a8409280ac826f01c427b900082570894006807c824f08345d788f68207167c032859c801b1b042a886b8800f003400380650ae900360068ced077a33d4006c00d0292040a006c00700ca003408183bd1a56095c093410382062f62093c065088e1462081c0071c9e001c032800d024e04ac09e81431a1a098c0814127823a2de2081c10304ae15dc42b410399a6347463889851871001e0038cfd000e0034093849702061a345c2858117ce0f842608ecf0a82310a093c103000e0cda081cd35000f01cc093800714c6040c6b985f100b6391470a843303ce38042f38dc918be35aa081c103000e1ea2081ccf5000f040c093800700b6391470a85f11ae606fc2198e011b92133410683fc800f001c081c00d024e04dc30986151a1a051c0c9857d0a1a184c30a8d0d028e064c01e865b0f0e15f40b18165054a221432e88890576178c1b2819d020632420b2c65b090609c413d82dc82c7184c32d84b30ce619ec330848312f209ec4cb4007877a00342608006826f04dc00640699b4a37846d88d9f00d104de2be8b790ba22f62093c7e5001a049c09b816316460f842f884ed09822d2c2bd85af07fd058e0068137024e1a340b18bb5181a) (ReplayFast.packedGroup 6 0x30ac26180dd1496054c0aa80c518cd039e00883fb0042019401e80e702630fdc0fb40e7820e0fec0108065077a430c034893507c2039c2bd851304d6004401e80630d1a17c41d2816309da01f43b286c104b2155c37a86b10a5204c40d4843d0da206d416a81e30b8104c626183bd199a303c3b080dd1496056c66240e78a260044073848c80d3041c1de83e1018200441fd80ed004201940b4806901f2041c38786bb0e5a08ac019801100420ef406083fb01da059c690894b052a34b42b68386819b055483f402380b6380406683f71aaa140c136868d1bd635cc078865900463eba073c3e10e92155c342872f1b5601fc0be83fe80d300f40f6822f0d3605d4073824f04be097403482a5179a2834289821900621d92060c021018200441fd80650261064e02d8e01019a0fdc6aa850304da1a343ce85f11bd635cc07884430cb2372415b8b630a3e192c09f84ad08ee1842098c05b1afa17a2060c3bd179e004408380c1126a0ef41fd80ed004200f46838a7b0a4a048c36086b90d7e1ac46b486ed0262319c03b868d074a27c461585ff1a41061e08f85fe818305240088021020e0fec076803d077a341c53d822d018230ac018894b1a5a162c26c81858702385a0b4cdf107ee0822083c01102d237c4083417b83da00f434d81ad04be09743c382a5179905d62c5854682d30fec0108065002217a4083c011007a041c11a90f882cf051c1c483f908be317c0d384cd0326106c20b87910f32423c7d38f9d01d635ac0f88023216614140ed410780220fec0108065030e24d41de90f91d321d3c6d98f85022208140838d07179e319c1f085130405041e6888c69185a2f44083815505ea25ac374402182ce0082094c68d1ae617c466e84f3010d00860d883bd0041028611b86331d720e240a38d5906a604a405082cf057a0b242d18175119e0aba050c2370c660e246ac814706a604a405081c7083606820b2cfc905be3dba05fce7d0562106c7b740218d1a008472780be81ef2cb44ae8b64817f00840b380bf02ca00442f884ed01ed05967278011007a3fb45b780f90066084403e86c10d62328467640bf8042393c0108167017d058e019817a81ef2f3c07c8c2b01f6341a05fc0111dae0f7c0b18bce810f00f407b80870bb6033415c850b02d1021e02d90a3076a39541e781648043059c6948021017e3e64008868d07f6021c0038167126a061427681cd041a257a0e6c3fb0022001c49a8c15041e338a0c2cdb5017f021c0b381d1017e07341fd8011000e24d45b78219099e24e40c28566839b00441fd8007126a2d6c2618219099d00860b38d29010e059c01081cd0452004401e8206845338b401041cd87f60044003893511f208140e64207840e08a465a82231975081e1fd8011000e257c49a4021810e059c1fd8011000e24d40e883df0be21a34276820719de2dc42618020840f0fec0088007126a081c5a78b5b043e257a0d0c389028e40ac0c980bb08320aba0c3c1a10021021e0b38d2902ce021c2f590f90a0e2f3a043c011007a021c87c82351b6608143a08187179d021e04384ed1e9203e2103c57107be3d2486d8c0e81ef3e4477f80f681f725247f080fa830f061c683416382c62dba0e8c57919d906c61de8d2a82cf15d4008416585720a6a0a2cdb50866403a05fc4ed010f17c4008c01107c20592008c087017e00440ff8164810f021c1de82b4810f021c0b384b503a1021e1e08aa5028a01d41fa83c1002202fc290845f02ce12cc3cc81b11f3237ac4dc8086836309ac290818082cf02fc008872b02cb0f0455a4145802202fc2bf852107f609ac2cc826302ca215a043c3f708be3e7460f8425125a16ca008c3bd056a00441e0816707f6019405f826b010e098c0d88ab908e6094c0a241b1810e03e405f8ab507f6019404382ed008609ac7f68207194206a437f87010de61c0c305867d1b6a124c4e441679c9e0f0417c80bf07f601940b38aa715f22c5474686bb0e5a0bb414a416787820fec05f826b00ca15e40b3825704c60bc442b88390a76090c29e88550616216c0fa859d1056196c1b787670e1a1d6416d88591f8a1a5c42581b1109d059e1fd806505f2059c05f8aad1566182454c42f99c9e0fec03280bf05fe0bb417c42ff817e0bc41fd806504d6098c22f83f50af22ad412b877f10ae05ac41c42f995722a9c57c84730e110bc61058207153d0bb605f85791631051605f826b028a07d4415416584a6059216cc0e105b10b8678e8fab08210b6606f8c0884f3051c11b863320561e4405d85f88463144473a8f348437119409a87be84070bd40aa896b0d8e3c44005800921da080a0f7c269058e03cc36f41cd89862fe205fc0bf082505160a28548834f051c7fa40bf878202fc10d40fd8352084c71180351d2d02fe1e083fb00c202fc0218771046a07bc03281cd01de069c57589c1159a344455b812104620d6c56e815501360bd47f28a7301f908c66888acd0556095457b41a78ee2010c11a81a715d208c47d58ab50c1609e456d41a7839a069c021823505561dc4077860b05b22c1a16ec2a101f109e60aa81131fca1ba42348b0683df02fc1e0868d0bd607ba107c5110ae2130c7bf84cf0e5a1cc417c86ef063d07be0f781a7008608d4155877101de083c5848af904aa2b3a107c043046a0aac3b880ef041e))) (q (q (ReplayFast.packedGroup 6 0x3fc0d84145828a0f0479981770e9e03bc0218175055636cc772820501f2080c688828501c21ff41508c42850b0fb41428adc8407081410185431a0d080e288820301c21ff415085431855080e1f6820315b50f0634680431dca093c1a780c305690a1628a8202828b00dc6cb82050e9e3b9411a854b028a03fe3a780371b2e3b9411a8e99060a35cc2f880bf076211f42748409060e16541428d9f01fd05162a58365028a0fb428a83c10406097a1e0c3a100aa03e41a7884d0569084e1f7866d076d03de099814904260c1407b854b06870fbc62e804910c20e94279840b085a0b2e165850b1ea503de07b834286af135486e40f781ee2ca20cac15b07b903de3a283d10a960f140ca83d118ba1a346b98fd109e6105c1ab8b5b13ae27645b88b6d165a095c288857312c612e436386cd0d961b6c39c86ed1dbe370c07b8b3916ea3e9c858419587a20f842a5859709aa02541f68c5d0d1a35cc20b819513c62d745c28b7f1c3e00a425c84230c3e2d9c84183c0832b13cc6f58b5b13b22db45968c4b1c3e056c4b1861f0d96120c376811103290f862a58597012a035626a83f108be1e6462e8d73082e387c32180d5094d0f4659481ed007605dc2a5868d060a35f403880190036012c06c829b00422dfc5998b6702423ada109c1490266084c1e843cd87de0f321efc68d01de091c30b87f887bb055459e4203822e080a1e8cb2906860fbc18283ed0a962a941e6c68d10c21084251817716fe2ccc25c8e41078204440908465014636e40868b6705f605ca1e4c5950fc10d0e4a78b6e84270524099821306862ca21e2c3ef1fba100c26a859686870d0c1abc3ad02ee00f46b983051dc62d745bf825702b6108c428882506da0d5a109c21316510276232809c84271a34109439789921b92109c14902660e5c1e68212872f04cc0a483c90789084e2a5803d0aea17c41828b4f165a2dc42768b6d006a06a4109861b02b61bfc1cb86f300963f8a1e4c3c90b2608dc319900b1fcd0f2602a80f9170a0c140d4821307922dfa1e6c5931fba2dba1e2c3c501f10f260ad8396878b17c42768b3301f62d9a1e0cb3316fe1b8c59f434382ee152c0438b6e805f013471380e1005e077c1a143bd82ee0d941ba8121101e213c3c58d52877313246cc85bb0dc903565a180d51f4908e611c891d087219ec33789868763403c23c8e28875712dc49b439383520e5a098c1310951099626b909f04ca21ac0d1411b8136046c2d08e8f0869004600889b486230044188438d8022324a1c3c01111010e160088bd285a700441694383802240ba1bfc0111a750dbe0088d3686cf004453f4365802234321adc01116f50d660088a8486ab0044551435380222df21a7c01118690d2e0088a86866f004451d432b802234d2190c011186d0c7e0088cf6862f00445bb430f802234ca181c01116190bfe0088c3285f3004461c42f180222b1a176c01118750b860088c1685bf004469842db80222c4216ac0111a790b3e0088cf2856b004463742af80222fda153c01118e10a960088c50852b0044636426d802231ca12fc01118c909760088c5484b3004467a424f80222c3a121c0111a5d08c60088d3884530044540420f80223472104c011184d081e0088d1883ef00445b541f1802233a20f1c0111a3d076e0088afa83a3004466a41cd802230420e3c01119a506c60088bd8826706c40998b49038e2ba41df81751935071e74c8f850e9e0c140888c4d1ee6326c5d88c070fba32a207fc65101fd06861f780751b6a010c43083a50baa179c7c8841701ae10b426481a11fa214b450584e3012a165c7cc8e1f1826190c30f81391f4a1c7c2b083450d41021e7c7868d1ae617c47fb84e1010e3372099c7710d1a06c409981c71652135c2a589e116ba2ccc4f18aa5009a037c0168e27077e1b1c3648b6f0da605e41f7886100ce100466b8e4f1bd6012462e8597074a13cc20a84431896187c19e900316ce168459f41c78362135c2a58f8d16de0c146b985f10c0a2dfa099c1b1038e2a947c68132838f06c47c684d70a96071c0f68b6f060a423403885f116fe2e248798509096e21ea0e3c1b104d6018426b854b060a42345c48fb50812164c84685f1007a247c27485ad0ca2385c1bf831a836306c40e1c011194906d602d803700ea17c409484f3037e070c6a882e1214506c63b88148835b004432640ed87da12dc07641a187ea0caa0bec4d1037505d61f7898082cf01dc232852f200505260088b788263099425341079d3235cc23c87ac80d3119403440ad83121bac05640ed88ba08c2029c0dd00a5039e5a688ca80d304e42414021845e07b415c82b7070a0d62008c01100d20082060ca1d1e5100861de8bcf00220084034c3fb00d2001c06040c587ee3554281805b1c0200f403a8db5201e110c20783191b923edc187402187f603140108065066d031600883fb00d2001c06080c509861cac1de806919d903161fd801100d2001c49a80c183960082011c22f004501a6008802107f601940b483bd004201a41fd80651a5101a606080e7045e00440f6806907f603b40108131020e0312098c9fd02f5039e00883fb0042019401e8131018b0524034c0c100220fec076802100d2039c0f6822f018a041e0118cdc818b039c0348935002207b408383bd01820fec07682a714f6) (ReplayFast.packedGroup 6 0x3ec3c38343004a13e4771871911920f3c41e81e50332031c3b68781042a308a063c1eb0372031a012c049004a0e9207dc3950b2a03ec85281bf051d009601284d70a960d0c27c84ed00923b8c84687191fb60f3c0ee883d018e07941c781eb0f020a24102811b077e04f4694402589ae13e42a58343009200940dc81bd035607943c08289074a152c2768ee3211a1c947ed81dd0cae066c0cb81090196123c2448f61024a34fa0f2ce9d03dd077626b88c8818f031c07941c58092152c0be84d10be235cc3a28e111dc607748468d7d00b2152c0f68071003206640e28ec90d363f2c134836d1886086461e84d7120506668468c2b187a311c26b90c9084612dc12d819883bb07b48468d7d00b235cc2a5817d0be213ec276871b09a23b8c00c84f71c221d140ee822f0d36401c7e582690ada38640658dd11a52352c69f84d7218d07768468049055a0714102813d04b634a46a58d3f09ae432421184b7033309f44ac413da11a144412d81251a2a343c2b781dd1b85049628881250aba15b4864406b81ee00740358e4f02c2001c09e83ed19fa0e1c512413d82c2076a035c01d1c9e04f407b801d03320cac1f6851100d6093a0cccdf1040d04f600e8e4f075a03dc00e81ad03da0cac0598e25069d02ce2888031016504ae2c784da81f7079435282750d4d00ce01980f8803b1a3400e40f581be03b611387150d821af437a86d5133a1adc07a80ec81670fb44bd4091896e0d42019c3ed01650076099801d012203e40198c1b180e0d3c565821d197e3e7c26b83bf0ada043c61540338b8600cc57489bb136e093c57f84d704ae08740958b1701f62c1c75c90df1626032c65c8ada81f7049432740918122007407c813301f6034409e40fd8c722022048c01d0122301c1a78acb1f1a0efc6154091803a03e409980fd012204f62e18ae8812304f47c684d70712051c0d1815307da06640268091077e1b1c69486bb052d06661c484d7028e068c0a98b17161608ac02a8392827b3e3408d813d02bf0efc694413d877e4234683812d8f1234b208dcb17160e1e248468b1a81fb04cc07dc5c3049d03b6019813c81a3135c2fe40a185a22bda00ec133003a03e42a580a10386323c0438257193624c46bc40a18a96001c26b8725081203440a380a081a3001c6b98027060a3b8c26b84090be200f410880d10be213b412682110a961bf467180fb1835034629d858f0f0e1db2050c695213d009e7c68006803b03b4013826b00c2152c050803d02761194135806101a2070c2f88305123e139413b85f3003a42ea068c465025a0952013c0ed01f204cc01380d1180e32546e080fa81a302fc232854b025e057c2ba820306ca081c1a78125054206641798242804f00cc0688c07192a17c40138d7281a317a405f8465025e057c10183650656081c1a787890286049415082310d721364068871111d2090c218848b11cd03b607c8133023609ac030854b01da028631982370142070c7f38593201502862ba80a081db09ac03080ed189a070c6038cab060a08ac39e8ca881db17a407e8c43069e30ac5fd83050742423461e80ed188d03f60a383890bd2032c07e84d70be235cc18282550f22068c846840909da3b8c6d283710ada24741bb8dd11a9503f615a832b040e026c1d0805501f9046e07c8133023617c46b984ed082a00cc603823f1929046e1428f8d09ae00cc2a585f11ae60c14101908d1f6a102420a8ee308fa23242c980d9033613a432882391a2a31fc6a1811b188d0a161b2854b0aea0ad41a78207074201544264255807a247c2d68e168407135c2f887250812423484f87570b6225ba0f0c22d0101041e09c8365020e188a0dac133002203da047cffd06c2023a06bc0d7085902b607080ad0c05041e15885d30bb24102056c445053d01b607080dd05e1015e0908e4080a3076c12e80c305c1010609c817701ba048444b884f20862b92014c15b05290046008854b0bd605dc01481b1034201040288ab48083152c2f58177005206c40d08f9900823a647c583051ae617c41d88ee3037e01b403880571f7602e448e8bc306ea2f22017c0c907e2086a014c1770a9600bc1e085eb034202b412b80291c4e1b3434983bf1f3229ec68380ab109234a2014cf99137a2c1c58580ab00522c5a056c5eb0301025e1788adb06060374027c4b91ac100be0bb854b0bd606d40178257009e3e14182890702da098c40e404f9f3208a41b28207015600a4195402f8d1a05dc0da85eb1f3209646768c1b19c63e14182812118b233e434c80968023013c00881770a9600bc55a81b1034201461df8bce805f05dc2a580f903623a64043868d060a35cc0a78bcf05562e6c7718be107622f2425c80508023013c0bb854b015a041c00881a101f2060401780431fda2c2c6ab81e10d8d00460fa854b0022098c1c3882a820f02b40bb854b020e068407c818106262c2c1718d2883032bfc1df8cec820f07d42a580110b32223c41a40ad8302041c02181811fda0d9407c854b04b2095c1ba868d05460d3c06e803502420a8405682b50272098c47140ad82aa026c056417582aa097a027ce63009d051606e82a1114d013e0a28043046a03e4101817703621d3c0ba80ef05563b9412a82850742013c5e48ba9109a2e6a142cbc7172e0acc5d14255955e095455442038a96)) (q (ReplayFast.packedGroup 6 0x462d8c1d02362c0c056c155013202b203cc07d00f20fc40008011022a055404c833915f208ac04184c507922c7204cc3c30f1e311203ec001097200cc2248bfc80f3000466c8c3f18f22c54115811f02aa180c22280828023000463e400d8046003400883f300c201dc2f88d731aea01e42798a6500d501e62f88d730baa35d41f9806100ee11941eb84170a3a2cdc2c282608023258403e8022801b2584011800d00fa008c008807901ba02642c68afe81330fcc31d86bf0dda1af436a811f006201241d28401082a12cc057818b013206da03cc06100920fcc03b89a308ca0f5c28e806b07490046011804901c201e408f863b0d7a1afc36a86ed074a1054062809903920c1400841c987e6163420084b3031606de0a984791b7101e60308c1b005601242c6807900ee0fcc23283d70a3a0fcc1d28fd1142201aa0cdcb1518ba3f44276856d1ba101f6000812900660c146a0400d92c201f40068033159600ac03cca211e35003601180ef00f235d40cd8ac115de0374006419b83ea03843fb88df0992127c40184c51a01064e06e823d158101f64b0802300f2000403683df000201b4077807d027604a408f87f282530004622407d8002148c138807d0972056c041407d800209c403c807d003a1654264824b117613146a640839bce01fa03ec0010a4609c403f86b90d7e35b43768fd1003a3c6c2ff8ace803b30fc00e8cd880db0b6406e8ace8077000467f4023865601f4346806d00c200040cd8023063e0b8412e81cb006235bc0f840238076008c09480dd0062047c31d86bf0dda17fc0db863b0d7e1bb435e86d50d82155c018825f1a423aa406682190a26117c20a84b3010504a6157820905a62392011c1ed025207b466e80230325066e03e868d00da01841a7811f0c761afc37685ff000a00ec03b8229051a090a052c05b07ee0ed46b9840b1de101f6036803d0d1a0c4403e85e9014a066c0dbcd6f0569066e08f863b0d7e1bb42ff86bd0daa1b042ab80dd01f2097c690822b02aa0c9c066845f0f1e105425983c7010502961048d6f055d01f6346831100da018403b85e9000a066c10c807d0d721af46b686d508ca04ec10383a100aa3bd40a98db90132029435681b701ba047c05784151ede3fbc2408ecb0b9e18b42d68f9d09b906de0d481cc833717a4002807706220d941c181e10d7235b410380551d4e2874794824280e30a9c6b7820e80db1a34038806100da03bc3b9800106de058602481ad18ba0e9411483f709e601aa038c68d0656093c012c06d01de013407c82970d7235b46b4834f023e06dc3f982b5027603d41b2400d84561882002c36f00030004002813300f2066a002c025000a01c4000868d026601e400685f109da05842488caa82c300940028001191d00365718a9d134e26a4575800d1579046e08a811f17e103de38b833b0179023e41f808f1071004667c85ff1835000634680110001024e3dc80f8800303dc0b080010126001408d83f1016e07242f8845f07ae06e62968fd0823703dc2a580930002046c6b98745037610540dc831302c630ac08f81751a4106e608d8d73082a001460d8031023e33e40bac0dd12cd046e00081c903ba258c36386bb1d1a079a000c00102c203da000c005016e298c04980250a96046c1f8800108be0f5c50e80871fa203542cb411b81ee024c002854b000206ec60d803101ba047c08d80551d6e33e2000c0f7000a01c40008b0081270014012854b0372095c049857501ee0d3c01880dd023e098c3fd880f077a04ec0ba86c70d76082c04040938a9603bc036809283cb433c13382c7056e03c20eec071162505d66ab8175133100a60aa8028839300140388afe838b0fc46c441b980e200142a581db0aea1f5a049c2630ff500ce08f863b02b607f435f4005806601c400281b51c9e000458b4071806606d42a5802b11de0efc727832b1a520c141a1404b884a07ea00ec0ed1a1d00160198005012607b40da801d0e8a35f4038804b01b20c143468d3f0372310a049c1ed036a00942a58229025213ac12d8207065635e4477821922161b1a002c1b500030fb412d88ef043200140008092830f1bb40c34033806606d20dec6bf0dda03320dcc11f1d6d06ae0188d6e83330fbc37b83a3074e3c542388015064902861b283831ed5008610880a0803b06d403c801d1c9e0082045c1c909f2397c11985c52046443c23b82bd059217842f18a470732022a059c3bf193500860da8021005600944778caa80431a340da8079003a393c0da8199004a008457580b3157900860da8079003a0124012854b03da01c400c8d7d00360a6c17380211d3a0a3c2b68595180e009428a8c9519561c1c657419b9c9e00720ccc0250385065e003824e830315b46028002804b00940bb8079026500960bb802482bf0fc41dc40c5805a3c4a046c08d0189000e1358002824f09ac093413d880e0192092cd7700c903ee3ea807701962c8403a8113167a056c58f406b88361962012c01d01ee01ac01280fa82370fb44768cee81f71344727854b068603ec08d818081f7152c1a185f11ae61c6c27d8ee3068a03ea08dc54b0686317427684910213057c58b40fb89ae03ec228843910f1009603580f7004a007207dc87710fd031e7ed8d9f095d00960248655038a134462e8049074a01242a584fb09ae) (ReplayFast.packedGroup 6 0xde48387f4806703743b983f308ca0f5c135820d04a61fe43fd82490ab204ec40287e10fe615f408f8b8880533f742aa8212804b009400480ef01ba0034135877300520fe479480431c5236cc772814f06ca094c1ba87fb0ffe157c2b087d31f6500a6012800901de03742a78028804b0cac00480ef01ba1dcc127814906ce05840124029805205b43fa40198ab21eaa004c03307e625fc01983f301ba0034135800908be13243cc85f11ae6106c20b85dd1fa217b404a89f1006e024a004c033001203740068019011a025c5c281ab18f5025e06e8b711a4631a408f804e811b35cc2f883f301ba01dc23283d7143a023402a80971d6e047c5c240979702047c73340199ae610542f88f3f0bd200646e4835d02da09ec3ca40338656002600483f312fe00242ee83f301ba0034135803308be13247e88799012a00dc2f88d73007a1e1c20b89f1012701443258e1f048e185c3e384510f950146264845f085e3e9201bcfd1099217747c780510ab63ca471c8fa511721c7c3cd85f50d1500ce06e80090066003401b816d0126241c77a86c70d761b6c26f8b3f1dbe2dfa049c5dd1ae617c41f9803d0f0e3b8c276826b012e056c0498085011a09ba04bcb6d1a4e047c2be8dd081273b8c01e84b902b602140468a1d123e091c1be85b905262412046c417082a13cc04b85ab0b6a01aa042c7b1087e1ed201bcd73082e10542f885dd07e6037403b846507ae147c50e809700aa015c106803680af17ec5bf403782b63a9c4ef86cb17121bb483b403387e600347c78f3f00b61bdc28185690be235cc01e85e9082a3724035806f0032377c3ca81bf032a08943cb4009801a09ac0048033010a01d418c8f2907f2117c01b8db5074a015c50e841709620d9c70f4033801a002404280dd040e01541218eb702420d947cc8092801300cc01e81cb074a10543b0800903ee0d4c106808c80130374018811f09be089436086b90d7a1ac46b686d5015e003c0048d708067037401e81cb074a3b8c01980a30bf60c5a051c15b0846209430e8800806707dc0198d20812f025c018811f02ea29d453b8e1e812f275c4ec8e1e811b094c6de405780ea3ca428e8319223a025c02b89f102060982042c0750119015e26587611e4101467c78555021d012e61681ff165900661f9807708ca0f5c1358f8f003217742aa813b021e049c124894d073611e449540199e7e028c2518edb04750036006803b001a0064042804b0e9e02dc794851d06320fe422f8a630a9e12c4028806b099224cc75f80c1039e173c3aa85890ac21c7c1a2905a80971a340068019010a015c3d7816d01de064c02580cd02b6022426a8957073622aa066cafd18ae030c60c40898972056c4584057801a021400c804b07e6033409c80b714c6338c04482451bd603fc50389b100ae298207fc46507ae1474035849d166d033605b83f308ca0f5c28e8f99201e38d46da404b80960b3a042c0190a4e0212060c14f1f323b2c2424097926604e4790904109963b2c7cb81ce810b006400680b7011a1f5a00cc085001b00640068097060a030400082db06fe0134021823506ca03341a3853f054e0f6415d40cd808608d400082db01c203bc17c80c3054e04e47238107038d030600080370bd61d3c7998f851b2e0814182837f038e0be41b282a705ea06a406e809b2211025e00680190002025c2f5874f1e6603bc2a7816d00020aac71481110182390408a815518f103060008b1515f22c24567815b0289025e2f58f331f0a03fc1bf82df038e0d9416682a6801b0064006807880fb05341c5862d20ca120c3518fc508c6191c1a640198d1a01f46ba80971e660d9401b8d971f0a3a642f58075102a02fc060816d0052046c06e80cd0252403c2c5847908fa3eec1c086a705020e4400c829a825300a40b684dd0252062c26282dd121904a614a82a509720a84486411b8642073415782cd05fd033679983650252229c0cd893309d2126c183842b1152046c066830d0d1e22aa0cdc58b08f211f41c0839f023503062f580750181062e17681e303a20e84354411b914e22d418a88a8812f35d403e8043046a0d9408d854f070a062c720809683170c0c17f80c3052904a626e88b109721314187411b80c2117c1fc854f096227ca08ac0e10fe9033645988ad086e22ba03ecd7500f9026651a83f300ee11941eb851d0dee01ac7f783a507463e9c024849a811b02344e5404b8096076a042c00d16b901f6006814880f300045c3404b808602147204023823e05d2008cf3f00960a42006c00d19fa00340118d7500023522006c02300220fcc006806100f217c46b98d75016e01f4346809909e601ac50386f70356296a04cc023001a004403c807d02aa04546ba80b71ae60fcc2ee8d01098a287479483d702da11c423a88d480fb35d405b8d7300c2287c3468bf1006627c462b4079804600441f9800d0d1a026403e8079158200cc1828afc80f3265403c407d80460034008868d013216341f9807d080212cc56580dd037a18ea04ccc590b1a026455d80331fa22b6204cc099023e2fea04cc58d1c823f4463a407d8e8e01e608a80e1005642ac0664011801a1a3401180111ae61054000812901ba00c431d80330d7a1b54754830518f1004601180010d1a01b403e811b00f2004408a815501320ce40cd8ace8237)))) (q (q (ReplayFast.packedGroup 6 0x3c00080090006009401c8045041601dc0e284c908d60fc4291808318922a5468880dd00620dd404086bf0dda06240a98fa50952181c2f88d7309c6110a041c001001e00240068003004a00e40228523041601dc0e2850f00fe1b042ab85f109da38c47e8404587e201dc0e2821b13ce2cd406e8045098a2e3404380d5143901165c58b690446132413588fa80730094007805f0072027c09a87d108f6027405e863501a639fc022806e80bf000c0078009001a000402f84b9187e343c5c18121010e399c692405f801e002400680010106082c291805f00fe037435f8c25187e1bb40804083801e000c004800d00022cd45b48b830242119c0438b72804b003c001802501c6119409a8ec508f6321c194839680bf0004291808300fe056c35f8c3f1a1e1bb44ae40258006003c006805f060a12e413582a9004a343a02fc003060a003c0018009001a000430e805102b630fc6878b831a8a0dd481e8de502850146135882709aa253431f403f900210fc4034017853a2b92007c68d0006003c0a78009001a09ac00b83f108be13241cb8d990c5a04c420581a1007d005e00b800f029e3a640778001001201b4014c16d00ae1fd200bc003001e053c74c80ef000200240368f99001a0d5c014837b098a005c26480a5118d005e0018357001e053c006826b00a20a741b190391b720cbc00b8f6480a300340008009001e3e64001814f1d3201b41ab802906f603bc028402999c200a458e405184d6098c12988c2807f117c26483f10262014473b8b42801f1a340048001188a028c01f83730006002400080dd001e32043a983051a89003e00080090146010406e803f06e6000c006805f011e137c36086bd0d7e1ac436a86ed03123aec0aa800e814700fc0018009001a09ac000846502760d5c14e82e915ca029405180dd188902961ab813b08ca28d403b83f1099207141cb8d990f3204c4318833308161c1408684e30239028e14e813b08ca0c2c32b8363021636e417d832f06660cb41ce82e50612185c45e88a3117e23042df81590bed00fe0048001007e311400183050145003e01882250002320c3168ebf082a02bc0078eea8147000400480dd001a05b402b80a2809f000402080dd1682013c5c140a384d61fd40f2809784a62072047c001008203745a0815503121ba437386db1ada299c6e6405f8082015c0c486e90dce1aec26f8b410f9e2e0a02bc15502b631e2020c11f02262d0201fc003001200340008c4501ba00fc1bd8357171a047c09d826b0fe643640f280f1101e0bac120403f8012003406e826b0ffe07943bc400380060024006826b0002017c1b2839b0f16023c020803f02963c7404b82a70ac2015c16f845f09963c0c24086870fa612ac1fa8b42812f119404f8c8701ed0106047800100120dfc006805f06ca000c1b982f9016e0a9c00082f904d6098c020408f80020024006805f00060dcc135837f06ca088c1248253011d017e0018373000200241bf800d0146053c04b82a702aa017c78e83411c9606046028f0305a9017e00082a702aa3e640e3837f05f2037408981890dd2364402f4097800200241bf800d01463e640e3821f012e0b5428982531c761f9c7ff40a3800200241bf800d06b6089405282f9016a028c15340b580060dcc000800906fe003404b87d105aa054c6028e4a814b0004004800306e6003406e863b023e1afc3768ebb03120b540aa8097054d000e0008009001a000c1b2837504d602942cd82d5180a21ba052c0a5001a000c1b28375000200241bf80b5054e055408b805705be132c05b82f90296234437281e911d502de08b815506ea03740c484690dd102d6052874f014a04e40008009001a000c1b2837504d60be406e812111360794020c25300810296006800306ca00961ba802480070024006826b0002000c2cd82d506f630141318562800718b400180a5029e3c0a052c0090002025c153837f001a0d6c11280a39e721b0435c86b106d63baa001c65b0005025e316865b02763c0c001c009001a09ac2cc80028127093419f402584d60092046c26b024e1b12044c06304d62084684811480af055418e4029809a00a201bc1bf0f2e115c3e5402983be1acc49340098d1a0022012c249024e20fa004c02500520024019c3f30119002601280290012149c077854f02da010c03a83f300660b04807803701c20efc5068c290526022201bcee313462b2456282930972056c21189108067010c03a83f30dee0e942ee8033098a2b2c1f980e11426241c14988b08067310450c8ad10972056c14980e1116100a601283050012310c0128009001a00cc01b80ef07e61bdc7ee802908060254025816d17f605543bb87f505261134411404b80ee2592019c025001200340198037806e17ec599403798520fac02540338bba35cc20b85f10baa00f41f9826b0bd21bdc79f805b0f3a15a42168dc900de029414e81c1037e129405a8127129a1f12012c009069d006602b8d208013009400480ef01ba00343b98019001200cc07780dd006e11940b6827b0fe900de00480ef01ba1dcc01283f307ae00cc004802500520422019c02507e600240778033006e023622f84c90f3227cc04a8fd0806f153c0b680dd006d00ce012800901de03740068773006600667e880191e5100ce004800d004a03bc06e803302da) (q (ReplayFast.packedGroup 6 0x39141da85f10936353a001c011001e0074001803314720cdc4f9401d8d1a000c00e806301de00c400780b307e61bdc51f8022803b003c001801c80470fcc02180751b6a0e942ee8d9f082e01ac14988c909ca035a00ec1c30a4e2ba2007c00f0023000c0008cac801f0044092800f0052000c6478ca90bbe32aa007c00f00230c14018400f8052003c001801d005600c41f9858d0046145c0458299001a32a407c8665192a313411380108047000c0078029003a008c626868d19521ad46034023800609ac030800f0052007401880b307e6003428e896100ee026437b8c07192a01ac07a83a5009203e200ec00315d1004649e8e60801f000c014800f00620fcc2f88d730d1a35d427685d50bba105c7ed802308be13242588fd1027a15b404a8f9d006e00e43258011003900e60bf87ee806f32c413f8c0a804717746b98fdb082e1a341f9816d0046145c3a2813d008a11c423c8ee307ae013c07d8084804705b42ee8d731fb635d43468003189a008c77180371952000c62686530846244c2288351180d00de6448c991802082c39e40238bba35d43468d730be2000c626803d0bd2016c79f84211b920d74011806f041600da007c029000601dc232800f00620fcc6b98d75007213247e88799012a27c201cc00d0a3a01dc01f806b146e290c2ef8a3c8063000c0e1402980062d22006c0770019008e0018bff1a020244646401d9956326c2fd8c8e8013087413940038d1a00740048023006200e403a80030086398c0d0802905820142014c01d001200c4014403980020be415380c305b500c601180031dae01d40208111001200740a7803b00623e2c131803907e2117c0b58fd080730074004800102da015c04b403180020d2c17c82a706ca03740aa809b06ea062437486d321ea02ac0e3402380820444004801d004600c4182801d0012008c014c00100da03bc014403180020d6c17c82a7015a0b6a011c003003a002401887451ae6021c20a8305000200e40118c79187e06ac6924031803a0024000835b05f215d40188070808338a4020405187e2117c26484b107760f5a020c01d0012000402880411bd9014602980550006002400e80010be21d146b980870a12019401c805100bd01961cb85391fa1017e20a8009003a00040b6805700723b8c46b802311a60ebc692405580120074000835b05f2014406e803100e215d47564053801200040368eac80a301046f4404f8f4a10fc3d340459ae635d43578f3e803b153c00e402f877e34aa012c001163100760018379003a0c140008025001201b4077800306b60b6c17c811f0fe604ec1b280f51c9e071a00ec961001200940228001000603bc036801d005d00fe16182bf02e61bc2017c04b00aa00bc727804f0c6604ec7fd83571fb6041401f404f8002148c75b8b15187e336407a8d0e80970004695401d80060024012802f1c9e012c28d83ef0dee000403680ef008a21842b48f15074a3fec1d18013003a113c7698535076e056c21388a30c7a139a022c02f00022a9c5c183eb077e0f345b9402f80020d6c16d82df1c82047c34682f8804b000c03b8025008a00bc2f881b90389011674d80e8805f00240008003004a0d2c1ac8919041e00bc17c811f008a013c02881c709d6399c18f405186ca00c408f80dd0142089c15086c10d7a1bd436a80530c0202c2027d0df0c6604ec7fd84cb1fb6128440b82d4808b0d641a58465007a01dc1eb8f15074900be03b835b13d2279c6b98f150389009600180090002009400287451ae606ec34684151a82008e000815b00463bd462281870d95008e0008c2f02c6008a012c00900f1003e28b806500ee0fcc006c46507ad00260928003804a003c001804507e214fc006826b0006003c01280450012013c017805f06ea000403680ef1fa21ffc028859680bf0fc40008b0918c6030c29f8c24808b00943a78009005e000402b816d009e01b4100402f809e000c0128075001e00240068001027201141cb815f005e01b4077805f06ea01a444d8121188901a63488fd080bf00046894045809e00940078003001200341358001019201b4077805f06ea01a40908c3f008a2b3a034c13911360e6c3c58cfb09aa08ec034889f113a3f3c21d88a080bf00040278009004a003c001800d04d62c241df81a11a15013e0018305009d01462b086891f49013e00680090006003c0128f851d3204440a58f73009e0dd4135800102da015c4108051055212e43fa80dd187d013e0008c63184a342c04d89470b510096027800d0012000c007802500be048c105807f0d7e1bb4182800d06ea013c0408025001e0024000816d00ae063404484b9162902060018305009e00340048003001e009402f812306ea082c000807f0d7e1bb404084b91a810206091818d0322054c3e8806c80bf00045848d111c061ae46b68f1b0b51013e0048078808b038425c815b1e363ac40c740258d1a0114012800f00060024006826b000205446cc8415009e148c02f83750102020c6248c8101ba055444885611135020e00680090006003c0128045009e082c000852302a20e5c309807f0d82155c2f884ed20f23f42040c15104d60aa4046405f984a318c68880dd09be00c435e86d51d51013e0008b69166a0dd404740458d1a017a01cc001009e2cd2012c00300720fc4007821b001a) (ReplayFast.packedGroup 6 0x1a4037403b807201cc0028041004200ec864856d0be213b43b88045006a144402b806f808628bc01f40578042135c392908d1f1a35cc771814704ca01ba020c0211f1a003a01dc0730ee201140108f8d09ae00d401c806700ae01e403a80410076051c1c481a31ece0c6a03ac3950b2a01d203cc021211a1dc402280211f1a135c020814707121e4484782ee80eb396435282c7056e0dc407981a480e703440104023823e00e40028011006612fc01186390f12014401f813b21061fac479406180c201c6031803680c3164c135803500720fbc030868d021e1bdc1e48199042613d42778da11fee142c4308c4b05960ae41628e53074a00541eb85330a6a4314145839902760064021803300a2008c008406f8022431c019404b8b2a001a020c041025a012a033c3bf006d00d61828020805b0d7c198813e8017077c06d802d043a047c20286c10d7a1bd40bc86d500ce00d400584151fae06ca014c157005101b626b82f680d3135c2cb87250679019603a8044806b00d40ef80db1dee2f02031c3bf001d0006000816e80bf00040f9405b80022caa02cc0011759015e0008bd080ab00045cf405380022e4a028c0011751013600089fc809700045cb404780022eca022c0011651010e0008b9a808300045e3403f80022f2201ec00117c900ee0008bd4807300045f4403780022ad2019c00117d500c600089fa805f088425c8322805700f41d485c903ae01ba014cce71dbd008e31c83e9097e1262010c0010361007625c80188013001c2b68009081100660008bb0802300045f0400f80022f3a004c0010aee13545f5400780022f0a002c00117cd000e4cd800680031a34000800f001200bc0078001188a00141f780030022135c000800f1e5e059c727801d00320024015804d01be032c67f80f919ae087417e8926803b006400480050022003c0018001003a164c7ee84d704f20efc61780211995007600280110b26000c27c82330e7e3cba004c02300120072012c58f0c3100260028003002204ac7da84d1001e05f46b98ee30be21d1400c800109ae1c9420488c90a7614e406c9003213e04440a3802519fe03e46a0800918f900960018005001e05f40088745003200040e985831075008e00280110b26432400140198002000c0078771170d00460088018804303d46854019800a00640078001003a00bc7c68002803b003c0124019801e00043468c45001e00046a48003000a1a34007817d09a235cc77180010032007401080bf049a008c000800f0be213b46b9841501f20674689402396e62e0c5ab8b6901ce01ca010c00309ae003c0be84d11ae63b8c2f885d500021c6c284834500423504211887b08a221e2010c00f00950076001800509ae102438c800f042e165a00cc0050006135c007817d09a235cc77185f1000242347da88c901ca00645c3801d040613a4138812f08fa02e432882391a8e1cf4641401d8006003c0be84d11ae63b8c26b908d1f6a232407584090ada1c641e5868d0be213b40f68d7d09ee016413f812f05ad00660be84d11ae63b8c26b908d1f6a232420480950ada1c641e585f109da0e240a381a3213e184c00c82550176434c1b48349040a14ac3a4868511e22e1a00cc7190796051c84f862509ae102404a8d73082e17c46be8e1f0d3601641648d92800b0014007c125001e00463b88002801f003c00884d1000500461958149003200ac001800f07f2117c266879900221fb402682b5069e046404d8f3b0d721af46b68d690daa1aac0628153082a069c23f83a30b9e1d5200cc003003a0084003801906aa17ec5854021803a06b4001800f07f2117c266879904d6018462f90fc803b000c0cb8169049d003e010800f0655006600381da801f003c00e8023003233e2011c02307d607fc00e800f00421f5a00ec00f004600a41fb800319f2090c37b8031009a00ac70186bd151205e436a84d70d1a004461e8c7501be032c04d8067015e112c46f8445003900c60138b12805300a41f5800f004607fc001803107ee1bdc26b868d00222642018c003004e2bfa014c3eb001e008c0ff8258804700840a44011898e0042010c99b000500762ee83f30092317406384f3074a1f8c035400f9aea0074007802300560084031826b00c206b411483f700060044001812f08ca01dc03183f71bba0a4c28e90c502c23b2c1d14021819601ec35c82430f9e0ad2007c021049e003c011c68d069d003e001800f04d60184011824300520d94114817b006612dc0e8803104d900ce001826b00c200a41b2817b0066108c1a882b4806703e412f803184561cf2014c22d0e7a0ad2011c023000604bc7fc8229000600f413580611c2d008e014822908ca01dc2a68003025e02a401e878704d6018401183a5026e11dc0b282870ea20a0c0cf821901b2029a014c229000604bc232800f007a09ac03085f1026e385c0ea8751066a042a011c00303da04da010c00304d601841ca858b09b2424c014802306060bc41288c21083a011c25d81411b8a27d456d807d0b9e13f427084e5004223d44a0815d06ca0f6c067824b071a23fa014c00309b2162c1ca909304d60184011830300522b6c10c873c8053136400883f70359008e00184d90b160e54849826b00c200f40c2401d9aea0522008c0771e460036006851d00d5003e1fb805b1be2))) (q (q (ReplayFast.packedGroup 4 0x15a4281806a800f008400280350bba15ac1f983a3074a126c0098015076a0edc6a7842d0a060b1c7658301000e002414e81d90065002601087830009001e022802109ae3f1c838801f0125001601c81b5003a008401a8009037600dc00280231c9e018407c80430016001a011c021006a00e4004801d037600dc070800501de008c1f783c900420fbc3b980110066159407e4023878a008200ec00500310026038800f006a35cc7718043007206d401c83e5000a00d40088423003a001400c80211ae600d400484790812047c01080110dc6014409d803f005e001c02585930045002608f8810800b00e40048005001e008401a834301f100260bb8133000a00ec01084d7035e003c01383ef006e100400483a3074a004c02183b701be1384076896f20e200fa004c02109ae00ec002800f07de10042b68027006e06bc01a8009004a060c0294025800e009c01b81770266037c013803703be06bc076802109ae0fbc20081f510c2165c01f8dc906ae051c0658892801300841f7803b004e00dc01a8025000e010c00881f510c200cc66b81f91b92037c31c88b6800b00d40088067084600e40bb8133075a00ec01084d7006a35cc2f890c91dc61c94004800502561d1429d806d0066017c1d54009804217c4276803b0072002486485210a22) (ReplayFast.packedGroup 3 0x6425c86e300a200346b98070800f018c000c005024a001c0008064800f001c0108c5d09e601241d2800507e61bdc018806a800300840038049074a105c62e84f3006a00142ee856b07e61bdc00d83b5076e15a46a78e5308860b1c0008021006a135c03b801900a2010c00881130051002603b8035008e015401e805900b600a2000c077082e001401085dd07e600d4200858d0ab6002423e8fa717222ebc00087a080130f541e9807700420fcc2418611005a0e7c25287ef028e011a003c021006a00141f98009201e001a004c00b076e0024281801511c1002e009805d074e394c71a85030765002637b83b5076e)) (q (ReplayFast.packedGroup 1 0x2c00d85f1005635d4001806500ee032c027847d08f22324004801702e1002e0008021000a0fcc01a80430e32003c008842307c60134018802107e6) (ReplayFast.packedGroup 0 0x3468043000a008400380370bba000401a8d731dc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24490 : (runProg 6 (evenMask 217) (s24490,get4 s24490 0) p24490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h52 h71 h72 h85 h98 h102 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s24490 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4743 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z6166 u71 71),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z2058 u100 100) u102 102),Z7193,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4887 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1238,(R (R Z6616 u52 52) u116 116),Z1238,Z1238⟩,⟨(R u110 (R Z2377 u102 102) 110),Z7395,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,Z3283⟩,⟨⟨(R Z642 u5 5),Z5211,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1494 u85 85),Z6826,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2618 u52 52),(R (R Z7684 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3524⟩,⟨⟨Z784,Z5751,Z784,Z784⟩,⟨Z1641,Z7028,Z1641,Z1641⟩,Z2879,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4773 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1109,Z6250,Z1109,Z1109⟩,⟨Z2170,Z7239,Z2170,Z2170⟩,(R u110 Z3192 110)⟩,⟨⟨(R u65 Z441 65),Z4918,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1324,Z6719,Z1324,Z1324⟩,⟨Z2416,Z7460,Z2416,Z2416⟩,Z3313⟩,⟨⟨Z683,Z5430,Z683,Z683⟩,⟨Z1516,(R Z6886 u71 71),Z1516,Z1516⟩,⟨Z2753,(R (R Z7787 u52 52) u116 116),Z2753,Z2753⟩,Z3642⟩,⟨⟨Z826,Z5962,Z826,Z826⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7056 u71 71),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2915 57),Z4130⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4805 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,Z6338,Z1141,Z1141⟩,⟨(R u44 (R u36 Z2232 36) 44),Z7286,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,Z3239⟩,⟨⟨Z508,Z4965,Z508,Z508⟩,⟨(R u91 Z1384 91),Z6752,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2452 44),Z7520,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3378⟩,⟨⟨(R u110 Z710 110),Z5506,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1541,Z6930,Z1541,Z1541⟩,⟨(R Z2800 u102 102),(R (R Z7844 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3810⟩,⟨⟨Z924,Z6020,Z924,Z924⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z7113 u71 71),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u57 Z2948 57),Z4314⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z4827 u8 8) u72 72),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R (R Z1195 u71 71) u85 85),Z6476,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R (R Z7349 u52 52) u116 116),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3267⟩,⟨⟨(R u44 Z583 44),Z5100,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1423 91),Z6778,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2516 121),Z7566,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3447⟩,⟨⟨Z753,Z5584,Z753,Z753⟩,⟨(R u91 Z1584 91),Z6980,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2853,Z3873⟩,⟨⟨(R Z1013 u52 52),(R (R Z6086 u52 52) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1962 37),(R (R (R Z7163 u52 52) u71 71) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 (R u91 Z3029 91) 121),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4750 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1097 21),Z6190,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),Z7200,(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4900 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1248 u72 72),(R (R Z6674 u52 52) u116 116),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2382,Z7425,Z2382,Z2382⟩,Z3299⟩,⟨⟨Z666,Z5235,Z666,Z666⟩,⟨(R Z1499 u85 85),Z6837,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2641 u116 116),Z7702,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3551⟩,⟨⟨(R Z798 u8 8),Z5847,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1646,(R (R Z7033 u52 52) u116 116),Z1646,Z1646⟩,Z2893,(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,(R (R Z4784 u8 8) u72 72),Z35,Z35⟩,⟨Z1113,Z6274,Z1113,Z1113⟩,⟨Z2214,Z7260,Z2214,Z2214⟩,(R u110 Z3198 110)⟩,⟨⟨Z459,Z4925,Z459,Z459⟩,⟨Z1354,(R Z6731 u71 71),Z1354,Z1354⟩,⟨Z2430,(R (R Z7479 u52 52) u116 116),Z2430,Z2430⟩,Z3317⟩,⟨⟨Z698,Z5450,Z698,Z698⟩,⟨Z1522,(R (R (R Z6897 u52 52) u71 71) u116 116),Z1522,Z1522⟩,⟨(R Z2778 u38 38),(R (R Z7791 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3668⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5971,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R (R Z7064 u52 52) u71 71) u116 116),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u121 Z2934 121),Z4186⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4811 u8 8) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1145 u85 85),Z6354,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2236 44),Z7290,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3247⟩,⟨⟨(R u91 Z544 91),Z5029,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z6759,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2463 110),Z7536,(R u110 Z2463 110),(R u110 Z2463 110)⟩,Z3385⟩,⟨⟨Z714,Z5510,Z714,Z714⟩,⟨Z1547,(R (R Z6942 u52 52) u116 116),Z1547,Z1547⟩,⟨(R Z2805 u102 102),(R (R Z7849 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3817⟩,⟨⟨Z932,Z6034,Z932,Z932⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R Z7124 u52 52) u71 71) u116 116),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2974 121),Z4354⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4845 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1200 u71 71) u85 85),Z6498,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z2316 101),Z7367,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3271⟩,⟨⟨Z605,Z5120,Z605,Z605⟩,⟨(R u91 Z1427 91),(R (R Z6789 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2529 121),Z7652,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3470⟩,⟨⟨Z763,Z5625,Z763,Z763⟩,⟨(R u91 Z1591 91),Z6990,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2857,Z3880⟩,⟨⟨Z1021,Z6096,Z1021,Z1021⟩,⟨(R u37 Z1972 37),(R (R (R Z7168 u52 52) u71 71) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3052,Z4710⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4760 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1101 21),Z6216,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2106 121),Z7207,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3155⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4904,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1253 u72 72),(R (R Z6694 u52 52) u116 116),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2392,Z7433,Z2392,Z2392⟩,Z3305⟩,⟨⟨Z671,Z5285,Z671,Z671⟩,⟨Z1505,Z6861,Z1505,Z1505⟩,⟨(R u37 Z2703 37),(R (R Z7727 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3575⟩,⟨⟨(R Z803 u8 8),Z5851,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1650,(R Z7038 u71 71),Z1650,Z1650⟩,Z2900,(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4788 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1133,Z6286,Z1133,Z1133⟩,⟨(R Z2221 u108 108),Z7264,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u110 Z3203 110)⟩,⟨⟨Z482,Z4930,Z482,Z482⟩,⟨Z1358,(R Z6740 u71 71),Z1358,Z1358⟩,⟨Z2434,Z7487,Z2434,Z2434⟩,Z3326⟩,⟨⟨Z702,Z5463,Z702,Z702⟩,⟨Z1529,Z6912,Z1529,Z1529⟩,⟨Z2783,Z7810,Z2783,Z2783⟩,Z3696⟩,⟨⟨Z898,Z5984,Z898,Z898⟩,⟨Z1791,(R (R (R Z7078 u52 52) u71 71) u116 116),Z1791,Z1791⟩,(R u121 Z2939 121),Z4222⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4818 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1150 21),Z6370,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z7312,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3258⟩,⟨⟨(R u91 Z554 91),Z5062,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z6763,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2470,(R (R Z7542 u52 52) u116 116),Z2470,Z2470⟩,Z3412⟩,⟨⟨Z718,Z5529,Z718,Z718⟩,⟨Z1551,Z6951,Z1551,Z1551⟩,Z2829,Z3824⟩,⟨⟨(R u27 Z945 27),Z6056,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),(R Z7142 u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2978 121),Z4486⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4856 u8 8) u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1206,Z6571,Z1206,Z1206⟩,⟨(R u110 Z2356 110),Z7375,(R u110 Z2356 110),(R u110 Z2356 110)⟩,Z3275⟩,⟨⟨(R Z614 u108 108),Z5175,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1446,Z6795,Z1446,Z1446⟩,⟨Z2574,Z7658,Z2574,Z2574⟩,Z3488⟩,⟨⟨(R Z774 u71 71),Z5734,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1598 91),Z7006,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2862,Z3888⟩,⟨⟨Z1032,(R Z6114 u71 71),Z1032,Z1032⟩,⟨(R u101 Z1986 101),Z7176,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R Z3101 u108 108),Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4767 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1105 21),Z6230,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u110 Z2150 110),Z7233,(R u110 Z2150 110),(R u110 Z2150 110)⟩,(R Z3181 u46 46)⟩,⟨⟨Z406,Z4908,Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6713 u71 71),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2406,Z7456,Z2406,Z2406⟩,Z3309⟩,⟨⟨Z676,Z5337,Z676,Z676⟩,⟨Z1512,(R (R Z6879 u52 52) u116 116),Z1512,Z1512⟩,⟨(R u101 Z2732 101),(R (R Z7772 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3599⟩,⟨⟨Z810,Z5871,Z810,Z810⟩,⟨Z1655,(R Z7045 u71 71),Z1655,Z1655⟩,(R Z2908 u116 116),Z4078⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4799 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1137,Z6318,Z1137,Z1137⟩,⟨(R u44 (R u36 Z2228 36) 44),Z7270,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z3219⟩,⟨⟨Z498,Z4957,Z498,Z498⟩,⟨(R u91 Z1380 91),(R Z6746 u71 71),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2442 44),Z7509,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3372⟩,⟨⟨(R u110 Z706 110),Z5487,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1535,Z6923,Z1535,Z1535⟩,⟨Z2790,(R (R Z7814 u52 52) u116 116),Z2790,Z2790⟩,Z3756⟩,⟨⟨Z913,(R (R Z6014 u52 52) u116 116),Z913,Z913⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7087 u71 71),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u121 Z2943 121),Z4250⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4823 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1160 21),Z6458,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2246 44),(R (R Z7339 u52 52) u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3263⟩,⟨⟨Z565,Z5072,Z565,Z565⟩,⟨(R u27 Z1399 27),Z6774,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 Z2477 110),Z7559,(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3441⟩,⟨⟨Z732,Z5559,Z732,Z732⟩,⟨(R u27 Z1566 27),Z6971,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2836,Z3860⟩,⟨⟨(R u91 Z980 91),Z6068,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1958,(R (R (R Z7148 u52 52) u71 71) u116 116),Z1958,Z1958⟩,(R u121 Z2982 121),Z4546⟩⟩,⟨⟨⟨Z247,(R (R Z4880 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1225 u8 8),(R (R Z6586 u52 52) u116 116),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u110 Z2368 110),Z7390,(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3279⟩,⟨⟨Z618,Z5190,Z618,Z618⟩,⟨Z1470,Z6804,Z1470,Z1470⟩,⟨(R u98 Z2586 98),(R (R Z7678 u52 52) u116 116),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3512⟩,⟨⟨Z778,Z5747,Z778,Z778⟩,⟨Z1622,(R (R Z7012 u52 52) u116 116),Z1622,Z1622⟩,Z2869,(R (R Z3983 u8 8) u72 72)⟩,⟨⟨(R Z1041 u116 116),(R Z6150 u71 71),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1998 101),Z7183,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z3112 57),(R (R Z4736 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4744 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6170,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R (R Z2059 u72 72) u100 100) u102 102),Z7194,(R (R (R Z2059 u72 72) u100 100) u102 102),(R (R (R Z2059 u72 72) u100 100) u102 102)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z294 u72 72),(R (R Z4888 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1240,Z6618,Z1240,Z1240⟩,⟨(R u110 (R Z2379 u102 102) 110),Z7397,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,Z3284⟩,⟨⟨(R Z643 u5 5),Z5214,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1495 u85 85),Z6827,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2632,Z7697,Z2632,Z2632⟩,Z3545⟩,⟨⟨Z787,Z5820,Z787,Z787⟩,⟨Z1642,Z7029,Z1642,Z1642⟩,Z2887,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4775 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1110,Z6252,Z1110,Z1110⟩,⟨(R u44 Z2175 44),Z7245,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3193⟩,⟨⟨(R u65 Z443 65),Z4922,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1329,Z6723,Z1329,Z1329⟩,⟨Z2418,Z7463,Z2418,Z2418⟩,Z3314⟩,⟨⟨Z685,Z5432,Z685,Z685⟩,⟨Z1517,(R Z6889 u71 71),Z1517,Z1517⟩,⟨(R Z2774 u38 38),Z7788,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3661⟩,⟨⟨(R Z827 u72 72),Z5964,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z7059 u71 71),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,(R u121 Z2930 121),Z4138⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4806 u8 8) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1142 u85 85),Z6340,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2233 44),(R (R Z7287 u52 52) u116 116),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3240⟩,⟨⟨Z510,Z4968,Z510,Z510⟩,⟨(R u91 Z1385 91),Z6753,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2453 44),Z7531,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3380⟩,⟨⟨Z711,Z5507,Z711,Z711⟩,⟨Z1542,Z6937,Z1542,Z1542⟩,⟨(R Z2802 u102 102),(R (R Z7845 u52 52) u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3811⟩,⟨⟨Z925,Z6022,Z925,Z925⟩,⟨(R u37 Z1879 37),(R (R (R Z7114 u52 52) u71 71) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2950 57),Z4318⟩⟩,⟨⟨⟨Z141,(R (R Z4834 u8 8) u72 72),Z141,Z141⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R Z6478 u52 52) u116 116),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z7351,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3268⟩,⟨⟨Z593,Z5102,Z593,Z593⟩,⟨(R u91 Z1424 91),Z6781,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2519 121),(R (R Z7639 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3449⟩,⟨⟨Z754,Z5600,Z754,Z754⟩,⟨(R u91 Z1585 91),Z6981,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2854,Z3874⟩,⟨⟨(R Z1014 u52 52),(R (R Z6088 u52 52) u116 116),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1969 37),(R Z7165 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 (R u91 Z3038 91) 121),Z4662⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4751 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1098 21),Z6198,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u121 Z2093 121),Z7201,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z298 u102 102),(R (R Z4901 u8 8) u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1249,Z6686,Z1249,Z1249⟩,⟨Z2383,Z7426,Z2383,Z2383⟩,Z3301⟩,⟨⟨Z668,Z5236,Z668,Z668⟩,⟨Z1500,(R (R Z6852 u52 52) u116 116),Z1500,Z1500⟩,⟨(R Z2642 u116 116),Z7703,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3564⟩,⟨⟨(R Z799 u8 8),Z5848,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1647,Z7034,Z1647,Z1647⟩,Z2894,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4785 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R Z6278 u52 52) u116 116),Z1114,Z1114⟩,⟨(R Z2217 u108 108),(R (R Z7261 u52 52) u116 116),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3199⟩,⟨⟨Z475,Z4926,Z475,Z475⟩,⟨Z1355,(R Z6732 u71 71),Z1355,Z1355⟩,⟨Z2431,(R (R Z7483 u52 52) u116 116),Z2431,Z2431⟩,Z3319⟩,⟨⟨Z699,Z5455,Z699,Z699⟩,⟨Z1524,(R Z6900 u71 71),Z1524,Z1524⟩,⟨(R Z2779 u38 38),(R (R Z7792 u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3689⟩,⟨⟨(R u65 Z859 65),Z5972,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z7065 u71 71),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u121 Z2935 121),Z4202⟩⟩,⟨⟨⟨Z88,(R (R Z4813 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1146 u85 85),Z6358,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z7299,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,Z3251⟩,⟨⟨(R u91 Z546 91),Z5033,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),(R (R Z6760 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2464 110),Z7537,(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3386⟩,⟨⟨(R u110 Z715 110),Z5518,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1548,Z6947,Z1548,Z1548⟩,⟨Z2806,(R (R Z7850 u52 52) u116 116),Z2806,Z2806⟩,Z3818⟩,⟨⟨Z933,Z6038,Z933,Z933⟩,⟨(R u101 Z1895 101),(R Z7137 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2975 121),Z4358⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4847 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1201,(R (R Z6518 u52 52) u116 116),Z1201,Z1201⟩,⟨(R u101 Z2317 101),Z7369,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3272⟩,⟨⟨Z608,Z5127,Z608,Z608⟩,⟨(R u91 Z1428 91),Z6790,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2537 u97 97),Z7655,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3471⟩,⟨⟨(R Z771 u71 71),Z5725,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1592 91),Z7001,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2858,Z3881⟩,⟨⟨Z1026,Z6098,Z1026,Z1026⟩,⟨(R u37 Z1973 37),(R (R (R Z7169 u52 52) u71 71) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z3074 u52 52),Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4764 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1102 21),(R (R Z6218 u52 52) u116 116),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2112 u97 97),(R (R Z7211 u52 52) u116 116),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3158⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4905,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6698 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2398,Z7435,Z2398,Z2398⟩,Z3306⟩,⟨⟨Z672,Z5289,Z672,Z672⟩,⟨Z1506,(R (R Z6874 u52 52) u116 116),Z1506,Z1506⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7728 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3577⟩,⟨⟨Z804,Z5852,Z804,Z804⟩,⟨Z1651,(R Z7041 u71 71),Z1651,Z1651⟩,Z2901,(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4792 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,Z6290,Z1134,Z1134⟩,⟨Z2222,Z7267,Z2222,Z2222⟩,(R u110 Z3204 110)⟩,⟨⟨Z484,Z4934,Z484,Z484⟩,⟨(R u27 Z1377 27),(R Z6743 u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2435,Z7501,Z2435,Z2435⟩,Z3351⟩,⟨⟨Z703,Z5474,Z703,Z703⟩,⟨Z1530,(R (R Z6913 u52 52) u116 116),Z1530,Z1530⟩,⟨Z2784,Z7811,Z2784,Z2784⟩,Z3727⟩,⟨⟨Z906,Z5986,Z906,Z906⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7081 u71 71),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u121 Z2940 121),Z4226⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4819 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1151 21),(R (R Z6386 u52 52) u116 116),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z7316 u52 52) u116 116),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3259⟩,⟨⟨(R u91 Z555 91),Z5065,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),Z6767,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2471,Z7544,Z2471,Z2471⟩,Z3413⟩,⟨⟨Z724,Z5530,Z724,Z724⟩,⟨Z1552,(R (R Z6955 u52 52) u116 116),Z1552,Z1552⟩,Z2830,Z3830⟩,⟨⟨(R u91 Z964 91),Z6058,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1902 101),(R Z7143 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2979 121),Z4526⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4857 u8 8) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1208,Z6572,Z1208,Z1208⟩,⟨(R u110 Z2359 110),Z7376,(R u110 Z2359 110),(R u110 Z2359 110)⟩,Z3276⟩,⟨⟨(R Z615 u108 108),Z5177,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1447,Z6798,Z1447,Z1447⟩,⟨(R u98 Z2577 98),Z7662,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3491⟩,⟨⟨(R Z775 u71 71),Z5735,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1606,Z7007,Z1606,Z1606⟩,Z2863,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R Z1037 u116 116),(R Z6126 u71 71),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1987 101),Z7177,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R Z3102 u108 108) u116 116),(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4769 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1106,Z6234,Z1106,Z1106⟩,⟨(R u110 (R u98 Z2160 98) 110),(R (R Z7234 u52 52) u116 116),(R u110 (R u98 Z2160 98) 110),(R u110 (R u98 Z2160 98) 110)⟩,(R Z3182 u46 46)⟩,⟨⟨(R u1 Z411 1),Z4910,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6714,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2407,(R (R Z7457 u52 52) u116 116),Z2407,Z2407⟩,Z3310⟩,⟨⟨Z677,Z5338,Z677,Z677⟩,⟨Z1513,(R (R Z6880 u52 52) u116 116),Z1513,Z1513⟩,⟨(R u101 Z2734 101),Z7773,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3602⟩,⟨⟨Z815,Z5872,Z815,Z815⟩,⟨Z1656,(R (R (R Z7049 u52 52) u71 71) u116 116),Z1656,Z1656⟩,Z2909,Z4094⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4800 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,Z6320,Z1138,Z1138⟩,⟨(R u44 Z2229 44),Z7271,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3232⟩,⟨⟨Z501,Z4959,Z501,Z501⟩,⟨(R u91 Z1381 91),Z6748,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2443,Z7513,Z2443,Z2443⟩,Z3373⟩,⟨⟨(R u110 Z707 110),Z5490,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1537,Z6924,Z1537,Z1537⟩,⟨Z2792,Z7815,Z2792,Z2792⟩,Z3757⟩,⟨⟨Z914,(R (R Z6015 u52 52) u116 116),Z914,Z914⟩,⟨(R Z1817 u97 97),(R (R (R Z7091 u52 52) u71 71) u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u121 Z2944 121),Z4254⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4824 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1164 21),Z6460,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2276,Z7341,Z2276,Z2276⟩,Z3264⟩,⟨⟨Z576,Z5076,Z576,Z576⟩,⟨(R u27 Z1403 27),(R (R Z6775 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2481,(R (R Z7561 u52 52) u116 116),Z2481,Z2481⟩,Z3443⟩,⟨⟨Z733,Z5568,Z733,Z733⟩,⟨(R u27 Z1571 27),Z6973,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2837,Z3861⟩,⟨⟨Z985,Z6070,Z985,Z985⟩,⟨(R u37 Z1959 37),(R Z7149 u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4550⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4884 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1227 u8 8),(R (R Z6588 u52 52) u116 116),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u110 Z2371 110),(R (R Z7392 u52 52) u116 116),(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3280⟩,⟨⟨Z628,Z5191,Z628,Z628⟩,⟨Z1476,Z6821,Z1476,Z1476⟩,⟨(R u98 Z2587 98),Z7681,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3517⟩,⟨⟨Z780,Z5748,Z780,Z780⟩,⟨Z1626,Z7014,Z1626,Z1626⟩,Z2873,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u21 Z1044 21),(R (R (R Z6154 u52 52) u71 71) u116 116),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2011,(R (R Z7184 u52 52) u116 116),Z2011,Z2011⟩,(R u57 Z3117 57),(R (R Z4737 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4747 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1095,Z6178,Z1095,Z1095⟩,⟨(R (R (R Z2060 u72 72) u100 100) u102 102),Z7197,(R (R (R Z2060 u72 72) u100 100) u102 102),(R (R (R Z2060 u72 72) u100 100) u102 102)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4898 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1242,Z6622,Z1242,Z1242⟩,⟨(R u110 (R Z2380 u102 102) 110),Z7403,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,Z3290⟩,⟨⟨(R Z644 u5 5),Z5215,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1496,Z6830,Z1496,Z1496⟩,⟨Z2633,Z7700,Z2633,Z2633⟩,Z3546⟩,⟨⟨Z793,Z5822,Z793,Z793⟩,⟨Z1643,(R (R Z7031 u52 52) u116 116),Z1643,Z1643⟩,Z2888,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4776 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,Z6258,Z1111,Z1111⟩,⟨Z2207,Z7246,Z2207,Z2207⟩,(R u110 Z3194 110)⟩,⟨⟨(R u65 Z450 65),Z4923,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,(R (R Z6727 u52 52) u116 116),Z1344,Z1344⟩,⟨Z2427,(R (R Z7464 u52 52) u116 116),Z2427,Z2427⟩,Z3315⟩,⟨⟨Z688,Z5435,Z688,Z688⟩,⟨Z1519,(R Z6892 u71 71),Z1519,Z1519⟩,⟨(R Z2776 u38 38),Z7789,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3663⟩,⟨⟨(R Z828 u72 72),Z5966,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z7060 u71 71),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,(R u121 Z2931 121),Z4158⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4809 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u85 85),Z6346,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z7288 u52 52) u116 116),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,Z3245⟩,⟨⟨Z511,Z4975,Z511,Z511⟩,⟨(R u91 Z1387 91),Z6755,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2454 44),Z7534,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3382⟩,⟨⟨(R u110 Z712 110),Z5508,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1543,Z6938,Z1543,Z1543⟩,⟨(R Z2803 u102 102),Z7846,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3814⟩,⟨⟨Z930,Z6026,Z930,Z930⟩,⟨(R u37 Z1880 37),(R Z7117 u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2953 57),Z4326⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4836 u8 8) u72 72),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z6480 u52 52) u116 116),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z7362,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3269⟩,⟨⟨Z596,Z5104,Z596,Z596⟩,⟨(R u91 Z1425 91),Z6782,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2523 121),Z7640,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3456⟩,⟨⟨Z757,Z5606,Z757,Z757⟩,⟨(R u91 Z1586 91),Z6983,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2855,Z3875⟩,⟨⟨Z1016,Z6090,Z1016,Z1016⟩,⟨(R u37 Z1970 37),(R Z7166 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 (R u91 Z3040 91) 121),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4752 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1099 21),Z6200,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u121 Z2096 121),Z7203,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3149 121)⟩,⟨⟨Z317,(R (R Z4902 u8 8) u72 72),Z317,Z317⟩,⟨(R Z1251 u72 72),(R (R Z6690 u52 52) u116 116),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2388,Z7429,Z2388,Z2388⟩,Z3302⟩,⟨⟨Z669,Z5240,Z669,Z669⟩,⟨Z1501,Z6858,Z1501,Z1501⟩,⟨(R Z2644 u116 116),(R (R Z7708 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3566⟩,⟨⟨(R Z801 u8 8),Z5849,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1648,Z7036,Z1648,Z1648⟩,Z2895,(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4786 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1115,(R (R Z6280 u52 52) u116 116),Z1115,Z1115⟩,⟨(R Z2219 u108 108),Z7262,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u110 Z3200 110)⟩,⟨⟨Z480,Z4928,Z480,Z480⟩,⟨Z1356,(R Z6734 u71 71),Z1356,Z1356⟩,⟨Z2432,(R (R Z7484 u52 52) u116 116),Z2432,Z2432⟩,Z3321⟩,⟨⟨Z700,Z5461,Z700,Z700⟩,⟨Z1527,Z6908,Z1527,Z1527⟩,⟨Z2780,(R (R Z7793 u52 52) u116 116),Z2780,Z2780⟩,Z3690⟩,⟨⟨(R u65 Z866 65),Z5974,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1765,(R Z7067 u71 71),Z1765,Z1765⟩,(R u121 Z2936 121),Z4210⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4814 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1147,Z6366,Z1147,Z1147⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z7303 u52 52) u116 116),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,Z3252⟩,⟨⟨(R u91 Z548 91),Z5039,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z6761,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 Z2465 110),Z7538,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3388⟩,⟨⟨(R u110 Z716 110),Z5519,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1549,Z6948,Z1549,Z1549⟩,⟨Z2815,(R (R Z7851 u52 52) u116 116),Z2815,Z2815⟩,Z3820⟩,⟨⟨Z934,Z6042,Z934,Z934⟩,⟨(R u101 Z1896 101),(R Z7140 u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2976 121),Z4406⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4852 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1202,Z6569,Z1202,Z1202⟩,⟨(R u101 Z2320 101),Z7372,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3273⟩,⟨⟨Z612,Z5165,Z612,Z612⟩,⟨(R u91 Z1429 91),Z6791,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2541,(R (R Z7656 u52 52) u116 116),Z2541,Z2541⟩,Z3472⟩,⟨⟨(R Z772 u71 71),Z5729,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1596 91),Z7004,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2859,Z3882⟩,⟨⟨Z1027,(R Z6102 u71 71),Z1027,Z1027⟩,⟨(R u37 Z1974 37),(R Z7170 u71 71),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3099 u108 108) u116 116),Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4765 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1103 21),Z6222,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2117,Z7229,Z2117,Z2117⟩,Z3173⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4906,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6702,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2401,(R (R Z7440 u52 52) u116 116),Z2401,Z2401⟩,Z3307⟩,⟨⟨Z673,Z5323,Z673,Z673⟩,⟨Z1507,Z6876,Z1507,Z1507⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7729 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3595⟩,⟨⟨Z807,Z5869,Z807,Z807⟩,⟨Z1652,(R Z7042 u71 71),Z1652,Z1652⟩,Z2905,Z4054⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4795 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1135,Z6302,Z1135,Z1135⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z7268 u52 52) u116 116),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,Z3206⟩,⟨⟨Z485,Z4935,Z485,Z485⟩,⟨(R u91 Z1378 91),(R (R (R Z6744 u52 52) u71 71) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2440 44),Z7503,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3352⟩,⟨⟨(R u110 Z704 110),Z5478,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1531,Z6915,Z1531,Z1531⟩,⟨Z2786,(R (R Z7812 u52 52) u116 116),Z2786,Z2786⟩,Z3752⟩,⟨⟨Z908,Z5998,Z908,Z908⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7083 u71 71),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u121 Z2941 121),Z4242⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4820 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1152 21),(R (R Z6388 u52 52) u116 116),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2242 44),Z7335,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3260⟩,⟨⟨(R u91 Z557 91),Z5066,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),Z6768,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2475 110),Z7545,(R u110 Z2475 110),(R u110 Z2475 110)⟩,Z3415⟩,⟨⟨Z726,Z5538,Z726,Z726⟩,⟨Z1553,Z6956,Z1553,Z1553⟩,Z2833,Z3854⟩,⟨⟨(R u91 Z971 91),Z6065,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1903 101),(R Z7144 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2980 121),Z4538⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4858 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1214,Z6582,Z1214,Z1214⟩,⟨(R u110 Z2362 110),(R (R Z7388 u52 52) u116 116),(R u110 Z2362 110),(R u110 Z2362 110)⟩,Z3277⟩,⟨⟨(R Z616 u108 108),Z5188,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u21 Z1455 21),(R (R Z6802 u52 52) u116 116),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u98 Z2584 98),(R (R Z7663 u52 52) u116 116),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3495⟩,⟨⟨(R Z776 u71 71),Z5736,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1620,Z7008,Z1620,Z1620⟩,Z2867,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R Z1038 u116 116),(R Z6136 u71 71),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1995 101),Z7179,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R Z3103 u108 108) u116 116),(R (R Z4734 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4770 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,Z6238,Z1107,Z1107⟩,⟨(R u110 (R u98 Z2161 98) 110),Z7236,(R u110 (R u98 Z2161 98) 110),(R u110 (R u98 Z2161 98) 110)⟩,(R Z3184 u46 46)⟩,⟨⟨(R u65 Z434 65),Z4913,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6716,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2414,Z7458,Z2414,Z2414⟩,Z3311⟩,⟨⟨Z679,Z5420,Z679,Z679⟩,⟨Z1514,Z6883,Z1514,Z1514⟩,⟨(R u101 Z2738 101),Z7774,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩,⟨⟨Z822,Z5954,Z822,Z822⟩,⟨Z1657,(R Z7050 u71 71),Z1657,Z1657⟩,(R Z2910 u116 116),Z4110⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4801 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1139,Z6332,Z1139,Z1139⟩,⟨(R u44 Z2230 44),(R (R Z7283 u52 52) u116 116),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3233⟩,⟨⟨Z506,Z4963,Z506,Z506⟩,⟨(R u91 Z1382 91),Z6749,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2444,(R (R Z7518 u52 52) u116 116),Z2444,Z2444⟩,Z3375⟩,⟨⟨Z708,Z5491,Z708,Z708⟩,⟨Z1539,Z6927,Z1539,Z1539⟩,⟨Z2794,Z7817,Z2794,Z2794⟩,Z3763⟩,⟨⟨Z916,(R (R Z6016 u52 52) u116 116),Z916,Z916⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z7109 u71 71),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u121 Z2945 121),Z4258⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4825 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,Z6462,Z1181,Z1181⟩,⟨(R u37 Z2291 37),Z7342,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3265⟩,⟨⟨(R u44 Z578 44),Z5089,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1421 91),Z6776,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2486 u108 108),(R (R Z7562 u52 52) u116 116),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3445⟩,⟨⟨Z739,Z5578,Z739,Z739⟩,⟨(R u27 Z1572 27),(R (R Z6978 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2840,Z3866⟩,⟨⟨Z989,Z6082,Z989,Z989⟩,⟨(R u37 Z1960 37),(R Z7150 u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 (R u27 Z3012 27) 57),Z4594⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4885 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1231,Z6612,Z1231,Z1231⟩,⟨(R u110 Z2374 110),(R (R Z7393 u52 52) u116 116),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3281⟩,⟨⟨(R Z639 u5 5),Z5192,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1477,Z6824,Z1477,Z1477⟩,⟨(R Z2589 u116 116),(R (R Z7682 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3519⟩,⟨⟨Z781,Z5749,Z781,Z781⟩,⟨Z1628,Z7015,Z1628,Z1628⟩,Z2874,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R (R Z6156 u52 52) u71 71) u116 116),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u36 Z2028 36),Z7186,(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R u57 Z3118 57),(R (R Z4738 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4748 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1096 21),Z6188,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2061 u72 72) u102 102),(R (R Z7198 u52 52) u116 116),(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4899 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1245,Z6624,Z1245,Z1245⟩,⟨(R u110 (R Z2381 u102 102) 110),(R (R Z7407 u52 52) u116 116),(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,Z3294⟩,⟨⟨Z665,Z5221,Z665,Z665⟩,⟨(R Z1498 u85 85),(R (R Z6835 u52 52) u116 116),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2639,(R (R Z7701 u52 52) u116 116),Z2639,Z2639⟩,Z3550⟩,⟨⟨Z796,Z5837,Z796,Z796⟩,⟨Z1644,(R (R Z7032 u52 52) u116 116),Z1644,Z1644⟩,Z2889,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4777 u8 8) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1112,Z6262,Z1112,Z1112⟩,⟨Z2211,Z7257,Z2211,Z2211⟩,(R u110 Z3196 110)⟩,⟨⟨Z455,Z4924,Z455,Z455⟩,⟨Z1350,Z6729,Z1350,Z1350⟩,⟨Z2429,Z7467,Z2429,Z2429⟩,Z3316⟩,⟨⟨(R Z694 u46 46),Z5441,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1520,(R Z6893 u71 71),Z1520,Z1520⟩,⟨(R Z2777 u38 38),Z7790,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3666⟩,⟨⟨(R Z829 u72 72),Z5969,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z7063 u71 71),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,(R u121 Z2933 121),Z4178⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4810 u8 8) u72 72),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1144 u85 85),Z6348,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2235 44),(R (R Z7289 u52 52) u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3246⟩,⟨⟨(R u91 Z541 91),Z5005,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z6756,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2455,(R (R Z7535 u52 52) u116 116),Z2455,Z2455⟩,Z3384⟩,⟨⟨(R u110 Z713 110),Z5509,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1544,Z6941,Z1544,Z1544⟩,⟨(R Z2804 u102 102),Z7848,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3816⟩,⟨⟨Z931,(R Z6030 u71 71),Z931,Z931⟩,⟨(R u37 Z1885 37),(R Z7119 u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2973 121),Z4342⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4838 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1199 u71 71),Z6491,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z2313 101),(R (R Z7366 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3270⟩,⟨⟨Z602,Z5119,Z602,Z602⟩,⟨(R u91 Z1426 91),Z6785,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2525 121),Z7642,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3469⟩,⟨⟨Z760,Z5607,Z760,Z760⟩,⟨(R u91 Z1590 91),(R (R Z6988 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2856,Z3876⟩,⟨⟨Z1018,Z6094,Z1018,Z1018⟩,⟨(R u37 Z1971 37),(R (R (R Z7167 u52 52) u71 71) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4754 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1100 21),Z6202,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u121 Z2100 121),Z7206,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4903 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1252 u72 72),(R (R Z6692 u52 52) u116 116),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2389,(R (R Z7430 u52 52) u116 116),Z2389,Z2389⟩,Z3303⟩,⟨⟨Z670,Z5247,Z670,Z670⟩,⟨Z1504,(R (R Z6859 u52 52) u116 116),Z1504,Z1504⟩,⟨Z2700,(R (R Z7723 u52 52) u116 116),Z2700,Z2700⟩,Z3568⟩,⟨⟨(R Z802 u8 8),Z5850,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1649,(R Z7037 u71 71),Z1649,Z1649⟩,Z2899,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4787 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1132,Z6282,Z1132,Z1132⟩,⟨(R Z2220 u108 108),Z7263,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u110 Z3201 110)⟩,⟨⟨Z481,Z4929,Z481,Z481⟩,⟨Z1357,(R Z6737 u71 71),Z1357,Z1357⟩,⟨Z2433,(R (R Z7485 u52 52) u116 116),Z2433,Z2433⟩,Z3325⟩,⟨⟨(R u110 Z701 110),Z5462,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1528,Z6909,Z1528,Z1528⟩,⟨Z2781,(R (R Z7808 u52 52) u116 116),Z2781,Z2781⟩,Z3694⟩,⟨⟨Z883,Z5982,Z883,Z883⟩,⟨(R u36 Z1773 36),(R Z7073 u71 71),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 Z2938 121),Z4218⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4815 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z6368,Z1148,Z1148⟩,⟨(R u44 Z2239 44),Z7311,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3257⟩,⟨⟨(R u91 Z550 91),Z5061,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),Z6762,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2469,Z7541,Z2469,Z2469⟩,Z3390⟩,⟨⟨(R u110 Z717 110),Z5521,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1550,Z6950,Z1550,Z1550⟩,Z2827,Z3823⟩,⟨⟨Z935,Z6046,Z935,Z935⟩,⟨(R u101 Z1897 101),(R (R (R Z7141 u52 52) u71 71) u116 116),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2977 121),Z4442⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4855 u8 8) u72 72),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1205,Z6570,Z1205,Z1205⟩,⟨(R u101 Z2322 101),(R (R Z7373 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3274⟩,⟨⟨(R Z613 u108 108),Z5171,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1430 91),Z6794,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u98 Z2573 98),Z7657,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3475⟩,⟨⟨Z773,Z5731,Z773,Z773⟩,⟨(R u91 Z1597 91),(R (R Z7005 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2861,Z3883⟩,⟨⟨Z1029,(R Z6110 u71 71),Z1029,Z1029⟩,⟨(R u101 Z1985 101),Z7173,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R Z3100 u116 116),Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4766 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1104 21),Z6226,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u110 (R u98 Z2148 98) 110),Z7230,(R u110 (R u98 Z2148 98) 110),(R u110 (R u98 Z2148 98) 110)⟩,Z3180⟩,⟨⟨(R Z326 u5 5),Z4907,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6706,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2404,Z7453,Z2404,Z2404⟩,Z3308⟩,⟨⟨Z674,Z5327,Z674,Z674⟩,⟨Z1510,(R (R Z6878 u52 52) u116 116),Z1510,Z1510⟩,⟨(R u101 Z2729 101),Z7771,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3598⟩,⟨⟨Z809,Z5870,Z809,Z809⟩,⟨Z1653,(R Z7044 u71 71),Z1653,Z1653⟩,(R Z2907 u116 116),Z4062⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4797 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1136,Z6304,Z1136,Z1136⟩,⟨(R u44 Z2226 44),Z7269,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3211⟩,⟨⟨Z497,Z4951,Z497,Z497⟩,⟨(R u91 Z1379 91),(R Z6745 u71 71),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2441 44),(R (R Z7508 u52 52) u116 116),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3353⟩,⟨⟨Z705,Z5481,Z705,Z705⟩,⟨Z1533,Z6917,Z1533,Z1533⟩,⟨Z2788,(R (R Z7813 u52 52) u116 116),Z2788,Z2788⟩,Z3754⟩,⟨⟨Z911,(R (R Z6013 u52 52) u116 116),Z911,Z911⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7084 u71 71),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u121 Z2942 121),Z4246⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4822 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,Z6390,Z1158,Z1158⟩,⟨(R u44 (R u36 Z2243 36) 44),Z7338,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,Z3262⟩,⟨⟨(R u91 Z558 91),Z5068,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1398 27),Z6771,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2476 110),(R (R Z7557 u52 52) u116 116),(R u110 Z2476 110),(R u110 Z2476 110)⟩,Z3418⟩,⟨⟨Z728,Z5540,Z728,Z728⟩,⟨(R u27 Z1560 27),Z6957,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2834,Z3859⟩,⟨⟨(R u91 Z977 91),Z6066,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z7147 u71 71),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,(R u121 Z2981 121),Z4542⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4876 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1224 u8 8),Z6584,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u110 Z2367 110),Z7389,(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3278⟩,⟨⟨(R Z617 u108 108),Z5189,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u21 Z1467 21),Z6803,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2585,Z7665,Z2585,Z2585⟩,Z3510⟩,⟨⟨Z777,Z5737,Z777,Z777⟩,⟨Z1621,Z7011,Z1621,Z1621⟩,Z2868,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R Z1040 u116 116),(R Z6138 u71 71),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1996 101),Z7180,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z3106 57),(R (R Z4735 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4772 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z6248,Z1108,Z1108⟩,⟨(R u110 Z2162 110),Z7237,(R u110 Z2162 110),(R u110 Z2162 110)⟩,(R u110 Z3187 110)⟩,⟨⟨(R u65 Z437 65),Z4914,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1307,Z6717,Z1307,Z1307⟩,⟨Z2415,Z7459,Z2415,Z2415⟩,Z3312⟩,⟨⟨Z682,Z5428,Z682,Z682⟩,⟨Z1515,(R Z6885 u71 71),Z1515,Z1515⟩,⟨(R u101 Z2740 101),Z7775,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3614⟩,⟨⟨(R Z824 u72 72),(R Z5958 u71 71),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1658,(R Z7052 u71 71),Z1658,Z1658⟩,(R Z2911 u116 116),Z4122⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4802 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R (R Z6334 u52 52) u116 116),Z1140,Z1140⟩,⟨(R u44 (R u36 Z2231 36) 44),Z7285,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,Z3234⟩,⟨⟨Z507,Z4964,Z507,Z507⟩,⟨(R u91 Z1383 91),Z6750,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2445,Z7519,Z2445,Z2445⟩,Z3376⟩,⟨⟨Z709,Z5493,Z709,Z709⟩,⟨Z1540,(R (R Z6928 u52 52) u116 116),Z1540,Z1540⟩,⟨Z2797,(R (R Z7843 u52 52) u116 116),Z2797,Z2797⟩,Z3789⟩,⟨⟨Z922,Z6018,Z922,Z922⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z7110 u71 71),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u57 Z2947 57),Z4298⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4826 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1183,Z6464,Z1183,Z1183⟩,⟨(R u110 (R u101 Z2304 101) 110),Z7344,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3266⟩,⟨⟨(R u44 Z580 44),Z5091,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1422 91),Z6777,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2490 57),(R (R Z7563 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3446⟩,⟨⟨Z751,Z5579,Z751,Z751⟩,⟨(R u91 Z1580 91),Z6979,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2847,Z3868⟩,⟨⟨Z1001,(R (R Z6085 u52 52) u116 116),Z1001,Z1001⟩,⟨(R u37 Z1961 37),(R Z7151 u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 (R u27 Z3014 27) 57),Z4610⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4886 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1234,(R (R Z6614 u52 52) u116 116),Z1234,Z1234⟩,⟨(R u110 (R Z2376 u102 102) 110),(R (R Z7394 u52 52) u116 116),(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,Z3282⟩,⟨⟨(R Z640 u5 5),Z5210,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1483,(R (R Z6825 u52 52) u116 116),Z1483,Z1483⟩,⟨Z2594,(R (R Z7683 u52 52) u116 116),Z2594,Z2594⟩,Z3521⟩,⟨⟨Z783,Z5750,Z783,Z783⟩,⟨Z1640,(R (R Z7027 u52 52) u116 116),Z1640,Z1640⟩,Z2875,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z6162 u71 71),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7190,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3132 121),(R (R Z4740 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24490 ok24490)
