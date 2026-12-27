import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s17599 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 990866690986311688) (lf 155655) (lf 155655)) (node (lf 3825639449) (lf 999907977518104646) (lf 3825639449) (lf 3825639449)) (lf 15369789637) (lf 109964250185800)) (node (node (lf 1237139) (lf 108856349065228) (lf 1237139) (lf 1237139)) (lf 1459221259681833026) (lf 2007267) (lf 1008923977362178134)) (node (node (lf 14832345243) (lf 108860241657870) (lf 14832345243) (lf 14832345243)) (lf 14698586323) (lf 70927023611969) (lf 135798813491208)) (node (node (lf 11745419399) (lf 120952453726244) (lf 11745419399) (lf 11745419399)) (lf 16846119067) (lf 3227973) (lf 108863664209968))) (node (node (node (lf 13221568645) (lf 882780298319101960) (lf 13221568645) (lf 13221568645)) (lf 34638710399003) (lf 16711999657) (lf 1008913529518686238)) (node (node (lf 14429708439) (lf 8590426124) (lf 14429708439) (lf 14429708439)) (lf 8486430125394151096454) (lf 16980549845) (lf 1144052856904466556)) (node (node (lf 122606352326807) (lf 990876586591256602) (lf 122606352326807) (lf 122606352326807)) (lf 2007253) (lf 3326217) (lf 12013142028)) (node (node (lf 1433647) (lf 1071964470836232240) (lf 1433647) (lf 1433647)) (lf 9298167940976811278492) (lf 3359063) (lf 107764152565820))) (node (node (node (lf 13356032135) (lf 891787501600555016) (lf 13356032135) (lf 13356032135)) (lf 4228341807) (lf 2072781) (lf 1008913530995081268)) (node (node (lf 12416393353) (lf 1071978764487606284) (lf 12416393353) (lf 12416393353)) (lf 745551) (lf 2040053) (lf 1035926880006225972)) (node (node (lf 88521357631633) (lf 87964957147168) (lf 88521357631633) (lf 88521357631633)) (lf 14430150857) (lf 3522841) (lf 8590352398)) (node (node (lf 417811) (lf 891820483057057852) (lf 417811) (lf 417811)) (lf 8265145767599913156766) (lf 3391845) (lf 135802840023108))) (node (node (node (lf 122891) (lf 122052099031052) (lf 122891) (lf 122891)) (lf 96718788228421268288241696) (lf 8657952849) (lf 1026927930309902400)) (node (node (lf 981886983952629915) (lf 5369102350) (lf 981886983952629915) (lf 981886983952629915)) (lf 5436465167) (lf 16980549853) (lf 8412724209487914467392)) (node (node (lf 8265006124671490523280) (lf 990879885126402080) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1117010369560772760) (lf 3309873) (lf 999887084515123232)) (node (node (lf 1515699) (lf 8117459212916736180292) (lf 1515699) (lf 1515699)) (lf 15101321437) (lf 3375481) (lf 135804450734160)))) (node (node (node (node (lf 1106053) (lf 891787497707782152) (lf 1106053) (lf 1106053)) (node (lf 3825541145) (lf 120954869743696) (lf 3825541145) (lf 3825541145)) (lf 1892455) (lf 125357412974692)) (node (node (lf 14161240211) (lf 130849265975308) (lf 14161240211) (lf 14161240211)) (lf 8412634141899923931268) (lf 2056371) (lf 1026943873429831776)) (node (node (lf 18144022454287) (lf 8590589966) (lf 18144022454287) (lf 18144022454287)) (lf 64327672045637) (lf 8658034785) (lf 12012601356)) (node (node (lf 26940786663433) (lf 120954869743652) (lf 26940786663433) (lf 26940786663433)) (lf 12839366271999406669852) (lf 3162439) (lf 12013142064))) (node (node (node (lf 1543577607) (lf 1071931485487235080) (lf 1543577607) (lf 1543577607)) (lf 35738222026805) (lf 15369576617) (lf 878307491728326696)) (node (node (lf 31338296188937) (lf 999906875724562444) (lf 31338296188937) (lf 31338296188937)) (lf 40136939708425) (lf 16443416757) (lf 864776900026302492)) (node (node (lf 8191210140627843104918) (lf 7305793443383040573466) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 52232641470535) (lf 3260685) (lf 16576937996)) (node (node (lf 11142328850567662002214) (lf 999907975236206640) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 53332690034775) (lf 3490135) (lf 5369200691))) (node (node (node (lf 1188989885655097350) (lf 74775381278728) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 12953575599) (lf 8523735147) (lf 1144021519816441908)) (node (node (lf 10805780617) (lf 87964151709710) (lf 10805780617) (lf 10805780617)) (lf 1794253) (lf 8389615723) (lf 900825488254632000)) (node (node (lf 88521223381137) (lf 990879885126139936) (lf 88521223381137) (lf 88521223381137)) (lf 16711868617) (lf 3326235) (lf 98416625844250)) (node (node (lf 1466515) (lf 107760730013756) (lf 1466515) (lf 1466515)) (lf 9371950412022486253726) (lf 3424615) (lf 107764153057348))) (node (node (node (lf 147336437276682) (lf 84665616777228) (lf 147336437276682) (lf 147336437276682)) (lf 12953567392) (lf 202318730346576) (lf 1144021520621748288)) (node (node (lf 18143888236557) (lf 8590327822) (lf 18143888236557) (lf 18143888236557)) (lf 7449862223) (lf 140204578824415) (lf 108863664611398)) (node (node (lf 1859747) (lf 108856349163556) (lf 1859747) (lf 1859747)) (lf 6376104027) (lf 3408183) (lf 108856349188132)) (node (node (lf 2023609) (lf 990899676335702084) (lf 2023609) (lf 2023609)) (lf 123709958095008) (lf 3539321) (lf 130849870561360)))) (node (node (node (node (lf 1204359) (lf 7305604282303086018568) (lf 1204359) (lf 1204359)) (node (lf 12416622761) (lf 1071977666184069212) (lf 12416622761) (lf 12416622761)) (lf 16040911075) (lf 139651064135806)) (node (node (lf 954848893111255172) (lf 108856349163532) (lf 954848893111255172) (lf 954848893111255172)) (lf 56630687899719) (lf 8121131061) (lf 1144037463741677664)) (node (node (lf 52229017165839) (lf 720660605996105754) (lf 52229017165839) (lf 52229017165839)) (lf 14295916741) (lf 3195139) (lf 12012781580)) (node (node (lf 10920724719606218145800) (lf 120952453562416) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 139103053766813) (lf 3195211) (lf 120958292295728))) (node (node (node (lf 2617368583) (lf 74775381114888) (lf 2617368583) (lf 2617368583)) (lf 11658900736126696767540) (lf 126459139653800) (lf 1144021519011135528)) (node (node (lf 1261038684137005064) (lf 999907975236206604) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 13490512069) (lf 2040055) (lf 864777999537930270)) (node (node (lf 1318945) (lf 891797397205205018) (lf 1318945) (lf 1318945)) (lf 14967038163) (lf 3211535) (lf 12012781582)) (node (node (lf 3288719401) (lf 122052099571760) (lf 3288719401) (lf 3288719401)) (lf 69825364418591) (lf 3277149) (lf 120952453562419))) (node (node (node (lf 110512261111943) (lf 1071931486695702536) (lf 110512261111943) (lf 110512261111943)) (lf 17114325179) (lf 61030076833839) (lf 1008913531397734458)) (node (node (lf 85232590831888008332066826) (lf 108856349065230) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 119860593524930) (lf 17114816731) (lf 1135012668878323776)) (node (node (lf 106113677861009) (lf 891800691847692320) (lf 106113677861009) (lf 106113677861009)) (lf 16711852233) (lf 3326241) (lf 84667764465690)) (node (node (lf 16443187381) (lf 120952453726268) (lf 16443187381) (lf 16443187381)) (lf 53332690051105) (lf 3359083) (lf 135802974240838))) (node (node (node (lf 9961593105864873598986) (lf 999883785980035084) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 581699) (lf 958547) (lf 1035937878545055816)) (node (node (lf 51129237069837) (lf 891820483057057806) (lf 51129237069837) (lf 51129237069837)) (lf 16040714439) (lf 1148555360443678910) (lf 74770213634056)) (node (node (lf 1315106069458231330) (lf 891820483057057828) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 14967087323) (lf 3522871) (lf 122057803939876)) (node (node (lf 1564839) (lf 990899678751719492) (lf 1564839) (lf 1564839)) (lf 1876069) (lf 3416479) (lf 122054381387827)))) (node (node (node (node (lf 1597587) (lf 74772159692808) (lf 1597587) (lf 1597587)) (lf 16711688377) (lf 15503777959) (lf 878307490923020316)) (node (node (lf 954862087519273092) (lf 130849266073612) (lf 954862087519273092) (lf 954862087519273092)) (lf 98531217821732469624815622) (lf 16712114405) (lf 1117019164512288870)) (node (node (lf 52231030431759) (lf 84666422263834) (lf 52231030431759) (lf 52231030431759)) (lf 16443482325) (lf 3383707) (lf 16576282636)) (node (node (lf 1433763) (lf 891820483057057840) (lf 1433763) (lf 1433763)) (lf 139103053652125) (lf 3244369) (lf 130849870561328))) (node (node (node (lf 10134560903) (lf 891787498379329544) (lf 10134560903) (lf 10134560903)) (lf 11658900736126696718364) (lf 8255299691) (lf 1144021519413788718)) (node (node (lf 88520954929289) (lf 130849266335756) (lf 88520954929289) (lf 88520954929289)) (lf 1646789) (lf 2039929) (lf 864783497096069160)) (node (node (lf 53328528777241) (lf 84670985928730) (lf 53328528777241) (lf 53328528777241)) (lf 14430036119) (lf 3391763) (lf 107764152565774)) (node (node (lf 1466419) (lf 120954869743664) (lf 1466419) (lf 1466419)) (lf 140202833862871) (lf 3318163) (lf 8590909500))) (node (node (node (lf 7379454317793297612932) (lf 107756703039500) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 35738221944865) (lf 139654017630382) (lf 900827140743299136)) (node (node (lf 102815008792731) (lf 8590229518) (lf 102815008792731) (lf 102815008792731)) (lf 1695823) (lf 70926889361469) (lf 9371810766343270563868)) (node (node (lf 7084274890716363292816) (lf 8117450185926272122912) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 16711950489) (lf 3424553) (lf 98417028595744)) (node (node (lf 417831) (lf 120954869743676) (lf 417831) (lf 417831)) (lf 70925010313297) (lf 3441009) (lf 108860241657907))) (node (node (node (lf 10738606216) (lf 87966299193356) (lf 10738606216) (lf 10738606216)) (lf 1859779) (lf 811091) (lf 1008922877850550356)) (node (node (lf 51131384602653) (lf 107760730013710) (lf 51131384602653) (lf 51131384602653)) (lf 1513262256791076936) (lf 8658083965) (lf 891787497708085256)) (node (node (lf 6912548903) (lf 107760730013732) (lf 6912548903) (lf 6912548903)) (lf 14967070931) (lf 3375425) (lf 16576380976)) (node (node (lf 9076653869361316282518) (lf 999907975236288582) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1603345245797105700) (lf 107212853870620) (lf 74769206706184))))) (node (node (node (node (node (lf 286727) (lf 999873890375270408) (lf 286727) (lf 286727)) (node (lf 8120639541) (lf 1071965571556163654) (lf 8120639541) (lf 8120639541)) (lf 2007269) (lf 116561319952468)) (node (node (lf 1269907) (lf 5369004044) (lf 1269907) (lf 1269907)) (lf 1459221260487139394) (lf 2007219) (lf 1117010368419266646)) (node (node (lf 14832378013) (lf 120952453726222) (lf 14832378013) (lf 14832378013)) (lf 8043744303020015894674) (lf 8658067577) (lf 990866690986631176)) (node (node (lf 15503581351) (lf 122052099571748) (lf 15503581351) (lf 15503581351)) (lf 1810525) (lf 3260741) (lf 108859637678128))) (node (node (node (lf 1613957) (lf 891787497708060680) (lf 1613957) (lf 1613957)) (lf 12819325083) (lf 15503794345) (lf 1116999920575774750)) (node (node (lf 7895918115861830975622) (lf 891820483057057804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8486466154191170060422) (lf 16980549813) (lf 900803498022076440)) (node (node (lf 122608365609119) (lf 1071941381091885082) (lf 122608365609119) (lf 122608365609119)) (lf 14832804037) (lf 3178765) (lf 16576544780)) (node (node (lf 26941189316623) (lf 107760730013744) (lf 26941189316623) (lf 26941189316623)) (lf 9298154428528259072156) (lf 3408215) (lf 135802839924796))) (node (node (node (lf 1122313) (lf 990866690986868744) (lf 1122313) (lf 1122313)) (lf 4228243487) (lf 16913301708) (lf 1026927929504596020)) (node (node (lf 1253513) (lf 122054381387788) (lf 1253513) (lf 1253513)) (lf 12175328519692063621130) (lf 16712114361) (lf 864793392700719162)) (node (node (lf 106113677910173) (lf 882793492458635296) (lf 106113677910173) (lf 106113677910173)) (lf 16711868629) (lf 3162395) (lf 720660606197432346)) (node (node (lf 1482931) (lf 107757508788284) (lf 1482931) (lf 1482931)) (lf 9371954918371161194654) (lf 3539301) (lf 990899682174271556))) (node (node (node (lf 221195) (lf 130849265795084) (lf 221195) (lf 221195)) (lf 106115624272032) (lf 8657952817) (lf 1035935129564659776)) (node (node (lf 981886983818403986) (lf 120952453464078) (lf 981886983818403986) (lf 981886983818403986)) (lf 6375989319) (lf 139105000128732) (lf 9298167925027583557696)) (node (node (lf 1335331) (lf 999887084515360800) (lf 1335331) (lf 1335331)) (lf 1117015867253129368) (lf 3391797) (lf 98417029152800)) (node (node (lf 1564857) (lf 8191246189211708604484) (lf 1564857) (lf 1564857)) (lf 123710025212065) (lf 3408249) (lf 122052099571763)))) (node (node (node (node (lf 1204357) (lf 74772159512584) (lf 1204357) (lf 1204357)) (node (lf 8120639529) (lf 1071978764487606352) (lf 8120639529) (lf 8120639529)) (lf 13208400242012121219142) (lf 126456924602470)) (node (node (lf 12147990681) (lf 8590229516) (lf 12147990681) (lf 12147990681)) (lf 8412670170696942895236) (lf 9224480056518695862450) (lf 1035951072684589152)) (node (node (lf 52229017165851) (lf 120954869743630) (lf 52229017165851) (lf 52229017165851)) (lf 1531287651155091538) (lf 8658034753) (lf 16576004108)) (node (node (lf 26940786647049) (lf 107756703416368) (lf 26940786647049) (lf 26940786647049)) (lf 12839492374438441861148) (lf 3211591) (lf 7986610224))) (node (node (node (lf 2617319431) (lf 74775381016584) (lf 2617319431) (lf 2617319431)) (lf 33539064504349) (lf 16711753897) (lf 1008913530189774888)) (node (node (lf 1261025489527685128) (lf 1071964470836232204) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 44535120453641) (lf 991351) (lf 900805697045331996)) (node (node (lf 999903581619609754) (lf 882790194729222170) (lf 999903581619609754) (lf 999903581619609754)) (lf 12618104422856248672278) (lf 3293453) (lf 84665818103822)) (node (node (lf 16040452263) (lf 1071965570347876400) (lf 16040452263) (lf 16040452263)) (lf 69825498701911) (lf 3539287) (lf 12013142076))) (node (node (node (lf 1188989886728839174) (lf 8191345235418162102280) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 12953575583) (lf 7449960495) (lf 878307492936286266)) (node (node (lf 1269787) (lf 87966299193358) (lf 1269787) (lf 1269787)) (lf 1695939) (lf 17114833147) (lf 963875883037933632)) (node (node (lf 106113677893777) (lf 1071944679626768416) (lf 106113677893777) (lf 106113677893777)) (lf 15101239497) (lf 3440927) (lf 84666422288410)) (node (node (lf 1482805) (lf 108857020432444) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 3457383) (lf 135802840416324))) (node (node (node (lf 9961448981879698046982) (lf 882790193923571724) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 106115624272032) (lf 202317522141232) (lf 963880284506996808)) (node (node (lf 33537319477275) (lf 108856349261838) (lf 33537319477275) (lf 33537319477275)) (lf 6375989263) (lf 140204578693311) (lf 74770213355528)) (node (node (lf 55528088969251) (lf 130849266073636) (lf 55528088969251) (lf 55528088969251)) (lf 6241869907) (lf 3424567) (lf 108863664209956)) (node (node (lf 1564851) (lf 999906875724660804) (lf 1564851) (lf 1564851)) (lf 6913040483) (lf 3187075) (lf 135805658841168)))) (node (node (node (node (lf 1335431) (lf 693629114774667272) (lf 1335431) (lf 1335431)) (node (lf 16711622837) (lf 1071978765695696990) (lf 16711622837) (lf 16711622837)) (lf 15504007367) (lf 878307490654584856)) (node (node (lf 954862087519273106) (lf 5369102348) (lf 954862087519273106) (lf 954862087519273106)) (lf 98531217821735768226848834) (lf 7852564565) (lf 1117018065000661092)) (node (node (lf 17044242358287) (lf 720660608143589402) (lf 17044242358287) (lf 17044242358287)) (lf 1745107) (lf 3227907) (lf 3422945292)) (node (node (lf 11342766217) (lf 122052099407920) (lf 11342766217) (lf 11342766217)) (lf 139103322218709) (lf 3342667) (lf 122057803939888))) (node (node (node (lf 4764852231) (lf 7305793433487435923464) (lf 4764852231) (lf 4764852231)) (lf 95509714830349899919687708) (lf 136354878521512) (lf 878307492130979886)) (node (node (lf 10805780631) (lf 108860241657868) (lf 10805780631) (lf 10805780631)) (lf 1646791) (lf 2089207) (lf 1008893187614048286)) (node (node (lf 18144022470681) (lf 990876586591518746) (lf 18144022470681) (lf 18144022470681)) (lf 14430134471) (lf 3244303) (lf 3422945294)) (node (node (lf 4362477615) (lf 130849266335792) (lf 4362477615) (lf 4362477615)) (lf 105785658228184424664186958) (lf 3342685) (lf 122052099407923))) (node (node (node (lf 6198790635083801870468) (lf 2416033804) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 17114325167) (lf 69826438291503) (lf 1035935129162006586)) (node (node (lf 85232590957989897477251082) (lf 5369004046) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 14832738501) (lf 17114816699) (lf 1008916277358231624)) (node (node (lf 123705863905425) (lf 87966299422752) (lf 123705863905425) (lf 123705863905425)) (lf 16711852185) (lf 3227941) (lf 990876586591281178)) (node (node (lf 134152768102578) (lf 122052099571772) (lf 134152768102578) (lf 134152768102578)) (lf 70925010329681) (lf 3441003) (lf 990900775847247923))) (node (node (node (lf 10738606216) (lf 84670985486348) (lf 10738606216) (lf 10738606216)) (lf 1614019) (lf 958515) (lf 1117002671837872200)) (node (node (lf 51131384569883) (lf 107757508788238) (lf 51131384569883) (lf 51131384569883)) (lf 16040845519) (lf 1148555360443547838) (lf 98415417884680)) (node (node (lf 1315106070263537698) (lf 107757508788260) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 14832853203) (lf 3277117) (lf 122053777408036)) (node (node (lf 1564823) (lf 999906878006476868) (lf 1564823) (lf 1564823)) (lf 55531981545509) (lf 3441021) (lf 130850474541107)))) (node (node (node (node (lf 1597603) (lf 990866690986508296) (lf 1597603) (lf 1597603)) (lf 12416524441) (lf 9076870067985174806694) (lf 1008913529384468508)) (node (node (lf 2080579607) (lf 8590327820) (lf 2080579607) (lf 2080579607)) (lf 98531217821735768159698950) (lf 16712114389) (lf 1135033563021803622)) (node (node (lf 86441664369572614550798358) (lf 882790193923751962) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1810645) (lf 3178761) (lf 107764152565772)) (node (node (lf 1532079) (lf 107757508788272) (lf 1532079) (lf 1532079)) (lf 9298167940976811344076) (lf 3342673) (lf 8590352432))) (node (node (node (lf 11208302727) (lf 8117459179931387346952) (lf 11208302727) (lf 11208302727)) (lf 1564735) (lf 1630370142700265570) (lf 878307492533633076)) (node (node (lf 10805780617) (lf 8590589964) (lf 10805780617) (lf 10805780617)) (lf 13490495625) (lf 1693423836756623476) (lf 1035920282936459304)) (node (node (lf 10625756950164884652056) (lf 8191345245313766752282) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 118211661586583) (lf 3375385) (lf 12013142030)) (node (node (lf 434227) (lf 1071978764487606320) (lf 434227) (lf 434227)) (lf 140202833862815) (lf 3342687) (lf 16576938044))) (node (node (node (lf 7379454317793767399558) (lf 108856348885004) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 70922862567473) (lf 131407076245678) (lf 954870336271843392)) (node (node (lf 120407194837147) (lf 4026925070) (lf 120407194837147) (lf 120407194837147)) (lf 5436465223) (lf 14020102025499227619420) (lf 8265006135112823734324)) (node (node (lf 8264866511433774596240) (lf 882793496485330976) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 16711753881) (lf 3457321) (lf 891800691847618592)) (node (node (lf 417815) (lf 122054381387836) (lf 417815) (lf 417815)) (lf 53332555735073) (lf 3482023) (lf 108863664685126))) (node (node (node (lf 1204243) (lf 87969520418828) (lf 1204243) (lf 1204243)) (lf 1613893) (lf 811059) (lf 1117009268907638868)) (node (node (lf 51131384569869) (lf 108857020432398) (lf 51131384569869) (lf 51131384569869)) (lf 5839167571) (lf 8658083961) (lf 891811141637423112)) (node (node (lf 6912598055) (lf 108857020432420) (lf 6912598055) (lf 6912598055)) (lf 16846151899) (lf 3547567) (lf 107764152565808)) (node (node (lf 1515577) (lf 1071965570347958342) (lf 1515577) (lf 1515577)) (lf 1603336999258325028) (lf 107212988088350) (lf 74770012012552))))) (node (node (node (node (node (lf 548883) (lf 74775380721672) (lf 548883) (lf 548883)) (node (lf 4362543145) (lf 999920069864292432) (lf 4362543145) (lf 4362543145)) (lf 1876165) (lf 117660831580246)) (node (node (lf 1728659) (lf 120952453365772) (lf 1728659) (lf 1728659)) (lf 8412670172896167502018) (lf 2056419) (lf 1135024766928781398)) (node (node (lf 120957017759898) (lf 122052099571726) (lf 120957017759898) (lf 120957017759898)) (lf 1744981) (lf 8658067553) (lf 999873890375589896)) (node (node (lf 1384489) (lf 130849266335780) (lf 1384489) (lf 1384489)) (lf 53332555767837) (lf 3293509) (lf 135802974158896))) (node (node (node (lf 1105927) (lf 74772159791112) (lf 1105927) (lf 1105927)) (lf 16845856923) (lf 16711983305) (lf 1135014319085289502)) (node (node (lf 1253401) (lf 107757508788236) (lf 1253401) (lf 1253401)) (lf 1646665) (lf 16443547861) (lf 810733704497758236)) (node (node (lf 122608365592731) (lf 84670985666586) (lf 122608365592731) (lf 122608365592731)) (lf 16443482325) (lf 3195149) (lf 120958292295692)) (node (node (lf 34637904994319) (lf 108857020432432) (lf 34637904994319) (lf 34637904994319)) (lf 9298167940976408625308) (lf 3424599) (lf 108856349261875))) (node (node (node (lf 40134926082057) (lf 999873890375827464) (lf 40134926082057) (lf 40134926082057)) (lf 8523341871) (lf 1957999) (lf 1116999922052169780)) (node (node (lf 1515673) (lf 130850474541068) (lf 1515673) (lf 1515673)) (lf 1695949) (lf 2039993) (lf 1008908580776837178)) (node (node (lf 106113677910161) (lf 891800691847594016) (lf 106113677910161) (lf 106113677910161)) (lf 15101255881) (lf 3195163) (lf 84665818185754)) (node (node (lf 1532083) (lf 999906875724562492) (lf 1532083) (lf 1532083)) (lf 9371954918371161129118) (lf 3359079) (lf 999906881429028932))) (node (node (node (lf 147336437276682) (lf 8590049292) (lf 147336437276682) (lf 147336437276682)) (lf 12953567416) (lf 7449747505) (lf 1116999922857476160)) (node (node (lf 981886983952621714) (lf 122052099309582) (lf 981886983952621714) (lf 981886983952621714)) (lf 7449731143) (lf 2089087) (lf 9371954901322555981888)) (node (node (lf 2617548835) (lf 1071944679627030560) (lf 2617548835) (lf 2617548835)) (lf 1117015867118911640) (lf 3522869) (lf 3422945316)) (node (node (lf 1515687) (lf 8781541999571487998020) (lf 1515687) (lf 1515687)) (lf 15101321377) (lf 3449251) (lf 130849266335795)))) (node (node (node (node (lf 1335429) (lf 999873890375286792) (lf 1335429) (lf 1335429)) (node (lf 8120639513) (lf 122054381387856) (lf 8120639513) (lf 8120639513)) (lf 13208400242012121219110) (lf 136352529252472)) (node (node (lf 14295670937) (lf 4026925068) (lf 14295670937) (lf 14295670937)) (lf 8412670172895966150788) (lf 8121131109) (lf 1117015865977405536)) (node (node (lf 18144022421519) (lf 122054381387790) (lf 18144022421519) (lf 18144022421519)) (lf 1531287650685304900) (lf 8657838145) (lf 98416625664012)) (node (node (lf 31338833158153) (lf 108856349261872) (lf 31338833158153) (lf 31338833158153)) (lf 12839492372788973043740) (lf 3227975) (lf 16576544816))) (node (node (node (lf 4764803079) (lf 882780298319200264) (lf 4764803079) (lf 4764803079)) (lf 68723570860085) (lf 136354878750920) (lf 1116999921246863400)) (node (node (lf 1261038684137005078) (lf 107760730013708) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 44535120437257) (lf 974951) (lf 963856091828633628)) (node (node (lf 999903581619609750) (lf 882790197950447642) (lf 999903581619609750) (lf 999903581619609750)) (lf 12618104419007622332438) (lf 3326221) (lf 87964353036302)) (node (node (lf 16040583343) (lf 108860241657904) (lf 16040583343) (lf 16040583343)) (lf 53332690001951) (lf 3178845) (lf 7986610236))) (node (node (node (lf 1188989886728962057) (lf 990866693402886152) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 17114341567) (lf 8523735143) (lf 900827140340645946)) (node (node (lf 32437673615379) (lf 87969520418830) (lf 32437673615379) (lf 32437673615379)) (lf 1794255) (lf 16980599003) (lf 1008911879311720512)) (node (node (lf 123705863938193) (lf 87969520549920) (lf 123705863938193) (lf 123705863938193)) (lf 16711950549) (lf 3211553) (lf 891797393312735258)) (node (node (lf 11363716799950966136882) (lf 999907975236206652) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 53332690051153) (lf 3506535) (lf 108857020432435))) (node (node (node (lf 9961593097067773902854) (lf 891797393312530444) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 12953518240) (lf 1007733) (lf 1008916280780783688)) (node (node (lf 51129505521691) (lf 5369200654) (lf 51129505521691) (lf 51129505521691)) (lf 7449731087) (lf 140203773386943) (lf 693629112828510216)) (node (node (lf 55528894308389) (lf 107756703416356) (lf 55528894308389) (lf 55528894308389)) (lf 6241869851) (lf 3473719) (lf 12013142052)) (node (node (lf 1466535) (lf 1071964470836330564) (lf 1466535) (lf 1466535)) (lf 7181492323) (lf 3219847) (lf 16576938064)))) (node (node (node (node (lf 1597575) (lf 720650712538939400) (lf 1597575) (lf 1597575)) (lf 12953526441) (lf 16040911047) (lf 900827138058944536)) (node (node (lf 954862087250788484) (lf 120952453464076) (lf 954862087250788484) (lf 954862087250788484)) (lf 98530627489893313900199942) (lf 7852564533) (lf 1135032463510175844)) (node (node (lf 52228882915343) (lf 720660611364814874) (lf 52228882915343) (lf 52228882915343)) (lf 14832804051) (lf 3514795) (lf 12012879884)) (node (node (lf 12416524425) (lf 130849266171952) (lf 12416524425) (lf 12416524425)) (lf 139103322218653) (lf 3178833) (lf 130849266098224))) (node (node (node (lf 4764917767) (lf 882780299124572168) (lf 4764917767) (lf 4764917767)) (lf 11658900736126696767516) (lf 136354744303784) (lf 900827139535339566)) (node (node (lf 10268893321) (lf 120952453726220) (lf 10268893321) (lf 10268893321)) (lf 13490512009) (lf 2023655) (lf 1144001176435408926)) (node (node (lf 53328528793629) (lf 999883785980477466) (lf 53328528793629) (lf 53328528793629)) (lf 14967038151) (lf 3260687) (lf 12012879886)) (node (node (lf 4362477609) (lf 8590590000) (lf 4362477609) (lf 4362477609)) (lf 105784551419033653416149022) (lf 3162463) (lf 8590426163))) (node (node (node (lf 7379382255801213173892) (lf 3221340172) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 17114325151) (lf 140203773452463) (lf 1135014320964337722)) (node (node (lf 85232590957988797898440714) (lf 120952453365774) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1679557) (lf 1144052860663316666) (lf 8265006121918684200988)) (node (node (lf 123708011454617) (lf 87969520648224) (lf 123708011454617) (lf 123708011454617)) (lf 16711950537) (lf 3309861) (lf 98417028497440)) (node (node (lf 466995) (lf 130849266335804) (lf 466995) (lf 466995)) (lf 53332689952801) (lf 3285391) (lf 990900781685899334))) (node (node (node (lf 1187976) (lf 87963346403340) (lf 1187976) (lf 1187976)) (lf 1630403) (lf 1007699) (lf 1135017070347386952)) (node (node (lf 33537319477261) (lf 990899676335603726) (lf 33537319477261) (lf 33537319477261)) (lf 130856783569094) (lf 1148553160883421374) (lf 74770817638408)) (node (node (lf 1315106070263562277) (lf 999906875724562468) (lf 1315106070263562277) (lf 1315106070263562277)) (lf 16846135515) (lf 3309885) (lf 12013535268)) (node (node (lf 2023615) (lf 1071964472044535876) (lf 2023615) (lf 2023615)) (lf 64328208785445) (lf 3383707) (lf 130853897240686)))) (node (node (node (node (lf 873787397950718084) (lf 999873890375467016) (lf 873787397950718084) (lf 873787397950718084)) (lf 16711622825) (lf 16711999717) (lf 878307491057238046)) (node (node (lf 5838675991) (lf 107756703416332) (lf 5838675991) (lf 5838675991)) (lf 8486466157489772093634) (lf 16712114357) (lf 1135043458626453624)) (node (node (lf 88521357615255) (lf 891797393312710682) (lf 88521357615255) (lf 88521357615255)) (lf 16443416773) (lf 3211529) (lf 108863664209932)) (node (node (lf 1532067) (lf 990899676335603760) (lf 1532067) (lf 1532067)) (lf 8265136760400524181660) (lf 3391829) (lf 12013535280))) (node (node (node (lf 13355786375) (lf 8191246156226359771144) (lf 13355786375) (lf 13355786375)) (lf 4362592315) (lf 2072805) (lf 900827139937992756)) (node (node (lf 12416458905) (lf 999920069864292364) (lf 12416458905) (lf 12416458905)) (lf 13490495625) (lf 1693419988264583224) (lf 864790094165835828)) (node (node (lf 10625756967207516225564) (lf 1071941382300352538) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9076798001593970114710) (lf 3408153) (lf 16576544782)) (node (node (lf 483379) (lf 122054381387824) (lf 483379) (lf 483379)) (lf 140202699579551) (lf 3514795) (lf 891820490371940420))) (node (node (node (lf 7379454317793767399556) (lf 5368823820) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 70922862567457) (lf 139654017433774) (lf 963877535526600768)) (node (node (lf 837756402579759250) (lf 107756703318030) (lf 837756402579759250) (lf 837756402579759250)) (lf 6376005711) (lf 14020102025499227619388) (lf 8265006138411358617658)) (node (node (lf 8265006124671624773784) (lf 891800692518862880) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1008923978503880856) (lf 3440943) (lf 87966299349024)) (node (node (lf 319511) (lf 130850474541116) (lf 319511) (lf 319511)) (lf 70925010313249) (lf 3391859) (lf 135802974634054))) (node (node (node (lf 1812127763) (lf 3221520396) (lf 1812127763) (lf 1812127763)) (lf 55531042054213) (lf 111830139851395718072385586) (lf 1135023667417153620)) (node (node (lf 10805813403) (lf 990900775847247886) (lf 10805813403) (lf 10805813403)) (lf 6107619411) (lf 8658083937) (lf 74772159815688)) (node (node (lf 15503532199) (lf 990900775847247908) (lf 15503532199) (lf 15503532199)) (lf 14967070875) (lf 3178821) (lf 135802839924784)) (node (node (lf 4362543157) (lf 108860241739846) (lf 4362543157) (lf 4362543157)) (lf 1603345245796859940) (lf 107213659177000) (lf 882780298318807048))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 74769206722568) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 4362543129) (lf 1071977664975962192) (lf 4362543129) (lf 4362543129)) (lf 16443547845) (lf 123158389719136)) (node (node (lf 10403111059) (lf 122052099211276) (lf 10403111059) (lf 10403111059)) (lf 7822338331541218279556) (lf 2056403) (lf 1144031966183538774)) (node (node (lf 1302559) (lf 130849266335758) (lf 1302559) (lf 1302559)) (lf 51132995625029) (lf 8658067521) (lf 98415418540040)) (node (node (lf 22542605918217) (lf 8590589988) (lf 22542605918217) (lf 22542605918217)) (lf 12839492374438441861204) (lf 3342661) (lf 5369126960))) (node (node (node (lf 1006706695) (lf 990866690986606600) (lf 1006706695) (lf 1006706695)) (lf 1126004372998078618) (lf 16711983273) (lf 1144021518340046878)) (node (node (lf 18143619768329) (lf 990899676335603724) (lf 18143619768329) (lf 18143619768329)) (lf 44535120453701) (lf 16443547829) (lf 837755302262030364)) (node (node (lf 999887088878043286) (lf 84667764539418) (lf 999887088878043286) (lf 999887088878043286)) (lf 1761367) (lf 3244301) (lf 12013535244)) (node (node (lf 61026184060943) (lf 990900775847247920) (lf 61026184060943) (lf 61026184060943)) (lf 1826911) (lf 3473751) (lf 108863664209980))) (node (node (node (lf 1188972293469052934) (lf 1071931485487497224) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 12953575611) (lf 7449960551) (lf 1135014320561684532)) (node (node (lf 101715631349897) (lf 84667764260878) (lf 101715631349897) (lf 101715631349897)) (lf 1679555) (lf 2056315) (lf 1035930178541109306)) (node (node (lf 123705863954577) (lf 87966299324448) (lf 123705863954577) (lf 123705863954577)) (lf 16711950551) (lf 3277083) (lf 84665818284058)) (node (node (lf 1466531) (lf 1071964470836232252) (lf 1466531) (lf 1466531)) (lf 9371954918370892693662) (lf 3408231) (lf 1071964475467087940))) (node (node (node (lf 17985282058) (lf 84664811470860) (lf 17985282058) (lf 17985282058)) (lf 106115624272032) (lf 8657707057) (lf 1135014321366990912)) (node (node (lf 1286173) (lf 130849266073614) (lf 1286173) (lf 1286173)) (lf 5302181903) (lf 70927023726687) (lf 135800423866400)) (node (node (lf 1368227) (lf 87969520812064) (lf 1368227) (lf 1368227)) (lf 1794139) (lf 3359031) (lf 107764152565796)) (node (node (lf 1515671) (lf 891820486949388356) (lf 1515671) (lf 1515671)) (lf 15101304993) (lf 3506553) (lf 130853897093200)))) (node (node (node (node (lf 1597573) (lf 74775380738056) (lf 1597573) (lf 1597573)) (node (lf 12953526453) (lf 130850474541136) (lf 12953526453) (lf 12953526453)) (lf 13208400242012120989734) (lf 138551552508028)) (node (node (lf 810733705035399300) (lf 107756703318028) (lf 810733705035399300) (lf 810733705035399300)) (lf 1630279) (lf 8121131093) (lf 1135030264486920288)) (node (node (lf 34636831121423) (lf 130850474541070) (lf 34636831121423) (lf 34636831121423)) (lf 14832804051) (lf 3162371) (lf 135800021008396)) (node (node (lf 31339370061833) (lf 5369200688) (lf 31339370061833) (lf 31339370061833)) (lf 12839492374438441811996) (lf 3162443) (lf 120952453488688))) (node (node (node (lf 1543626759) (lf 74772159889416) (lf 1543626759) (lf 1543626759)) (lf 11658630518499585720348) (lf 136354878750888) (lf 1135014319756378152)) (node (node (lf 1261038683667218440) (lf 108857020432396) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 13490512069) (lf 974935) (lf 1008892088102420508)) (node (node (lf 999903581552459926) (lf 891797393983979546) (lf 999903581552459926) (lf 999903581552459926)) (lf 12618104422856248573974) (lf 3162383) (lf 3422846990)) (node (node (lf 130854635823270) (lf 120952453726256) (lf 130854635823270) (lf 130854635823270)) (lf 69825498701855) (lf 3195229) (lf 16576544828))) (node (node (node (lf 92919001325703) (lf 999873892657643528) (lf 92919001325703) (lf 92919001325703)) (lf 12819325087) (lf 7449927727) (lf 963877535123947578)) (node (node (lf 85231410240267290920763402) (lf 107756703219726) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1794243) (lf 16980598971) (lf 1026926277821235264)) (node (node (lf 123708011454621) (lf 882793492458733600) (lf 123708011454621) (lf 123708011454621)) (lf 15101239449) (lf 3277089) (lf 891811142845382682)) (node (node (lf 11363716797751741530148) (lf 108860241657916) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 70925010329693) (lf 3539303) (lf 108863664291910))) (node (node (node (lf 9961593105863866925062) (lf 84667764260876) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 565315) (lf 958563) (lf 1026930679290298440)) (node (node (lf 33537051025421) (lf 8590426126) (lf 33537051025421) (lf 33537051025421)) (lf 14966972615) (lf 1148555360443678942) (lf 720650710592782344)) (node (node (lf 1315079681179164706) (lf 5369200676) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 6376087579) (lf 3506487) (lf 7986610212)) (node (node (lf 1466519) (lf 107760730112068) (lf 1466519) (lf 1466519)) (lf 1035953273856082082) (lf 3375485) (lf 999920069864292403)))) (node (node (node (node (lf 1335443) (lf 891787497707962376) (lf 1335443) (lf 1335443)) (lf 12953526425) (lf 16040911015) (lf 1135014318682636312)) (node (node (lf 954862087519223940) (lf 122052099309580) (lf 954862087519223940) (lf 954862087519223940)) (lf 98531217785703672605851654) (lf 16980582645) (lf 1144039662764933220)) (node (node (lf 52228882882575) (lf 84667764342810) (lf 52228882882575) (lf 52228882882575)) (lf 14832804037) (lf 3547567) (lf 7986348044)) (node (node (lf 101166412513416) (lf 8590426160) (lf 101166412513416) (lf 101166412513416)) (lf 139103053717661) (lf 3211601) (lf 130853897093168))) (node (node (node (lf 4765048839) (lf 882780302345797640) (lf 4765048839) (lf 4765048839)) (lf 11658900734477227950108) (lf 7449960547) (lf 1116999921649516590)) (node (node (lf 1253527) (lf 122052099571724) (lf 1253527) (lf 1253527)) (lf 13490512009) (lf 2023639) (lf 783718703803252776)) (node (node (lf 53328528793625) (lf 1071941381092147226) (lf 53328528793625) (lf 53328528793625)) (lf 14967038103) (lf 3326223) (lf 4026949646)) (node (node (lf 1369129474381430824) (lf 1071977664975962160) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 105785658228184424664121374) (lf 3277151) (lf 12013535292))) (node (node (node (lf 7379454313395251101828) (lf 4026646540) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1581121) (lf 139654017630414) (lf 1144021520219095098)) (node (node (lf 85232590957989897410068490) (lf 122052099211278) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1810637) (lf 2072701) (lf 9150449837458353291292)) (node (node (lf 123708011454609) (lf 882793493264105504) (lf 123708011454609) (lf 123708011454609)) (lf 15101141145) (lf 3375401) (lf 87964957171744)) (node (node (lf 466967) (lf 8590590012) (lf 466967) (lf 466967)) (lf 70925010329633) (lf 3375473) (lf 999907975236206643))) (node (node (node (lf 1310865) (lf 87964151709708) (lf 1310865) (lf 1310865)) (lf 1728707) (lf 1007667) (lf 1144024269602144328)) (node (node (lf 51129505521677) (lf 999906875724562446) (lf 51129505521677) (lf 51129505521677)) (lf 6510223433) (lf 9408965512754617893054) (lf 882803942382665736)) (node (node (lf 3154452519) (lf 1071964470836232228) (lf 3154452519) (lf 3154452519)) (lf 14832853147) (lf 3350935) (lf 12012978224)) (node (node (lf 1368215) (lf 990900775847329862) (lf 1368215) (lf 1368215)) (lf 1603345245797105732) (lf 107212585435160) (lf 74767730311176)))) (node (node (node (node (lf 1122437) (lf 74770817613832) (lf 1122437) (lf 1122437)) (lf 1531963) (lf 15504023721) (lf 963877533244899358)) (node (node (lf 5838725143) (lf 5369200652) (lf 5838725143) (lf 5838725143)) (lf 7896134315035445444742) (lf 16980549861) (lf 1144050657881211000)) (node (node (lf 122606352326811) (lf 84667764441114) (lf 122606352326811) (lf 122606352326811)) (lf 1745093) (lf 3227913) (lf 135802974158860)) (node (node (lf 12483674274) (lf 999906875724562480) (lf 12483674274) (lf 12483674274)) (lf 9298167940976811344028) (lf 3490133) (lf 8590909488))) (node (node (node (lf 13355901063) (lf 8781541966586139164680) (lf 13355901063) (lf 13355901063)) (lf 4362592287) (lf 1876173) (lf 954870335466537012)) (node (node (lf 1319065) (lf 120954869743628) (lf 1319065) (lf 1319065)) (lf 1646729) (lf 1693423836756623416) (lf 1008905282241953844)) (node (node (lf 10625756967207516209176) (lf 87966299226144) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 15101255893) (lf 3490073) (lf 120952453488654)) (node (node (lf 417827) (lf 130850474541104) (lf 417827) (lf 417827)) (lf 9371954918371161194702) (lf 3375461) (lf 107764152664132))) (node (node (node (lf 106507) (lf 120952453185548) (lf 106507) (lf 106507)) (lf 70922862469153) (lf 1144045712428351662) (lf 1008913531800387648)) (node (node (lf 981871590655615122) (lf 108856349163534) (lf 981871590655615122) (lf 981871590655615122)) (lf 7449747535) (lf 16980599005) (lf 8265096213702441074752)) (node (node (lf 8265006124671624741008) (lf 891800695740088352) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1117015867253227672) (lf 3178801) (lf 990879885126164512)) (node (node (lf 93696104730989123072213014) (lf 891820483728162884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010214945) (lf 3252619) (lf 120958292295760))) (node (node (node (lf 10109185075051814371347) (lf 107756703219724) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1459212463588810818) (lf 2056437) (lf 1144030866671910996)) (node (node (lf 121506840682651) (lf 999907975236206606) (lf 121506840682651) (lf 121506840682651)) (lf 14430150867) (lf 8658083905) (lf 98415418146824)) (node (node (lf 11745419427) (lf 108860241657892) (lf 11745419427) (lf 11745419427)) (lf 14698569883) (lf 3195205) (lf 108856349188144)) (node (node (lf 3825639465) (lf 990900778263347270) (lf 3825639465) (lf 3825639465)) (lf 1876195) (lf 107215269789760) (lf 74772159496200))))))
set_option maxRecDepth 524288 in
private def p17599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb406a4a37822a28da063c369071102e606380b895b30a945294ad7905e17040344ac180420c7c5604ad58b162b4e292806895a312842714acf854a2a62566c52f00d92b2e008805495930bcc0c58a270096272c1528335094b105414e431185120a1c18884a50802122a514c2f314512b1e1b3836905a20bcc4e94ac5863e0a1a561c1a100dd2b0615d8286957f00f400e4a99866a0a72541c027145529e615f836488bf03f451d43c388be0f0c2048327053529de182809084db03f42f2426184da0982533c2b90509294651d8926946f03f44934a1785e22a0a2fac82f017b009c03640b3816602f40fc45f188220fba2f6c57b139517ae013806e8bcb020c04845df834e286a2e9c1150b521746000806c8543105415045c1804e148c297806e8b7b0bbc1b88a5080cb017c03245b9803e29da2dac2f3153116a60318a66878f12b41e3457b85de28da207c4ad081d102e256840a881b12b4206427f84de09fa141c26f05050a061378280865712bc19544bf895e285a255c4ab097d12f625584bc865b12bc196429b84e20a6a06bc06301ad033e03180ce81ab018c06a40d380c6034a149c27105250a661388298852f09c414b40d180c60342038c06100e1073e0dd81ce80d70184035406d80c201b214ac271052901a602f80688aef0bc453c45418af6150229cc5e50a7115262bb85488a6f15dc29b42c38bda0b0a003c5ed000d167e2de85a88b2316f42cf447d8be211f203fc5f100fd163e2f885c0887717d421d45758b7215d2289c5df0a2516362ef858c8ad717ac2b5450f8bd6143a2b7c5eb0b6910ee2e8843a8adb174c21d42c38b220b0a2b5c58f0585077e2b781de8ad315b40ef45398ad6077a288c56903bd01fe29c807e800f144400345138a26001a287c50f000d286e1738061143528fe0108288947312cc51f45d5896628e214ec275053913de25984f689e312cc278430384ee0c0a143c273050d13d625984f4883712d420d42a384ea0a8a14fc275053d0fbe13c83ee850b09cc142428d84e60a32145c27305150a261398288867b12dc19e45b78baa16da0cec017033a038a55ec57f0a390dd617882d086e70dd41b94a6184ea0abc5304abb950e249a55cc2ef14a1101e200840709152ade13982b914c12ad6030851d0a62012403680a51567041c0ad4ab1807200ec0fc4aaf83be15ac2f2855d035114862bb8520955b09cc5304aab81fe15e202ec11513a5016e02d800900b92aa6108808e86e70dcc2454aa7857e0152550c19503f124ee49d80f5154124ee43c80ef122515c60ef857b0ae115162f6854484370d9421a821b085922f628e85258bda14922d8c27705a1089e0e282268b0716c42ea858290e324ec45e80f310e124ee07780fb12752a9626884f2951b13141b24a8581e22a1449345dd87c60dc454645c98bca172223ec5dd08f92a8e12d8966954303ac43742bd84e60af453045a58bca16922a8c5770aa12a7e12c813c953b0dec1684a9b82060e7254cc4ed07892a5e13c848a952b0dc416843cf879e0e2a0bac1cb02e92a4e009819e95230c141c64a8f86fa03922b9c5d50ae514b62bb852c8a9f17542a745af8bda16ba546c31b07392a2e0cf801b05a12a2604f848e950f020c2bc4a8581060df406f4a83882a116a2a3c5d50a8d2a0605f831f012129fe05f831f0106008c0484a7d8392071c00e4a7b831605ba53cc41505620a822b0c5b90ac129de0ca80c100b1298601182d314c1285616b82d0878f05e450a43c3878e0b341e14567896609442b344f3896613ca53ac87701e22522097c1e703c604ba2c9c593058529ce2bf859694e3019c17c8a6f8a5a15dc2cd4a6d849a0992535c0670a4e012c28fc5df0a3d29a607b892094cf0dbc08a80d094cb053c1344a6394ba019a2bfc5ed0afd298618b828694bf150c291406580ca09fc52ec52d0aee161a52dc58d0bbe14ca52cc4ad1429295e061805494ab0ffc2454a5381920152528c3350781176e064815c8b430c3c2454565817e023a2adc25308b5123e255848f142e12f42ad85a08a2f145c2b241cd83760732277c4b3099613ba2cec5f10b39156e2fa85e08257176c2ad4127824e07cc095454d8a4a17b42a64a4f8946138a526c24d04d5292e2d385cb8bb6172a524ca410a75158e2f885628acf134c27945198a32159c0ef45598bca15622e2c5f50b89287605681df143a14ea523c2bf0192016237dc2a70df514fe05181f88a2b145429f4a45838a12cc269848a83a7070c0e94a4381860162520c5f50b4128fe26584f082c30f9c05f810302c115e61bb80de84db077c50e857884d309b40f18268947b047c51dc08301bd28e612684f2946f0cd414f45818bbe16020f8c1f104c90cbe257832e854309d4150421b843605f251ac529146717542d843018602122a518c169091528be05d808e8b0b16142aac5b90aa928b61bc848a9457069c0374a2986fa0b422a9c55300cf017c0334a27831628961548a23805a012a037c06100dd288610b826a943f0cac23e85a30be217722c4c5eb0b1128762fa8566943700cc037445584aa132c22a4a198a4614be2f5852e817302e40fc45438bd6150a2a9c1710a4e177c2a94a1785f60caa22ac4b3077613ca0bec4b502fa07e2113c25109a6089a0c1c4b308aa060c20d4a1587d6103225dc4ab0975) (ReplayFast.packedGroup 6 0x9c07b87a90f5a0a94024804b014e02a4528807387460b9c50d829500da05dc08781370ae216ac19584bf06d60e22035c05d12a6227c41780270112274407b80690a4614bc1d189d30a4e147c2a180730f521eb4493810506da042457c80d30bf2034403589cb043e01f40d08241066a1ab419785ab02760a942bc413b8092012c05481770ae100c601e857b13a60bac08883d106d20e8c1da83b700e204ec09e8389006200bc122820705f615c42d5832c8af32a4c2bd40c181822ac2254c09503a6065403b805a8833088c558433b844608942784303818a02dc0fc41698ae216aa049c01d06ee020c0718579049e0c9413a81688113017416b808901ce227c4a980e9124e0ddc0418579064a038c127809282d32854575816905de122c096831506760c0a049c31b073a0f8409681e7016e074c0494089913e017403485230a5e02244e584a9083216a40128027105e2bfe00f8afd81862b8603b80548b530b5c13a8ae10b5201b21bac27506e92bbe1d1813b1577153c29a4a5d880a0a1220cc05d12a6042420c8aba8bcb030c2f24a43803e290a4eac1010bc9263e02081f88bdb0bb420a89d487470bac088806c811301744a9889f15de270c57c892701120e8c154882f09c3020c00f831b018602421d1c2e7006617b402e895315f2249c1bb82d70f561ebc140827f07e20c141d1839d09c2137c4c785330b1a0a5414b83270812020c1818a5c931f01744a9806d02220f844e945ed8bda15f2044c05d12a62be4493803305ce1eac3d780e700d2148c293852f0b02286c036811113a6022457e89d5034e263a57ec2d705e628a41ffc2790b6102261f0837705ae0fc420183ff05060c141cd84df0916022457dc33106052be601982e715ef04240748af580da2bce50c806895df2ab4254c2b309510c9616b84e1064a0e8a55dc05d12a6041c0848aba8b530b6416844a9913e0b5c152805d12a61eac3d789cb05ce00cc25482b9138616a429885330a4a15fc2c6806904fe0a0414a829701d20c141f883270812249c1bb808307460c0c27084df14bb0fbc24544a9939600cc173889f00ba254c07380690a4614bc254806c94a30acc4e54a3f804e01224b7ca5d00d117b629785a980ba254c570806d020e042452844a9821210660808926862f1054218405d862e032402e42a388320a8a02ec8ed062e017425481950b5200440048a848b53227c18b8aef0952019c2918543032a017400f896f13a22a1400b801900f6020c493836d01e203542d4821f13a617b42978a1b0342067a4b7c317113e12a403385230a5e14ac2aa8195030a0c6c16b896f00ba02640e581d302de13840018ae107450fbe0b483ee89530c5c577889f147e270c02e80670a4e160400f805900220244047830509520a0c0e983f1042610d2578c3c314352bbe15f831695cf023c2548090959f09241324ac786360262561c06714bb29741404a85811e024425481d295030a5c0d0840908b51aae26b838682eb0c1413e817501310c5e540882f113e23b418b89d115ce272c4c78075159e017435583c301e2249c417802700ba2a0c56389d5150a0bc420a89d308b60bac5614aed892e138a575c381044a038a574c2eb0bd52b9e417896f131e019c293851f144e2b964e18ae385aa2b7a18bc89f11da20bc18b898f15c62b3e03385230a5e2a0c56789d50342285a571c96f131e062c13a80270096146c2978a8315c227541788a1495c30dc41bb89d3124e07f617581fc959f2a0c2f589d505b20bac20a8acf13a50c5e44f8a81105e272c18b898f12de2b760c5849b14450c5e16b82a91386101418b828494b70a5c52d8a1a95030acc54040998132002c0494ad7831629aa563c107023e2b1c2fa4ac9809622f40344ac785d6274a1bfc37f09150fe62e3858f07f116c616b844306e7138426f83730b62122a2d0c2d708060ffc1b983a1073a137c2d04a81939620bc44f82b9138625bc4c78a37944e126e45e8066878714c4150c52500cd09860118a8083fb0454036405d958e017401e8ac911da07f44ea823f85e20a820fecac701ce227c034852300ba25bc564803d0a5e14ac2aa856102621ea43d682ed078605244c781a700e201bc0018031005e07f40c2801f00b107f60db816f08c608fc0fe826087872b1c05d8ac700ba00f45648ad680bb272c4768ac7113e039c03480c90a46162429787ab0f5e0b9c019898f00da286c08381a1034e275415f805d029a28dc4e982f30786116c274840908220a6c193835d06c60f0424d8300946f039c44f80690a4614bc1738033146e01b202ec98f01ce227c03485230a5e286c0d389d503422b1c1738033057e01b4064805b032a017456bc01f00a901763d587af00262ac40cf82510446117449382f300b928fe16a8405147d2b2615a8ac7905e227c4c7896f158e272c07380690a4e147c291852f11da009c54189d505e22b744e18ac913a61054175845b03422b5a56ec82f113e039c4c780690a4e147c4b7818b11da009c02582a50a4614bc54189d5158e272c16a84050aee00241444ac781ce01a42948a330a4e147c291852f0316289c51189c3054a09cc16a8405050a0c1418b89d1158e275454188ec958f2b1c56e844289ef094426984f694ab100c52a45698b9615a256fc405063e0a1256ec4d707192a0e1768a8295b7)) (q (ReplayFast.packedGroup 6 0xbcc2f688ef139e0b8454043ff932e23bc150859708ca27743db858b0a620ffc4aa87b510620b8457789cf0066254c585806d075a276a450c06711411eee3da805d10610ffe1ff89d915a61eec2cb4ad387fe27645c089268f77228407b8ad287ff265c150859707fe1ede23289dd0f6a20c417c82db15de273a1ffc8a108ca27745c489c90f761edc1e58b4916f2276c179837105ae1eec3db83fe85430a844504b898f6a0af44184b4388ca265a3dac8a116fa27243da82ad13ad1ed63da89d6809b22f40264ab5804e2ad23dacb870f6a23ba3dcc2dd079a0be23dacb7d13921ed43dc82e105f20b845a18066970f0a842cb4b85866a0acc2524b7985ba2de25c1c02707452a5e13b8a9697030b844774b7f84e20da4171856a96fb1014533c31f14cd28ae1be8a2a94cf0b54533495386e20f8c1798b108b0f0b844a989268a4315f42c3852f0a4201bc0d8804a82e305c41404b7b807a294a5bcc3d505f12dde1548b0a96a7044417583d106d22d4a5bac08301c92dce19a835c96e30b844934b6f85d601b206ec08301b92db619b83c0839b12540e64b6b875a02c25b4c04503212d9e1078b658946074a27ac25309e92d8e1708acd959a01a25b0c9d100cd2d3e1b68b1d169d2b260138ac896bf092c1334213842612740e94b5d85ce2a022b9c5730a512d6e279845696b3181c00e4b57843229b252bc01f14ad2d4e5a983b48b7714dc2dd402b805200aa595c2eb16552a5613a8a9496a3096c5a84a9985de2a621dfc335077d15e619a837d002215e2017c02f021a01b25aac0c300b528f651e804896a716ec29b806c96a3136411a411d810e047406f4b4f81e203425a6ca3500d12a9e16d8aa6804300841454b4b82222ca2087c10f01792d261f885a101ce25ba588c2e716212a9616b8a3b154a0b42540c0330a5e1624540806e968f0db407680d0968b0ab413f45f586d215bc29783d10746044401285f4962316242978033161601b41938b109687149c28f85230a5e009c0368b23026e2cf25a0c02d052d2c3e13a82af0af5263e587806883af080405640b1813e12fa055c0b103ae02aa151c041054500fe01f898e967f174c29143bf86e20bbc1df4a79819229e259ec2ad004e0b8429185270a5e147c037806d00962c8c04d824302ee082450e4b3b81de174a59cc02d05520122015c02b0a312cde00b800d01290c2e17d830a966b03a403444a585e21292599c16d04712cc615682f8851b0b4c010828c965f0b9c5854b2d85c20be2595c11501790eee1dd825509e92ca60138a3d00952c9e1d6806a964b032403a4b23855a0122590c2e100dd2c7e0d581ad03f10fbe200841107dd174e2a1852f05d6174a1afc4b709620d7a58ec5470a5201a258dc9eb022a23ca58cca6304fd2c5e25a84b308ad2c56013804a96272ac402c4acd804e2b342914b11820e0f02587ca3507112c361b482dd05850e960198296873f0e7c16483a4961700cc14a4ab387962aca2c1c27f0b060e22584c2a7124d2c1e0168294897703c4034448d891a12ea582c4cb16070ee42ea4471813a0804056853b0a7a29042b1832b08e207320bfc01d14fa05fc0fc44cd899a0b42580c02301a70abc0694aef856e00f411f4aeb854e0be2572c49109792b160a782669583132c27943cf86d20f3a51dc37105e60b422f9c3cd06d20eca2acc5590be51696019806c88f317242d2840d08f20caa1ffc3ff05a1093e1278a3a954f00b4137851d0b16165c024829505f2029c1ea813900d20194293806b0b02124c1404aa181fe0ddc1ce4a9394a229bc4934a5181ee01a251ecacd0a3528ae07e8a3c93a712c421749d18a26149a4e5cacd0b29270e29b859a92a7165429780bc924f0f6c17c45118a42166a03fc00700fe1442417c2e1105d23b62c6859891d729bc034489f86da0b0a417c2db11d5157e297855e8f5f004402c458581862a9a0b8c58502e11eb61bd8379080d1eae01982e700d90ce619c829e8d5b0afc02d45f5876a0c9c14f45ef834e01c22f6c03d04ea0ad42bd45ab85da28aa2acc559032116a6159823e8b4709d4159857a89e30c1413f44d389a60944278457981ca0cec1e4424f849e038a26ec11107a22bba254c0c7074614dc2d94419821202f21b5c3e1073509160c98aa084830dc450a420784fa19820e8c37107c20e72063c3d1018d04ee080808301c500c601888ec811317bc26e407d82160dbc068407385c601ae17d832b061616742d1405d85aa2b02018c89f0112274402e895301ee01a42948a330a9e148c2b7852f00d61ea43d682bf00e6272c13a803080e7227c04489d100d60afc02e895301ee01a4291852f0f561ebc173803315f201b41d18927020e274c1be801f0186020c06980e513862b8403983f1083213140ca843480e7227c04489d100ba254c07b80690a4e1604141830500d601743d587af003e020c04a8ae104462ac40e884a880d701744a9889f105e009c04489d101ee01a4291852f0746274c2948a330a4e147c2c4806b00fa01cc4e5827505de0cd42bd829d002204ec08385ed0be904ee19a82ef06fa03941e4825109a610542784073913e02244e8882f00ba254c07b80690a4614bc2c485270a3e14a4519807d0f521eb403982a915c901ce013804b0092009c173806d021a02a403940d385aa2b1203ec05d12a6) (ReplayFast.packedGroup 6 0x151a026c18b009a019a070c0ff01c10e7e1f3831b073d1cce05f83e702060e7c0ae8b6701311c0e05f831b0e0501f60748b1d01d201f2382c0c30e091cbe0e281c7033d1cb626283628e57091405c805a8e0b0c6c1b24703820602422c8c02d0b21169604e806a8b231694025430b861616441e346fd898a07e237cc09d097d169658382970f6e02742d246f589620d8a378cb6501311bbe08388ee8ddb2cdc0cf46eb86120c1c50f46e78b3e0caa044c313011117d6198848a8bcb042c1b783b68bbb14445984089810a02222d2c4bf14960f1a2c9c18907f30fac1fc840c8b2316442e64087810e00722bdc1c90386025205ac01f016a02040484573848a156615f8a42814702d404080a28a8f097c1eb813c81c30ddc070452d86fa2dd2289c0f5027904ee1bb813a89b70f74253c25d02790e2e1b680f1071511ce1e683d9109d0e3e1728b0686cf0d9c5bc42c185ba0dbc2b5422f87160e3c160827d05f1001e28980670a5615d42aa800708e61cb40de81bb0e5e1cdc45086eb094e136c11744a781f603bc39f84a70e5511ce289800708e61cda289c0070e65138623382a089b7096c3a044a781fe138223bc9cf060a263a1bfc38106fd11ce3dd857300cd0f8e25381d2874b12d44e94379841e2d7a188cb7f0b2908de1408a730f7108ce15c8310846303c45a741d985d62d2a0eac2db161105ce1738b7681af083c56240d585ce0e92049c20315c902261bc8afa800f0f8c16b800704de01840e081bf01ae022403382330a46143c01386f10dda0ddc1ba879508ca1bf2044c04301ae0f8c06a8007011209bc03081c1037e06ec033852b0a4615542ba850f004a0754049877f0ed205cc1f882d7037a06ec118844283ab075423b81d908e606f40df81bb01ea1eec11b822f0eca09740b7855909b5024e15b801f0b72024c08180bb00b22a140c2808302de1d12049c27503721b9c3a181010106024a118c4d70fb2096c11843e381aa001c044826f00c207040df87530f1e019c29585230aea143c3dd8033004e1d7c3e985850e050d9e5398280846709bc03081c1037e1be40138b6081af09bc03081c1037e00cc5b040d58dde009c37a80890f62001c3a580cf82021382003c1c1037a033c07780070f6604541b780d70a8e14a403340078112033c07787b105ae039c2ee8006819f02241378061038206f43f28069004e148c2a185d301aa0d9c06782330fde0b5c3f183750f2a11843f84233811211ec2f68702819f07040de80690a46150c06a8367019e041c2e9852b0aea018413787e5004e00cc003808903761e943e986f90fae0b5c1f180bb020605741d0825709ae08ca003c1c1037a144c003810900d2297c0674007800e1d72289c0e901de1d5a003c007011207040de80690a46150c2e980cf02121d7c3b0875b08f70bbc13a824083b709240d74007837e018413781c10066001c2c585130a66143c2ca857d05ce02240ed8473054e169413f8b2d164e0a521dac36907690226044852d04de018423d87cd006615ea23dc0c30fe61d4400f803d056a161457040898a5a11ec3f980890f2a164c232877e8b2700f415a80c3003e015403b858508ca1d1a2c2c03d056a030c00f808301fa2b9c04785b903a515ee3d487e48a5b14b4044879504de15ec37e808908ca1e522bdc061038206fc0138a830a2614ca296c7870bea1bc221dc01f0b0902263f989970af611ec0448aef0e9902264cb847b0af60184044843b04de009401e87e501ee1d6a23dc2e104de01840e081bf00660a9c28787e50afa165413f838505f110ee2bd801f0bca2bf2044c57b132e0b842f2844504de018423b847308f6273c51583050dde0094019870500ce14a42968a3310620f341b483870b260e24233843b01f60222418c23f0fad1c1611f877e8ddf09bc418457b932e17d43f9857b13921bb22fac2e104de01840e081bf004e143c3f2857d0b2a17d22bdc99705c209bc03081c1037e15ec28787e50afa165407b86ef0beb2d141c28b308af7265c17085e5004a00cc01386f90dde09d41788a510af6148c2fa870493931794137806113a203ec4e487e493a3265c2f289c9145609bc03081c1037e143c2ca86f50f660ab43dc49c9804a00cc013823f0df1265e3d485e504de01843f28025006608fc3e647f381e212ec52f89968bcb1fcc4e880fb01e2039c152826f00c207040df89d913b609fc1828385165a165c00380331392007c2f249db80c207040df857d0a1e00cc15a87a493b31fcc3d4c0fb0f5127461378061038206fc4e88b6093af148c03349d18066009c15986f88fe70a9413780610fe61f9403480270a46149437e85430b2e0b843dc8927132e1c143778a2b0dd91fce3f982a513a22944292859716e20ad43e649d1854a09bc0328069060a148c2a189971392273c15a875a939f007c05d826c93930ad43a64997838206f456d47f384de018401987e5838206fc4e880688ab7156c22b47958fca1fcc3ca495587c60e720b9c1bf037605ca3f9c4670fe5254e137806491df040454348a1837e06ec53d483180c207040df8b608f7706f40dd80f504b208ba3dbc02d16451ed616d82ab16810dae1b8836a87ff007c52942a193ae0a843da88310f76272415389cf15de2d0c4ee42a18542165c3da8831132e11944ee88a10a460ffc4ec87b913b6))) (q (q (ReplayFast.packedGroup 6 0xddc080839c85fb0584081806516ce0e7a172c3050d550aee2dd83b2845f151429785d0839b09bc02f836d03990886298858b089d07be19187e2839b15ac0e4c5230975071e08487aa83730c7c15d83610042109c02d41af843a00fa09cc2e116c604cc09c8b2c82e30aac16d8a928277009c5b740d18d7206cc35b4079848e1352032c103017e2b1a015c54501a100a609d802900561dec397871b00ca0bf41cc406580ce148c29781a103da07ac39c81af1436120a015c02902761c6c014813b0ece00ac3bd404d85c217aa015c0670a4e147c23287c70056013437b818b162a1ce2026c0670a4a165c3e187b90f8a0bcc291873905c217b454087bc805701e40e181c9020600ac00f8a2e8057070c37b804d014a2b1a014c065038e08bc23384650eea1c9c0c58079017e0ab409881c300ce28dc0268b1914d614ac2918305000600a42aa8543013205c40b781d701ce040c07e82010a7614f42b181cd03de00040dc86e90faa1d3c015822115b508be1568079017e04c40e1822f0e2a1e040338b1905b60b9429185270a4a0c142c4851f0b02165c04c8281020616443dc879085fb119c23281ef891207ac0f787f4845f12240f5879d08c21e5c0f7c2f1082a2e145ad41c78de6119c3834065803e0192094c2d71475019603c80bb0af60c140e481c3011e03f408180e700ca0a9c09480690a4e14a429285811466165c14181c715de1e9c3ea822f0fb5071e0f681eb021504a6094871c80cb09bc03287250e1a0db42c183d90e4d071615f835c8277008c03c80bf0751042e0d7872e81b70b54202844280f301e4270859b03da07ac0f081ef038a036c07a80eb01f21c3c09d872481b701e42cd825903d6078413180db00ee152206dc10b01b601e42cd8259038e07140cf81a103d6078413184d7087a01e40e180770d7a1b3c17e80690e221c240b68a1b0abe06da17ec52b0a4615842ba852f036e2ccc3af410b81b601e42cd8259038e07140cf81a103d6078413181c30e3a1dac07a80690a5615840db818500ee152429b843d0d9d036e03c859b04b209d40e381c5033e07ac0f0826303da070c03b81af0a921af436182f1087a110411582d10d9e0bf41c88105021628a406d81970d6214dc39881110ee11a9615687b28b3701e423387628a9307140e186bd0d8608b436845378d7205b435e448395de1ef2223c1070a590ea618f857a87330e3c37b82ab0f790e3e15686fa86570b5c1ba428d87d20d72094c1c7039209d455f4079871e1e4c16e828d079601e413a810b0de604a453e80230e2a20c43bd41298eaa01e408586f3071e1e4c16e828d0796009439a83a30a6214bc292859516621dec59682a5155a1e445288714821709d40e381c9003e2afa03cc78100f20aac15383990de501e61c787930eaa070c0e480790de6007c08587910f720cac0618597060a023c2d780e7018d042e18d832a80f30e3c3c98755091207ac0f081ef038a010c1d4879102761d24094810b04d61e7427980790d6213fc35a43a9871e1e4c16e84470ea90e3e1c786f307521e04155853687531d5424187910e6a0ea4170844795261c521d4c79d054a2a6420a8446871f0e3c1d4853785b6120c3c887550e6a249c2cd81c5039214dc2a485d10f561d240838a8e89070f84146444788c21e5a1d4c2a7073301743bd432b803e030c2bd42d9807a295a146c1eb03c209ac3bb8755051a0cac16c86cc871f17b43c0432b8eaa09743ce42fd838a070c35386a504521aa2146c755051a0b661ef879c851b1ddc0f581e104c61d542448483038a070c3ce825d0db61b7432f822b045a1b5437184e307320e5c21e871500f20e4414686df0dc20b443bd827d05b229c2172c05f055600b4172827114d6019c29185270a4a162428f85970f6a0e3c02482f9088e0274104856b015a0bf41d4853b14820caa450c2b90515112623088ac876f0f1419f83c886df087c07242c185aa0ae452e407d81de01a2002c36f021603a402f82e900fa01a400285230ade0b0422483b68e1f1c3c38681f883a30b5c0e847578eae0752042c315010a0242427c2d71535174608485d1168d212e23082a083030b6c575417f82fe06040fc4831970e2cc23f9c0f10ba51ec610480270bd601b40bb87b08fe30acc3e9447388e6212c1e9884c8fdf005c0068b370292025a3f2c3d314e11f8e1b8810312a91f6607d8b4d079d1f5e2238590845f0f6426c822e879f13641e747d387ca2dca3d2c0670a4e160414085250b2e148c2c4852f16321e9459647bb8a5e16243d247b380ce1d4c59e47b18136090c50e416782ce067a3d4c08301fa023a3d2c44f0ed11d161708133166204d609a813982721d123c7c3d905411dfe08887aa8183015c060805a8ed3035459787ab143605ec52c8a4b16d51d96126845c8ec30afc5aa475f8e62286c3b5475d842602523adcb710eaf29bc528444f9436113c06a475380ce14942cb85230a5e0b843a080bd026e2cb2099c2e10b2e16542cc85250a5e147c03480bd026628fa3a8c75113fa0aa44244751854e0ab4420474d8f9e0aa437f474b8026003402a474782460f023a2c0271479116625984588e87131401f46f1817e040c18d86f1073d0c5e15983168e83019c45e8a3e8e7f0c14136473783422ba44c1437f86fe0392062c0c506420d922a3c0e90216) (ReplayFast.packedGroup 6 0xb74538405191b60084120898d010a00c2027c021009e262c06989410ef21ddc120808b1319013e018804f05c2236a027c021103e034c4a08a2b123207bc4c8888d097614942cb82af0a8a2632010c05d111a034c4a080210bda07244c640218042034c4a0806501921ab2010c2bf00ca008406983ff1281008646d803d131a00244468021131600c406c87a48043014401c803d0012008419e82ff05aa0a1a010c31f00a2013c010842706c104e602d839d1552158a06cc0d31282019415282a716f62632069c88d11b605c44c58139131a090406980d9132105c615c80d3155a264209cc0d3132204e4530898a827304e440f82b502e104e601882ad027222320b8c06505b1034e01888db01a60a941108b7081a70ea44c583e3103e008c446817101a626321f1c3a91316008c03280c300b60e740ca831f14ce0f8c04a40c1848a03021d4c3a9131a1d5c44643a985c20f6c032822116622dc440f82a505b108862cb852514a22232032c88d006201d4032898d007a16a4425899480cb236c01885ef13160a9c03285230a4e14942c485810b2e088413f8281030214bc3b440658bde262c0328991054e01dc3ab8075097601a448c80e70752273c0fb84f08bdf017403a454585561512032c06500e9036657c80d880cb0194018458396fa262a032c077156e262c46d82d700ca02d427041c9931628ac0e440d9819e2462032c085057e26341538033098601944a0408581b2207c01e808500ee10ea06cc2d70b0603642704583804e0ab4261894107ce160c1828b450b0216642f78b2c8b070ab401384c312820b5c5508919022a17bc2cd406587ce01920e4c031054e00c448c81c9060a254c078858283932464359899101e2072446d46b3851e20bc16b87e309c21f9415046af820e117a1cfc3c3074504e601886af1322236c09c810702120e7a357c75b11b5160e18d8990873f23bc48c4241903e160c4468b8709360aa4120803107062b0c01682a900920b6c17c839f0a4e019a1cfc2db055216042c6839f160e124c04e85ef00d5090601882a91322223437082a905b613845158919097603c41204583903e250401882a9111a1adc29280690e8a236a209c03305ce160a059c0b30e59098e088848283ef0b842be85810a5e16242cc87ab165e0eb417c40d183ce07dc131819701a10dee0058011048e091402c406581920c6c032821306c90986148883e845f045459441c584e61eb4168410385c208bc5b8408b866a0bbc05f83e501120acc2d187f115320d8c1908413098a122c01f837b0e8d001600289bd0f3e1e6c44d8b7d134626d436d81031372022c13089ad0bda20ac0e2806884c3226c08189b9011600144de89b516fa268c36d8757129a28ac49281c911d109064a9896f039a148c29385890a3e1f5c5a041c9897605864a9896f0a4a1b740b041c591d21d6c59e410385ae071408189ac838b26d444d8005137a0c6c3f1894d16fa268c4748af9124a23bc1918107079606e63d589c3030105862cb8180820709d400289bd05de090206cc2ef152902d618d87e2811700144de80f7129a03c4515892480872b5406a4005800a26e444d804301f60a82021c8eb011626d4021894d000a26e41e682dd06d202d4492808300d214a45198389060a273c4158b3104c2268a05ac8e9000a26e42e981c8811723a4021894d01fa24942e986b4808723a400289b9136a0f3416e8043135a0e9c098811107d202d4492889b00ee03dc5b188eb0d661abc415892701b2007c01e82a5054209a436280550d9a08a404586be816b044409883a70196049c03b86b2800b010c4d68005129a0bf403a8085807a0adc2dc86f0800b26d400289bf008626b404282a5155a268c1568aef10550216042892516f2165c2928b35113500160028925136a02161ea8043135a0214067882a810b23bc53089a3020e26d42cd88e8800b26d444d83d50009010e44d89b5051e0e9c0dc80bf0dbe268c15380431056007c0b089b90636040c1f380b5010a0cf40e241618f72165c292857f097609fc39f892480871b7c4d182a711d206e4098879f0f36010c59e806900ea039c0b089b90dc32e1c3dc4161817e01941f3816102b6083c12582648dbf23a40dc80bf00460c7c1368925022a1eac298852500d203bc15041b991d200cc4a6807709860a9c15589a310560af406181b913720c9c5a946db855a20ac15386da8dbb1eec2914233859208ca072c19f002e0392119c273153a08ca36dc5ed13591b3e25d80f1167d1b0e1088b648d7b08940cf44c396f2270c1d142d38316288a0f7c2d303dd031626180c48d730c6c399424f8106093a051c03901451ade3ab8aa68d6b148c03446ab8a9a01a2157c2af017e0c7c3e946a7804602fc18f826c8bdf0f4c15045d18a5e16243b445bb856a295a2cdc2e1004e272c5984591875a13822c1c45d08ae06842048a5a8aef0fc40c283168ac70e745424125824a088c296455f854e1e92117c597045e16522a4c18b009515163c782f88a87062c58a44e193261384018453d8aee0024069453784be0a82244c2a916b9120e17685ee87530b84515848314fe27142c283a90f1e2baa241c9cf060a28ac2cb857f14fe27141cf858513990ea64e68a2b12a10e7e153827e873b002c56543999236267c08a88dc8723012c3d88a3e8647)) (q (ReplayFast.packedGroup 6 0x107e283862e867712c416382790596133c1b98aec844f09e400d82cb0e5e067c11384b1084e13842d884cf15d9089e00d819f08d602ac13c82770a82199419582270ace291419d83a7083e1b0c25085090c76196c32f820308aa0ee430e8a890cb91506235854101560cac00d819f0156089c19d841f059e09cc285850d03661a344c5845508be12322a0c01b033e02ac165863309fe18e4113833b08b6142c21086368a77095451c44e1858e109c22144ab84be253a246c25b04ba250a235c01b08d608540f8441f858e0b2c22d841f088511ae246846b0156078c10c862d04d213ec28486310c560f94560446b815618bc28184f90a0a18b4318862b043211ac526448d803607c656781f104c911ae0ab85fc83e3091c0cf41e583ca07c2227c4b309962a5a029c35b00a510a60558a4f0426132c1954241848227a41ef895888470b3c163835306b20e6a1e3c3c70d1a140c34743c78a0a142434e43858c821404324432b86560d2627f850b0d3d0d0627f85070d410cae33484fb0cc90b8e022861684a309442f7866684a3142c283869c840f142c34641dd82222bd20c7c215039105c652a844282c314bc2c4844e815b182c2268610815705c40b080ab04e609d443d895f12b602b43d286ac82e302ac4b38161800a0a84055825904d201dc2ff40df840e196a056c0ab04e609d44af82a712b502ae0b880df04ea02b40558864815b22ec15388b28157037c0b880ab058e0b2c13a8161031e1c9c39488b300ea2314056828104fe0fc41828b5d0826110c2ca84cb03022a5c1e5849714f1063e06f88ba82c3001406f84651175037e0c780ab059e0b1c16581dd05ce00cc0b080df01ce05340a0806915ea148c2978a1b03422a2c22f82cf059624e41138115078a283206fc161031e077401982e7059e0b1c165801904a201a457a8523020e14bc06f8a1b1272068408a8a8b141a0f9411383c484a305840188161001e006407d87031411058612881dd031e05c4007801902c20b8c0738a7685c70a9c58c4161854e05840344251964a02aa0eec18f015601d413a800f03ba0a9400a80c900b2065403385230fba1f6c00c825106422a5c54280ab059e0b2c13a80e7028203f449885d3140205341e082750fba1f6c05582cf0596039c0a080fd1262174c5008337078a13ac1224251801e0064048875d041b05341b241dd82e202ac03a82c7001e005400c8ac316320fc41828443017615643618094831f09d448081710156003c00c890900ea0b6c1538a7116320f2c18280c9057e1d741b2417184e622b41398979000a09d44f387c913de0b3c163800f002a0b2c2a28067106e148c29788f914361eac2ef81a1020e27d4545818f054a032402c819508b61174210841f0ace09440b883e516d9063e1658b5c815b09d445982cf059607dc27088c28157001405588bb015602b400a843b100902b60c78601015604c4445818b017e17f405685f6831f09cc13a82e3031d02ae139827506560f1c055818f8ea2279c155883681570cac1e386010262006c007801500321c0c05f85f7015a17f40c782090156213429d8541148217a4255860d06aa0d241a88b590c0a180c1e686f8815b10a421584230c121834305848d041a11942f085e70b8a145452c81dd0159063e2fb86010036003c00a801904ea17f40c7818b12fe26241a0809d015a14ec2a08a410bd212ac306835506a22d6430183cd097d0d0616d86010036003c00a80190c0a2c1c1a283410b162d643018525070a01a21e3c32b04e609d44f789fd109228dc4c3432b85c60afc30042e3801e005456c41a9946a0e3204dc445005a0aa43c58787013614c4299857f0a3e1634140804b01aa0f1c2e285d708d5026e01682a914361eac12181a90a36012c04d80488353286c3d58243055216240b980d5013e05ec0d4855d0b9214e41718b150a3a15fc52c828085c70f1c10486b2846f0ddc195406d85c600cc088806d15762a7a071c2ad046d034e06980e2872f0e5c568459f8996121a043c039010d04e600f813883bf12bc0ef859f065d1ad612282bf1625059e0b381f88ae7028c2b9447182a22882115c22b08e117d600c800f011d11be107826487fb0d941ae84c10be90fee1fd846f07f915a61008568896f12dc37a46b385022af451f44b588c200121f1c30507c50a7625b84b5053916ae50c85aa8d5b23244668467119517be28186648b830b6c155892688a705ec2298a588b070b8403689c316e1158e1798b5d0af904b6080837711de093c096454585562b72290c02705c20ab4290402b805614c2270c2a70afa16045888599079606020bbc91309c2244204dc09b02ee13c61048aae89c3119c48a41c585aa008c0e288a084cf091c133448787262b421ffc09d05f60cb452480ae80770ffc01d80390e550ffe02a8057032602e21f1c3f104410ef61548b40876b00a43df43a9943204ea17fc4d715210a0e013828285b300a43c442c58b82019a15ac3d107690abe03388bd14490a1e12d825f0eb10a0e2978b2081430ef412a80a109e6121c19e424187b20f744ab422194c60a0a105c4d5152d0726124826a82e310d40be842c81b300c441682ab1381034e00b819e810b0b1416483c480cb21c42704051927600c2027c20b091d00862c1888d0042013c2708051132200c41e6881f055a) (ReplayFast.packedGroup 6 0x113a06cc2a9108902b60a780e7008a180c10280ab09fa0e5c2658610809f13ec2848690808b053c13c801b001e09dc00a80190156011425984cb049a013c5ac80530a12122c24b860c809f053c02284550bf62c14302809f049a2b041d384cb0966036413c827700a6122c24b804f0c19014e0f08264808b01e405580d9030a0c1416582750c22073c30384fb0c1a0d640298355068e17dc0c186010c0a011420e84570c1602b413041cf89fa02aa06cc305029e17f406c81cf0c2202ac03c84fb0c1a10ac213818281b317f406c821504c9064615482a7104901961d8806481af0644095866680af04ac06b86a080a7003c00a805300ad082e1d6868683e30f2c0f8414382860de2104c2191499081e1f085bc839f093451c412b89ae04aa0dac0f909b5053e307812b8256053c13441838c12180413e860282ab085c33c4153822a05da095c183032201e405585050cbe0d341a3835906aa196c32e86130cb209f417d809d0cc2109c20e82410c52198c196820902f2169c2e5812b081e118c5b4414f832202ac0a782070322053c105814f032206d41a6815303c9053e0da81cf029e00641a6800f02aa02420e7c1b501ae0b3c13b82cb04ea08f40f981eb049a092c12381cf0d22195c31383c5093a0cf43248687045a164211ec1b504320992105c14d0bfd06d60da850301550816102814f02ae17e2102c01b001e005400c861b02962d62100c24708dd07d61e380aa836b02ac0c8866503ea0f1a06bc0ab01ae06d20fac1570c19079600780190121073e16781f5048e082a0dec15704d506d627d84f90d39035e27280ab036a06f41a681cf01ae08143238079068e0d541ac86850cea185c13e82010d2a109c20e862f03ca1a6a06bc34d0386035a102c4f901550796022829107fd073e27c867c837b13e427e868e81af12c4167800f00320d6424e8a9709aa091c06b8090836b064405584f90ccd0646055819109ca0d020c8c0ab04ae09440f286a1015609e413b8273084e126420e862f148a1a6c0e78205036a05e432a84ad068e0d640de823d0d0a185c04e85190aae06441aa825284e7079403c80ab0d2a073c1aa867504fa0d3433e42498cee1a5c13e867e842f09f434441f183fe07c2103c5050cbd025e0078019012e0d4c04741cf8a0e073a0a9c1530bfd07fe28684ff0d2107ee286820683e313f433441e58a0e02aa0e9c50d0155073e286868e82db0d3404840d9859609243b24093801e00642b2407984e60ed416380930886100c0b680d909622a5c10c82cf16ae01e4132416d858e024c221840301b2073c05583c704d2074c0aa816c839f036410b820f02db02ac1e3800f00322994047409381b2006c049821903e1024e06c81e50126061421e80ab04f20b2c13a842f039e106c22e8249159e11bc0fd81ff02da1a5c27d869283ff191427d8648839f024c0c2843d074a03641638279001e0b2c00c824d099611bc13281e1042e0dcc56880948307094405540d985c60364049863b03fe060c21e866102db05b424a83fb0b86145c0e74183858e110c06c8667012606140558273001e005413a82510a0a197c1ac8183084a184c1208059008a20ca171c0ab04f20b2c0e1821304a20cac21e8429096616c2120c6670156094420e85050cc6197c14883470cb9060e32c842504a1036604981850156095c06c818304820cec17182510a0e109433a42e384e6266c139827513320aac171433b81b20b1c22142e383522082120c0d9058e110c139818301b2095c04981850156003c00a8251084a090402c88210a0e094e1718674848302ac06c825704a209cc1ac84230482141c3474183836a024a06cc0ab04e603640c181c30946094c54b84cb0691094e3be825b0f45060e0498185015609cc226818304a6262c12f894f0353003c00a8a468307135c05582c704f209cc165848d04b61df41b9899d04e6003c00c80bf011e025407380fd060a223c48d806906da06a206cc213001e006406c818306b602520c1c0d9001e0064113818284a7262c416818b12d9060e24b84b1012606140558273001e00541da8a970676132c1c2850d0ca2060c11480591316032425540d9892e12c40498185015609cc007801504ea0d341a9835100b20ed454b833b09960e140c185010cae036433b418384e609d4336865101b308a406c4093815609cc20f8093030612c424b821304a60d341a18351076a2a5c19d84cb070a0fdc286862a87ef09cc165842108ae0fdc2704253842612c424b82730596094c210844d152e132c22b846b09c3271c231898a88d709cc12d899b08c22682226c77b04b61e821fbc2290a82193432982910c9d094e00780190a1a18ac113c3590129060e049841f044e02ac13c8275089a11ac0c18253085e10b456086c30a160e9c34986990c8a14341f584950d1a0fdc22a83b90b7e188c3418a41069602c433d446b88d60cac055444d887a107a049c46b0c5202ac13982cb04ea024c19586690856108427e865908ae198c32f844d068e2794148865c812711ac20f86290d8618ec21e8661092a089c13c827304ea12cc0c184cb0cc60fac1fb858f0bc6024c3328497076a2a5a20fc46b0156107c27082508a8309cc13a899904b6270220fc46b0156107c314422788d6089c31480ab00361cbc0cf85410676142c31645418156)))) (q (q (q (ReplayFast.packedGroup 6 0x119c4bc419182fe06445be87fd037a21fa0dfc46713e106f62e0851100a506a623389f483232df4447416d896a268206fc09302da1114153817f03aa165c2ca857f050209fc06f88550066130c5ae82f3112d037e06f846710c9063e2ca88530066130c5ae82f3110d060e233880482ff225423388be82db05b425a817788ca05b644c815d88ce231206fc1d50b2a162429782a70066130c2c18a1b01aa037c5974157896a20a2031c063113d0556179808908ba116c27484ed0822295424584c100c902b61798142812702b4049408785e6019c5ae8522801f003c0434151801e05fa0a7c00f154905360078a7c8297003c2664149801e28ea0a1c00f153904ae0078a288253003c50a410b801e0b4200ec00f003902b65be80ac81af041c06b40e9801e04a2056c10b01d20b6c056806714e22c64293858105021b744648b1905b629c403385270b020a0436e8467119902b6056887682170a9c074c94308ce256a06fc0b10346292c52c4045822a011206ec02d04e2165403c80d98b2a02bc2c484ad0f69035e4778176815f018401682db055609c42cb85950b3214bc2c4851f14361eac3da8b07009605ec121809f031a14e42b8854b0b9e10341f682c3161a0db408d40ad88ce21ea055c2f907b20012050c28102c215f204bc4650969025628887b881272514233895e811b03f406e4079837e07042874059822a0bac0788af480af06444d282ad1045014e15582d2809f013c0748a68809f29d40bb401581ee0772007c079001e005406b4045879a06e200dc2db030223b414b401980662d4a00ac045031e005400781f4802b2d5c02b800f8036014c007808d0155003e0078045029609a2007c0530036005400780190156013c1a8835b0121014e00c8053002a0d5c007834b0121014e00d80ab002a0e54022814d06aa014c16782cb068a0fa41e481430655014e00a8357001e00641a580948037005402982bf030600a413a87cf00360b6437f8a370e41014e00a805306b60d5c02280ab012609342384053803212cc26580ad001e025200dc0290ed900560508053002a0d6400c812b001e05b402940158032014c13a814f002a04ac3a88097008a003c00d80d9011a05440a280af0686024200dc045059e0b2c1e281450119005604b8053001e00540858059084e006c0558053008a0d340ab81d28037014c007801502160164165842108ae125c25880df152e133c00d8193015602340ed819e8217032404b40df812e014c0a78275039e03240f681eb001e005416580590842115c08540a18256014c06f8497012e12c40a7827904ee09d4265844f148a02b40f581cf158203240d483a707ca10845ab80ab026209d40ae80a102921a04345802905221f3a0a4c50d0c32184c31d864b04561972095c05301be125c04b814f008a003c00a8275029605240a680ab0256109c02c808d039e113a095c097008a05340a0814b01be02ac0298497029e0b3c165808d089e07ac56083c10686055206fc0d7059e025c022814b028a055c0a880530962053c00a82cb04ea04ac02b868f0c4a09342fa81c303ca0d0c2b9868507820eb406c409780a6072404b805304d206f421e80de837b02ac1a683970996023206fc26900a6125c055814f01be06f422781d2837b0a1c16c415582aa143406f40d981b20a9c156883c81b303644fc4097837a025c02941d3829e037c27f82488393015c10480d6837b084c029c0530156013c022818f065506ee0d38af0809f0814027869e815f02bc348820b0c4d02be05786210756187a057c3af07621a02029c1c90376014c02280d7015e09340de41cf871e1d320e4c05303e902be06b821508690196122843480a7132c05784870156014c0dd850b00c902be0298257012602aa029c4b3099602b40dd814f00a602bc321827d0c7e167c0e480aa815b09e413b80ac839314243204053837601943328183049a014a057c4cb0376053c057818301be0934055850902aa2c0c022815714420d82057c203092207ac0f0814f015609940f584cb012613cc22a83b9074e187432e809f097a123c2f085e70cb6290428a832f069e0aa40578612837710f40fa80d7008a063e0ab8268829f063c32c814f03a619b20c7c14f0cda07240dd824d00a6063a0ddc677029e073c336418f889e02ac24b85090ce5053e0c78673029e19dc27d80aa829f053c0c78673008a02ac285865902ae0854526418f831e19dc095834d0cea0d640f8418f829e108433884ad043a0114095867506b218540558427068e13fc337866b0cb202740ab818f16ce09ac31a863d047605ec22981bb0ad1053e0a781c9825619d20a7c14f0ce6011400d835901560d340f8867709fe19640ab82190392099c0cf41f1892e003c2bd844e829f12e421a8045015604ac28584fb0cea196433b849f02ae093422781e104d5019633d867304fa1a4a022c0ab00ca01140078019029e17fc285860d069a089a0a7c14f0386128c22780ab008a17fc27f8610815b070c251848a80cb0194055409383f6197c284866480cb0194303408d83e207fc32f4065808a14342ff40458126083c132814f0126083c5368611008a180c0468269015a17e41678277059609d40f9824b049e0edc0ad85fb067a0e4c0328604812709a40568092840b13f427d868c815b02b413441838942) (ReplayFast.packedGroup 6 0x2e601980030a5e2d741d182f3116d028e041801c80f300c40e48aa3128d018e41384671099014e05181f880930b54095402b80561eaa006c40505aa0ae4144800d05820c742f8814b01b5011616b80b4806b02e429f401981ee00cc09883a70031006e1e68369013d002e29787b080070a3c0058003006a006c43e87130262215401b8895008a1fec00283d908c203640c04045854e00141ec8461030222642cb85950afe2d7413f82f3060a225c4e7804510d100de0438062806b002c2af800b000600d401b800508c2239407488e6806f0a9c16d87e5000900d615382db000a238c1ec8a708007000c06e800b00061194233803510ca201415382db02c2014a01ac46500160a3c001801b08ce00a44328087118a0a9c06482bf0e5222fc01a827f060a007c4e78873008a230c17983e508260d741b284ed066e131435a4035854e07dc2b188c28007002c2af80350006002c2a2855f08ce203a001c00b08ca0124001855f006b119c46c400385b60a9c2af806714e2119c56185230b1214ac2aa802900060a3c04983db1215000e003855f054e2c6416d8a7102620fd41f983f1060a0f2c15382db01920afc1af835d064e0a541498003006e00d420484ad14b210c42e385cd030a14540b781d703961a8c485890f060e0f3423e890d0fde131c2f883fc8093002c153828f010e024c0c882bf0219002e5be8049001605b2024c465001606a4232804900f2002c02e8545031d01e60058b7d00f1021e06782d7025d01e62328976809305dc005cb7d001623740058b7d0381002e03c8049057a021c00580e101d2267a070c00b057a0a3c08d809305ae2be423389f3025624b2005c029057a0a3c1d3800b01c2024c57c80cf1235038615e877d057e03241f380670a4614bc3d5810707320ddc07f8aab01c20474075400b851e002c049813787861dfa005c029057e0af401980c907ce12dc23380670a4614bc3d581fd020e002c496411b80ce148c29787ab020e1ae2075c37b0bb5021e0248079057a074a005c37701fe2aac070811d0016088c1224079809201e40758ab710420aac00282db14e2021c0f540eb956e03ac2a28467106d03ae55b81bc80f30124147801b00c701d417e404980c6012402e81bf1339018e0318079009203ac02e899f05e61df416c803305b60a3c08d81db0a45046e25d8a510372246a075c06300f2001403385291466008406ac0fb079d018e024807900c60174014803305b6019c23385230a5e162403787ab0342041c4f987cb015f0bcc0e140ab87020792031c079074e01240198445051e017403182a50156275c019852f03fa119c1e68369125a0a8407d84768157024c07b81ce80f3012403c805d111d01e6024846700ba22b2031c3cd06d200cc03082db05f204dc2cb85950b5e14bc2c4806f01aa2cbc0d181d507da0ca423684c9081a0e1c2e3859d06190126024806316fa2082031c063009201e4152846715c620da04fc2d5080a036c172828480f32e1c16d82f9010e11ca031c04903061fea024c03300c2111416d82710556018c05580e700d22b240218af50a46149c25681790a5e162403c851f00de2c1c02482430362027c27840ab80c60aac03a82db051e03aa031c2ab088a0b6c147801b0262018c43e88950e261c5c05780aa80c705fc222828f003604c403180dd88ce222a031c2ab0066018416d82710a86062c06e851d0a362ca43dc852f0b12046c0378b41160e044c03181a307da075420684750dce1732075c0670ea629c429280eb012507ae1e9899e82c305842ee41e5844a07aa08dc52f0b12046a0eac52f0b12286c06a81a307da10342e4856c82f706c458a411b8f56286c06a8b2f048605ec04f811b08f2152a0dcca2b012504be05a86b9025e1bc20c7c46710a1058629081e4826f0c443dc40eb87962ad206fc26903921b22050c8c500d71194002404b8612164a00dc09301be01ac00d813701d22adc45688a907be04443bf85350a9e012c3fe889d04ba04f407580cf10d5012e01982ab0985006e00d83df07aa03a4461401b81420a9c22283830036012c3fb82bf10ca215c12e810d80ee0432050c2a711160f7c0c7818080d7037c0358161156e1122035c0a101be024c01982a7098601ac4608465112d01ae0dc81d508ca0e0c03582a70ff601dc1f082bf000a0f7c36941d580360f7c46241b9911211844454161956e22aa09bcab710b10286431846110c901ae05083f5054e00cc26181d50302058428d857d0f6e2d14053813700d5043613486c881430a9c050401b854e00cc26181b90302006c08685970b2a15fc297858904fe0a0450d8b2f07e605ec25f8a4b081907260c8800504ba0082025c02d05560b6c00d81810b2e16542cc81d50afe162428f8367168a2c1c02583f5061500660e4801883d71eac50d810703420392007c00f0489050e19b80a282170bcc0858143060101ae3d5806b0a6616340b941e5968a0a0402985d10a350776061828c83b714bc2c487ab1436041c0d081c388b6102414d83270385002e00587ae83870afc051815482970bcc0a581c283ab0a9c16d85970b2a16642bf85890a3e2d141408b070f6e0fd42d2419184b214da06fc0df0126064402e81d3911e119c45641cf96a6072626e84a9064e0c14052828c83870bcc58b8a2d0215070623388f8837b)) (q (ReplayFast.packedGroup 6 0xac4fb4039871a14141c4402b81920afc00588af00ce14a451987d10f9e00c407d89fd0fb213644fc802b07ca24bc01c836d02aa0e341828a8d163d01ee4b4846712fd00ee005803b00e7269c23389fe8077015401d806d91be019623389008077019c291852f057e00a4170806508ce1f7415080fb0076280401c8155034201bc01285b9163d00ee3ee85230052174c01d893080cb14a451980290f0a008400283d90fb213644d4838b0056247202dc99908ce279a02ac89100a7119c459404b85ba0b8447f40398242050a015c2bf023500761eb84a68017002c0018883112600743ff8b7d114a289c28d802b116e0bcc244885c8057000c45288830ffe0aa4449818b0056000c3ff88a50552220c513851b10ba037401c402b90f2076442e401d803a000c025401d80160074057802b00061c84391828f007621e4018805304b222dc0958077117609a426c84410da1014e43c83d1006203e4036885c80770afc08d80830186007c07e808f04da0c4c15f8a850426079c0f18065067a00ec52a83630702051c22f402b800600ac43c886f10ba03b400181c7021214d42a7810d117500ae15f80030e421c8c42e80bb10de0db400f803101e6014c04483e51176096c02a80e1020e0484091802b02aa00ec03d81510282051426286d50a121b5a02ac0ad14aa03ac2214053800621bc01880f310ba22dc2e985ad079e22ea00ec00b003a000c42e401d80060074025c00b112500760258ab7003a002c001872311061ffc39088a50086289c15488790172146a025c0cf0039010e1bb82d707ce03fc55085a107420c3c18c84df091606742f8401d801603a400e8ab7000622dc01cc003114a0b9c00188830ffe21bc0c582a9045d00760058003116e021c0938003002201e413480770d61004608881528017002c00e8087002100d648b81fd130500b616b844307c60e6a00ec02d003a019c291852f001600440018035119600cc3d581fd01ad00d603385290a9e148c29780cf074e000c06c88c70a8e2422016c0670a4614bc0058011000600b44b18905019e0362016c00b01d2004200ec0030016004400e8087128d007616b8149136204dc470400b8006002c4128b7d1336026c470400b8006002c05782d7006a00e400e8a37102a202c019839f0292211200ec00b015e000c021802d0072002c05782d700062adc4ab88f313de097c0a4801d13d614d408883d70a9e144c0184043956e20d201cc00b006e02ba01ac003103200d400582a9005a111403382af15862c6429185270312124c2c4851f07f22ce414c8b41013a01ca01ac00b015e000c55b89728017000c5be8035001600e440c84450552000c469893f01ee254c564896f0096010a005c0350006206401a813116fa00e4003800311a61dbc17382a900ce0abc3a0800b0a4500e60018972806b2df400180670a4614bc01c8075006a02fc02d88f30f82286c3d580530342041c58d80551255016e01a80bf00ea000c5be803900ce148c2978a3710161c040198a1b0f5606840838053108a0164409805581fa117c0558159059a175422e40538a5e1eac0838a1b034202fc17983e501122d7422d845d02be0a9420884e909da0994062848a806b019c291852f0a5615d45be800300a623cc4ab883505ce00cc20c87ab01ee00744958107006a14b2029c0670a4614bc2958575000628dc405881505ce00cc3d580f715f200540838813108a14b408e884880731efc51b86fe806b087c0188b5113dd0066515891e8023019c008800311c20afc3c682d9015e148c294852f1466286c0d08019006a00e40aa800500b626c201ac00311c200cc15f80c30f1a0b6400f85b9006a26c402c8139123d0066008800311c20afc3c682d9015e251c03b801914ae26c401c8154806b14bc3d581071436068401982e70b120bcc22d845d16ba102420b84ed054a0a6c2dc832700a500764ab83a313d5004605780670a4614bc02e800300aa00740088013004a00e404081a1006a286c479408180ce148c297852b0aea000c397819f043e00c409787ed057e000c0aa89090ace28343d5845d00b2041c166845f127100d615f80c3003e000c0d6811f03d207840ca84c5018210d41f88221060a0834048401d800602bc03385230a5e01542948a33006a007c06182bf0b720074295857504e2020401987ab019a0164018813901f60f3c49c4139810603f454240cd80be28340668031025f03ec5a840cd820e087c0cf808d02c624d4066850e81032414484805b81aa00c201ac55903260afc2dc801f029a0bcc0978121066e2c5c0f980810069007603385230a5e000c08f80810332007202ac2bf0186019c291852f003e000c03b805b00aa1d2c0ca8039023e1cbc0cf8139020a088c558817d08b1047e0d0811f14361cf2097c2bf05e62c5c08f872f02a9047e0d08b1f14361cea057c003116a000c4d789031302000c0578843146e2df44f440af8066000c3f087df00ce148c29785890f56041c0578a05022a0e7c49989610156273c22f832106260b242718170815f1f7c3f08af1034200cc17380ae823b087c5a88030823704ac1f2811f01c1043612f83dd027903ae2718ad109020ff2070c2f3059202142da83c116da13a4198824514aa10c421a84170df903762978b5d0f560b3435740d98066000c1d181c71269) (ReplayFast.packedGroup 6 0xa600680071302220c01880fb001e206403485230a5e002c4bd88d3142e2e1439b400d800e003c005800d107222bc3e7802911f61f4403385230a5e03a44fc8b8316562574021892e8053001c007800b001a20e44d2818b115e27dc03385270a3e23ec58a82a50a5228cc3e887cf006203ec01c89df05aa036c20283ef050a00a4250810b06d227e201cc00b001a001c0078839115e27dc47d89a5031600c407d80670a4e147c0138047014a2c5415280750a5228cc291852f0a5615d42aa85610092014c497836d13fa2d4412d84d90072087c0db8239060a06840e586ec80a703f4515817513f20da409d8ab307110126007800b107226940338031004e14ac2b087d10f9e1f344ae839f04b2029c05489f9036e0bcc04481a1034a068c22d845d03be104427684e904d21b2c24580d114aa01cc2608321043500e60338529146600e2006c007001a1c8417884150ab6115c58b85a9056600fc25284c5066610b452a84d1087e0dd2006c00d000e00c417884150ab62c5c50b81a10a7a003c005807500ce148c297804900a606140c586ff108620d407d831707e225bc152823f0e8610ca029c0670a5615840d08445035606dc12d84690bb2172402986bb032e08440cd86c104521b1a029c40f081605941f5855280932094470802700de0bac5c289b080530b5422182ff0509006e26c81b504ba041c1b78234800f003c00580070052006c440881700922adc4b8404991a2009c156896900ce29ac29181b1050500a6007800b0052006c411800b009100ee08880f5003900a60038029001600ec00d871f10b6014c448818b0a86146c29780e911622cac0ec886d0086024a029c2ad156e228a01dc007003600ec55b800b00b60b74156806714e2149c1e9851f1202150c002403b8016001c00d803b01d22adc4f1403b855a019c293851f01d223fc2a189a88037001c006c2f1082a115c2ad814e800f003c00680070ff2002c40b82f110362e1440e82dd079a0da440386e1054a285c20a85a9094a068422b8025064e139415d8b20800f0034005800712fa221403f88d4800f003400580071102214c00d82f1007614f443f403b879a0e9c01382e1055a01b42cd8b310986219c083859510ea14bc59081a1011a159c22e401b801622045c28886800f001c006800b00f5001e006800700760da41e682dd05e2285c29e84150342233c22b801b009900ee29e8b8512e9001e00682ad0dc22e1400387730d4a235a006c00f00a6018c01d800d00ca01fe50b81a101010196029800d00fe00ec029800d055a238c0328ad680ff14f447a405380a600ec006800f00fe0b8450b81a100ce148c297806500dd01fe178841500ce115c29184e50ade0acc5c284a5101a0c9c16e85f280e70ee41f44053807600341788073079a0da420a845709ca0b74033852314e20a942b78053094901ce01d800d142e14f40d0807f055a0204039407f80fe02061e1804c80e72e1424d807280ff2e1447b407391ca1524032c0250b5100ee006800f0076200442f8027142e14f40d088a716420ab429885330afe147c14085771629014e19383b280770034178802900ca00ec29e841500a6156c0398b8510c101ce20a870b01c60fc42d482b3062e06bc216403b804e00ec29e8a170342014c59082ad0a66147c5c28549112d00ee29e8053055a01b401d87170e260182032c00f001a0bc43fb82e1142e10540d0845709ca2e142d482b31006009425283cd06d22c8419382ba80a721640298b851151014e01382e105e20f341b48a17082a068422b806f0037139429a852f0b6e16541d987b9064e0a94252400d801e002c006805300ce149c28f801b107623f42a182a5055a2b8c4f0401b80ce149c28f800f0016012400d82ad0a86019200dc00b001e0124014801b00fe019c293851f08ce150c1528ae313cd006e03385250b2e1ee415284670a5228cc00d89e68093119c420403b812a150a006c00b134e003c005889100920034003882311be1e0c02b891d00762cf425d400d801e002c448804900e600a44cc800d135101fe478800d11fd01ce005807f134e0b741e6883100e501fe00589a700161b841528369079a01fc25d80f10a4614a42e98a33013e23c203fcae3125101ce40886cf10110126005804900e6237c4d389a900ae1d6c0dc4073800e032c005882311be269c3c180608093002c0398999009226a2039c00b05ba269c4cc83cd06d201ca03cc027002901ce5388067054a14a4519809e80db04541e6859a80c30ab4137802700c20f343dc859b0b2e166408b81190afe147c5a28281162a0c1c0c6818702d601fa007caef001d00060008af480ab00f42dd402b803e028a007c02b001e002c4ae88fb115e015407489f9022200c407a80670a52153c00e89fc80ab002c47d88af12ba27dc07b8a510a4615bc2948a3300aa153c29585750062269403b807904d227f45a886a9036a087c223810480ab27dc4ae89f902220bac06382b5060a0c9c15f81dc801f002c036802b0016015403b8029057e024c03385290a9e020417980e9162e09a40e480df00e60bdc07b86a9027e0414052801f0ec204943a5800e8103019c294854f0392020404884670542023c5004091804226a4047c1110a250156005805481030f7c1ea8a008077269c081891c80572bbc043800b0076))) (q (q (ReplayFast.packedGroup 6 0x1c00e807280a312ec293851f0a4614bc1738b3915f21ec4512402b8182001c013802b00a2016403f4051800e2adc03c402b80ca00ac18f80230d4e014403c402b804e1a9c03f802b01550306003807a813b0204541809c801b017403f80a5001902060038080802f11fc2428225002d02ee57985de816f2be402f405193aa02dc096401f81ea2b32008c0c3003e0f8418d875d0e09000e008800315e900a617380288023014400840b980ca049403f40518212014200dc0f9003502361e18a828023004404640518222018a001c00300a102ce00187e8815f000c37f4031800600c2056c003117102ae0018964814b000c3f340a3800622ea050c0030fd5027e0018468813b000c4cd409b800626ca04cc003135d025e001878a812b000c3c3409380061e32048c0031411023e0018a04811b000c4b1408b80062112043c00313dd020600189ec80ff000c505407b8006211a03cc003140d01ce0018a0e80e3000c4d8406f8006251a036c00312cd01ae001896080cb000c49b4063800624d2030c0031025017e001891e80bb000c4fd405b800620e2029c0031349013600188428097000c40a40418006209201ec003130900e60018892806f000c483401980062422007c8e1000700dc0988077012e000c003800f0032119c02a8a028033006401c801d000900e604b8003000e003c2f6804b135500de01b8093001e00f415b8afe806f002c007401980ba003e5be80070032003c01c81a88033001c01c8019031e00da01cc465006d006602080390032001c0ae404b88ce280a020c01908ca0ab403385230a5e149c28f8041000e119c487404182f6013201cc465003100de00c800702ad006602d80070006006425a847b1355008616b8049040e0c6c029401980b600840078019112a21dc00782ad0006224400388550206161c01c8868803300640038003134e252415689b705be238c013813300962cb401b8135008100661568007000a006454984611295016e007805b0009008600780050042016e13d801c8043008438c82d90006022c4484021800a000c01089a708c22e144db4021800a0f64007800700322cc42cb852500d203ec0104009820e0022029c53b06d5013e19a83c880972484027894902122d8a024c3e1077d003e0078007000612d44d5400f800e2c040b6400981fa02fc22f808d02b6056416682010f520264004833f001d0106083805a80330b8400c403b85de0712006c2b105de2c3c19a83e5053a010401d812301660032022c40714cd00ee17783e5161e2ae400482328073041c01bc2ef0af2168a01ac2ef05660a74045401985be239a005c05d003200dc2f6800a8033017401c8007006e006400184611355006601b800b0072266c4d28893003201144d7401991c2001c4d9803700a600cc1738af50f0e0e9c01084d9003201a4291852f143614a4519858905ce00cc0e6836d022610dc21c8451071a00d414d403980ba00dc0058045009200dc003803908c622e201cc037001603240038463009627ec483806715e214ac294803b007206840d9857514660db401884d9025e08e41c6821f03960c14376404988ce00de02480370bda000c003806b1405000607880010461016e1708af48093001445d803700b60124018403b940e03c401d405b800e00dc4848a0f00d2148c29785df0bda27f2029c0f1003101260778a2b127100ee5158936807328ac49b892f0376231a01bc087006e00140038039014222ea01cc00700721614232890f1422284c367893c807328344848a0900ce148c3f98585127100de0028037000e000c2328a02806f27f445d8007141e00140dd8908805b0bac03c402b85d6005200ec01d000e00dc00e80070091007601d801d00720f5c015800b00b6139c02f8463112600c407a81c904d20ddc003802d00a609a408086d8805b001c016405f805600e400e805b00be118c449405f8056002c01c801d00b6014417484e707ae01a4291856f0bca118c48f405b87ae001c4d988b904be016c02f8936805b1b94277802c80bf019c294854f00621bbc289405b8a8e153459a403b8056001c01d405389ee13d41dd80e4803b00e41eb802b0016001c1f4803104ba09a402580f909b20f3c37185b309de154437284e7120e044400e404b940e118c4d7403b9336118c4f640398056002c003896508c6251a015c4670055005e1bf80170d7900ae015800708c22262015c00b000e1184473894b004200ec07a86aa8017001c005802b006f282c23189b0805700dc2318037001600e401088930f1a238416c82e9000e019c291852f1676247c07f837702520bd4025803d11de041c03881a101a608944e78325062a28c4015404b91c2224c03385231676247c41280438dde010a01cc00b112626bc3ec8030806f002c00388b9006e001c01c8030801700dc003800b0093118423389ba8017012423080070096002c23388e68017001c005805308ce2262029c467000626dc4d585850d9e248a005c79508ce1e644db800b1051012e233896a8093001c23084671341010e1d48066807300e4503403f80be14bc2b5844b0bd500e63ec8a0a806b12bc3754029809627e417588fa801f0d2c14f400d807e0ce40fc400b80da0182003c00f000e003440c88d3004e220c005897b005208dc48b803100fa148c29780e90069) (ReplayFast.packedGroup 5 0xf8418d80b503a20c8c07380690a4614bc5418053016e01ba002c00100160bb400680988003002c176800300120014057801100c201040d380670a46000429781091436012c01a805a80230044083800300120014515804b00162944291852f09060102008c003001228ac1be800b088a14b400984d30021004e0018005009603dc005805b01760102008c2ef009d001600882d9004e002c17680030012025404b800500be12ec07885230a4a2bd4297810900de00741528ae3013a00d402b400580060044004837d010628ac0378a510a5614a42ba854f0062006c0024011811a002a006c1a70589002e0018009000e002c03c831b06e20f84008800d109e02aa008c0030012001c005807907c20c6c05080a5066a0124103825505660a8c181835c801b000c0048007001601e41f0831b00ba2be403282d70645002e0058081000e000c03d8795016600241d3800d14a203dc29185270a5e162428f801100ba0b9c15487ab02e62ce4512810f005e0ef44a980b1015205e40b44011800e000c004807b001a294429580f7007a168c00985270a3e15d42b080270f2a02cc04d818b008e02a4053803104b206dc0d081a3034a067c28c821f0bae2d4404f400d80160204003800300f61e5405280b3001202ac515806500a200d402e400b80060024003808900f61e5405080a501660e9c011831f001602ac00681ef14560f9405f82e700f2019425d80f1159a148c29281070a5e007450d82a503422b7c145836506ba021426284c1066e10042038a4509d6059a005c0070016019457c8b0100b9002e003831f000602840528009001600ec02e400b80060024003803101ea0b9c044807b0142029403485230a5e17ac05e81a1020e005c02240038016001c03b805508760094001805d00a616ac0334003801601dc001843b004a1d840ca82e700220b64049806f01322ac457c801500be0494038401185ce009400381bb014a0284055807915622be400a80b88007002c03b80cf00aa030c15f843b073a0094008802900050076013851d0a620e42004c01f0012007459585310a4a01f4018401d803a0024015808d00bd007e00e80630056002401880ef00590076018801d003e023c004802b01f600b603485230a5e2a0c038401f801200ac17688ef020e0f0c05e401d8012010c016801f0d4e0074048401f805a002401582ed00d6044400f8030805b0024016803101f601a42948a3301aa01b4004802b05da03ec03485230a5228cc06a83690d4e021c137803e8013010402c8075011600ac17e804d00ce148c29787f30bbe120c030800900b50166025802b01160f0c131402b8056)) (q (ReplayFast.packedGroup 1 0x28c23180388003002c1768445000600240008005009a0dc401082d707c20c6c427805b0646012c0198af700c10016005844500060024002802105ae) (ReplayFast.packedGroup 0 0x800f000e00dc23180188003000400380ad0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17599 : (runProg 6 (evenMask 217) (s17599,get4 s17599 0) p17599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h38 h56 h71 h74 h85 h86 h104 h108 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u118 (R u86 (R u85 Z1125 85) 86) 118)
  have u82 := (R u118 (R u86 (R u85 Z1128 85) 86) 118)
  have u94 := (R u118 (R u86 (R u85 Z1130 85) 86) 118)
  have u70 := (R u118 (R u86 (R u85 Z1131 85) 86) 118)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s17599 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6725 u70 70),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1397 27),(R Z7790 u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u116 Z2570 116),(R Z4012 u8 8)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z6950 u70 70) u82 82),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R (R Z1735 u2 2) u38 38),(R u121 Z2932 121),Z4624⟩,⟨⟨(R u74 Z704 74),(R (R Z7144 u71 71) u128 128),(R u74 Z704 74),(R u74 Z704 74)⟩,(R u121 Z2096 121),Z3274,(R Z6000 u104 104)⟩,⟨⟨(R u91 Z979 91),(R (R Z7540 u82 82) u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z2322 101),Z3635,(R Z6458 u88 88)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6819 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1450,(R u116 Z2682 116),Z4228⟩,⟨⟨(R u91 Z557 91),(R (R (R Z6991 u70 70) u94 94) u128 128),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1814,(R u121 Z2978 121),Z4732⟩,⟨⟨Z757,(R Z7337 u88 88),Z757,Z757⟩,(R u108 (R u74 Z2159 74) 108),Z3359,(R (R Z6070 u70 70) u104 104)⟩,⟨⟨Z1148,(R Z7650 u88 88),Z1148,Z1148⟩,Z2379,Z3716,(R Z6494 u94 94)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6855 u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1564 27),(R u118 (R u86 Z2799 86) 118),Z4444⟩,⟨⟨(R u74 Z605 74),(R Z7029 u70 70),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u37 Z1879 37),(R u116 (R u108 Z3092 108) 116),(R Z4833 u8 8)⟩,⟨⟨Z805,(R (R Z7423 u88 88) u94 94),Z805,Z805⟩,(R u108 Z2251 108),Z3439,(R (R Z6165 u71 71) u128 128)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z7688 u94 94),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2430,Z3776,(R Z6540 u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z6896 u70 70) u71 71),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1629,(R u56 Z2867 56),Z4532⟩,⟨⟨(R Z668 u69 69),(R (R (R Z7110 u71 71) u88 88) u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u37 Z1962 37),(R u118 Z3201 118),Z5732⟩,⟨⟨Z829,(R Z7462 u104 104),Z829,Z829⟩,(R u108 Z2273 108),Z3550,Z6329⟩,⟨⟨(R u91 Z1378 91),Z7735,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u108 Z2462 108),Z3858,(R Z6608 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6739 u71 71),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1402 27),(R (R Z7807 u104 104) u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2594,(R Z4028 u8 8)⟩,⟨⟨(R u65 Z450 65),(R (R Z6957 u70 70) u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1761,(R u121 Z2941 121),Z4652⟩,⟨⟨Z726,(R (R (R Z7151 u71 71) u104 104) u128 128),Z726,Z726⟩,Z2134,(R u56 Z3281 56),(R (R Z6030 u70 70) u71 71)⟩,⟨⟨Z995,(R (R Z7556 u82 82) u128 128),Z995,Z995⟩,(R Z2351 u38 38),Z3642,(R (R Z6462 u88 88) u104 104)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6827 u88 88),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1501,(R u116 Z2689 116),Z4272⟩,⟨⟨Z582,(R Z6996 u70 70),Z582,Z582⟩,Z1822,(R u121 Z2982 121),(R Z4757 u8 8)⟩,⟨⟨Z773,Z7353,Z773,Z773⟩,Z2181,Z3376,(R (R Z6100 u70 70) u128 128)⟩,⟨⟨(R Z1170 u21 21),(R Z7655 u88 88),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2383,Z3722,(R (R Z6501 u94 94) u104 104)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R (R Z6862 u104 104) u128 128),(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,(R u91 Z1584 91),(R u56 Z2808 56),Z4468⟩,⟨⟨(R u108 Z609 108),(R (R Z7070 u71 71) u88 88),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u101 Z1891 101),(R u57 Z3110 57),(R Z4849 u8 8)⟩,⟨⟨Z814,(R Z7428 u88 88),Z814,Z814⟩,(R u108 Z2257 108),Z3449,(R Z6246 u88 88)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7696 u94 94) u128 128),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2434,Z3787,(R Z6566 u128 128)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),(R (R Z6920 u70 70) u88 88),(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,(R (R (R Z1656 u88 88) u94 94) u128 128),(R u56 (R (R Z2880 u52 52) u54 54) 56),Z4552⟩,⟨⟨Z673,(R (R (R Z7117 u71 71) u88 88) u128 128),Z673,Z673⟩,(R u37 Z1972 37),Z3251,Z5919⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7503 u82 82) u88 88),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 Z2278 37),Z3574,(R Z6365 u82 82)⟩,⟨⟨(R u91 Z1382 91),(R Z7742 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R Z2485 u104 104) u128 128),Z3864,(R Z6623 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6770,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1422 91),(R Z7842 u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2621 116),(R Z4048 u8 8)⟩,⟨⟨(R u74 Z507 74),(R (R Z6973 u70 70) u88 88),(R u74 Z507 74),(R u74 Z507 74)⟩,Z1773,(R u57 Z2950 57),Z4672⟩,⟨⟨Z733,(R Z7295 u88 88),Z733,Z733⟩,(R u108 Z2145 108),Z3319,(R (R Z6046 u70 70) u82 82)⟩,⟨⟨(R Z1014 u52 52),(R (R Z7637 u88 88) u94 94),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2365,Z3663,(R Z6470 u88 88)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6838 u94 94) u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1522 u22 22),(R (R u116 Z2696 116) u120 120),Z4312⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z7004 u70 70),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,(R u116 Z1847 116),(R u121 (R u91 Z3029 91) 121),(R Z4773 u8 8)⟩,⟨⟨Z777,(R Z7369 u128 128),Z777,Z777⟩,(R u108 Z2197 108),Z3384,(R (R Z6114 u71 71) u82 82)⟩,⟨⟨(R u56 Z1208 56),(R (R Z7662 u88 88) u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2401,Z3746,(R Z6509 u94 94)⟩⟩,⟨⟨⟨Z177,(R Z6883 u128 128),Z177,Z177⟩,(R u91 Z1592 91),Z2819,Z4488⟩,⟨⟨Z640,(R (R Z7086 u71 71) u82 82),Z640,Z640⟩,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u121 Z3143 121),(R Z4857 u8 8)⟩,⟨⟨Z820,(R Z7435 u94 94),Z820,Z820⟩,(R u108 Z2263 108),Z3475,(R Z6261 u104 104)⟩,⟨⟨(R u74 Z1349 74),(R (R Z7706 u94 94) u104 104),(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2439,Z3801,(R Z6572 u104 104)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z6927 u70 70),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2917 57),Z4572⟩,⟨⟨Z680,(R Z7128 u71 71),Z680,Z680⟩,(R u101 Z1996 101),(R Z3259 u128 128),(R Z5981 u88 88)⟩,⟨⟨(R (R Z906 u2 2) u22 22),(R Z7522 u82 82),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,(R u101 Z2304 101),Z3579,(R Z6382 u82 82)⟩,⟨⟨(R u91 Z1387 91),(R Z7758 u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2541,Z3875,(R Z6685 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6798 u82 82) u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1427 91),(R u116 Z2630 116),Z4148⟩,⟨⟨(R u74 Z511 74),(R (R Z6980 u70 70) u88 88),(R u74 Z511 74),(R u74 Z511 74)⟩,Z1789,(R u121 Z2974 121),Z4700⟩,⟨⟨Z744,(R (R Z7332 u88 88) u94 94),Z744,Z744⟩,(R u108 Z2155 108),Z3341,(R (R Z6056 u70 70) u88 88)⟩,⟨⟨(R u86 (R u85 Z1069 85) 86),(R Z7643 u88 88),(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,Z2375,Z3691,(R Z6487 u88 88)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6848 u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1526 u22 22),(R u37 Z2714 37),Z4420⟩,⟨⟨Z596,(R (R Z7014 u70 70) u104 104),Z596,Z596⟩,(R u116 (R u108 Z1858 108) 116),Z3052,(R Z4788 u8 8)⟩,⟨⟨Z790,(R (R Z7376 u104 104) u128 128),Z790,Z790⟩,(R u108 Z2205 108),Z3403,(R Z6130 u71 71)⟩,⟨⟨Z1254,(R (R Z7677 u88 88) u128 128),Z1254,Z1254⟩,Z2414,Z3756,(R (R Z6531 u94 94) u128 128)⟩⟩,⟨⟨⟨Z191,(R (R Z6891 u70 70) u71 71),Z191,Z191⟩,Z1620,(R (R Z2854 u117 117) u120 120),Z4516⟩,⟨⟨Z647,(R (R (R Z7094 u71 71) u82 82) u128 128),Z647,Z647⟩,Z1958,Z3174,Z5147⟩,⟨⟨Z824,Z7447,Z824,Z824⟩,(R u108 Z2268 108),Z3510,(R Z6306 u94 94)⟩,⟨⟨(R u27 Z1368 27),(R (R Z7722 u94 94) u128 128),(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2449,Z3828,(R Z6597 u128 128)⟩⟩,⟨⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R (R Z6938 u70 70) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2926 57),Z4596⟩,⟨⟨Z687,(R (R Z7136 u71 71) u128 128),Z687,Z687⟩,(R (R Z2033 u8 8) u38 38),(R u56 Z3266 56),Z5993⟩,⟨⟨(R u27 Z945 27),(R (R Z7530 u82 82) u128 128),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z2313 101),Z3614,(R (R Z6452 u88 88) u94 94)⟩,⟨⟨(R u91 Z1393 91),(R Z7771 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R Z2563 u52 52) u54 54),(R Z3980 u8 8),(R (R Z6717 u70 70) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6726 u70 70),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z1398 27),(R Z7796 u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u118 (R u116 Z2578 116) 118),(R Z4016 u8 8)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R (R Z6951 u70 70) u82 82) u104 104),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R (R Z1737 u2 2) u38 38),(R u121 Z2934 121),Z4640⟩,⟨⟨(R u74 Z710 74),(R (R Z7146 u71 71) u104 104),(R u74 Z710 74),(R u74 Z710 74)⟩,Z2112,(R u56 Z3275 56),Z6005⟩,⟨⟨(R u91 Z980 91),(R (R Z7541 u82 82) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2329,Z3637,(R Z6459 u88 88)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z6820 u88 88),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1487 85),(R u116 Z2683 116),Z4244⟩,⟨⟨Z560,(R Z6992 u70 70),Z560,Z560⟩,Z1815,(R u121 Z2979 121),(R Z4741 u8 8)⟩,⟨⟨Z760,(R Z7341 u88 88),Z760,Z760⟩,(R u74 Z2161 74),Z3372,(R (R Z6072 u70 70) u104 104)⟩,⟨⟨Z1154,(R (R Z7651 u88 88) u128 128),Z1154,Z1154⟩,Z2380,Z3718,(R Z6496 u94 94)⟩⟩,⟨⟨⟨Z141,(R Z6857 u104 104),Z141,Z141⟩,(R u27 Z1570 27),(R (R u118 (R Z2800 u117 117) 118) u120 120),Z4448⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z7030 u70 70) u128 128),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,(R (R u37 Z1888 37) u38 38),(R u108 Z3094 108),(R Z4838 u8 8)⟩,⟨⟨Z806,(R Z7424 u88 88),Z806,Z806⟩,(R u108 Z2252 108),Z3441,Z6233⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7689 u94 94) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2431,Z3783,Z6546⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6899 u70 70) u71 71),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R (R Z1653 u88 88) u94 94),(R u56 Z2868 56),Z4536⟩,⟨⟨(R Z669 u69 69),(R (R Z7112 u71 71) u88 88),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 Z1969 37),(R (R Z3207 u94 94) u128 128),Z5736⟩,⟨⟨Z830,(R Z7463 u104 104),Z830,Z830⟩,(R u108 Z2274 108),Z3564,(R Z6346 u128 128)⟩,⟨⟨(R u91 Z1379 91),Z7736,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2465,Z3859,(R Z6609 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6740 u71 71) u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1403 27),(R Z7810 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2615 u52 52),(R Z4032 u8 8)⟩,⟨⟨(R u74 Z497 74),(R (R (R Z6958 u70 70) u82 82) u128 128),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1762,(R u121 Z2945 121),Z4656⟩,⟨⟨Z728,(R (R Z7162 u71 71) u128 128),Z728,Z728⟩,(R (R Z2140 u10 10) u44 44),(R u56 Z3282 56),(R (R Z6032 u70 70) u71 71)⟩,⟨⟨Z1001,(R (R Z7633 u88 88) u94 94),Z1001,Z1001⟩,(R Z2353 u38 38),Z3644,(R (R Z6463 u88 88) u104 104)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6828 u88 88) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1506,(R u116 Z2693 116),Z4288⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z6999 u70 70),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,Z1825,(R u57 (R u27 Z3003 27) 57),(R Z4758 u8 8)⟩,⟨⟨(R Z774 u71 71),(R Z7354 u104 104),(R Z774 u71 71),(R Z774 u71 71)⟩,(R Z2193 u44 44),Z3378,(R Z6105 u71 71)⟩,⟨⟨(R u85 Z1187 85),(R Z7658 u88 88),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2388,Z3724,(R (R Z6502 u94 94) u104 104)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z6869,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R u91 Z1585 91),(R u56 Z2810 56),Z4472⟩,⟨⟨Z618,(R (R Z7074 u71 71) u104 104),Z618,Z618⟩,(R u101 Z1894 101),(R u121 Z3132 121),(R Z4851 u8 8)⟩,⟨⟨Z817,(R Z7432 u88 88),Z817,Z817⟩,(R u108 Z2260 108),Z3463,(R Z6249 u94 94)⟩,⟨⟨Z1307,(R (R Z7697 u94 94) u104 104),Z1307,Z1307⟩,Z2435,Z3789,(R Z6568 u128 128)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z6922 u70 70),(R Z321 u8 8),(R Z321 u8 8)⟩,(R (R Z1657 u88 88) u128 128),(R u56 (R (R Z2882 u52 52) u54 54) 56),Z4560⟩,⟨⟨Z674,(R (R Z7119 u71 71) u94 94),Z674,Z674⟩,(R u37 Z1973 37),Z3253,(R Z5957 u71 71)⟩,⟨⟨Z887,(R (R Z7510 u82 82) u88 88),Z887,Z887⟩,(R u37 Z2281 37),Z3575,(R Z6366 u82 82)⟩,⟨⟨(R u91 Z1383 91),(R Z7743 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u57 Z2490 57),Z3866,(R Z6624 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6771 u104 104),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1424 91),(R Z7848 u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 Z2623 116),Z4080⟩,⟨⟨(R u74 Z508 74),(R (R (R Z6974 u70 70) u88 88) u104 104),(R u74 Z508 74),(R u74 Z508 74)⟩,Z1786,(R u57 Z2954 57),Z4684⟩,⟨⟨Z735,(R Z7299 u104 104),Z735,Z735⟩,(R u108 (R u74 Z2147 74) 108),Z3321,(R (R Z6053 u70 70) u88 88)⟩,⟨⟨(R u116 Z1025 116),(R (R Z7638 u88 88) u94 94),(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2367,Z3670,(R Z6474 u88 88)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6839,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1523,(R (R u116 Z2698 116) u120 120),Z4380⟩,⟨⟨(R u74 Z592 74),(R (R Z7008 u70 70) u128 128),(R u74 Z592 74),(R u74 Z592 74)⟩,(R u116 (R u108 Z1852 108) 116),(R u121 (R u91 Z3038 91) 121),(R Z4777 u8 8)⟩,⟨⟨Z778,(R Z7371 u104 104),Z778,Z778⟩,(R u108 Z2198 108),Z3385,(R (R Z6121 u71 71) u88 88)⟩,⟨⟨(R u56 Z1210 56),(R (R Z7665 u88 88) u104 104),(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2403,Z3749,(R Z6513 u94 94)⟩⟩,⟨⟨⟨Z188,(R (R (R Z6887 u70 70) u71 71) u82 82),Z188,Z188⟩,(R u91 Z1597 91),Z2824,Z4496⟩,⟨⟨Z642,(R (R (R Z7087 u71 71) u82 82) u104 104),Z642,Z642⟩,(R u101 Z1936 101),(R u121 Z3144 121),(R Z4861 u8 8)⟩,⟨⟨Z821,(R (R Z7436 u94 94) u104 104),Z821,Z821⟩,(R u108 Z2265 108),Z3491,Z6269⟩,⟨⟨(R (R Z1355 u82 82) u94 94),(R (R Z7707 u94 94) u104 104),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,Z2443,Z3805,Z6577⟩⟩,⟨⟨⟨(R (R (R Z401 u70 70) u71 71) u104 104),(R (R Z6931 u70 70) u128 128),(R (R (R Z401 u70 70) u71 71) u104 104),(R (R (R Z401 u70 70) u71 71) u104 104)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2918 57),Z4580⟩,⟨⟨Z681,(R (R Z7129 u71 71) u104 104),Z681,Z681⟩,(R u101 Z1998 101),(R Z3260 u128 128),(R Z5982 u88 88)⟩,⟨⟨(R (R Z908 u2 2) u22 22),(R (R Z7523 u82 82) u104 104),(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,(R u101 Z2307 101),Z3602,(R Z6383 u82 82)⟩,⟨⟨(R u91 Z1388 91),(R Z7762 u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2551,Z3876,(R Z6709 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6800 u82 82),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1428 91),Z2646,Z4164⟩,⟨⟨(R u27 Z518 27),(R (R (R Z6981 u70 70) u88 88) u128 128),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1791,(R u121 Z2975 121),Z4704⟩,⟨⟨Z747,(R Z7333 u88 88),Z747,Z747⟩,(R u108 (R u74 Z2156 74) 108),Z3351,(R Z6062 u70 70)⟩,⟨⟨(R u86 (R u85 Z1070 85) 86),(R (R Z7644 u88 88) u104 104),(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,Z2376,Z3696,(R (R Z6489 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6850,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1553,(R (R Z2722 u21 21) u54 54),Z4428⟩,⟨⟨(R u74 Z602 74),(R (R (R Z7015 u70 70) u104 104) u128 128),(R u74 Z602 74),(R u74 Z602 74)⟩,(R u108 Z1859 108),(R (R Z3073 u44 44) u52 52),(R Z4794 u8 8)⟩,⟨⟨(R Z799 u8 8),Z7383,(R Z799 u8 8),(R Z799 u8 8)⟩,Z2211,Z3432,(R (R Z6138 u71 71) u104 104)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7680 u88 88),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2418,Z3757,(R (R Z6532 u94 94) u128 128)⟩⟩,⟨⟨⟨Z192,(R (R Z6892 u70 70) u71 71),Z192,Z192⟩,Z1621,(R (R Z2855 u117 117) u120 120),Z4520⟩,⟨⟨Z648,(R (R (R Z7107 u71 71) u88 88) u94 94),Z648,Z648⟩,(R u37 Z1959 37),(R Z3179 u54 54),Z5601⟩,⟨⟨Z825,(R Z7452 u128 128),Z825,Z825⟩,(R u108 Z2269 108),Z3512,Z6313⟩,⟨⟨(R u27 Z1369 27),(R (R Z7726 u94 94) u128 128),(R u27 Z1369 27),(R u27 Z1369 27)⟩,Z2450,Z3830,(R Z6598 u128 128)⟩⟩,⟨⟨⟨Z406,(R (R Z6945 u70 70) u128 128),Z406,Z406⟩,Z1712,(R u57 Z2927 57),Z4612⟩,⟨⟨Z691,(R (R Z7137 u71 71) u104 104),Z691,Z691⟩,(R u57 Z2067 57),(R u56 Z3269 56),Z5994⟩,⟨⟨(R u27 Z954 27),(R (R Z7531 u82 82) u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z2316 101),Z3620,(R Z6454 u88 88)⟩,⟨⟨Z1394,(R Z7774 u104 104),Z1394,Z1394⟩,(R (R Z2564 u52 52) u54 54),(R Z3984 u8 8),(R (R Z6719 u70 70) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6730 u70 70) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z1399 27),(R Z7803 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u118 (R u116 Z2579 116) 118),(R Z4020 u8 8)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z6953 u70 70) u82 82),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1759,(R u121 Z2939 121),Z4644⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z7147 u71 71) u104 104),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,Z2117,(R u56 Z3278 56),Z6009⟩,⟨⟨Z989,(R (R Z7544 u82 82) u104 104),Z989,Z989⟩,Z2342,Z3639,(R Z6460 u88 88)⟩⟩,⟨⟨⟨Z88,(R (R Z6821 u88 88) u104 104),Z88,Z88⟩,(R u85 Z1493 85),(R u116 Z2687 116),Z4248⟩,⟨⟨Z565,(R (R Z6993 u70 70) u104 104),Z565,Z565⟩,Z1818,(R u121 Z2980 121),(R Z4755 u8 8)⟩,⟨⟨Z766,(R (R Z7342 u88 88) u128 128),Z766,Z766⟩,(R u74 Z2162 74),Z3373,(R Z6078 u70 70)⟩,⟨⟨Z1156,(R (R Z7652 u88 88) u104 104),Z1156,Z1156⟩,Z2381,Z3719,(R Z6497 u94 94)⟩⟩,⟨⟨⟨Z161,(R Z6858 u104 104),Z161,Z161⟩,(R u27 Z1571 27),Z2806,Z4460⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R (R Z7036 u70 70) u128 128),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,(R u101 Z1889 101),(R u116 (R u108 Z3098 108) 116),(R Z4842 u8 8)⟩,⟨⟨Z811,(R Z7425 u88 88),Z811,Z811⟩,(R u108 Z2254 108),Z3443,(R Z6237 u82 82)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7692 u94 94),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2432,Z3784,Z6550⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z6900 u70 70) u71 71) u128 128),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,(R (R (R Z1654 u88 88) u94 94) u128 128),(R u56 Z2869 56),Z4544⟩,⟨⟨(R Z670 u69 69),(R (R Z7113 u71 71) u88 88),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 Z1970 37),Z3211,Z5737⟩,⟨⟨(R u1 Z833 1),(R Z7466 u104 104),(R u1 Z833 1),(R u1 Z833 1)⟩,(R u108 Z2275 108),Z3570,(R (R Z6353 u82 82) u88 88)⟩,⟨⟨(R u91 Z1380 91),Z7739,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2468 108),Z3861,(R Z6621 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6743 u71 71),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1404 27),(R (R Z7811 u104 104) u128 128),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2616 u52 52),(R Z4040 u8 8)⟩,⟨⟨(R u74 Z501 74),(R (R (R Z6971 u70 70) u88 88) u94 94),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1763,(R u57 Z2948 57),Z4664⟩,⟨⟨Z729,(R (R Z7166 u71 71) u128 128),Z729,Z729⟩,(R (R Z2141 u10 10) u44 44),(R u56 Z3284 56),(R Z6038 u70 70)⟩,⟨⟨Z1003,(R (R Z7634 u88 88) u94 94),Z1003,Z1003⟩,(R Z2354 u38 38),Z3645,(R (R Z6464 u88 88) u104 104)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6829 u94 94),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1507,(R (R u116 Z2694 116) u120 120),Z4304⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z7000 u70 70) u128 128),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,Z1831,(R u57 (R u27 Z3014 27) 57),(R Z4760 u8 8)⟩,⟨⟨(R Z775 u71 71),(R Z7361 u128 128),(R Z775 u71 71),(R Z775 u71 71)⟩,(R Z2194 u44 44),Z3380,(R Z6109 u71 71)⟩,⟨⟨(R u85 Z1189 85),(R (R Z7659 u88 88) u128 128),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2389,Z3742,(R (R Z6503 u94 94) u104 104)⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R Z6873 u128 128),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,(R u91 Z1586 91),(R u56 Z2811 56),Z4476⟩,⟨⟨Z630,(R (R Z7081 u71 71) u128 128),Z630,Z630⟩,(R u101 Z1895 101),(R u121 Z3137 121),(R Z4852 u8 8)⟩,⟨⟨Z818,(R (R Z7433 u88 88) u128 128),Z818,Z818⟩,(R u108 Z2261 108),Z3470,Z6257⟩,⟨⟨(R Z1330 u10 10),(R Z7700 u94 94),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2437,Z3791,(R Z6569 u104 104)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z6923 u70 70),(R Z322 u8 8),(R Z322 u8 8)⟩,(R (R (R Z1658 u88 88) u94 94) u128 128),(R u57 Z2915 57),Z4564⟩,⟨⟨Z675,(R (R (R Z7120 u71 71) u94 94) u104 104),Z675,Z675⟩,(R u37 Z1974 37),Z3257,Z5965⟩,⟨⟨Z898,(R (R Z7512 u82 82) u94 94),Z898,Z898⟩,(R u37 Z2285 37),Z3577,(R (R Z6370 u82 82) u104 104)⟩,⟨⟨(R u91 Z1384 91),(R Z7746 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z2499 57),Z3868,(R (R Z6628 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6785 u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z1425 91),(R u116 Z2626 116),Z4084⟩,⟨⟨(R u74 Z509 74),(R (R Z6976 u70 70) u88 88),(R u74 Z509 74),(R u74 Z509 74)⟩,Z1787,(R u57 Z2955 57),Z4688⟩,⟨⟨Z739,(R Z7306 u128 128),Z739,Z739⟩,(R u74 Z2150 74),Z3337,(R (R Z6054 u70 70) u88 88)⟩,⟨⟨(R u116 Z1035 116),(R (R Z7641 u88 88) u94 94),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2371,Z3689,(R Z6485 u88 88)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6840 u104 104),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1524 u22 22),(R (R u116 Z2699 116) u120 120),Z4384⟩,⟨⟨(R u74 Z593 74),(R (R Z7010 u70 70) u104 104),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u108 Z1853 108),(R u121 (R u91 Z3040 91) 121),(R Z4783 u8 8)⟩,⟨⟨Z781,(R Z7372 u104 104),Z781,Z781⟩,(R u108 Z2201 108),Z3386,(R (R Z6122 u71 71) u88 88)⟩,⟨⟨(R u56 Z1219 56),(R (R (R Z7666 u88 88) u104 104) u128 128),(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2404,Z3750,(R (R Z6529 u94 94) u128 128)⟩⟩,⟨⟨⟨Z189,(R (R (R Z6889 u70 70) u71 71) u88 88),Z189,Z189⟩,(R u91 Z1598 91),Z2850,Z4508⟩,⟨⟨Z643,(R (R Z7089 u71 71) u82 82),Z643,Z643⟩,(R u118 (R u101 Z1937 101) 118),(R Z3155 u117 117),Z5141⟩,⟨⟨Z822,(R (R Z7443 u94 94) u128 128),Z822,Z822⟩,(R u108 Z2266 108),Z3495,(R Z6302 u88 88)⟩,⟨⟨(R u27 Z1362 27),(R (R Z7710 u94 94) u104 104),(R u27 Z1362 27),(R u27 Z1362 27)⟩,Z2444,Z3823,Z6578⟩⟩,⟨⟨⟨(R (R (R (R Z402 u70 70) u71 71) u88 88) u104 104),(R (R Z6932 u70 70) u82 82),(R (R (R (R Z402 u70 70) u71 71) u88 88) u104 104),(R (R (R (R Z402 u70 70) u71 71) u88 88) u104 104)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2924 57),Z4584⟩,⟨⟨Z685,(R Z7131 u71 71),Z685,Z685⟩,(R (R Z2009 u71 71) u104 104),(R Z3262 u128 128),(R Z5985 u94 94)⟩,⟨⟨(R (R Z909 u2 2) u22 22),(R Z7526 u82 82),(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,(R u101 Z2310 101),Z3603,(R (R Z6398 u82 82) u128 128)⟩,⟨⟨(R u91 Z1389 91),(R Z7768 u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2561,Z3881,(R Z6710 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z6801 u82 82),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z1429 91),(R u116 Z2675 116),Z4212⟩,⟨⟨(R u27 Z522 27),(R (R Z6982 u70 70) u94 94),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1812,(R u121 Z2976 121),Z4724⟩,⟨⟨Z751,(R Z7334 u88 88),Z751,Z751⟩,(R u108 Z2157 108),Z3352,(R Z6066 u70 70)⟩,⟨⟨(R u86 (R u85 Z1073 85) 86),(R Z7646 u88 88),(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,Z2377,Z3708,(R (R Z6490 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6851,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z1554 27),(R u118 (R u86 Z2797 86) 118),Z4432⟩,⟨⟨(R u74 Z603 74),(R Z7022 u70 70),(R u74 Z603 74),(R u74 Z603 74)⟩,(R u116 Z1860 116),(R (R Z3076 u44 44) u52 52),(R Z4827 u8 8)⟩,⟨⟨(R Z801 u8 8),(R Z7397 u128 128),(R Z801 u8 8),(R Z801 u8 8)⟩,Z2222,Z3433,(R (R Z6140 u71 71) u104 104)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7681 u88 88) u128 128),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2427,Z3763,Z6534⟩⟩,⟨⟨⟨Z193,(R (R (R Z6893 u70 70) u71 71) u104 104),Z193,Z193⟩,Z1622,(R (R Z2856 u117 117) u120 120),Z4524⟩,⟨⟨(R Z665 u69 69),(R (R Z7108 u71 71) u88 88),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 Z1960 37),(R Z3180 u54 54),Z5656⟩,⟨⟨Z826,(R Z7453 u104 104),Z826,Z826⟩,(R u108 Z2271 108),Z3539,(R Z6317 u104 104)⟩,⟨⟨(R u27 Z1374 27),(R (R Z7732 u94 94) u128 128),(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2451,Z3835,(R Z6600 u128 128)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R (R Z6947 u70 70) u82 82) u88 88),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1726,(R u57 Z2929 57),Z4616⟩,⟨⟨(R u74 Z698 74),(R Z7139 u71 71),(R u74 Z698 74),(R u74 Z698 74)⟩,(R u57 Z2076 57),(R u56 Z3272 56),(R Z5997 u104 104)⟩,⟨⟨(R u91 Z971 91),(R Z7533 u82 82),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z2317 101),Z3632,(R Z6456 u88 88)⟩,⟨⟨(R u27 Z1395 27),(R (R Z7775 u104 104) u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2567 u52 52) u54 54),(R Z3988 u8 8),(R Z6721 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z6734 u71 71) u82 82),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u27 Z1400 27),(R Z7806 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 Z2581 116),(R Z4024 u8 8)⟩,⟨⟨(R u65 Z443 65),(R (R Z6954 u70 70) u82 82),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1760,(R u121 Z2940 121),Z4648⟩,⟨⟨Z724,(R (R Z7150 u71 71) u104 104),Z724,Z724⟩,Z2122,(R u56 Z3279 56),(R Z6026 u128 128)⟩,⟨⟨Z992,(R (R (R Z7545 u82 82) u104 104) u128 128),Z992,Z992⟩,(R Z2350 u38 38),Z3641,(R (R Z6461 u88 88) u104 104)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6823 u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1496 u94 94),(R u116 Z2688 116),Z4252⟩,⟨⟨Z570,(R Z6995 u70 70),Z570,Z570⟩,Z1819,(R u121 Z2981 121),(R Z4756 u8 8)⟩,⟨⟨(R Z772 u71 71),(R (R Z7345 u94 94) u104 104),(R Z772 u71 71),(R Z772 u71 71)⟩,Z2170,Z3375,(R (R Z6098 u70 70) u128 128)⟩,⟨⟨Z1158,(R Z7654 u88 88),Z1158,Z1158⟩,Z2382,Z3721,(R Z6498 u94 94)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R Z6861 u104 104),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,(R u91 Z1580 91),(R u56 Z2807 56),Z4464⟩,⟨⟨Z608,(R (R Z7060 u71 71) u104 104),Z608,Z608⟩,(R u101 Z1890 101),Z3105,(R Z4844 u8 8)⟩,⟨⟨Z812,(R (R Z7426 u88 88) u104 104),Z812,Z812⟩,(R u108 Z2255 108),Z3446,(R Z6245 u88 88)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7695 u94 94),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2433,Z3786,Z6562⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),(R (R Z6918 u70 70) u82 82),(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38),(R (R (R (R Z270 u2 2) u8 8) u22 22) u38 38)⟩,(R (R Z1655 u94 94) u128 128),(R u56 Z2879 56),Z4548⟩,⟨⟨Z671,(R (R Z7116 u71 71) u88 88),Z671,Z671⟩,(R u37 Z1971 37),Z3219,Z5894⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7467 u104 104) u128 128),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z2276,Z3572,(R Z6362 u82 82)⟩,⟨⟨(R u91 Z1381 91),(R Z7740 u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2474 108),Z3863,(R Z6622 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6747 u71 71) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1421 91),(R (R Z7817 u104 104) u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2619 u52 52),(R Z4044 u8 8)⟩,⟨⟨(R u74 Z506 74),(R (R Z6972 u70 70) u88 88),(R u74 Z506 74),(R u74 Z506 74)⟩,Z1765,(R u57 Z2949 57),Z4668⟩,⟨⟨Z732,(R (R Z7172 u71 71) u128 128),Z732,Z732⟩,(R u108 Z2144 108),Z3317,(R Z6040 u70 70)⟩,⟨⟨Z1006,(R (R (R Z7635 u88 88) u94 94) u104 104),Z1006,Z1006⟩,(R Z2355 u38 38),Z3661,(R Z6469 u88 88)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6831 u94 94) u104 104),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1521 u22 22),(R (R u116 Z2695 116) u120 120),Z4308⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z7001 u70 70) u104 104),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,(R u108 Z1846 108),(R u57 (R u27 Z3015 27) 57),(R Z4761 u8 8)⟩,⟨⟨(R Z776 u71 71),(R Z7362 u104 104),(R Z776 u71 71),(R Z776 u71 71)⟩,(R Z2195 u44 44),Z3382,(R (R Z6113 u71 71) u82 82)⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R (R Z7661 u88 88) u104 104),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,Z2392,Z3743,(R (R Z6504 u94 94) u104 104)⟩⟩,⟨⟨⟨Z175,(R Z6877 u128 128),Z175,Z175⟩,(R u91 Z1591 91),(R u56 Z2813 56),Z4484⟩,⟨⟨Z639,(R (R Z7085 u71 71) u82 82),Z639,Z639⟩,(R u101 Z1898 101),(R u121 Z3138 121),(R Z4853 u8 8)⟩,⟨⟨Z819,(R Z7434 u94 94),Z819,Z819⟩,(R u108 Z2262 108),Z3472,Z6258⟩,⟨⟨(R Z1331 u10 10),(R (R Z7704 u94 94) u128 128),(R Z1331 u10 10),(R Z1331 u10 10)⟩,Z2438,Z3792,(R Z6570 u104 104)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z6924 u70 70) u104 104),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2916 57),Z4568⟩,⟨⟨Z679,(R (R (R Z7127 u71 71) u94 94) u128 128),Z679,Z679⟩,(R u101 Z1995 101),(R Z3258 u128 128),Z5969⟩,⟨⟨(R (R Z904 u2 2) u22 22),(R (R (R Z7514 u82 82) u94 94) u104 104),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,(R u37 Z2291 37),Z3578,(R (R Z6371 u82 82) u104 104)⟩,⟨⟨(R u91 Z1385 91),(R (R Z7747 u104 104) u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2537 u117 117),Z3873,Z6653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6797 u82 82),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1426 91),(R u116 Z2627 116),Z4116⟩,⟨⟨(R u74 Z510 74),(R (R Z6977 u70 70) u88 88),(R u74 Z510 74),(R u74 Z510 74)⟩,Z1788,(R u121 Z2973 121),Z4692⟩,⟨⟨Z742,(R (R Z7312 u82 82) u104 104),Z742,Z742⟩,(R u108 Z2154 108),Z3339,(R (R Z6055 u70 70) u88 88)⟩,⟨⟨(R (R Z1036 u82 82) u88 88),(R (R (R Z7642 u88 88) u94 94) u128 128),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,Z2374,Z3690,(R Z6486 u88 88)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6847 u128 128),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1525 u22 22),(R u37 Z2712 37),Z4412⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R (R Z7011 u70 70) u104 104),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,(R u116 Z1854 116),(R u121 (R u91 Z3041 91) 121),(R Z4785 u8 8)⟩,⟨⟨Z784,(R Z7375 u104 104),Z784,Z784⟩,(R u108 Z2203 108),Z3390,(R (R Z6125 u71 71) u94 94)⟩,⟨⟨(R (R Z1222 u8 8) u22 22),(R Z7676 u88 88),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,Z2406,Z3754,(R (R Z6530 u94 94) u128 128)⟩⟩,⟨⟨⟨Z190,(R (R (R Z6890 u70 70) u71 71) u94 94),Z190,Z190⟩,Z1606,(R (R Z2853 u117 117) u120 120),Z4512⟩,⟨⟨Z644,(R (R Z7090 u71 71) u82 82),Z644,Z644⟩,(R u118 (R u101 Z1939 101) 118),Z3158,Z5145⟩,⟨⟨Z823,(R Z7445 u104 104),Z823,Z823⟩,(R u108 Z2267 108),Z3508,(R Z6305 u94 94)⟩,⟨⟨(R u27 Z1365 27),(R (R (R Z7711 u94 94) u104 104) u128 128),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2445,Z3826,Z6581⟩⟩,⟨⟨⟨(R (R (R (R Z403 u70 70) u71 71) u88 88) u104 104),(R (R Z6934 u70 70) u88 88),(R (R (R (R Z403 u70 70) u71 71) u88 88) u104 104),(R (R (R (R Z403 u70 70) u71 71) u88 88) u104 104)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2925 57),Z4588⟩,⟨⟨Z686,(R Z7132 u71 71),Z686,Z686⟩,(R u56 Z2028 56),Z3263,Z5990⟩,⟨⟨(R u27 Z941 27),(R Z7529 u82 82),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z2311 101),Z3613,(R (R Z6450 u88 88) u94 94)⟩,⟨⟨(R u91 Z1390 91),(R Z7770 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2562 u52 52) u54 54),(R Z3976 u8 8),(R (R Z6713 u70 70) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z6818 u88 88) u94 94),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1447,(R u116 Z2677 116),Z4224⟩,⟨⟨(R u27 Z531 27),(R (R (R Z6984 u70 70) u94 94) u104 104),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1813,(R u121 Z2977 121),Z4728⟩,⟨⟨Z754,(R (R Z7335 u88 88) u104 104),Z754,Z754⟩,(R u108 (R u74 Z2158 74) 108),Z3353,(R Z6068 u70 70)⟩,⟨⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z7647 u88 88),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,Z2378,Z3713,(R (R Z6491 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6854,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u27 Z1559 27),(R u118 (R u86 Z2798 86) 118),Z4436⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R (R Z7026 u70 70) u128 128),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,(R u116 (R u108 Z1864 108) 116),(R (R Z3077 u44 44) u52 52),(R Z4831 u8 8)⟩,⟨⟨(R Z803 u8 8),(R (R Z7403 u82 82) u104 104),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u108 Z2250 108),Z3437,(R Z6145 u71 71)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7687 u88 88) u128 128),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2429,Z3775,(R Z6538 u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6895 u70 70) u71 71),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1626,(R Z2858 u117 117),Z4528⟩,⟨⟨(R Z666 u69 69),(R (R Z7109 u71 71) u88 88),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u37 Z1961 37),(R u118 Z3192 118),Z5718⟩,⟨⟨Z828,(R Z7460 u128 128),Z828,Z828⟩,(R u108 Z2272 108),Z3545,Z6325⟩,⟨⟨(R u27 Z1377 27),(R Z7733 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2455,Z3854,(R Z6606 u104 104)⟩⟩,⟨⟨⟨(R Z429 u10 10),(R (R Z6949 u70 70) u82 82),(R Z429 u10 10),(R Z429 u10 10)⟩,(R (R Z1734 u2 2) u38 38),(R u121 Z2931 121),Z4620⟩,⟨⟨Z701,(R Z7140 u71 71),Z701,Z701⟩,(R u121 Z2093 121),(R u56 Z3273 56),(R Z5998 u104 104)⟩,⟨⟨(R u91 Z973 91),(R (R Z7538 u82 82) u128 128),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z2320 101),Z3633,(R Z6457 u88 88)⟩,⟨⟨(R u27 Z1396 27),(R Z7786 u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u118 (R u116 Z2568 116) 118),(R Z4008 u8 8),(R (R Z6723 u70 70) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17599 ok17599)
