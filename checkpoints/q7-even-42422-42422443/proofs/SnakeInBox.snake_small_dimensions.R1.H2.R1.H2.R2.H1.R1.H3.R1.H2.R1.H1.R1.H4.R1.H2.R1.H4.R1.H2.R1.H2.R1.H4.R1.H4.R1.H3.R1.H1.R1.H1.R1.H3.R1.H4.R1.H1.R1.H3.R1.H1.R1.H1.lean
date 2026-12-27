import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s10529 : Store4 := (node (node (node (node (node (lf 57349) (lf 14967038163) (lf 90169349013516) (lf 57349)) (node (lf 101715631349909) (lf 136355549839528) (lf 1818718) (lf 101715631349909)) (node (lf 8412490009117514285188) (lf 17114816699) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325083) (lf 3195229) (lf 12819325083) (lf 12819325083))) (node (node (lf 1220741) (lf 14832853147) (lf 1163278) (lf 1220741)) (node (lf 51129505521685) (lf 9298226494919463764140) (lf 51129505521685) (lf 51129505521685)) (node (lf 128655344107682) (lf 1153061709118554334) (lf 128655344107682) (lf 128655344107682)) (node (lf 141300197744817) (lf 3342703) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 918828892453707908) (lf 69825364451359) (lf 87971265249306) (lf 918828892453707908)) (node (lf 52228882915343) (lf 8657969261) (lf 52228882915343) (lf 52228882915343)) (node (lf 11879702695) (lf 3244301) (lf 11879702695) (lf 11879702695)) (node (lf 1695949) (lf 1080987066341130268) (lf 1695949) (lf 1695949))) (node (node (lf 10403094675) (lf 15369789603) (lf 96768029491236) (lf 10403094675)) (node (lf 12953329823) (lf 16980549861) (lf 12953329823) (lf 12953329823)) (node (lf 134152768102548) (lf 3309873) (lf 134152768102548) (lf 134152768102548)) (node (lf 7449731087) (lf 1080987068757049408) (lf 7449731087) (lf 7449731087)))) (node (node (node (lf 90119) (lf 5839167513) (lf 122055186694156) (lf 90119)) (node (lf 85232590957989897410068490) (lf 16846266603) (lf 122060555403356) (lf 85232590957989897410068490)) (node (lf 11745435815) (lf 141304224768221) (lf 11745435815) (lf 11745435815)) (node (lf 8523341855) (lf 3211615) (lf 8523341855) (lf 8523341855))) (node (node (lf 11074183301) (lf 14698569883) (lf 130851414065166) (lf 11074183301)) (node (lf 88521223397525) (lf 69826572574767) (lf 88521223397525) (lf 88521223397525)) (node (lf 59926672416781) (lf 1148555359906676926) (lf 59926672416781) (lf 59926672416781)) (node (lf 869299194036617376) (lf 3449251) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 9961593105864873598986) (lf 12913288357382577569822) (lf 120956614574106) (lf 9961593105864873598986)) (node (lf 122608365609119) (lf 16175177905) (lf 122608365609119) (lf 122608365609119)) (node (lf 16040452239) (lf 3162383) (lf 16040452239) (lf 16040452239)) (node (lf 1925327) (lf 1080987066475347998) (lf 1925327) (lf 1925327))) (node (node (lf 83418980732527781374738436) (lf 16443613413) (lf 129753378816036) (lf 83418980732527781374738436)) (node (lf 12953329817) (lf 16443547829) (lf 12953329817) (lf 12953329817)) (node (lf 1515671) (lf 3473719) (lf 1515671) (lf 1515671)) (node (lf 14966972559) (lf 1080987070099226708) (lf 14966972559) (lf 14966972559)))) (node (node (node (lf 1204357) (lf 1549304248285167640) (lf 8781650055176219508748) (lf 1204357)) (node (lf 981886983818403986) (lf 2056427) (lf 130857722298476) (lf 981886983818403986)) (node (lf 1384615) (lf 139104664527069) (lf 1384615) (lf 1384615)) (node (lf 12819325103) (lf 3457383) (lf 12819325103) (lf 12819325103))) (node (node (lf 11275534468) (lf 1567320846287716380) (lf 90169885884436) (lf 11275534468)) (node (lf 121506572230797) (lf 110621361578709332567638062) (lf 121506572230797) (lf 121506572230797)) (node (lf 11611185293) (lf 70926889525313) (lf 11611185293) (lf 11611185293)) (node (lf 1753294) (lf 3416479) (lf 1753294) (lf 1753294))) (node (node (lf 1319055) (lf 9371954918371161129118) (lf 90170691190816) (lf 1319055)) (node (lf 122608365592719) (lf 2007251) (lf 122608365592719) (lf 122608365592719)) (node (lf 11216124826914795126824) (lf 3277077) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832738445) (lf 8855247897879028072492) (lf 14832738445) (lf 14832738445))) (node (node (lf 6641530511650192507012) (lf 196819494387750) (lf 1441840) (lf 6641530511650192507012)) (node (lf 1351843) (lf 17249018041) (lf 1351843) (lf 1351843)) (node (lf 8120639541) (lf 3342667) (lf 8120639541) (lf 8120639541)) (node (lf 14430134419) (lf 1144046261780856944) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 1409392645) (lf 6376087579) (lf 87970459942926) (lf 1409392645)) (node (lf 51129505521691) (lf 9298240007368016167116) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515689) (lf 70927023726687) (lf 1515689) (lf 1515689)) (node (lf 17114325167) (lf 3162479) (lf 17114325167) (lf 17114325167))) (node (node (lf 1155085) (lf 9298167940976811278492) (lf 122055723565076) (lf 1155085)) (node (lf 1302559) (lf 7584211053) (lf 1302559) (lf 1302559)) (node (lf 130304007577741) (lf 9482770504547611443392) (lf 130304007577741) (lf 130304007577741)) (node (lf 745551) (lf 1080958476085649452) (lf 745551) (lf 745551))) (node (node (lf 1450145) (lf 1153045214564941984) (lf 122056528871456) (lf 1450145)) (node (lf 1318945) (lf 8389599349) (lf 1318945) (lf 1318945)) (node (lf 8855301943827497320616) (lf 3277089) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 909391) (lf 9372026947921477763116) (lf 909391) (lf 909391))) (node (node (lf 2214797333) (lf 16175128805) (lf 130853695766576) (lf 2214797333)) (node (lf 125906229436579) (lf 17114833147) (lf 125906229436579) (lf 125906229436579)) (node (lf 12416622745) (lf 3293521) (lf 12416622745) (lf 12416622745)) (node (lf 134155184283858) (lf 81373255860236) (lf 134155184283858) (lf 134155184283858))))) (node (node (node (node (lf 90117) (lf 14967038103) (lf 96766418878476) (lf 90117)) (node (lf 12416393365) (lf 1925227) (lf 1933420) (lf 12416393365)) (node (lf 8412526037914533249156) (lf 2072701) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16845856923) (lf 3277149) (lf 16845856923) (lf 16845856923))) (node (node (lf 1351813) (lf 14967070931) (lf 120955809267726) (lf 1351813)) (node (lf 51129505521677) (lf 9298240007367613317292) (lf 51129505521677) (lf 51129505521677)) (node (lf 128655344124066) (lf 1153061709118554302) (lf 128655344124066) (lf 128655344124066)) (node (lf 141300197744801) (lf 3482023) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 1171471) (lf 69825364418591) (lf 90170288537626) (lf 1171471)) (node (lf 88521357615255) (lf 7584194609) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819243183) (lf 3260685) (lf 12819243183) (lf 12819243183)) (node (lf 1794253) (lf 8855211861385427648542) (lf 1794253) (lf 1794253))) (node (node (lf 10403111059) (lf 1876069) (lf 1343524) (lf 10403111059)) (node (lf 15100813471) (lf 16980549845) (lf 15100813471) (lf 15100813471)) (node (lf 1396149973103722518) (lf 3326257) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1827023) (lf 1117015865776078912) (lf 1827023) (lf 1827023)))) (node (node (node (lf 155655) (lf 8120885273) (lf 129751768203276) (lf 155655)) (node (lf 120409073868947) (lf 1941739) (lf 129757136912476) (lf 120409073868947)) (node (lf 15503581351) (lf 141304224719085) (lf 15503581351) (lf 15503581351)) (node (lf 12953575611) (lf 3318163) (lf 12953575611) (lf 12953575611))) (node (node (lf 1543626759) (lf 16846119067) (lf 140747018862606) (lf 1543626759)) (node (lf 121506840682651) (lf 69826438324271) (lf 121506840682651) (lf 121506840682651)) (node (lf 59926403915789) (lf 2105473) (lf 59926403915789) (lf 59926403915789)) (node (lf 1153027620231119008) (lf 3187075) (lf 1153027620231119008) (lf 1153027620231119008))) (node (node (lf 113261375897743) (lf 12913288357382309134366) (lf 122056126218266) (lf 113261375897743)) (node (lf 87421577519247) (lf 141303419347121) (lf 87421577519247) (lf 87421577519247)) (node (lf 8781505959783715618958) (lf 3211535) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925339) (lf 9372026940224896368670) (lf 1925339) (lf 1925339))) (node (node (lf 83418980840616371656237060) (lf 15906676901) (lf 130852890460196) (lf 83418980840616371656237060)) (node (lf 15100813465) (lf 16443416757) (lf 15100813465) (lf 15100813465)) (node (lf 1564823) (lf 3350935) (lf 1564823) (lf 1564823)) (node (lf 16040714383) (lf 1080987070233444438) (lf 16040714383) (lf 16040714383)))) (node (node (node (lf 1335429) (lf 6376104027) (lf 81373390077966) (lf 1335429)) (node (lf 981886983952621714) (lf 1941613) (lf 140753327095916) (lf 981886983952621714)) (node (lf 11879653541) (lf 1153060609606975724) (lf 11879653541) (lf 11879653541)) (node (lf 12819325087) (lf 3178861) (lf 12819325087) (lf 12819325087))) (node (node (lf 106507) (lf 1567320846287667228) (lf 96766955749396) (lf 106507)) (node (lf 121506840682645) (lf 110621361578709332299202606) (lf 121506840682645) (lf 121506840682645)) (node (lf 15906218149) (lf 70926621089857) (lf 15906218149) (lf 15906218149)) (node (lf 1884366) (lf 3441023) (lf 1884366) (lf 1884366))) (node (node (lf 1450127) (lf 141302345490593) (lf 96767761055776) (lf 1450127)) (node (lf 8191075032088930599054) (lf 2056419) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11216124835161333678124) (lf 3162395) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15906480269) (lf 1008922876306948140) (lf 15906480269) (lf 15906480269))) (node (node (lf 7822122132367603810436) (lf 1892579) (lf 120958090969136) (lf 7822122132367603810436)) (node (lf 1368227) (lf 140754200461496) (lf 1368227) (lf 1368227)) (node (lf 4362543145) (lf 3178833) (lf 4362543145) (lf 4362543145)) (node (lf 6241820693) (lf 1135043460572610680) (lf 6241820693) (lf 6241820693)))) (node (node (node (lf 2483134469) (lf 14967087323) (lf 90169483231246) (lf 2483134469)) (node (lf 15944730714125) (lf 9298240007368016167084) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550774947) (lf 14093889002893577273406) (lf 12550774947) (lf 12550774947)) (node (lf 17114325151) (lf 3211631) (lf 17114325151) (lf 17114325151))) (node (node (lf 1206980094170578948) (lf 9298154428528259072156) (lf 129752305074196) (lf 1206980094170578948)) (node (lf 18144022454287) (lf 62129856946225) (lf 18144022454287) (lf 18144022454287)) (node (lf 1062946280693858444) (lf 9482761497348356702400) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 876623) (lf 8855211858086892765208) (lf 876623) (lf 876623))) (node (node (lf 96767761825932) (lf 140752589668512) (lf 130852622024736) (lf 96767761825932)) (node (lf 1297054836638056472) (lf 8121131061) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1387172460663054356) (lf 3326241) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 647183) (lf 1080987067549089838) (lf 647183) (lf 647183))) (node (node (lf 10268893333) (lf 16712081639) (lf 140749300564016) (lf 10268893333)) (node (lf 125906229436549) (lf 16980598971) (lf 125906229436549) (lf 125906229436549)) (node (lf 16711622837) (lf 3342673) (lf 16711622837) (lf 16711622837)) (node (lf 120960574963860) (lf 84671790792716) (lf 120960574963860) (lf 120960574963860))))) (node (node (node (node (lf 155653) (lf 122060220809366) (lf 1146892) (lf 155653)) (node (lf 1269787) (lf 7449976939) (lf 1949806) (lf 1269787)) (node (lf 8412526040113757855876) (lf 14020102025499227619436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 137451705688218) (lf 3342685) (lf 137451705688218) (lf 137451705688218))) (node (node (lf 10000375941) (lf 16846151899) (lf 122055320911886) (lf 10000375941)) (node (lf 51129237020685) (lf 69826572574827) (lf 51129237020685) (lf 51129237020685)) (node (lf 26941055082509) (lf 1153061709118423230) (lf 26941055082509) (lf 26941055082509)) (node (lf 141300197695665) (lf 3252619) (lf 141300197695665) (lf 141300197695665))) (node (node (lf 9961593097067773902854) (lf 12913288357382577635406) (lf 96767358402586) (lf 9961593097067773902854)) (node (lf 105014166282395) (lf 8657969201) (lf 105014166282395) (lf 105014166282395)) (node (lf 11745419407) (lf 3293453) (lf 11745419407) (lf 11745419407)) (node (lf 1925325) (lf 1008911880250982430) (lf 1925325) (lf 1925325))) (node (node (lf 14161240211) (lf 15906676963) (lf 120957285662756) (lf 14161240211)) (node (lf 10805813401) (lf 16980549813) (lf 10805813401) (lf 10805813401)) (node (lf 1564857) (lf 3506485) (lf 1564857) (lf 1564857)) (node (lf 1958095) (lf 1135030264285593664) (lf 1958095) (lf 1958095)))) (node (node (node (lf 548871) (lf 991317) (lf 130851279847436) (lf 548871)) (node (lf 981871590655615122) (lf 1958123) (lf 130856648556636) (lf 981871590655615122)) (node (lf 1035923583082487970) (lf 141304224719069) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12953575583) (lf 3342687) (lf 12953575583) (lf 12953575583))) (node (node (lf 2617368583) (lf 1810525) (lf 8781650056275731136526) (lf 2617368583)) (node (lf 86322065875085) (lf 110621361578709332567834702) (lf 86322065875085) (lf 86322065875085)) (node (lf 11879686309) (lf 70926889590897) (lf 11879686309) (lf 11879686309)) (node (lf 1153027620231053472) (lf 3219847) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 1171597) (lf 123710025195735) (lf 130852219371546) (lf 1171597)) (node (lf 105014032031887) (lf 1153054011731837104) (lf 105014032031887) (lf 105014032031887)) (node (lf 1450033) (lf 3326223) (lf 1450033) (lf 1450033)) (node (lf 128657491869900) (lf 1008922876038512680) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 99516071190675) (lf 134706081079461) (lf 140748495257636) (lf 99516071190675)) (node (lf 8265006124671624773784) (lf 1693423836756607032) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 104465954029718) (lf 3162443) (lf 104465954029718) (lf 104465954029718)) (node (lf 22549495886) (lf 1117024664016584816) (lf 22549495886) (lf 22549495886)))) (node (node (node (lf 1335443) (lf 8255152219) (lf 84671925010446) (lf 1335443)) (node (lf 1286173) (lf 13429734148749317144620) (lf 140753461313646) (lf 1286173)) (node (lf 1384613) (lf 1153060609606975708) (lf 1384613) (lf 1384613)) (node (lf 17114325179) (lf 3309933) (lf 17114325179) (lf 17114325179))) (node (node (lf 122891) (lf 8265136760400524181660) (lf 1212436) (lf 122891)) (node (lf 990879889489084556) (lf 9372026984762365821102) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15906218125) (lf 9482770506747171700928) (lf 15906218125) (lf 15906218125)) (node (lf 1884374) (lf 123155503407128) (lf 1884374) (lf 1884374))) (node (node (lf 1319053) (lf 141302345474209) (lf 1310752) (lf 1319053)) (node (lf 8191210140627843104910) (lf 2056403) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11879702697) (lf 3195163) (lf 11879702697) (lf 11879702697)) (node (lf 129757137707148) (lf 8855401020266358947884) (lf 129757137707148) (lf 129757137707148))) (node (node (lf 10671546515) (lf 1958119) (lf 122057602613296) (lf 10671546515)) (node (lf 1859747) (lf 8523849851) (lf 1859747) (lf 1859747)) (node (lf 8120705081) (lf 3211601) (lf 8120705081) (lf 8120705081)) (node (lf 121510330785941) (lf 78074720927756) (lf 121510330785941) (lf 121510330785941)))) (node (node (node (lf 2483200005) (lf 14832853203) (lf 96766553096206) (lf 2483200005)) (node (lf 51129237069837) (lf 8855504637150434525356) (lf 51129237069837) (lf 51129237069837)) (node (lf 128654538801314) (lf 141304358985951) (lf 128654538801314) (lf 128654538801314)) (node (lf 1581121) (lf 3285391) (lf 1581121) (lf 1581121))) (node (node (lf 1206988890263601156) (lf 9298167940976408625308) (lf 130851816718356) (lf 1206988890263601156)) (node (lf 52229017165851) (lf 8657969263) (lf 52229017165851) (lf 52229017165851)) (node (lf 1433647) (lf 3178765) (lf 1433647) (lf 1433647)) (node (lf 876635) (lf 1080987066072694808) (lf 876635) (lf 876635))) (node (node (lf 1204243) (lf 6913040483) (lf 140748226822176) (lf 1204243)) (node (lf 1297071879269613592) (lf 8389566517) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 101716973625493) (lf 3178801) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449862223) (lf 1080987067951743028) (lf 7449862223) (lf 7449862223))) (node (node (lf 10805780631) (lf 16175128745) (lf 8781650074967428808752) (lf 10805780631)) (node (lf 6641602578041397330052) (lf 17114816747) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953526425) (lf 3227993) (lf 12953526425) (lf 12953526425)) (node (lf 134155184283796) (lf 87970325725196) (lf 134155184283796) (lf 134155184283796))))) (node (node (node (node (lf 548869) (lf 712789) (lf 120955675049996) (lf 548869)) (node (lf 85232590831888008332066826) (lf 15906726115) (lf 2097280) (lf 85232590831888008332066826)) (node (lf 6912548903) (lf 141304224768237) (lf 6912548903) (lf 6912548903)) (node (lf 8523358271) (lf 3162463) (lf 8523358271) (lf 8523358271))) (node (node (lf 11074117765) (lf 14967070875) (lf 129751902421006) (lf 11074117765)) (node (lf 10478164982626875818004) (lf 62129856929839) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 59926672416805) (lf 1153061708313116862) (lf 59926672416805) (lf 59926672416805)) (node (lf 141300197695649) (lf 3408249) (lf 141300197695649) (lf 141300197695649))) (node (node (lf 9961593105863866925062) (lf 12913148743045081579550) (lf 1261594) (lf 9961593105863866925062)) (node (lf 122606352326811) (lf 17248952557) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819226767) (lf 3326221) (lf 12819226767) (lf 12819226767)) (node (lf 1794255) (lf 8855301933377975222302) (lf 1794255) (lf 1794255))) (node (node (lf 29139004497941) (lf 130307497681061) (lf 122056797306916) (lf 29139004497941)) (node (lf 12953329821) (lf 16443547861) (lf 12953329821) (lf 12953329821)) (node (lf 1515687) (lf 3424567) (lf 1515687) (lf 1515687)) (node (lf 1695887) (lf 9372026958916594040896) (lf 1695887) (lf 1695887)))) (node (node (node (lf 548883) (lf 696345) (lf 140746884644876) (lf 548883)) (node (lf 981886983952629915) (lf 1925347) (lf 130856782774366) (lf 981886983952629915)) (node (lf 1384489) (lf 141304224653533) (lf 1384489) (lf 1384489)) (node (lf 17114341567) (lf 3514795) (lf 17114341567) (lf 17114341567))) (node (node (lf 1384601) (lf 1567303803656110108) (lf 87970862596116) (lf 1384601)) (node (lf 121506572230805) (lf 110620845065368920025317422) (lf 121506572230805) (lf 121506572230805)) (node (lf 15906250925) (lf 70926889590849) (lf 15906250925) (lf 15906250925)) (node (lf 1153027619828400288) (lf 3391869) (lf 1153027619828400288) (lf 1153027619828400288))) (node (node (lf 11879440525) (lf 140202833862815) (lf 140747824168986) (lf 11879440525)) (node (lf 122608365592731) (lf 2056437) (lf 122608365592731) (lf 122608365592731)) (node (lf 35737416605737) (lf 3178773) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906611405) (lf 1080987067146436648) (lf 15906611405) (lf 15906611405))) (node (node (lf 117110136316053) (lf 1892455) (lf 8781650068370359042084) (lf 117110136316053)) (node (lf 11208532131) (lf 17249018101) (lf 11208532131) (lf 11208532131)) (node (lf 3825639449) (lf 3195211) (lf 3825639449) (lf 3825639449)) (node (lf 14430150867) (lf 1135039062526099568) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 10872832132) (lf 6241869851) (lf 87970459942926) (lf 10872832132)) (node (lf 18143888236557) (lf 13429788193594314407980) (lf 18143888236557) (lf 18143888236557)) (node (lf 1450153) (lf 2089087) (lf 1450153) (lf 1450153)) (node (lf 12819226783) (lf 3342701) (lf 12819226783) (lf 12819226783))) (node (node (lf 221195) (lf 9298167940976811344028) (lf 120956211920916) (lf 221195)) (node (lf 990879889489035404) (lf 1974385) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 130304007577765) (lf 9482770506746634698944) (lf 130304007577765) (lf 130304007577765)) (node (lf 15436792014) (lf 123155906060318) (lf 15436792014) (lf 15436792014))) (node (node (lf 1450125) (lf 123709958095008) (lf 120957017227296) (lf 1450125)) (node (lf 8191210140627843072142) (lf 137455329886418) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16174817457) (lf 3490077) (lf 16174817457) (lf 16174817457)) (node (lf 778319) (lf 1080987067414872108) (lf 778319) (lf 778319))) (node (node (lf 14429642899) (lf 1892519) (lf 129754184122416) (lf 14429642899)) (node (lf 29140078370853) (lf 8523833435) (lf 29140078370853) (lf 29140078370853)) (node (lf 12416622761) (lf 3244369) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206549) (lf 8781289767206029213708) (lf 134705007206549) (lf 134705007206549)))) (node (node (node (lf 1155205) (lf 16846135515) (lf 8781442890692871716878) (lf 1155205)) (node (lf 18143888187405) (lf 9298240007368015970476) (lf 18143888187405) (lf 18143888187405)) (node (lf 128655344124076) (lf 141304358756543) (lf 128655344124076) (lf 128655344124076)) (node (lf 70922862469153) (lf 3309935) (lf 70922862469153) (lf 70922862469153))) (node (node (lf 1206988891270258698) (lf 1826911) (lf 140747421515796) (lf 1206988891270258698)) (node (lf 52229017165839) (lf 7584210993) (lf 52229017165839) (lf 52229017165839)) (node (lf 61026184060943) (lf 3195149) (lf 61026184060943) (lf 61026184060943)) (node (lf 12175328519692063621130) (lf 8855211860285916020764) (lf 12175328519692063621130) (lf 12175328519692063621130))) (node (node (lf 1812111379) (lf 15504023779) (lf 96768029491236) (lf 1812111379)) (node (lf 10805829785) (lf 16712114357) (lf 10805829785) (lf 10805829785)) (node (lf 134152768102564) (lf 3211569) (lf 134152768102564) (lf 134152768102564)) (node (lf 6375989263) (lf 1008922877649125440) (lf 6375989263) (lf 6375989263))) (node (node (lf 10805780629) (lf 131956832239784) (lf 1802332) (lf 10805780629)) (node (lf 8412526040113757855906) (lf 17114816731) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1531963) (lf 3178845) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 90169349013516) (lf 1761367) (lf 1761367))))))
set_option maxRecDepth 524288 in
private def p10529 : Prog := (q (q (ReplayFast.packedGroup 6 0x2dc15580b4895f028c1d541c1838212ba1d8c1d704320d9a18bc0b9062e0922115c22b076113361ba831a81030314077808089930bcc01d42ab80c2024a082c1dd020906ee0dd82aa80e702a4039438f83b60e3a25fc1cf09c90ac615d82b08193094c064445f8252117a080c133020104861458120895f072414f44ad844212fa21dc1e309ad08e611080ab04710ece15d82ae8747084c12342a985520922155c213054e0aac18d83a304910df605784ae8203008c08a80f104d60402184c1ed094a0c2211ac1cf04690bae14584d8818f089c063425183be0df2022c0bf03be084c02241f184261352037c2eb00de12d20ccc199064d06ae0f6837506e60cfc1a4838e805b00ac01681f0831b06340d5417b82f605820afc17b05be057a085c10b0295032618f80c904a101160228246871b0d341c64309814600fa0b9c1f3087505460a8817302a501060588040855b006c266426184c20542136c30905ad036e03c80da84530de41d9838b037a0ab20fcc2b703d906be03084ac80e701841d48229035e13240fc80728477008c11d4045871a0d34022408d80c6030c046426784da099c16b44fb85e60a8a1d9c1e706f20dcc1c583690492091405c81ff009606dc09e826f05650c6e0eb81ec84e307640eb848e84bb041c12e8270842f076415c81ec824304cc090409987660c6a043c2170132021a1bec21306d202fc1be44f9825200f218ac26b038908c61188315070913de250803a87bf00dc19e420d87be08341f144b783ce06c2081c0150205093e127819b064d081626e820486a70c3425b403786a60d240ef803689eb11d4060841c86ab09941aa445f8256117a173c30d05ce070a279c1db00910ffe09383fe82e30b6c0b844f1805201c2277c28503b20d9a125c2c303d908f605c81ff049508de05282a3093e08ba0dfc21303ae06fa0e1c237038608f2276c097025200fa275c319049113a60f983aa85e712940f642a38032029401d429b864e0c840b282cf05e5071614d81c50545061617282fb030a05940c8811d02bd07f600d812b0079064e0c981fc89cf028c01d40c78152031a272c30f04aa08e40e5829889c70d341bd44e1894a00ea1aec019007909861a4835c84bf098412f8017036a06cc0f1807689bf09dc0b644dd83c606ca24cc095004d0a46112829086fb091c0ff81b0864704fc024430183c212620b8c17105d9065618081950645064e0c98090860b0df418244db87560c441a6838485230a440e644d9839e0a7214ac28505290466088811889af086c24e44d583ba0d9a25ac17902c1128e07884a2828b051425a42098412036a269c0af00c2024207cc0f9002d12e605e8219010d033606684b880d307cc03444c180f605b2188c1df017e011211dc0f1098107de0e7831103ee08ea268c1d3026a0102168c2d10685133e13b81b4899b049401e44cb83be030402444c980e20bac03944c784aa08e2143c289050e0b5a262c07100e60bac0af44c3861e0a7a254c22b030602421d7c1df075d128e0998100876308a416b405f8136017a1d7c0c100890eb618582d68653073c187829885f30cec19c82f906510d460ca830106510b8613482e082c70d440b143ab842608ba18ac34700750b8e171831480eb05b403a801680bf017c04343a9815207f21d2c1e7027a012a077c0ef002d02060148080873b07cc117439983ce012a1c7c03d0002011a01bc0c1006e002e005804485630a1409f82b0870f00842544037806e128a044c0370111021e01b8086809300d40244045806a011201dc033007500fe019803e86d707ac1ce427583ca09d20f8c3a903e10d361b5834c837f0eb40df4357871e0d5a1bec3b1075d0dbe1d2837c86cf0eac1b3436d87560e621b4c3ab070d06fe1b781be86cf0db40df416386d2058a0f8c36702c501de0f88076823b04cc08e411b802a046c048408182da02040ae8070898304b408044bf83ca07321aac21f06a912f601184ac8977060c16b439f8382071c11a438b87160e7a009c12d0025041618c82b081ff02ac0d74013820a004c07f44b9819605b21aac21d05ad046608c816c851f0eb41aa4131851e04c225bc2ef067507d60fa82d6867f0eb419f419f833e121a25ac14702d912ce14882d6824303c4090436386d60d8a034c07900d10e760a484b286b70dac1ad41a9834605b4178833a826303d40914027804e04c207ec0f101f905f60be81a8868f0dac1a34131826201021acc39d06b10e061d6838089670a3415a44b1851a0732257c061035d05fe0bf828d024512b60788016834f03c409141a38346069c0b6427584ea06ca1b0c38b06c112ae0e98040895304640418030893b073c24e44a78066006404f803a872b0e2c1ca407780ee0812192c19506490dc61b881be894b0d1c1b5837a89470864060808681cf039c0d644a186a60cf21d1c38707560dca170c26505ad05ae17c832081ab0b8418a40d381a605ac06a439185ca0c521a8c3a307210c961808324823b0a2c078811c85a30e741a841af844202320d6c1af02ca06b2063c0c703fb018404641a5834a06840b641fb83f60b440fe435f82a20cfc1d6835e893f0d0c1c1c39d0705127614581cc893704d414e4499827e011a01ec0330079011e01a8046852b0aec14a434987560d221a9c3ab06a5125e0ca83010309) (q (ReplayFast.packedGroup 6 0x2f405a808e82ab09d40298478808f028c023825106060702082c1e7057a077418c837906e608a41c5836904de04140db81bd0489035602880d4829702241f8819d02d60a6c159412184ea121206ac05501aa102402c832b0026035413a812108ea076415e8133853e119a090c47d08de1044112842c81ab0cac009805904ea03540908137026502261f8808907c104de0eb82bd053e1012099c0590806048413a80590656004c06a841d00360af418582de824309d402c832b00260354230841b03ae0af40f6811d86e60da41bc838b027e059206ac1d708d6035423c82c5081a042600d812481ab107c1fb82c5053d02de23c840d085208942354013862a09d40098023024204cc08e81910212052c07e84a302ce0ba405b818500c20582009c013026e06ba009c31502420bec08e839101aa055400941cb839e072c10f821d04ce0a62056c14d015905d6197817482630b540984197839e065a0c2c2e5030905be15d82f482cb07741344035806a0592053c16f014d026601a8098862b04cc18a426183ca12b205dc0bd084a116405d844a817b098420c80bd08290ace159832d07e60ccc1f2432d86620cb41f14305860a0eb419a424583fe0912194c19f035a096c1e2403786e600dc2234125824a0b7a18ec01b012e00ea189c0210511094627382510679063606b818c861704942384261817e0982175c03900b50a26030801684d704a423841af84d60baa081c023035d00460088102839b0a240e640c78862110c0638466837f06fc266430780a2109a182c30706690bf605184c885ef0b140f64225824a006c16282de839b08940e642f3891a0afc239419f833e11c2176c41b00a6118216ec04d084105c610a817085b3074c145849a854f088c17042a5858e0ca211bc307075906e627d81b9046d0a76271828684cb13840c34235844208d2056c0ad08c506ae09f81aa809302fc0244157863a0b82048c1810121039e0ab80e682eb0b640ba826505d909860608440813710d404d840484930ffc130422b818e11120c7c4b5080900b615d8129005a04fc000818e82fb03a40be40098576002411540a780ce0b7405340498426076c01a829d037e0a9c1528049071a0922005c1db001607b216fc1db00790ace1f683ef065e0f820b4c311058e05a214fc2f305590a5627c84a5049505a60bc84be8137026c223416586920a141b3800d0601035e0b4816501ad09a618c8105056606f4137824503fe06d2093c129052a0e4c1cb8349068e0c0400084f8815b049c2384025815a0092102c28b03a607320cbc2c7098501d60cb807482f70b7c0bd41ef83de0812118c26902d60a7a0c3c1d90761054e0ed81d907ed026614281e106e1011e1098230805b04fc0f08046801307641c9836d072e0d8c1a4813f05620c04024815302a2061c0048241005a0bdc04c42f583b20d2409f82b1060201240a9815105ea061c0048241005a0262168c0a507fa0d541fc40a5814a10dc04f8456814b028c052842e80d7006403542a3803e12aa035c0a505460b4403542db814a10d2154c4830252101202fc21900bd01ce03f8072853b02fc10981db06960dd41c48049055207b2050c1b1040602841d24287817e0c8a0c2c2fb030a0c4a134c2fd0641071616381c4821304240a5417185b605c4132c305074d047e145811e838b0994143830b04d20712132c29d053e09a4132836a866f13bc19b40db817e036a1b2c4b3013a0f7a0bbc17702d904c60c181308623073c1b242b183c20ac20c9c061032508a60ee8228844f0f6c0cc83f083bf077c01a834906ce0034188415d85720572067c28503ba0eca050c0cf0302089a034c0a100d1002e1ba800b06e50a8609a82a08647078419144a1886607cc239445f89ea11121ffc45f09050ea620381f307f1098624183ff0805011e130804680e700840394385854602941d4435f895e028c26d838500020d1c273405f8032017c250835e86cb0c3c2634025804a13421abc37303d9002e14783490015056e15f81d903d9029e0ad80a706ae0d9225ac471024a118a259c09d0075127e0f381b286770dd41b9833f06920e3a19bc373042d0026004800d09dd025e04b8446863f0cec19b82f1063e05b21aac0a1080d05e6134835480df05e403741e983d2135a1d8c2bd03d90ea624f84e8862f086405e80970066077418b803b001e0cf419f836907620dd412482a5063504ae12d83f0810f04ac231401d810e0fe400e8400810f006c00c8430805302cc014400b8176002c0434395813a00da054c12f053d01c603080a900e10dae18382d6852f078410c80c109d508ee1ca822a811b0ba425a4081822608ea014c221011a02cc01482210752018404040ef81de05b2115c28505720a5a049c22b012504c6091813109650d7e04d803a80db045401184bd00da00c2155c0ab05550c5e04b84f703d7025c25c403d85e600f20e1c2a50489063e1af84f882bb076414282ae829307fc05c83a280df01bc0b082e5038502260c78326809707ac0a4836b062e012a02ec01500ba0222041c08302b9018e031801682bb057427840cd819a0df21d2c38709be06ca0bfc0b9074902260bf8088804f074405880268083074402044d381620aae110808e844f089c15544ad836201dc25e40fb83a212b207cc22109a502de07d80f8816b) (ReplayFast.packedGroup 6 0xc7c181826b06ba0d1411d8478805707cc0dc400580260014015848b0096124a015c05100be004c12982c3000a0144015840707ea086c0f180c904ea06cc206810b027e0f6a015c013000a0104028802b0097086c0f180c904a606c40d98203040209dc139805c805710dc2118029068a0cf41b0838b069200ac025405d834606a41a9826c800b0104009805d092608b40b981fb04a600141f4405d8082014402e840f058604a421f842b00320b7a02ec01304a60104161805d045a07ec1fc81f307d10176129822d03f60b0c16d83c107d2039402e4041808211c202fc40f085602d413a849480830104243405d841e0ef2020c01304a601fc202848305860084094810302760f5a01bc1b10366080c100827304ee068c11b831e805f008403f8030802701542028051000200bc0e7801308f60954187823902d202cc23a845f088a017c2194013800209d41388485057e01040008275005e121415f827504e20c6c14f8375067e004c01b8095016600ec00c84348027004c2364037861e0c440e58462805f00dc23a8473083a0e14219802100fe00c4081811108c2006c0178365088900be03f8021005d00de0008275006e09c424782bf008304040444037800209d40eb8037008210f41c2848c806f075c01b8041857e0a7c0808462806f01fc0108429091a040c018846b02220ab419e8395089a00be0398071018a030c0bb402784ea11e2000c4710002120a002c2bf019d000e1b0838b069200aa000c001009a0014001800103a20b0c24080270636126401b8420804f000c0008027000900a6094835c8003001424081d700060aa40008029005e092c1ba833f080a00fe01f809708a900be154802303ae08841258375067e00bc057837d00c2064c065808301dd00be202835d086900a602d8001800a000c2408051055200040eb824b06e60d241ba828f067e12f401483f507f6132c10c80c1027a04fc02e840c805300fc04d8023001301fc081400185520b0c083822101560aa416181d7023600042078255005212f41e083f900ee00bc1f583bd00ce082c1ee817b07d90006125837306920dd419f8023052a0d74000828908260984180843c800b0024026848103ae10141618004802f0a7c2284009801201542408017017609d421081d704960dcc1a483230909005e004800300aa1204020801708ba10ac045849480830a3407d40098006120402d82c3015a04ec1dc8275001201041fd83f5081a0864060808e808302b41618040801302b406c82c3045a021405580b9077e0f0c07180e101be0eec00483d102be03b42434009814e108400484848083075c14f83d704aa11b200bc01f00aa088405880410236005c031807700ca06c426781b5039209cc07f84d30246035c03a40ff84ea060c0c0835105ae0464177830d006205f419a402f80fe02ac12a806f0046037c01780ff0556004403282e704be12ea083c0b90786038c1eb40b9817203fc1558127064a0f641218106824f09541eb410780ee0f52081c1150061000e0018482819f09d4248408b853a056a01ac0010601000e2408003006a0154161845701160134211408b86360dcc1a48287009709d424640358902000c02682c306360dcc10981d704ea108401a848480070b0c24081d70006101c109831b06e6012c1fa803504ea1032025c2c3080e0c6c1b983690426075c0f3804b081a06c4067849e800712040ea80030586075c002c29f08c5000e16181d7000600140288423097a0c6c14a8373000200641a48437075e018422440058586075c22b831b052a0dd40028019051e07ac21b81030891000e09480330586075c109831b06120a540038003066e0a0c083848503ca108419d813d056a12f40d384b10116125a083c05108a904160828034819f09bc0ff80ce81db0ce417c819b01d9000e0018007037d04161588241064503e625b81490731033e0ee836906da091c0bf80ce816b00b4087813f0252049c131827f04de05741cd83a1067e0d341c7409386f2024c1b94099827e0572049c00906c20e2c0b7402b82520aec142813f03c2049c016830105620c8c0a882af020e0974015818902c5023e191834d01310226204813308e9005600a8480809f02c41514015802a013c162814d01aa0cac12d8088809f0054162808f009e023c18c80d5002a0b14195827504b60cac113813f082d023e06a827508b5013e05e815a802b041404780d5065609d407c8319002a024c12d804e8127114c13a841d017e06b40cf8089078e093c049401584ea0354047801501f20c6408281cf0656101409c80b481270f2c0c683e6802b023c06a832b04ea0964082804f002902260d6819f07c1013e195804f08a611e418c819f0111013e1958093009e1032049c3190295005619580f906320fc41938351064206640cd82cf05a60f2405d8093002a04c2082c08f04ea0af407cc40d00ae11e205ec1e70632075c082408f817a023c0eb827500a611e418c81ed06e6079c07c410586e603e6082822906d204f41378399047a06da05ec2bd02aa023a05ac2310255023e04780b50242075c06a827508aa07b41ba8373067e0da4253842106320cac14b8447086a03e40ca812a816b0af4090408f81aa0cac13a825902420c6415e83f1064e0d44190819903360e6415e831907e2066c1e482ff0072))) (q (ReplayFast.packedGroup 6 0x260028420800f014c001800108ce0c6c24e8375044212d419f803e800b00140808000800b0484021800b00460364175800d0012008c06c82570016001415f8043000209d41798475080602fc0248013000e003c1db834f00d2034c0128432801b0034011800b00860364175400d800a0afc00582b7000200d4201400b801a002c0048015022e000400282b7025e014400c8031028600440c581588033008c00d80d904ae001415b800103f6029401d834306b20064023843900f207cc03583cd01ee0f4a00cc48901b610da00ac00d00160024002802308ca119c024801d000e139a006c005057a0054243400b80ae008c06c8009000a0af40218407081e045c00a8257081202fc0248013000e003400783b7069e0dfc022806901a607fc10383f90362133c1d580610062071c04a80908013001415f84710002073c00282bd005a121a002c121000a0064005802303b6118c00d810905fa11ca002c0190016008c002800901161202004c1db08e600f423a40058046002c00c81e30002002400f81d3026a13441028005044606c401781c505c206cc126827b00960b8c073819f0419002600480198032008400d800b096a0b7a00cc00b0046010c00c8037000203641458135009e065c05d80d3065100de201808b08110086005802300021184045843b08cd005608b8051000204bc164803900b1002e0118275001611ac13a8057081a076c00d82fd002a1232005c00b0046076c231801b05fa11fc00d802303b600560f684c906ea0cfc04f8001039e00b404a80d90032096c21a802100020c74110828900c212a411a81f701ea07d2005c00100ae0b240048037081e10ec00a4009804603640ed80010526101c0f6800b06ea0dcc1bb837b07f60e04009836f06b610240f1800903620ea416883f903fe08cc1178079042a03740ba8210804f09d4013845a806300841c384c10061016608b800103c606c40d98203040209cc0d2816d05e20a040ab830480a303cc02e40398342050c0ac4037806e0002013c2bf08a5008e02c8454803310ec000c4830046000401381210072006410b8375067e13b421a80f10626111a01cc14d00cd009e0908001004600e424f8277004e0064028405584060152028c001004604a416181d90612085c14f83750862119419f838709da0334221401983b2006414a4027829a000c22882ad04ea0cfc22d837502b5008e011805308e1008e013805100461072013c05105da00040fe833f06ea017c0298217004d017e13a82170851016e2298053083100e601c814d00b5014602880010006010c175405180460004028805f0036118a02fc27505be0ae42424051810e000620282dd00ca018c000805100bd019e001845480a309d40ed81ed090a076c028847080bf0194240405d84ee0504086402380460174081404d809a101202dc00300b5017602f805c80cb09d40318405090a078c02681b304de11c421081d901320e2c1bc824a80c7015c202405f8226008c096806d01f9016602c800280bb044c0118081025a023407e401d86860d6419e8369014602fc1af8209003901561d280d1028e0e62028c37906e60e2c1a4810480970a2c150404186d2084c0e181f0807b004c1ab4037839e00b201ac1e3005f074c0e682d9054e0812016c30f059600b2015c187057a02f2000c2b705820002009c349017e00ac009402d851602a2015c1bb09e500a60eb833d06d203e200ec1d70745004e10981de802304bc08f400983c60282002c1e30521000e2388005000600240808115004609d41668255097a040c017807d01ca01bc00982790021004e0d981b503de0e7a004c05100060154002827500121004206801308760b1c2048137081d004e13a8055001210341fa8005059a120c124832b012601540a981f8801309d4001800500aa004c21d8271056e063c004801d0079004e002800304ea015412484830026106c214801b03b20a52009c055056e002400e82de801300bc004827d09b90026010807f01660e1c01784c504fa01dc0da400380aa014400282b70012101c2118275000604040254003891a120c001802d0052043c01784368013101400282b704ea004c214800903b2001415b802100fe040c14f841a8027004c0808005056e09d400982c7006e076c17b80b7023a00d2009c1db04ea001415b84830252004c0158019035610f2015c12905bd004e15b802100fe00bc081810f005a042423540098056104a001c34500060cf2002c013000a03540f184d700aa004c080800908060014004827500820af423c40418012001400980d504ea11e4239846103b200ac00d84c90866027411540098026001406a81e309ae0154002801301aa09d40808009080a014402082c5047e00d4025c10908c900d60ec82c5044a061c27d837506e6031c19f8349006a12ca004c051016e103401182c5091a00ac004843c802701542388005058a004c025802308160454028810304ea109c07580e909220f3c1f0813f02b6053c19d404b8026001420582c508d2006c092830680830b1420d842903b20a7a009c40504ea014424280b50841001602a80050026103c13a8051085611ec02082bf092901060808037821211b2009c013000a078c1298036800b001423b80050082004c201847b04ea078c1298433036206cc10182770346) (q (ReplayFast.packedGroup 3 0xe0058011000e00240298473014612dc0ff800300660764002800102020bb400d82fd09ce0cf41a18383001e00341c3847504ae0eac0208029041e051403d83b4801f001c004805308e60044005801b09ce0d0c1c1834106de028c13284b703fe0004149843309420e7403c8233042205c403540078022003c004800b00020a2c080800700360c5c0f3802b093a08840bc82a5089d001e007823f0016002400282ed057e079c003400f8012000400981e90012014c00581d9001e11d2009c009000207a4080846680230024029800300160764002800100b6009c0808016801f0afc14f400d83ce01540d8400b809a) (ReplayFast.packedGroup 0 0x9d42428009000e014c00581d90002004400182bf053e040423284b50611))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10529 : (runProg 5 (evenMask 217) (s10529,get4 s10529 0) p10529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h36 h38 h44 h48 h72 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6493 u30 30) u34 34) u94 94) u98 98)
  have u89 := (R (R (R (R Z6494 u30 30) u34 34) u94 94) u98 98)
  have u59 := (R (R (R (R Z6495 u30 30) u34 34) u94 94) u98 98)
  have u123 := (R (R (R (R Z6496 u30 30) u34 34) u94 94) u98 98)
  have u40 := (R (R (R (R (R Z7689 u30 30) u34 34) u94 94) u98 98) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u35 := (R u44 (R u40 (R u36 Z1823 36) 40) 44)
  have u52 := (R u44 (R u40 (R u36 Z1835 36) 40) 44)
  have u4 := (R u44 (R u40 (R u36 Z1836 36) 40) 44)
  have u68 := (R (R (R (R (R Z6829 u4 4) u30 30) u34 34) u94 94) u98 98)
  have u99 := (R (R (R (R (R Z7688 u30 30) u34 34) u35 35) u94 94) u98 98)
  have u116 := (R (R (R (R (R Z7693 u30 30) u34 34) u52 52) u94 94) u98 98)
  have u67 := (R u99 (R u68 (R u65 Z118 65) 68) 99)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s10529 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u99 Z2207 99),(R (R Z6949 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z603,(R u116 (R Z2699 u100 100) 116),(R (R (R (R Z7692 u30 30) u34 34) u94 94) u98 98),Z603⟩,⟨Z932,(R u121 Z3144 121),Z932,Z932⟩,⟨(R u85 Z1487 85),Z3743,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u101 Z2311 101),(R (R (R (R Z7118 u30 30) u34 34) u94 94) u98 98),(R u68 (R u65 Z63 65) 68)⟩,⟨Z684,Z2804,Z684,Z684⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z3258 u123 123),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1641,Z3825,Z1641,Z1641⟩⟩,⟨⟨(R Z298 u69 69),Z2398,(R (R Z7297 u34 34) u98 98),(R Z298 u69 69)⟩,⟨Z739,(R u40 Z2873 40),Z739,Z739⟩,⟨(R u85 Z1175 85),Z3375,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1889 101),(R Z5174 u48 48),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u65 Z437 65),(R u121 Z2523 121),(R (R Z7502 u34 34) u98 98),(R u65 Z437 65)⟩,⟨(R u72 Z811 72),(R u121 Z2977 121),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R Z1356 u89 89) u94 94),Z3550,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u37 Z1974 37),(R Z5734 u48 48),(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩⟩,⟨⟨⟨(R u1 Z8 1),(R u44 Z2227 44),(R (R Z6996 u34 34) u98 98),(R u1 Z8 1)⟩,⟨Z644,(R u101 Z2734 101),(R (R Z7754 u34 34) u98 98),Z644⟩,⟨(R u91 Z967 91),Z3187,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1572 27),Z3752,(R u27 Z1572 27),(R u27 Z1572 27)⟩⟩,⟨⟨(R u65 Z69 65),(R u101 Z2320 101),(R (R Z7135 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z698,Z2815,Z698,Z698⟩,⟨Z1111,(R Z3263 u123 123),Z1111,Z1111⟩,⟨(R Z1653 u94 94),Z3861,(R Z1653 u94 94),(R Z1653 u94 94)⟩⟩,⟨⟨(R Z324 u8 8),(R Z2406 u48 48),(R (R Z7356 u34 34) u98 98),(R Z324 u8 8)⟩,⟨Z760,(R u116 Z2898 116),Z760,Z760⟩,⟨(R u85 Z1190 85),Z3382,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1896 101),(R Z5294 u48 48),(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z481,(R u116 Z2578 116),(R (R Z7528 u34 34) u98 98),Z481⟩,⟨(R u72 Z820 72),(R u121 Z2981 121),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u91 Z1381 91),Z3577,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z1999 101),(R Z5798 u48 48),(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u44 Z2246 44) u48 48),Z7029,(R u65 Z21 65)⟩,⟨(R Z669 u69 69),(R u101 (R u85 Z2746 85) 101),(R (R Z7766 u34 34) u98 98),(R Z669 u69 69)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z3201,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u91 Z1590 91),Z3789,(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨(R (R u68 (R Z191 u67 67) 68) u100 100),(R (R Z2353 u38 38) u48 48),(R (R Z7205 u34 34) u98 98),(R (R u68 (R Z191 u67 67) 68) u100 100)⟩,⟨Z706,Z2830,Z706,Z706⟩,⟨(R u85 Z1127 85),Z3279,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u100 100),Z3875,(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u100 100),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u100 100)⟩⟩,⟨⟨(R u72 (R u68 Z384 68) 72),Z2432,(R (R Z7401 u34 34) u98 98),(R u72 (R u68 Z384 68) 72)⟩,⟨Z770,(R u121 Z2933 121),Z770,Z770⟩,⟨(R Z1224 u8 8),Z3417,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1940 101),Z5439,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨Z506,(R (R (R Z2618 u35 35) u52 52) u59 59),(R (R (R (R Z7633 u30 30) u34 34) u94 94) u98 98),Z506⟩,⟨(R u85 (R u65 Z862 65) 85),(R u116 Z3096 116),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1398 27),Z3670,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2106 121),(R Z5849 u48 48),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u37 Z2291 37),(R (R Z7072 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z675,Z2800,Z675,Z675⟩,⟨(R u116 (R u68 Z1035 68) 116),Z3219,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u91 Z1597 91),Z3818,(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨Z247,Z2379,(R (R Z7252 u34 34) u98 98),Z247⟩,⟨Z724,(R u40 Z2862 40),Z724,Z724⟩,⟨Z1137,Z3315,Z1137,Z1137⟩,⟨(R u37 Z1879 37),Z4355,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R u72 (R u68 Z396 68) 72),(R Z2485 u104 104),(R (R Z7448 u34 34) u98 98),(R u72 (R u68 Z396 68) 72)⟩,⟨Z777,(R u57 Z2947 57),Z777,Z777⟩,⟨Z1249,Z3472,Z1249,Z1249⟩,⟨(R u40 (R u37 Z1961 37) 40),Z5505,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩⟩,⟨⟨(R u44 Z578 44),(R u116 Z2674 116),(R (R Z7650 u34 34) u98 98),(R u44 Z578 44)⟩,⟨Z918,(R u121 Z3132 121),Z918,Z918⟩,⟨(R u91 Z1423 91),Z3694,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6907 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u99 Z2214 99),(R (R Z6972 u34 34) u98 98),(R u1 Z4 1)⟩,⟨(R u68 Z605 68),Z2700,(R (R (R (R Z7694 u30 30) u34 34) u94 94) u98 98),(R u68 Z605 68)⟩,⟨Z933,Z3158,Z933,Z933⟩,⟨(R u85 Z1493 85),Z3746,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u101 Z2313 101),(R (R Z7131 u34 34) u98 98),(R u68 (R u65 Z64 65) 68)⟩,⟨Z686,Z2805,Z686,Z686⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z3259 u123 123),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1642,Z3830,Z1642,Z1642⟩⟩,⟨⟨Z300,Z2401,(R (R Z7310 u34 34) u98 98),Z300⟩,⟨Z751,(R u40 Z2875 40),Z751,Z751⟩,⟨(R u85 Z1176 85),Z3376,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1891 101),Z5218,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u65 Z443 65),Z2541,(R (R (R (R Z7512 u30 30) u34 34) u94 94) u98 98),(R u65 Z443 65)⟩,⟨(R u72 Z812 72),(R u121 Z2978 121),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z3551,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u101 (R u99 Z1995 99) 101),(R Z5735 u48 48),(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u44 Z2233 44),(R (R Z6998 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z663,(R u101 (R u85 Z2736 85) 101),(R (R Z7756 u34 34) u98 98),Z663⟩,⟨(R u91 Z980 91),Z3195,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1580 91),Z3756,(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨(R u1 Z99 1),(R u101 Z2322 101),(R (R Z7136 u34 34) u98 98),(R u1 Z99 1)⟩,⟨Z701,Z2821,Z701,Z701⟩,⟨Z1114,Z3264,Z1114,Z1114⟩,⟨(R Z1655 u94 94),Z3866,(R Z1655 u94 94),(R Z1655 u94 94)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z2407 u48 48),(R (R Z7357 u34 34) u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨Z761,Z2900,Z761,Z761⟩,⟨Z1199,Z3384,Z1199,Z1199⟩,⟨(R u101 Z1901 101),Z5309,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z485,(R u116 Z2580 116),(R (R Z7529 u34 34) u98 98),Z485⟩,⟨(R u72 Z821 72),(R u121 Z2982 121),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u91 Z1388 91),Z3613,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2000 101),(R Z5819 u48 48),(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u37 Z2278 37),(R (R Z7043 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R Z670 u69 69),Z2753,(R (R Z7767 u34 34) u98 98),(R Z670 u69 69)⟩,⟨(R u68 Z1027 68),(R Z3206 u94 94),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u91 Z1591 91),Z3810,(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z2355 u38 38) u48 48),(R (R Z7228 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z710,Z2831,Z710,Z710⟩,⟨(R u85 Z1128 85),Z3282,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u100 100),Z3883,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u100 100),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u100 100)⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z2471,(R (R Z7424 u34 34) u98 98),(R u72 (R u68 Z385 68) 72)⟩,⟨Z772,(R u121 Z2939 121),Z772,Z772⟩,⟨(R Z1225 u8 8),Z3441,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1941 101),(R Z5474 u48 48),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z507,(R u116 (R u99 Z2623 99) 116),(R (R Z7646 u34 34) u98 98),Z507⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z3101 u108 108) u123 123),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1399 27),Z3689,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2130 44),(R Z5850 u48 48),(R u44 Z2130 44),(R u44 Z2130 44)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u101 Z2304 101),(R (R Z7085 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z676,Z2801,Z676,Z676⟩,⟨(R u85 Z1073 85),(R Z3234 u59 59),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u91 Z1598 91),Z3820,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z2380,(R (R Z7254 u34 34) u98 98),(R (R Z269 u8 8) u38 38)⟩,⟨Z726,Z2863,Z726,Z726⟩,⟨(R Z1147 u94 94),Z3316,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u37 Z1880 37),Z4962,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z7451 u34 34) u98 98),(R (R u72 Z403 72) u104 104)⟩,⟨(R (R Z799 u8 8) u48 48),(R u57 Z2950 57),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R (R Z1330 u25 25) u30 30),Z3475,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R Z5568 u48 48),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩⟩,⟨⟨(R u68 Z593 68),(R u116 Z2678 116),(R (R Z7651 u34 34) u98 98),(R u68 Z593 68)⟩,⟨Z929,(R u121 Z3138 121),Z929,Z929⟩,⟨(R u91 Z1424 91),Z3696,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6922 u34 34) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2219 u108 108) u123 123),(R (R (R (R Z6982 u30 30) u34 34) u94 94) u98 98),(R u1 Z5 1)⟩,⟨Z618,(R u37 Z2703 37),(R (R (R (R Z7695 u30 30) u34 34) u94 94) u98 98),Z618⟩,⟨Z935,(R Z3180 u30 30),Z935,Z935⟩,⟨(R (R Z1496 u89 89) u94 94),Z3749,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩⟩,⟨⟨(R u65 Z66 65),(R u101 Z2316 101),(R (R Z7132 u34 34) u98 98),(R u65 Z66 65)⟩,⟨Z689,Z2808,Z689,Z689⟩,⟨Z1107,(R Z3260 u123 123),Z1107,Z1107⟩,⟨Z1650,Z3854,Z1650,Z1650⟩⟩,⟨⟨(R Z322 u8 8),(R Z2403 u48 48),(R (R Z7333 u34 34) u98 98),(R Z322 u8 8)⟩,⟨Z753,(R u40 Z2879 40),Z753,Z753⟩,⟨(R u85 Z1186 85),Z3378,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1892 101),(R Z5261 u48 48),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u65 Z450 65),(R u116 Z2568 116),(R (R Z7525 u34 34) u98 98),(R u65 Z450 65)⟩,⟨(R u72 Z814 72),(R u121 Z2979 121),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1379 91),Z3569,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 (R u99 Z1996 99) 101),(R Z5736 u48 48),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u44 (R u36 Z2237 36) 44),(R (R Z6999 u34 34) u98 98),(R u1 Z11 1)⟩,⟨(R Z666 u69 69),(R u101 (R u85 Z2742 85) 101),(R (R Z7757 u34 34) u98 98),(R Z666 u69 69)⟩,⟨(R Z985 u67 67),Z3196,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u91 Z1585 91),Z3757,(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩,⟨⟨(R u1 Z100 1),Z2329,Z7165,(R u1 Z100 1)⟩,⟨Z702,Z2827,Z702,Z702⟩,⟨(R u85 Z1122 85),Z3275,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1656 u94 94),Z3868,(R Z1656 u94 94),(R Z1656 u94 94)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z2409,(R (R Z7360 u34 34) u98 98),(R u72 (R u68 Z380 68) 72)⟩,⟨Z764,(R Z2909 u104 104),Z764,Z764⟩,⟨Z1201,Z3390,Z1201,Z1201⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z5383 u48 48),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨Z488,Z2585,(R (R Z7530 u34 34) u98 98),Z488⟩,⟨Z826,(R (R Z3074 u52 52) u59 59),Z826,Z826⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3661,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u48 48),(R Z5847 u48 48),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z2284 37),(R (R Z7058 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z671,(R Z2776 u38 38),(R (R Z7768 u34 34) u98 98),Z671⟩,⟨(R u116 (R u68 Z1031 68) 116),(R Z3207 u94 94),(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u91 Z1592 91),Z3816,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z2377,(R (R (R (R Z7238 u30 30) u34 34) u94 94) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z721 u94 94),Z2856,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u85 Z1131 85),Z3312,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u100 100),(R Z4095 u48 48),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u100 100),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u100 100)⟩⟩,⟨⟨(R u72 (R u68 Z390 68) 72),Z2477,(R (R (R (R Z7434 u30 30) u34 34) u94 94) u98 98),(R u72 (R u68 Z390 68) 72)⟩,⟨Z774,(R u121 Z2940 121),Z774,Z774⟩,⟨(R u72 Z1233 72),Z3443,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5484,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩⟩,⟨⟨(R u91 Z550 91),(R u116 (R u99 Z2626 99) 116),(R (R Z7647 u34 34) u98 98),(R u91 Z550 91)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z3106 57),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1401 27),Z3690,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2150,(R (R Z6891 u34 34) u98 98),Z2150,Z2150⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z2307 101),(R (R Z7108 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z680,Z2802,Z680,Z680⟩,⟨(R u85 (R Z1091 u69 69) 85),Z3240,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1606,Z3823,Z1606,Z1606⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z2381,(R (R Z7255 u34 34) u98 98),(R (R Z270 u8 8) u38 38)⟩,⟨Z728,(R u40 Z2867 40),Z728,Z728⟩,⟨Z1148,Z3372,Z1148,Z1148⟩,⟨(R u37 Z1885 37),(R Z5038 u48 48),(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨Z406,(R u57 Z2490 57),(R (R Z7452 u34 34) u98 98),Z406⟩,⟨(R (R Z803 u8 8) u48 48),(R u57 Z2953 57),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1347,Z3545,Z1347,Z1347⟩,⟨(R u37 Z1972 37),(R Z5634 u48 48),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u68 Z596 68),(R u116 Z2680 116),Z7680,(R u68 Z596 68)⟩,⟨Z930,(R u121 Z3142 121),Z930,Z930⟩,⟨(R u91 Z1426 91),Z3727,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6936 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u44 (R u36 Z2225 36) 44),(R (R Z6995 u34 34) u98 98),(R u1 Z7 1)⟩,⟨Z640,(R u101 Z2732 101),(R (R (R (R Z7696 u30 30) u34 34) u94 94) u98 98),Z640⟩,⟨(R u27 Z945 27),Z3186,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1560 27),Z3750,(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨(R u65 Z67 65),(R u101 Z2317 101),(R (R Z7134 u34 34) u98 98),(R u65 Z67 65)⟩,⟨(R Z694 u30 30),Z2810,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1108,(R Z3262 u123 123),Z1108,Z1108⟩,⟨Z1651,Z3859,Z1651,Z1651⟩⟩,⟨⟨(R Z323 u8 8),(R Z2404 u48 48),(R (R (R (R Z7343 u30 30) u34 34) u94 94) u98 98),(R Z323 u8 8)⟩,⟨Z754,(R u116 Z2896 116),Z754,Z754⟩,⟨(R u85 Z1188 85),Z3380,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1895 101),Z5264,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z471,Z2574,(R (R Z7526 u34 34) u98 98),Z471⟩,⟨(R u72 Z817 72),(R u121 Z2980 121),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u91 Z1380 91),Z3575,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z5749,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u44 (R u36 Z2238 36) 44),(R (R Z7000 u34 34) u98 98),(R u1 Z16 1)⟩,⟨(R Z668 u69 69),(R u101 (R u85 Z2745 85) 101),(R (R Z7761 u34 34) u98 98),(R Z668 u69 69)⟩,⟨Z989,Z3198,Z989,Z989⟩,⟨(R u91 Z1586 91),Z3763,(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨(R u72 (R u68 Z184 68) 72),(R (R Z2351 u38 38) u48 48),(R (R Z7192 u34 34) u98 98),(R u72 (R u68 Z184 68) 72)⟩,⟨Z704,Z2829,Z704,Z704⟩,⟨(R u85 Z1125 85),Z3277,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1658 u94 94),Z3874,(R Z1658 u94 94),(R Z1658 u94 94)⟩⟩,⟨⟨(R u72 Z382 72),Z2418,(R (R Z7361 u34 34) u98 98),(R u72 Z382 72)⟩,⟨Z766,(R u121 Z2931 121),Z766,Z766⟩,⟨Z1212,Z3412,Z1212,Z1212⟩,⟨(R u101 Z1939 101),(R Z5399 u48 48),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z501,Z2594,Z7559,Z501⟩,⟨(R u65 Z859 65),(R u116 Z3089 116),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1397 27),Z3663,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2093 121),(R Z5848 u48 48),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u37 Z2285 37),(R (R Z7071 u30 30) u94 94),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z673,(R Z2777 u38 38),Z673,Z673⟩,⟨(R u116 (R u68 Z1034 68) 116),Z3211,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u91 Z1596 91),Z3817,(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z2378,(R (R Z7251 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z723 u94 94),Z2859,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1134,Z3314,Z1134,Z1134⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),(R Z4227 u48 48),(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),(R (R Z2483 u104 104) u108 108),(R (R Z7447 u34 34) u98 98),(R u72 (R u68 Z391 68) 72)⟩,⟨Z775,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z775,Z775⟩,⟨(R u72 Z1247 72),Z3456,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u40 (R u37 Z1960 37) 40),(R Z5490 u48 48),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩⟩,⟨⟨(R u91 Z554 91),(R u116 (R u99 Z2630 99) 116),(R (R Z7649 u34 34) u98 98),(R u91 Z554 91)⟩,⟨Z894,(R u57 Z3117 57),Z894,Z894⟩,⟨(R u91 Z1422 91),Z3691,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2162,Z6899,Z2162,Z2162⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u101 Z2310 101),Z7116,(R u68 (R u65 Z62 65) 68)⟩,⟨Z682,Z2803,Z682,Z682⟩,⟨(R u85 (R Z1092 u69 69) 85),Z3247,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1626,Z3824,Z1626,Z1626⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z2382,(R (R Z7256 u34 34) u98 98),(R (R Z271 u8 8) u38 38)⟩,⟨Z733,(R u40 Z2869 40),Z733,Z733⟩,⟨Z1158,Z3373,Z1158,Z1158⟩,⟨(R (R u37 Z1888 37) u38 38),Z5098,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩⟩,⟨⟨(R u1 Z411 1),(R u121 Z2516 121),(R (R Z7501 u30 30) u94 94),(R u1 Z411 1)⟩,⟨(R u72 Z808 72),(R u121 Z2976 121),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R Z1355 u89 89) u94 94),Z3546,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u37 Z1973 37),(R Z5718 u48 48),(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨(R u68 Z602 68),(R u116 (R Z2696 u100 100) 116),(R (R (R (R Z7691 u30 30) u34 34) u94 94) u98 98),(R u68 Z602 68)⟩,⟨Z931,(R u121 Z3143 121),Z931,Z931⟩,⟨Z1447,Z3742,Z1447,Z1447⟩,⟨Z2170,(R (R Z6948 u30 30) u94 94),Z2170,Z2170⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10529 ok10529)
