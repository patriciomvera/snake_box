import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s41627 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 999889283538452516) (lf 57349)) (node (lf 15235063971) (lf 1144046257351671838) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 882803943993278496) (lf 12819325087) (lf 12819325087)) (node (lf 1117024664420122792) (lf 8191093036038052151308) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 756688309946753156) (lf 3408249) (lf 999920069864292432) (lf 756688309946753156)) (node (lf 12550774947) (lf 9298167921729048674362) (lf 12550774947) (lf 12550774947)) (node (lf 1827023) (lf 107757508788275) (lf 1827023) (lf 1827023)) (node (lf 132507124990128) (lf 720654014295048206) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1253401) (lf 1144006673993547816) (lf 1253401) (lf 1253401)) (node (lf 1369129474381430828) (lf 98415417982984) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14967087323) (lf 8117206978352254140424) (lf 14967087323) (lf 14967087323)) (node (lf 17114816699) (lf 129753378816036) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357615255) (lf 9371657643955939688476) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515577) (lf 1112496869630050318) (lf 1515577) (lf 1515577)) (node (lf 70925010329633) (lf 1062924286098538504) (lf 70925010329633) (lf 70925010329633)) (node (lf 3244301) (lf 8191237158922709663770) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3391829) (lf 8781641061171104284708) (lf 1204359)) (node (lf 6641602578041397330052) (lf 9372080988917983051816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691323553) (lf 806241101328810020) (lf 106115691323553) (lf 106115691323553)) (node (lf 16846282987) (lf 8191237151226128269324) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828892453732493) (lf 94567664214060) (lf 8781713150650979549278) (lf 918828892453732493)) (node (lf 59926403915789) (lf 1144046259633373248) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 122057803939920) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 882783596854083598) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 864793392700719162) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 132504104607917) (lf 806222408020246540) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725987057749) (lf 9127854088) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105000128748) (lf 15972810812) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 7010483411371519295630) (lf 9297942725255005323292) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416524441) (lf 12013928496) (lf 12416524441) (lf 12416524441)) (node (lf 15772475619) (lf 6051171644292049518604) (lf 15772475619) (lf 15772475619)) (node (lf 3195163) (lf 6493992592248802672672) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 990888681219424304) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 1008900880974020652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 999897534573559844) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127639725) (lf 8781713105571002810380) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927837191354310790) (lf 138554572243011) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 34637904994319) (lf 1117024664016584800) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098999269653364932) (lf 120954869743667) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549813) (lf 990869991937769486) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 1135030261064368224) (lf 1286173) (lf 1286173)) (node (lf 1482931) (lf 1112485874379390988) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811344076) (lf 8191075019440519381000) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1148555360443547838) (lf 14764998748) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 53330676293657) (lf 9150449837458353291292) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860085) (lf 14899634270) (lf 68723570860085) (lf 68723570860085)) (node (lf 125909316706469) (lf 9395896332) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424553) (lf 1071944679626866720) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1237127) (lf 3309933) (lf 1062970465587003452) (lf 1237127)) (node (lf 97318121824393) (lf 8264979113515059462196) (lf 97318121824393) (lf 97318121824393)) (node (lf 876635) (lf 990888683031461936) (lf 876635) (lf 876635)) (node (lf 1648386740300103782) (lf 6493947546356924235790) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10109185075051814371347) (lf 810734804009386014) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 11745419407) (lf 806221308240166920) (lf 11745419407) (lf 11745419407)) (node (lf 16711868569) (lf 630578718649188360) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 90170691190816) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120957017759898) (lf 774702703623634968) (lf 120957017759898) (lf 120957017759898)) (node (lf 93696104730989123072213014) (lf 1112518859728715788) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862875) (lf 8117360100739585015816) (lf 140202833862875) (lf 140202833862875)) (node (lf 14167680481138641207360) (lf 8117306067439661121562) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 123705863938193) (lf 9372062967922403770396) (lf 123705863938193) (lf 123705863938193)) (node (lf 95509714816837451367415836) (lf 1112510064575086618) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892579) (lf 693631317019148300) (lf 1892579) (lf 1892579)) (node (lf 3506487) (lf 8707863089876363362336) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 90119) (lf 3539273) (lf 8117450188125295378468) (lf 90119)) (node (lf 55528088969251) (lf 1080962877890134056) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325151) (lf 98417028759584) (lf 17114325151) (lf 17114325151)) (node (lf 136355549839528) (lf 7231916387398939181068) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 1155085) (lf 3219847) (lf 1062971565098647632) (lf 1155085)) (node (lf 128655344124076) (lf 131954280824896) (lf 128655344124076) (lf 128655344124076)) (node (lf 14966972559) (lf 999906875724562483) (lf 14966972559) (lf 14966972559)) (node (lf 1007667) (lf 738668409583337486) (lf 1007667) (lf 1007667))) (node (node (lf 1261038683667218440) (lf 94567664255020) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 97318524526737) (lf 990866690986631176) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967070931) (lf 639585922467348488) (lf 14967070931) (lf 14967070931)) (node (lf 68727732019261) (lf 107763951239216) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 88521357582479) (lf 1080956280014962716) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543145) (lf 1062947927880466446) (lf 4362543145) (lf 4362543145)) (node (lf 70925010214945) (lf 8707854069482969071624) (lf 70925010214945) (lf 70925010214945)) (node (lf 3162383) (lf 990876586591518746) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3424599) (lf 999889285820432420) (lf 1089541)) (node (lf 8412526040113556504708) (lf 810742495758942252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624272032) (lf 882795691481915428) (lf 106115624272032) (lf 106115624272032)) (node (lf 1941613) (lf 990868890010124300) (lf 1941613) (lf 1941613))) (node (node (lf 1215997189164187654) (lf 16107307019) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 15906250925) (lf 131955757334600) (lf 15906250925) (lf 15906250925)) (node (lf 981902380739747986) (lf 135805524607056) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8389599349) (lf 8117450176030667472910) (lf 8389599349) (lf 8389599349))) (node (node (lf 102815008792731) (lf 1008911879311720512) (lf 102815008792731) (lf 102815008792731)) (node (lf 132503030800529) (lf 16577036300) (lf 132503030800529) (lf 132503030800529)) (node (lf 12839366271999406669852) (lf 693629113432489992) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104597410012) (lf 122058944790596) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 8191210140627843072142) (lf 8264952078723155656732) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1531963) (lf 974908) (lf 1531963) (lf 1531963)) (node (lf 59930162520101) (lf 639588118269378572) (lf 59930162520101) (lf 59930162520101)) (node (lf 3440927) (lf 8117306070738196004896) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 96765613834288) (lf 1543577607)) (node (lf 26940786663433) (lf 1144008871808401452) (lf 26940786663433) (lf 26940786663433)) (node (lf 125358554259588) (lf 1062939679999754276) (lf 125358554259588) (lf 125358554259588)) (node (lf 139104127590573) (lf 87970459942926) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88520417992841) (lf 756690508969213980) (lf 88520417992841) (lf 88520417992841)) (node (lf 61027123585039) (lf 9372063005305799114848) (lf 61027123585039) (lf 61027123585039)) (node (lf 1540295950055694358) (lf 1071978769118249054) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 9298276040562678857908) (lf 1062927585975828494) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537051025421) (lf 138554572406908) (lf 33537051025421) (lf 33537051025421)) (node (lf 1482805) (lf 882803942651101196) (lf 1482805) (lf 1482805)) (node (lf 9298154428528259072156) (lf 6493992579054663139336) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841377) (lf 130857722298476) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10625756967207516209176) (lf 131951864905756) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221977629) (lf 16577822828) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547845) (lf 130851279847436) (lf 16443547845) (lf 16443547845)) (node (lf 3440943) (lf 8707745996286051516448) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9740061028098481635332) (lf 3260783) (lf 1062957271447371844) (lf 9740061028098481635332)) (node (lf 97318121808009) (lf 1080969475765305396) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925325) (lf 1062946277069520944) (lf 1925325) (lf 1925325)) (node (lf 140203907735783) (lf 8117261024846317568014) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1677910035) (lf 1008893187614048286) (lf 1677910035) (lf 1677910035)) (node (lf 16040452239) (lf 639585921863368712) (lf 16040452239) (lf 16040452239)) (node (lf 136354475983060) (lf 8190984947447971807240) (lf 136354475983060) (lf 136354475983060)) (node (lf 2039993) (lf 10738073632) (lf 2039993) (lf 2039993))) (node (node (lf 1302559) (lf 9298023787849274884120) (lf 1302559) (lf 1302559)) (node (lf 1515671) (lf 1112519959240359948) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161194702) (lf 792708309798223880) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3252619) (lf 7231916395095520575514) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454609) (lf 6420241643651337650206) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592303) (lf 1112519960179884058) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 7231844329804901122060) (lf 16040911015) (lf 16040911015)) (node (lf 3277117) (lf 1062937481580478496) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 882795695508586532) (lf 286731)) (node (lf 88253503491431971867082756) (lf 9371810772940340330536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222010401) (lf 1062937480237834272) (lf 35738222010401) (lf 35738222010401)) (node (lf 8255283307) (lf 8707655913298387664908) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887652997285959254020) (lf 3539325) (lf 129750962896976) (lf 9887652997285959254020)) (node (lf 33538393350181) (lf 8486511185782886891584) (lf 33538393350181) (lf 33538393350181)) (node (lf 22549241928) (lf 1071964475467087940) (lf 22549241928) (lf 22549241928)) (node (lf 2056437) (lf 8781388847497343172622) (lf 2056437) (lf 2056437))) (node (node (lf 10268893321) (lf 1135001673762045996) (lf 10268893321) (lf 10268893321)) (node (lf 132503030849705) (lf 999897532694511624) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846119067) (lf 96766150443016) (lf 16846119067) (lf 16846119067)) (node (lf 70926889361469) (lf 129754184122416) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122608365609119) (lf 6420241642551826022428) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120639513) (lf 12013748250) (lf 8120639513) (lf 8120639513)) (node (lf 123710025212065) (lf 8781650052977196253192) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293455) (lf 84670985928730) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3195229) (lf 882802288551755824) (lf 2483134469)) (node (lf 6912548903) (lf 1080966176693501996) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 98417297195044) (lf 565315) (lf 565315)) (node (lf 68726792429613) (lf 76974404534284) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96217938927759) (lf 131952938606636) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390243469) (lf 1135030259721961544) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531287651155091538) (lf 8590909520) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8389566565) (lf 882783600880680974) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008776339) (lf 1135012668878323776) (lf 102815008776339) (lf 102815008776339)) (node (lf 8855301943827497320592) (lf 806232303625043980) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 139103322218715) (lf 8707556831907562078216) (lf 139103322218715) (lf 139103322218715)) (node (lf 69826438225983) (lf 14764703824) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 35736342749213) (lf 7084387479601361141788) (lf 35736342749213) (lf 35736342749213)) (node (lf 16845856923) (lf 1466448) (lf 16845856923) (lf 16845856923)) (node (lf 59930162274341) (lf 8781289767206029213708) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326241) (lf 7231916398394055458848) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9666265043505212620807) (lf 3408231) (lf 8707863098672456384560) (lf 9666265043505212620807)) (node (lf 31339370061833) (lf 9298167914032467279916) (lf 31339370061833) (lf 31339370061833)) (node (lf 14362984582) (lf 98417297588260) (lf 14362984582) (lf 14362984582)) (node (lf 9298240007368016167084) (lf 107761669537806) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 97316510998665) (lf 837755302262030364) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819243183) (lf 1144050660901109880) (lf 12819243183) (lf 12819243183)) (node (lf 14967038103) (lf 1071986461673111660) (lf 14967038103) (lf 14967038103)) (node (lf 974951) (lf 96767358402586) (lf 974951) (lf 974951))) (node (node (lf 51129505521677) (lf 1144052853481914492) (lf 51129505521677) (lf 51129505521677)) (node (lf 101167217918116) (lf 135799081926668) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332690034719) (lf 8117306057544056471560) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023611969) (lf 7231844337501482516506) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88521357598865) (lf 1080987066340999196) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723839311901) (lf 1048695) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081079461) (lf 6493947545257412608012) (lf 134706081079461) (lf 134706081079461)) (node (lf 3309873) (lf 999887084515360800) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205152083657170948) (lf 3482023) (lf 8707854102468317904964) (lf 9740205152083657170948)) (node (lf 11342749833) (lf 1080987067951611956) (lf 11342749833) (lf 11342749833)) (node (lf 128657491869900) (lf 120952453562419) (lf 128657491869900) (lf 128657491869900)) (node (lf 8855513644349823500462) (lf 6493974567954688507918) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838725143) (lf 774711504548495400) (lf 5838725143) (lf 5838725143)) (node (lf 1450033) (lf 693629112828510216) (lf 1450033) (lf 1450033)) (node (lf 136354475983000) (lf 78074452492296) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615675) (lf 130852622024736) (lf 8389615675) (lf 8389615675))) (node (node (lf 52229017165847) (lf 9371954879332323426328) (lf 52229017165847) (lf 52229017165847)) (node (lf 1466519) (lf 12013649934) (lf 1466519) (lf 1466519)) (node (lf 9371954918370892693662) (lf 1071931485487333384) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3383707) (lf 8707655920994969059354) (lf 3383707) (lf 3383707))) (node (node (lf 8265006124671624773776) (lf 8412490003615593103390) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4228243487) (lf 806234503990509600) (lf 4228243487) (lf 4228243487)) (node (lf 16712081639) (lf 8707583855704349605900) (lf 16712081639) (lf 16712081639)) (node (lf 3440961) (lf 792723699739787300) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 1071946878650286116) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 9371954888128416448552) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862534689) (lf 1071944680231256096) (lf 70922862534689) (lf 70922862534689)) (node (lf 15906726115) (lf 990868890009960460) (lf 15906726115) (lf 15906726115))) (node (node (lf 112711552966797) (lf 3211649) (lf 999920072146010204) (lf 112711552966797)) (node (lf 59927477755949) (lf 9371954901322555981888) (lf 59927477755949) (lf 59927477755949)) (node (lf 6107603027) (lf 107764153057348) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 8117360104038119899150) (lf 2023635) (lf 2023635))) (node (node (lf 12416393353) (lf 837768496401563700) (lf 12416393353) (lf 12416393353)) (node (lf 106114751766697) (lf 74775381041160) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725987057755) (lf 120955406614536) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419772) (lf 655420) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606218076303) (lf 1080958479038251036) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622837) (lf 11006271524) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 1071931486695702536) (lf 6913040483) (lf 6913040483)) (node (lf 3375385) (lf 990876589007536154) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 8117450194722365145136) (lf 11074084997)) (node (lf 15503532199) (lf 1080969475228434476) (lf 15503532199) (lf 15503532199)) (node (lf 55531042054213) (lf 990890335318802468) (lf 55531042054213) (lf 55531042054213)) (node (lf 13429788191944845590572) (lf 990868892426141708) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 783713206245908614) (lf 131956428505099) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1062946280693858444) (lf 1144052852273938504) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832804037) (lf 1071977664975962163) (lf 14832804037) (lf 14832804037)) (node (lf 16712114405) (lf 78073916162062) (lf 16712114405) (lf 16712114405))) (node (node (lf 981871590655615122) (lf 16107307080) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 434227) (lf 738667312688955404) (lf 434227) (lf 434227)) (node (lf 139103322218709) (lf 6493974564656153624584) (lf 139103322218709) (lf 139103322218709)) (node (lf 140204578824383) (lf 1048656) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 53330676293663) (lf 864776895194464284) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026781) (lf 14765416540) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369789637) (lf 90169349013516) (lf 15369789637) (lf 15369789637)) (node (lf 3309861) (lf 8707655924293503942688) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122439) (lf 3178861) (lf 990899676335603772) (lf 1122439)) (node (lf 10920724719606218145800) (lf 1080969475362652206) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120437257) (lf 96762392371248) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007367613317292) (lf 129751902421006) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 792713258540826760) (lf 1144000076923781148) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403519221927) (lf 135800423866400) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711868629) (lf 5682227753418909384712) (lf 16711868629) (lf 16711868629)) (node (lf 2023655) (lf 120956614574106) (lf 2023655) (lf 2023655))) (node (node (lf 121506840682651) (lf 1080949682676662296) (lf 121506840682651) (lf 121506840682651)) (node (lf 466995) (lf 999897532962947084) (lf 466995) (lf 466995)) (node (lf 12913153249393756520478) (lf 738665114269679624) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 70926620958785) (lf 6493992588950267789338) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 123708011454623) (lf 1117024659453181980) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570745373) (lf 882803943590625306) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 8117261023746805940236) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 8191345248612301635616) (lf 3359031) (lf 3359031)))) (node (node (node (lf 684626317392527492) (lf 3506547) (lf 8781650085962545086532) (lf 684626317392527492)) (node (lf 12416524425) (lf 8265006138411358617658) (lf 12416524425) (lf 12416524425)) (node (lf 15906611405) (lf 129754385449020) (lf 15906611405) (lf 15906611405)) (node (lf 16175194349) (lf 8117288046444081840142) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546515) (lf 92368640999464) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 738665109102297096) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869851) (lf 6493893499862860808200) (lf 6241869851) (lf 6241869851)) (node (lf 16980599003) (lf 107763145932836) (lf 16980599003) (lf 16980599003))) (node (node (lf 52228882882575) (lf 6420178592157042720796) (lf 52228882882575) (lf 52228882882575)) (node (lf 1368215) (lf 1112477078420455438) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 8781532959386884407304) (lf 70925010329693) (lf 70925010329693)) (node (lf 3227913) (lf 1062934181703024666) (lf 3227913) (lf 3227913))) (node (node (lf 6644080675) (lf 1080969474288910366) (lf 6644080675) (lf 6644080675)) (node (lf 12953575599) (lf 1112485875721568288) (lf 12953575599) (lf 12953575599)) (node (lf 16175112361) (lf 738667308729532428) (lf 16175112361) (lf 16175112361)) (node (lf 3195205) (lf 8781442902787499622436) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3375433) (lf 1062939679261163556) (lf 90117)) (node (lf 1368227) (lf 7084324435803647606824) (lf 1368227) (lf 1368227)) (node (lf 17114325179) (lf 882793495881351200) (lf 17114325179) (lf 17114325179)) (node (lf 131956832239784) (lf 8707601870102859120652) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 106507) (lf 3449251) (lf 1062970465587003472) (lf 106507)) (node (lf 15772115117) (lf 1080989267377553466) (lf 15772115117) (lf 15772115117)) (node (lf 1958095) (lf 107764152664132) (lf 1958095) (lf 1958095)) (node (lf 958515) (lf 6493992582353198022670) (lf 958515) (lf 958515))) (node (node (lf 18143619768329) (lf 783720902826508332) (lf 18143619768329) (lf 18143619768329)) (node (lf 1369129474381430824) (lf 135798813327368) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14832853203) (lf 8190993954647226564616) (lf 14832853203) (lf 14832853203)) (node (lf 16846119099) (lf 130852890460196) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357615247) (lf 6346436651858344083484) (lf 88521357615247) (lf 88521357615247)) (node (lf 3825639465) (lf 98415820800014) (lf 3825639465) (lf 3825639465)) (node (lf 70925010313297) (lf 1071931485487497224) (lf 70925010313297) (lf 70925010313297)) (node (lf 3260685) (lf 8707745992987516633114) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3490133) (lf 990882086565675044) (lf 1335431)) (node (lf 8412526040113757855906) (lf 7084333445201925619756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115288670369) (lf 792723702357032996) (lf 106115288670369) (lf 106115288670369)) (node (lf 1958123) (lf 8707745985290935238668) (lf 1958123) (lf 1958123))) (node (node (lf 918828892453707908) (lf 95667175841838) (lf 1062971566440939614) (lf 918828892453707908)) (node (lf 59927477723149) (lf 9298276011418640646208) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698602707) (lf 122053777408080) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 990869989521588238) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 131953878761530) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 132503030833297) (lf 639588120886624268) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332555767837) (lf 5903651732698609958920) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105000128732) (lf 1048636) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 8191075032088930599054) (lf 9371729701549977747484) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711622825) (lf 11812134960) (lf 16711622825) (lf 16711622825)) (node (lf 1053968771944571042) (lf 6493893502061884063756) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3277083) (lf 738678303845810208) (lf 3277083) (lf 3277083)))) (node (node (node (lf 882795696314450053) (lf 3342687) (lf 999895880608383024) (lf 882795696314450053)) (node (lf 1384489) (lf 1026915279751938092) (lf 1384489) (lf 1384489)) (node (lf 125358554316997) (lf 999889285216452644) (lf 125358554316997) (lf 125358554316997)) (node (lf 139104396091621) (lf 1062926486464200716) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79724190736521) (lf 783709907710230552) (lf 79724190736521) (lf 79724190736521)) (node (lf 61027123601455) (lf 1135039062526099552) (lf 61027123601455) (lf 61027123601455)) (node (lf 1761367) (lf 120958292590684) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 8707863079980758712334) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143888236557) (lf 1144037460319125600) (lf 18143888236557) (lf 18143888236557)) (node (lf 1532083) (lf 76969840893964) (lf 1532083) (lf 1532083)) (node (lf 8265136760400524181660) (lf 8707583853505326350344) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1148553160883421374) (lf 129757271130206) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10625756950164884652056) (lf 9298023790048298139676) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064438813) (lf 15838576691) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 120955675049996) (lf 16443613413) (lf 16443613413)) (node (lf 3522857) (lf 882793493264105504) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1368199) (lf 3342701) (lf 1071977664975962172) (lf 1368199)) (node (lf 11879653543) (lf 1080966177230372916) (lf 11879653543) (lf 11879653543)) (node (lf 1486246157188874250) (lf 999897535378866224) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 1648378493627318318) (lf 693632411967373326) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10403111059) (lf 837756401773658142) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1112466082901360648) (lf 16040452263) (lf 16040452263)) (node (lf 16711950549) (lf 7231754255613330292744) (lf 16711950549) (lf 16711950549)) (node (lf 1693419988264583224) (lf 96767761055776) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 990879889489084556) (lf 8264952076524132401176) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1515699) (lf 1071933684510515212) (lf 1515699) (lf 1515699)) (node (lf 140202833862863) (lf 8191147077034557440008) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162371) (lf 8191093043734633545754) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454621) (lf 9372080982320913285148) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899516968988) (lf 999897533902471194) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1958119) (lf 6051252709085342334988) (lf 1958119) (lf 1958119)) (node (lf 3522871) (lf 8781650066171335786528) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 8191237164420267802660) (lf 155655)) (node (lf 55528357437477) (lf 7084387486198430908456) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 990879885126164512) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 792710505600253964) (lf 1925227) (lf 1925227))) (node (node (lf 1206980094170578948) (lf 3375485) (lf 1071978764487606352) (lf 1206980094170578948)) (node (lf 128655344107682) (lf 1135012667535720512) (lf 128655344107682) (lf 128655344107682)) (node (lf 16040714383) (lf 999906881429028932) (lf 16040714383) (lf 16040714383)) (node (lf 679987) (lf 8117306060842591354894) (lf 679987) (lf 679987))) (node (node (lf 10330428900450345598984) (lf 1008900884195442732) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030849709) (lf 990890333439754248) (lf 132503030849709) (lf 132503030849709)) (node (lf 16846151899) (lf 84671522357256) (lf 16846151899) (lf 16846151899)) (node (lf 70926889558077) (lf 11811815472) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 122606352326807) (lf 9150341751067296202780) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543129) (lf 1071955127135223822) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450695200) (lf 8781641045777941495816) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211535) (lf 999883785980477466) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3490135) (lf 8781713118765142343716) (lf 872488965)) (node (lf 8412526040113757855876) (lf 1080962878158569516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115624206496) (lf 882803944261713956) (lf 106115624206496) (lf 106115624206496)) (node (lf 68726792478821) (lf 999876089399083020) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1215997190170861578) (lf 16107307075) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 11611185293) (lf 1035951066443415624) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 130853897093200) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 8191237152325639897102) (lf 8121131109) (lf 8121131109))) (node (node (lf 120407194837147) (lf 1026926277821235264) (lf 120407194837147) (lf 120407194837147)) (node (lf 7084346957107568115856) (lf 806229005090111500) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12839492374438441861148) (lf 7231817306008113594376) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089087) (lf 129755526299716) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140077751713934) (lf 1080962877084827676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550665754) (lf 13154803780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 55531981545509) (lf 8117206980551277395980) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178785) (lf 8191093047033168429088) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 8191345257408394657840) (lf 2617319431)) (node (lf 31339370061861) (lf 1080980470344876076) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276964839556) (lf 1071955128611618852) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130307497500845) (lf 90169483231246) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97316511015049) (lf 774704907478728732) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142112670088899641358) (lf 9372081019704308629600) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14967038163) (lf 1071978765091717214) (lf 14967038163) (lf 14967038163)) (node (lf 2023543) (lf 1071934785230585870) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 139654084034686) (lf 51129237069837) (lf 51129237069837)) (node (lf 11363716799950966136882) (lf 882782500765073420) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9298167940976408625308) (lf 738665109706276872) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023841345) (lf 15838740588) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88521357631633) (lf 1134992876326420508) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723839311925) (lf 15972810803) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547813) (lf 9396289548) (lf 16443547813) (lf 16443547813)) (node (lf 3178801) (lf 8781532972581023940640) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 1071964470836330564) (lf 9740205143286557491204)) (node (lf 11879653541) (lf 9298023803242437673012) (lf 11879653541) (lf 11879653541)) (node (lf 1794255) (lf 1112519961656279088) (lf 1794255) (lf 1794255)) (node (lf 132507192058031) (lf 8781343811501069385742) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080579607) (lf 1026907586123563038) (lf 2080579607) (lf 2080579607)) (node (lf 131403384938639) (lf 9127223304) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159665344664) (lf 8707493781512778776584) (lf 123159665344664) (lf 123159665344664)) (node (lf 2056315) (lf 120957017227296) (lf 2056315) (lf 2056315))) (node (node (lf 18144022454287) (lf 9371810764144247308312) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023609) (lf 98415686975500) (lf 2023609) (lf 2023609)) (node (lf 8265145767599913156766) (lf 882780298319200264) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326211) (lf 792718202181648410) (lf 3326211) (lf 3326211))) (node (node (lf 7084274890716363292816) (lf 6641602572536254922782) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4362592287) (lf 84670985691162) (lf 4362592287) (lf 4362592287)) (node (lf 16175128805) (lf 720652911562194956) (lf 16175128805) (lf 16175128805)) (node (lf 3309885) (lf 1071944680835235872) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 990882084149657636) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1080987067146305576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221944865) (lf 1062937480976498720) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449960547) (lf 8781442889593360089100) (lf 7449960547) (lf 7449960547))) (node (node (lf 95117487743109) (lf 3359103) (lf 130850474541136) (lf 95117487743109)) (node (lf 26941055082509) (lf 1080987068756918336) (lf 26941055082509) (lf 26941055082509)) (node (lf 22549364817) (lf 1071964471440556100) (lf 22549364817) (lf 22549364817)) (node (lf 2007251) (lf 738668412804562958) (lf 2007251) (lf 2007251))) (node (node (lf 101715631349897) (lf 1144008873016803372) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783057) (lf 1112511162878771208) (lf 106114751783057) (lf 106114751783057)) (node (lf 9224371956933029675162) (lf 9127297032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 130853695766576) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87421577519247) (lf 774704902646890524) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526453) (lf 10737836064) (lf 12953526453) (lf 12953526453)) (node (lf 15101321377) (lf 999873892657643528) (lf 15101321377) (lf 15101321377)) (node (lf 3326223) (lf 8191345245313766752282) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 1062946276330930224) (lf 4630618117)) (node (lf 6912598055) (lf 9297996777246626889772) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 90167940087844) (lf 680003) (lf 680003)) (node (lf 1639378441399517284) (lf 8191345237617185357836) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 113810124972175) (lf 131954280783936) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304007577765) (lf 1144037459110920264) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804051) (lf 999920069864292403) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 990869989521752078) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073901723) (lf 1144019868133081152) (lf 120409073901723) (lf 120409073901723)) (node (lf 8855301943827497287824) (lf 1112477078286237708) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123709890977949) (lf 8781343808202534502408) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138711704186634747966) (lf 14898937936) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53328528793629) (lf 8264979100320919928860) (lf 53328528793629) (lf 53328528793629)) (node (lf 1126004372998078618) (lf 974928) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418382426148) (lf 639588121490604044) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359011) (lf 792721500716531744) (lf 3359011) (lf 3359011)))) (node (node (node (lf 9597689991) (lf 3457383) (lf 8781650074967428808752) (lf 9597689991)) (node (lf 10920724719606218145828) (lf 1117024660526923820) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15436726406) (lf 96761050193968) (lf 15436726406) (lf 15436726406)) (node (lf 8855504637150434525356) (lf 9530114062) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 97317584773261) (lf 864776900026302492) (lf 97317584773261) (lf 97317584773261)) (node (lf 11879702671) (lf 1144052859924365436) (lf 11879702671) (lf 11879702671)) (node (lf 1761431) (lf 130853897240686) (lf 1761431) (lf 1761431)) (node (lf 974935) (lf 10335256602) (lf 974935) (lf 974935))) (node (node (lf 51131384602653) (lf 6198808653873847435288) (lf 51131384602653) (lf 51131384602653)) (node (lf 134152768102578) (lf 990868890009886732) (lf 134152768102578) (lf 134152768102578)) (node (lf 69825498701855) (lf 8191093033839028895752) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590881) (lf 720660608143589402) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 106113677910169) (lf 9150593952646429409308) (lf 106113677910169) (lf 106113677910169)) (node (lf 33538661785629) (lf 738675004706947098) (lf 33538661785629) (lf 33538661785629)) (node (lf 130307497435301) (lf 693631312455745548) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326257) (lf 1062937480238071840) (lf 3326257) (lf 3326257)))) (node (node (node (lf 84122371432581) (lf 3359091) (lf 8781641078763290329156) (lf 84122371432581)) (node (lf 101716705222793) (lf 9298167918430513791028) (lf 101716705222793) (lf 101716705222793)) (node (lf 14832738501) (lf 120958292295740) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762365821102) (lf 720654009731645454) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893331) (lf 810740301567524904) (lf 10268893331) (lf 10268893331)) (node (lf 26941189365801) (lf 806229004821676040) (lf 26941189365801) (lf 26941189365801)) (node (lf 136354475966616) (lf 5682236760618164142088) (lf 136354475966616) (lf 136354475966616)) (node (lf 8523833435) (lf 10738466848) (lf 8523833435) (lf 8523833435))) (node (node (lf 34636831121423) (lf 1144046256949018648) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564839) (lf 9530433550) (lf 1564839) (lf 1564839)) (node (lf 9371950412022486253726) (lf 882780299124572168) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3424519) (lf 8781442897289941483546) (lf 3424519) (lf 3424519))) (node (node (lf 8265006124671624741008) (lf 1080958479172468766) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8523341871) (lf 738678307805233184) (lf 8523341871) (lf 8523341871)) (node (lf 16175128745) (lf 8781370831999322030092) (lf 16175128745) (lf 16175128745)) (node (lf 3522881) (lf 8117360116132747804708) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 90168544067620) (lf 1106053)) (node (lf 125906229469349) (lf 1144046258022760488) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862469153) (lf 87969520574496) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846266603) (lf 1071933684510588940) (lf 16846266603) (lf 16846266603))) (node (node (lf 774704907479523460) (lf 3277185) (lf 8781713149551467921500) (lf 774704907479523460)) (node (lf 59926672416781) (lf 1080989267780206656) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933395) (lf 120952453726259) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 8191147080333092323342) (lf 2056419) (lf 2056419))) (node (node (lf 828750302635278472) (lf 864790094165835828) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318390276241) (lf 98415418540040) (lf 97318390276241) (lf 97318390276241)) (node (lf 68725718605909) (lf 122054918258696) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 14764703804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592731) (lf 9371720694350722990108) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953526441) (lf 12013830180) (lf 12953526441) (lf 12953526441)) (node (lf 6778806307) (lf 78074720927756) (lf 6778806307) (lf 6778806307)) (node (lf 3473689) (lf 8781650062872800903194) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221568645) (lf 3211615) (lf 8191237171017337569328) (lf 13221568645)) (node (lf 11745419427) (lf 9298023798844391161900) (lf 11745419427) (lf 11745419427)) (node (lf 11953868501719538221060) (lf 990882085961695268) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639378441399468076) (lf 8707863078881247084556) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 927828394321764486) (lf 131956428505155) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1433647) (lf 1080987070099095636) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 1071977669606621276) (lf 16443482325) (lf 16443482325)) (node (lf 16712114357) (lf 8191345238716696985614) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983952629915) (lf 138548129792072) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 483379) (lf 792710503654096908) (lf 483379) (lf 483379)) (node (lf 139103322218701) (lf 720650711196762120) (lf 139103322218701) (lf 139103322218701)) (node (lf 140203773386943) (lf 122060555403356) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 35736342732825) (lf 7822284264148849655836) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311931) (lf 14764925020) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789605) (lf 96766418878476) (lf 15369789605) (lf 15369789605)) (node (lf 3326245) (lf 8781442900588476366880) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3195245) (lf 1062957271447273532) (lf 10134610055)) (node (lf 97318121824421) (lf 1080987067548958766) (lf 97318121824421) (lf 97318121824421)) (node (lf 180324806459400) (lf 98418102501424) (lf 180324806459400) (lf 180324806459400)) (node (lf 1957999) (lf 130851414065166) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079378060) (lf 756691608480841758) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 105015240155279) (lf 12013461584) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150809) (lf 5903588682303826657288) (lf 14430150809) (lf 14430150809)) (node (lf 2023639) (lf 122056126218266) (lf 2023639) (lf 2023639))) (node (node (lf 121506572230797) (lf 9297861658262689251352) (lf 121506572230797) (lf 121506572230797)) (node (lf 516147) (lf 999876091076919308) (lf 516147) (lf 516147)) (node (lf 12913288357932669026334) (lf 792708305234821128) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 14167680482238421467232) (lf 738675005310926874) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 88521223381137) (lf 1135039057962696732) (lf 88521223381137) (lf 88521223381137)) (node (lf 95507501207548606221221916) (lf 98416626106394) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13208400242012121219110) (lf 8191048000041778364428) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408183) (lf 8707854082677108604960) (lf 3408183) (lf 3408183)))) (node (node (node (lf 756683911430455428) (lf 3539315) (lf 999906878006476868) (lf 756683911430455428)) (node (lf 6789194545579406164104) (lf 1080969476167958586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832738445) (lf 130853897093180) (lf 14832738445) (lf 14832738445)) (node (lf 132507192107185) (lf 8191075022739054264334) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642899) (lf 131952670801960) (lf 14429642899) (lf 14429642899)) (node (lf 11215908654132681343016) (lf 806234502379896840) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376087635) (lf 639585917903945736) (lf 6376087635) (lf 6376087635)) (node (lf 16980598971) (lf 11006509092) (lf 16980598971) (lf 16980598971))) (node (node (lf 52231030431759) (lf 7084261378811794538524) (lf 52231030431759) (lf 52231030431759)) (node (lf 2023591) (lf 806234502782550030) (lf 2023591) (lf 2023591)) (node (lf 53332690051105) (lf 882780302345797640) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326217) (lf 1071941381091983386) (lf 3326217) (lf 3326217))) (node (node (lf 10699552943005363372067) (lf 1080987066475216926) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953575583) (lf 87964957171744) (lf 12953575583) (lf 12953575583)) (node (lf 16711983273) (lf 7231862344203410636812) (lf 16711983273) (lf 16711983273)) (node (lf 3227973) (lf 792723702961012772) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3408201) (lf 1071946878650122276) (lf 155653)) (node (lf 1859747) (lf 1080958479843557416) (lf 1859747) (lf 1859747)) (node (lf 12819226783) (lf 1112496870838009888) (lf 12819226783) (lf 12819226783)) (node (lf 136354878750888) (lf 8781388846397831544844) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 122891) (lf 3506553) (lf 1071977664975962192) (lf 122891)) (node (lf 102266259734690) (lf 1135039059975962682) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695887) (lf 107760126132292) (lf 1695887) (lf 1695887)) (node (lf 974947) (lf 738668408241160206) (lf 974947) (lf 974947))) (node (node (lf 31338296188937) (lf 810742500590780460) (lf 31338296188937) (lf 31338296188937)) (node (lf 1369129474381414440) (lf 882803942382665736) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16846135515) (lf 8707502788712033533960) (lf 16846135515) (lf 16846135515)) (node (lf 9372081034554964132026) (lf 11006902308) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014166282395) (lf 7084306414808068325404) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825639449) (lf 990890333842407438) (lf 3825639449) (lf 3825639449)) (node (lf 53332555735073) (lf 74775381278728) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293453) (lf 8781532969282489057306) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3359063) (lf 8707863092075386617892) (lf 1335443)) (node (lf 8412490009117514285188) (lf 6862999537914772619308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194036617376) (lf 90163980427300) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925347) (lf 8781532961585907662860) (lf 1925347) (lf 1925347))) (node (node (lf 1171471) (lf 9664266251) (lf 1071978765695696990) (lf 1171471)) (node (lf 11879686309) (lf 9372062987713613070400) (lf 11879686309) (lf 11879686309)) (node (lf 14430134419) (lf 135804584968272) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 1071934784022216718) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 1135009370343440442) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106114751733905) (lf 1112467182681440268) (lf 106114751733905) (lf 106114751733905)) (node (lf 68725987057693) (lf 6051225685288554807304) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105000063196) (lf 13153992772) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 8191210140627843104918) (lf 6862999529118679597084) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622809) (lf 491571) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 639588116927201292) (lf 1876069) (lf 1876069)) (node (lf 3326235) (lf 7231862355198526914592) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1062946276331094064) (lf 1105927)) (node (lf 26940786663461) (lf 131952938647596) (lf 26940786663461) (lf 26940786663461)) (node (lf 116561924366468) (lf 1062939679261089828) (lf 116561924366468) (lf 116561924366468)) (node (lf 139104396091565) (lf 1071933685718958092) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520417992845) (lf 83572547977240) (lf 88520417992845) (lf 88520417992845)) (node (lf 61026184060943) (lf 1144046261780856928) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104422856248672278) (lf 120954869964892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547829) (lf 8781650056275731136526) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477275) (lf 131956831551590) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466531) (lf 98415686418444) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811344028) (lf 8781370829800298774536) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9408965512754617893054) (lf 130856782774366) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756967207516225564) (lf 9371810766343270563868) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860077) (lf 15839158380) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676933) (lf 122055186694156) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 8117450185926272122912) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3162479) (lf 990899676335702084) (lf 1122313)) (node (lf 11342766217) (lf 9297996781644673400884) (lf 11342766217) (lf 11342766217)) (node (lf 1695949) (lf 1112511165563125808) (lf 1695949) (lf 1695949)) (node (lf 1648386740300103726) (lf 7231817309306648477710) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 14161240211) (lf 864777999537930270) (lf 14161240211) (lf 14161240211)) (node (lf 12819226767) (lf 639585917299965960) (lf 12819226767) (lf 12819226767)) (node (lf 15101239449) (lf 630578719991365640) (lf 15101239449) (lf 15101239449)) (node (lf 1693423836756623416) (lf 10737909792) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 120956816408716) (lf 8264979098121896673304) (lf 120956816408716) (lf 120956816408716)) (node (lf 1564857) (lf 1071955127001006092) (lf 1564857) (lf 1564857)) (node (lf 140202833862815) (lf 8707655911099364409352) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195139) (lf 8781388854094412939290) (lf 3195139) (lf 3195139))) (node (node (lf 106113677861009) (lf 6346436652957855711262) (lf 106113677861009) (lf 106113677861009)) (node (lf 1564735) (lf 1062947928685772826) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 6493974566855176880140) (lf 16040911015) (lf 16040911015)) (node (lf 3440955) (lf 999887086797176864) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286727) (lf 3195211) (lf 8707745998485074772004) (lf 286727)) (node (lf 55528894308389) (lf 8265006128515753967656) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862583857) (lf 999887084515123232) (lf 70922862583857) (lf 70922862583857)) (node (lf 7449976939) (lf 8117360102938608271372) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206988890263601156) (lf 3416479) (lf 122054381387856) (lf 1206988890263601156)) (node (lf 128655344124066) (lf 1144019866924679232) (lf 128655344124066) (lf 128655344124066)) (node (lf 184724396580936) (lf 999906877402497092) (lf 184724396580936) (lf 184724396580936)) (node (lf 111830139851395718072385586) (lf 8191093037137563779086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88520954929289) (lf 131952939237420) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783081) (lf 1112510063367127048) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070875) (lf 87970057289736) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492573) (lf 120958090969136) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 105014166282383) (lf 9297915703657241051164) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120705081) (lf 98415821193230) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450596896) (lf 990866693402886152) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3244303) (lf 1062934181703188506) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 1062939680603734052) (lf 2483101701)) (node (lf 2751782947) (lf 9297969755648862617644) (lf 2751782947) (lf 2751782947)) (node (lf 869299194036617376) (lf 882795694904606756) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 59930565189677) (lf 1062926485121794060) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 87420906365063) (lf 131951864864796) (lf 87420906365063) (lf 87420906365063)) (node (lf 15906218149) (lf 131956428505160) (lf 15906218149) (lf 15906218149)) (node (lf 51132995625029) (lf 8590590003) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 8707745986390446866446) (lf 8121131093) (lf 8121131093))) (node (node (lf 102814874558611) (lf 131954281414720) (lf 102814874558611) (lf 102814874558611)) (node (lf 8855301943827497320616) (lf 1112473779751305228) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12839492372788973043740) (lf 8117261021547782684680) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023726687) (lf 130855037943876) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1318945) (lf 9150395794262824747036) (lf 1318945) (lf 1318945)) (node (lf 12819325083) (lf 16577495108) (lf 12819325083) (lf 12819325083)) (node (lf 64328745918533) (lf 8190993956846249820172) (lf 64328745918533) (lf 64328745918533)) (node (lf 3211553) (lf 8781388857392947822624) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1543626759) (lf 3391845) (lf 8707854091473201627184) (lf 1543626759)) (node (lf 26940786647049) (lf 1080987067414741036) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503909071) (lf 1071946879254511652) (lf 15503909071) (lf 15503909071)) (node (lf 139104127393965) (lf 96766553096206) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 97317584773263) (lf 783712106733486108) (lf 97317584773263) (lf 97317584773263)) (node (lf 11142328850567662002214) (lf 1135039062794535012) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1761491) (lf 122054381592670) (lf 1761491) (lf 1761491)) (node (lf 991351) (lf 87971265249306) (lf 991351) (lf 991351))) (node (node (lf 51131384569883) (lf 1135043455203901560) (lf 51131384569883) (lf 51131384569883)) (node (lf 11363716797751741530148) (lf 1112496869495832588) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1826911) (lf 7231862342004387381256) (lf 1826911) (lf 1826911)) (node (lf 70927023808609) (lf 15972958318) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677910173) (lf 1080980469271134236) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221912093) (lf 15973376110) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369543845) (lf 5903651734897633214476) (lf 15369543845) (lf 15369543845)) (node (lf 3211569) (lf 882793496485330976) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205152082650513412) (lf 3309935) (lf 107760730112068) (lf 9740205152082650513412)) (node (lf 101716168319113) (lf 9371810779537410097204) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925327) (lf 107764152565820) (lf 1925327) (lf 1925327)) (node (lf 9372026984762366017742) (lf 693632416530776078) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5838675991) (lf 131951999713310) (lf 5838675991) (lf 5838675991)) (node (lf 131404458745999) (lf 12013600776) (lf 131404458745999) (lf 131404458745999)) (node (lf 1117015867253227672) (lf 8781280757807751200776) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523849851) (lf 122056528871456) (lf 8523849851) (lf 8523849851))) (node (node (lf 52229017165851) (lf 1080987066072563736) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564851) (lf 135799082319884) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161194654) (lf 990866690986704904) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3514795) (lf 8117360110635189665818) (lf 3514795) (lf 3514795))) (node (node (lf 8264866511433774596240) (lf 7084324430306089467934) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8523358271) (lf 84670986248218) (lf 8523358271) (lf 8523358271)) (node (lf 16711999717) (lf 8117288045344570212364) (lf 16711999717) (lf 16711999717)) (node (lf 3350935) (lf 792723698397610020) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 999889283538616356) (lf 548883)) (node (lf 88255274414891845003001860) (lf 9150593959243499175976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 70922862567473) (lf 1112518861070893088) (lf 70922862567473) (lf 70922862567473)) (node (lf 8255299691) (lf 792710508821479436) (lf 8255299691) (lf 8255299691))) (node (node (lf 95118293082253) (lf 3383707) (lf 8707863122861712195676) (lf 95118293082253)) (node (lf 59926672416805) (lf 9150593972437638709312) (lf 59926672416805) (lf 59926672416805)) (node (lf 184724396580936) (lf 1112519962998456388) (lf 184724396580936) (lf 184724396580936)) (node (lf 2007219) (lf 7231916388498450808846) (lf 2007219) (lf 2007219))) (node (node (lf 10805780617) (lf 864786795630952494) (lf 10805780617) (lf 10805780617)) (node (lf 132504104607919) (lf 1062947927477813256) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810525) (lf 107761266884616) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 11812208688) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606218076311) (lf 7822194192156302082076) (lf 122606218076311) (lf 122606218076311)) (node (lf 12416622761) (lf 12013797408) (lf 12416622761) (lf 12416622761)) (node (lf 15101304993) (lf 8781713103371979554824) (lf 15101304993) (lf 15101304993)) (node (lf 3358995) (lf 8707854079378573721626) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4630814725) (lf 3293533) (lf 1071953475719888944) (lf 4630814725)) (node (lf 11342766243) (lf 864785691287486508) (lf 11342766243) (lf 11342766243)) (node (lf 811075) (lf 135800692539428) (lf 811075) (lf 811075)) (node (lf 1639370194860933164) (lf 8707854071681992327180) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 113811198713999) (lf 123151745351691) (lf 113811198713999) (lf 113811198713999)) (node (lf 130304007577741) (lf 138554572243016) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916741) (lf 999920075568562268) (lf 14295916741) (lf 14295916741)) (node (lf 7852564565) (lf 999877188910710798) (lf 7852564565) (lf 7852564565))) (node (node (lf 120409073868947) (lf 117657408553032) (lf 120409073868947) (lf 120409073868947)) (node (lf 8855301943827363070096) (lf 738667308125552652) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 121510733455517) (lf 693629117995892744) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138711704186634616894) (lf 15838576720) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 35736342749209) (lf 1080966175619760156) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026805) (lf 2023504) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604253569890156580) (lf 84671790792716) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195173) (lf 8117360113933724549152) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3506535) (lf 8781713125362212110384) (lf 10134560903)) (node (lf 10920688686960707141640) (lf 1135039059036438572) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 15436791942) (lf 98418102337584) (lf 15436791942) (lf 15436791942)) (node (lf 9298240007368015970476) (lf 120955809267726) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 97317584773257) (lf 131951865495580) (lf 97317584773257) (lf 97317584773257)) (node (lf 16040468655) (lf 9372081032898448162936) (lf 16040468655) (lf 16040468655)) (node (lf 14967038103) (lf 5239505895649074839560) (lf 14967038103) (lf 14967038103)) (node (lf 2040055) (lf 107762474844186) (lf 2040055) (lf 2040055))) (node (node (lf 51131384569869) (lf 7084252369413516525592) (lf 51131384569869) (lf 51131384569869)) (node (lf 1098979476296319140) (lf 990890333708189708) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364451359) (lf 8707601867903835865096) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889590849) (lf 8117288053041151606810) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 106113677910161) (lf 9298167905236374257692) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570810925) (lf 806234503587856410) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705543946405) (lf 7231817308207136849932) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375413) (lf 1071944679627030560) (lf 3375413) (lf 3375413)))) (node (node (node (lf 92918464454789) (lf 3391859) (lf 990899678751719492) (lf 92918464454789)) (node (lf 12416589993) (lf 1080989266974900276) (lf 12416589993) (lf 12416589993)) (node (lf 15906480325) (lf 135804450734140) (lf 15906480325) (lf 15906480325)) (node (lf 9372026984762097385646) (lf 7231844330904412749838) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671562903) (lf 837761899331797032) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622125) (lf 720650710592782344) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794139) (lf 5903597689503081414664) (lf 1794139) (lf 1794139)) (node (lf 17114833147) (lf 96768029491236) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165839) (lf 9372080980121890029592) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564823) (lf 806229005224329230) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 8117450172732132589576) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 882790193923850266) (lf 3178761) (lf 3178761))) (node (node (lf 8265006124671490523280) (lf 1080962877219045406) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8523341855) (lf 792721498770374688) (lf 8523341855) (lf 8523341855)) (node (lf 16711999657) (lf 720652914783420428) (lf 16711999657) (lf 16711999657)) (node (lf 3547567) (lf 8191147092427720228900) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 8191345250811324891172) (lf 1204357)) (node (lf 99517413499013) (lf 9298275998224501112872) (lf 99517413499013) (lf 99517413499013)) (node (lf 96716463925156082222497824) (lf 87969521131552) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1941739) (lf 882782498147827724) (lf 1941739) (lf 1941739))) (node (node (lf 918820095555379332) (lf 3309953) (lf 1062970466929311836) (lf 918820095555379332)) (node (lf 33538124849165) (lf 1117024661869101120) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 120958292295760) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 8707655914397899292686) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 131953476108340) (lf 1269787) (lf 1269787)) (node (lf 132503030833321) (lf 135798813884424) (lf 132503030833321) (lf 132503030833321)) (node (lf 51133398294557) (lf 129751499767816) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 14898937916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218043535) (lf 7084333436405832597532) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526425) (lf 16577232932) (lf 12953526425) (lf 12953526425)) (node (lf 7181492323) (lf 5682236762817187397644) (lf 7181492323) (lf 7181492323)) (node (lf 3490073) (lf 1062934183045595162) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 8707746005082144538672) (lf 11074117765)) (node (lf 11745419399) (lf 9371810775139363586092) (lf 11745419399) (lf 11745419399)) (node (lf 11953940559313576148996) (lf 1112510065246175268) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104396091627) (lf 8781650055176219508748) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927837190414786694) (lf 1144037459110920259) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 26941189316623) (lf 1080987070233313366) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416773) (lf 1071977665580089436) (lf 16443416773) (lf 16443416773)) (node (lf 16980549861) (lf 8707854072781503954958) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983818403986) (lf 131956428898400) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 417827) (lf 806241099718197260) (lf 417827) (lf 417827)) (node (lf 139103322218653) (lf 7231844327605877866504) (lf 139103322218653) (lf 139103322218653)) (node (lf 1148555360443678942) (lf 129757136912476) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 53328528777241) (lf 8412580074508629049372) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504365) (lf 16577691740) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307497681093) (lf 9395732492) (lf 130307497681093) (lf 130307497681093)) (node (lf 3375401) (lf 882793492458733600) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 1071964470836232252) (lf 11208351879)) (node (lf 92919941079177) (lf 1144046258425413678) (lf 92919941079177) (lf 92919941079177)) (node (lf 180325276262408) (lf 135801497845808) (lf 180325276262408) (lf 180325276262408)) (node (lf 69826438324271) (lf 9530507278) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 792721505079378056) (lf 774706006990356510) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 131404458762415) (lf 135804450734131) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711950551) (lf 6051162634893771505672) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 129752707727386) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682637) (lf 6346391613663047041048) (lf 121506840682637) (lf 121506840682637)) (node (lf 417831) (lf 1112511163147206668) (lf 417831) (lf 417831)) (node (lf 12913288357932668993566) (lf 7231916385199915925512) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 14167680482238421270592) (lf 7231862351899992031258) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 106113677893785) (lf 1144046257217454108) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899919687724) (lf 135800021450778) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1612353544697692198) (lf 8707556834106585333772) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3424567) (lf 8781641058972081029152) (lf 3424567) (lf 3424567)))) (node (node (node (lf 756688309476966532) (lf 3252619) (lf 1062957272789778500) (lf 756688309476966532)) (node (lf 12550791341) (lf 9298023806540972556346) (lf 12550791341) (lf 12550791341)) (node (lf 15906480269) (lf 130849870561340) (lf 15906480269) (lf 15906480269)) (node (lf 16175194289) (lf 8707583856803861233678) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429708439) (lf 1116985076229275688) (lf 14429708439) (lf 14429708439)) (node (lf 11215908654132681343016) (lf 806241099449761800) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8255168603) (lf 7231763262812585050120) (lf 8255168603) (lf 8255168603)) (node (lf 17114816747) (lf 120957285662756) (lf 17114816747) (lf 17114816747))) (node (node (lf 86440483642843358226989070) (lf 8412426952121298173980) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2023575) (lf 98415820636174) (lf 2023575) (lf 2023575)) (node (lf 70925010329681) (lf 990866690986868744) (lf 70925010329681) (lf 70925010329681)) (node (lf 3178765) (lf 882790194729222170) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 9371954882630858309662) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 135800423940128) (lf 17114341567) (lf 17114341567)) (node (lf 16712081577) (lf 738667310071709708) (lf 16712081577) (lf 16712081577)) (node (lf 3260741) (lf 882795691481989156) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3490121) (lf 882795692287361060) (lf 548869)) (node (lf 1351717) (lf 7084360464600666636328) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 87966299349024) (lf 17114325167) (lf 17114325167)) (node (lf 136355549855912) (lf 738667313292935180) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 221195) (lf 3187075) (lf 120954869743696) (lf 221195)) (node (lf 128654538801314) (lf 1008911876090298432) (lf 128654538801314) (lf 128654538801314)) (node (lf 16040845519) (lf 135802840023108) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 7231862345302922264590) (lf 974931) (lf 974931))) (node (node (lf 1261038684137005078) (lf 864785696119324716) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 106114751783085) (lf 98415418146824) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853147) (lf 8781289765007005958152) (lf 14832853147) (lf 14832853147)) (node (lf 2072701) (lf 11811651632) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326811) (lf 8264898035527627112476) (lf 122606352326811) (lf 122606352326811)) (node (lf 8120639541) (lf 999897533097164814) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313249) (lf 8191345235418162102280) (lf 70925010313249) (lf 70925010313249)) (node (lf 3326221) (lf 882790197950447642) (lf 3326221) (lf 3326221)))) (node (node (node (lf 89070240841860) (lf 3408215) (lf 8781650068370359042084) (lf 89070240841860)) (node (lf 8412526037914533249156) (lf 7084360466799689891884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624272048) (lf 98417297031204) (lf 106115624272048) (lf 106115624272048)) (node (lf 2056427) (lf 882782501369053196) (lf 2056427) (lf 2056427))) (node (node (lf 1215988393071165446) (lf 116557896908867) (lf 1071986462277091436) (lf 1215988393071165446)) (node (lf 11879686285) (lf 9372081002112122585152) (lf 11879686285) (lf 11879686285)) (node (lf 14698569875) (lf 129754385449040) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 882783597659455502) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957988797898440714) (lf 105562780532800) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 132504104607913) (lf 12013633548) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492374438441861204) (lf 6493947543058389352456) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1139548161054703836) (lf 120959433146436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140627843104910) (lf 7084360458003596869660) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9150449853405299277976) (lf 1466428) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162520133) (lf 7231763265011608305676) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359007) (lf 738678305187987488) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1071953475720052784) (lf 1006706695)) (node (lf 22542605918217) (lf 1116987273641525292) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358017388676) (lf 1062947929356861476) (lf 125358017388676) (lf 125358017388676)) (node (lf 139104127590605) (lf 84671925010446) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97316511015053) (lf 711654512695427100) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026049777679) (lf 9298276029010826690656) (lf 61026049777679) (lf 61026049777679)) (node (lf 1540295949585891350) (lf 135804451029084) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16443416757) (lf 999877191192526862) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129505521691) (lf 136355549151352) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466515) (lf 882782497342382092) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811278492) (lf 720650715760164872) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023841401) (lf 14899216478) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10625756967207516225560) (lf 1008892084880998428) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221977645) (lf 15838666860) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906676901) (lf 129751768203276) (lf 15906676901) (lf 15906676901)) (node (lf 3408175) (lf 8191237162221244547104) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40134926082057) (lf 3211631) (lf 999906875724660804) (lf 40134926082057)) (node (lf 101716705222821) (lf 8265006135112823734324) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794253) (lf 1062946276330856496) (lf 1794253) (lf 1794253)) (node (lf 1648386740300070958) (lf 693632413309550606) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 945853788618670227) (lf 86871082860574) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16040583343) (lf 806222407751811080) (lf 16040583343) (lf 16040583343)) (node (lf 16711852185) (lf 8117197971152999383048) (lf 16711852185) (lf 16711852185)) (node (lf 2040053) (lf 107762877497376) (lf 2040053) (lf 2040053))) (node (node (lf 120957017759884) (lf 8265006119719660945432) (lf 120957017759884) (lf 120957017759884)) (node (lf 1515687) (lf 1071933685114978316) (lf 1515687) (lf 1515687)) (node (lf 140202699579551) (lf 8781442887394336833544) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227907) (lf 738675009874329626) (lf 3227907) (lf 3227907))) (node (node (lf 123705863905425) (lf 7084306415907579953182) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362592315) (lf 1071955127940530202) (lf 4362592315) (lf 4362592315)) (node (lf 1892519) (lf 720652910220017676) (lf 1892519) (lf 1892519)) (node (lf 3195197) (lf 8781713116566119088160) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 548871) (lf 3293515) (lf 8781532974780047196196) (lf 548871)) (node (lf 55528894341157) (lf 9298023796645367906344) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862583841) (lf 1112511164489383968) (lf 70922862583841) (lf 70922862583841)) (node (lf 7315742819) (lf 8191147079233580695564) (lf 7315742819) (lf 7315742819))) (node (node (lf 1206988891270258698) (lf 3441021) (lf 1071986461069115472) (lf 1206988891270258698)) (node (lf 1417261) (lf 1080980471687053376) (lf 1417261) (lf 1417261)) (node (lf 184724396580936) (lf 1062957276212330564) (lf 184724396580936) (lf 184724396580936)) (node (lf 2023669) (lf 8707601871202370748430) (lf 2023669) (lf 2023669))) (node (node (lf 10805780631) (lf 1116987275252531244) (lf 10805780631) (lf 10805780631)) (node (lf 97318524493969) (lf 999873890375589896) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698569883) (lf 90169080578056) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492541) (lf 122057602613296) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606352326799) (lf 9371702679952213475356) (lf 122606352326799) (lf 122606352326799)) (node (lf 3825541145) (lf 10335182874) (lf 3825541145) (lf 3825541145)) (node (lf 15101321437) (lf 8707863076682223829000) (lf 15101321437) (lf 15101321437)) (node (lf 3260687) (lf 1071941381092147226) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3178845) (lf 1071946879858491428) (lf 4630585349)) (node (lf 3154452519) (lf 7084387488397454164012) (lf 3154452519) (lf 3154452519)) (node (lf 106115221553312) (lf 90165322604580) (lf 106115221553312) (lf 106115221553312)) (node (lf 68726792478765) (lf 1071933684510752780) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96216999387271) (lf 131952670171176) (lf 96216999387271) (lf 96216999387271)) (node (lf 15906218125) (lf 1117015860944044104) (lf 15906218125) (lf 15906218125)) (node (lf 64327672045637) (lf 12013535312) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131061) (lf 8781532962685419290638) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073885339) (lf 1116998270368809024) (lf 120409073885339) (lf 120409073885339)) (node (lf 8855234388183685070992) (lf 720652909616037900) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12839492374438441811996) (lf 8191047997842755108872) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 69827243663455) (lf 13154385988) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 18144022470681) (lf 9297969746852769595420) (lf 18144022470681) (lf 18144022470681)) (node (lf 138001528610971) (lf 655411) (lf 138001528610971) (lf 138001528610971)) (node (lf 64328745918501) (lf 8707502790911056789516) (lf 64328745918501) (lf 64328745918501)) (node (lf 3277089) (lf 738678308409212960) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2617368583) (lf 3457381) (lf 8781641067768174051376) (lf 2617368583)) (node (lf 31338833158153) (lf 9150593961442522431532) (lf 31338833158153) (lf 31338833158153)) (node (lf 15436792014) (lf 90168543830052) (lf 15436792014) (lf 15436792014)) (node (lf 9298240007368016167116) (lf 9529950222) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 88520417976457) (lf 810733704497758236) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879702695) (lf 1135043461646352504) (lf 11879702695) (lf 11879702695)) (node (lf 1827031) (lf 1071986465699643500) (lf 1827031) (lf 1827031)) (node (lf 1040503) (lf 90170288537626) (lf 1040503) (lf 1040503))) (node (node (lf 33537319477261) (lf 1144050654458658936) (lf 33537319477261) (lf 33537319477261)) (node (lf 134702591025317) (lf 98415686582284) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701915) (lf 738665111048454152) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023808577) (lf 720660606801412122) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123705863954589) (lf 8412724189696705167388) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311917) (lf 1048627) (lf 68723839311917) (lf 68723839311917)) (node (lf 134706081079493) (lf 6051225687487578062860) (lf 134706081079493) (lf 134706081079493)) (node (lf 3244337) (lf 990879885126402080) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205152083657170950) (lf 3342703) (lf 8191345268403510935620) (lf 9740205152083657170950)) (node (lf 12416524453) (lf 1144013269854912564) (lf 12416524453) (lf 12416524453)) (node (lf 1925339) (lf 135802839924796) (lf 1925339) (lf 1925339)) (node (lf 9372026984762366017710) (lf 6051252710184853962766) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080563219) (lf 1134993977180651550) (lf 2080563219) (lf 2080563219)) (node (lf 8781505959783715618958) (lf 9127780360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136353804877976) (lf 630578723212591112) (lf 136353804877976) (lf 136353804877976)) (node (lf 8389615707) (lf 129753110380576) (lf 8389615707) (lf 8389615707))) (node (node (lf 18144022421519) (lf 9298167903037351002136) (lf 18144022421519) (lf 18144022421519)) (node (lf 1466535) (lf 9529876494) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161129118) (lf 999873890375663624) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3358983) (lf 8191147086930162090010) (lf 3358983) (lf 3358983))) (node (node (lf 8265006124671624773784) (lf 774706002158518302) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228341791) (lf 738678303241830432) (lf 4228341791) (lf 4228341791)) (node (lf 15504023721) (lf 8191075021639542636556) (lf 15504023721) (lf 15504023721)) (node (lf 3375425) (lf 7231916400593078714404) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 1062939679261327396) (lf 548899)) (node (lf 88255274414894044026257412) (lf 9298167911833444024360) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862567457) (lf 1071955128343183392) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040960235) (lf 882782497342455820) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479126669) (lf 3441023) (lf 8781650099156684619868) (lf 112710479126669)) (node (lf 33538393350157) (lf 9298167925027583557696) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839167571) (lf 107760730013747) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 792711605111881742) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 131953073455150) (lf 12416458905) (lf 12416458905)) (node (lf 132503030849681) (lf 1071955126732570632) (lf 132503030849681) (lf 132503030849681)) (node (lf 53332555817045) (lf 9127460872) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 13153894460) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 105014032031887) (lf 8412490002516081475612) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416622745) (lf 10738393120) (lf 12416622745) (lf 12416622745)) (node (lf 123709958095008) (lf 1062924287440945160) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391763) (lf 8781641055673546145818) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9463472261) (lf 3342685) (lf 882802289357127728) (lf 9463472261)) (node (lf 11745435815) (lf 8265006130714777223212) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 990882084149420068) (lf 1613893) (lf 1613893)) (node (lf 1639378441399517228) (lf 8781641047976964751372) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 113811198828687) (lf 16106717195) (lf 113811198828687) (lf 113811198828687)) (node (lf 130303739076749) (lf 139654083887176) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785989) (lf 1062970466325332060) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980582645) (lf 1071934784022380558) (lf 16980582645) (lf 16980582645))) (node (node (lf 837756402579759250) (lf 123154966773832) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466419) (lf 806234502648332300) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 6051252706886319079432) (lf 139103053766813) (lf 139103053766813)) (node (lf 140204578824415) (lf 15972810832) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53328528793625) (lf 9297996768450533867548) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026797) (lf 14764703795) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676963) (lf 87970325725196) (lf 15906676963) (lf 15906676963)) (node (lf 3227941) (lf 8191147090228696973344) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3539303) (lf 1071953476928258096) (lf 11208302727)) (node (lf 10920724715757726105608) (lf 1144046258291195948) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 126458200178822) (lf 882803945067020336) (lf 126458200178822) (lf 126458200178822)) (node (lf 9298226494919463764140) (lf 122055320911886) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 720655664502898824) (lf 1134992877669023772) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 97318524477583) (lf 135798813253640) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101255893) (lf 76974940848136) (lf 15101255893) (lf 15101255893)) (node (lf 2089207) (lf 10335420442) (lf 2089207) (lf 2089207))) (node (node (lf 88521223397517) (lf 8264843990133075312664) (lf 88521223397517) (lf 88521223397517)) (node (lf 134152566751396) (lf 999876089398845452) (lf 134152566751396) (lf 134152566751396)) (node (lf 12913288357932669026390) (lf 8781388844198808289288) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 70926889394241) (lf 8707583863400931000346) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123705863954577) (lf 9371954881531346681884) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723570810909) (lf 98416625942554) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074083391570215076) (lf 693631313797922828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 87969520812064) (lf 3391797) (lf 3391797)))) (node (node (node (lf 6198790635083801870468) (lf 3473779) (lf 8707863109667572662340) (lf 6198790635083801870468)) (node (lf 11879653513) (lf 1135039059573309492) (lf 11879653513) (lf 11879653513)) (node (lf 13758931085) (lf 122052099407923) (lf 13758931085) (lf 13758931085)) (node (lf 9372022478413690945710) (lf 720654011073822734) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893319) (lf 864783497096069160) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622121) (lf 806232303356608520) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376104027) (lf 6051171642093026263048) (lf 6376104027) (lf 6376104027)) (node (lf 16980599019) (lf 11006345252) (lf 16980599019) (lf 16980599019))) (node (node (lf 52228882915343) (lf 6198817663272125448220) (lf 52228882915343) (lf 52228882915343)) (node (lf 2023615) (lf 806232303759261710) (lf 2023615) (lf 2023615)) (node (lf 53332690051153) (lf 8191237149027105013768) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211529) (lf 990876586591354906) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 8265006123018195828766) (lf 1335331) (lf 1335331)) (node (lf 12953575611) (lf 792721503333777440) (lf 12953575611) (lf 12953575611)) (node (lf 16712081637) (lf 6493992581253686394892) (lf 16712081637) (lf 16712081637)) (node (lf 3178821) (lf 8707655926492527198244) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 8707854084876131860516) (lf 1335429)) (node (lf 125906229502117) (lf 9372062974519473537064) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241696) (lf 792723697793630244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943843) (lf 8117450174931155845132) (lf 16040943843) (lf 16040943843))) (node (node (lf 918828891648401540) (lf 85771571191836) (lf 1071977666184069212) (lf 918828891648401540)) (node (lf 59927477723173) (lf 1135039060378615872) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698586323) (lf 135804450734160) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 8781442890692871716878) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 1135006071808557108) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751766673) (lf 639588116323221516) (lf 106114751766673) (lf 106114751766673)) (node (lf 68725718605853) (lf 130851011411976) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 15838576700) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122608365592719) (lf 9150368772665060474908) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711688377) (lf 11811577904) (lf 16711688377) (lf 16711688377)) (node (lf 106993846205060452603936802) (lf 5903597691702104670220) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3162395) (lf 1071941382300352538) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3293535) (lf 8781532981377116962864) (lf 13221601413)) (node (lf 15503581351) (lf 963864884029227052) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910645915652) (lf 999889283538378788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639781) (lf 999876091680899084) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 927837191354318991) (lf 138554572242955) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 61026184060967) (lf 1080989269927690336) (lf 61026184060967) (lf 61026184060967)) (node (lf 134705007206597) (lf 1112519964609069148) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 8781641049076476379150) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983952621714) (lf 1117015862554853472) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 417811) (lf 792710508217499660) (lf 417811) (lf 417811)) (node (lf 139103053717661) (lf 8117288043145546956808) (lf 139103053717661) (lf 139103053717661)) (node (lf 1148555360443678910) (lf 130856648556636) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 53330676293661) (lf 1080969474154692636) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504349) (lf 14898937907) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307497681061) (lf 107761535320076) (lf 130307497681061) (lf 130307497681061)) (node (lf 3408169) (lf 990879885126238240) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1171591) (lf 3260781) (lf 999920069864292412) (lf 1171591)) (node (lf 11342766245) (lf 7084387492795500675124) (lf 11342766245) (lf 11342766245)) (node (lf 876611) (lf 990888681219186736) (lf 876611) (lf 876611)) (node (lf 69826438291503) (lf 6051225688587089690638) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 792721505079361672) (lf 783713206245113886) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 131403519221903) (lf 630578718045208584) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101255833) (lf 6493884492663606050824) (lf 15101255833) (lf 15101255833)) (node (lf 1693423836756623476) (lf 130852219371546) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 87971467575436) (lf 1080950782188306456) (lf 87971467575436) (lf 87971467575436)) (node (lf 417815) (lf 1062947927746248716) (lf 417815) (lf 417815)) (node (lf 12913288357382577635358) (lf 792708306576998408) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 14167680482238152835136) (lf 738675006653104154) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 106113677893777) (lf 9298275991627431346204) (lf 106113677893777) (lf 106113677893777)) (node (lf 95509714830349899919622172) (lf 990890334647713818) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16040911075) (lf 8781343810401557757964) (lf 16040911075) (lf 16040911075)) (node (lf 3473719) (lf 990879887542419488) (lf 3473719) (lf 3473719)))) (node (node (node (lf 756688309946753158) (lf 3375481) (lf 1071964472044535876) (lf 756688309946753158)) (node (lf 15772016813) (lf 1080987068354265146) (lf 15772016813) (lf 15772016813)) (node (lf 1062970472097415308) (lf 135805658841148) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177905) (lf 8781370833098833657870) (lf 16175177905) (lf 16175177905))) (node (node (lf 7895918115861830975622) (lf 1134999474738790440) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1369121227842879528) (lf 74770817638408) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6376087579) (lf 639585919246123016) (lf 6376087579) (lf 6376087579)) (node (lf 17114816731) (lf 122056797306916) (lf 17114816731) (lf 17114816731))) (node (node (lf 86441664369572614550765582) (lf 1080950782456741916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9076653869361316282518) (lf 882803942785318926) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332689952801) (lf 999873890375827464) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 8117450182627737239578) (lf 3195149) (lf 3195149))) (node (node (lf 1351843) (lf 9298185920734395400222) (lf 1351843) (lf 1351843)) (node (lf 12819325103) (lf 882793492458659872) (lf 12819325103) (lf 12819325103)) (node (lf 136355549855972) (lf 8117306059743079727116) (lf 136355549855972) (lf 136355549855972)) (node (lf 3293509) (lf 990882084149493796) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p41627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d3a92bc7770eff22243bf4c7598e631d41bf52558082111a857c343215d20ce419886b0ff9494e1cd81f4a4a304e4927c02101753e4e7c98e33029a376a7c9c14902aa3e4a926c6ff0e81492e38a8636943b287450b874d144149268748300a48f0b941bf5245829e371291bc3fb246e06a21d9c34308020eca921c36903493d567aa814f028a054c6ec524185d242b27aacf5502aa05346e64f559bda05247aa523f926624a43a6892ea47b161c295523b86860eca91cc2e90c460a1a91bc369084948d638787151d8148ce2098300a463189c353522f855648b60ff828aa457188c14452299b82489e0aa8f308fa71fb43e95225893a1a9a911c2b905d24886311919a90eb21d434651b7a36e270a90fc023044947ee174862323f5487620a8fd6a43705146eb51d18e1e3ce242dc85b1112474290cd20d0d4d485e0a28ed6a42b20c440a521382c20272038c85b11122052037c071000201ba908c10103e520a64418828a41f07fc113520d8c4a11c2905c6270c4a1a9a904c053018602f2903c2e9239d48160298037018601ea901c81d0f631fb43d8520188e247fe310861f0d4d47f620981c4a3f70a3401180c0a3f3092403651f78076111a8fac187237147ce286813aa3e3081414651ef8e7615ba8e9c03d23a547b631191eb855644128f4c1ff0509479e0ff8220a3c3055c8f0809c8fcf22243f351e58af214aa8f1c39b084d47862338138a3bf0aec2058300a3bb008c8dd51db88de0a328e5c03d03fe472a8ecc50d027d1fa643587e88f0f1fb43c351d7820201aa8eac4b90a85474e15580a28f5f21ac3d751d18f9a0c028cec623051a46741444831911220c28e7c6230ce547363118470a3970aac11051c9817e030402980dea38f0ba43119104a38b1afc39051c380a6030c05d51c182a614aa8dfc477007e173422351bd80a6032405d51bb8c460a328dcc50d027146de51d8095126146d623d80c502ba02728d9c02b011946c624a8305235f1f4440d51ad8db61b5c2b951ab8db61b5c2b451a988d20b841018286a34f067c20380c0a34b07fc01351a3819a468616f80bca303063c8c0519f805601b23d1c86b0f4546760ff82b8a33707fc1465199899e15a28cbc03b00f9465602c8452a32709f433b519183fe08928c7d1850119463638a82a302aa18dc85a808ea31718dc8c4c8611069461e1a38345004d461685a8636a3070934108518185d203028bfc243060945f63838636a2f70ba405e5179a0f6160c83747d190821f428bbc183027145d60c7856aa27700cc89d5173803a45c623e80a2a2df11e486d516d831206341bf50a9846242a28b5c585092921864208860a2d311dc0514571808211222b6c57108d615b28b3c46d08de15aa88bc6d70806445a3a0c6d70e81459637d8720a2c700ec224516186820e5c1a947898f12221c3ba515f9bca052c7da41ab86d20d940d548119022118a8aec7f91029456e0199159811a455e24791558f0e1fb440e515387fa109a3bcc87d0ef145463c5914f9112216a8a6c5fd09e1452e0a88f6c87570cec1d5514986d20d940d04893912a224a8a3c4ff02ee048a8a2c3750859450e0ef842aa28344e404647f991121fe289fc4b9088944f63cf877ca277022c21d91398f0e1fb4400513786f20682448c839110e204a3f9c7f30fea224289ac14b1da944ce1ba811a8faf16dc35340f181e2125c263434b8fae0d2a898c11500f144be267856aa25b04540f7512b89661a9a894c3fb0859449e2038670a187094c1b090c30f794496360835486970ce41a551238dae1bd439e4821911a208288fd11f021144861a083930d820d4a35ec6bd0e45447e3b6888486af0d041ab488186820e4c1a947d78fae22020d3c4090341068e0d18375034d44763bf88890f59446e769814b1e3544661fe842c90a721c442948738f32041a3b8c77110e61a32412c8250f311f5e44687d6a22f1c043a047d98ee21f641b047c191061f0288ac10706c2430c3cc51138d3e0dfa888c6f50d4d443e36283548f3b045403e476d8eda1e721aac34106a9443608a80daa217082c1294825912a2092884c6f50e7d441e30e910583fe0a1a503c1fd04811ca6283813886a30d041a847258e521a4439247ef930a281c1df8a0a885f0d8486187ee885710bc1b2842aa2072a74567874b15a144060ae90ff807e027287ec3fd0e8143ee2678450a1f30adc23e803d013d43de42e87fb90fa1fea87ac373084d132636984c8a15700fc85550f3807e11dc04f50f18562027a877c46f0ad143b60188293011a43ae17f90e98efe22243e650b1817602f403d807901fa10141d090b0a1cf0b543384769811a1e043b487fb087943961c98428a1c71e0c870c86b1065437e21885b1006a10f286ec6bd0d4d436e30e8470a1b30abc32950d78ffe1ee642087b8a1ab142435350d3858a02a2868c61d055e1952867c50d08e142ce01890b3011b020c04640a9810a02a2866c2d30179432e011801f219309dc03d50c7873a10b2862c88d10e9430e44a87d8a183008c85fc5e308a542f6138807aa1771df485cc8870f110436086837e8f3f221c3cf50b78f4222243c550b590c221043c250b384261e043dbc87d0f6d42c636c823906fd42be2018701076542b624580c0a15711dc223426384ea098c1bf50a98b32176a36fc6cd0dbd) (q (ReplayFast.packedGroup 6 0xab4112534b8a0a141c91d5349852609348d99257233d4d1e30e82a9050d4d160c180c0a687143c3535341819a481c16f82eb031a06248b6826308460cca99fc851107216ca99ec4790c9e4cee38f926708e14ce623c85c30b6e499c2a385430e3a44aa99bc47d006e033c99ac2af013d4cce24f850b0d4d4cc615482770cfe0cba987c2ad03fe09c4987532f88ea17148fb532d8c3a0aa498152fd80764bf2995c44b072a1b1c1a953298082174c2255327817a072c060532588061c043a247d78b861f5a3eec5b310961f72429c46508da194a3cbc8530f2d4c8e15d82fea64302ec02d837ea63f48ec37d867f0ca94c761699106a6370e541a95319896a12f4353531789f2049a089c4f70a510436089810c89ab135407f53158f0e022a989c4d301fd4c46105843ca61f00e42e38224a61b19fc2e38652a6170aec883530987fe48ea983c77f01154c1635f8722a60711d433f85c50ca54c0601e82b101354bfe1388076a5fb016403c52fb8e060eca97cd0b9014d1e8e3d1878f014d4bde2ca8546a5eb1c3431d52f381a60a9c936801f01354bc60108078a4db0a9c93652efa22e19da976c5e3089d4bae2d290aaa5d3111c22284b50d8616e435350cf890e433a973c2bb01514b9602c8026a5c7039c01352e18e1a18da96fc4db08a14b76267844ea423102c90852a5a54a10f296dc11500fd4b5e01e92d6a5b3034c96952d78556026a96ac2a7013543fe23b90fea5a70a9c87952d1808e434a967c14b011d49461009250a59b210442852cb81aa09dc19952c9890a017c15d80c0a58f0aec95352c589f20492961c2b912214b0631b84610a55175600f82868b8317042ea86a68a3f453c231851f0c6d4afe4368662a5731e7c27c92b902454af63ca8896a5771e7c27c8127257300543d952b78bb21cac330528388424a0a95ac02b01154ace31192b189064abe2f18670a55b011c0535289853646ca93fc48308a149462dd85df0b45481e06682df091602fa8fdc047015147be2368286a34b121402f917aa28f1fcc38d513b890a017c06045e58bca0902897c08d000202a287dc27100f942fe0bb88652163002c05350a98c1a0b14332489d80be1fb244dc26104e60dfa44ac48500be02ea446c0470efa222685c80a890fb120443e488780b24692441c48b23f521f6280912e90f700ac93f487980a642c243bc08322751da6019876890eb0a94956487188624a22435c48723dd03c636980f090cb021c8a3484f8da242a2426c48121f5177636885dc8bb71b442ed443b886210ea21fc431087d10f6218843c898b1b4c26246e58d9a1b92370c6cd0dc11b8e36686e2898f1b4c26347358d9e1cd2399c6cf0e6504860438120824f021c0934125810e0492091c087024502ae04280aa869b0ce41a640a7810a029a045c0830115023e041808e8123020c04848498916481a3fac48924a11fb624190be8f871fd43e1479591061e523b2c8830ec91dae3f6876a8f771fb43dd47a58fda1e923c9c7ed0f25118e44484628033222400c47b591121ed2415c8491055208e4248822900f2124403484b90e2213a420c88d10e91dbe446876e9073223442641fb912a07ea070c89501c1014644a80508f8b22543e247a7912a1e9a407c84111391fae42087ea901b21ac44d476790fa1d9a3d9c8870f651d8e44387629017221c43247e1910e20e2346c87b0d191f7e43c868c8fbb21dc346459f9096167a231c80d08c51f6e40784628f67202c23143618fc20d823cbc7df06c11e563ee83608ee71f6c1b041fb8f6607ea070c79501c11dbe3cb80e080a31dbc02847658ee6014200cc76500311dae3b580188ecf1d9c00c47638ec60062884c6d7221143f636b90fc8e7b1b5c39e47458dae1d1239fc6d70e7d1d0e36b874281cf0d1c073435386820d4a860c48321810bae24582eaa20f0ab488352ad819a0b4c0c180bf08da4412955c4ab0a854aa606690cd80be1214866486990d220f6435883c85030094140813ca54f0a9488252a58ff21dda951c2a504494a861358224a53f16548ea529d890611c2933c50524cd469601c91a4a3ab11cc8ea529b890244ba94cc46508d6150a94bc0cd03061ca40f8802101c6108421180b905af0b5c1bf486d908221b294ac2a504454a4e2dc85c90d4d4a4615282d303fe0a14882846d0c4e0ecc05f528f8e5a19928bac4890a0216448ba51a189164682946c2bb0cc54a0e2119282a5170354938528980660a842d88768a50f1bec145528380aa4a0a942c0d308f6057415380a0a4f3033c93c528380ae0dfa940c60d0cc949fe8cf806b071e430a880c47301a6440293ec3610fba220c3e482cca4f743dc31a527988f6057493bc03701391dee3f6877aa4eb056439452738afa124a938c115010309dc03fc07f00360202937c47309720104222526d8c460b54143526b8e2a14aa862c3610d1a43143ed422b84de0dfa111c22b003e088a175c05d05d602f2934c19306fd499e28186a6a4cb462431c526382c6232a90dc27906fd3d4e7a9814f24353d4e6f581491ea51f8e1b087f50fc51e8644487a0a4c30aac8e3525fa4be05340a98f52a4bf3f3c0a28f88a4bb0e6c21251f18c4a47c292dc37f00ba0b84060525988e600ec89f52518a1a06649284f4f9e9e379c6e981471c313d3e7a7814302a23dda7a7cfbf0296) (ReplayFast.packedGroup 6 0x499a422c8931089024e04982b9007203624d9d15d092126a64d489b3078227526fcc29b052a0a646fc46e18d5e1b82a73c033228210eaa72c6d90dae19b2a71c02d29c3011c03654df8292023aa6ec06108a51da62188768959b0c04541c7d1286d29d65668a83078229d285bc9db13560f044da4865a70242dc43254db803a006c07f54d98c1a1ecaa6bc04725f21df2a6ac5a50891534e0b484c30ab9534614d8636a99f05a42b554cda162048aa65c037019e01e2a64d0e30a51531e27b8462a98b136422847c584a60b342a5c7c50f7915162a284670a95530e0a1829b011d52b63bf90b9295a022aa60c03328ad52fe03c807b046e4f229f7c03727dd52f6396855aa977007404e5185a30a0242a5cc50d030e15aaa5bc03b10f152d615794b38c3a0a2aa58d155092552be015804723f6029c8cf806b07e203ac179822f10f552b600080a6a957009414554a9a2ba10eaa53c14b294b00cc04554a380360084283815b08e204f414180a2a7df11f49f754a18916482236fc07d09c2114232cc6ab0dbd194632884690cb108ee013918704760dfaa4fc0eb036e042a37bc6f70df211c2399c3f30e655276176818d017d526e02c87eca93311cc238549788f605742a154958c464a9aa49c6af0dc552461fb923aa91f017c24280bc89bf016422884df00f152363a583ed083d522e09483b2a91312344488556a90f1244a2180a8a90b1bd43a054838bd6006c22951e589ee47929b2c08502ee13fc9b280a6a903034c050547f8a02121c23852a1808207fc2e692a0a8fb00c4150808c8ce319ec2458670a8f715dc27b8556a52315dc246487590ea4a42a3cc2a503fe11bc2838505220a0a2c168923aa8ef0ac405154758b061232a39c7070a8151c630587070ca951be2a1854b09ea1c1ca36c7b310b218da878c03d21e151ae2369469a2ce15a4204873e898b040c262546184a651842d95467819a063c0f953418cfa4d0294bc159252d51960ac94638a0e150aa30c8390f7d517e2378542a8bb0504295545ba8b245548b554598056515e0a8808aa8ab50f4247545382ba4e3aa28c5070279045e08b810f06fd1dd697c8774a89f4384293544d830607b29b8c6590ca61bdc9b8544b8ece1e02a24c489031e02eaa23c61b0c3212fc25b86a6a88b4be440954438f262072a20c81321724ab2a1fc16b014d1eee3dd8862a87b1dec40e477380321dbe3b78772a87745540455439891215aaa1bc81b092150d601594338c6a50c685a808ca85f4554046542d89f2118a903c18f240d50ae17f80ab285342e43e554278fa20c12a12c1750155435e86b843ca847008403e54218a1a06a29b2c7931021087e362821ea57f188c9b247dba57e1f6aa0fc00d00d950763838656a8371bec91d5417852a505aa0cc5c521554cd623e9334a82f1834a0693d2a82b435c1095411818e5042a09c243065d50461539410833b067405d541185a6027c05e846900460a1aa07c7f908794f9628593e4a81b21843ed540b8a1611c2a04c0350b6210faa03c4d308a1087e10f8354a387470c2029208a80b12240cf91c2a403120c9005403858a02aa419c833087521e6242805908a621e4228540180b221329ebc03727ad4ffe23d815b013920ce41981128dc30e1c37053fd8232491a9fdc0c300a600dc03c53f98b42115a9fbc01b10994fd62a385430d7e1bdc35353f380be21329f8c70108061cfa9dec13f277a15ca9f7c0d127db0ad404f53eb8c4e4c629dac1750af64ed22e7c5110a1e16f62de85cf0d4d4fa608993ab27cf1e4c41b53e58c4e11c29f1c66327c321b43c853df82d64ab29eec5cd044d4f6e15380a2a7b300fc23b93d781a20a9c04f53d5807e11dc89f53d38b624f329e8c58f0a814f3e23c8652a79b183431a53cb820201f290dc26524354f2608c811106fd4cc606582d326614f1e280916e85af02ec16b80bca69b07fc9a6524785c2491a16bc40505ad044e2bd8112a78b1ddc3bf92b4a7870dfc3748608a4d317342b84827832e49a2411c48522dd1f7e41187de898b125c26284b11042209a9e0c4f902d61e8c09153bf8fb21ef412c53bd875a0ec439f53bb8ce617ac33b53b98fc620b29dbc169014d4ed69d581c327671ebc3c753b18b8a110a9d7c03900f201f413480daa75b018c1bf53ab82ea029a9d4c61d05524e9e33f8652a74b132c25453a38dce18129d0c0a72176022a951c1ff25454e7e023806aa27344e404550cf8c46433a9cec287051608dc9cdc3ff05dd4e662bc8526a72311f49c85397806e033c04e53958bc6180a9c9c47d056e00f40515391855e028a9c7c47d01a60ad4050538d85ca02e29c5c5e708a94e26149808ca70f1c7435393730bc24e1610285a2a707035404052ff80724bfa9c0c17701554dfe37d83b2a6fb0fe4213537b831e12248de53798192122c175916d23794dde064805322f7122c8bd51a38916468a89cd13908794dd63c5877f01194dce30d93718c321a9a9b7c6c506ad4db63838526a6d71e1c40853698c36186498c5367a4ce1a9c30d8470a6cb0ba414653638b4a10f29b0c46310754d7e23a8470a6bb14441d8813ca6b7082c0365359848601b29abc2a90ca54d4623a9350a55f185c2418679255d080610085e10b454d560128224a6a7185c94e530ba61602a29a8c5d324a94d3e1cc8352a69b))) (q (ReplayFast.packedGroup 6 0x1d9c3c6930b178658561518ba4a617011c985561384e201fab08c4f70ab1583e30686628cbb19742ad5317a62e50045d78bbf2abe20543bf94a502aa2e92b06c4f70aee1974aaf88910ab5582e1509606abff0a5caff544b85aa0cc298bcbaf15d600cc2188085067e0cf4023876328961fdc40994bf0a46545289ec14b294e44f419f833b262d512e19f833d0066512ca525127a24e19b2b04c5830925581e19e83390062085a955d54925565292b02c03b22c6136c03e476b8862021419f833d008e116401784910ed620728b4c03f22d1580e23b91f6a3070cf419c9182ac030cf419c8031042157fe19d8339029e104c1ed53d3852a4f4a9e8c50127a157f68ae848cabf70b1487655f9a79201f2afbd59b22aa56ea898c053019244c2864c03b219145963609164abeb058487f55f3890211c2af8c13908d602eaaf7c2bb23f557b685d950eabd711e42a145318a6211c2af4c795108e162aaf3c61d279d579626789bca69f011c9d546bb8d764d3aaf1c4f70a555076159861d26191c6e3b8888b0e354b76295860b28394ade24084cf25ba4adc2b653eb88e248349f554138576504a873c6230cfa439aaf0c4d7089d4a7e2838159253d577e15790f2abbb1714aa353b188ea4ec2aedc61d050d4ca623a9328abb300ec222513f88e644faa20d44122d5575e23d9462a5f704cc97d5415a82a10f2aeac57f091d574e26784eaaa9b056c8b987288ceb13dc3d941d383a6545a337c67508da19baa4ac57729b220bcaa64f5581a643e27a7c4d10ad51fce16a94948e333d547a746f18f721e1404646a99da2052c6dd441f871a1aa41dd86f1083e1fcc38c512587264492203c4070e8557463768734ab9f535c95a55cda8864e02ab6c4f92ada44f404753c58056011c9e2806c84370e54362821b06a9572e026804f0f2957261fd842887330e6435d8354ab8f02441f087e98fd21e0a8a9c39f22a557160c1815723c2027401084650175570e18290e9011d570611f82ee90d3199c434855690871e4c42155bf815650a6a148300ab7b1054388875cab77054404754a185d25282adcc2ff07120c0282dd05b052e388aadbc2710f3956d61489232ab67056c05155b1852e055404755af80624e22503c5e7140d56b603381b7150d56ae1268293060956a612682feaa3f0124a8f55a780be009aad2c2912aa9568e15d91ecab434b44162959cab3f4bbc8dd559da8520bfaacdc585092555de20a9576ab33121402f889508a205a42618558ab2f0e5c1a855958c4619daab2c05f1036559443684610cc1564e24092dcaaff55fc0545591899e54aa9dec4cf0a1a00849de558f81aa4b6aac6c05900f5562e1d68284ab13130c22b5587818e523aac2c4690515560e2c1871128ea485690a852aa3df0a9c8f7416f809a05bc05347758eea01aaac0c7251275487e00d921eaaff1e444368664aafb00e4951557b82d204042ba81f2aaf3011c248943d00d955de38883deaaeb11ec0ad9276aae705ac0e287ab217202aa0c0c0e3030204e2ab8c39506a155be0a991fc83fb09740fe8220aadb052c091556ba1c6023aab4c5d10b7e1a9aab3c48901755596242881b102621b43f0855b0aae05a426180c108ae0aec2ec8666aac703040eb80bcaac3063c26780c108ae15b415d85d90e56199aaafc5770925461638a860d23095576118955b8b3217720b9c173255948b6156922caab3183430a87dca823185c23c947f249a11c244bc8970e6947be06382d32822027c00d801f23de02f2a08c2d308ca11a42ea9410aaaf0a9c23e861d013e007c98fc28705160b4498f555588260c12aa9c4f9028e048aaa8c0372a6d553e0a9857b2a9b13dc935554b80e218d2a5fc02f08b210ea8e1d209238652faaa4c0330875551e25c9506aa8b011ca57820b233d550e23c846f0c7a1522aa0c29b011954fe1508634a5570504955553d8b8e194298ac52b262a20daa9dc0c5031e2252a9cd4c9011d54960159524a717018c9c553ad80c24eb2a9bc477088954b6a968fe10afa3f4aa9ac409027d518e0ad9462aa6742fc3be5531833204faa97c72d0cc154b62c48581211154ae28084810ad1478e19291e2aa531164023877d0f0242e43bc80a9014e01b4a7f80eb07e208bc1c79114aa4f052485f444b807e112aa92c04728aa01aaa91c0a72a43510c249551f80961f62a8ec4970961546e1fd81a506d210a23c4c047255a1e24a7f551982865292976c05f090a11424dec48325d926ee4dc89bb087226f2a8bc39d0851545622c848ea2670e748998428aa271654a4b5511863e10aaa87c1772559543601e950b8556027aa84c29d0121541e2398442aa0b11ec0ae80a0aa071594a80c4090e8528ce2e08a329477247449683b5124528ce020844a945f28b40538b20945b2cac5ac81771641289e8018e10944b289451d8a2d076a28ca512ca25145e0f045134a2587760f2c51240f7805e4a94a7f40f381ee03cc01354ff88b200bc03554fd80660232a7dcb7b008e2beaa7cc2e305ce0dfa2efc5b90bbe4e12a7bc813092153d64098492a17f1e7c85c90bea9e71dfca78c815092153be2db926689db1b6c36a84eca27300cc89c54ed868a0814933503383fe00e41134fed85460a847f65003a00640cc14e8ff6a0070a5c1499002a9d70a4470154e9880a10048dd48938976) (q (ReplayFast.packedGroup 6 0x3f725dfc1491a152ede27c84f71a5d2e6684f857d212d2e4e2bb85831b252e3e211827506692dbe0198ad9a85e1242447cd470b0634fa445c61d26ad1fa67f5857d1fc51ea62bb85831fc91e9e36c84568ecb11e49b3471782a2044a378c4652c451a26b0a95d48d0713fc3d9435f8cfe54f21aec4f909ee3e2a1adc4ff02da049219cc61d05a60a220bfc52f0872123a093c347068604f2085c57f0b124262028c6f116de2b645d78051051e00cc04687850fd6042c093870706760ce4b0c412780a20a3c019808d0efe20543c287b91e460ab4612918315fe1ea49bd927318ed042e028828f006602342188083067a0cfc3be87630f3e1e143f587b9021611e428a86f106be1a241ae835b0d060cec19c86290f5206b45c78ba507c20f6c20a8717111e222c3d387e9024e0ab45e991830ec9049e093812109fe05fa3f4c1590fd12e3e3d4810b08f205045c981490fd22e3a5c9c7a900a20a3c019808d0f0a1ee41568c252306580457f824301924b6a3d4c051051e00cc04687850fd62e4c5d2417d8b123c8a085cad9021605f464d8f192b8e1c44656417d80a20ab45db828f006602343bf88150f0a1ee45d295c70e2205f458c9183173105f69bd955f177d042e56c810b180e1ea478c410b85e231c40858051051e00cc046877f102a2f3c028828f006602343c287eb067605f25e7d59b17f52b665cf82a900a125760b4872b0ab51fa628392f68f5300cc3f4405180a24f3a1eec1590306493c394435983fe4c2210ac7e10aad05f6aff95771835042e0aa8ad917f5014610a83dd0b4a314c5f581ad07ba169410a86f10d160d7c1ac833f06ba0d6c341833d067200cc2188083179e585c62c84592c160a5c046877d0f021d8c3fd876500a210fc3d48799103e042c0be8c1f0a2a12c20bec1ad023a060c0be89eb12ba4d0e3629160a27b14449a14c1f983e44f4b1756078b2a4ce25f5c3dd0b4a08540198bcf2c2e582c14b808d0f0a1fac5f54c5980665882629cc592c2e171c6174c1f8b8e2f4a5f5d5ff0b8e2fba5e7c5a518a6581c2e38c1e87bb08545e78b9f08f200ccb158ba5052e02343c287eb2c6e0a5c19d83390e0e0f841ee8149082a2faa984c28b26120a1ab15cbcf0a0e58f40ac84792c5616542a3863d090a11c2b1ec215173e00cc5d28297011a1e143f58b93abfe2e4ab1dc57f09252f3e10a8b9f176e2e94ae38711179d58e6afe843aac6f187432b563588ce11bc32b5633902a557ab15c2150ca21c1caf38bb7173e2e94ae3c33b067200cc14b81552b8d31c60198c7118be302c3f4c2972bfe1fa40464215842a4f3e3788b6e94931cb45245331a962022a990c489031e02fa86bc46508da195a57cd16d26412b7636d80fd06fd2b5e1c995c88ce3178c33842158c3a0b4c1438023051219fc10a80b9017a0cbc19883fb08ca09d432a86fb2922060c21442158cfe4c7430e9331019a085457c8c2f17de309422c814f28b644e461b85a5279d085630e82d3050e008c98e867f019a0a2456b8215065a2b742d2960717492b7619c86530ca2119423c86fb224a0304a4589ab15b22fec0aa8c0a95b3053c0a88c7095af301c86b8f18842b090c998803315ae1694b03821508b22bfa56bc2d30cfe033430e828700460a2499883370ca6194423284790df6030420083b30326098c56b8ad915ba1164a2d4215867a0ce410a50d7829e58aa10ad0d7042958c64058812a6631bc49988b6eac5f171c61b562d887a45768ae9290ac5700cc04587850fd60cec19c829d2c0e0f842d287070ca158a6a609627a2aa566aa0ac035282956b60da95aca30b0a8c8c253c1828e4f0295dc08725754ae604392b8aadb052cab6441f8eaa107aa51c47b294503de22c80f6a31b020c8c646df85661b7a8c1c02d2305589635586e2a9bf0a8ca6f530d85363fb243ac0cd10e919c616f867089ab018426a459f85664c32070c33f01c110d621a859e83f70cf40fd41d387f6074a0fec03903f9571606295c48bbf18942ef52a1854a4a82a49c38729255276245949ca74b14249d2527ba4f610f28d3c489234d48b630e922caa6f00fca9b444b88ee112a9c2c6252709494630f9250ac4711b432a56178066585a4a8c94f12661d544a85621ac2a1242b0fc2ef06ce097cb0ec3530445586e283929cac2b457421e46df88f209dc33f8039261a171c112846d00461b7c304560780660a74b03808cac17171c61255b789024f1a9d3c50702b2151a98bc7070a91443628384ab0b2a150a575c41b06011d9e1fc82ee8de34e9c3b38aeb00b24c5c5db910d08f21bc45cc803901120294adb827101b601eaadbc5c700b200e413482b30cfe4c34304846d0dbd4e9e3b38aeb0de22e649c4c059007256da886cbc32c2a1d9c57586f1173200e4019843101120214052833f067a02343c2877d10c21d8c02281ff04e2526c03d807d1796183431a85a5044a0a9488646f180664e245e185b105421bc4b055389a62e2edc23c80330c3a2e9414e9389173e0aa4378829d00660cf419c82170b4a4e9a9c4cba5053a1d9c575803327121e143e8949b17960b14b0d5619ac320f72b0dc3012c3310545e75617a7120a4cb03c7850f72581a3b3c0330862021419f833d008e1d8c3be91b30ece2e6414e8ba4a617187432a4767886200cc042833f067a011c3b1877d2366) (ReplayFast.packedGroup 6 0x4e320cec0c3091250140ce921aacb300d42d8829524f5595e2c2904a84330864ab856558d0224e2b29c4912ca346bc17f426d80a6490212ec26d04ba0dfab27cb27248d591e306868284af1f643de8256a4670a649194131833237ba07cc0f90261582e0b68e14a797090c9e555c780a6571c0618037230e21e2ae3d5c716be582c70855c79a721edcae38df721be526ca009650ac6f26cc86f56178c1a49eaae3d5c72c154d5607e81a4a5934a3489d51c9860241260b492c89c2b05148fe4d3998e247223dbc7b7183f121460f47b78f6e1ffc4308d391c2a41246538c5b113a017c655918727a600f4618524b8532492a927c4890332493c09f518b887214b2824ce1526aa34e43db87f70ffe2184b0b8f35090a017c229889d0bb2462c8238ff10b6221348249042a317121402f84530bc222742ec8451086221342668f370c1a4f4c6a78fa7202a1a0c7af963723163c62b0bc48500be57fe22985e108a2213426984cd2bfd4d5670a803700a6461c70a92051a7209c41328053006e030c03c83a10486591c8e14e159b8234e670a964f08b21edc3fd88170ffe218402f848508a2114c9aa889d0bc234e46a1884d2c76363a69cc05f2c2e34e4426963b1ac5585e02f884d09a61334b0b95ff27a6354cb1d8d36a6ab121402f84530bb222749aa4e15ac9e3852b28c7fb102e59446f2963b1c1d59463fd88170ffe2184b28963b1be64f4c6f156519c7a4f4c70047b78f6e2ec4b27c4592b8e2c5457e8af715c2227402f884d162e461c588803d2c762becb008814ab8f014c6389187006e2d7c59e8b31166e2274a0085b1052a2d945ac95c7279951b6306946cac9b553c78c562fac5e18eab25c47b2c93056c8e955b388f656cab23c46508da122cb22c09f051e030c029811127923cd477d8f0b2c8a07dc923828d080202e2b22cd231e6d590e27f94168bcb080c2f254178862505ab0cc2ab03fe02c48f582850c4e522a12fd4d9102508ae12f822a812f14340cc848905d2030405f80210272025c8e64d6982b6141c2a44d23806a16c49e987bb04251ede02f8d231ad2586442687b6a5c700f40ff92e28f6f3cd4242805f08a617842ec8451113a1edc821904709a61334aff8ff10b62412678c829f0c1a18d442c880b0cc21cb482447b78f6e3ccab15c0872c5559060b6963f89fe15623dbc48500be114c2f085d908a2227426984cd2bfe3cdc3db860d08623bec9e9885910161a0c330872d1f2158f634188588f6f183421896371a2e00bc78c829923163e9c7e7824d0b624f4c42c885d0cea00463db80110425462e14c860d0826462c809824d27a658beb178304a317553c38a918aac6f183423d815b0a0e11c49fa84d70a921c1c78c82990c6e216440586610e5a3ce2b17d14f0f9958ae27f87daac47056cb0dc50702755866242805f08a6176444e80df1bd638b47058e2f291e183415d866310de1f4cb0c82991e31586618084131e3135a6691848500be470c716884d113a12148e18e2f0c1a382c02f84530bb247247158dfd27a6216440586610e5a38c2341c0870d05348e242805f08a6176444e84591c2a4d546918d671a7221346b1857f2c7655943968d68abff017c155803d03fe57fc013924704de08942e586a701ce189cb0c4d2388b2121402f84530bb222746918d431b2a21346c7857f2c765594a31c72d1b2d348e02f884d113a017c242845108a61784b0b85d909a6348c6a094631aa64f4c430881b092616246c954638c1a0aac01e81ff2bfe0aec923866304de219c112914f0b4a18d414c8d6e9a471834218961b2c4634dca0493d309562164430880b10361984249955f0aea153c69f94d908f6021ca318d22ac471834155803d03fe57fc15d92470cc609bc4338225229e169431a82991a75586e306857f2c76205440d9565229e21b439693d30cc60aec6ac95ff80be0aac01e81ff2bfe009ab0bc4c3090a017c6a28d9109a613342bf963b102a206c409914f0fa21f84b0b84610c1615640b4816d018234cc15d92472c32355cada8d70ac330aac01e81ff245e09bc1d882250b961a9ab0bc05f2c2a355c155803d03fe009caff924704de08942d28635053235c2b0ac5b1052a18d29aac05f01be33b46758cdb291e183442682bb26aa33a270ac48500be114c2ec889d2386582c70994011c1e37942bf963b2aca1cb470a560b890a470c02f84530bb22274b058df11c82500471d857f2c7655943968e42ac17017c42684852386582c8e496151c0237bc9e988611036124c2c48e3eac2b4724b05860d090a470c02f84530bb258549e9885910c2202c40d86610e5a58ec6fa5615890a470c02f84530bb2378c2bf963b2aca1cb4703560b890a470c44e8dc8a393017c2428451099a134c8e184530bce00e4138888700fa039c08c8827248e47229abd35727a558068a793d2abff44ec1428131880204c40d251c380a6030c01b91c2ab8f01c4b1d4a4b949a135c525554b8486106c18253cfaa9658ea9b3c47b2c354d5e331880b10b14d5633196312c75224e2a388930a89438e0a781c48ce3185c3384c9b882e071263bc14f1dd131c60298039230d316600e935498a701149ac921e984b438c048419d80b6067260fc6d90db6017c22b4c07830604ea5fdc58321492fae23c86512a86195a5e9ceeb02aa3b925e7cfc102aa)))) (q (q (ReplayFast.packedGroup 6 0xfbe6dd805f07dd22de38a945c87df05c41f78dc70862124440d881310da457444e8dc90c1a1a0c8c086750d0222da8c0cdd92002060c2ec92c8a2eb1c540a6852aa2bb124440d886d113a290c6e284850b265582521d3f31c790fbe1f781711b8e017c5214a47a3fe449a521ca432c6e16542188491102a204c8a787f9297e12ac9f98e01113a381430686831b9e05642a28df922f9290e248881b10da227452182bb148e1834594c6630bb24002523c59516ca2da440a87f9297e12ac17282e1090a045c22884f309a6291a521ca43092220543fc94bf0956204c2ca843122ba45d4306868316562cb4242948f2276114c0e8818d03122ca28bac8150ff252fc255915d102610c46ef86830c1607fc242913b051a4c9c1d986fb0a8945760c1815925320302521ca431b89400624284529653179c2798a478dd20dfa521c4cf22e928a6309955893df12248c0496185720a1a41ac6232b3d1db62be8cee8e63060c93a43ef87de335a362c189248d1aae362835287df1aac0b8937b1b8e0fbc3988b290ed91cc659b8b590e622d523b6c3ef02e204546e380c9057237e403f8a4504f24de43404731a2ba437a355c171022a371c064859507de0ae46fc873100fe29145208961070a09e413285fd0bf213c45238a430db61aac37185b1110a2cdc3b6916d293e27ba419c26524362b743eac6d509e11ede5ae8b5922d91cc603f8a2904f20d421f7c171033b0324029811525fd05c63db819d0e62400478581711dd10d36383854482e3345c9f98f35282a3bec78c8f352c323ccc0b887771062553c79841719e66104c79a8299282a00bc5d78bb31e6215ecaa781530e2a20d441b88330fd61ec425783e307be55bc0e483ef02e204141a687d52a3e47e43ec56199e6a3ccc23d9649007a3c6414c816d0556474c04f961913dd5926b248ed6a83f571c21e5415805e437c2d88295049a2004a0a877b283d59de14c946d8e2a51b2affc3fd0e854826387863aa0033704398c19d0f6e482439890012bfe124440a87f921be3bd2affc7311dc61cc480093f309222054aff88311e1a3c3caa78f06ace7412c3418f6cabff4004398889d1a224fcc01e8431102a204c8a787f9297e12ac789860d2bfe59c623d815b0a0e028cb388548abff1834acacf0f0d063b42a02c4cb0d4d40063988f109da705b427f855a8e631cc4769963720023b829c6c84d1fc5400602f803d230e307c24295fe9da71cc47774c4f8b4a5012398d38d1da6313caca84912c6e205440d88131062453c43687e10e62161499f96730c1a121402f884d08a2114c26185d90cc60aec89d81692c224002b39c5851062453c99f805f0fda4012398c02f102a1fe421e85a7297e1ad4b1b889d2042183461b8c3b103a1ec440987e1103621b43e8848500be213480e845108a615fc26185d92aca198c398872f05760afc7ff913b2aaa59cc0b4825102061564346c7e309321a324aec48b05d221244ae80c0989f313c2485673882648cc82481c6ace30a3c8be4c4f9da659c440988150ff2206c436938d005e10f42d394bf0d6a1f84b1b93f3090a017c28a87ed08a2114c26185d91e06183433086630d9e0aec89d81691dfe15fc397872d0ab21264258881f189e1dc2b38ced3271a5656248881b0fa23c0412695a51e3d3b4e9c6967124c23b4c248802f0862205440d88170ff21f443bc843d0b4a56543069191048601b4aaa80092ce559d623491eaace7017c78d94c7109a3c72aaac2992aa9565601788150ff210f42d2881b0fa25652769c49124c259c49c6802f102a1fe421e85a510361f44409843100be1214aca860d1da60aac8c884530be62912769c47b007a0a3c14c80a3109a3c740ad86831da55656aca8f20ac83130cb205671a4c23d2c20d868108562a228e4d1c92add176e12485daa71b4e346865663810e598ab37c5771a814e369c68d1d2c6e343ab36c169024959ae20d951d8e5a1d723efc4970fbe54729c6cd1d271a1242b34c4cf08ad599e8a78d131a3e3464b32c2992cbf1c54b26c60d0c6d59163068d1ea71b206c3e88815229e344c14c95552466090c15d938d0c6a571e2d29190ab2b0a64aaa94058486464601e82ab23214e3630591eaa67f0a6438a92c182a64b022edc599267e176a904cdbb24121edc6e396371b71482602f8485271a48246f987b7033a336c248881b10da371c30680df280a0aecabac6630bb2114a862c731218937366e686831bdd50162488815229e1fe4017843d0b4a205c3bc9405220a314c23680bca80b183414786371bce1c3c6fa52098f6e371c90482bb0922206c3e892331b79213e4208851109d4e361749209833a43ee06f948e90ff21fc371419d983e06723fec48b0dae1b641d0c2e92b2906763db84312b8e0e8470590451f66030ca5090470c1a4e347f890df0fee1ff4870819d20861a0c7b595752c9a41020cec03718b6014c244940524120b840ce95f88743571c3db83a121f652849c68efb2cb2183479b51c38e5619da87dd5c71b81329e01c90fa8743571c71680370186329c029965f2942481403c91c304860e84132846508da5912b31c4f929b159863069658acbb1ffc9fdc8610c754e369fd965d00a600dc08c811105ca4e32a4ac4f72929597e1389204acbb482423691eaacb716c4b0b538d85c2461c1bf4197832e) (q (ReplayFast.packedGroup 6 0x48c69c94011e222274438848500a6114c2ec8cbf1ff23fd47d0857f2baa55943968ffa9a73048c0198ca50246124440a877f2b5e348e7808cbf983e34e2652d4f32a811ede40a877f2b5e3c021f7c343068a46ea10ec039217905c637484f0824705c43db8b41018a08742188f59024641147b5904700be1214a9d8453291e183482185d9057658aa091cf5902e21edc5a080c5043a048c7c68f8f0c1a017c242845108a6523c26984cd0bb20aec97186631ebe580443341239eb205c43db80c5043a10c465f8123003651242428453291e176415d8f370c1a58ac799412387de329482b80c508623c6414c905f00be1214a9d8453112a523c2ec816905763cdc306962b2102405427c814d2496093442c8d230f3e004c091505f818a2d040ff82ab013e46a42328469220a48bc98482e506861a5c34e8af906d2017c9715057810e10c46c18d7d09f259dc78c4ca5810e03148da950508f600f4242948f04fe11c427a8ca49eb305c492387b69d9f13042774d6f890a46f25a0cb412b89329677d94171e6d32860c78ca5194245b265fc21d1e6920fe244818f01811ede6e0821d82e210c410e87b708b220fc0628d6f003600dc5a094491aca349c6b19001113a523c04384ff197d35be06295c5226246d46938d651ac2021c02f8485113a54eca478453176e32fe6b382bb0bb21f6e30687da907f491c22c80c5086220fc00d8037007a2d04a248be1090a523c22982bb0bb235bc7678cbf176e15dcacc883b229e3d6469993d31a493d6621880872c8a118a767c2bb0862541423d827f08e213d468f860d0fb6198c04388672c0234926b7cd911aa618349ab4be188b2347241fd24708b2031421895c5226246d45f0953b00be121444a948f08a2114c0b482bb098617646b78cbf176e15dc2ac883b107e21b4767960f1a653b3e418808708c618348ba8d70997f362c696860d2c552f8622c9247226246d4ae280c51b2a34c46c484f900be1214a9d948f200211446c782bb0bb2130c2bb946310d12b368c4863a8f6f05c410e87b7005e03142189247159a2f8465f801b007a2d04a248ecf20ae3d643068f129eb300bc76784311eb259cc82f8ff29eb300bc218950508f616540ae828f24f616c47ac80870d0651bc3fb84ab297d417e3fb90de9d9f10c47fa90531ede437c2d8860d0fee49ecb31828f2a0a412a65fcbe1159a491c01780c5086257148da8cbf0a9a3b3c82bd0570c1a4a44aca8812a0af13dc2bb8f73206a1c540a6852b21c220649484ecf8862413c7b6860d0d061fdc86f843d1fe6169415581ff2322027c114839508d20d4c3489308997f46d4ae28be1159a491c0178ecf20ae183465f94751e1e47e414782ab24f616c47fd5057a0a640d42c987150d02415c392858315853b3e8da904b209e47e4306828f055649ec2d88ff2997f10c440996631da12f865669247018a10c4b1b8be1003600f45a09449197e124440a8813229e1fe4a5f84ab20be3b3cb318f02a0bf0314781860d0d063d84a82859502ba0a3c8be8544997f58dc21890271ec618342488087102a204c23187f92cc613d4a5f901d0956544a5f0cacd2c6e491c017843120be124440a8813102e1fe43bc843d0b4a2f8424884f70aee204c3f080c52b312f868da95c5018a32fc30686831ec22f7c5f09210997f46d40629021197e32ec908c2ab2322027c8d48c5304de11948b680baa0bf124482f88152422453c78e96651e89417e06291b52c6e1244908901d20be0aac14c8908a423205c3bc881b0fa203140c7859328924c848fc804505760a3ca7f921106012b365668f10a3af130c0b49610959b0314566801b007a51247a180c50922205440d88130ff21f443f094bf09564b248eb8f3ca5930314a82859502ba4a6414780bd05760bfc1268f009683006c00e80c50306055caf84acd818a2b3424888130fc22d048ebc57709ee56625a0d1b51e792b360178f43018a063c2c99449264247e402282bb051e12445668817081607cc3bc91d68f6f05c410e87b71a2205c41f7821c8f6f491c3db83ef1681491e06291a496832d0401e8d1f0c1a59646874b41886257148da8b4123f235bc68c92912cce20526b7cd6f1b2234bc6c38299259147e6062809f08ca57140c785932892008c8fc4b4188620a3c155924725fe437c2d896590ffe18344308b411ae14bfe6ab8d251a964b2604384f928d9491e6c596611aa147e604f846708d215bc14587012611460636d86d70ad9337e14c8b418e2a18ea3dbc3ef1a390f7606283dc87df00dc89843dd85d24c8210ec17107de11648c0821d16822cf43628cde843b116444e87b700be121422985d9043a0f746738ced0aee557cab2872d19dd0f76242805f08a2134c60f80c9022a523c03f82792c9d0876242805f08a6176422884d3183e10c48fc8ced0c1a0874a4783dd057658ac66c421d8c1a121402f84530bce17842ec8451099a134c60f821d22760aec331886d10361db63b68492843b2b842ca8183016207540e8916d19b21ba404384ff09e6505c25d8cdd01ce1a9c13781ff0c4e0e9c013821d050d47e621880c9022a46f41ee8ca700fe063490d8b3716ca2cac9e9860d2c791ede02f848508a6213467480c9022a46f42f3807f04f21eda8c0cb6116be33ac362c0c9022a01fc44a948f04f21b128aed6312501) (ReplayFast.packedGroup 6 0x4e162f09384aafb09a4abe55c58c1a18ca293c4f70a4d50568738e90a6ef020c12fc25f092130be61793772829565624895499026205c85c8779295d30bea0a8c2f2a925654151887109221dac409881721721de45d494aeab2b0a8c06a8d12aab347e43905549a82a55161518f18aa5b045c278951f8dd24eb2a7fc7f91026205c21e90b90ef25512a6dc7770f1652ba964c67d27294826178867d15b232b478c870f19624b2431b4775808e1dd2617d209282a4a2c1518f19185e344aa54c491288602aaa4fc1551e8151be2308526a8db05a46035415a82a00cc56c868ea8c70a94197545d8e1e2522a0ac7f32516081c90482f10066505456c8caca82b4a2c904803315b2505478c5431854a0a2aa0ac70f00662b646588d16a6f70a8472553798b62597486f5209a4124dde1518e4ea2bb00cc248915d102a1cb43fc843d0b4a487c4268e56a6af1c3c8c7520996de394a8f8c5b1241130ce21e85a5254530be01991f105460a841478033237a0aec197867d09221dac40a881b1026205c3fc886d21721de421e94af0c5a32fc63e487b806646cc4388c2f186621ec80c525799621c3c78c51b5a366495c9cf4cb1a3661e143be8861217246d431b4cad9b0a32b4658909310f646ca97fc0d504d24b6a43dc0470efa1e0485c8779014e02a443d806aa5c700cca1852c98c1a1fcc6c152c7a75a2132955c3cb12094a3689e813ea48f0114426523d8de64b32918d4a9092146160aa9184a42305a494d51f98b961b0411151f1848655e28dec047290d45768ae8490a36b182c96391faa35305a40f7487b81d60fc4163887aa34b0a9419650e78906178c87351898b6218e28bec77f0ff24aaa895c54121d712ec89550bd80be11427afc1511acb1c3491e4cbf8d9e1b443304ca1851a47c49184c358c1a50ca5f0c57b2bc5147e15d90ec8587055478c412385863c2c02f812300662f84aa0878510da30d430690010bb24a349f9812300662f84aa08c350c1a1df428f82c3086244ec0c18f330d063b5a61ac2c3113a3cda603c1592c35147e28f82c3024600cc04480df291e0aec79a95410f0a21b46038b298c1a017c5944c07824600cc161851f0112037c79a95410f0a1f4414d948f0576301c7ea8aeb2125301e091851f0112037c8d24bdb82b2141c60347318dd20e9a347c8711df5147e65f81150192014c1618123010610dc5f0821d226201fc00e824304ca09e49bb851f031a06240c18ca10d1e30d4655964317b5147e14d811501924dec0298033010610c405c82bb1e6e183428f80910f0a1df443087b327a6359427b8f5f0e62404a28fc60d086205040f681eb0b2a102c17e87cd229e147c9e990128d1f09e413281150d1d359e9e688630f0e550265fc2c3024600cc44e8be12a821e144308cbf1acd417e413913a9ebf4064b238f5e9ff7106c0e44f598f0a21847ac85b11df53d669e68f369acf3bec9e98f369acb422c9e99014986b30c461a921a8c2b185427e87b29ab71b9c3534d398a0e04fa5f0c2c31e691a6626894da8587048c01984311a72116416186991aca017c2428453109a22742ec8d631ace2f84691c60d010602343c2877d0efe21b4a6c88151eb12f861518d5a8d330b0c0298485183e11442698be1019204548de869900fd2f8609182c3113a10c47888be11a461dfc40a878510da1df4242805308a617640418ffb20be3eea7fdc12305863c445f08d231ed71dfc40a963a9a4700cc0468cbf26192f86a008f0e8587048c69c84590066020c2188d23035a3fec02f848508a617645f0829b2a821e143be877f10c221b440a889d09260b0c2be90bd0afa1f84242805f08a6176422884c308623daa85ec2bb2c1e36627b5d13b02d2060c7b5854f29b236627b5c55f08c213fc3308d3285873dac30694d92c1e18dc33086ef058614643a487358e6a21142c5505f8c1a53647accf5909252f865f08ffb8066014c0ce80c9022a01fc1218485183e114444a948f09a6063415d90ed1ff60a6c82bd0eb2a813fee623921a9a47048c69c84590066022469195410f0a1dfc43688151ff6037c02f848508a6523c44e85d90576583c6a2963b1ed53fee09180331a4655043bf88150f0a21b4430877d010610c402984852802114c2ec8cbf113a415c82f84931ff62274a0087e8a0bf3f8c9e98faaa0af00ccaa0877f102a58eca00878510c2124c2c4905727a640a282bc89d206b50048524ffb8c1a53647acc54f0cc1348e0918d3908b2022444e8d2301be350c6ca948f00be12149f984530576363c2ec857f2c76206c409886d0fc2198c23095989a47048c7ac82931a453d660918033011a1dfc40a9401092654b47ac857f1fd13d660918033011a1dfc40a9401092654b48514d3982463d6482b8f111a7222745b788710066020c2188491102a206c3bf87f910da4ad4aa4843d095618b4231851d206a3fcc9f985951fea1a047fd857d155940d62d28c1f090a017c151828f206a40042ec85e708a2583c26982bb2276523cab1818d03a213cc37485f506fe0d041114d399a723d646885057824634e404480df234a59527acc123006632947ac4f6ba7e636427acc12316de0a5c78f4ecf8c4e0a1a419c39306fd1a660c68ba124351a3e419921b15ba165434786990daa3b3a69ccd39022a0324029848508a601fc2f989389a73))) (q (ReplayFast.packedGroup 6 0xaa401991b30f021de43be90b90cfe4392a6dc38f008e47ec053822f29b52e4e5c98d870afa3632aa2c2a90ca953ce2d29256a9e305440aa8e72984b00cc0aa8c2528c1539e2c18d0882ff160c388817ea8c31c448f254158b26574a733c16d1ccd1dbe04687810ff650522cdc5e1267908b6116859b28c10f868d9803307c254a20b9d3df02e61dbaa6dc0eb297b0fc488a4935899e24d2a54c5831b2d520e9bb941492671cb449954638e2214ba16cd4e505b1505621e94138b4a222aa07c16b2aa54f16afe843c841744e404593c50efe082ca6d4bef806623e40d9951484ab095444547758b1236320dec03317dd06ce0d981bd0ee94f0e01984912af22054105940e866b108419a53778fee200485c877b21c932b685c8caca6c719fc92bc479111546a69cf848f014e04042ba91a8a1cb5384a0991fa90a719fc4294c33a17247ea438c4ff02ee52f2435c06b10e200e413b8c2f006643949648f19054630ca0cdc19b10d543968728870a03746148434c3381221e043fd8c3285b30dfc16c833307fa19ca462c14f1c9d21c6438949b00d521c6462887124ae00cc80c901b1e314b2663b8f18918b495c5b742d985b2231292bc2a124130a8c77b51cf8db21b5430351bd86820d14110515d8912066405d50e5806601acabe8cff8b4a5882656c2bb0155231616e837e90f700cca79808a906745ac8aa94c0903f053c689438382a2346212cc38304b11fc613193c28f8f054477e468f868220ca316c2d523750f86046877f102a1df485c91b5255a06dc247432f85aa473a12ac62d102901ae0358d170066095419787c70ed2169404687810ef21a3c03583e105a64a9c23682a505a6314c06043e184d600cc04687850fd6539c25587690b4a0a9416992a703fe0a14111846908de189c1d483491e32522c0a783e10e0e1c542a48f308d1f01ac34747c780d65512197c06b065d1806169913a865f30bc774406b80d600cc56c82a31a2501ae5b7832f04aa18043f982f1014a01ac1518f208c03095419782a3051e30bc1698601113a3bc2300c26b185e18a4019843126ee124427a88150efe1fe495a843b028212ac28e8fbf254e11a431395590a910cbe87382f104aa0294300806b10e23c0a035c033010610c49bb849128b6205440d8813102e1dfc3fc886d0ef24ad421e843b028616b424c806b00960cbc41084b080d701b403581030962207c41080e1065e08b43b1460190e230bc770432f8c1a21443e3955b2c1e19841f982ca84ab0cbc3008cff185e00cc04480d704aa21c46a79545011a1e14430826b2412518a300c32f011230bc06b82551ca655143f88033008e46cc3c0877900da090c3b485a510e2180417892571959180633e85e3066619bc30083fd073e10a23f8c033008e46cc3c0877900da090c3b485a505e24b2443d462d8ff24d8a197c255011230bc06b8033065e2b644388033051e343c135832b092220543fc843d0b4a18c4111912112750cbe0198ad90fe221c412a8089185e035c019828f118a09ac197867d09221dac40a881b1026205c47c87f910da42e43bc843d295e18b465f8c18918b21c46178033118a2fbe24888f9902a204c40b877f21721de495a92ad035e4e7a462cbef17e656523f8c255011230bc06b8b6f051e21c46178e4b04d60cbc195826b254e07fc236828507ee439411194830441095612a8089185e035caa2915c84ab0aec0448c2f01ae00cc46288710fe246f413588f915b20aec17882a304aa24e28decd37290e52a40228175109a354a3f8cc2f10e20aec67a8cf71a1209ac2c48939092a19f4185881b1a0e242443696432c1e340c3e0c5d92b25095618a8491290e52a44938815009e0fac1c4877f04aa022c3e081b10fe21072462c089185e035c462915d92120c2c49c48c592725054135828f057630bc18a892722ba53c4019877f0ff24ad421e81b10376169447388c504460e5c07ac0f50235457633e826b237a30bc740915d1cfd505615d91bd10e230bc7498e6f0b1224e4a0a89370622590ca2d8e8d0b1e3a2ab22c72b247e1d3c3a8893e985f30bc0669645291d592616f91bb10921c041d9564786860d14146564585a630baa33c70f2c995126066932105b6164c0c79181289201742449466ac871cb4306828f006615f4b0d881510361fe4436880f087a4a3c31882bb0eba102c1955467822e2be42119466ac7b583c4369436ac57182c16992a6ac3715f424653fb8c1a4daa971c187253547462d886349eb34b8c31d4be997ce2fa41bf4cb18e1a593261ac5e30fda120c4de93950c0e13342e586e923fe449c9d64c2fa1ce30d461793fa986b3d64617962b1e32394c8e88cb0985f58ac617803308b230d49458d071b3202343be877f2172205424985750b0615f46c58d910a02120442684cf008a4edc2b54c35ac5600cc61a8f590b4a55f4152962b006602343c2877f10da2054249963d10c2586cb26563d985e1164690561b84d6169430687490cc2176430286e90dce58729fdd28b1a2d4d5e9fd8784a03718349ab901a9eb33d64945962b006602343c288612c3616c49e68d990c761c3c6b8561ba516355c6ac964d0e1e586a7acd62b0066023461784591eb158c6011801f00f158ae1518f19185e1164151928b1a25586e9458d4aac33016422a55f18b764e12af1d66310b1) (q (ReplayFast.packedGroup 6 0x26c2b45c0592b1523461558906919f0d0c1a088d1119e0ed446956898a0e049a9b8c47926e21c7c32855fda5f644eaa9fc5c30ec954be150947d291742d49e654798012003ca6c54338b2e13ca85ec45910d5406e0a995fc98ef066430043b3876622524c1c2a328cd152eb1394588597017c42682cb1306017c24280cb0a96114a503d63b1b250b2e02f884d05950ece18b913a8597260c165805f090a114c2ec83b31b8a15fcb1d95650e5a372a1d9c05f090a114c85e8c1f019600ac1d9810b092620543bf9459011a266e15092a11df90ece01584d324de0ecc2ba8493102a1dfc95a808d029e26461508ef68767178426683b29307032c68b82cb1b82017c426805f090a114c2ec8f3313222e5c79889831e712646964802b01161e14430860d2a8e49bc2d2953f1df5070e0e196110fc21eaa4c1c4f70c1a1cb46b28661101620ba413c82721190ece2399547097217242f683b2904f15ec84343b389e6046c1b192670d4e1bdc2a042cb85960ecc065848500be42f422984cf0a97176468d857f2c7655943968d2087670b2c035805f090a114c2ec93f31e5215fcb1d95650e5a3cba035c05f0c1a032c22c806b0922206c436900127e617646e2952f1b950b2e0658d171b820b2c792802b0c1a3bec15085b128650b2e0658d171e320ecc1658f190a96370478c802b01221e14430946720350ece1518dc0859709ac78c82cb051e0a8c5a88b4f090a017caf882d303fe4a9ca3c80c1140e0a1431383b3104e0d3c35386df899a1b7a1a7c34f0b96088a165c26b1e32152c32d82f105a607fc95382a5050a189c89d83b30686081c0528c1f00be44ec503948b0332209c99283810595152e63b8dc08597260c4c8899b045e0fcc165854b04a55a1eb318812a9df170ca775685902a453cb41c29f28ce389ab40c46b0a9120364068818a37b09ac8de46df81ca1b7ab3fc199018151a6236858f099651a2830d0610f0150e62868199287159f607293a4a8e7499ca39567b8b9a1822981d3b126d24c0a2eac443089211a42ea567981820c3c05d56738c3a4d7ab33c3a90671598624493c6acbb00c415080910f0a21849e6965b8b4a551a9f6c47d27d9596637586a6886b13e40a38d6483f307e421a56439296540c47655c58e1a5712afec7150a5d4af636083568823104495e5131807644c2acad1ef1be51eee3dd8634ab1700ec8c3433985520ce2aa9c149290554260a194f19ed6022aa41c0312a1150be2c48492a7871a7439053a9a85e58ea9bbcdbf236b00c477c51a980e24f322b4c4670e5615a25e4cbc9178a0dfa88dc0352cb52cb65968b2b06fd444e1699346a1cb00e48de50b188c2156a830c7fb087d3de62c285771bdd3b662ca8ac497df446c0a481551db106f6019877f0ff2022c21e843b028206f25e8c1511e752dce5b9923a821716140854bbb8b0e42025cbc1511e61032e06590cc96e71a5c8894aefa962023240fc81f1a1921dea788e79029e3a8a419cbbf1a252006400814902aa3e52400cf79029641823bdc2d104b51dbe9e18eee8dbf12cc2544267a686088212dc26704b60dfa365c2d12b15145e0b590b12aa5082e21e843b037b16942558bea82fb082c0de851702fa1b2c5b78f311dd23ce42c382a92b291b2e147867f0d963cc47748151298244e43c185a521c219443838be128023cca365d30f0d9620cc77e829d1e351b2e770829d1dc905f60de847904161b7c28b867f00661dbc23c93a90b4a00cc21e87fb102e44e4365848f0ef60a740be8ee48ef73bdc0a78ee08d973c6414e8efa8a2f4a2c105423da9363b1211dc23b047a0dfa161c1511e35082e1618d170a2e0b0c019820b011a1e043bc877d217206f40288089236a53845d994db035a035c87245179ca60b0e5b7820b96e606f402880890586035c28b8d1717664b24105451780a21dec365851710662e5c5e9820a8ef70a3c33f803308f2520c3bd46cb9a1a20cc68c451797763bac5f7820a8587014436585171a2e2ecc79882c3041700cc105451780a200cc218808310022bbc6898d19053a05546878877011644e43f984ad095e1df43bf85171a3d20060288801091e46a40d68033256a44e43c1952921c22ea45dd817f17a146a614791a9053a05540a48efd1db209ac916835f076247e439151a99e3621ee2c18f22900300cc40a94ff0efe2ea45dd815501151b2e33f84792bfa11e4365877b9a260a7430e859f1a1d1b2e14780470b2a11e40d6867f00a200cc30e887b111605042d2843d01ee1fdc40091a926ee42e43bd831329c2591ca6d86cb267153fe01994ff102957f678c829d2bfa3bea5b9c1bd00a233c472996431caa393c5b9843101060a740aa8e4b256a21dc89c87f30efa1dfc25684af1cb6145e40a8a29091e145c3d9564f8d6a12b451456438cfe11e4727829d1c9657f62e3888a837b06f44358eef1e6a57f424785891e9557f643595d3806620543bf808b2787053c78f41bda51621ac68e93c32ba621ac77781bd1e694f0e9e195d310d63cd40d6886b1a3a00ccafe808c845b082411655fd97862f1ca9453c3a786574aaa4cf1f02aa3cf2a7bd0b929ed4f0e4358f3510d64f0c68e51a9808e1fdc40087fb21721dec40b91a8a78721ac5e18bc709224f0caa455d390d63962943d28726115656a0085971481556633f9412a1cb) (ReplayFast.packedGroup 6 0x309cad787850fa22bac791412ba492023a058c073172a104c1f083450c3a0d0c14682f106da0d8c21280ad11a204ac05887cf119e23ac0af8d3902cd23ae1a183411362269a467c343068e05040a78145026e2caa3e7c0ad00e60bc41b68363084a18741f08b9508262344095834506860a340588485068e191432684710f9e04dc4df814f028a36d2095c48506860d043a2891b1242225432683bf08e2233c29b812b02c523461f083450c3a0d0c146836d06c610941b7834101b60bbc3a2891b1242120c32683bf239a233c3e7c53702cd152e14783e1868a0d0ca59431d88b20f82056d3df015a01cc17888d10fdd02b603980ad0f9e23ac18e82f106da0d8c212836f04f61a7c34a828f055e257c2a5824d17e2104c39087448a970d0c1a088f311ea0ed42a5495f98da31e461388f788b258da18ec2f106da0d8c212836f04f61a8c34a834115ee2bec58082910826241c18e8745125619242eb48eb80e60bc406e88d1823e01cc17880ad02462eaa3e7c03d230e234415587ce91a301cc178836d06c6109405690f911d630046478c6d08260a6446848eba1f201cc178812311c70aac3f748df813e11a491747cf80e60bc41a283430f9d236e4bc809511bd1fbe1b7836d068a0d0c142828b0c460bba3a2c343068209fe48d8921078224c2056c073172a0bc41b68363084a1d1405693df00e6104c31182f106de0d8c3f7828f055609fc13d854b11b6238658b824d1895236e0398413051e0d8c1b782f104f6152c46d80dd122a0b14573824d16f5236e02f81a0815b1d143118073172a06841788c7b27be1fbc14782ab01591fbe0d08345068643cc3e7c285015e0372056c073015a0b1402f8b7c8e8b047c0398b9505e20db41b18425034201141a28343245e0a2c146828f05761d14056805316fa02a485c88132b36496463940ad984e01cc02282f106de0d8c580827b049a00b405682ff0f9e1de402f806916fa06d4a154745868a0d0c14682bb05160a3c91781a1008a0bc41b7836308264f7c13d854b0e8a311c91987cb2172017c0548b7a8e8b104c1a28343051a0aec022824d162a48cc3e687cb229e42e43a280a915cd1d161a1834505160a3c146834105d202bc58b831d2799047e1a28343296902b61b68363084a0d0c1a38a0311ee282c04a80dd015a261409b89e7023e2f5a2a5c3430682280c3f7809511ed0c7647b820d12350706230852c80e72e843a28b952d3a01ca0d0c03f230d01ce0398b70823b0ac401e91bc80e7238c2a5816b0286573c0398aed051e0d141a190e500b20474142958b057630ac05590bb294904761478345068600c4045877d195a0a1203ac815295a204a039c8e30a96050c0478be302d61df485c80a7008a1dfc40a90bf06da0dc408e81a1230e00ec8c3807300ea237418e88ec80e71a8c34a91870072175c1a0807311c223ac0e088da80e71a8c34a91870072175c1a0807313e227ac4f281c1841a2f92039d18700e60c8c18f895f0382124a5f2c84d188107060e089f897c7152c0b588e302861df485c80a7008a42fcae7884d16212f660938141011e1df43bf90b9102a4764053454b91c6589cb468be515e642f45ec8be305422f54937854b17bd2f8e02391b30efa1dfc85c881527562f8c426801b227e5a8ab46d62711c60db41b8812702825a443be877f21722054b52968d008a5a9c42681a8ad4f34e4acd8b0aad1b0d0c1a3968cad4b011cae791d9a75605a469c959b23b15a460a092b515d9589eb139691172234e61a183471a715a461b68371280206a2b13c8e301122e440b38126a3b70544b13808a96bf2054acd48e3964e4f7c5af88e323b6011c57651dba1720d141a18347014e02a40b482bb23b604fa471c8e32d2205840938b9096bf5a445af56a3ab362f7a5e4c36f06da0d8c1b88bc8ad232c9c471969117215a8623d93d6a7bf00dc9724b5f9026566c5dc49f582d64ab485c897d9026566a471c36d06e204740d0897d02d6238c1a2834306820a9c1428313062e2e9c4f989f9078e27d2471c3430682238c4708ba7077a0a9c46e497d86da0dc408e81a1168a05145af816b023a1a8c34a83472d3e4f7c0538ae1008a221cac58b370bae057c5a485b112f95a7e85c969f29e918b61a283430c595a7e2c48b6aad3b5a6c5d0542182d20d0c1a38b21165605d409f850d16b1049e1b6837106860d1c09b9421024d5a369d580a72d1a2c428ecc343068e2f7c8ec8cb4ad370d141a182a929655a6615290e4ad2f0aec8dd53dd868a0d049ee569388b205f2872c26921c91d165ca87452d255a56383852aad27017c4268bc0a2af0d14889474597420db41b8854d22ae0694983836d06e215340d280cb068a0d1c5c887452d26017c01480268e8b05b47b5854d0d3e0db41d9913b05be1d145b28b6b0e5a28027b5c1431ed64ad2b49d50915c14c1e0638894a2af2e848ab8bb923de2c9c8ab857f06860d1c0a88167026e05a41a2834725da017c26180272c2200a4983883aa2af032c1b7836d06c60dc4b44814102b6455cb498aed174e4ad422c87851756218425c926f2a0e22749d88b9b0b4a2f345e4829d27995a4e0658ae108b22d2444e84b916ca4ec41658b5ea2af15fc5768b2722ae4ad2972c345068e4b92b48c15b2d11493e286924ead1f014cac5568d82d247624d8c9c30782))))) (q (q (q (ReplayFast.packedGroup 6 0x16143d443e787ce107ab62c5912d894f7602093dc869f09bc1a746df8a1e1b7a8dac033236952deb4794b6a86307fca18435f85660d7a604c073181155862409560a7eb11bc9fa56d38dfa11c252dca5b080e2b12b68c78b2d9f1dfcad756cda23a5292b65c183019a2252b64c0d521915b1e2e69162ad8b1404a4b56c382d6511602394452a295b062d282432729527615d92b295f3021485c87b3001e4eaa175c2eb293a2be2133c1ff04cd5afe02c82710b9a465c96fd1f722c6119496f56bd80b20872b09c0cf022a584a87dc81521f6204ab5dc02d049a01b2a9fc5b72a7d5ae61578656ad6f11ec0ae91d2a9c70934a71539f892250f49cf56b58c424ba2988c02f0ef21fec98894e0ad23122cb48511b88b2446ab59c2af0c3a027c238801f25f60a2ab58d2870cad5abe3f6801b0a3d5ab6306940d27995aae15b8652ad5319b4893924cad4f050429756a589ae4bb2b51c41b1e45534630694d0a2ff102c8bf569f896a1112b4ed38f02ae555ab48d17b0c460ba40118471017e4bec8dd568d83fe4a1ab44c03b00f1597638687151e454bc600e92f0956b1c9455a562782aa520a986c0310119400e9869002abe7008c00f807aab4f13dc0429416ab3b0a4c14d901eab170fe420281f2a9870ffc14554b5a20652d4a59c74f296552d63a38a9ea9671d5456954ad8e8e1d3454b547f861a0e6c9be5477900e2212830c03320c20242a23d59d015150ae23e9332a8430fdc8f153df8e2e05449f4883700024e5e3c39456a6db15dc27b852921c22064aaf533382ae4e5a225c5a508954bfe255936ca5cb210c2ab51d98e5654aa8dec12301b145762d28650a2af1434af950fb8f4242e428b50e5a88e5262800c05322b93fee02c84530bde01ea7afc0330862020c27c87b30efa2f6269cc84d003644fa667c1990add32b604f801f2611323e2c2959b102a20c48a7933e98f30a6cadd87850f06218487092e108c23d7a639c14b256931c60158090909f1b442cc884e988f311c14b82931ff9311e818829d1fdd25960a48e4692c7255c4b283bf12c531061488a24982f1d1c4984c01ac8a250a5f8c6190b452f9e1d193ac97cb42e49734be385d24aba2b1c0bd080a02ea2b0c5630ac211c25ecc14b01152e560a48297012112962c38ffa81f7129407d80e6971300f4a3b4b87822e0644999929a96fb01cc0568c2f16fa24845c38b0500562e243c5877f011a0a8c6364b89924201cc0568c2f170e2c145bb91fa8ae312ac2b84b87a5fe01ca5bec073015a30bc4908b7e96ef0aec59ec34506860a941424921808209ac9ee40b180be4002056c0b1015a2eaa058cbc52d3602c247ac45915c1152e2868343068e2482093c5e30c0d02c60938bc5068648b40588afb08b200bc08f854b166d02c601a811f11ea116457e80b115c123d61f088f5051e0aec56c8ae1167a0934b294b7588b21244a2192d0966300bc5764b15849a43b2505c345068e569a093cbc525ca00a4505812695ef0564b44454b8a962b62575c61708f251fa505c11f17422c9c2a5808d0f0a1f4403980c9022a01fc1219323291d049ea4d836f06da049a4f8c58316d527ae945807293cf032c091497986860d1c0ab813692bf182cb2340ad815a2f2428fc4750b8a111a056c03f164e01045cd80ad0a3e2dc2490c187027d147e28f8029124202343be90b923f60aec47a8bc492430a4c14e8c552d3631e247ac61d2c8d238615d83ee8a3f02b401d801b162a1fb41b7836d2d36049e30e82ef2c8d02b6020803b007e02b45708b1515f6455c57e80b1852656bc3c287d10c3a591c58082bb0602105458d40ad808200fc5938bc517360d14889861d1742591c126851e80e702c45e28127015a248403982f10162048cb478c71185502b6056807305e2037c47a829b0162049c091805f291e1214229918705761764014808d0f0a1f4443682ff2c1e23ac4708041192124860398127015a0bc449090fb11ea01cc17880b1024e048cb478c012b5e1dfc40a942f1931248603988f52b5e1e143e8829b05e202c4093812305762484b478c0115d63262490c07311ea0aec876824d2b5e1e1414d87d106021dfc40a820705e202c4093812315ee2c1417488e10926566c0df965d161523d60568b2691d70d141a192be824f02b40398345068623ac15d812716420b148dd8b64824f02c4039892116ee2e2414d88f5102a1dfc04794c30282049c5ba48f591ea24845bb963b2bca2e1a47ac073016224845c4829b16ee23ac15d83471716591c234846f11ea1e143bf8861102a4f34b26959b0922124c3838b850aea150425c8b7f08b216c4573888716f523d603980b112422e2414d8b7711ea023a490c8eb057602c4039834506860b14490829b2376591c60b860b08d211bc4af808d298600045ec8be692bf0d1c3c2877f10c2205431a86370922566c2498707197615d42a084b9192211642d88b17110e312a490c345068646ec66748f5829e2e9a475c8eb172923ce40a88130efe42e489748eb80e60bc43f7828f11d62dc4479912f01561e143bf87d1102a0c040dc849291e71e2c3c890b90efe1f44409808f060206fc24948eb815a2cc459088eb2d3e02aa475cb2102d65082468d1af15d5233e90181c48f9f11d42e2864e8163152c5ca80ad00e60d141a1922d0c3a0a3415d80b1168a) (q (ReplayFast.packedGroup 6 0x124447a8b48971b247c0d080ad0c1a25e449285b116923264018918f0e1e31b2492c0ad00e60d043a28c2f166e09ac94a491f86420684056860d12f2247c4908c5115f6249459b94350056463c2d2870d2a8e30e2492c0ad00e644048558c390b4a160c8d4491f834202b448f930d0f0a21849e685a52a8e02b4986878510c200c4306918f06de0db41b18371124a330c3878c74924b02b43068cb1231a3c8a48fc07312f24b640d08321015a18345708b21008e2dac48f878b102a219c053849302d215d42be92b716b1247e056914f28ce2d123a2cb4916fa30aa190c073251625e20d0c97903420c8458b827717190c860d08cab015a01cc4bc832116ca30bc8d98c910efe20542498cd30b0615f465d8d3919910c860d08979195601cc0698c7b015a18a434f869506860d0466987210e1e244448f892506420ed43a24b8d834232ac4bc958f00e52deea4591b2912f1164abc43ed8c1a21644058cbf10c61f4c85c82c52152434c05583012b720fb4a3c85552b961bcc44b4b0588da114a41cd55d0b6b166442888390b692bf620a830092f32ec40d080ad0c521a0242dc2c5288d068633e86791792526c62b8c5b11d657941a283430342238c8dd82bb10b63c5457e8c2118aa1164387937890b725e422c8b1b15f62c042d8885a92f358dc352d4fb290e2dea0d0cb05034211dc0228483237e26f485584c30b4a4f54039869f068a1a941a191bb239a0aec27a851312f205a46318f1518a22e3458d8c8b849a511a631c89118c6216c78e48918afa124c4488558960b0d141a18b7f160a326464580470afa124c40990b92d2d316e475949b160e32bc33e8c5b1706238402380a90f221f4418084151e31315e4758c57169e2c1c5c191b3008e1df485c974298af315c5b58b2115c2011cba190b91026124c2be95e516b15d0e1a283432d2d315eba18f1515fa46cc5b7877f18ae20543f689bd0926006c26785830afa44fc65a5697ad2e02a2ba1c345068646ec15d974315ce2c6c47984930afa26f42678b10ae8746cc5b787850efa1f4485c82ff048609348fd8b7f27ba2dea42dc70f082a216c31d5741923e0ed4492573f80e2124a1a6c78522822184255834d0c755cf63f6801b14c91c1622c802f008e1244a43939f2af2204c117838f21721c1405387bd2e770fc407587d8ae7311649cf40f7808e03da4a0c5830b0e3f0a49fc93f12821d1c4a1572388d2189c97457179f6e5c8c7da51418066450421f49d993a25c5c4ec49018e8e2402b9bc5c70d01268e3a389a2885b26343a3898e862b0fe418a842c939b27344e8852113b5435637f90d4ae6b16c46f157339c6a387c2d88dfeae63037c4f380daae5f0fec1fc9728ae5b048c81e559dab3a38d414a8dfeae5700dc8b840e781f6039c25084e8ae4f5c9c4c34b97972e3ba25b7c45916dd1cd6376855307ea1cd2ae8c55307ea5742b94c05301715c9e4c7855312ed27863a9874913c15c96012828cae4715ec2bb8fb2ae43141c2a05477a8ee116ab40cfc50afe41927bfc4652d013d5e7bf8f1f02a605347ab4f7f9e3e3f6c0a28f949ea35c847a88fc5028a3dfab90d0591eea051c7de4f5182a605347a8489b807a226ab8fcf19029a3b5ab8ecd2d19ce05246b6571b88ca119c2b74f939f263c72b8ccf231e3a15f478c49e387f606924ebc74d13c527564e989d50e8e275ab8bc75313b55c460a781491ea12fbe5f797111b795c36b868f169ea73d4c78c571584c61822b89c2a523d11a3e1fc86d9047e1a3ab88cbef1b6a05346e1570f8e8e2862b86c1551e4d524637d9490a0b7416c14c829b1c2d52de06194b6ae17045402c94ca91f300ac47c5397a72e20daa56d21b29595c2638691e4aa5b133c426952d25355c1e0ad9390aa5b0644a9654cf810a42e43d980a709ea533a9bac03326ea4eaa2e8c5f109e516fe89394848a1f1874156922d03fe194c32a85d10b7e4a1c37d86a70a1e11c2936c01f24d954b69c5952c82e3045c0b855a9852a56a2b82c0370186027ab81c17528054a0e08084f0a33f42e43bc94db233d237e16a922a91370aac46f46fd8dfa1cf234cc141272109ce11b82ee84c31b1c11441a78b1e1404267884d253654ac03081a68317522c0474079822a563c139826100f206440c58add0faa226a03cd58f022a03548c081f32506108403c86991135517e234945eae0318741444069805a01a2b7fc703261129ce53983b5152d5bf6348869b0bad0dce1b9836504f55bee87d916aadf305048b445e581861792b7bc0332a115bd6a6c94f4ade70fec21356f18576583ab77d38526314b8e2c9850d25c55bb652f9200add700fc5328477090e42b28d4d1a909255ba62d8952e97e317845f856e789764f42b72c61d06b15ad623390aca967009409f54ad80fe01ec885c057279142b6a0592e894cb11a4b5a42ed85da42b252fc5110a1e4a4a382c22f05e6442a370c3d5078a297a357c3b119410f1e235846d0e090d2e357834b0dc10ede1db83cf078e2992881d4ad220652cc55056e380b200ec97e807b09b617bcb0c56e1abaa510c9d556b388fa5acab6fd0f92db64e4ab6ec03f055e4e4487996db82ba0372b6cd3ab288658eab6bc477018649da41fc05f291e20fc06f56d5807652d602c807ca95b1caca5a48798e9e52b22f2ca0b10f10b8e17185e4883f) (ReplayFast.packedGroup 6 0x27348c8438787ee0fe48dd422787260e6c113434b870e0d2a130c4c10b9609825d5c4610c652e9e27b870d27312e8610182e12bb52e6e1b9925c84530abc23e861d0cae00f40ff822923212e4637b91c4814711ec0514b8d896e541a1fdc3fb03512e1e20a829106012e16396928f0cce11842ec8557098658625c1c1a7109a1204a514b7d9062118ca38852a96f30ad48b84b77970e13c25b8c70d159a5c2203cc59300f12d1614d93cd10b2218c85c878721a60004aa04b3d8ab60aec395867296630a547834b2d852a2c9e12695a0963715d48d44b11aaf601a2582d73d25612bee62c927495b711644d94a85a50e195253bc61d08fa11c211bc39b046e09ea53ac4cd25d928be60f8b7893d70a5c772422984520e54360c6c106a5273698d822892f320c48f2492588b2011c988878d0151248630e922d220e11f42e383ff2836195a48fc2c50e5a199a45bc5630349217e01792a529c117a603185e908a5209615795da90231464a6848058be646423f7c6130bb91d1623e82af2e091cd6a27885e87db0b1442c886310c20fb440587d3103642a4180875109251c9e2d28d668d4b0344afa46a3aaf2521c248939f048e093c40990b9014e0fc4075927c8d2b09ac8c84639854246ca316c7152629175e04287b28a6300f404e45258e921cd224bc53b0a6110a621495c907ee04ea0dfc1bf0a4a451ca464109812a059a076c0ed092e131c412810888971bf48918654868b09dcac643438956112a19bc01d02710c8609b8bab023b04745d0969b179107e63068810823b2ec43168ba1023a47bc5d08073185e07e45708321166e247c88d432197420c8408ecba100e630bc0fc811d16422b8402384592c6e521c5bb8b36823b01cc31481f9026e2e84351869f0d2a0d141a180d3023a0a9c2eb82852a0a0aec393833708b223dc352433783420d0c1a08afb160216c453a41f997420d141a181f9054e24920fcc1370d461a545d0969b2d32175c3a28bc90c5a183421880cb00ca068419b87ef010605f4617807315b630c44bc947d0b6209dc8a087850efa1e1c30188610f66176431c849903f21acc3778841100a11723f7cb4f13d62e823a2c137175518b65e6862d174104de5d0813707c34a2c45b43718bb2583a09bcba1026e0dc4954807286e30f84044969b0c5a2f2465592a90e890dbe1a183470a1a54c209bcba1116e0f841b78137160e2e0c4908371265a2f221b8c02b01120d0c1a38979011a1df485c91fb14ee4ab209bcaf707c20d0c1a38b7d0fde04dc045877d217227345178b8506e247ec53bc169057604fc2379646945f02b4045878510c2152c044891f2cba5934516862d199128b627b857726292736056808b0f0643842a58af716162c44b848b1a826f0d0c1a38141026e05a44e68aec86e302b461c8371170927360568b7117360dc6a6b947c86df2e8445b83e117622df44e6836f1722052c5dc436f815a0dbc1b6836306e22bb45168bd528fa0a8489f95470f0a006c2d288610fda4f345f44a2d815a2dc45cd8d3928fa57b45e049cd97420f845be87ef01161df44e68a2d011202b448f80ad227e551c00d85a50fda062c5e64a2d970a2f7c85f8cb51a722ee24e6c3e116fa1fbc1f08089015a2df448f808b0f0a21841b7836d06c60dc44e68bd70e2a59343168be8939b13e434f85150d2a02b4314872701161e0c87081a106860d04b2e93150a5a15d443d84ab139a252453b8a85076a077c54f48b780e62ec23f7c02b00622bea1f0cbb100e64b6403992a92d162b84590804707c21fbc3c58815015228bc0538169092615d415d84cf22ce591a3f7cb2107c2011c3f78b55116e548469c8a2e93e344fc00d87ec916f34e45ac857d16d51fbe4f8836306da0dc41b78b2107c22cb427c87ef145a021405680730342164caf28b650c1a22ec23147ef808e548a1f0c04700e62bdc2a58b5516b215dc1f088310fde05a4a9147ef80e62bdc5aa854b16b213dc2bb80ad06860d1c09b88b716890f86039854b16b22bdcb198b5486430b4c59e41a186422e840d0828f07c21fbc0d08bc9052a0a6461347ef83420a3c1f081a10fde0a6c5e247ef83420a3c1a283410fde17e4114803d164d1fbe19081a1051e0d141a0822127ba00f45a481230fdd0c86b4d832092f330c41508b4e86432f2419081a1174e0a7c5cd4925ab0a4f5a48fc91f05420a8c613491f966e0a7c5a2432183420a3c1a2834104d60884111801b0bd60a3c1a28343160a0a2a0d0c97903420c841a29113179123d6015918e834325e40d08321219a031c066874585963022190c32112f223d45a782a712f21d1419088f5169e034401b83450686561404f48f586421d144bc88f52d3230c247ac9792d362f2478c80310342183447a918e8e8b0c840d089790e8a2c1c5a7802b2d362f24306918f1e3223d63878cae911b22348d947458e8a25e41538979068a0d0c879831705091d1619081a112f20d141a1867f023a2e0c5838c83179230c4023860d0b6218d442c90b9054e4b9c1424321834225e4190891f0e8a04745d580ad0c1a23d42d88c2715f63144a33845910c250da47acb31015a49ec22c8aec8e8b247c19080ad0c5206844bc86a30d2a23d42d285d7040e2df43a28ae108b200bcb0b48f592f20c8448f80ad034224945c693cd10c621843c3881b261a))) (q (ReplayFast.packedGroup 6 0x5a8c78a84171e0d5de62c48d08aeef19fc86c5775ae5e451aa2ad4552d755b9e2c4857f2149518e38f96e6a6e7518c9b957738b1215fc8145771991e386abb7d65f1c2d5db614f92c18e2a1614acd88151062453c960576b9d0e032c7f75769a016279c74657679cbe279c7ae4e8f9d1e279c806576582d656fa38dc41b0e35499691a8ea2a0371c5401f84772a6e111c25585a524ca406abb1c16127b55d8638a975f8e4a2952b2fc29f2cbd470638a91c0a8470074a11575dac12389abadc43d2eb3169486c4caf82a632ba86cc47d0c3a4362b51c4132d455d5e1748286a38b4714acd57559d42399427c90fd1d61434638390d0aea7054c0a38d28aea3090cad2574f8b2e24daba6ca29285b021ca16574b9452118aba4c48727c95d1e3f98e7eae8b160c99857438dee144ab9fc60d231a3c1ab9cc8132abd5c966fa9709996201c4b045705882a241ab7fc41f1fbd45769878fa4a273457489c531f80464d1a931c71924c5432e13b90ca8e771cec33b510b8c3a4c7a197d0af0cfa0cba865d0cb00f601fc365910aad0f5a1c24856998b4a1a52b4bd6091a8d5a2e1629486a4371c3c2be973f0c7546be2be8b87235e124a64cc3570732565c25d84f28f77486c64c445f87da519c7e64017802e117c3dd8212ac930a54a965569a8864a42a74d0bf10254b1690a848ea34314243eb5137acca0a641f650fdac121c442c192148f47101489b82ee8a575bfc14544a78f464b12199c4f70aee14aa057c03d220e48b40ff8229016a02bc53b80270e06129cab4405b85be122c05f91a1004653a4311828d00b619f4131832f2c920ccc380819921f9589630e8a848b7f16fc65a561785420a7c6f355f99ef237b2afacef30afa3bb2af6ce7b0afa3a02af5c47d2ab157467e395cd8afa3f32a1ed43d252149ae0aa926a8d47011c01686a2ab97504cb1046938d26144aae1c477007e4ba485586ff2775563e27986c309e15636135921e9197035c46555858c3a0a3219fc0c92e510cf619e833f0ec555ee0bb814b274148964f594fc8d871b0c9124c5b8e2a316aa1dc4ab22c5493681d81231d3525363a5874f129932ae3068caaa2bf510cb814b9ba87650ba575c5072bd524769f890cf222d21ce49188d5077e24723a0d3f115d6445a193c3270ecd0c961928b9a87174934b698740861b0e2c1868872861f0c3c951481181062044a6c514ba2be050c8a5515fa2be3b32084c1df021155865988fef05323ff2598c29f166154c60a782a3011d54b630683ed0c694f0e0a893c2a23f1b6c88f41bf87a206faa94c02f2e71548e6c58d8921523582a88cd311b12350cb7d8d04a9f7051476d437786d60ddaa75c80f0eb9532e2bc8f30a4bf497c78c50f7a81243dcb0a430f861e4a9a28cc51908c5400e0918e9e944f3c7c80194eb144d52361ff922ca91737b438a8de6a8c7140ca31546b88de51aa490c2ab1241435636b90d48dc30f3c37045bb8e925742100c5bb040149562e6925495af073456b487d8b1e21f22f4c4830bd151e600f933482e70cfc0b95471805e54a2a34c05f2ac1070e2bd81c2986b473c61a54638d3a51a29fac46927e90b2e0d682caa52f2bdc94b544f82460372a1bc1771d9944a61fb9128a80b3c5c76a81491b7d15962b2911686ef0ddc21353e380622bba9eec58915dd44262049108a0634f74818841b1f794f7620a84171f6143d605e81d501810c9e1b390f4862b0c9c1cd83150ced4f5e6238e171c120a446fd4941928241942c48fc4a78705d49d053bf8d8e0d5a87dd0fb2b354e7e3eb871d0ca91cc608b8730a7330454a65531ba17646ca8a2c369228926de02c8450936326c41da83cb136d4a9628084bf096e359a94ac693278549f60c391f2a4f74ecc8fe525d82a6518290cc02f08b258b28e2cb7d10290d1e1a380e52ad107f61b3835303f944d627b91c497a744d479342c397a60b0c0a781531b85479600d801d099a12a42358450a38b15e498a511f8daa13a288ccf23052e3c52566d725027914b6a9b90ab09561694566852ca0af0a6c42d82c50002415a4b0c2e70c462582880d14f1062160c386946f25c1333e66e886b1aa90c9e1cd832722312f4e5e98db68587333c16191011c31333e5e98de68d5b0e4488f86ac8dc714342448cce8d5b1ab4371430d81d60fac3ec4237861a08da8a4d3610ab50c661cd8319084d431e0ee90c6a28f0e6c18c8424899307a4a8843618da60d8441584c8a2830e44b12487fae7621fa894c393084d08fe36c823f06fd446e8a491288ca711d42e98652a203054c6de50cd80620a740464d67a7ca48621f4c3e9045e0e249df4cc98b06308265ac6170cf219b2275c4f309d61b9ca024caf8b0e518a655d2d1058a4f8a64cc2e32bf131ee209814f2b85130626084f28fab1b6c3ea4c758b065cfc97a4c63ab9a557a62dc4f9029a0a7c566852a834f4fcc0d34c598e0e4c2a62bc60d231d3156019954098a3141437b854898732b045618755152530aea5895ae984f15f4610d4b12a813026a58947c97d342e430687b3001e434a5efc6db0db2113a5ebcc2f1e3d2f569499546959711cc28185052526110c25f8aca979b1654280952c978b17640584acb88d611bc93385e10b46008c2294ac995922b2c3aa8a9897830da41b281a897730d941b481cf025206924e6c2ab03fe) (q (ReplayFast.packedGroup 6 0x56bc3be90b9167602a2936d5e51ac545662418cf90bc656bc65a877d0e561f84af289bd1a06130ca3d4be7a99a4aba3bbc78d17c6120c3bb857709ee4abcb5785e3057632d439590e717ce45648fd878b0efe43347835159a2b23a525f3d5af17ce1df28acc03108b2616c8ac4be78fc261ca3bbc78d17c6439c95796af05762f9c22c8777124b47ec492931a97cf49b48fd878b0efe601a3bbd5e517ce1ddc74d526dabca3aaa5f3ce9b2d762cee02287ec8f1b526c59d8ce7005a2f8c6d58047255e19e4b5782bb1c3e02a422c878b0f1a1fe43bc843d2d8253822e7c4750b9e14449364b3f8986155a59dcbe3090618a4056861721ce61ec59d86792d5e178cc3b9127167e57946d64b3f8bc62c9490c85a50fda4e545f385fe9677011c59d96af255e19e415d9877015211643c687792bca5aec7074b3bad5e2cec33c9876967711643d693c3167e2cec3b9587ba936120c66a92af0bc60aec65a872b2bca1fb46748045137a15dc27b92e58152130c972543d8fda0184a1e58779b4e61dcc3cd5e51c4161de02384830c2e15dc27b92b10bc60aec65a80a930eb1cac3c7883d30e7155c26189bca99b178c3f682dd29ba50f69d682630dd2049a59ed0b90fc22cf405552ffa6be13d497f53c3a87a538a45bc04727851eb60bb857728891dce22c8431005a011c04285772522511440a881702f205ec3fc8779297e10f4a7084ad049e091c1048772817722dc05d47ab8f5a1eac3d090b9299961c60ba857f0ab161be0a49533294961b600593a0b0d72f04ae4497b812a25eac34c42b125923464689608884b0d9c21258679dea0a5c77b5865829654cca535863b0b63a1414b8e82b0c30554998585f8afa4cc2c2ec57d217e53d2c2dc29d05263c1ac2cc2dd08420cc24b2c9651c9d615e15d8676a3bb0ba4424917b215e4772542c47d055e2a140ab80a0950b11f4542585587621f5a9c1c6bf26321bec9464c9b8b02326a086c10d2705614e0188efa8d8f1b9c277454988f20d5c363871f0a9161460ae984f88f20abc9c8801f2c4961360ae8dc0a86f05d4a1b56cf82923b5a3bbd6cf0eed612e5da8bb10d4d612614b8f18b08f2094c22c01f2721610e20d8587038961062bc8e30b07f2f64a2b8ecc894f05dc253510b88fa4e3c069815722151a4e37b86930e45173e2e784709f673ecc78c521d923a42ba7d9d77b243a3ecac1ec83117c160ee3be8575299d60e6c1a808eb06f18348c68d12b06b344c0aa8d18b067342c0a5971cb0630a8c14d8f06b05f171caf3582d88f25072c15c7f31af160a60aa8f06b04f508c93a5825ac123cbac11c1231c99608614785a52bcd607e0a88f3cb03b053c790581b82a2053c831581982aa3c5a1a3c3b1068d488e39c8676a38f032c029803903fe09b48e39223004d522636786d32911488e07c9222b02f36d40bb8dc4a0671aec81958158e223c7a293c5770a4d510ea21955ea2eb13e48ba5813a15e15caa05c61b28156046893838b0cd9603e2de8442b01b36ac92c8da6b01733b40658db0afc738dcbf18e24b01335c40658ea485db10241765807ab5e3c22ba5c4ad2e9560162c18e26a6830bc41908e4516da4d02c01c67f017b0aa405e57cdaf9a343ac00cd53265e4092bffd42f1e995ff6a1790a4aff750bc84f57f99726124aa73d4e709255fde5cd8eb0817b033419c911305a6008c05e80b90de2060c9bf57f5af22579abf9d42f20f55fc62ca8936afdf476c78657ed8cea5ce2bf5d60920fd5fa63bf88152c123482bf3d6092021070638a81c123195f9613c826522da0cfc0f9958b084d5f8e92c8cecafc30b940c6833eafbf51bc70d524190925e5492057dd8efe58cabedcc091de95f662ef9318aeaf063c311924100460ae4bab57d78afa389a072c0e524e95f562be8aeeafa70554a3057d1852600c4be7c58315dd5f369978f00a87715dc6159010a1ab0a4c57747b78f6e557a2b5c56b09e21b9c86a51018b06124c40a8c7522021694a1d57cb85722432be4c6fb19414bfe23a85c50f9e4bfc22157c7a6324ec2275d31909d55f16ba28f14a4db4c642214225a4da4f6a0fec1ff055600dc13882252396172c1a981fd06ca0bbc767923b23d15f0e2be903aaf8307fc883922d025a0eb4013805705dd4c06069815726015efe0ab8920af7b039409f57bb81a243c290ac4f70aee4854aaf57b982ae034c87f57b79e924fbc68f4d27a4f20574693938f1a61187e30f90eaaf6b474c741572dae5a3a72bd9c0c52a09542ea27950aaf63031487c57af80464c22885d3ed003e0ad488557ada3de33eabd5c3a92e0153a6a749290a42700dc061847d24255ea668780cb1c955e9e0ff9624af4b1fe4bad56b1855e1874a3c96b0950b0abc30e9479150947d60ab91f4af470a541488f1ea8df1c54a37924aaf4358dc745579fa01e59d6b3a91d2924f10acbbd8926acff1224b3f578989125e22bcec477219d5e6eb708f42af33323c78e4689805e1a228f9c50d2ce547069f891f297571c545d591c0af2f323c82e579582d21cac2ae579389164732bc8d4ef22dd5e3ebc78e4094830c8c520578fabba3892bc6c5890afe38fabc5d5dd1b4d5e262c78501235611e4238937388f2518c9b9578781865a42bc2d6d91e511a6634c81c4af0716247a3578182463962bbfc58f26715df612695a4aef7) (ReplayFast.packedGroup 6 0x368466e8e011bfe2ce459a8085005e1164568d7ed2462593cb104a9b80665a4c6a58b9330c23542547c035046e11642489621102e16943289123151e36b49888a44951f11643968ab6945b36c46768b671c6e1dcc71e475b9c0a5a4c6ab438d8d8208dc9528a2d0926205440d88131062203c85c87e1136a2a3c70b8e1f19c6369c5a58e21168e1c4427b80470e5a4ab4293875b0eba02a42ab817b02f203c41c682c727712a3e24988150efe433478b4a2da0f241748398d791c4a403c3888155005a28b2531cd4f202a37f4809802f02aa1c4489a49b59ffa402c80497d31bf526ae83c8eaf1af2543c7c246ab9d8e15dc7604273a45a0ab488383ff04e60bbc8f3934d06ce1aaa1e1ca9b08722a3a1deca7f077a29c21dfc3c3133228ac1df8a30878726ac1e983c314c526ae4da83bd135528965128c010eb21d445684c01944a2a843a68a9c8d831c8c11b8c01245a0ab488383ff04e60bbc1b3982f245a1bec15686bd0d82088a3d3c7a714a147e6266844e8e471c8c159982e8e4709ac60082b323f248b437d8722a63700ac0198d72a5cb5d1401580331ad62edc87e52af9b924cc4955cf3f02963b7a952c5830afa41ba936cc25211548fe91f88fa92571054495523f925a0bdc48b5229a20e52341394947927a251c3a6894aa36344a4a3f8222a0bf307c82f42eb89160baa620c5151881456623596a8a297616cc335111811260ca344c4590d11410e15697a6a08311e4b124fd98112452a057c11f015d016e3fe805a837f1d5c0df46978d3a1a5a3f4d6e70fd12f3ec0d8bce86b311bc1ac49a58dae2692361c6db0d8514ae237852a90bf116442f4f9188f2518a63dc47926751f7e36987de97d302145f44b838b2651a24e6c47325490fa617b83e88ddb0a5c63d41bf8dda06fa357d3f317051a5e34b86ae870b00f44e640ed870a03b20fcc08503f13df678e8f7d1e3139de0aa931489e316542784e6788fa5aaa60bc53d0b2d2abe88b83ff0cdd1da614b876889e304542784679882a0f0224fc6d70dfe1a9c251849f09dd185e5598ab10e8e2aba2dfc597104e24da11bc2372bca19e424186170bc616fa11bc679046e3006156953c9777057c4494a81ab12155a3cec0590f39209e4138a7b15022eec7e84b3ba86e399c73b4ac9958e3aac7e3816b1f012b1ea1b8e7502da399251bcac1146e2b0a54ac02f0066335a50fc4830bd22f7c5284a1d943a1d243a98a1e904f2f9c4138fd6929f48fcb228c010eb2253a540c5810af23f3a53dc589083e15f47ec4a798aee38fa539ca730af2160c8214a73a09615f48204a67ae2e15fcb2b4a61958a2b0c3a58a9294a34eb4a03837e86b31c0c1ac4a4f925a248c1dd8948946f1d1c56249c1804e04b4916474f8e9e24b24a8d2291e311d3e4a3874f1295244648392ab12211d564a489470eaa24b2370c6e11e450f0653d8a6907822a7a4a6c033262924be4df89b5076a26aa480c9c513861d1c4e048ff92a2253460b892e83eb07b4b7981f491fb23fc48088fc942b0f141e78a7893c329445278755146d277e50e970f1429275e204838a93ab27544f089d713bd21e65648879158e1d2c54a47a78db61e9a4d8c415152526bebe18f14935b2cec7c84919923229cc540491992320f2c1e08a78923329841dd8a6684ff09fcba083bb079624624d2c6bf22210f9e4d889ad134e26bc1f389a494fb38a4c208e2a94d744f409c4a25958a2b043a78a928dc3527c6e543b7876e28943708a6b077a29f2833c9cb13260f3c4dc43b788160edc5124fbf8afe34fa7bec57f0aee3efa5f3c10b2dfd08de11b847d26a657945f34e9788b200bc56d975a9abf45cc93a4cb5ac423fba620c585111d2f9e24186170cf2178cb544be3849a00b444b4a0d88b25882492c0472dc11dce3d687728e03054c68646f5924a2832325d0f322d2055c06e431d8b0a59ba11bc31d1df60c74a4d8be3169e439c7058f190cf2120c30b85e3224e32d4a7292af0fda4eb44de86e9099a049c2ff87d7046e0e5437f86f50e024a743258c4097c70c7478c86790906185c2f1912729ca4abc15d949b17c6439c866877d21722f9c6af8243049a2c1c3f6951f0c0d357e86687850fa20a749914be79abe47ec74b4b95931a1d5c4c34b3b9d7242fc8464a179efa3a9c81b9067029254cc5ca4925942e1d2c50c478d80be523c9a280de8eef1ddc7fa467b82ea053c64d4671882a15f48d845bd8a0a140c2de431d863a120c30b86790bc632d489394108b7b16f4aa3431da93619ec687867b063a2f8c74592af2d5e0aec80491fb08b253da18ec67b1b7219ec18e8be30ce213dc2bb8483255e5abc2f182bb1d0e32d4c3a91fa8ce35abcaf2900a863b19ec22c8671063a4a4440990b9113a4abc15d91fb1c950c765f195e500a23fd46218e8d063a1dde14b8f1c8cf7526c3c687770cf62c342418629015a185c95786790bc60aec89385e9113a114ca6e837f1a02011437480a9024e1e2c13a877f2b5e358233dc78d0eee18a40568b3b124a19ec95796af057640e4b6891fa8cf7120c5ef867b17cd249695782bb12492cee3bb8b3b17c6456259dc78d0eee11643388be31d322cec9a45159ad5e3aa2338c6712d251dde3bb8be30f1a526c8739159090649b42bb84f7255e178c15d8cb50e561fb402292e5137949b695782bb24da)))) (q (q (ReplayFast.packedGroup 6 0x49e40ae82550e5a15f423e82371aba28b47b4868b855e2a143459173087f075c93a43e384aa03bc36083e3087e1cb42be847d101a124c40d880f10561054868875c90573a8c86c970b0b4a486467d480d8afa3aa44068ea0887f1cb42be847d058a2e1424988151036204c41887f90fa221b440790b90fc2247c332940325a2434c9c086d10b3a11840bd81790002013c2ab8c6f235e177442a8857105610fc6b6942b1eed31be23e8c6f2b7a3d849998d5098df352ca158f5a970b0b143968b85235e0b1482c8c632abe3dd4409933321724b446b54b858afa40247fe880daabe2034ade43e381ca393407286c101de095477a83e3136a2a140678d1087c715f423e90392abe204c85c87e110e23da49998d5d008e170c054425581de1b04072823707c649e412a8eaf1d22341c4dac0350eed095611b9279136a09540ae8629015a3254b0390d8936b403c74b8d568eef1164bac962087c703bc36080e5046e0f8c36ec2371cb50f8e7898bcb1e063cb41f191af0b870aec226c47d055e187486c86552e021bec35e43e3a0c631f43b9970b1ae1095612a8d1e81df03bc6e280e50d8203bc11b8f451e1e395c16283e32b5e26d461543e3858a402c78e8777082a0e2692494fc86771d443a483e281df03bc36080e5046e15f41c4872d0676170c5c2844c89e32b14aff8a92889b30ac59284790c5202b4249881b0fa2203c30e8da5082a0a44182875d0ebe090c12687070dba335432794ef0c0e11c422684f0970b15f461582c5235e124c40d881310da42e43f092d1170a3382611c2c50afa30ac8d78e168b8708dc07286c101de0e2423c85c31b461cb42be849310261f844388dd10b2a1a2e5629123274d170e19d80e50afa00c420e433b846e039436080ef07121cb42be81ad0b861a2c6d0833b15370b14527c4931247206c409886d0fc22e12345c57d092620543bf868b1d0e618ca7e468b8afa124c40987e1103621b4396823706760b145c245c387121cb42be84791fde37dc01985c315dd0e262be83890afa3c4c217cc2b1b910e267fc8e05201e00cc5778297200903be36080e5046e03bc1c4842f0d16248c74d8dad2fa23aea491c9231b8a0b1401a95af21aa26d63c287d1170e5c62491c03514e61074707468b9c02407401982351e3910be82990271c7a5f4484b43898afa03940778389085e1a2c6158d9a8d17368c74c8a9b1e0d10be1c480ef006a039436089b50e5a15f421782c521aa46bc24988151036204c41887f90fa221b485c87e1123e4a3ca0190d30da21674230817b02f2013c2ab85dd10aa215c4158e19087f03c42638527087e1a2c38385a50fc6194414795b8885f0e24077803501ca15f46dd841db0b62bba1c4c6c101de0e246d08e8b006608d4742438981ca1b0407789b50e5a15f40d682370676124c40d881310da1f8477a82c50afa2e1219dc0d9127a252c3a193252bfe448c203950307ca0dcc491892d149e245c47688fb247e0cec1c4841d058e05e4611842e936b08dc78182371b9200d42be90d51e2509562be8459008e515478940ef8d8203949528493102a1dfc077903b1c4256bc80540ef846e039495286c101de124c40d880f102a1dfc396825527ae4c3470f8e172b7a382212ac831136903be81f8e2520e65f4480740e581ca034c54240e581ca370407280ef08f231bc6df82551a9e4a2c6744d4f806a1164ae54255a51600d423c8d4f04aa586a6a7c45919ad31be07280ef08f21b046fd8e010afa4a2c66e802f08b2504c9e240e581de1b040728efb1e662d2c3968c6e9947535c8d94c6f9e320a7423c8237055230062258a56969708dc79b40ff85525fd2072c0ef01ca5a4c07f928b1a3503fe11b857d01fe1cb45a58595055229325a5c4790b870a3c2258ed881ff5a4c94582371a3d0396794823701de0bc419086c101ca03fc79640e58afa3cb43968b4b01ca3a84a5890cc81cb00c4396857d08f22bbc147829d08961874af38d6b18de2b144a586550b6e170c51681d70e3a1a9c0728f7496973ff46a6802b14c7298c24940ff8e5a03fa531d33115de206c1ec83cd29d503be94580ee81ff035407f894a8eb71c4473b438da64a101cb8042358b06618207fd5ff080e4b2a077c6c1046e0e343ad80ef2bfe3c6453180ff14fa38bc715872d158a07a44a540ff9e3208dcaff840b219a0a743c2877d151e1fac85c80ff1afe3ad484091fb0e22055415d83df05525eaa07fcf19053a1cb41548a5681df1d6c1c682f106421b0411b8f1914c603bc6728a7d1c5236a47178e2b16a228b427b80470e5a375c154861d046a42e43f092ad0152155c0b482bb09860cc4b808287065a4fc41d6802500462b1413181e701fd08d678c8e291c5620bc0fbc95128c103be866829d0f0a1df43c087830fd61de487080ef1afa30946bf40ef846e0a7454790b900a2020c01a8431035a08d46518eb52102011c8fd871102aa029c15d82c705521874b808287065a0ea40fb824307be1d8c03480ef061908d617883212fa63acc64f92ad23f6543c0b482bb1f120aa430e9701050e0cb41d68025004608d4131811726252a3e9369084945b543c421c84310e11d6e792838d8d8208dc1c6875b145a2d2c66b82a9151d2d2e01a9693172660d49984a2d979628b4b498d711b22362c54dc29d18491d6e218875b1536) (q (ReplayFast.packedGroup 6 0xcfe2e18f2c864f204c4da95650fc20aec2ec913b29a6115a12ac07508f215f405e823704aa0c9c0288033067e2e6c24988150efe53f4147844b118a0d1e2be849310261f8485c872d2db205d40b7804f140202ac2ad855d1782572416484fb0da6131c550882d08321f8a19fc0330e5a15f403984932662205440d88130efe203c3f094fd051e0f34739833f10e21b7c766433f97fa4dc4a9f87d70e3a1bc2193c0bd00ea095439680890afa08dc1938e951f62036c072833b82ea590a193c72d08f215f405e8327092620743d88e510cf63c5a193c089046e3ef473a8c0509262054409877f2a4e43347668fa50566112c4a580d7111648b41a3888684ab08dc79680330afa08dc778981d266106c611b8f20827719ec0a796cc80eb15f405e82370b2e01d43968ac509e21d0c992873d2246101c204913b0afa29fc56183bb0e5a2b1420489fb0dfe02240778ac7286e00cc73981b1173503be0b3813a80eb15f405e823700ea0954019857d01dd09567e5903f20e6032c0a88d7900564cc203ac0bd0afa08dc03a803301df2f3c99840e581b624f203acfcb1d5e41ccaaf817502a201d205ec0ef1e6603941a980bd03a7141c41140bd8c5202b41a9847901de039405e8f1d03a60bc420a8255208661445ae8ab719d22a0c700425584aa38820e9c0ef064e3c3a05ec35308f203bc07282371e3a02f420a8297067653f43c287d1060a0c0412182bb16de0d24064833f125a074c03f43498c5202b4589861d090a4bb405884cd2a7e166a19dcf1d052e10547c081492086017c242842f011e402c3c28c2b0d161fac3a4833b05760f7c1a490f5264e0ea449740bd9e3a18a40568a5d06aa02f40658c65156d02f605e8d6286ab116424888150d821dfc0a492b486a703bc79980e506a62d040778dc501ca03bc1a98a1b03063c741aa80bd20960a5c5b78d6f1b0d286e5a08e2120de3c74b65903b2b62455450d435381de3ccc07780e506a629f412a8e3294fb0d4c12a8f1d1f26376c27c90fc94bb02f481d43539e3a02247c98353082a0a5c04787850efe1f4440a83010576286c0198ad9092611645c980c9291d286eb04906e86a73c741a98355017a412a360c0bd1edd0d56019823486a702247c9903b20de032c9724319846e3d120fbc14b266103be1a981f708f203bc52e86c10e5a039411b8b4103062f6c9f88f19082a2a846e083f71e3208dc9f88297180209f418c82ad067e286c77d824d1a2d0d4e1a981f70d826134c278dc086a707dc23c80ef14ba1b0411b8f1920860d4c3a193252bfe1cf4891836506a90d4e78c84150e5a2a84b6783528cf3448c1b28679043e193a1a9cb8513b907de52e86c11e320d4c077872d01ca2cfc5a08e2914fa56f444c883103ed2cfe3968b3f04aa38a259fcf190af256f444c88312e3e51821a9c0ef14ba1b0439680e5046e3c6420a8b3f0e864c94aff873d22460d9434883530cf12cfe78c9227167d0d5634883550cf12e160ef894a885f10bc59fc9dd154207340ef8894956f03242ca92db022a5f9252ec6c101ca02f478549b5890a017c2be872d1036204cab2886d0fc21764947845708c22cfa48fc8132c351dde22c8ab687b31cb41ec46c181ca03bc2e1c72d0afa0f62217c743080e063489d43d989262f14ab243cd87b20f343ae40ef969603bc07282370b8608dc12a842e8b873cb42be85c30d82095470246c1af6237222e1c493102a1dfca7e859d852e3c82217c57d085d143e22c915a87c712142874327817a039212ac0c5150903be0728237017a3c4a072c0ef1e6603bc07282370b3a095439683e3064e057478c8415308e057420382af150a613c550917303aa1ca2193c72d0b8608dc78c84150d82101c1938aa08d832974aff8a588b3b03bc2ce8e528d1743348748b868b3b03bc12a83e30d1616743bb82c51e3210541c486c11bf90e2614b83888b3b3704206c2c50e5a014414995af2bf61e143be824b048a1f4443690b90602247c3329403081a1b442ce85dd02f21e5a3bbc6c11d111a2e12a83e301de387475386c1058a401cad787850fa22e1c78c43e381de03947854255969603be07282370d8203bc12a83e302ba49e478e868b0eee10544da8eab1d1a340c541c29108b209345418304936b18a405682c5136a2dd46a98b13170e1f4440d84930aea4ce486c49b5a01635dc42ac291164d1dde81d8ff5136a358a345d07920a6409c7628be31b210f8e12a80ef0d820f8c7558e8d006a5c2c3bb8d0287c71a2c11b80e50d8203bc12a83e310aa4cdc5c29609092211646c34b85902642e49688d1a90ab0b14837900b2c12206c3e88b871e391a2e07286c101de0954539903b1fea3a6c24988172e16358c22c9311055e29121f1d07920a6409c84b8ec50b06124c40b970b0ef2364422c94e284ab03bc36082370afa095439683e324f21a2c42a8c6f170a3a144da8cfa98df15f47508b85882a16542784855a4f205742be82c51056124c40d88130fa242e4a01938102d2215420a91af060234941478d5e90ab49e40ae8d29055e357a415d52125a11a2e36080ef07c649e4072868b1d2a3a0c67c803508b2586c406d7a510291a2e07286c101de0f8c12a8237101a49e40ae872d0afa11f4314849310261f84438882b136a1a2c693482b9a9200bc22c97591969203607280ef07c6) (ReplayFast.packedGroup 6 0x2cec0d183e3078504ee18980bd00ea03bc19d813b03a60aa47a982371e323cdc396841708f2160422583e5067e375c27f816d0ab60f8c41d951b0f42271451e835b0a7a0f14553433f8e5a3c6420b843105e20c842c0823701060cfc23c844b02da0d4c1f1860b2a36195429e89c4867f2f74242805f08a20cfc266937087cb08dc2258a992a36180209dc07501de0cec6e08f190276394a1f1c4790896260429e930a87b3130c2ec845487872cec0d183c32bfe27da1e1cb3b034627f21a9c4ff02da452219fcbdd14ea54fa189c0ef0b0202f42cb83ab01de01d478c8417017a165c2c08237062611f415a844b067e42143968a9923de3acc0ba986b13f90cfe11b8f19082e160419f815327de08dc6c183cd23de3ada189c35301de01d478c8417017a165c2c0823707861cb41ec8e29029e0f8c0658d7d090a017ca5287830f5e438c0e48169112a44ecb3c8407062656b450c43e39c52053c75994a5223a19ea1ecc3c30e5a160427b815328c220bc41b87e10f0e156c0b481750c02054ca528da88787160411b90851c5e13dc0a9871112990d4e07780751e3202f42cb823720ca0d4c0a983c327de35cc1e691ef1d4d0f360ba934f2766326a1e1d06502a63874a3088370f0e1ec4a41867b200e4c7475343538b0240dc835841b067f1cb4278433b80ea3c92077c0bd1dd201d605e823700ea0bc4077847d0676106c19f872d08560d4a19fc075067603bc178857d017a0cfc1e183ab090a11f430e82af092e19521e1c07506760bc42be80bd0783165c1d5433f80ea0cec20d80ef05e215f405e8237085624b406e80372c7620743d8869902ea396a19dc57d06760f6419f43bb8dfa1cf437f8470867f0cec39680bd01de01d42be8237067e0eec20a8e73058a2dd45278d3a87770bc4215847d06a72a84157844a867f0bc405e82371cea0b1421590311542101c52c433b817a03c20d7c53d0ca903c611b8ef081df01d417880bd046e03bc078841b035e0cecb1d83272c7620743d888150efe0bc420d81af08f215f40398237067e12141d5842b1c36582c6ef850725da2a2423884dd09ae0f0c37e863f22050cfe23c8c2b29fa0a5c63f83e320090cee05e807505e208dc078841b067e06ba10fc3272c7506be06d986881e315f407881af036a0f646f941b5a96248920d7c57d07b23f2a078c2f10afa036c0788493102a1dfc9128df31b3e1cb4162894b080e245a078cde91cea3f2c4f582c511e6124a077c07505e215f405e82370b2e0394077963b01e22054396877f1e5a3724a608f3e81df15f407783d91fba37cc4f58c251f8103be7e28fcb064e582203ac0bd046e01d40778479035e06d419d821f068f08dc789421f8e5a3c1c215977b15421d0c99286fd2246112c1b2864f043e0f0219dc353046e3eec7388f07055e1cb423c844b079a295a0dac2371c26379439680f10b8637946d180db067506be0d791ef036909562428895017603f497641b5817a01d407781b5035e0d1c2e18254868f08dc2e18df2835f06d40778479017a08dc1f293ef056a112c207872d08320d1c20b83bb154205b40ba913312e606bc4ee815b1c8d0d1e727857d02ea0d1ca228afe88331cb415a8a5727de3b941e6877719e90f362be84930e5a206c409880f0fc20f3443889dd02b63b32207d3ef0afa3bc424988132172396c9a78d1e87cb03bc03a80bd046e37241f282a9081d0f0620b83c081e315f4078440f88f21cb42be82370896124c40d880f081e369420b8c590eb9103e3968175068e0eec20b8b4287cb0aa411b8dc91bce11e4225872d0afa2b1452b8b331b3e01cc249881b1026203c3f083cd10e22774766853d0dbe1944378953e836b03bc03a857d017a08dc796872d07ca38247d8840f036a10acbbd8aa1264a540c4fc962302da3da2207cfb1046e3a540ba842b2ef60eac4fc950307750f9611b8f2d0b8608dc05e807501de3cb4396847907ca0ad42258ee71e2e105c1dd81692a9a2b221f2c72d0afa369c6f481751c2e105c27883bb2bfe540c4fc43bb940261ac5504255814a11e411b980b28261a22077c0750afa02f411b859701de06d412a8353075710acbbd8a9286a708dc2e18fba84ab15f412a8353083109562be83d92b2906d62be81b51f6240fc396977b09e106d62be81b504aa0d4e39680f1958a13c43a193252bfe1cf48918417081e102453f86eb187203c44fd4255869238920dacfcb1bd21cb423e82b508962b12077c57d085e09543968ac509e21d0c99295ff0e7a448c1f2840914fe1bac37f8ac3187227ec1dd80f101de3c1a078c16d036a0eac4b687e509c2139c4148abd01e22aea077c9fb155a1164739943701de4fbc69d42559e2615f445d88b9098e15f41a993ef04aa347a1a9c57d092620544188352898f2f2c6f98fdd183239fc9f78d45005e11643b997ed2c423eb430585a51ccd10be2be80731e5a1cb456286d70e864c9439e840708121a4434d89fb15924a3401286968833029420c91ef301510662be95952a2a2054418834906a738dc92e8e1a8693031c49e4255aa2a204c85c934f1cb501d62be80bd046e01d412a834906a60f647894355851e53f21a9c0a50afa08dc06585c306a50c9e242805f0e5a15f4193435380660d4c998814f301253cc34443538066351422c850f304258821a4c255046e))) (q (ReplayFast.packedGroup 6 0x1e74121913105fe526c72282c51b651b8692c83810c0715dc71c45e988ca1142225ce8b0c0640821c0c29b0702124c40a877f011e49643704381a26249642bb949b213e180c76040119e723d1c008838101be01cc6fa8cef16da15fcb1d893d1026165c85c913f0972551c9a791e51b662b2c2e4844a8abf15fcafc43819e8e3ce400880df053624341c08d470afe57dc6108d8d005244fa1c0c02b1842209c93782b8837f15dc7df40119e723d1c41681bf19de381c14a8b6d16d60e0471c913f253e12e4aa385950036007c6f085a509fe004472284830bd2258422981170bda13ca1c0ccef1c0e093414a857709ee557c40d88130fa21f8417f82bb0fca03646d988ab11521bc42eb88231c8906fe4168f391e8e348414d928900561e1461088610aea06fc239913f0972551c00d911f0b4a1fb49e6863b19a61c1c5658540837f00ac610857725121df43f087850fa221848118cc71986093487695ab057606fc7608603160a427a0dfcc210aee330c14d80b1113a121402f92ed0f1a44ec2ec85e7213e4c9c2618f9902d2063456e94d1279a348c27f855f070216bc0df88ac905b3ce47a3882d008244fc71c926909561b849b6482d9e723d1c6908041227e00ac61085771e8120a6b0795a91c09208e30592b08fcb4bb48eb913a8faf56bc77e44df89ca137c23295d88f2728244c483c907ae58ba3c3d0af233507060aa81c08eef0554ab5926a89c711dc271474fae5e431a170d5d908ca00ec7fd844881f303e40134017a156172423b9255007e031487f835705c10046126802d002e00423a3c7e110161564824960e8e6342e437892d11d651bc630688ab0ce900469e696ad00222172375c0831d123adc9fd95ae8cb32b0432c86e529262afc1c0910f14e115c614a829b1bf9070666f81c10b4a15c2369c16b1c291b06ae383bc8d7b0a0c13e95fd08e1049e2f181270bfe090c2d2885e8d33526c82996e927123fd233dc29b16dd19e623b80cf09c5128625082608ca35274a434363896a49542f18483137a17a45ef84d9024e09ec1b192012e7a4562170c48500be307c505948f112a02c42b182e122da07342f787308c9341ec22c8d928c83166c7004603a0ae090c162829b168a169430185d92c1e219c437877f0f2644ba31fce21024636b22f2c5e30906188cc08459b852a16c4a964549858a583a29cc05909ae139422a85ef296914ce01b85e489e30a548d444e3a3ee5b8caec44c7a01611646a9444b890a0fd6905949884630a6c30682c5168a415c86990a9280656e433182312aba01341fa8796885f05a4a014429a80610663c981f886a700cc14d93572a81095603a95dd035e532c11b807504aa0d4c3968ac486a706bc5a5433b8c32186cbe341d98db21b542ff41af80ea10a4225842f265e08dc8918419035e1cb44a5833b01b106be03a8429089606bc29c93b0835f01d4214844b085e0d4c2e2932f046e448c38384190afa18a405693512762147c26b84e30bfe06bc00e92ed0db217849c180d903b21d3a225c42900ea1064aee844a892f2b2c9d8848521c9112ea0c857d127a4cbc06c847527624c1424286f6885f42ac32490f322d2078460b442980ea18743e74419a65a01d21a9d5dd0b2d0cfe52a874714a50cee03a96a52761095637e91230f9d06be0d78255242a38da12ac1af255e48540189020835f4aac6e4407580ea3ccc189833f017a0cec09d80bd06260cfc19d82550b1206bc1d5433b84aa0cfc05e85970b120eaa0d7c47d0c3a0abc0d7984e862701d4799833f017a0cec18983530a0e10acbbd892d1046036a1a9c075067e0cec18984790b1202f478e842b2ef60eac49680db06a60f4c6ed8145090a26fc299916e87a7053c1f143539c4240ec615904320150cee05e8073067e01d411b8def1f6e3f1c60789eb036a15d441384791e3a10ac20a892d14720cec06d872b0e9212140588a25153e17842f6864126790cfe03a8f3306a60cfc15a847900ea02f412a8419085e141c0ad8b89014245cc39480c71782495c8878f1d0852105c4df8a3907a629a2217d3ef1e3a105ca7d8589285e20743d881c502d210bc697816b260e340a217cedb2d864c1c72b441980ea3ca2207c6df0fad0d4e03a8f3300ea095478e924506a50ef60178a0c86a701d412a833f06a63ca41f18b5d08f20bc419086df0c3a0aa49cf95e686a701d405e8eed1e3a0d4c1de814f028a376a1f2c58902d6233ca1743bd87c6376c78e841702be26fc1de951b019625fc0b58dac87c700cc5cd43bd952a2e6c6e24353882e16247109711173650bc015881d1aee1ec40658ac921c50cfe03a80bd104e165c19f93ef06a60ad423e8f1d082e2a4c1de8ac30e223cea1deca4d22420ef437d86bd11150f0e40a942e86a702f42cb882700ea3f447e38d4108b22ab219fc0751e660c4e03a8dc500ea0954794803317a22e6a12ac0bd00ea3bb209dc2af01df056c28384792e5602848b980dd0e5202cc53b407582760c4c23c80ef00ea02f411b8b4b0e5a3c64215977b04aa3c2c19dcaa10e864c9437e867884ab11e411b844b154104ee189847901de160403a80bd046e3c6420b813b056a3cdc396833b018e4fb4050801b02b6095219dc479046e0ad42258f190676141c0ad8b8922e615243948bc12b92271451e83d314d90cee78c8237242e) (q (ReplayFast.packedGroup 6 0x204c26f80dd24c20be429c905c85f30a6496096651f950b9e17380c309bd0b9e1738e75191e3a82173d55f102613dc2bb86510c46120c59e81751dcd073e2258f471e720674008813509ce15dc0e781ff055615dc471860f115622ec45881e903c222cc8e982f908d222bc173939c8c1f557c40a914f0c1e0b9c3598eae839f031444a893d039e4b5a307c1ff0556557c40990b909ee175c3058287057602a40238d1489cf033c26fc8ab0c1d112e7a38f39033a004409a844b0e62557c40984df0a72139c3c9453989ee15dc058853925d91e4eaaf88130fc2206c3e885771af2403c3a3c295049a0bfc375c2bb0fc9137eaaf88130fc242e440d87d1102a453c27b86eb09be1942398c5332abe20548a7881309ee526c328866d0d675994750465197d25e5c7e5444b9e8e13dc79c8577033a004409a955f102a206c8a787d10ca21acc37580c50896523c45588a905765bd46bc86f1ab52403a375ccfd1d0e0a5412682ff05764acc757965f1d411ace27b8577019e22ac45496f50cdb14cca4d8eae8ca33ce40ce8f472abe204c27b8be90fc242e4008907f09bf13dc2bb86232562178c24182bb0cda02a439580451501067679c81350246067426f86510ce6513c3598d010dcb116449c46b3855618ac48682991ad919ce138803d2322472c2e591612969194626f819d02463ce409a970b1d823634315c02f077a116462795788c1f22a4bf682ab25ae24340a0862f2429137e09a819d05563c8c14c9760833b048c79c819d09be183c6a88e8b08b2011c5ba9487293a4082307c8f71b19137e0ce81231e723d1c09a970b09be3a2c7d4963b102642e4b81949b2041137e14a85b12936137c24991a9102a204c75f8fdd1972453c3fc87e1279e18eca0484610c22183c35987df30e106760ce8f391e8e048c328955f102613dc21886731a963a1490c84590bae18ac55a4673aabe20548a788310aee1c5466f946f08722ad2328d55f102a453c14a85b12cba18ea0cecf391e8e048c328949b2abe20548a7867309ee1b947428fa3033a4012372d3d31e4119ce14c92c119be59942d88fac8ca304d40678f230e2a181e392894889cf188c17492b0889703145a091dc883307fc15591d32cea11a4917939d07fe570430342e7986a09bc10e419d8862067210ed1ed05ce287a0cec4192e0504d632884e7002204d4091821d033a112cb998b531b565674a96949b1c6d112e0ce821d026a048c32884e71e8e13dcaaf88151026453c2258659a9363912225d3d317d236820cec651033a04d210ec135024619442738f47006630842bb819d2936427cb74844a833b01649c49731043904d632884e71e8e004409a8e1f09ee557c409819d1b4e2fa4a4d8e24833b387caaf88130fc213dc2bb8059090a257471289b70a7202c209ac65109ce3d1c008847f026a50ec7934135a0ea0a6c041857709ee557cafb8c21102a001c001877f2dea182cad8819d1e5a120c72888f3057619cc443919b239a04d4857419d833a3ef2328c4e7002211fc7a38659024646f437286eb19ce36ac22c8b75008e194471b46eb915210c4bf6860b0aee13dcb7a8e450bc6456494e46e5853600cc5b78b931841196627380111e8e389c83a85772abe308440a802b0efe56c46b544e789ce00447a386590dca048ca4d86eb1bfa36a471495a71c5d1bae09184310ae253f43c2877d10c21bac80993d321091bae27b86eb17d23cda372ce1d20ca401c27b95af0efa1b947538be9293641aa372ce1d200e56bc3be84f701061214a4d89b7016241ac26185d90de21d1c064857b1f8519662738059002200e4138821d1e4a1e74b98438187022fa229cc5d909861d1a12ec25d0f39139e0088f4720da048c8de8e3120da4c6caa0877d09ce361427b80830de242e42188eb923f6175c15d860b2562424a273d0b9010635f4759873123f6527484244e38aee15fc7ed40e5805622da008cf4b002200fc89f801108ee03948fb85a509c6033ca5b803f1e723d1c8df949b09be57648fb8065086e14e4556845b100e221432c84e70bf65b5226fc5770afe3ea47ee8c0b2c9239e2001c003000e5fb2072c011007e44fc0724391a86e068c4764381a1521554a0140e5870203940088f471e7242ac2e485a52a6e11dc1b183570722137c37282952352427a26fd5370956557c40a8831229e51bc79143918b4a15dc26f83910dca0a541268b091a0254b46c546e59d1630dc81086e19ffe17a614c952c872339542f483911ad917a647d8299140a02543c944df8b4a090c72a84df16123544b248d8a89bf0e4414c95a1213d0e467ff9063052a56821c0c0111e7210dc00b8be70b2e42aca9b80b125da2ab42f785ed09b6284c560896d07221b9403394768687337c1a1946e81cb46fc008c011007644fc07287d71c7103963eb838100223ce47a3851509be036c07292fc89bf3d1c27b8f390aee1b8400880590fae0e0403992ed0162130c2ec955f1036204c3e887e10e8e1f9426f82952482381226fd2ed09a60aec60f82ff04864ff4b6a40e581b600ec2af84df01c90b8617096e30bd11f5e008803b227e3d1c79c83810dc2208c416877f0fad20b640a963b1fbd208e14d85772bee30ac77045e989b617a48fb46e1ad7e00421c0cf471e720044b5f83810dc2208c14a8e06904700ec249881b0fa2) (ReplayFast.packedGroup 6 0x4404c068e330afa124c40d87d105fe0b14a4d97e286a701fc92c818507720d4c77e829b22010d4e92c9131022a00c46648c272daa50041218ebb20ae526c84b41858ae20ee403f92591e321c3c15c975e80ff5c2c0c2807f06a640f49c48ff71c2200cc1dc940120a21a662be841c86a74e2403f8f09030a0ee403f83531bee16c46fb94012936383c709857d07f72cc48d44353830a0ee403f8352877f5ba474f435380660d4c7f68aee86a715f4a00869880ff4e2403f818507720d4c711900d2802097483b435380fe06141dc89e706a636bca008e3b293615f41bcca9b1c810d4e03f89e7030a0ee4a00949b06a63a3c12e8ec286a750040198f1f144e105457783890afa0b1485042e7858a248a12ec57d1855024e7008e050afa2a6a03fc1850772024c82d807f1c2e2d1c5a4949b0d8a38946d383ed28cd01fe0c28093022a01fc02c9401194e5c646158ffc80ff04541fd83b90e1e1054049905b0572097452a807f0e49024e08a809307f637e2049c0930b2a045417380592802329cb8c82b914990b9e08a83b9082a1c3c02c807f194e097615c82e714aa28e4892949122860efa049c18507721c9412e80931c321c3c52a93890571024e39289e7006653f43c287d106a610543878a9f060a0c0452a89491eb2463c12182bb0572024c2d2860b233644a49074353a8025c64577425d822a1c3452a83fb057106167858f35030a033c1dc92791e321c94a2e407f822a16543ea8af702b201fc064944c830b0d4c79a407f8b2a04540ac818503ea494c03f41858a0e05640c08379030a075451c809304ba0ae21a9c3b91e321c3c08a83fb06a51cc65b88f3286a737047928efb0b620d4a1dcd4010771184e0a5956d000a61b22c5c60d1ebd0ee637283b9019e2a122a9c24329690ee6372932f022a016465387d71b9604542ca87d50dca3c5411b8629236a3ce40568f2322322adc04687850efa1dfc3e8886d217220547a684930772325c83d8eb121a6003c0bd43b9a1723c8c2ca8515022a06b402883b9199a3b1c2c582c521a6500c42383892b72013c0268730877301442188f231cba05ee85c8083058a434ca0195272b72013c026816902f615442a983b90f66199c5f686130f2e17723ebcf150dca372c02c8115194e08dc3148f39015a1e4c362cc1f0d891e4e3999075287641ea399c0511e9a3d1c2188f05010656bc3558c2b0f0a1df412582450aee21b485c8cc51d82434ca0182c5009a05ec2a885530fc61ecc33388570fdd1aae61595fb0d551cc61f587948cb33adc7c7952721151846822857f2e5a196481e455ba3521cc49b644118afe3a6432c8d6087e715ec27b954f07e620bc3068af887e705d427b954f02a620bc41b90b90fc22be43d893ab02de02ac2ad8611038a013c39983f308211cc614796f88dcb004478a467b824611644928da28cb305d4a22462fac1e3c4a001c1510afe57dc99892150c5e000a170d2fd00b20b82328c6d908a90d361a694fc8c1f13dc2bb877688af122c02f85e32276115c337840926a9176e3e8886d217208c229cc08f0a72050cb888f748a7337a4b888fbc89cf15fc7734135a80615545f44011826a00447974429852a0a6c6fd41cf89fe05dc21441abaa4e1df4a6f4135824606ac7648f390356073c09a84e708f6365c5ba85e5214d139e79c81ab039e46f46cb8e4308b22dd402390a72692178c56d8459005e10f4a5f86b516ea112c2ed894489bf289cbe5444b805e225a0e7c1ab02463b240d58f391e8e073c9c4844a839f3ce40d581351e8e073c225cfe90afe0674a4d90a686a315fc0ce41cfa4f2390c81695af0efa42e4a4d90a7022a0b14afd94032702090c0b498271f3906ae09a81ab08f60d440e7803d2d6e542a1c8ccf502da33ca0e7c1cf06a23ce40918d0911ee3a4a0e7c351026a06ac23d8f47039e05748e9813503563ce41a8847b0bca0e446ac8b75205d0e4647b8b190b3636620e7c123289e073c1c843d1aa1e3d921a8c1231cba3d1c09a812303560d441e88f2286a304d479c81ab1e8e49e4225857f033a0d42225cc1b1f5e166ca4d8fea87a30a64155803724f256cc0d1943713e506ae79c8f47024606ac1e8844b1b663d1c79c81ab07a2112c6778df5008e5b62225c29b006630845b7857f1a8d0f4679c812303563d1c1e88df51b6615fc0ce865887a30a6c019808d18421e143be857f2bda1f4443690b918363074118949b0fd106ae0d58f3902460f44684867b1b650f460d5812327120f421fdc03908090f467498db32dd2526c76541ab835646f479c8f2305320f443728cee87a32dbc69041aba71206aa1dcc15924ea07bc8bf942286f304542ca815924ea301c8969421284506ae7a38123026a06ac8de82e7857237e448641ab85ce06aa1a8d49b1e9906ae15c8f231bf224342ca8a4d06f227cc0d581cb03aa0d444cc8a39079228aa1bcc08502ee15447b3941729363e7a173c159057237e44cc890d05ce27cc0ea8a391e460f441dc83c914aa28c48b28a2a85cf05a4603911714ae154c2ca8a4c839f048ca27964b08f64ffc0ad801d014251443948bc105ce0de413d9237039d0b9e0d483fb06e60b9a202c27129690be630690f685cf101491f41cf84fa48fa0ced15f092504d67a58011033a41d40ce8f39002204d47a3844b039e0b9caaf8815229e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e94acd96d91026402c85c850d255a05a409c8021109903ce023882281c73a1c5c08e751d4200f415885852b36054c38a8815242a20c48a78eab175607fc2d286cb2546096c0ca80e301e61352411c0a90f2242e443688132c1e566caaf85d92b263f1a403c4f715f10b762418bdf05b91ede23e861d22ad1e768738f2c85bb19f42f184830fda50f401082dd155e449c337846f2a691d3eaf28f2c8e77055c97947238e461d3c671879d0f6e369cbae88151026453c39d47efa77a213239dcdfb008e42e439d80a905765dbc3eb8e228e77385cb2f873b1c451ede9f98e210aee5d7440987e10fbd1e763a790e71c491d3e391874f1ad63534018829d0f6d1d3e391879d0fde1d3c86647ef80563c8c2c1981926611f8ebe78f228f3b3ff40aa879d25691f7e16987e48faf4c7c42647d58b264a6a3e9c1552e8a41fa3dbd7cf1af51e763bf88152fcd1e5eb848fcc8f2718348c647239b7e1e4c68a872330324ad43bf88152c1241f40158493230a21ea3c9c79330551c8e33f87228f27606495a877f102a1fccbf5474f8efe2054c12473b8cfe1cd603a8e268e674f4c8a894028e6310ac39291b68d8b288c4ce8095122901de02997750e9e01da345d665058a218c3e9923286f3054c2bd83788cf30a5c14c8e2c8cb34e4c01c97c102c10de60ba927b2e0501fe049803b00fe04543ce418589024f9208ac5f30bf2465423291f681270de499b8185012640dc7048059022a500465389af1fde4f5c9f14185ae1606122edc4f902965324a534185812636ec0c2809306f24c3c78a94011dea616c0198aef0afa3c3a13cd7cf1e2906160498f0a82f7500481d413d852e0a6c78f4093a712024c09e807f034204542ca87d5156d024e09e927929360614049817b1bf6369c71283792b6e38846118e2682f7526c0c28093027a01fc93c837903424f5cadb9279022a16543ea937704e20234a028f2d0f0a1df499887d110da5c640bd8eab048b15f4758417ba172434c162800f0602105483d8c9702f5024e0c2949b027a01fc1228279012649e46cd4093834256dc93c81150b2a1f541388dc9058a372c32c85db0125196678e9719083a374a2edc2c5235e3712206c159076252ac9ae424586f204f40c2949b00fe56dc0288033034204542ca87d504e209142068e8d12ca617c749440da29600cc218808d15de1e143be97190fa221b420682c5060210540bd9028881b10348134245ab6e091472b95af0efe2054249857d1cb91596762825d1d950916ad7877d21721e1443687d10526165408a95b700a200cc2188515035a2bbcb8c8565058a57ec8699403060256e43458245009a0fac0bd8ccd2bd11596ad7877d1e8a10362be95271f3d061609e807f24f206148038c81190a3874753949b20d61034adb8031190e068478c8271142d103679580bd2b5d0616a4d813d030a09e493c807f1c62068493c8da91c5e0b146fe8b51280209c47158f191bae0a4420a81772b7d061609e949b04f201fc08a85950faa49e40d094011e320a5ca7e87850efa1f4413896cf0cb226b40c282c51ca509c623c859502b22bac36f93a7267212ec9c342658e2a1cd4925413dae1604f403f81a10d8904f61328f27027a09941388da7293638941628e270b06582449194011c410ee6aaf84f717d2204a138c13d04ca526c1bc8059022a500465382710f2509961dc813d04ca36aca008e33293638dc1628e39070f15f45274265827a0ee41c38ec100b20454a008ca704c90e1e1bc930f06f2526c1dc83871e7e3bf420694011e750ee61dc813d06f208dc2b28d9a8ae3160c53c45659b9637242c19609058a248ca008dc487730de49878379046e04f41c38583077230ac7254387846e0e1c09e43b9a8021e4c2c197d12c123c0c1738efe870f500439942fd853602f404642798d0201fa132cebb04ba3a2a0fac4151b6504f613280cf006e4cd4792807f1e721a0413280cf006e068408a961325b64e64b1885f900aa04f48418c9f202652b42d8838712563c6209ecf351e7201fc13286812c263c6417e807f0342033c96d85f32732015413c811525e2584c01b8623027a05040fa84870b261f54a5694f90e7507d61dc8efa827b0454067803724ee07d423284670b2604f477d971f077316c4398413d8136188c8f0813d0aca464a17ec2910532405a132cf251e720ee40918dc10066032408a92db2c62090c13282792fc2032478c8951082a0a5c04887850fa20bf415d97292b0a06240c18b7287730ee46e0441d90864e021dcc379261e61247298f3906f208dca008f1929fa1e143e88a8f058a06121bcc07f29361a0205ec7850bb61df203fc0bd265e01fa138d7d11df104ae14b812a817b01fc1dc94010179061620a8b8706020a5c6fe407f80fe49641388379030a01fc33c8e111fee00c41dc9045209a160c20e437980fe49641dc857100fe061433c938922620194a0085ef29361e5c6d783791c751e5e61598010f6e407a2f7c5830afa42522b8cf35030b0614138c07f04e21734819967a86a751dc8a0418580fe19e403f925900fe0ee41a98185007650043ce8a732fb63834707870d0926205441885270956458caec84650bde46521a9cf0b030b06141dc807f22620d4c2b88da12802526c049457186a601fc92c9131022a06141dc843700ca0a54b6a94010486) (q (ReplayFast.packedGroup 6 0x22bc96c976291635eb469d90fb1a5122be3f19419116222ba380c7011a2522c623b83210a431484a9b48af915e4b6418e85150926205441888b12ea63d5c69d91751d9922c618e8bb70a5212aca9b48afaf7222b618e8493102a20c46898d1b1a1a553c68e412f82ea04bc40348a98efa229e02294ce872350dc1c848a19a0a302467b4887892620543bf8bd91a1521c60b88cda8fc7335cc1b8613a65a347220fd0fd19dd0f1624091f286671874aa24131aa4e05dc3be882f0c26022c1998001078a129a097d60d015501c6071812f00e247bc071812f00e2145420f860d05964fcc05887e325520b0c09884931ef23df4015918482632054409877f02611f8e2ec88952276033415d960f10da206cb04955f1fc904c60b48515256a4ae4a458ecd242a04c220fc51525524fcc97684c3058618040b487e310e2107c24948778b924a4c52f920b07622b32438c81510261dfc3f092b50f3a38ea3f1c48506724becb3945d3a762171426c860880e3174c96c8071007e11dc28a976280e30c842e98071007e11dc9ed81412a6e1484255936d1cad01c62e983210fc64b64a9b84ab2156169423b92550c1a00fc28a93db02824db40b085211e3a21c438a959b00e218ca438cf1d1f560a7cb848fe4906f12049f28bdf25d11f8e96c95370956506423b8047007e145415393db028205843f193e90a423d0a3f1d5370956506401f8477182a4ba4b9183b122ae0a247f082bb0aee13dc05493e70a51174e19085d3106e00ac3f18871230a476c73948718ba60c8441b87e30a2a21dc95a877f102a58249968ec88fc70c842e98837005621c48c291db25423e8c15087e290e3011c19085d3106e00ac28a82c3256a4e843be877f102a42e48fd82bb02d2196c4388481044221342678bdf0036008cb9190ad051a119cc094871a65a21c40728f4290e3557c7f048379b3620dc023865b10e2379c4fa959b2db2374c40988631e3921c6950887109022134ac98bdf0036008c2ec9723110e4b04acd828f10360a1c43696f0910f378cb0b972490e33de424988151026453c85c965f014e378c0ba8e00906f011c32d932d10e1174e19085d3106e00ac8c281711e3a4a842bb899115dd20de0b888871e3a557c40a914f1e4632c41478836910f4a846dc965f10c2206c329c5710925174e443889686230aa430e80410ba6441c1888652912f4cb46e348878642221a188c3112545221e0b8802b265a3c7c0aa8235266215dc85148858db2564a440c2a11dc121ee2ba921090e337c487d959b2db237744098e3b10c742e49db8220906f206c4368815229e20c43068ba72b8a4a3c25585a50576175219dd55f1d8d06460a58edc82e3120442684cf0b262f7c0318837032205c4528412f81c604bc43d833b10c5215e4388e4486774aa419d8ef100560544ba293f30006429219dc33b23de215a19dcef128b21e0c8708585090a307c19093f311020cec8504881afba516219dc67f06764bfa43dc89d025d21c6386921490df15dc3be88678fc21f92431d1ef1b91211e1699113004602e23cec5772c2104be071812f0f3a3724950884690bb15dc27b9488908f211c7a6858318123c0a42bd32d1c81211e9968f4890873c8c0d78f1c906f12042c9884d099e4a6c00d882da2ce5ad2411ce3f2a1e37823bbc2a30eed1e76190872389062f7c33e85e32e7a449ca1e412fa5b204bc190879d13ea1c8c778479d9cb60c84391c483007e19f42f18bdf287a2994893412f864204bc3918edf046e3b72391c03f05ba147c7a4444d9cfa08dc73f412f825e439c76f4225ae461204856412f8642113423b8585044a011c3918153025e4a847819537053e12ac80d93e90c16455c7a24723825e3c82112ce5b025f11dc153862311be0894097929c8a4314342408bdf27d5113677882ddabca0b72071cd150f3a1c8c07191ef0899146633f8b7c889b034c22685190a42208c0a0814d271e3c7a411c0d3089a148427c95571e3e43f483e4521aaae3e0a28cc44d0a323b540a68f168a331134baa8519054e034c2908ed510463c5a290cef71eba13e487e90108a33011c042860d01a6145401e82b121e211a40ff92a726120aec34e8691015209841c2878b217216948a788130c66124c28c8521114d208e14f965f1142578a226c157271e3cac306815701a60a9ca40809b08ca119c234801d0036007c09c828702d20aec7288047014e1e44436957481c71c8c8f780e28177121402f84d3099e02ea21ac2b508fa058405040e39dce0c84391879d01c6145421a8f51089a43ec7c182b508fa19fc30e96250caa008c383884d1f0260f45af444d8a2a3d44baa4435886a27d476a44358b0a124c40a88311cca10d475840e3a3de038c2268fc90cfe11f430e915700ea3f323f7c50d14ed1136728804701c6566c40990b901520aec28a8f2b0cfe11323cbc47d2839038e8f780e2825b566caaf93f31f8d038e32d80e301e6011c096959b2db22054409914f2172597c9568f1d09ab05a4110c4810fdd04b67de829f0f2d03ce73a976d1d41038e07180f30576135415388231f4a301401e81ff04d647ac09695f11d9e088423685cb11021a9c8d285eb23f1208e15d85852b362054418914f175a3c5c5d585a51df204b6153803d03fe47a4365812d004e018412d919089ab03cc15d80472cea) (ReplayFast.packedGroup 6 0x46cc577889f30751c2669c8dc28db712045ef8473090227349f284452a0e00749d292928aa356dc6d7409d80e20c8404e83210aa21b6caa3926f0616396c2d2937b16f50c2e937870906161c4c8138fe30c721dfc40a97fc8e2744fc00d83110972479400f926f2a8e1c4c8d9877d217247ec18382bb17aa172434b430b8e1249bc38991b30efa42e48fd82bb06151c4e15082a320091c26aa385a50c1a50d415082a324de3bda36dc3210aa2366c6e286518ca2372402395470b4a49bcb6c8de32c2e185c8d446519b92551c23984b9227e006c2ca929f062216943068acb0a821c1c319885910c242e440d9273104518be80e96d91f511546317802b0aa23a8c75f92350546315a2a8c62f00561544413899b15dd1546023802b010606b44cd91b315de1e143be971910c221b485c91fb014e2e6430682c728ce59349e68cbf2132330438987090a4a154432846a985420a8c7ff46518cc253642cc955b08664b32317ce191c6e38cc71c857d092620548a79467053e4a846ff43118db61942185d13f2a8e172425c91e5003e11cc2ca911f25262b2cbe48540861317144298bdf26050c1ea1b92ac813b027444b802b265a3c7c1858473062215d495084b9227e551c88f801f23ca4a4c2e48acb24160d5c2a092870df60a34184830686234cc40a48edc861700ac75e909510023e5402381772741027604e80d7112e18bc2ba83111e3e190c95084b9227e1b7caa3911f003e4a4c2e48c990c4e0ec434b828b060f0c2c1838a3a8c87138c84a43118aea11d418882a90c965c64347829d121a12e4aa386432e411a3ebb98faf0afa3eaa325ca7b17cd18be0159331265a1dba30bd78d1bde15f46fa45c18abe38ca04ec09d265a4a7c2f7909c813b4cb494f8e3500565524998407180e202746884527864205c2290c0410b82111a221d29308850f163968f148503188c455409d813a01c4784409d80e2027444e8485183e145419080b125da4fcc1408a67078a148423b803f215654dc97485ed0bd6135c37b86e5077628da290c32105020f1405885d901be1484a4743c5a5da133405885e1090a307ca0c93b101ca037c25e935f227a02ea140d3f30162176400b8281078a148615d8f152c12206c436862f1e21144670983271c1d0f1605885e725da121402f83210f1a523c89d956303a2063456e86e909e612ac354936d1e1d0a0697684cd09a602c42f0848500be307c28a832108ea4ec407284bd2632531426b84db26be1bdc24f85110e063c543e7858310f2185c2f990f50d1e277c783816500ce258a0fbc153029a3b32072c4750c364da4c07409d80e20274726848301ca00fc23b8515064207dc06e89bd2a6e2f7c26b84d92bca29949748a67253a1bdc37f893f1e2907de023848301ca00fc23b8321137a178c5ef84c302e2299494e84f503ee3c3a13cd5692a1d07de2bb83c4813b01c407281f701ba43cc147809d1d3e39c42c2827905063a7204ec07101ca07dc06e8477007e0274140851502c10a0613c80e508ee00fc06e809d028243cc1908521008e0a3c28a8a67215654dc2d284ab1e2246a47dd93e920a509e607280dd2bbd07de03880e506420a040fb82791cc205c474e84771d3615dc92a90ab1d06169462d8f0684f33a7474f864b051e09e474d857705074bac8d4428180e2039419081f7050242aca9b85a5095605c41418f73122a414a141cf0f0aee0a0c2ad8f7085075484a87428180e207dc02380e5007e11dc190864b02ae0a3c13c90ab0b4a0a04828905318ca4f34b4f885917ca21da140d537095642ac2e485a5051e0c84141905518d6297c0ab8047007e11dc19082811e0e1c54293882f25d242e49738696850715dc8d48f1084f3055c23b9157050649f20fbd41901cb07dc07282790056218c01591db008e120c1908bf9137a178cb9e84c3115657947db48ab8aee13dc1e2c8c52e7109e66d18de5008e5b64af28e0e81cb07dc07288ed1b7600acc1f877f102a09e445583c52b3639c21e2c02b307e1dfc40a878510da14547ec8047274205a48ed8fb91f7618342498575256d09e628f93f71e1d03960fb827900560f14431802b01ca22ac771815109aa573a45cc169274122ae8ed8fb681cb00ac2bb80e51f7260c457743c584f200ac0fb83c510c7476c73843c584f2218c1e28f0e90c707dc0728ee284f307dc6d18de5008e161424996d91026218c70741f784f207dc455832102e200ac47d48ab917207de2bb8917005622ac0fb8e60915722ac48bcda31ba22456a21950e91f73dbc0a597c491db15dc6dd802b2662052c76848ab8056011cabd8ed084f322ac47688b90056579411b9051306209e2476c8ed09ee15dc24186230fda26f42f18045098623ec4628e4c91f71df4c1492b491db368caaf8813008e13dc2bb84830c4626f42f188cf8986231685c87e1015222ee2ab88b78576470a455c0d9116e0c840b888ab11724144b9f9052915715dc27b88ab005660a499848ab9b46384c70880852dea1a0445548b9864205c470748b788ea18748ab8f0f0aee13dc9a893b109563c1c6dd8155229654e2459d46119dd22be0c18846825f42e409747e39d9a0b2c69840e399d60b2c66d407181c601c43f1435393a6255c4e38353139d1f8e19087e30e46347a307cced1b2a3644151860e8fc71f8c01f84770a2a))) (q (ReplayFast.packedGroup 6 0x600c497c459255237c42c2916b10261f8402f884d0fbe38ea04ece350cfe017c21b884d013908b6038845902fa08b46e4492ba52238f2351c047010a00bc22c8431092258842259529102a204c1278247041242e400c92ad015203a4a5e422d80e211640be806b00e211646e1822d01ae1a8c4958dae8d4701c40358dc3045a035c22c892300e201ac6e1822d01ae1164351892b8cfe24e2351c4591be25beca2084d51bb90ace159826b109a171c90f422d886e1a8c11689259b5e1f6633f83131b6508b60d68047010a00bc22c843109225884918844b2a521dac40a8813095e12b41c790b9045a4ab4054801907e203ac16381070f321f6407087ad16b51a8e6cd868d805e1164918952909560404a0a409d862638e2035c09d00e21a3403590bd2c5638dc02f84590862213471e857725222054a1694c71bbe22d4b6585968d1b01c485e8dc900e242f404e84590c1a124440988170ef21a3422c802f2c4216941528c530d45248e7bc974e8d4710c44268dc509ee175c6cd468d8c1a1164248881b10da32fc40990b9102a453c01796210b4e16b4918843116a636ac0428047089654a438292ad0152097c1c7863707e203ac16386ef0d190276038809d217a00bc22c86a31c6e38142d8962d14851a8e2189637059637fc6f196872d96373a04ec071217a116404e8b6316ce36c43518e04813b00bc22c84312c6e18342488dff1b422cd459c9621246220540428705229e118c28d863680e302740388d10847f02bc87c41898b2a057444a818900be12142b1948f08f602c42f385e1047e045c44986e9172213ca48bc1412ef6072248ac21f1e2923ee0ff82ad245a45bc29583ad26950c2eadb903a80e302740388f088613087c372407180e20c2418542d785ae5262450c48508e6111c22285c9096e0fd2185c30b27aa01c21facbdf15960fd2185c07113e201c404e830b1b4649bc74f8e831142577474e48a18542596c5bd430b914201c404e830b2bba3c42185c8fb06420c2a47dc3210ca2383a450c07106421b6a391c4830fda26f4b9e85e30b9a4944934806109ae136426d93190c0a08acac5922280e302740388f0c8b973db47ec8fb502d6573a141d6d900022bba04ec283013a3452141c09d00e20c842e5803f227e1c8c23b925525b20a0ca0c8d88850735446c58d3f0eea35b414f82828b970c8439185ca8c2733d4681857f1141172e04e8613064202740388d190b96335c36d926f1a36343c686857f1811172e19085cb19ad23b669c8d90913f42fc78e45cba4de1b6c2e58d911aae00c415097d51b31172e94f8473227e12e4aa38595003e479488f85a50b92482c56588330a82062c147928681c733540718cec813b02748f7809d00e20c842e548978cfe01d22e5c5cb1e4e39449428047112e227cbc28ee6913f056c28386df08f61204267858f22ae528c8d593f927e9225e94286af15924ab485c88130926124402395d12db250bc32448858c1a1e4485c886d1026198433184930e560aec2ba90ef050d172e01f913f1caa4b64023803f08ee172cb6c913f177a089479d45cb807e44fc77540f9853e46a204ed0e700e20c8404e85cb01f121de2bf907a90c71214300833925f645ba2e9c479090a21f4400940b033e1cfa2e5c5d32552172c7e5802b27e641e42bf9331029e41722e5c5cb10c621a660f848501ff19fc07f48638ba64aa49f988631f9241dc10f907c90c700ac30682cb1f7a0a8c8c7870f1f99172e83992a91f8a0b2c838867f27e6172a2e9ce1f1c4a218c6f482cb0ba5218e71280cd169a51242ca8e21252e375427f948f01624bb415d8e270bb2130c396857d10d1208e2c791ab26e520062c79590881b3a840a797f681f30c84038809d1e5a3c9c07c867f2b6e0c4c79740f981f2200479541818a0e05640c0840c9003200478b440d83fe0a9436581590b2a57c436f93f5050e103416786a7069e0dfa400c60d00560a8c8c787358e1e3cba389c88517991c2615d95848b970c4c83a44e9909a164c267959300c6487c2f685cb16ee13a207cce1f1b4e389407c87090ba7174c71147099bd2011c30696d91c42163c267887d2b2654ac0b485d90e56029c37dd3e10cc103e66d380f9169a19fc5e687348ba719fcadb873481f3388c2ca8b4d179a38842e98dfb0e12056436f86fb008e2d3405482bb01f1174e7108e251c2e5a0c430881b0ba51c266ea950f0df742e440985d3afae124a07cd5f127ea4a9a04ec09d00e203e4184c321090a307c565949925da0b5eaa384cd0b92482a07cc32101f2307c242805f25da1c2437d85d309a60c2418d82d68e134aa49f9909b1fb6425410f909c8df709d42e9c67f0ba503e637d870927e603e4810947d0efe205495487128e131bec16593f30e1203e6020805f05a6180495481ff01f25c4a384d2a90e111dbe3c2886d16511c267d4947d0efe205441384928df738dc16592a91bd918e6aa385c9088a007400f93a519421bec5ea409d813a01c431c87091a724cb475e470980e2027469c86390e12149c3b7477b91f212423b7d32d1fb6607cae7816902d608847ca46398e1218e469c8ebf0c1a00ac4cd8ea3246a463a31ccd39254218e2354d2a30ef64a9a31cc70906421aa481086390efe20542938713aff63f72354c48102e2035c267860d008e00ac35482c302ce) (q (ReplayFast.packedGroup 6 0x373a093d3f301ed040e85e973481ef01ac03880f70322040c093820908f6091caac868884f310dc44b8e5c848f10dc33f80751d8d08ce883831720850826a2984370cfe01d4740412780e201ac07b8191020608240938e572d321a22093c2091cb2395c0938e4a84130a9c22c8431046639f473d8209007a56cc766808709fe097cba34209846639f422c8e6f21be1fec40b95ed2a29040e0c880f700d601c422c804702060824b7084370cfe01d47a34209a8a60822081c19100e2091c02384592dc20c847a1817302063d12123c0f7054e01c403580f704663bbc0b990e71de108ce23d815d2901064603580f7250a1aba07bc07108b205f407b41818afe57b207bc0f700d601c419081911b5a060406b8d9f0d12169411993631b5d08ce6d68d9f0d12116401795d5102a1fe421d86b5103621b44098b23163e10c42d388a51b6624e433e8db10c1a097c30a872d251e13ec4208661046621442ee4181886e24941238dad0c1a2c9422c84312c6e12446d088130d0606046ce419181ee01c40c8804708b20b1c13c867f086e0c4c02384591c7e5b846fa42c7808e11641908173058e5b840818df2858f040c71e42799c765b846f8419181ee01c40c88437049f19fc1898dca832303dc0358071032201ac0388459064216540818b631c7a2d9c722857d077a24dc55687051481064622c865b02e638ec2ca8e430e5a15f45168ab3288a3774992946c81ef01c422c817d01ee01ac2a880f700d601c419095b70321069623c84810a02208c8ab81a683232d840d240f780e242f407b8191048f439c6d840f780e2064485e806b064203dc3f9822d96d20696400858f10fa2134267840902d24eb43c486e9250503de0238085217a00bc22c8431034a16c486f885f01ee1fdc123824f21720cf495680a901d60fc416687c90f2a439c5b341a5a1ce38120c8c071217a1164b1b8491102e1de40b98da1077a16940178459054a314c42641738c1a1164248881b10da32fc40990b92c6e011c22595290ed6521c95680eb071e0b2416390c2813b425c11b909480d701ac8f7809c824f16c4344409da1ce0272081c5e3090619f40938bdf23f21b9c523943c813b027403580710642040c0c8802f08b205cc11682b508fa00bc22c938f0282055c72b85772c5a16940d28e46845b08b433f880c845b4a448b58e7a82e700bc22c81731cae09acae3962c834b10c4a8a822d102906460d28279032108b641884f925ba50b20c8c67f005e11641168a2f032105ce22c817284f3034cb4e81a588b200bc24883bd102e16940b98779109a0ac462941739c9658dc72c4103813a01ac038817302060694778804708b25b847a241a580e200bc22c81a50cfe0824116c80d22d5082621b867f00ea3bca0d2c0e9008e1164bcd80e91822304c7f087730c5608b20c8c4810411040e038806b013a05cc0c881a5007a09e487c85c7020509e622c82791ddd0696038806b013a05cc0c88459034a26cc0178459064210f42d28f01173a0ad433f8853041106960c88459136600bc22c843d0b4a5ddc22c81a504f35beca2084d51db906966098c110d45064647b819101d211640d287fb102e45aca3a8fea834b09ac0178459283d06460748f0282e71164346817304f206945e5830f271e055c0c8430f99a242843b9902a834b069413cc4591eaa4c047a182791db9069606981a52d3a08b6042802f08b210c4622902518922b420d2c0d32d3a3d0c5e18bc70ee505ce06980e9179605cc22c930103233d1413c8ede82e723dc074802f08b2409c62681732c5903a6042802f08b210c4306849104be48c41de876b102a206c28d914f10da593465f8704813b0274035807101d23afc75d81a51d7a3aec22c81911cf257ac34441a588b23afc0c88e790d121694b1b86951d15064606981912d3a3af20c8c4312c6e18342488e8b10264c043418e6881d301c422c809d008e01ac0c881a5045a03a43cb8fa92dc24072116cfdb2dc242520d2c04708b218acb1b862e83230644069802f08b218a447b81a5056226cc484843d0c6256020d2c459187630dc1de81738e0a0a9c484409d80e2027403541038c3a0c3a04ec09d020605cc13582b1005e11640d2417382e63a2c75e867f056a00bc22c8491077a205c3bc884d008a4d6c522420988fa502c86c91a114ed05ce2a6802f08b203a480f8fa90cfe133c91883bd2a522aa435a84c481d3011c042802f08b210c49188491077a112ca9488130b4a093c123820921721d8c24d80e92eee32dc0b98fda8207040c13586c0834b213467f921e82071164bd0809d0a9a116402388f71f52408461d8c37290e0ef4a9484cf05920b1c382810502060d841538a3e813b02740c8c0d32d3a3cf204ec0d30c521164392893b0d1a4992035d0e7045a01ac0388321013a06943218190908f133c2b947df831e211a321c67f08b210dca2d98030fbe09d61898ef28323069422c945b1dde1164b658491102a1dfc0c894a4834b190cc01892f0cfe121460f860106720aa45d0840114a21ba4976836904ea18242669855034924be22c87df8cfe180419c82a903321c649bf91388c874aa49f98fdb0c86545440a877f303e529204ec22d00d601c404e892f127e1f7a4a2c3131c891f7e33f843727e63de4189951510261f843ef8e3e927f08b4038806b013a) (ReplayFast.packedGroup 6 0x333c14f9378847705f467584312d0d06ce54a8bef036608d61598cd8836730bc11a8d968263034caab40cd81d2442c074806b00e210dc066814b00e201ac07480cd086e10ec038806b019a107c12940cda5c601c403580e9019a10dc11d814b086e10ecc0181311e3a34a4c328cfa826306cc8889803086e2edc87e86491a1204c469a423b864201ac07480cd05be2b8c426867f0042006c011806105524d1c5c782d104750b7e035911101d203340b2867f11a906ce0d988af061e600c16f430f861e339c6708cd9029a13e4ac18cee861f1f7c0be40cd81d201ac0388437019a052c066807100d603a421b830f087719fc1898d8c861f0c3c20fc0e902aa0e3e33f8842861f01c40358253afd25292066d2e30199052e33f831319dd03360358d0b00d603a4066825302960c3c6738ce119aa33a485f882f11650c3e035814b00e203a4066825305be52943be83f1294a1dfc40a96090efa0e3c44f830e87e3361c85f8d00871f10dc18781310c910c3e0668d0885bf08bc0a5817d19ce3354a748ce884a701ac685806b02ca052c1298ce719c20ace27c841e84a701c4074806b294a1dfc40a825305660b266ac96091aa1094e03894a50efe2054035884d0046094c6b696091e45094e074829d05524d1c18b8998845f05f466c41b382fa335a0a5d71d029605346704173808a233a07bc151036503a6688806b81d214540358071005e116421b80f7061e05cc16f83bd2462124435a85b1102642e4c1180470ed6112ca9492ad290e08bc1c782530f7a1efcb9d88210d0e12c20b9c07100d603dc1878f15024603a422c82c902ba10ec1de84910b62204c85c843f008e05cc1f8443f88f65ed221dc15d08f600bc22c84372e5a41442be848f288a20540bb87f91ee2443421d42c980e201ac07b830f01d21164164865b087e0ef424885b1102642e422b804707e3112ca9492ad290e08bc1c783f10f89115e0918da330622dba21fc4371e2a1164708972d18d2319c828857d091e53fc28742c9805e11641648ad9306210dc22c8491102642e41478817077a1694b9690512a1e4ab422593111ee205a41218afb1fed0c3e074830f0d5e01c403580f7061e5794091845905920ef45b7843f0ef6393221fc12317ea2fdc3828e70861f579407485910a0201ac03880f7005e1164918849109562054b62877f059252940a085452536442440042df9f72184482842c98246384c70881731b4503de074806b00e200bc22c843708f203dc16f8f1500ea48c4255830f059203bc3228d68859303a416f82c900d601c407b830f01ba11640d1892711ce39c4a1b8fb6861f116401784371e2a01d491884ab077a169423c815d2a860c3c3229505014610468b9801f250e10fca32430f82ba0abc5f542df80d601c41648dbb08b2124440b8779102642e4017805115b2616c5d194af1c990b2603582371e2601ac07b807108b23c5424883271e1d06ce1f18f1481ef56dc074c1b300d601c407b812301d23ed48268e99082205cc164904a81d3048c0748a672a2a204c85c8f0f1c9a4d3c77140e98246393478880e92bca3c4a07bc06b1e1a06cc07b806b00e20c3c22b80dd21f20b7c7264457846e3c3c78989151dc50c3e07b84810fde03dc0d9806b27e60b3606e847d0902502c23e82af0c3a32b20d9c06b1e1a03dc03580710366048c78883bd0b6239343158ef4836706cc07b806b00e2091c72682cd1da2055c9c982df9e1e2e8c5cf87731de90b363d68f0e848f031424296b3112906ce03880f72a761a340358e4c81ef01ac038845901ee037c0d98a67048e38347078de509ee19ecaea82371026384c3f0812f2b32368a123c06b01ee06cc03882471f6a412c20882df0245091e22c945b1dc506ce03580f700e206cc7068de5048e048c7088da301d25794709424780d601c422c823727e6368cb7d944109aa37420d9c437048e06cc11b812308fe3a6486785ca83673ed4017845927e63a6402388f90b96123c11081b31171091e22c824728b62fd2123c459048e4fcca2d951517ee39c44098817008e467ca92424788b200bc2c28bf727e639c4a3894a50a4648c207bc06b1b7601ac78a80f714e601c40178459059a317c630850f2a2a20543fc843d048e0b7e78a8a732096545440b8779102642e42878c6118be116411b904f064e3a6498894ae859b01c40358f15005e08d4783424782461c1474c40f780d636ec035807101ee091c164d5e5209d091e6308c5f035a1164248881b102621b485c8b831d3254a4a6d844a81ef01ac07b8f1482071a0449e40f78b0601c40359515102a1dfc63992e31da101ae07b91ef01ee01ac19088690205064633f8312824f15f4bf8410380e203dc09381030322091c22c8f432ba65752163c8130c2a4314ab242479c76439c720821f1c85064616590bd00be11640c895d50afe204c3f0824705be19f493f85e32276130cbca866e848f0b2c85e8dc883231fb471e410382061164954889d1fce3f8424883271fd1040e08190bd08b20644b658def113a37cc2488209864e37d20c8c05f0862064421884910c1a204c6e680cd291e0aec5e2963c8323091c6f9962b1bbe38f4341891f2681040e85e802f08b20644b6581032c41064602f81910412091e16f91a30cfa115a104d2a91be5064621884910c1a58dc4098e010d06)))) (q (q (ReplayFast.packedGroup 6 0x114ac980a70bb21bea16fd24727410ace66a8d071a0a053cb7482a3031633dc2d2884d054a5632131c14f19ad08ee23c91570c32120440086df1f221b5c3b2414b890210c466d8d451a7600cc63b8cf52b6e350c30682a3011a163c26788a91099052603580e9013605241318d130296342a11ad42f2406326a0a5d1ef1a1a05140a58cf0845f051411d414b9a366174690414981d2439c04d8235019a03a403580710862052c13182df045e0acc0a48d2885bf336466d8ced19d233ac04384ff0afe5bd2159c431045e2efca52877f102a0accb1d8d2e84c7026c0d380cc829756dc131814b1a75098e15481a301ae098c66c8cdb19d233540a284ff02da15fc19787ab11d223740e2853d079e23ba131cbbf294a1df43c190b90f5e098c1598d2f19e650dc2bf81f78cfe07da159d6f707a6364a131ccf51d9a42fc6a0423581d2439c066809b01d201ac03893f3014a10c443180e3045e0b7c6998d912a3215fc3be87e12c824bb2117c0831a8a34ec7668d431a82183427f936b29bd052e6948ce102935bdc78e40cd80d6346407490e7013601ac0a588ad00d603a404d80cd029234348f78cf10b0a124c110884d102605a402292f8829701ac074809b019a052468691ef08fa18748ab86292f6e346c1178cf08293026c03580710292339c69f8d6d07a636320a4c0cd013603a403580710642052469d8ce107060f8c7914149a1ce05240a58cd702a608d20c9c84d099e229a0a5ccdb1a8a1e4c6a141498292064c0a582632c5233b2131c14b2c5233a466a822f825e25f20fbc0ab038a0aec20583308327052c0a9861d0552052406b884d044219fc011828b025223520a5ccdb02aa52943bf88152d2d0526873814902960b4c05280e32982180443781991b220b2c6c7414b85a6444c011967f040a0ce41d683b105522e8460f860120be064c33f8263065a545c1cf85972b1e18220a4c2d319b634ec0aa860103320522066c06b013603a403880cd0566052c8f790e7045e07dca88835f063a2edc1b8871525890dc669d8d292df65eb2159c14b054e47bc0fb84310c3a0acc23e831d176e0dc41c88cf3010a14645af439188fa0c741b88bb70cfe021c8e24371976e33d47668d410cfe42fc32a882f2d290d7e69f8d2d1b0e0fc440995d4829707dc0b1814b065f035c0d188c707223504697816b1a05052e0a582d3113a02940fb80e3065e34fc16f8d8a865f0294071814905be183c6b842df8fc60b2cb7b8d8e82970ce430092ed08024d520a4ccdb1a8221bca5240cd80d6026c0748071029203340a582df23de08ba16fc2a705bd08be0fb82b3065e08bc6998d0721f63512117cc41045e183440a88b11062453c38a843b0a5d0cbe78f8d311a86341411d8d96861f2214053414ba3de052ca8842df890e0cbc46f414b83ee0acc620814b0e1a51d445888151036204c40e8831101e42e43d8852f22ea3b34679841702de0b460e486ad0ec107de0fb8d6d1a7e051469641f783ee5d4c69d40cd81d20524153809b08fa10d406682c9a68e0c5cb1242b39ada34fc6968d011b1a08ee20b83e48297351c68496fb1a69052604d80e900d601c438c814b0292439c11a8ce719c233646758ced19de1c441874235a94a1dfc40a822f1a7e0f8c6c6422f9882124a0a4c7190292339c11a8ce082930aa438c81630292232ca52877d0efe42e43cf8815045e0b2414e8d3b1ada34a428b8cfa845f1874154968d06bd06cea738d008297052c0d98ce719c233ac66d82d119ba08ec16587f319d906ce019886b1b123c7c6988d4309f2161416f414b829208bc0be8ce719aa5bec66d4149a2260336011884c8137026c074928500e201ac074809b02920c840668cd7029630bc68e414b886e09c433f83131639052604d80e9250a0334074806b00e205241c782b2829303a40358071029605220c8c29f23a1052e6178cd682930334074806b00e210dc0a4814b19d50526038806b01d2026c066814910ea60b46988d8f30de34120a4c07100d603a40668371032234c46c78d550292554c954877d217e34120c8c071019a03a40358437300606cc20f81911ab1107ea41877d0cfe0c4c3248d35217e34221b8c37119d633bc21b819086e305f4c018d1c819b026c074928500e203a4066809b00d60c846178ae317990b4614f90df0ffe21848f88cee819b01ac0668d1c836720cc66b40cdab6e026e0358d1303660334074806b00e20b4420f930102ae10fc6c48d51053e16c406982a725e6026c0508d8b0036007c2328469279a0a1c42c82bb08a6202c1b8443f9682055c9808d1d25e6346c68f84310c1a13dc6878cf12cbe175c42c441f9a32347438a843123de094c20f843f19e634bc042949521ce34ca21fc30f21ce347a20fc25323de33c468594e91a350b4607481b301a60b440ab81872372007496a42d180d603340388d191a3a0b4438a8253083e579468f441f9a160c3e306843109f2598c42c882f231618ca168cd210b06123440a883122ea342a129c14d1a1506ce06680e900d601c41908253056606cc97182d1061e335467480850aee13dc20f443b887218ca20fcceb08625bd416e8cec861f00cc6178d8f0aee13dc16fc75b1b2d0b46b6580e885672f5c67041b380e201ac07480cd0366094e6738c2f1b1108ee0be8ceb19b21c5411d8ced0fe6) (q (ReplayFast.packedGroup 6 0x2b4bc8806e8097002424288fb013a012411b8e1b001201ac22c8e05049a0a4411b96611c7a19c472240498096002403582f100925b7c024804b08b201ac248881b101e0ef45ba800901d20a3c2d28479046e1874adb86570e0e1c7c891835702420a441078f1d1e461cb453740e988b2124440d880f0fa20ef42d28b7508f21874adb82af0cae1c1c07481219d0a3a3474984150afa5472074c24d060a393c20a8e5c8093012c03583bd0b4a2dd404e82f101b236940748da1009236942d282f1055a48b488391b12e0a36ca074c4590922206c3e88b75049a0a440fa8304809700240258629015a0ef42d2806f890a307c23c861d055e01ba025c485001223ec2428c1f077a169400484790c5202b4025828f0c3a01be32b938518f5012e22c8491102e1de440d87d1102a1ed43d0802f00120274025966103ed012e03582f1049a594c15d948f01be04846de4009801203a4025823700d601bc04e82f102fe3c0c082d0f927265efc06e406f849a0a442258ea4809702740358b75077a1694024c28f05e208dc6cd8e4f0522392c0ff91910c3a4e72004c009183e03a40358235047e08dc78182911e4100261de85a5009208a403580e900123c6c1488efc8093002404e8dc280130ef42d282b3045201ac074845909220acc123802f246212b440b8779102a20c41de86b50b4a121421882df174a2ea477b8ee5049a5aec2d5858500de00240258049020a02c49f985d9058e3c7216fc47d051e0a44770858502a6187453b865709ea5a52159c06b05e20acc06f8459013a4fcc49142b388b2124440d886d013a2e0c6e283271b9507de70383271c0103a607481f705650b763159020856708d40358459046e12441de88170b4a1de472d844b29c6090c8c88f02846b02740bf41f780d611645ba80e9013a0bc40fb80dd1b360abc48441f788b201ac1de85a516ea03a404e81f708fa08dc11a8e570c3a0abc32b91231492397211ac48108fa502c426861d055e4b8cbd741f796ea366a0dec72d2b7903a6074809d00d608dc0de81f71c6e418c7ee841308b208dc24883bd103616943e883050602090c12682bb204244ec9c982b704462b5c51a41f7846e027407481bd03ee11641de85a50469098e20991c8846b01ac248881b0fa20bc411b81a904520aecb298301049a40142098fac83ef01ac22c82f101be386c6f988950b0a054c0b491fd0f5e4fcc40c892a837b03a404e824702ff08dc6e440e982fe116424893f301d106a6242948f2276037c1578a7725f65c020bfc45900d6124440d87d1077a169404e93f302fe121430e81a908fa08a41578a770cae06f40fb82bb05fe0c04126841508263eba0fbd13b02665c020dec4850d2506a617880df291e0aec1808415082637d20bfc459005e01ac04e8491102a1e843da881b0fa2205c3bc8121090a0bc4123817f0f1a0aec18084151b9505fe30e84590922206c3e8817f055a441cb4682bb060205945f7840b20cd05fe22c8491102a0ef401792310d6a10c459a8dff1672373c256974c8243017c242824d2d760c14b29800d00160aec108948f22764d141e483b5018a05a40908db4829305fc5b7409d80d608dc04e814903520bc40178459046e12445ba8ad9077a205414785a5037a1c7cc31861d220a5234b0f4149813a01ac11b848502922dbc14b85d31e3a08d40fb89ea846b0a4c14b828f08f200bc22c82370b2a12449188815095606f48be946508de5a3480241f79ed645bc2838f7a8293027403582f1005e11642488ad9052e446419395b71e3902760358237013a05240d4cb6f1cb605fe22c84910896204c1798c32829311642488b75102a1dfc72a9459244a116424888150efe4ad440d880f10da00bc91883bd15b22dd4639814925c6391a0a5c2371e050526291851d095a1ad41498051010618a4218814902961b3c366948905ea1d7c666414b81fa28a423186650cc61bcc2cc87dc82931ad4218851d2e9503f636786d10ccd02769f9806b08b208dc07e809d0292418c14b8b6e829308dc2bb859d0a1d027611b86291e3a0274ad8876902aa1e0c3bf90e1102a05fc85240fd805e11642488ad9052e03a678e80e3864e3c8a06bc199112903362be8d98814f164c0e581db0ad615b204dc32101d2026c0668149014e47bc23d815b0a0e0a9c9ed801d0036007c09c935d0d961abc5e081a901ea0df407e86df08aa178487586c70d4d029e053814901d20c8416e40a7813601ac03880a70296035c78e857f19c200cc40f933081af01c403580e901360334053814b03ee038c06b8235056633b46758ce90c1a15fc0ba963b102a204c40e914f21721ec40c880ab19ba0aec152826b0656102c13181c4856701c403580a70136052c0a794a50efe20541e98a06846b33546818033029e53c2071c0a50c02038c0b4814f294a1e0c3d782351b22326c6cc423587a60b2c6cb41f790c60aa406b82b303ee33a4677817504c608d20fbc2b3029e52943c187af0efa42e41e98d930afe05d40fb42b399aa0f4c684414b99b635040198d451a76351c2be872d14c5029e0a480cd013603a403580710296029c6b8806b19c2120406680e900e256dc78f82cb2dd2564c426887d099e33ec6a585d9004601140b482a5061d029e0a58c772b6e0acc54a8263100221f4395816905be33b4675860d109a) (ReplayFast.packedGroup 6 0x6cc0f8c13903a72134ac980450bb2434c9f085488367002404d82f1024603a40d992e319e506ce004809b05e2048c0748d01027210c4b318813036506fe32d857d0e5a1a0452d419d81d233c209cc00901d2347207ec1bf063a361a074c04300121164017806b09220bc440a81232462453c25580fd289e04e4074847b033a056c6b480a10e0e0a3cb26419d808601ac178800901fa513c091813901d211eca86804300d60bc400480fd024604e407488f70c1a1164248881316ea10c472f86af0d063a3209cc2f102462dd472c40fd88b200bc91884ab05e2048c5ba806f11ee03a40ae847b2a2613d4283843104be021c8e98e5e81d32dd407e8ea308b2124440a8b75229e03a207ec459092220548a78b752cca393a074c29928ce3b02037c2f12f01010e03780430012026c178812301d233ac66a8cdb01fa04e4a018791217221b440990a92c761cac4008ce8827305a40ba887d19d1049e162808508621244b45825f2c7a206c000804f10da588491890a90b5a169caad8499247903f603780e90012026c178812319aa33ac0218cdb19ce566c1dc881b102633a443690b90902152486985d9008a114a074c00901360bc4091806f008600cc074829b0c1a550461087850efa1f4443690b9197e03f416280bd28060c040dc8af481fb5de467a40e9801201bc68e40af88260e22037c0430cb6002422c806b05e2037cb2a40438012026c17891bd00de010c05780e9024633546758adf19c20a641f6946719dd03a628a81ad006603f407480fd02b200242ca82c5027a3c7ca7e83890efa102c85c842f03e103f6019808302b200241788123086234145728ae905361834aa08c21231e1e143be857510da53641a692e30dde16b42d38d0309f6348c2a788412502214415f85dc815f002404d82f1237a01bc0218123086202bc5708ceb19b2335438981cf19d102be28a81ad006602bc07e80e985361834aa08c21231e1e143be886d217242a42929402815f00cc00482f1024610c45738d0519e61834aa0877d0d061c4c681406f8012026c17891bd0246010c03780af19d6339c66a92e3077233a2057c06f0012026c17891bd0086048c218803301d20b1405780fd80123472074d2e31a0a34046818577184101be04d800905e2048c8de804300de0b140428431152a03a46758ce719b213e463187db0f8233a2074c2c5086202bc0048d892952221a057d54118421e143be88610fa221b485c881101fa2c24118406f99aa3414680858b19e5010e22c82f10cb65952004c043046e002468f404ba9de01ba021c04b008602bc04d82f101d2037487c8009046e1874adb82af024e51e410780ef051641049849287264a1a441ab85f7085623fc48882911ab103a62428c1f009603a402140af83ee010c025815d01360bc423e8629015a08dc30e82af2722007c145882507fe0bbc9a5837b04e24a1c97b404b801234640e9809b0086002402580af063a083c249881b103a1f443d882f101ba43e4004831d28f2209415d8d0d2b6a55bc6a9817519ed02be021809b03a6012c1788009046e1874157819d0416055c9c89173003e0a2c41283ad2b82114c22a846b098604e40b480af102642e43f094030f3a340a105c009015e20544188d1b1a26002412994611a4102be00497f88097002404d81d303ee1c0418e8493103a1ec440d87d1183e010c0258d1323fa098c0b48291112a02bc68741f7848e010a0e9c09b03a64fcc02184810fde010c17882cc83a7026c1788043046e54ec0d3c84d033b0abc04e404b80123432021c009046e012c6b882370012012c0218d4519da026c14b94fd0efe20540ce963b1b2106760218237033a18a405681a4833b08dc004804b19da010c6a2809b1b1653040a887830f5e0674c218d98833b026c1788043046e00240258ced1a8a362ca60877d0f3e42e406f8169112a341c28b81751a6608846c8404b8086002402581f719b6069c0ce8ce0834f002402181f719b6012c31480ad2c76069c674419d813620743d895b719d215fc0ce960b19aa074c66c41a78476069a0fbc09b008600240fb820b041e0a5ca7e877f102a124c114814f2c76104c09582c51a0508a60048d410afa351a107cd3b1e3a0d4467d420b8096026c178804301be1214976916f0a0e02ea0fbd5b7009507d6ae0966882ff223c6208774808708dc0048d1f0012335c025809b05e2010c06c82f12b6e16540048629015a05fc13886d50dae2c741bb894e82ff00cc41994a526621df4b8c8d1b0afa34d4a938d08808702c49768629015a10dc60f804b00be121430e916f11f6141c282859501f6010c01385e129de53b463d90eb0dce038e64c86c8813b1874011806305164e6caed404b8096002466b404b80660024c1a93311726026c04e800900961dfc40a877d2172213402290d303650276004809d1ada4fcc78e80e32abd027604d8009052e53f43bf881509264fcc5c9404bb06a5292024c47d2d610026024804b001201ac178802f08b2027406e8adb087a1694093c4790c3a0abca3c812101de4a1a090c61d2d7102760248009005e11642489231102a12ac3fc815d08f2187415793912a0a1044105404980960124004809d00d60bc422c823701b236c402381211c7a5b8472281271be5048611b8629015a08b2025c04b090a307c00480e98c52))) (q (ReplayFast.packedGroup 6 0x4d7c05680e109560024038819d029238e46ff8e33049a15f426b89de829313d424285710926205441881490a51067630e935f015a46cc3c2877f0fa22054249971902164c6425e85cf0e060d5c0b28bef051a477c1f3409b801206747128da71c42026c0b9419d801200ac0ce970d011506763bf881502e7124c00492a520ea00242bb907a8293173c5f740e18d7e11d424292ed26be1bdc24e913d0a25026e1938e26808702b4021800900e2035c04d813d23661dfc40a80ad092605c49f98e7d0b0a3af206bc00927e63ab204dd3f31b5d010e004807105e2010c9a8806b0056026c06f80e101ae021c75440e1a6a20ab438c92632662250488c409ba6a248b415692e309022f4c8578359266215d48cc404389022f7c02196730b8a4ec428596ee80870024035802b27e63aa40218087a3b639d2021c00900d64b8c021406ba7e6369a021c00900e20bc45e993f31d0e0364126959302ca23242f988d48033120c23d8623239a07fc15593670a55002602190c109060384043809b08f601ac00c8623239a041c9b385050f1642e4984914f10260a3c15584932e3234840708009003215f48f88d52813701ac07080090086041c04d80190f1642e43bf881318aa124c677857d19d1021e070804300d6021c24988132172041e24186230fda178c8608045015203d615d959e81c35794021c0190086347a043c019172501b624185e30fda05cc4de40098012006468e406b8012006404d82f1024633c200cc0430012116403582f100da011c00c944f01c203d4357844b2a521244126881321724ab40b48149060e041c0ce81b7010d06763158faa8293056c283833727fd03d60a4804701ea060430b80878906178c043844e830337ccb6c8e3c81eb1164248881321724ab40b4887c81c301ac17880090032513c22c806d0b7e1164023854d0ed6112ca9484910492094440990b901524ab416080eb06c224d200cc06b00da010c07a801901c2057422c8491102642e49568169008e02a415d95290202112c1268adb297e12ac2ca81ef2bae1514a488107218246ea083c4590922204c85c862b07a2409a070c01900d601b400480f505e246f4a9484590922204c85c92ad02d204040a4859503da0564c0b401980d601b400480f500861164248881321724ab40b4804701520b0415d844b04a2092412682432a521dac0d68149005e2b6c21e8181033a06cc2d3801907de16948f6901d187a543c2f187ed270a3d84302802102ae1b9c5354019aa521164248881321724ab40758047015220542258251049209343b58adb297e02140178431095a041c3cc973b03f60064070950f0c56310a0d9d52908b2124440990b9255a03ac02380a90ed652fc017843d0d6a041c3cc879b2e76212c34285b2833b1164248881321724ab402380a92a521dac16e80eb08b2041c3cc973b10ba332a0c0c0eb057610dc23f8181090606746ff86232442178c90e8676833b03ac22c81070f325cec42e8b5a83032d9c88a40f58d1a01b6004806b05e201b4a2780f50246116449c86810fda178c4de8045010e04e6af681810b123b1a043c02f08b212549e28937102e169426e877926b21812037c5850afe3aea036c0870376010c22c802f00d60024178812300de23dc0ce81b3027205742ca84ab28be525c94c85e30fda43045ef9159008a068401784590922588440b85a50ef2168c036926704864e8a0ddc04308b200bc035800905e201bc043819d237a16541788123086e24dc652863f0afa36ca0d9ce91194a5adc6d8419d85e2048caf284810b2a14048d58b8b179904e60178459246103a638784150c6e0c043ae860b116d021e035806f11ee00241788123005e116402180e91d7e3a2c6528491010e36aa074c009008601ac07a80e905e2120c091802f08b210c42f187ed218226f45ef91f9008a049c24a9639278a204c40b84ad095e16943bc806d04864e5430281a109ba1b9c45a8aab23fe0cf442785a32cb1049e2bb85831d8d03d6021800900d65794074c2f10246396a043c81b0fa23a8c14c8ec1082a568c180406f801201bc03540438012010c074809b05e2048c09c81b3010e513c09382c5033a11ec0df815b27fe14c4050801d051e1ca4a288169178209f439995bf01ea233469b81bb118506fe021819d08f6026c09382f10012021ca27950d039d06760fb812781360bc400481230339021e021820b08f605748e9809b02721834105822900861654aeb84ab21ee021c09382c503660bc40748009086e131c0df8d58839f083c093809b036604e407484370862131c0e78d248453021c107820b0086057423d80e923a6343a107c09b036604e4074859b0e662bc40bb8b0e8417021c0fbc09b027203a40fb8d6d16120a641f694671b1907de04d81b3027203a41dc8b0f03e344dc78e412781360b1404281b3027203a4218849104be58f440d88130da221b485c81272152500c2aa8b0e810f002404d82f1024606cc0748d030272183402181f11a0211ec0ae808719e61654aeb84ab21ee07da043c47b05e2048c04384ff282e07da0f8d55f102a33ec8a796648367010c0d986af0366082c0f8809a8417026c1788009024604e40748cf51a02323c67d41b3813607c404d81390c1a010c0d996c5095643dc0ae847b00120bc409180e903ef474c67b41b38136) (q (ReplayFast.packedGroup 6 0x3a1c80792890efa083e85c8107abca041a016c24d005a38946d384830bc6011ca2382bb2182188c8dd95e525dd00b6126802d25121e143be87810fa242e43bc95ab081607ec75795e504173aac6138eb083f700b402392ad16222bba0a4c0e3001205240fbc89d201d052602f8485014a038c0048071008618a417881f71c4a49fc26182e9227620fc3c681690c7e37540a48e2683ef00b4071800900e2010c1788b15057620fc0fac89d039f41e4613907e837f41ccaaf907881c7010c306800900e210a40df80e3005a0934ad08da7251230848c787850fa256ac3ab8eb0837f002477c800900e20294021862905e206fc0e781ef8c7e07b62e18e26839f0294004806a837f00b4021860d0cb6002403884290c520bc49448c21231e1e143e893f32b561d5c0d9c6810dc9038e6fd8e87185a30a405e9288813b4a9483a409bae7a01b2021c1bf01c6010c04d809d001201c417881cf2dba06ca0e7c00900e20bc4b6f41b3801233f4adb8d77001235340048071046e35e416282af1af615f420e8d2b1ad656cc0ad8291082a007439481692b7d027602180e301365774adb8237001201c41788cfd1aee187404e8d4d055a07fc9169107273a0ffc17783670b8e0ab430e84790cae1c7cb0e409d801201c411b8d79184635ea04dc09d2832010c04d409d81c6010c0d9809d26a20024038823719fa338c6bc8d751aee0b14aaf88f3052e35aa04ec481046e002403882f1055a48b4883809d07fe07d20d9c043001201c40718237039e06cc5c98cd718565f320d9c2370366073e004807119fa338c6bc8d751a9a0b14ad78c2b0efa15dc85c8d77248e02a2071c0e3037f010c68e40e381c6506402180e3001206fc6bb82371af2091c69e821f1af506fe00481bf2b6e35d20dfc009183e06fc11f8d4c837f0024038953b1a7a566c40e87b110361f442c28d6b0522098a071c0ad0086347404d8485183e59cc2de809b25da02c49f984852ce6187402f8c1f001217149d885e1298a136c26b85cf17262fbc0b283528137002468a404baca2124a021c043013600fc89f8043013600fc23b8445215617242dc91bf01c6012c0048071015a0bc40df81cf0906178c31187ed137a43048e68bdf29ba011436184db09b20d8cae187030bf20aeca7c828b051e4dbc72c83a70152102ca1441cf801201c425581cf22d2050472c81ed049a5e8cad090a126da426a0f6d01f26da40920e7c28f1cb23d2496895a121720934409901f2abe40920dfc0ad106d028e23d80a32db6027a07dd5b301f5041624286bc81c7012c02180ad001201c40718485183e02b41788f2b002e11dc01f90ab01624bb422285b90b9217ac2f686c327e64fac26b84db0dee004424f8827146d038e795803f1141026e04d804b8086012c004807105e20414004807101c608dca0c95b703523cb41268e512b420a44b8c882a83533a1c805900f202215f441540e3801201c4a0c80e3035106ee2bb9178835308dc0b9824d03523aa483981bf20b106a611b8e511e5a093441595a10aee0a4478e41739d0e4024805900f0aee20aa071c00900e20bc411b81a68097010c0568c1f090a29dc0258043183e08fc071413d8aee16147e340e3a832091c9f980e3027a1f4440d8172827b002403882f103520aec18190312d463f32071c237001201c4126900b201e3e94070c21f2021010e004807105e2010c05280d901c23cac02380e3027a38ec0dd8e410906178c31189f1137a38d426188aa8377011c17890d32172204caaf8e3524de289c5938e02827b038c05686db1c6a04f441595e51c8104f6056858502e237c2071c2f1027a46cc3be877f2172205496891fb057606ec0e789f101c5073e17881cf0906178c31192ef2339073e84d955f214106ee01591b30efa42e496880ad0db65794056909b23b605c47f340e181c24d440d981bb2bba08dc6e4804721a642e440986531c3221546ff41bf852256820ddd5dd26a208dc0dd81bf2042425c12e909e837f06fc6158f02837f15dc5fd41bb808e0bc4869878b0efe452c8d941b3a7ee147a0a4c4ff1121038611b80e1029238940cece212fae20aa0a4c2371e5a011c869882b0f161dfc8d982972e31038611b95b701c2387c712980510550386adb8481046e029417880e1055a48b4883809d07fe570422940e180560bc49eb91b30efa42e4968905d0fa641ca04dc0091e55010e0048071008608dc78f8f2b113a27c46d78ebd2b621dfcaf296331d85010e004807105e2010c04d80e11d5a0364071d26f0d02137a070d2ed090a307c00480ad1e56035e56582d68137026c021800901ae5e2c00480712bba3a84755829723661dfc40a82450925035e23c861d001201c405682f1183e121424b80b122de23ec2f0850529de499c9eb8c7b267a195c2f985f10776035c70b8e211bf65e3c713824d0afa105439689df11fa132450840d7a3661dfc40a84930aea43ac071409b808602b436d95b701ad010e021809b1e3e03846d78ebd1d8600ac0aa857726610386004807101c2390471a8e3b2abe0c9c72140e185e204f48d9877f102a124c2f786810021026e021800900e2026c9a880e11b360bc4c3191b30efe205424981271ca9038628f801b062217149c2801f08ea4ec49a8861d015a121405880e10f9e195c2f9828f07764bb426c861d090a) (ReplayFast.packedGroup 6 0x54dc25590ab0b4a010c2bb855a814f002403880431e8a029c14a824d2b42395a053c00900e2010c7468c3f03e24072025c05f25da012c053803d055607fc07d40a7809600f450592ed099a02c42f3848500be029c60f809f01c2031444a889b0ac645b415592d71772045c374834f0981038602580b1113a029c04f800901c204b409e9680825b176400480430926206c409886d0fc204b47e58fc503131bacb07412d8086002403882f10c5204b410f86e50bd62012096c00900e2010cbcb907281c3002404f818c809702c444e8009014e307c04f80430c52012c23d80e1018a5ecc0ae8189020a0d040d0887318d9038697684c30bb2002409684e70012124c40a881b1026453c3da87d103821f8415d913b02d215742ac86cf08c213f427d80e1033b3f2c2e18fcc81c3145400480710086038414a824d230618dc31a95a5060a1ac42d4871a81c30024070900e825b00247e3900b2fe60024038824d00860a5440d87d1060a106c83d404b8162176444e800900e2029c04f804305e218a402580c5291e0aec0e0881b09264a940d9404b801201c4021819d039e3e947e28295049a04f4096804b10260aec43341cf801201c42bf963b1036204c3e887e103820aec3f290092efa41620e0c86d0fa2002403880432c1e1bc20cec009031b01c4021906f2f323f1a053c09f002f42ac2e485b92a6e4f5423b803f0086002403882f10c52017c2428c1f002e02c450592ed298a4ba42f584db09ae1bdc9f586e5093e29ec51b409f80d600240388043013e00b4af293f31a72029c0e98b211b5605c46cf8c8f1b49029e69c800900e2010c5b28e3702e25dc46f9409f801201c4021809f014e5794ac993f30d5e1c4c2ec8c9119562dfa07dc0fb004d029e69c809fabca06349f98481001201c417880430c52133cac98bdf0bc21a0415588e3013e037405384e90bea106204fc2ab007a226c04f846923d60ffcae0418dabca4fcc0048071008606340ce818d00123cb20cec1d31d523a1c14a97091d6106369f98073801201c4178847700e60614267859302e24e2c1b682ef28d6591a039c03f08ee111c2dc848117be1114039818526310526021800900e2124c40a8831229e0d0a071d26924a24c62035c0890086002403892890f0a1f4414d802d05e2052406c818d01c601ac93785cd24aa49a4232846917be08040ce87ed0bc626f403084d90bfe18140d0824304564c6417f873930ad0676944877f102a1e0c870877d21721e1443081cf23f612f415d819d212e32eca87931903fe1a5c7cb419d8382557c78e406ba5121dfc40a87810ef21df485c87850fa20a6c015806b0fda006c89f81ef15de192c0ce81f5203a309c81141f5af9e557c81441efa5121dfc40a802b03de332419d41ef9d76309c760406ba5121dfc40a87810ef21df485c87850fa2218414d802b00d6308458a8575057607bc2399547097216942dc85c9223e18d431d895f28e507bead581cf255a06740dc8fe32abe3f720e7cebf2abe3b12071c18d001201c41788149005a010c944877f102a1e144368861053618a432d860d16f6534424986b1039e081c0f782bf0452038a0e7c00900e2010c14d8b7b0b4a4a243bf881509261e1443094d10efa42e496887d12a8e073c746955f1d15073e12695ab0eae1aaa0c6c00900e20bc40a480d900864a243be90b9053600ac016818d039e49bc92a84672bca07d4577887b255907d65c5817103e9073e2408bdf25121e043bc877d21721e143e8829b005634e442695e5099e006c0e7807303ea2bbc956857502d220b494d41f59d7e476c73f41cf82e2312c5c5819d849a56ac20581fa831b010c004807125121dfc40a878510da0a6c3068b7b092616942ba8481109a133cac9801b0bb2111c2b48660829300b40c6800900e2010c9f9814924de2274944877f102a1e0c870878510c20674aaf8f3e833b425c0e08f1c831b05249f9802d113a010c004807125121e143e8802b05e201ac58a95ab0576523c06f913b081602c402f8485113a18a41789563031a1a043a186e5144a332461385ed2a8e425a035d027184e40ba016c00900e2010c035802d1b4e073c0fa819d1c4907d67108e270afa124c1078812833b369c0ce81cfabca074c712402d80d600b4103800900e2010c944877d0efe42e440a81cf03ea07dc96881071e5907d63a792890efe20543be90b90f0a21b4430829b005618345bd94d125a2124c0f786b11cea15d415f822923b6133c33091d91d51073e021800900e24a243be90b9005601ac016822d039e041c10541cf801201c402181f50056073a116c1f525121df485c95e51d5e4ab48fd8593099e4b8c0b482bb22ce1e1c2b641f5a5121df485c92d11ca107be14d8b7b25121e1443094d10d6221b43e8960f05fe0924114406b80d600240f7889d1c4907be021800900e200ac03593f303e901ae021800900e2029431482f1029201ac0f742298b6a556a035c0090292029403541498086183432d800900e218a4178802b25120a6c610918f0f0a1dbc43682bb016220fc2ec80e38cc21d240d9402d81c60024038804305e200b406f81491e5a08a46d38de9008e5b64c3c4229a5121df43bf90b9102a579408381f79cea58ec7554149a91e07dc15d8b1505d23892016c0e3001201c4021842905e2052406c802d1bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x340c6808577029233ea035c02d00860024038807321561694035809d1b162c242f48d6c813b00b40048071008615dc58781f11b2101ce016800900e20bc402186290926206c409886d217201ac0398d871b1604d4a914073805a010c004807102923c741dc8d7080d700b46838d0301c23402034cd39002e00b40348ae1001201c40218ce700d6124c40a8831229e05c466d933f19c101ae016801700d22b842c2887080d35794039406382e2074c5734017913a02c460f8485005a010c004807105e218a49f9801719da2b8467485c30dca17ac0318ce708e62b2c5c6950708e212fc905406381621764021955f0aee206c409886d0fc20622025c50b0a4100b6025802d00c627c4025802d013e01ac034800900e20bc406c80630bc6120c3f689bd29ba2f7c022809d0b9a495493484692bc213642ff8605034208ac39180e30e72185c18a89430cee124cb2282bb102622246d9409d80c6012c01687ed008a120c5ef90c10bc6027c035800900e2010c31480a3014e035c5aa959d1bfe5cf404e40d7937a130c3f680450906178c14040a7809600b403190c109062f7c05189bd0986178c0358069001201c40218b211b563684b9e857709ee557c14a824d1036204c3e887e111760bfa051c063009600b43f680450906178c04f806b00d20024038804316b236b4700973d052a027612680f5288d01a644e80638096002403882f1013a0364035809f005a010c034926f24aa49a423280a3014e183406b8085008e4b44655882b058a55fc3c585d90aea157c2a7846308a6113c451806309b6562c17740d780861834255800900e236ac2bb84f704ca3692053c04b00d63722051c04b005a01a4937809d013e01ac00480711b5a38f47198571105501a6025809d00d600240388043014e01a414a824d2b42366a034c04b005a01a4021800900e201ac04f809d01462cdc3288da0814f012c016806900860024038806b013e02740518db116ca1942034c043001201c4035809f00960274051862900d2029c025806b001201c402183b91b3501a6021800900e201ac04f804b013a028c17880d91b62381471b8047052a0934aaf81811036204c40b87d121721de418292ad00d2102c0b4810103d6050442b40a7ab3a37fc5938daa814736b471e8b2d1c010276035804b005a027493780a3014e49a4976800900e20bc426b84d909a612ac020926f01621764242805f0086124c40a881b1062453c43681ff004e039c3c682bb2c1e5f7c71b40a3809601ac04f8dc4813b012c01680b1090a027c035800900e20bc40218629013a035c051857d0dca06842f59507171a12fc1fa40d7809600b404e8473016217842ec92ed0986307c242806b013e0024038804305e2124c40d88130fa221b43f080a310520aeca47913b0f1a037c0b481d70396156427a84ff2932150c59584b727e9028e9768c1f090a2d6406b409d809601ac04e80a3014f15f430140a3813a012c04f806b0ae238ca04ec04b0162176497684c3090a01ac004807100860bc4249881b10261f4443687e1013a028cb0782bb22761e343f281692c7e3762051ce050e8e38da04ec815229e012c035809f001201c40218e3d1c0238cc306829525c238fa025c0a70096002403882f101d200f404e85e3090643048fc80190556238c10e86e904de472c1cb8e5104c2041c27990b90aea53d204ec0e9007a012c004807105e20aac051800900e203a4025809f014e03ec02382070086040cb6c812710560ee404e4127801206fc7e58813217226ac054815705765e7a081c00900e203a4025809f014e03ec83c906f037620aa07dc03d001201c417882ab01f6028c75440fb80123abc755804300e2557c40a914f0d6503a6053804b013e002407d85e309061fb4860804501d2040c08390b91026124c2be8f2e82070024038804320160a541269447057620d2074c00900e2010c7438eab1d620a542be8493102a206c8a787d1101e03a475040fb814e012c04f800900e2010c07d8127008e5b640968173052a0934ad08fcb0b2a010c004807105e218a4340907f0afa040c509837323c626c482e4173813e012c0538009035201c2096c0fb0086002403880472db205cc14a824d2b42511c5e58c93037e0af440d8813102e1f4485c8779060a4ab403481790619049e04f804b014e03ec0048245008600240388e87052a3abc2498815229e3ac4a338ea081f7010c00480711d5641e4596900a814f4f54a9b90ab0b9216e48df8477007e012c04f800900e2010c17880a70bc6120c3f689bd2bc247e45ef804509b20d8c0d085f924021b0c53286f90dfe570c15d80fb024e06342be8ec1025a408a0c6c00900e2012c05385e309061fb402289bd08ee54dc17890ab0b92027c1b18bdf007e068453291f9240213d4af085f9237e13642dc86c30df21bfcae182bb01f6049c249881301363a2c760824d13bd049ea9b84ab008615dcaaf8149102a20c45d38f2281f7010c004807101f640740968eba81f7010c004807101f6049c2c19029025b0a5464540fb801201c40218eff052a0934a2389df1d8d029e85585a5237e012c04f800900e2010c05380fb01c204b414a824d2b423952096c00900e2010c7458c370dc103ee04f804b237e029c79f809f2a6e12ac004807100860bc4314955f102a20c45d381b281c3) (q (ReplayFast.packedGroup 6 0x21b43f08db903223c8c39680e78cc20f642ae40e18012371206bc5e7059e0902066c08d1b6d029e0048003000e388402a8de9014e3824b1d881b102621b4a4d8e2500e607b46d340a7800601546f4857f000e385c0538dfb00c700e40318404814f000c003949b1c4a5a14249407dac7620743d8881b0fa215fc00380590006104caaa824300fa04040e381751ca1028e153944a813f16c4278409b81a200dc1a2408da516001a040c29505324012038c037055656cc0fe406981a211ec8784055800e000c04980d500a9018e13480392afa0a941334057853e47c202ac007000649c4049404b8112471a021c00728023de2016d71b009500a6a008f428007001ca4d8002802f00ec13b867d219202042dc91cf00ae015408c93c90d4e299416c8739075e1c941e34003800e49640014011a51601fa001c007265e01c4003932f00c6001c9978011011200a40218009000601a406d80170dca3d0c10f8f488023001c046932f0052010c0048003000e3f846f88fb91fce138ca5b802d092600441738e7c811b001c99785850052010c004800301360234720409b8012010c0148003000e026ca5b8017061238ea04dc00900521614021806901b6023601683c08087001c997804300e300a40018f3c8087001c997804300c700a40018eee8087001c99780072d7e010c014800323b600c47804043800e4f640148003265e371a014c00700b25b2403f40038086002401486290006299c24988151062453c03480db005a1b94031904f20963a647da85970e5a05d44fd95011589018e314802d0dca54dc2558063174e414a034c2e1000d018e31490ab005a1694ae286e48007010c003805927b2000c034806300e24082031c003001201a484b8fdd00863afc0ba857f197a001c9ec8e3717960164032947d05421df43c190b90f5e05bc9d580ab04ee00348cb810100c6071c2d283e9216501a600393d9008601640348071a75e018c152809a80d301a4001800700b209dc8cb80630b4a54bc77e40698006001c9ec800900b217046ff806904ee465a034c00700c616948d4829f1c31000e003800900d25afc03880031fc63eb401882a100d75f547f54003abee0a84001902680d3001c9ec80430012016404693af00d61e4c7be800700c601a4147809b84d200ec133408d801201ac046800700b209dc8cb80630b4a22043d491a8811b000cafb82a11dfd01c600382e101a23722035c00900d6001c02c82e104ee03448cb8def00c6557c2d28815229e57146fa406b80860024acd88151026453c306800700b20b8413b80d1232e018c2d295c51b66201c71f4069800e01648d485a523ee458c03184650956465c97e845106360ca4525406380b24b7a021c0290c52001c06594b70012005c53384930dca14440219053209e000c7dd4043800e032c5338493102a18a4372914f13063c1a014c00705e200a403482f10052018c0048629215654dc01685a509561b9453d91a900860a548df901d1d160d447d4406380520bc4003806300d3036c170406380120bc431490ab2a6e1694255802d0dca29ec2cb804307563f72021cc750e1a5824147881522d220c4b53402d800e54dc8558059022a17ac8cb84db2c3100a6004862905e2005c3728a7b092620543bf80290536023c5e785c32e123cea014c0090c520bc400b86e5000e52dc0148e371bda087c7194017800e02c497680590be6005a014c00701621764a5b8f790926206c409886d0fc200a414c8e1b0c1a198c15d87e51e3900a600394b71ef20bc405892ed0c520164014970923521b942d285f32c0900a61788007296e3de424988130fc2206c3e880b125da18a402c8df31c7a1f9415d88d105fe1b9412180178bd65812004d401000f0024003802d1a29001e00389f1005a00a403180691726001c0048071002e010c14d802d02e221349718ae7161623845798045015242ec9674069805a05fa031c89d000d00a6021800900e200b400b829b092620543bf9838800f01ac0048071002e010c14d8069000e018c046913f2a8e00a43934063805a002403880630085001e034806b000e005c01680430c520024038809b2a8e34e493785a5168a184a04dc00900e2010c14d802d01fa074c67a95f71a0101a6003802d162e026c6a2817100d1026e003800900e2010c00b829b005a57dc2bf88ed1b1501ae0038575005a307c0358141013647545768aca81374fcc046c007005a2e4a035d3f3008601ac003800900e2005c14d802d03161694aa38b9280d700b400393f300d303346c84007811a0024038801700860a6c01682f11856124c0038815103611848a787d110da18d431b86b11a3e01a415d806a811b0024038801700860a6c0168493102a204c3bf90b9011a000468f90d319e101ae2428089107e346c3c684ff1a1501a6004807100860a6c17f88392c1d001e00480710086005c6108007010600b4b7a8d1e809715bc284804a802f005c034806b005a026c67389f1002e01a4035802d19d233540048071008633b43b6809d9036204c43680728137005c034806b005a00240388cd519d213dc2bb8043077233b4aaf88130c4601b2035c03f227e01aa039d0b9070101ae0168b9300e601ac2418477005a124c40991cd09ea02746c38b0d1616026a04ec493102600b40a48f1d16062c0404d4073805a) (ReplayFast.packedGroup 6 0x1f47f4406b811a01ac02580451e3e0f4c7a5408d811a0114788408d800e026c0228dc680fb0e1c003406b808a3bbc003928b008a001c03f8fb88097000c79580458006001c022808900d6012c4f3807d011a029c1788c552e621dfc40a963b2d7a5004bb496e90479029e022804b00fa001c4f38089014e5af403180da814f0114003804b13ce01aca4d80a7077e02aa053c0072936012c4f38045011a01ac05e80fd014e3b2a05ec045009601ac00380652dd25ea2053d47d0efe0f0a046c045009601f400389e700d602240468e712e6231543c2949b2d7a218473f93d31cdd02360038045009601f44f3806b011a018c737408d80fa001c02c87ed2dd239fa03ec003000e30bc049404b808a000c003804b28023ca42bf80a68097000c046806b00fa001c178807f28023f1c0ce8007017a0234178807f28020114035804b00f902f60018007011a0bc403f94011f8e0114035807d00a6121422985d917fe300c14d80651f4a00c4ad78ca50f0a21b43f6845b1f96200c306952f1a4619842d785a908661cbc3b840a7892620543bf9531013f000c78b408d80d6000c003807d01963c2203ec0031ca101be00180071f62032c73a406b808a01ac003806f014a0224178807c80df001ca4d804500d601bc62a877d21721e143e8803318420a6c04693dd0afe020481a408d800e526c022806b00de31543be878510da0bc403f940101ea01cc7784081858a500c0dc830080df01ac0228003000e46d4aa08c2100de15fca4d9401191a322405e907880df011400191b500d6550400382f100fe300c5ff80bd29363f2a035c045014a0224003806b00de01f603f80db2d7901be003806300d70114003806b00de00cca4d807d01025ba415080092752414a040c06b1de901f6003807f1f425ba47dd406f800e01ac03f804500063ec47f7947d0efe2054b1d817a80d7001c022806f293601ac03e96e928fa1dfc40a97fe80fb01ac022806f00124824a7e877f102a5dcc249406b800e0114037949b185e00cc02c8ee12dd20a84035938c80df0114004806f00fa0204a3e877f102a50bc249800310ed0206001900b0afe0a0a03ec07d00620204bea8003011a3f32040c003000e4a2c7e3407d800e000c9458fa480df011400182a11df1011600380450ce6029c003807f008a020403e80ed01f203cc4f3806f2c7620548a7809f2936396a04fc00713ce4f4c7458c8f1d0901be0048045000e029c03f808100fa03b407c80f313ce01bc0019769013e08f2079c0fb000e01fc299800301e63aa207cc0070a663922076c07d01020024053800700fe299c05580cd13ce16c4a4d83fb1d3d0276003807f0a6639c203ec0810012029c003804508f60274076807d01f2279c11e857f2c76205440e914f0ff21ec407e8b310b62502431d84ab0e0e35a4a4d8e6b2c163a9207ed49b1d2103e6001866d000d01f60048045014e020404e80ed08f6001c01b80030c1a01f421889e701f258ec40a881b1026453c3e8868327a65d9c283815b2b6659c414786370e0e151c2728e932a9652d207cc00700120114053807f01020274076807d13ce000cbb48b310b6204e48d4407d800e03e42998007006e000c03e8ea081f7000c00385331d0d03e600180070a663aaa076c009008a029c040809d000e02ac07680f92936400a07cc47b0006001c74a9787207d03b60538b310012000c926860d019a16c49e740cd80063c22055c003000e5dac4f38e82813b001c03f8003293614cc7388e751cde39ec73f843116620be42d8860d27a612ac42c86831d9a2c6caeb4081800e526c05380cd01f2019404e857f02ea5b64249800d00022054409881d229e1ed43fc90b90fc21ec405580fb01fa020478185b12c2a085c109940908c20bdcc3880ed038d03f67fc8f070b622cc410b863b07ae0f2c0e240fb814e0274066857f0926204c3f0881b10da05d400380590c1a0d441e280e6813b001ca4d80a7019a03e403f809d1f823eec7d682990b62486c7f5409d814e033407c800700fe03ec07e8fa1013a124a07ec5b107f503ee003949b0012029c066857d036503e60019561000e526c00180f90afe124c7968815229e0274b268f070e1e3c5207cc00700fe000c7d88bff1f96117c7de40cd8012029c0038f1d019a526c07a80f901f6414c647909681f7001c03f80fb0926566c5338cb30b36407207cc009014e0114066800729363c7407e80f5000e00dc2498815103a453c3d880f92b660a3c07d902723e2429207dc81b0fa220548a7860d032203ec7fa40f981f2414c3698f9a81f318340c880f881fb002405380cd000e526c07a8589036503ee162923281f33fd47b1829908260b14bb240f5800e01fc7db8c0d1f56166c7f140cd9e3a001c0018c8920765584a4d907907da519c83d40a7808a026c00340458012000c00380a713ce011403f9731019a367c6d1863f2c76526cb5e88151b6258046d040cd800e011403f80a72e625af400480a7008a001c03f9731019a03a430680f52c760d4440a8df7229e064478340f5800e01fc6f28b2f0b36378a066c00716ae383ca4d96bd0c8238f2022c04500c6001a022c0cd01c215fc00380a713ce01940228da11b4a16c407c949b3015011605380cd01c20114074c00729363722022c1750afe183424996d9102a206c4098045229e))) (q (ReplayFast.packedGroup 6 0x2a4427981210cbe269454c409d808a001c004853327de01fc01a8e48810301f4028800728020024299804527de01fc01a8ebb1cf61614249881510362074418880f0f6200d40039401008a4fbc03f85331cf63aec2c2803700ca4e440a08ec7094a610c07580ab1e3901f6003804500124fbc2998071806a3932028c08100a2001ca0080090a6600d402293ef00fe04e401b823700e20abc9c895b3028201f4bbd8493103620743e887b1122e0714080816d296a397cba88e6280fb01140038009055e08dc9f7853300e21874040805100fe10ac01a8e731d0239bc03e872d082a0a4415d8a3d0e820a22040c051000e50040048533006a01149f7807f027200dc11b8e7b1e3a3b1ca17881b103a1f443d8807127223a3448b95a50202154a028c007280200242998035008a4fbc03f8139006e016404e8e9b1e2a50bc396805102da5c1c730400981020024070821f1b950026003809f00120bc4a00808100fe37b46f782092abd027e00380450c5202b411b800905e201fc02c81a50622020424280b125da178426687652a7e1b9c25d871f0d92185c249881b0fa2027c073c2f1008a11e4003861d261e195cacb95712ef60a3c08294b50602007c384409f801202040228629015a08dc00382f100fe069430b84931bea0c9c6f74081806a366a004c00700120204065807f1bca24547074081808a00d400187d91b4501ee01a800700fe39c2035c007019601fc02282370e8a37ca02ac003000e032c03f8089008a402cb1d916f102a141c623877f0a7101360228007019600d4adb8ec6806b0114003930f0069012e06d922900f5010e46d89e8806b012c01a80430102002406b8055009a30ac04f40558096010c040800901ae01540358493103a1ec407380e902ea55bc0d8804481d30c6402240e7800e00dc06b8045046e425c0ba9391028247f483140d7808a08dc2c2857f212d020602180350096011411b80090102013404f96e7185502060048043006a012c02a806b0102124c409881d0f62035c0ba8045000e00dc0d68237055e4e440778141217e47f47bd40d7808a06b411b8f1d0da604ec7cd4081808a08dcb73406b808603a202ac043006a01361a38044808700d40258003000e010c0269401236a476cbf7806b06a24072026c04300960154026800906a20b1478e95b50fa2206c0858492809b012c0218035035a001c0048a670926206c409886d0fc201640408175078a0132040c007009600d40218009035a299c2498813217205bc40e87b11036203c40a883100ca412c783815301563c5202ac043006a012c0038055006e0204162835100b2500480e85852b36206c40e87d10f623c74209815306064f2c0e44081808600d402580071fe6566ca008813025e3fd2021c0350096035c021808100d602be78a83d31e0d020606b8043006a012c0038ef5058a0d4405794011e39010e06b803500960114001808100d6010c2bf830a8103012c00180071fde500404040d78096035c162835101ce002478e95b50fa2206ca178f4681cf012c06b8351058a00d402a80091e3a104c0228007006e00d402581ad055e4e4407781410d1e55cc7b14055800e500402a40d7806a012c00380e70012016406b80451e0e06b415780ef1ede08bc78a40e7800e0164a008e0f01af15fc0ba963b078a0142040c351201501ae61595af05261e143be87d12172020202ac04b1bee0d447004043806200d40018c4715dd00d60258045046e001c02a8035008600cc8ed806b2802425c2bf80bdb0364cc204fc14b0089010e01a8007008a4fbc11b8003280219fc4a2403580aa001c02293ef0096000c035809f006a010ca00867f0626476c7a04043809601ac003804527de06b400194010cfe0c4c0218493102638fc0978e388087010c2e040ab882e32bc38882d0813f01ac02a804b000e027c01991db280240742bf87c72661027e0358007008a4fbc0258dff2b36204c09794011c0101ae0358055013e012c0198045000e50040558aef053a0e3a055c007280215fcbc1409f80aa01ac00394010066012c0d6868f2662053c77b406b808a001c9f780032b6e093a02ac007008a4fbc025823700060154712900f0062500483c857f15de0a7482e4055809601540358031014e2bbc14e809e814f000c003857f0b12500483d406b8096000c00380592802402c2bf81752c760144396901080ab012c003804527de000c713858900b2500471081750e5a50bc028c81b102621b43f0804da162039a025c00700aa01640258045046e01ac0268051014e3eec615884d0fd1029e00394010066029c12195fb1f6e1a6478a40a7800e029404480db280200ccaf980a72bea2bba053c045051e27acaed8fb71e2a0aec03e408d8406035a028c04b00aa001c022867f0112000ca008274809b012c022806b00a2015411b800700ca3eb45f9808d1f4227ac16292250f0a1df43e890b92b720c0417f940321a60fac026804f04ad023602a804b0112011400180070cfe50041898fae80d70154035404b801201540258eed008a08dc7788ee3058a01f4779406b80063b9a025c00900aa001c02293ef000619fc1898df4808b0114003804b13ce3964003808d293601ac022800700520d447a4409b8e221cc2046c00700d60bc403f80450096279c73e949b1fce0b1402c884d1fc2) (q (ReplayFast.packedGroup 6 0xa8c04841fb88260a4417d41458ece0fe42124043835a05ac0a2804322361b120fbc175013907d628690da8007000c33c41f1800625420f7c0032d9d07b6001985283d7000c7d941d380060d720e7c0033095071e001925e838b000c5cb41c180065c7a0dfc003259106ee0018b068373000c84741b5800632a20d9c0031e3106c60018b4e835f000c71741a9800638b20d2c0031fa906760018bb0831b000c672418b800637aa0c4c0031c610606001858c82ff000c6c0417b8006405a0bcc003211105ce001909082df000c7e9414b80063cd20a4c003208904f6001845c8273000c823413580063172097c0031c5104b60019082824f000c64e41198006421a08ac003210104360018e2a8217000c846410780063f42082c0031afd040e001906881fb000c83640fb80063c9207cc003190503de0018bb281eb000c79940f380063cda078c0031e6103be0018d1681db000c6e040eb80063ce2074c0031769039e0018ee881c3000c5d740db80063c2a06bc00320d50356001908a819b000c6c140bd80064212057c003212502b60018fd68157000c7e740a780063b5a04fc0031f1902760018f8a8127000c7c4408d8006401a043c003202902060018ff080fb000c7d340718006404a037c0031df501ae0018dfc80ab000c80c4051800630c2026c0031c3901160018e0a806b000c5a840098006394a003c4810a0211c2001c0350012011411b800700a2014c0268055109a000c01980d7017901560038051019601fc00480f1008901360048045046e001c02885331b9100d60228629015a00d4242804d00aa307c05885e125da13343b284bb0e3e54fc37386c9000601ac23c861d0cae0a3ca7e90e901cd000e0048045046e000c7964035809a0154044800705e201fc0048035008a08dc06d96bd1d2250042b2406b809a015400382f100fe002401a8045046e18a4001844d1f96014c42687e903690156003804d008a002431480ad046e01440358c1f2f1214cc24280b125da38f42f084cd0afe54fc3b2871f0dce12ec364849310361f440734051801200d436e8044809b00240228237000e01340658f12809b002401a8045046e000c0038e9f0cfe500403a8eca801300240388051009a01f4b1d88150efe0154a60857f1856001c022930f1df90156004804d00e201f42bf806e809b01f42a6800900e2001c028804d019601fc02a8827036901560048071009a001c065807f00fa1534028804500063f1409e805480fb0024038800700a2011403e80330102476ca00930f203a042c615408180fa0024038800700a20134065807f036a5004413407d801201c40288007009a032c03f8003280241bc09e806f985601ba038c007009a032c03e8915000e0134065807d001201c4028940101ee412a03ec007009a032c03dc07f1dc501c6003804d01960332037c007008a000c9878ef880ab30ac8ae4051800e01340298009008a18a4056805100660154037857f0622121405892ed0bc21334a9f87652c761c7c25d9331102a05043bf835517d501be0228629015a0134242800700a60c4405885e125da13343b284bb2a7e01440048055046e5e24065807f011245bc78e842b2ef6141c0a7815f1375015602a80510012001c02680cb00fe06d42ba80b10bc2121401a8a2f008a11e40448629015a01ba02ac055009a001c065807f25da130c2428009008a4c3c8b78fa109ea141c7838ecd2aa63c543be872d0afa085202ac007009a032c03f80b10bc2121401a8a2f001201440228479011218a40568055036a15d4037c61d22de31ec2838bba80ab59847db405180a201bc001804d00120114003930f00aa00c4a848485043e45bc2838f8680ab01bc2a6800900a20134242805480df000c026800900a2001c0659401207601bc0538c2a80df011400180072cc24c3c8054051800e0134065807f001200d4022800300de59849878fc71f4a5734615404d801200d40228007261e013403e8051006601ec2bf807123b630ac745407180fa0144038854d008a00d413c407b80a201f40268009006a001c040807f00f639e42bb81b480a301f40268045000e4c3c004803500063aa47438031010e153401a804500060144003407d809a001c004803500fa023401991db28023aea046c00900fa01340228007261e00d40018ea91d0e054401897f680fb00d4003805900fa01fc049407d800e016401a804504ee0aa4046807d0127213473d407d800e09dc022867f00b20c4431480ad01aa0cd4086404d808a001c9878009006a013403e857f012600cc04e8c2b2662053c742409d809a002403e80932dee02bc0038059062215340228479006a18a4056867f0666222c0d7871d081e39b2049c07d00120114003930f006a000c7438031081901f6026854d008a001c9878009006a020403f807b00fa39ba040c54d008a00d4003867f035e4a2c7404051812619fc0d78eb0809b0114003930f001200d402881ad009a56dc746807d827230aa026c035008a000cadb8e9b0cfe0132028c035008a001c028807f2b6e39ea028c045000619fcadb804d80ea0132004c09d00fa0204b1d881d0f62206c3e88007008a00249f7807f280201444138597006e4e440a082af0c3a14cc23e8629015a08dcb51842b0756072408094b5229a090c9ce85f30bfa17e42668303040a) (ReplayFast.packedGroup 6 0x50640a54105800203b200bc0fb002e06ec0b840a9808e0b14abf4019807a09ca006c157297647d2000c00102b2006407895b700190066107800101de006406d82c5111a016614b81b280330004077802b0a2a022402c878b0efe006202cc00101de00340ac91fb05761f5a027c481108d00360a5820f0c1a0164006800102b2036c077858f005602a407d8431185e1204027877d037e022a054c00101de00ac0ac858f033a03a4280854d08e612e48ea93d10282022c3be90b901520aec31c4059841e00041628059053622340774063811e42d4a68405980023474178820f00560812006c001001a03ba027c00103260562006c14b00560224006801983e2022a006c20f0f0a21840d9898301d5000600180f30002003407881ed0032039c082818c80334a2c00c400180324a2c00680f1001a0224052805928024ebc07a81c501ce040408280012769012e90592a6801b500407a925901f600cc00c82f100ca02940be928b027a039c40481750f86012c0a58063037e06cc03794a527420a8c2d88785001a013c3dc90b304b2085a025c67f00ea03aa00cc04b00fe05dc21b801901e6039c06d806f2b5e1df485c94010455012e02c807f0072073c0bb843700320224052804a839f05dc21b801900660814079417782ee0636a0080f482ef01fc07380db000603cc07d970324b21e2c078877f27be0414add84ab03da0a6c994814a82b303d40ac80ef014e05dcae781ef0365056607a818d02b203bc073817504a1056628380ef0056083c57b929f02b2165407d821508f22bac2a384bb09661c740e780e926724e1210ac14b185e08120c6c0f1036603bc0aa802b031a022a107c00301e50416a2b877d0fc242e408241fda55a05a410a41058af613dc0ba88070cba5092014c00303724b44162817f284a00a2054d1fb0152491c08241b5896a59f20d5d4b32b09066e348820e826f062c0d482cb035d0336065817f05960332071c2af02c2611429540a3849a0c1203cc1a52cca05ba036c41b08260d2a017c14d094d000e11b814b2bca000a00bc07f07c201e2001c017000606cc05381ab01e9005e00b80ed003211dcba49537215612d425e85b9039d005e00b80ed0032000c9ea91bf0366028c12080f103a6070429640178032005c96c80ec800708dc0a580170032000c017806d090e164c28694b901b2061c2b78737099646042a58089046e60c4446929301c6177c15d82b92632175206cc07f01dd01b611b814b005e000c00b807f01de01b43be90b90906178c86095ef106901b694480da805f006400b80d9090e164c0c3850d297200bc0cd91ad0ade132c39b82f1026e01b206cc2370296006400b929f00061fcc04480d9036607c407a81ed03fa06363c190e12fa603aa06cc019002e4a7c07840038032000cbce801704aa01fc0018487030e164c286856f0e6e46b42a58019253e08dc05281a9025e011406c81890e1a038c03582950e4a4b0a036c67d0bbe4a4c6ad97148007006411b8003036a2f240d4803f08ee5a7ca9b90ab097a5bb2001c003003211dca9b90ab096a12f42418bdf2dda06842f2400384aa011400b8019253e04bc086807f031a011c001862309ee06242bc806d0fda08ec42c801b0956535497a4003846e000c0d94255802e0064bdc80ec802f579400b4253a63259f4519419b8a1a066a122c6ff25d1005e07380f502ea005c12280ef04a306fcae7424581ce091400b80f5046e052c2bd84f70eee06ca122c0190403496407840178402005c0738237029603d412880f0828f054c1e6814b01ee03841f9401781de080400b80ec80af051c0534017802e08dc0a58597104e08dc0d9872500ad005e00c9551097a12d4855823707c21a940688016840300649ea80ec834710ac0f58906832b10acbbd8244814706cc59882990101015e0f5842b04822a5a00cc23701f6052caf28018805f06547a7401980320804017804700ae03d407881a301b655043c190e101d65f4c0d9405781ea006407880ed014603ac2bc820109ee06cc31180db01ea011c24185e3137a43042618835118a0aec3e580568147080412880e70cfa034c39d80a702ee1fcc16a82a725e6028c037922b30b2506c0e685b124765974b7e89fe84a34d3c3c58831049f553c0d9423b89ee062424185e3137a15e45d384c3118a20ba02bc29915f900661008019008e03d40d180db05364dd465180e702d205dc02b80a6834708ec617937501cd015e93a80210fd90066100825105e2019407680e9033a03d423d80eb09061fb400d81a30b2a093c053950f0f16453c00c805700dd068e05280dd014a4ffc0fb81a3085607ac4724251a1ce036a127c2312bae188430f424988561c944e1423b82960a8411d405780ae06ca04dc14902de06cc209812d013605ca123c1b30e4a10ac12091b6848b25ec4f64201a93603ba0fbc1f7040109063878715023108f603f810484771fcc0374235854606ca118c50708e108beba18470845b5974c0a416382c61c64469422bae0603d20a2c907028a240a0fbc16b03ed08a6a16878b287d088615482c881ff5a6c07f421f8b0259aa10ec2ad2dc90856af282208427153412a405b91d6016a107c69f0d2d082e2db8bf0824311f40904209a2461cf437f8540840b052c06d80e101ee0bf2101c399076d0806a1b810683fb)))) (q (q (ReplayFast.packedGroup 6 0x112423284690b4a00c403e808102f601ac0a8829b011e1e14430805500a100c607685a5265e0004b47803b0196014c0188057026a01ec0a4945705421e14430806105d24eec17687ba80c30004065932f02924f3409c4057ab5e0a4c3c2886100aa16940a593cd01e50156000805305d209b43fe93bb08121eea028c17b279a0152027d2590002032c03f805322c604448cb85fb2866044426884ee808f0a4414b806a805f01dc13f4025819614540d68019801e03ec077800f004a039c99680db0a3e00fc07694590f0643840a8806f0526037c00d824d2762006425587170366059c07a841311a62324ab3819f228d00969a880fa80332e84478827b072a0e6c1d18905120e01b4487400f8032003c04480df01de039ca2c877d0fc24fcc07a84f70af65662007c4850032048c30e80ed14ee0abc9f9800f22760a2409987030049003e07780190246036c60f80ed047e01bc2428a770576039c0d980e302a6003c28687cd01ea20c4a3080ea804b144c25192ec803347bc07682d301de017c07394590efa1f8442680f50af61f9200bc10705960352004c023257d000600080088027015c07840078536018a001c0232b090006001800101e9000e012858f020a11ec0018481099e2004003800d28d500163ab8ab2800300040768017004a036c002806f27aa03ec9428012800b005c06d802508f6001401740178032000c00b80f30c1a02a439680ea802f000c07982f101de01fc073801701d5004eb5080e7003210c400180f30c1a11ec0778047269e4d943c580a7229e1fe40ad8507281206cc25593170279001621897bb00260012017d3d501f5001600280f108f6006400180f30c1a2e240ad9365014d00a623786190c3618f48954017ae060b1400b4019820a00a400c814a804b00140784019800a03c423e8003014a009401782af0c3a047c9c880a122e65cac00f80dd050e530c177837b0b2a00649ae9465041643aa00cc5950c3a0abc9c8801f023e11f400c92871125010e21589a6805f00bc0d9815b02ba05040128003014a0abc07980db014e0b14148841302d6010c0a287a3032900f69b792bd024100be0ae80e6804b514c07382b527de11f407780eb007a05040ad81b3079a03d42808a770cfe043c1999041004a00ba01ecb79003e0ad48b4847d01420bc419080eb01d24d1c18b92572efe01d2017c2f10642514c9f7871f0e3a14dc29e853f005e1a9c1be836b023613b2017c4cd095100a6037814b020a00a487c803d0006029401780d304e500be00190f9014a00bc30e847d01b100be87c80cf00a100a601e8003014a00a4034827280530adc01e95b32726057487c847d014a08cc06e40198d36189498440178f1e20f43c8886d0e5a16040ba90b1251d00562b391c0801f09340fd400d8a165b4a005c36906ea01843d34005820a0034002910b001500360a581b30016003400a8017041e1834042871501ea01bc27b800e802b06cc00b8015041e1834002800b01a60214969808d053e003407a867510b232c407e4017841e1834002800b01a64c040d9871521e211a40e082b1286207fc1d493090d220e142d2863310b24aec0534015800a002c96c843101f5002e00b854d002a083c07380a7001600ba00bc015041e039c07a80a70af6005c0778a2d01d5005e00a80e700ae029c07a81f7000a083c9f7814b0c1a4ae4417824e802b001400a82f1064203a406840158366039c00a8005054e005c07a80e7000a083c0748124802f054c002808509ee15ec9a7814701f61e2c23e867f08622df200ac0e7036600149ec932d002a005c0bf814702f100560d980e7041e183401480f5000a0bc4190811c801f10c4a06813c8017002c0078015001713e4306822903f2002c3d2940e800b036c00c80050366039c107862906f200be00b80f4803300140d9801901b500a6aa78807105d006600c8859217200bc014816e805f083c34580e68033083c001966500f20de400b8178800b013c0a5807f000a004e02380ee800b000c0528005003201ba002c0db036601cc0e0807f0262029c148820f21a61e443e8878b0f6a0b14432802f01de004c002824d04220ed40514131801a03d2039c1572726036c03f81b3041e01bc148885b049a03ba027c1b301b6083cb3288592172202c5f4807325a2500c85484f5047a05a4395804e802b00549e04125802e06cc3458321020a0474153801701f6500442680ef00460184365813100de096c8c885a5024904c6a0080ef002e16c4092c1250f1607f208ec0e90239034606880ee824b453cae280ea823b11dc01f822481a300dc15380d12195005e00b814a821f16dc4294017802e041428a80a5023a0584157847d22e25cac050801f021d04763db8104821f088406e40d98b3e0372028d3ef0cb1005e082800d80a2036c00b80030b2600340534017836613e40018593001a034c107801700a204742188085029a03640748131029618340fc87150f661e9442c82a7024a05a40f9810f027a01bc878803d04d6479c23493430d5104f614f9188824b04941d4889b032201ba06cc01700a20474210842309022f7c963400d81a6061c0ab927d001a4fc4b8d4051800603cc02882f100060294ac985d91956069c0a5405185e2036200bc0fb002e04148df813d041e0144596852680a301440b8413d820a) (q (ReplayFast.packedGroup 6 0x11400c80170cfe01fc1098119004a02b200bc0010032011441380cb01de005c036813709ee06cc01581550c5a1d6c0b940198002006433e8849222e00c418f88de8063016c0004019800247bc000807b0cfa19fc4138597026e005c041806d09ee006405681a502de4bb41d9872d0c1a130ca8088bd00610066000807b0cfa19fc0368017026e01cc2cb80cb01de006405884ab0ba101b6036812c80f700044138597019603bc03d8115020e042c03e810d005651640a8878321c201fc11b81790e1a35942308235231d01fe000810b05e20c8400b80b125da134c03a85e70b8a01e4035407d8692000203dc00101d201cc2cb82f10642032c077889d01624bb426985e700f21d0c1bf86e909e612ac0228a250312046405680198056006203cc00105e20c841b282db20bd01ce00082d300e501de165817280e701e433e867f00fe01dc05e800103720694022807280ef01e433e867f00fe01dc03e807a80ff0004ac3801680fb01fc396807c80ff0004096958700d901f600084c3104e032c07784f70aae20ec3bf948f018e04dc01581c5011501ee976800080f30004065807700f21384976407380e604da03cc8270b2e30e4512948506ea0d9408d40779e8e000405681190202523c89d80c702d24bb40c484c3038a070a00bc001002e05e2039c00102a2032c077802b09ee15ec31681b280db000405582cb017901ae0ec87f080d325c44b7874b12cd018e000802d02ce1fd2030c2d30001015e00080e702960b2c0794055928e448caff875480a3106c499404f83325ef2024c6f721b901168f78000807b13d423782870512008c1d4966d018100b6000803d005a063c02f91a70e7e142c3ea403d831e164c267856c80731d242dd8845030100b61ee82e9264227bc01188eb0ffa0114010802d0a1a066c8bb81db03c200e2016c03d11d6063c44187fd008a12248578593005900f611b803c808b08dc903812301f5010e1db81b2807b481cbab40398bbe13aa01bc4150365009e01387570ea22882019d24f27e21b8a018d3610aad00be075800f0af203d2007c4890001001e00381b300021d1430e82af23de2e84490803d005e06b406d84130062003ca3c92870856068c48d83d5126100c630e800108fa12249e380e308e1003e0378413001e06b41268291014e03d40b68031140627b41b9924304f500c6192914513c62792017c2af000247bc3a280070366039c0628a85009203bc2fc806f01b6093414888f0800f00bca0c80011682001a017c00123de00045a0813a800f11f4078800701cd009e5088749141d007e4ac89c900ce262200ec00f036500669cb8716801f03bc007801900de4c3c000803113ce12e407d40198002003c037803900a600c4b5f80fb13ce07fc1568026801f03bc000803724b203ec4f38745003a00040d6803724b203ec4f3801902be003c30e801f003206b40af800124b203ec4f38479046202cc05a8001035a496407d89e70032057c0188535019600bc0d583a900860f6c3f587850065010e00081ad019607aa00cc001035a081c01893bf0196006400fc001019600bc92c80fb006212ac00f403781e203bc01884ab000200dc061804301d900de0778037008a03b201bc00100a6032c01881ad006e013c800805100aa03ecb01968921e648142fd932f0bf2139403b86e52942065c3a18a2480ab00040d6843713ce11f4003405180025b5c93b80fb08fa279a027c001242605844f396d701f5011607780f1006212ac021d6270f06438465780ea801f003c00ec14f01d9003e077800124b203ec4f382370062032c92c84ab005e03ec007801d003f03b406d9061041a1bb200ec207006212ec1ab80cb005e006400f801c805f616c1488044803b00c428380190a7e014c05c890504fa04fc13f801d00ed007e018853f0a0e45bc05b81292e02561400f802e803307ac021400f819a048a003c00101f6001c28a8051001d001e027800701f6015c28a82c301da52943c190e100aa145407a8113095600c400c405782460b2c0a5404f8a2a03ec027800080ab12240fa400781f6001c0008515009f03cc11b89e7001d001e00380a68067529407640078a2a00cc077800101f6279c909865b000e12ac07680610bb500ce07d80650a2a003c00040278942009a018c0310002001c11b804e800f01540198001019601fc0b38001019601fc073805501da00cc018805500c60004065807f00a6057c003806f007207fc4e0400780ae00cc0a0803101f652943c187af000e03d40798785101e1f440d980f701c2104c07585810e5a087c64d870b170e1bb40e4875f057e092c43f40638002013e4f380fa800f06cc019814100ae015401880012cc2279c08180d7009a1cd4003403380aa03b403180f10002032c02789e70c3a015c0d9829700fe06fc0738413006601a421589c280d306cc03180f10e2203aa019c001019601fc073803301221e0c87089e70e0e2f8407a80690c8e19344ca89930872265a034c001091211c427a80612629018e000804f13ce187402b81b3052e00cc065807f037e02443c187af0f0a203c23c966101ce03cc07a80630e0e087c07540639efe151411885752c16029a030c58701d5015e00080cb01b50156000804f00a31d144f3404f81f600c6b6395510402013c000968f0076032c03f932f088a) (ReplayFast.packedGroup 6 0x6cc0b28081016e011c1d691e88063000404d8009000e023401880cd0b0e106c01a8597010624a201ac00100c6012a018c009000e000c000803100c6498a018c0010b2e209c4854009800200d4096808d001204bc14d8003121a00c4045403582960024001808d0e1a03b414d8c7901ce034430680f30063011401180b48013000c87980ce800700c4001800721fe033a001c05f0062235414780f700be000c63887850fd6014404d808d011600241d495770365000e000805f00a202e4018808d006a06c4001804d03661c9403f841513b607fc00589c30116032c2e6804080bf00040f84051800207c404d803103661c4446b864511a900c600080f10062050404681b3082a014415d812b01d90146000803100be059c0b2806b036608dc028814101ee0a3c046807308d600bc0d583a92aee1fac3f38785113231c408681bd035d017e000803100be023c0b2816700d602140394009801202d202fc22d0002022c303403180020504147808d000e026405f81b30e4a022c20a805f005a02b4018809b045a230445f8a9f03c62b0c2bc81792cee035204dc00101e1017e00080070135004600080110b2d0146000802d02cd000e000812f0e1a06a2000c003000211cc06740018006033c9ea800300a20004045859501ee019404180c91259000600080510006017c10484b9019d017e02f80b0814f03fc53087570ea22b4a02fc0030db2017c34e86a10a064a5407c405f8db2000c02f80b9033a03ec25c929918a2110a02fc0fd011a01440758003011606cc20a805f01fe029c04140ff94c22a843a48a9e814f027c0e680a680bf14dc02f40fd8db211bc2d0862701fa03e60018541097243ac05c80f881fb189c236805101d6000c5c887210d6e022c512808303ba13ca049c749150d0006049858f0a0200b402880f700060194067800102be4752049c00327aa033a028c003017227c407d402993ae005e88b80a08007005c001859501dd000e00b859501ce005c003859500ca56dc11b80290e82540c2038003012500a600b80070b2a0194adb82370106023407980f500a203aa00bc0e9002e141c282821d000e03b407b80170a0e06cc0f7800701da023414b8c710f0a1f44046806f2b561054075401788f2005c0d0802900bf017c23840f7802203be00e80e681cb077c01e401781d6067400b40ab8156080a04ec065003a062a032c065013901ee032807a81c752d407740e1822203ba008c01101dd00ee01d80ee80f301e4077406180c203ba029c05301dd00e6b9380388137032404d404b835a012a012c6d70049037e0618252802f08dc00b402988d200a206ec00f1acd036e04793ba814b021405240cd819a0232023c0470119017602e82e281b3003c2b9405b811e016a027c50d009d0036007800c81af003c8d640d3aa02101c03940cd93d6062a04dc0cd0135034600888f501dd033e05c80fa804f009c37a4033a84e1e12000c033000100260048000809f013c000400b8016092204dc00b01350336005824681970bac00040c9801607aa063c6e30001031692d800081870dbc00040c180165cda05fd691000102f6a1c8000817723ac00040b98002002c09140b780164df204bc097000102c60588000816b45ec00040b3a2760002057d1a7000102b65a080008157002c8a940a9aac60002053c89500010296005919c8147212400040a19106000204fc00b2285027600580de812702e400040918182000202ec05d0001023e2458000811b002c06d408b80161a02042c2e90001020e005842a8103002c213407f80160ae203ec2e5000101ee005827a80a7014c00040798192000203bc0c5000101ce05f800080db0664000406b83060002034c0b300010186061800080bf1214000405b8742000202bc06900ae25d43ab896a80af1d243a889688097002c21596a302c501060208226808b48e40004039931e261c4a9898d12ee06dc01c403d90f200f43a9874d0eb22a9a01ec03d0ea21d5c56a403d95461d24552400b80024aa4005403183a6045427f80928017002c073402580020914bc9400b804a08dc00580f2804b000444e80308017009401e800100164bb405d84cd27e6121407482f1064211d4072935f0b8a551c117864f064658d201ec65b006300c40448056804b000401880890596002c02280fb004a05e404f95190efa1f8402d8172804b000407d8045090a00c4005805f0efa012c3cf809d02860b4c1548025007a45bc08a405f8062002ca8c80a68097000407484850016012c01280ff0125012e00080310efa1e7c0a1804a80b71cb42c08ed28097599c1ad40498ffa0002022d3f3000100c602280ec80575a94000400b80025b2c005401780025e24aee80748017000401580e9002e0bc419084850dbe02c42f3807900160184a4780c70062016c33f953f00d500c60008061291e031c01882f1064202c42f3805f090a01e43d386e927e600ac3a1800b0bc2005c36f80e900e601aca9f806d026e0e7418f804b09e6012419f8a5680e70004030948f018e00ac33f805680970bc419081b305460a740bd834f009501b68818a25009314ec024405b800202b403b80ae8063000417883210162121401580e9002e1b7c25d80450bc21d9402b402b913a000200ccc3900321d5c3a98a9c80332a7c3ac8ace802f00049f980010b2e))) (q (ReplayFast.packedGroup 5 0xa600e802f004e11d4001801d00f202340148009049a49540374029803a08dc0168028805f0004001807703e1002600e8003000a00240f0842d1315009e0008003003a01dc0f88025003a0014001802f006a077c0134035803a0014001890103d22752017c01d005a033c11b8029880e5404059402783c200f2012c03701190076001801d000a020c0138003005200640d08065000e033c045803f08ee0092014c0050106009c00086d7000601940038597019e003c01f8477001a00d41b692e8804f0004001803d2206068403280070b2e033c04580492dd50086001801d80c200c2009c065000e11dc06740058006007400281d5008100160008003003a001403c81d100ee075c0e5806b17de004c0108067172a2612010c95b12aa1d5c4ab4013939626e43ab89c6800b0014001801d00d2033c009803108ee00a4013802e802700740368012800b08dc026801d000600b403c81d103ae5404002401d803a008488b80a10042007420380b28063000c03280428043000c016804b003a003c36a80cf004200fc85584770d7200ec9f880310026013c1b6850d01b900ee05d8024804300b4067800f0daa000c0328053007602bc8c380e301c20e94062401d804201440238013800200b4067808d0daa000c073801d0026106c032803f08ee061402a805780020584116800a80ab000409392e880a300b4026c0030097001c03280ee808f143406384dd01b1010e001807901dd00860108027814617c402d4021800603dc010802f0086076c0f08005804e001402b40438002000c03b805f011a06cc20a803993861c44078402f800203dc00180650b2e001c04580a6804300840008043073e023400181b30106020404f86bb03d207941fb8039004626a4916824d005e01c2021c001000607c403b808280430e7c01080808047022c4e889db0e922772010c001000601f41fb80910042008c1469585050a11bc0458109027e020c03b8bef03661aec85b4041873e5722002c067000900a601483ba806b00c43118560800b00145458093151900160028ab10ea22ae2002c74b000900c61c5800d0e7d002650e89de8007000c01a8009046e00c401680410096244a020c2372bfe445c06987430dfa448c232836521ae010c32a80c1221d00d6004800700be00c40168009046e001c04680350082236402c8044808300c40168009046e57fc0204035806200b40048007046e000c01a804103c60e6c1c9839f0366015402380c1044500d601a8041808206ca025c0f50e5a03ca022c10d0e5a06ba020c031005a002400382370006023420a8297021a06bc1c68932806b000400480070006) (q (ReplayFast.packedGroup 4 0x1c0e381610016015c387812c801300040068009000a090c001808d0366165c008841500ee07840f889c30e2204bc14b801a801b00b4036800d0a1a035c061800f000600840328007030a48340679319036a110a006c013000500260018009001a004e0098020801b0074063800d00da460405e850d001e002400181b30042019404b8007241a24740458015019e037c00c8095015500760008009000a007488b8031000e06cc41380cf123200fc23b821b2655007600e8004801300140168009222e007601e85fd014d0026000800300ee07c40d9808d0012005c14b8017000601e40468415000a090c00dc03318e1005e000800300ee00b40868579025d002604681b3082a001454b8919142a086435d89e0800b00a4013801d005a0014017801b003e06840458037011e002400b86690e721814220838a802f0074002800301ca2752004c003003a022c046802d000a07840eb8017001200d417b802b0c0a19ac4cf89a3134100ae2f5805a803f00ac01d401b803a00a4017800300f2006c01d81e103ce007a01dc01d000a000c00c81df13b1006e0138003003a00140d0808b00ba012400d84f303b6045c0e889d50806028200dc623010a023c016800303ae02a4050801b222e036c2244037896a00dc04580e92fb100de8e792930c11) (ReplayFast.packedGroup 3 0x1d6009400080050e4a01340008007011a06cc14b808903e200143928707000600b403c8c710f0a1e0c3e887eb21c20f7c1d495ab00125f4c9168086801300040028725245a01c2003c001000a1c943838003011a08dc0d98007025e07c404e802d002e043402295bd12f22262002c0010016000c03b800d0012077c0f4800523c607c41fb83fd014a008a006c0010006002400581df03d201dc0168005046e57fc00681f113aa4d442fe8074801b000c005800900f200141cd807b047202c2005c08300130004004808d0366105400581f102ca00e2005c001011a06cc20a800300ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41627 : (runProg 6 (evenMask 217) (s41627,get4 s41627 0) p41627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h39 h56 h74 h85 h94 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s41627 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R Z7517 u94 94),(R u1 Z3 1)⟩,⟨(R u65 Z866 65),(R Z5309 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),Z6310,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2695 116),Z6954,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z193 u100 100),Z3859,(R Z7803 u104 104),(R Z193 u100 100)⟩,⟨(R u85 Z1073 85),Z5691,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u99 Z1995 99) 101),(R Z6537 u104 104),(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7081 u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z565,(R Z4798 u8 8),Z565,Z565⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5986 u94 94),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2304 101),Z6742,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3144 121),(R (R Z7212 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z751,Z5072,Z751,Z751⟩,⟨Z1394,Z6132,Z1394,Z1394⟩,⟨Z2445,(R Z6860 u104 104),Z2445,Z2445⟩,⟨Z3375,Z7357,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,Z7555,(R u65 Z25 65)⟩,⟨Z930,Z5417,Z930,Z930⟩,⟨Z1640,Z6354,Z1640,Z1640⟩,⟨(R u101 Z2740 101),Z6996,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z297 u69 69),(R Z3991 u8 8),Z7846,(R Z297 u69 69)⟩,⟨Z1114,(R Z5749 u56 56),Z1114,Z1114⟩,⟨(R u121 Z2100 121),(R Z6610 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2942 121),(R Z7118 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z639,(R Z4838 u8 8),Z639,Z639⟩,⟨Z1242,Z6030,Z1242,Z1242⟩,⟨Z2341,(R (R (R Z6763 u10 10) u74 74) u128 128),Z2341,Z2341⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R (R Z7246 u10 10) u74 74) u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z771,Z5113,Z771,Z771⟩,⟨(R u91 Z1428 91),(R (R Z6186 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2525 121),Z6887,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3443,Z7399,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R Z7661 u104 104),(R u65 Z71 65)⟩,⟨Z985,(R Z5466 u100 100),Z985,Z985⟩,⟨Z1755,Z6382,Z1755,Z1755⟩,⟨Z2788,Z7034,Z2788,Z2788⟩⟩,⟨⟨(R Z352 u69 69),(R Z4715 u56 56),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1156,(R Z5847 u56 56),Z1156,Z1156⟩,⟨(R Z2168 u74 74),(R Z6669 u128 128),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2979 121),(R Z7162 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z671,(R Z4887 u8 8),Z671,Z671⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6056,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2376,Z6788,Z2376,Z2376⟩,⟨(R Z3260 u128 128),(R (R (R Z7282 u10 10) u74 74) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z796,Z5145,Z796,Z796⟩,⟨Z1507,(R (R Z6214 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2577,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2577,Z2577⟩,⟨Z3510,(R Z7442 u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3816,(R Z7720 u94 94),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1021,Z5591,Z1021,Z1021⟩,⟨(R u37 Z1885 37),Z6471,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2827 u39 39) u56 56),Z7056,(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4771 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u85 Z1186 85),Z5954,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2259 108),(R Z6720 u94 94),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3074 u52 52),(R (R Z7188 u10 10) u74 74),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4956 u100 100),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u27 Z1377 27),Z6092,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2411,Z6823,Z2411,Z2411⟩,⟨(R Z3290 u56 56),Z7314,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z818,Z5191,Z818,Z818⟩,⟨Z1525,Z6272,Z1525,Z1525⟩,⟨(R u116 (R u99 Z2623 99) 116),(R Z6931 u128 128),(R u116 (R u99 Z2623 99) 116),(R u116 (R u99 Z2623 99) 116)⟩,⟨Z3578,Z7480,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3660,Z7525,(R u1 Z8 1)⟩,⟨Z887,(R Z5348 u56 56),Z887,Z887⟩,⟨(R u91 Z1598 91),(R Z6318 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6972,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨Z247,Z3868,(R Z7809 u104 104),Z247⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z5713 u56 56) u100 100),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1999 101),Z6549,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2925 57),(R Z7087 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4803 u8 8) u100 100),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1230,Z6005,Z1230,Z1230⟩,⟨(R u101 Z2313 101),(R Z6747 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3167,(R (R Z7228 u10 10) u74 74),Z3167,Z3167⟩⟩,⟨⟨Z755,(R Z5084 u56 56),Z755,Z755⟩,⟨(R u27 Z1399 27),Z6158,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2455,Z6871,Z2455,Z2455⟩,⟨Z3382,(R Z7371 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7560 u128 128),Z35⟩,⟨Z934,(R Z5433 u100 100),Z934,Z934⟩,⟨(R (R Z1655 u94 94) u128 128),Z6361,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2753,(R Z7010 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4033 u8 8) u56 56),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u85 Z1125 85),(R (R Z5764 u56 56) u100 100),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2112 u97 97),(R Z6620 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2947 57),Z7131,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z647,(R Z4852 u8 8),Z647,Z647⟩,⟨Z1246,(R (R Z6036 u10 10) u74 74),Z1246,Z1246⟩,⟨(R Z2351 u38 38),(R Z6768 u94 94),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z7252 u10 10) u74 74),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z775,Z5120,Z775,Z775⟩,⟨Z1447,(R (R (R Z6191 u10 10) u74 74) u94 94),Z1447,Z1447⟩,⟨Z2548,(R Z6893 u104 104),Z2548,Z2548⟩,⟨Z3463,Z7405,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R (R Z7666 u104 104) u128 128),(R u1 Z90 1)⟩,⟨Z995,(R Z5472 u100 100),Z995,Z995⟩,⟨(R (R Z1762 u97 97) u100 100),Z6391,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2797,(R (R Z7038 u10 10) u74 74),Z2797,Z2797⟩⟩,⟨⟨Z384,(R Z4752 u8 8),Z384,Z384⟩,⟨Z1168,Z5851,Z1168,Z1168⟩,⟨(R (R Z2195 u35 35) u44 44),Z6682,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨Z2998,(R Z7171 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z679,(R (R Z4899 u8 8) u56 56),Z679,Z679⟩,⟨Z1307,Z6062,Z1307,Z1307⟩,⟨Z2380,Z6794,Z2380,Z2380⟩,⟨Z3267,(R (R Z7290 u10 10) u74 74),Z3267,Z3267⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z5153 u56 56) u100 100),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1512,(R (R Z6224 u10 10) u74 74),Z1512,Z1512⟩,⟨(R u116 Z2581 116),(R (R Z6915 u10 10) u74 74),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3539,Z7450,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3822,(R Z7745 u104 104),(R Z162 u8 8)⟩,⟨Z1027,(R Z5604 u56 56),Z1027,Z1027⟩,⟨(R u101 Z1892 101),Z6483,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2837,Z7062,Z2837,Z2837⟩⟩,⟨⟨(R u27 Z515 27),(R Z4777 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u85 Z1190 85),Z5959,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6726,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z724,Z5010,Z724,Z724⟩,⟨(R u91 Z1381 91),Z6096,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2429,(R Z6828 u128 128),Z2429,Z2429⟩,⟨Z3322,Z7333,Z3322,Z3322⟩⟩,⟨⟨Z823,Z5208,Z823,Z823⟩,⟨(R u27 Z1558 27),Z6288,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u99 Z2639 99),Z6936,(R u99 Z2639 99),(R u99 Z2639 99)⟩,⟨Z3602,(R Z7487 u128 128),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R Z7530 u128 128),(R u1 Z13 1)⟩,⟨Z904,Z5372,Z904,Z904⟩,⟨Z1618,Z6337,Z1618,Z1618⟩,⟨(R u37 Z2708 37),Z6979,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z272 u38 38),Z3879,(R (R Z7816 u104 104) u128 128),(R Z272 u38 38)⟩,⟨Z1106,Z5733,Z1106,Z1106⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z6562,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2931 121),Z7093,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4811 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1234,Z6010,Z1234,Z1234⟩,⟨(R u101 Z2322 101),(R (R Z6752 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3174,(R (R Z7235 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨Z760,Z5088,Z760,Z760⟩,⟨(R u27 Z1404 27),(R (R Z6170 u10 10) u74 74),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2465,Z6876,Z2465,Z2465⟩,⟨Z3388,(R (R Z7376 u104 104) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3743,(R Z7633 u94 94),(R u1 Z41 1)⟩,⟨(R u27 Z945 27),(R Z5450 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6370 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2771,(R (R Z7015 u104 104) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z334,(R Z4355 u56 56),Z334,Z334⟩,⟨Z1133,(R Z5772 u100 100),Z1133,Z1133⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6627 u104 104) u128 128),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2951 57),(R Z7136 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z656,(R Z4857 u8 8),Z656,Z656⟩,⟨Z1251,Z6042,Z1251,Z1251⟩,⟨Z2358,Z6776,Z2358,Z2358⟩,⟨Z3231,(R (R (R Z7266 u10 10) u74 74) u104 104),Z3231,Z3231⟩⟩,⟨⟨Z780,Z5127,Z780,Z780⟩,⟨(R u85 Z1493 85),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2560,Z6899,Z2560,Z2560⟩,⟨Z3475,Z7424,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3786,Z7679,(R Z113 u35 35)⟩,⟨Z1006,Z5492,Z1006,Z1006⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),(R Z6398 u128 128),(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨Z2801,(R (R Z7043 u10 10) u74 74),Z2801,Z2801⟩⟩,⟨⟨Z391,(R Z4756 u8 8),Z391,Z391⟩,⟨(R u85 Z1176 85),(R Z5870 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2203 108),Z6703,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7176 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z686,(R Z4903 u8 8),Z686,Z686⟩,⟨(R (R Z1354 u74 74) u94 94),(R Z6072 u104 104),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2386,Z6800,Z2386,Z2386⟩,⟨Z3274,Z7297,Z3274,Z3274⟩⟩,⟨⟨Z808,(R Z5174 u56 56),Z808,Z808⟩,⟨Z1516,(R (R (R Z6231 u10 10) u74 74) u128 128),Z1516,Z1516⟩,⟨Z2585,Z6920,Z2585,Z2585⟩,⟨Z3550,(R Z7463 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3830,Z7756,(R Z167 u8 8)⟩,⟨(R u116 Z1031 116),(R Z5634 u56 56),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z6509 u94 94),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2855,Z7070,Z2855,Z2855⟩⟩,⟨⟨(R u27 Z531 27),(R Z4784 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1201,Z5965,Z1201,Z1201⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z6731 u10 10) u74 74),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u57 Z3112 57),(R (R Z7200 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z731,Z5041,Z731,Z731⟩,⟨(R u91 Z1385 91),(R (R Z6102 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2433,(R Z6837 u94 94),Z2433,Z2433⟩,⟨Z3341,Z7340,Z3341,Z3341⟩⟩,⟨⟨Z827,Z5216,Z827,Z827⟩,⟨(R u27 Z1570 27),Z6294,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2678 116),Z6943,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3616,(R Z7504 u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R Z7544 u104 104),(R u1 Z18 1)⟩,⟨Z920,Z5402,Z920,Z920⟩,⟨Z1625,Z6343,Z1625,Z1625⟩,⟨(R u101 Z2732 101),(R Z6986 u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z293,Z3888,(R Z7836 u128 128),Z293⟩,⟨Z1110,Z5737,Z1110,Z1110⟩,⟨(R u57 Z2070 57),(R Z6566 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2937 121),Z7112,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4826 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1238,(R Z6025 u128 128),Z1238,Z1238⟩,⟨Z2332,(R (R Z6758 u10 10) u74 74),Z2332,Z2332⟩,⟨Z3180,(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),Z3180,Z3180⟩⟩,⟨⟨Z765,(R Z5098 u56 56),Z765,Z765⟩,⟨(R u91 Z1424 91),(R (R Z6177 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2490 57),(R Z6883 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3432,(R Z7387 u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,Z7646,(R u65 Z64 65)⟩,⟨(R u91 Z971 91),(R Z5460 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1726,Z6378,Z1726,Z1726⟩,⟨(R Z2778 u38 38),(R Z7026 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z347 u69 69),(R Z4657 u56 56),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1147 u94 94),(R Z5788 u100 100),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2154 108),Z6665,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2974 121),(R (R Z7151 u104 104) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z666 u69 69),(R (R (R Z4864 u8 8) u56 56) u100 100),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6047,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2367,Z6781,Z2367,Z2367⟩,⟨Z3252,(R (R (R (R Z7271 u10 10) u74 74) u104 104) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z787,(R Z5138 u100 100),Z787,Z787⟩,⟨Z1503,(R (R Z6210 u10 10) u74 74),Z1503,Z1503⟩,⟨(R u116 Z2570 116),(R (R Z6903 u10 10) u74 74),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3495,Z7431,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3810,(R Z7691 u94 94),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1014 u52 52),(R Z5538 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1831,(R Z6461 u104 104),Z1831,Z1831⟩,⟨Z2805,(R (R Z7050 u10 10) u74 74),Z2805,Z2805⟩⟩,⟨⟨(R Z402 u104 104),(R Z4767 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1181,Z5894,Z1181,Z1181⟩,⟨(R u108 Z2252 108),Z6715,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7182 u10 10) u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z701,(R Z4917 u56 56),Z701,Z701⟩,⟨(R u27 Z1362 27),Z6082,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2404 u39 39),(R Z6805 u128 128),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3283,Z7308,Z3283,Z3283⟩⟩,⟨⟨Z813,(R Z5187 u56 56),Z813,Z813⟩,⟨Z1520,Z6254,Z1520,Z1520⟩,⟨Z2594,Z6926,Z2594,Z2594⟩,⟨Z3572,Z7474,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3840,Z7761,(R Z189 u100 100)⟩,⟨(R u116 Z1035 116),Z5656,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1939 101),(R Z6522 u94 94),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u116 Z2886 116),Z7076,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4789 u8 8) u100 100),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1212,Z5973,Z1212,Z1212⟩,⟨(R u37 Z2285 37),Z6736,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3137 121),(R (R Z7205 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z742,Z5059,Z742,Z742⟩,⟨(R u91 Z1390 91),Z6112,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,Z6846,Z2438,Z2438⟩,⟨Z3353,(R Z7350 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z840 1),(R Z5264 u56 56),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1584 91),Z6304,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2686 116),(R Z6948 u94 94),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3633,Z7510,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3652,(R Z7519 u94 94),(R u1 Z4 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5316,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1592 91),Z6311,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6956,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3861,(R Z7805 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1077 85),(R Z5694 u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 (R u99 Z1996 99) 101),(R Z6538 u104 104),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R u57 Z2918 57),Z7083,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z570,(R Z4799 u8 8),Z570,Z570⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5988 u94 94),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),Z6743,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3150 121),(R (R Z7213 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z752,Z5073,Z752,Z752⟩,⟨(R u27 Z1396 27),(R Z6138 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2449,(R Z6861 u104 104),Z2449,Z2449⟩,⟨Z3376,Z7359,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,(R Z7556 u128 128),(R u65 Z26 65)⟩,⟨Z931,Z5420,Z931,Z931⟩,⟨Z1649,Z6355,Z1649,Z1649⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6998,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z298 u69 69),(R Z3995 u8 8),(R Z7847 u128 128),(R Z298 u69 69)⟩,⟨Z1115,Z5750,Z1115,Z1115⟩,⟨(R u121 Z2102 121),(R Z6611 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2943 121),(R Z7122 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z640,(R (R Z4845 u8 8) u56 56),Z640,Z640⟩,⟨Z1243,Z6031,Z1243,Z1243⟩,⟨Z2342,Z6764,Z2342,Z2342⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (R (R Z7247 u10 10) u74 74) u94 94) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z772,Z5114,Z772,Z772⟩,⟨(R u91 Z1429 91),(R (R Z6187 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2537 u97 97),Z6889,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3446,(R Z7400 u94 94),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3757,(R Z7662 u104 104),(R Z87 u74 74)⟩,⟨Z989,(R Z5467 u100 100),Z989,Z989⟩,⟨(R (R Z1759 u97 97) u100 100),Z6383,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2790,(R Z7035 u128 128),Z2790,Z2790⟩⟩,⟨⟨Z380,(R Z4737 u8 8),Z380,Z380⟩,⟨Z1157,(R Z5848 u56 56),Z1157,Z1157⟩,⟨Z2170,(R Z6670 u128 128),Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z7164,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z673,(R Z4888 u8 8),Z673,Z673⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6057 u94 94),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2377,Z6790,Z2377,Z2377⟩,⟨(R Z3262 u128 128),(R (R Z7284 u10 10) u74 74),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z799 u8 8),Z5146,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1508,(R (R Z6221 u10 10) u74 74),Z1508,Z1508⟩,⟨(R u116 Z2578 116),(R (R Z6911 u10 10) u74 74),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3515,(R Z7445 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3817,(R Z7721 u94 94),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u116 Z1022 116),(R Z5594 u56 56),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z6474,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R (R Z2829 u39 39) u56 56),(R Z7057 u94 94),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4772 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1187 85),Z5956,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2261 108),Z6721,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7190 u10 10) u74 74),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z721 u94 94),Z4984,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1378 91),Z6093,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2416,Z6824,Z2416,Z2416⟩,⟨Z3317,Z7315,Z3317,Z3317⟩⟩,⟨⟨Z819,Z5192,Z819,Z819⟩,⟨Z1526,Z6274,Z1526,Z1526⟩,⟨(R u116 (R u99 Z2626 99) 116),Z6932,(R u116 (R u99 Z2626 99) 116),(R u116 (R u99 Z2626 99) 116)⟩,⟨Z3579,Z7481,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,Z7526,(R u1 Z9 1)⟩,⟨Z896,Z5352,Z896,Z896⟩,⟨Z1606,Z6325,Z1606,Z1606⟩,⟨Z2700,(R Z6974 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3873,(R Z7810 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5715 u100 100),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z2000 101),Z6550,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2928 57),Z7089,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4806 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1231,Z6006,Z1231,Z1231⟩,⟨(R u101 Z2316 101),(R (R Z6748 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3171,(R (R (R Z7230 u10 10) u74 74) u104 104),Z3171,Z3171⟩⟩,⟨⟨Z757,Z5085,Z757,Z757⟩,⟨(R u27 Z1400 27),Z6162,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2458 u44 44),Z6872,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3384,(R Z7372 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,Z7564,(R u1 Z36 1)⟩,⟨Z935,(R Z5439 u56 56),Z935,Z935⟩,⟨(R (R Z1656 u94 94) u128 128),Z6362,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2758,(R Z7011 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4035 u8 8) u56 56),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u85 Z1127 85),(R Z5769 u100 100),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2117,(R Z6622 u104 104),Z2117,Z2117⟩,⟨(R u57 Z2948 57),Z7132,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z648,(R Z4853 u8 8),Z648,Z648⟩,⟨Z1248,Z6038,Z1248,Z1248⟩,⟨(R Z2353 u38 38),Z6769,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3211,(R (R Z7254 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z776,(R Z5123 u56 56),Z776,Z776⟩,⟨Z1470,(R (R Z6194 u10 10) u74 74),Z1470,Z1470⟩,⟨Z2551,Z6895,Z2551,Z2551⟩,⟨Z3469,Z7406,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,Z7673,(R u1 Z91 1)⟩,⟨Z1000,(R Z5477 u56 56),Z1000,Z1000⟩,⟨(R Z1763 u97 97),Z6394,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2798,(R (R Z7039 u10 10) u74 74),Z2798,Z2798⟩⟩,⟨⟨Z385,(R Z4753 u8 8),Z385,Z385⟩,⟨(R Z1169 u21 21),Z5852,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2197 108),Z6683,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2999,(R Z7172 u128 128),Z2999,Z2999⟩⟩,⟨⟨Z680,(R (R Z4900 u8 8) u56 56),Z680,Z680⟩,⟨(R Z1330 u10 10),Z6063,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2381,(R Z6795 u94 94),Z2381,Z2381⟩,⟨Z3268,(R (R (R Z7291 u10 10) u74 74) u128 128),Z3268,Z3268⟩⟩,⟨⟨Z805,(R Z5155 u100 100),Z805,Z805⟩,⟨Z1513,(R (R Z6225 u10 10) u74 74),Z1513,Z1513⟩,⟨(R u116 Z2582 116),(R (R (R Z6916 u10 10) u74 74) u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3545,Z7451,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3823,(R Z7746 u104 104),(R Z163 u8 8)⟩,⟨(R u116 Z1028 116),Z5606,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1895 101),Z6488,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2839,Z7066,Z2839,Z2839⟩⟩,⟨⟨(R u27 Z518 27),(R Z4778 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1193,(R (R Z5961 u10 10) u74 74),Z1193,Z1193⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6728,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3105,(R (R Z7196 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z726,Z5011,Z726,Z726⟩,⟨(R u91 Z1382 91),(R Z6098 u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2430,(R Z6829 u94 94),Z2430,Z2430⟩,⟨Z3327,(R Z7335 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z824,Z5209,Z824,Z824⟩,⟨(R u27 Z1559 27),(R Z6289 u128 128),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2674 116),(R Z6938 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3603,(R Z7488 u128 128),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R Z7540 u104 104),(R u1 Z15 1)⟩,⟨Z906,(R Z5399 u56 56),Z906,Z906⟩,⟨Z1620,Z6339,Z1620,Z1620⟩,⟨(R u37 Z2712 37),Z6980,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z285,Z3880,(R (R Z7817 u104 104) u128 128),Z285⟩,⟨Z1107,(R Z5734 u56 56),Z1107,Z1107⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z6563,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2933 121),(R Z7094 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z608,(R Z4812 u8 8),Z608,Z608⟩,⟨Z1235,Z6012,Z1235,Z1235⟩,⟨Z2325,(R (R (R Z6753 u10 10) u74 74) u94 94),Z2325,Z2325⟩,⟨Z3176,(R (R Z7236 u10 10) u74 74),Z3176,Z3176⟩⟩,⟨⟨Z761,(R Z5092 u100 100),Z761,Z761⟩,⟨(R u91 Z1421 91),(R (R Z6173 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2468 108),(R Z6877 u128 128),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3390,Z7383,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R Z7640 u94 94),(R u1 Z42 1)⟩,⟨(R u27 Z954 27),Z5452,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6371 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7022,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z335,(R Z4539 u56 56),Z335,Z335⟩,⟨Z1134,(R Z5773 u100 100),Z1134,Z1134⟩,⟨(R u108 Z2144 108),Z6653,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2952 57),(R Z7146 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z660,(R Z4858 u8 8),Z660,Z660⟩,⟨Z1252,Z6044,Z1252,Z1252⟩,⟨Z2359,Z6777,Z2359,Z2359⟩,⟨Z3233,(R (R (R Z7267 u10 10) u74 74) u104 104),Z3233,Z3233⟩⟩,⟨⟨Z781,Z5131,Z781,Z781⟩,⟨(R Z1496 u94 94),(R (R (R Z6203 u10 10) u74 74) u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2563 u52 52),(R Z6900 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3477,(R Z7426 u104 104),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,Z7680,(R u65 Z115 65)⟩,⟨(R Z1011 u52 52),(R Z5503 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),(R Z6449 u94 94),(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨Z2802,(R (R (R Z7045 u10 10) u74 74) u104 104),Z2802,Z2802⟩⟩,⟨⟨Z393,(R Z4757 u8 8),Z393,Z393⟩,⟨(R u85 Z1177 85),(R Z5871 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R Z6710 u128 128),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7177 u10 10) u74 74) u94 94),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z687,Z4905,Z687,Z687⟩,⟨(R (R Z1356 u74 74) u94 94),Z6077,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2392,Z6801,Z2392,Z2392⟩,⟨Z3276,(R Z7299 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z809,Z5175,Z809,Z809⟩,⟨Z1517,Z6237,Z1517,Z1517⟩,⟨Z2586,(R Z6921 u94 94),Z2586,Z2586⟩,⟨Z3551,(R Z7465 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z178,Z3833,Z7757,Z178⟩,⟨Z1032,Z5636,Z1032,Z1032⟩,⟨(R u101 Z1936 101),(R Z6510 u94 94),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2856,(R Z7071 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z541 91),(R Z4786 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1202,Z5966,Z1202,Z1202⟩,⟨(R u108 (R Z2275 u100 100) 108),Z6732,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u57 Z3117 57),(R (R (R Z7201 u10 10) u74 74) u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z732,(R Z5053 u56 56),Z732,Z732⟩,⟨(R u91 Z1387 91),(R (R Z6103 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2434,(R Z6840 u104 104),Z2434,Z2434⟩,⟨Z3343,Z7341,Z3343,Z3343⟩⟩,⟨⟨Z828,(R Z5218 u56 56),Z828,Z828⟩,⟨(R u27 Z1571 27),Z6295,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2680 116),Z6944,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3619,Z7506,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R (R Z7545 u104 104) u128 128),(R u65 Z19 65)⟩,⟨Z924,(R Z5414 u56 56),Z924,Z924⟩,⟨Z1626,(R Z6345 u128 128),Z1626,Z1626⟩,⟨(R u101 Z2734 101),(R Z6990 u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3890,Z7840,(R Z294 u69 69)⟩,⟨Z1111,(R Z5739 u56 56),Z1111,Z1111⟩,⟨(R u57 Z2074 57),(R Z6605 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2939 121),Z7113,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4827 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1239,(R Z6026 u128 128),Z1239,Z1239⟩,⟨Z2335,(R (R Z6759 u10 10) u74 74),Z2335,Z2335⟩,⟨Z3181,(R (R (R Z7242 u10 10) u74 74) u94 94),Z3181,Z3181⟩⟩,⟨⟨Z766,Z5101,Z766,Z766⟩,⟨(R u91 Z1425 91),(R (R Z6178 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2497 57),(R (R Z6884 u10 10) u74 74),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3436,Z7390,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,Z7647,(R u65 Z65 65)⟩,⟨(R u91 Z973 91),Z5462,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1734 u38 38),Z6379,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7028,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z348 u69 69),(R Z4659 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1148,(R Z5798 u56 56),Z1148,Z1148⟩,⟨(R u108 Z2155 108),Z6666,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2976 121),Z7158,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4866 u8 8) u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6053,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2369,(R Z6782 u94 94),Z2369,Z2369⟩,⟨Z3257,(R (R Z7278 u10 10) u74 74),Z3257,Z3257⟩⟩,⟨⟨Z789,Z5139,Z789,Z789⟩,⟨Z1504,(R (R Z6211 u10 10) u74 74),Z1504,Z1504⟩,⟨(R u116 Z2571 116),(R (R Z6905 u10 10) u74 74),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3496,Z7432,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R Z7694 u94 94),(R u65 Z125 65)⟩,⟨Z1016,(R Z5568 u56 56),Z1016,Z1016⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),(R Z6462 u104 104),(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨Z2806,(R (R Z7051 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R Z403 u104 104),(R Z4768 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1182,(R Z5923 u104 104),Z1182,Z1182⟩,⟨(R u108 Z2253 108),Z6716,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7183 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z706,Z4919,Z706,Z706⟩,⟨(R u27 Z1367 27),Z6083,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2406 u39 39),(R Z6818 u94 94),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨(R Z3285 u56 56),(R Z7309 u94 94),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z814,(R Z5188 u56 56),Z814,Z814⟩,⟨Z1521,(R Z6262 u104 104),Z1521,Z1521⟩,⟨(R Z2616 u52 52),Z6927,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3574,Z7476,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3841,(R Z7762 u128 128),(R Z190 u100 100)⟩,⟨Z1036,(R Z5659 u56 56),Z1036,Z1036⟩,⟨(R u101 Z1940 101),(R Z6526 u94 94),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2889,Z7077,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4795 u8 8) u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1222 u8 8),Z5974,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2287 37),(R Z6737 u94 94),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3138 121),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z744,Z5062,Z744,Z744⟩,⟨(R u91 Z1391 91),Z6114,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,(R Z6847 u128 128),Z2439,Z2439⟩,⟨Z3359,(R Z7351 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z852 u21 21),(R Z5294 u56 56),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1585 91),(R Z6305 u94 94),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2688 116),Z6949,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3635,(R Z7511 u128 128),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,(R Z7520 u94 94),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z5323 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1596 91),Z6312,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6957,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3863,(R Z7806 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5703 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 (R u99 Z1997 99) 101),(R Z6539 u104 104),(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨(R u57 Z2920 57),(R Z7084 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z582,(R Z4800 u8 8),Z582,Z582⟩,⟨(R (R Z1227 u8 8) u56 56),Z5990,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2310 101),Z6745,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3155,(R (R (R Z7214 u10 10) u74 74) u128 128),Z3155,Z3155⟩⟩,⟨⟨Z753,Z5077,Z753,Z753⟩,⟨(R u27 Z1397 27),Z6146,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2450,(R (R Z6862 u104 104) u128 128),Z2450,Z2450⟩,⟨Z3378,Z7360,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7558,(R u65 Z31 65)⟩,⟨Z932,Z5431,Z932,Z932⟩,⟨(R Z1653 u94 94),(R Z6357 u94 94),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6999,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z300,(R (R Z4009 u8 8) u100 100),(R Z7848 u128 128),Z300⟩,⟨(R u85 Z1122 85),Z5751,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2106 121),(R Z6612 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2944 121),(R Z7126 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z642,(R Z4847 u8 8),Z642,Z642⟩,⟨Z1244,Z6032,Z1244,Z1244⟩,⟨Z2345,Z6765,Z2345,Z2345⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R (R Z7249 u10 10) u74 74) u104 104),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z773,Z5115,Z773,Z773⟩,⟨(R u91 Z1430 91),(R (R (R Z6189 u10 10) u74 74) u94 94),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,(R Z6890 u94 94),Z2541,Z2541⟩,⟨Z3449,Z7401,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7664 u104 104),Z88⟩,⟨Z990,(R (R Z5469 u56 56) u100 100),Z990,Z990⟩,⟨(R (R Z1760 u97 97) u100 100),Z6389,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨Z2794,(R Z7036 u128 128),Z2794,Z2794⟩⟩,⟨⟨Z381,(R (R Z4741 u8 8) u100 100),Z381,Z381⟩,⟨Z1158,(R Z5849 u56 56),Z1158,Z1158⟩,⟨(R Z2193 u44 44),(R Z6671 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2981 121),Z7165,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z674,(R (R Z4894 u8 8) u56 56),Z674,Z674⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6058 u94 94),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2378,Z6791,Z2378,Z2378⟩,⟨Z3263,(R (R Z7285 u10 10) u74 74),Z3263,Z3263⟩⟩,⟨⟨(R Z801 u8 8),Z5147,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1509,(R (R Z6222 u10 10) u74 74),Z1509,Z1509⟩,⟨(R u116 Z2579 116),(R (R Z6912 u10 10) u74 74),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3536,Z7447,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3818,(R Z7742 u104 104),Z141⟩,⟨(R u116 Z1025 116),Z5596,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1889 101),Z6476,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2830 u39 39) u56 56),Z7058,(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4773 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1188 85),Z5957,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2262 108),(R Z6723 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R (R Z7191 u10 10) u74 74) u94 94),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4995,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u91 Z1379 91),Z6094,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,Z6826,Z2418,Z2418⟩,⟨Z3319,Z7318,Z3319,Z3319⟩⟩,⟨⟨Z820,Z5193,Z820,Z820⟩,⟨Z1553,Z6282,Z1553,Z1553⟩,⟨(R u116 Z2627 116),Z6934,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3593,(R Z7482 u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3663,Z7528,(R u1 Z10 1)⟩,⟨Z898,Z5366,Z898,Z898⟩,⟨Z1615,Z6329,Z1615,Z1615⟩,⟨(R u37 Z2703 37),Z6976,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3875,(R (R Z7811 u104 104) u128 128),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5716 u100 100),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z6551,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2929 57),Z7090,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z596,(R (R Z4809 u8 8) u56 56),Z596,Z596⟩,⟨Z1232,Z6008,Z1232,Z1232⟩,⟨(R u101 Z2317 101),(R (R Z6749 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3172,(R (R Z7232 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨Z758,Z5086,Z758,Z758⟩,⟨(R u27 Z1401 27),(R Z6166 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2460 u44 44),(R Z6873 u128 128),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3385,(R Z7374 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R Z7565 u128 128),(R u1 Z38 1)⟩,⟨(R u27 Z938 27),Z5441,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1657 u128 128),Z6363,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2760,(R Z7013 u104 104),Z2760,Z2760⟩⟩,⟨⟨Z331,(R Z4175 u56 56),Z331,Z331⟩,⟨(R u85 Z1128 85),(R (R Z5770 u56 56) u100 100),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2122,(R (R Z6625 u104 104) u128 128),Z2122,Z2122⟩,⟨(R u57 Z2949 57),Z7134,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z650,(R (R Z4855 u8 8) u56 56),Z650,Z650⟩,⟨Z1249,Z6040,Z1249,Z1249⟩,⟨(R Z2354 u38 38),Z6773,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3219,(R (R Z7255 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z777,Z5124,Z777,Z777⟩,⟨(R u85 Z1487 85),(R (R Z6196 u10 10) u74 74),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2558,Z6896,Z2558,Z2558⟩,⟨Z3470,Z7409,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3776,Z7675,(R u1 Z99 1)⟩,⟨Z1001,(R Z5490 u56 56),Z1001,Z1001⟩,⟨(R u99 Z1808 99),Z6395,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2799,(R (R Z7041 u10 10) u74 74),Z2799,Z2799⟩⟩,⟨⟨Z387,(R Z4754 u8 8),Z387,Z387⟩,⟨(R Z1170 u21 21),(R Z5858 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z6687 u128 128),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7173 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z681,(R Z4901 u8 8),Z681,Z681⟩,⟨(R Z1331 u10 10),Z6064,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2382,Z6796,Z2382,Z2382⟩,⟨Z3270,(R (R (R Z7292 u10 10) u74 74) u128 128),Z3270,Z3270⟩⟩,⟨⟨Z806,(R Z5161 u56 56),Z806,Z806⟩,⟨Z1514,(R (R Z6226 u10 10) u74 74),Z1514,Z1514⟩,⟨(R u116 Z2583 116),Z6917,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3546,(R Z7452 u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3824,(R (R Z7747 u104 104) u128 128),(R Z164 u8 8)⟩,⟨Z1029,Z5607,Z1029,Z1029⟩,⟨(R u101 Z1896 101),(R Z6494 u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2853,(R Z7067 u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4780 u8 8) u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1194,(R (R Z5962 u10 10) u74 74),Z1194,Z1194⟩,⟨(R u108 Z2272 108),Z6729,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3106 57),(R (R Z7197 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z728,(R Z5038 u56 56),Z728,Z728⟩,⟨(R u91 Z1383 91),(R Z6100 u128 128),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2431,(R Z6833 u94 94),Z2431,Z2431⟩,⟨Z3337,Z7337,Z3337,Z3337⟩⟩,⟨⟨Z825,Z5211,Z825,Z825⟩,⟨(R u27 Z1560 27),(R Z6291 u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2675 116),Z6940,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3613,(R Z7501 u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R Z7541 u104 104),(R u1 Z16 1)⟩,⟨Z907,Z5400,Z907,Z907⟩,⟨Z1621,Z6340,Z1621,Z1621⟩,⟨(R u37 Z2714 37),(R Z6981 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z287,Z3881,Z7834,Z287⟩,⟨Z1108,Z5735,Z1108,Z1108⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6564,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2934 121),Z7108,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4815 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1236,Z6018,Z1236,Z1236⟩,⟨Z2329,(R (R Z6754 u10 10) u74 74),Z2329,Z2329⟩,⟨Z3178,(R (R (R Z7237 u10 10) u74 74) u128 128),Z3178,Z3178⟩⟩,⟨⟨Z763,Z5093,Z763,Z763⟩,⟨(R u91 Z1422 91),(R (R Z6174 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2474 108),Z6881,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3401,Z7385,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3747,(R Z7641 u94 94),(R u1 Z45 1)⟩,⟨(R u91 Z964 91),(R Z5454 u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6372 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7024,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z336,(R Z4561 u100 100),Z336,Z336⟩,⟨Z1137,(R (R Z5784 u56 56) u100 100),Z1137,Z1137⟩,⟨(R u108 Z2145 108),Z6654,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2954 57),(R Z7147 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z663,(R (R Z4860 u8 8) u100 100),Z663,Z663⟩,⟨Z1253,Z6045,Z1253,Z1253⟩,⟨Z2362,(R Z6778 u128 128),Z2362,Z2362⟩,⟨Z3234,(R (R (R Z7269 u10 10) u74 74) u104 104),Z3234,Z3234⟩⟩,⟨⟨Z783,(R Z5134 u56 56),Z783,Z783⟩,⟨Z1501,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1501,Z1501⟩,⟨(R Z2565 u52 52),(R (R Z6901 u10 10) u74 74),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3489,Z7428,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3791,Z7685,(R u65 Z116 65)⟩,⟨(R Z1012 u52 52),(R Z5504 u56 56),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R Z6450 u94 94),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨Z2803,(R (R Z7047 u10 10) u74 74),Z2803,Z2803⟩⟩,⟨⟨Z396,(R (R Z4764 u8 8) u56 56),Z396,Z396⟩,⟨(R u85 Z1178 85),Z5872,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u99 Z2214 99),Z6713,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7178 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z691,Z4910,Z691,Z691⟩,⟨(R Z1357 u74 74),Z6078,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2398,Z6803,Z2398,Z2398⟩,⟨Z3277,Z7301,Z3277,Z3277⟩⟩,⟨⟨Z811,Z5176,Z811,Z811⟩,⟨Z1518,Z6238,Z1518,Z1518⟩,⟨Z2587,Z6922,Z2587,Z2587⟩,⟨Z3563,(R Z7466 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z179,Z3835,(R Z7758 u128 128),Z179⟩,⟨(R u116 Z1033 116),(R Z5639 u56 56),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1937 101),(R Z6512 u94 94),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2857,Z7072,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z544 91),(R Z4787 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1203,Z5969,Z1203,Z1203⟩,⟨Z2276,Z6733,Z2276,Z2276⟩,⟨(R u121 Z3132 121),(R (R Z7203 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z733,Z5056,Z733,Z733⟩,⟨(R u91 Z1388 91),Z6106,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,Z6842,Z2435,Z2435⟩,⟨Z3351,(R Z7343 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z829,(R Z5243 u56 56),Z829,Z829⟩,⟨(R u27 Z1572 27),Z6301,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2682 116),(R Z6945 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3620,Z7507,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z7552,(R u65 Z21 65)⟩,⟨Z926,Z5415,Z926,Z926⟩,⟨Z1627,(R Z6347 u128 128),Z1627,Z1627⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6993 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3891,(R Z7841 u128 128),(R Z295 u69 69)⟩,⟨Z1112,(R Z5747 u56 56),Z1112,Z1112⟩,⟨(R u121 Z2093 121),(R Z6606 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2940 121),Z7115,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,(R (R Z4834 u8 8) u56 56),Z618,Z618⟩,⟨Z1240,(R Z6028 u128 128),Z1240,Z1240⟩,⟨Z2336,(R (R Z6761 u10 10) u74 74),Z2336,Z2336⟩,⟨Z3192,(R (R (R Z7243 u10 10) u74 74) u94 94),Z3192,Z3192⟩⟩,⟨⟨Z768,Z5104,Z768,Z768⟩,⟨(R u91 Z1426 91),(R (R Z6180 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2499 57),Z6885,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3437,(R Z7396 u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,Z7649,(R u65 Z67 65)⟩,⟨(R u91 Z979 91),Z5463,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1735 u38 38),Z6380,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2781,Z7029,Z2781,Z2781⟩⟩,⟨⟨(R Z349 u69 69),Z4671,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1154,(R Z5819 u56 56),Z1154,Z1154⟩,⟨(R u108 Z2157 108),Z6667,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2977 121),Z7160,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4885 u8 8) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6054,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2371,Z6783,Z2371,Z2371⟩,⟨(R Z3258 u128 128),(R (R Z7280 u10 10) u74 74),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z790,Z5142,Z790,Z790⟩,⟨Z1505,(R (R Z6212 u10 10) u74 74),Z1505,Z1505⟩,⟨Z2573,(R (R (R Z6906 u10 10) u74 74) u94 94),Z2573,Z2573⟩,⟨Z3508,(R Z7434 u94 94),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R Z7695 u94 94),(R u65 Z126 65)⟩,⟨Z1018,(R Z5583 u56 56),Z1018,Z1018⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),(R Z6464 u104 104),(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,⟨Z2821,(R (R (R Z7052 u10 10) u74 74) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z404 u104 104),(R Z4769 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1183,Z5930,Z1183,Z1183⟩,⟨(R u108 Z2255 108),Z6717,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3052,(R (R Z7185 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z712,Z4922,Z712,Z712⟩,⟨(R u27 Z1368 27),Z6084,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2407 u39 39),Z6819,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R Z3288 u56 56),Z7310,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z815,(R Z5189 u56 56),Z815,Z815⟩,⟨Z1522,(R Z6264 u104 104),Z1522,Z1522⟩,⟨(R (R Z2618 u35 35) u52 52),Z6929,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,⟨Z3575,Z7477,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3854,(R Z7767 u128 128),(R Z191 u100 100)⟩,⟨(R u85 Z1070 85),Z5661,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1941 101),(R Z6527 u94 94),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u116 Z2892 116),Z7079,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4796 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1223 u56 56),Z5982,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z2290 37),Z6738,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3142 121),(R (R Z7209 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z745,Z5067,Z745,Z745⟩,⟨(R u91 Z1392 91),(R Z6126 u94 94),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2443,(R Z6857 u104 104),Z2443,Z2443⟩,⟨Z3372,(R Z7354 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z859 65),Z5297,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),(R Z6308 u94 94),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2691 116),(R Z6951 u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3637,(R Z7512 u94 94),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3658,(R Z7523 u104 104),(R u1 Z7 1)⟩,⟨Z883,Z5341,Z883,Z883⟩,⟨(R u91 Z1597 91),(R Z6317 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z6958 u128 128),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3866,(R (R Z7807 u104 104) u128 128),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5710 u100 100),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1998 101),(R Z6540 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2921 57),Z7085,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4802 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1229,(R Z5998 u104 104),Z1229,Z1229⟩,⟨(R u101 Z2311 101),Z6746,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3158,(R (R (R Z7227 u10 10) u74 74) u94 94),Z3158,Z3158⟩⟩,⟨⟨Z754,Z5081,Z754,Z754⟩,⟨(R u27 Z1398 27),Z6150,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2451,Z6869,Z2451,Z2451⟩,⟨Z3380,(R Z7361 u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3718,Z7559,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z933,Z5432,Z933,Z933⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6358 u94 94),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7000 u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4015 u8 8),(R Z7852 u128 128),(R (R Z322 u8 8) u39 39)⟩,⟨(R u85 Z1124 85),Z5752,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2109 121),(R Z6618 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2945 121),(R Z7129 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z643,(R (R Z4849 u8 8) u100 100),Z643,Z643⟩,⟨Z1245,(R (R Z6034 u10 10) u74 74),Z1245,Z1245⟩,⟨(R Z2350 u38 38),Z6767,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3209 u94 94),(R (R Z7251 u10 10) u74 74),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z774,Z5116,Z774,Z774⟩,⟨Z1446,(R (R (R Z6190 u10 10) u74 74) u94 94),Z1446,Z1446⟩,⟨Z2547,Z6891,Z2547,Z2547⟩,⟨Z3460,(R Z7403 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R Z7665 u104 104),(R u1 Z89 1)⟩,⟨Z992,(R Z5470 u100 100),Z992,Z992⟩,⟨(R (R Z1761 u97 97) u100 100),Z6390,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨Z2796,(R (R Z7037 u10 10) u74 74),Z2796,Z2796⟩⟩,⟨⟨Z382,(R Z4751 u8 8),Z382,Z382⟩,⟨Z1167,Z5850,Z1167,Z1167⟩,⟨(R (R Z2194 u35 35) u44 44),(R Z6672 u128 128),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u121 Z2982 121),(R Z7166 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z675,(R (R Z4898 u8 8) u56 56),Z675,Z675⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6061,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2379,(R Z6792 u128 128),Z2379,Z2379⟩,⟨Z3265,(R (R (R Z7286 u10 10) u74 74) u128 128),Z3265,Z3265⟩⟩,⟨⟨(R Z802 u8 8),(R Z5150 u100 100),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1511,(R (R Z6223 u10 10) u74 74),Z1511,Z1511⟩,⟨(R u116 Z2580 116),(R (R Z6914 u10 10) u74 74),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3538,Z7448,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z161,Z3820,(R Z7743 u104 104),Z161⟩,⟨Z1026,Z5601,Z1026,Z1026⟩,⟨(R u101 Z1891 101),Z6481,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z7060 u104 104),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4774 u8 8) u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1189 85),Z5958,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2265 108),Z6725,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7192 u10 10) u74 74),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z5005,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u91 Z1380 91),Z6095,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2427,Z6827,Z2427,Z2427⟩,⟨Z3321,(R Z7319 u128 128),Z3321,Z3321⟩⟩,⟨⟨Z821,Z5197,Z821,Z821⟩,⟨(R u27 Z1554 27),Z6286,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 (R u99 Z2630 99) 116),(R Z6935 u94 94),(R u116 (R u99 Z2630 99) 116),(R u116 (R u99 Z2630 99) 116)⟩,⟨Z3599,Z7486,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3668,Z7529,(R u1 Z11 1)⟩,⟨Z901,Z5371,Z901,Z901⟩,⟨Z1616,Z6332,Z1616,Z1616⟩,⟨(R u37 Z2706 37),Z6977,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3876,(R Z7815 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨Z1095,(R Z5721 u56 56),Z1095,Z1095⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z6558,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨(R u121 Z2930 121),Z7092,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4810 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1233,Z6009,Z1233,Z1233⟩,⟨(R u101 Z2320 101),(R (R Z6750 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3173,(R (R Z7233 u10 10) u74 74),Z3173,Z3173⟩⟩,⟨⟨Z759,Z5087,Z759,Z759⟩,⟨(R u27 Z1402 27),(R (R Z6169 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2462 108),Z6875,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3386,(R Z7375 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R Z7566 u128 128),(R u1 Z39 1)⟩,⟨(R u27 Z941 27),Z5443,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6369 u104 104),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2762,(R Z7014 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z332,(R Z4299 u56 56),Z332,Z332⟩,⟨(R u85 Z1131 85),(R Z5771 u100 100),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2134,(R (R Z6626 u104 104) u128 128),Z2134,Z2134⟩,⟨(R u57 Z2950 57),Z7135,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z654,(R Z4856 u8 8),Z654,Z654⟩,⟨Z1250,Z6041,Z1250,Z1250⟩,⟨(R Z2355 u38 38),Z6774,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3225,(R (R (R Z7256 u10 10) u74 74) u128 128),Z3225,Z3225⟩⟩,⟨⟨Z778,Z5125,Z778,Z778⟩,⟨Z1489,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1489,Z1489⟩,⟨Z2559,Z6898,Z2559,Z2559⟩,⟨Z3472,(R Z7410 u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3780,Z7676,(R u1 Z100 1)⟩,⟨Z1003,Z5491,Z1003,Z1003⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),(R Z6397 u128 128),(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨Z2800,(R (R (R Z7042 u10 10) u74 74) u94 94),Z2800,Z2800⟩⟩,⟨⟨Z390,(R Z4755 u8 8),Z390,Z390⟩,⟨(R u85 Z1175 85),(R Z5869 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 (R u99 Z2201 99) 108),Z6702,(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7174 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z685,(R Z4902 u8 8),Z685,Z685⟩,⟨Z1348,(R Z6070 u104 104),Z1348,Z1348⟩,⟨Z2385,(R Z6798 u104 104),Z2385,Z2385⟩,⟨Z3271,(R Z7296 u94 94),Z3271,Z3271⟩⟩,⟨⟨Z807,Z5172,Z807,Z807⟩,⟨Z1515,(R (R (R Z6229 u10 10) u74 74) u128 128),Z1515,Z1515⟩,⟨Z2584,Z6918,Z2584,Z2584⟩,⟨Z3547,(R Z7462 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3825,Z7754,(R Z166 u8 8)⟩,⟨(R u116 Z1030 116),(R Z5616 u100 100),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1901 101),(R Z6496 u94 94),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2854,Z7068,Z2854,Z2854⟩⟩,⟨⟨(R u27 Z524 27),(R Z4782 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1199,(R (R Z5963 u10 10) u74 74),Z1199,Z1199⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z6730 u128 128),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u57 Z3111 57),(R (R Z7199 u10 10) u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z729,Z5040,Z729,Z729⟩,⟨(R u91 Z1384 91),(R (R Z6101 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2432,(R Z6834 u94 94),Z2432,Z2432⟩,⟨Z3340,Z7338,Z3340,Z3340⟩⟩,⟨⟨Z826,(R Z5212 u100 100),Z826,Z826⟩,⟨(R u27 Z1565 27),Z6293,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2677 116),Z6941,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3614,Z7502,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R Z7543 u104 104),(R u1 Z17 1)⟩,⟨Z908,Z5401,Z908,Z908⟩,⟨Z1622,Z6342,Z1622,Z1622⟩,⟨(R u101 Z2729 101),(R Z6982 u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z288,Z3883,Z7835,Z288⟩,⟨Z1109,Z5736,Z1109,Z1109⟩,⟨(R u57 Z2067 57),(R Z6565 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2935 121),(R Z7110 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4822 u8 8) u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1237,Z6022,Z1237,Z1237⟩,⟨Z2330,(R (R (R Z6756 u10 10) u74 74) u104 104),Z2330,Z2330⟩,⟨Z3179,(R (R (R Z7238 u10 10) u74 74) u94 94),Z3179,Z3179⟩⟩,⟨⟨Z764,Z5096,Z764,Z764⟩,⟨(R u91 Z1423 91),(R (R Z6175 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6882 u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3403,Z7386,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3749,(R Z7644 u104 104),(R u65 Z62 65)⟩,⟨(R u91 Z967 91),Z5457,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,Z6377,Z1712,Z1712⟩,⟨(R (R Z2777 u38 38) u56 56),Z7025,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z346,(R (R Z4573 u56 56) u100 100),Z346,Z346⟩,⟨Z1140,(R (R Z5785 u56 56) u100 100),Z1140,Z1140⟩,⟨Z2148,Z6663,Z2148,Z2148⟩,⟨(R u121 Z2973 121),(R Z7150 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4861 u8 8) u100 100),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1254,Z6046,Z1254,Z1254⟩,⟨Z2365,Z6779,Z2365,Z2365⟩,⟨Z3251,(R (R (R Z7270 u10 10) u74 74) u104 104),Z3251,Z3251⟩⟩,⟨⟨Z784,Z5136,Z784,Z784⟩,⟨Z1502,(R (R Z6209 u10 10) u74 74),Z1502,Z1502⟩,⟨(R u116 Z2568 116),(R (R Z6902 u10 10) u74 74),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3491,Z7429,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3792,(R Z7687 u128 128),(R u65 Z117 65)⟩,⟨(R Z1013 u52 52),(R Z5505 u56 56),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6454,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2804,(R (R Z7048 u10 10) u74 74),Z2804,Z2804⟩⟩,⟨⟨(R Z401 u104 104),(R Z4766 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1180,Z5874,Z1180,Z1180⟩,⟨(R u108 Z2250 108),(R (R Z6714 u10 10) u74 74),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z699,Z4914,Z699,Z699⟩,⟨(R (R Z1358 u74 74) u94 94),Z6081,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨(R Z2403 u39 39),Z6804,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3280,Z7304,Z3280,Z3280⟩⟩,⟨⟨Z812,Z5177,Z812,Z812⟩,⟨Z1519,(R Z6250 u94 94),Z1519,Z1519⟩,⟨Z2592,(R Z6924 u104 104),Z2592,Z2592⟩,⟨Z3564,(R (R Z7467 u104 104) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z188,Z3839,Z7760,Z188⟩,⟨(R u116 Z1034 116),(R Z5648 u56 56),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1938 101),(R Z6513 u94 94),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2858,(R Z7074 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z546 91),(R Z4788 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1206,Z5970,Z1206,Z1206⟩,⟨(R u37 Z2278 37),Z6734,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3136 121),(R (R (R Z7204 u10 10) u74 74) u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z739,Z5057,Z739,Z739⟩,⟨(R u91 Z1389 91),Z6110,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2437,Z6843,Z2437,Z2437⟩,⟨Z3352,(R Z7347 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z830,Z5261,Z830,Z830⟩,⟨(R u91 Z1580 91),Z6303,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2684 116),Z6947,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3632,Z7509,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7554,(R u65 Z22 65)⟩,⟨Z927,Z5416,Z927,Z927⟩,⟨Z1629,Z6353,Z1629,Z1629⟩,⟨(R u101 Z2738 101),Z6995,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z296 u69 69),(R Z3979 u8 8),(R Z7842 u128 128),(R Z296 u69 69)⟩,⟨Z1113,(R Z5748 u56 56),Z1113,Z1113⟩,⟨(R u121 Z2096 121),(R Z6608 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2941 121),Z7116,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z621,(R Z4836 u8 8),Z621,Z621⟩,⟨Z1241,Z6029,Z1241,Z1241⟩,⟨Z2339,(R (R Z6762 u10 10) u74 74),Z2339,Z2339⟩,⟨Z3201,(R (R (R Z7245 u10 10) u74 74) u94 94),Z3201,Z3201⟩⟩,⟨⟨Z770,Z5112,Z770,Z770⟩,⟨(R u91 Z1427 91),(R (R Z6185 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2511,Z6886,Z2511,Z2511⟩,⟨Z3441,(R Z7397 u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3755,Z7650,(R u65 Z68 65)⟩,⟨(R u91 Z980 91),(R Z5465 u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1737 u38 38),Z6381,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2784,(R Z7030 u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z350 u69 69),(R Z4713 u56 56),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1155,(R Z5839 u56 56),Z1155,Z1155⟩,⟨Z2160,Z6668,Z2160,Z2160⟩,⟨(R u121 Z2978 121),Z7161,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4886 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6055,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2374,Z6787,Z2374,Z2374⟩,⟨(R Z3259 u128 128),(R (R Z7281 u10 10) u74 74),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z793,(R Z5144 u56 56),Z793,Z793⟩,⟨Z1506,(R (R Z6213 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2574,(R (R Z6907 u10 10) u74 74),Z2574,Z2574⟩,⟨Z3509,(R Z7438 u94 94),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3814,(R Z7718 u94 94),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u116 Z1019 116),Z5587,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1883 37),Z6469,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2824,Z7054,Z2824,Z2824⟩⟩,⟨⟨(R Z405 u104 104),(R Z4770 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1184,Z5953,Z1184,Z1184⟩,⟨(R u108 Z2256 108),Z6719,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7186 u10 10) u74 74),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4933 u56 56),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u27 Z1369 27),Z6090,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2408 u39 39),(R Z6821 u104 104),(R Z2408 u39 39),(R Z2408 u39 39)⟩,⟨(R Z3289 u56 56),(R Z7312 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z817,Z5190,Z817,Z817⟩,⟨Z1524,Z6270,Z1524,Z1524⟩,⟨(R u116 Z2621 116),Z6930,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3577,(R Z7478 u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3858,(R Z7768 u128 128),(R Z192 u100 100)⟩,⟨(R u85 Z1072 85),(R Z5689 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1957 u104 104),(R Z6528 u94 94),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u116 Z2898 116),Z7080,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z560,(R Z4797 u8 8),Z560,Z560⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5985 u94 94),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2291 37),(R Z6740 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3143 121),(R (R Z7210 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z749,(R Z5069 u56 56),Z749,Z749⟩,⟨(R u91 Z1393 91),Z6130,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2444,(R Z6858 u104 104),Z2444,Z2444⟩,⟨Z3373,Z7356,Z3373,Z3373⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5301,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1590 91),Z6309,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6953,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3639,(R Z7516 u94 94),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41627 ok41627)
