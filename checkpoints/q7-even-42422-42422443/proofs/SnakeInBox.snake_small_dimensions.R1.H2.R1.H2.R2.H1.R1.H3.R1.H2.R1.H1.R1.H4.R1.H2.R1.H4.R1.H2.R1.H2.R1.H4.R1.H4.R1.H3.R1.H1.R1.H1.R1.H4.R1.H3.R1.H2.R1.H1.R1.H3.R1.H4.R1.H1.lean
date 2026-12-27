import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s22422 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 806222407751811080) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 8707655914397899292686) (lf 101716168319113) (lf 101716168319113)) (lf 15906611405) (lf 16980549845)) (node (node (lf 927828394321764486) (lf 1112519960179884058) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318524526737) (lf 7305703374689027883040) (lf 97318524526737) (lf 97318524526737)) (lf 6241869851) (lf 3457315)) (node (node (lf 981871590655615122) (lf 107757508788275) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622837) (lf 108863462883376) (lf 16711622837) (lf 16711622837)) (lf 15369789605) (lf 1026927927625547800)) (node (node (lf 106113677910161) (lf 6493947543058389352456) (lf 106113677910161) (lf 106113677910161)) (lf 811075) (lf 68177036656684) (lf 9371657643955939688476))) (node (node (node (lf 11074084997) (lf 74774777298952) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350181) (lf 108861181181966) (lf 33538393350181) (lf 33538393350181)) (lf 130855776862350) (lf 206716307161144)) (node (node (lf 10403111059) (lf 990879885126164512) (lf 10403111059) (lf 10403111059)) (node (lf 434227) (lf 8781541979780278698016) (lf 434227) (lf 434227)) (lf 558497487125119004) (lf 3547567)) (node (node (lf 6241394717) (lf 990900775847247923) (lf 6241394717) (lf 6241394717)) (node (lf 33539064504365) (lf 15838576700) (lf 33539064504365) (lf 33539064504365)) (lf 13208400238163494748198) (lf 774702708455473176)) (node (node (lf 11208532131) (lf 8707601867903835865096) (lf 11208532131) (lf 11208532131)) (lf 56629748359175) (lf 567514583058399310) (lf 1080962877084827676))) (node (node (node (lf 13355786375) (lf 806241099852414990) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 792718202181648410) (lf 26941189316623) (lf 26941189316623)) (lf 7852499029) (lf 68727732019261)) (node (node (lf 5838725143) (lf 90165322604580) (lf 5838725143) (lf 5838725143)) (node (lf 1098979476296319140) (lf 8707655926492527198244) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8523571231) (lf 3441003)) (node (node (lf 2214846479) (lf 129750358917200) (lf 2214846479) (lf 2214846479)) (node (lf 8523358271) (lf 990900775847329862) (lf 8523358271) (lf 8523358271)) (lf 16175112393) (lf 1116987275252531244)) (node (node (lf 8412526040113757855906) (lf 8707754990291166740488) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1477224663142154308) (lf 16175177905) (lf 9371954881531346681884))) (node (node (node (lf 6198790635083801870468) (lf 806232304564568090) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745419407) (lf 1062934181703188506) (lf 11745419407) (lf 11745419407)) (lf 15101255893) (lf 8523735103)) (node (node (lf 10805780631) (lf 135801497845808) (lf 10805780631) (lf 10805780631)) (node (lf 2023615) (lf 990882084149657636) (lf 2023615) (lf 2023615)) (lf 3911169165770642440226) (lf 3441021)) (node (node (lf 855771900802187414) (lf 1071986465699643500) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738222010417) (lf 130856648556636) (lf 35738222010417) (lf 35738222010417)) (lf 8255283307) (lf 1008923973939626070)) (node (node (lf 26940786663461) (lf 7231844330904412749838) (lf 26940786663461) (lf 26940786663461)) (lf 876623) (lf 2056371) (lf 1080987067414741036)))) (node (node (node (node (lf 36286165565446) (lf 720650710592782344) (lf 36286165565446) (lf 36286165565446)) (node (lf 12416589993) (lf 990869989521588238) (lf 12416589993) (lf 12416589993)) (lf 663631) (lf 16443416757)) (node (node (lf 88520417992841) (lf 792721498770374688) (lf 88520417992841) (lf 88520417992841)) (node (lf 106114751766697) (lf 8781442900588476366880) (lf 106114751766697) (lf 106114751766697)) (lf 14832853203) (lf 3522857)) (node (node (lf 1286173) (lf 990899682174271556) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 11811815472) (lf 12416524441) (lf 12416524441)) (lf 15906676933) (lf 1116999920441557020)) (node (node (lf 106113677893777) (lf 8781343808202534502408) (lf 106113677893777) (lf 106113677893777)) (lf 1859779) (lf 139104396091621) (lf 6641602571436743295004))) (node (node (node (lf 1105927) (lf 1062947927477813256) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 9530114062) (lf 59927477755949) (lf 59927477755949)) (lf 6443114574) (lf 8389615723)) (node (node (lf 5704458259) (lf 1071955128343183392) (lf 5704458259) (lf 5704458259)) (node (lf 1482931) (lf 1071944679627030560) (lf 1482931) (lf 1482931)) (lf 139103053717661) (lf 3490121)) (node (node (lf 6241624093) (lf 1062958371697426502) (lf 6241624093) (lf 6241624093)) (node (lf 35738221977629) (lf 8707755023276515573828) (lf 35738221977629) (lf 35738221977629)) (lf 16040911015) (lf 864776900026302492)) (node (node (lf 1859747) (lf 7305703361494888349704) (lf 1859747) (lf 1859747)) (lf 3763523143490421145606) (lf 132507192090799) (lf 9297996768450533867548))) (node (node (node (lf 13356032135) (lf 891811142040076302) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 10335256602) (lf 61026049777679) (lf 61026049777679)) (lf 121510330785989) (lf 14020088513050675347548)) (node (node (lf 14429642899) (lf 990882084149420068) (lf 14429642899) (lf 14429642899)) (node (lf 516147) (lf 990882084149493796) (lf 516147) (lf 516147)) (lf 567506335647252510) (lf 3424627)) (node (node (lf 2080595983) (lf 130849870561360) (lf 2080595983) (lf 2080595983)) (node (lf 8523341855) (lf 8707854103567829532742) (lf 8523341855) (lf 8523341855)) (lf 16712081609) (lf 900818891184865332)) (node (node (lf 8412526040113757855876) (lf 1071931485487497224) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1477224663142137864) (lf 811059) (lf 8412490003615593103390))) (node (node (node (lf 7379454317793767399558) (lf 806241100657721370) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040452239) (lf 8781641055673546145818) (lf 16040452239) (lf 16040452239)) (lf 16711950549) (lf 140204511772862)) (node (node (lf 12416458905) (lf 12013928496) (lf 12416458905) (lf 12416458905)) (node (lf 3825639465) (lf 8707854084876131860516) (lf 3825639465) (lf 3825639465)) (lf 1876069) (lf 107213659177000)) (node (node (lf 35736342749209) (lf 15973376110) (lf 35736342749209) (lf 35736342749209)) (lf 106115691323553) (lf 16040960235) (lf 131956697333860)) (node (node (lf 31339370061833) (lf 87970459942926) (lf 31339370061833) (lf 31339370061833)) (lf 1679555) (lf 9224480056518695862450) (lf 9297996781644673400884)))) (node (node (node (node (lf 1597573) (lf 1112479277041090568) (lf 1597573) (lf 1597573)) (node (lf 12550791341) (lf 8117450176030667472910) (lf 12550791341) (lf 12550791341)) (lf 7449731143) (lf 974951)) (node (node (lf 87970662170760) (lf 882803943993278496) (lf 87970662170760) (lf 87970662170760)) (node (lf 106114751733905) (lf 1062937480237908000) (lf 106114751733905) (lf 106114751733905)) (lf 16846119067) (lf 3473719)) (node (node (lf 4093878299) (lf 1112519962998456388) (lf 4093878299) (lf 4093878299)) (node (lf 11585104751532957909018) (lf 130853695766576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15369543845) (lf 131954482970668)) (node (node (lf 8265006124671624773784) (lf 8707583853505326350344) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 54980413792322) (lf 9298240007368016167084) (lf 9150359765465805717532))) (node (node (node (lf 1543626759) (lf 9127223304) (lf 1543626759) (lf 1543626759)) (node (lf 7315234853) (lf 8781713106670514438158) (lf 7315234853) (lf 7315234853)) (lf 14430150867) (lf 16980599019)) (node (node (lf 46181367611410) (lf 10738393120) (lf 46181367611410) (lf 46181367611410)) (node (lf 1482805) (lf 120957017227296) (lf 1482805) (lf 1482805)) (lf 9298167940976811278492) (lf 3514795)) (node (node (lf 14765236378) (lf 13288128563) (lf 14765236378) (lf 14765236378)) (node (lf 68723570810925) (lf 1071964470836330564) (lf 68723570810925) (lf 68723570810925)) (lf 16175128805) (lf 963857191340261406)) (node (node (lf 55528894308389) (lf 96766150443016) (lf 55528894308389) (lf 55528894308389)) (lf 8486430125394151096454) (lf 9372026984762366017710) (lf 1080980469271134236))) (node (node (node (lf 40134926082057) (lf 135799216144398) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702695) (lf 8781532969282489057306) (lf 11879702695) (lf 11879702695)) (lf 134705007206597) (lf 139104664527069)) (node (node (lf 1253401) (lf 11006271524) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 882795692287361060) (lf 1515699) (lf 1515699)) (lf 6510321697) (lf 3424633)) (node (node (lf 88521357615255) (lf 974928) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114341567) (lf 1062970465587003472) (lf 17114341567) (lf 17114341567)) (lf 1117024664420122792) (lf 1135006071808557108)) (node (node (lf 6912598055) (lf 8781713103371979554824) (lf 6912598055) (lf 6912598055)) (lf 1646791) (lf 2007267) (lf 1080962878158569516))) (node (node (node (lf 42884040613894) (lf 891811142845382682) (lf 42884040613894) (lf 42884040613894)) (node (lf 1450033) (lf 6493992592248802672672) (lf 1450033) (lf 1450033)) (lf 1117015867253227720) (lf 3424519)) (node (node (lf 405340461017030674) (lf 108856349261875) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 4362543129) (lf 130852890460196) (lf 4362543129) (lf 4362543129)) (lf 64328745918533) (lf 123158389719136)) (node (node (lf 53330676293657) (lf 7231763262812585050120) (lf 53330676293657) (lf 53330676293657)) (lf 106115624272032) (lf 16040943843) (lf 6346382606463792283672)) (node (node (lf 10920724719606218129416) (lf 7305649321597894688782) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1794255) (lf 8121131061) (lf 1135039059975962682)))) (node (node (node (node (lf 1335443) (lf 882803942382665736) (lf 1335443) (lf 1335443)) (node (lf 128655344124076) (lf 891790796914212878) (lf 128655344124076) (lf 128655344124076)) (lf 7449731087) (lf 2023655)) (node (node (lf 1204243) (lf 87966299349024) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 8781532972581023940640) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 68725987057749) (lf 3522875)) (node (node (lf 270365) (lf 108857020432435) (lf 270365) (lf 270365)) (node (lf 35738222026805) (lf 13288128572) (lf 35738222026805) (lf 35738222026805)) (lf 9003074083391570215076) (lf 1135014321366990912)) (node (node (lf 1335331) (lf 7231862342004387381256) (lf 1335331) (lf 1335331)) (lf 8412634141899923931268) (lf 9298240007367613317292) (lf 6862999529118679597084))) (node (node (node (lf 79187223900077411688054791) (lf 806232303759261710) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15906218149) (lf 720660608143589402) (lf 15906218149) (lf 15906218149)) (lf 1744981) (lf 17114816699)) (node (node (lf 2080579607) (lf 882795691481915428) (lf 2080579607) (lf 2080579607)) (node (lf 4094074917) (lf 792723698397610020) (lf 4094074917) (lf 4094074917)) (lf 6510305311) (lf 3359079)) (node (node (lf 2214846491) (lf 120952453726259) (lf 2214846491) (lf 2214846491)) (node (lf 4575080794194715181084) (lf 120959433146436) (lf 4575080794194715181084) (lf 4575080794194715181084)) (lf 16175128777) (lf 131952670801960)) (node (node (lf 450388552992464930) (lf 8117450172732132589576) (lf 450388552992464930) (lf 450388552992464930)) (lf 44535120453701) (lf 9372022478413690945710) (lf 9371909845535072895004))) (node (node (node (lf 39585103151113) (lf 1071955127135223822) (lf 39585103151113) (lf 39585103151113)) (node (lf 97318524477583) (lf 8707755000186771390490) (lf 97318524477583) (lf 97318524477583)) (lf 12618104419007622332438) (lf 139105000063196)) (node (node (lf 3825475609) (lf 891811144321777712) (lf 3825475609) (lf 3825475609)) (node (lf 1564851) (lf 8117459195324550135844) (lf 1564851) (lf 1564851)) (lf 15101304993) (lf 3539321)) (node (node (lf 105014166282383) (lf 14764703795) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819226783) (lf 15838576720) (lf 12819226783) (lf 12819226783)) (lf 1117024664285675688) (lf 1135009370343440442)) (node (node (lf 15503581351) (lf 8117261024846317568014) (lf 15503581351) (lf 15503581351)) (lf 13490495625) (lf 2023651) (lf 1080966176693501996))) (node (node (node (lf 113810124972175) (lf 135800021450778) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941122248744) (lf 8707601881097975398432) (lf 26941122248744) (lf 26941122248744)) (lf 1117015867253129368) (lf 3473689)) (node (node (lf 102815008792731) (lf 1466428) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639513) (lf 882802289357127728) (lf 8120639513) (lf 8120639513)) (lf 13134604257418382426148) (lf 16107724944)) (node (node (lf 432380750814494744) (lf 8707502788712033533960) (lf 432380750814494744) (lf 432380750814494744)) (lf 1597507) (lf 2056427) (lf 6346391615862070296604)) (node (node (lf 11879653543) (lf 90169483231246) (lf 11879653543) (lf 11879653543)) (lf 1925339) (lf 16712114405) (lf 16576544819))))) (node (node (node (node (node (lf 286727) (lf 639585921863368712) (lf 286727) (lf 286727)) (node (lf 12416524453) (lf 96766553096206) (lf 12416524453) (lf 12416524453)) (lf 129757137707204) (lf 16980549813)) (node (node (lf 927837190414786694) (lf 10335182874) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030849709) (lf 792721500716531744) (lf 132503030849709) (lf 132503030849709)) (lf 745555) (lf 3375401)) (node (node (lf 981886983952629915) (lf 107764152664132) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526441) (lf 990888681219424304) (lf 12953526441) (lf 12953526441)) (lf 130307497681093) (lf 878300893853155356)) (node (node (lf 123705863954577) (lf 693629113432489992) (lf 123705863954577) (lf 123705863954577)) (lf 1614019) (lf 558506284292014124) (lf 6346436651858344083484))) (node (node (node (lf 13221568645) (lf 135798813491208) (lf 13221568645) (lf 13221568645)) (node (lf 3288703013) (lf 990869989521752078) (lf 3288703013) (lf 3288703013)) (lf 52781994590280) (lf 2040053)) (node (node (lf 14161240211) (lf 990890335050367008) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 108862389141536) (lf 483379) (lf 483379)) (lf 558499136593887260) (lf 3375433)) (node (node (lf 51131384602653) (lf 990900781685899334) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860085) (lf 15972810812) (lf 68723570860085) (lf 68723570860085)) (lf 16040911075) (lf 900803498022076440)) (node (node (lf 1351843) (lf 8781388844198808289288) (lf 1351843) (lf 1351843)) (lf 3763523143490488295490) (lf 499957839600140334) (lf 9150395794262824747036))) (node (node (node (lf 11208351879) (lf 78069352521742) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 96767358402586) (lf 61026184060967) (lf 61026184060967)) (lf 7852433477) (lf 68727731888189)) (node (node (lf 10671562903) (lf 98417297195044) (lf 10671562903) (lf 10671562903)) (node (lf 134152566751396) (lf 96768029491236) (lf 134152566751396) (lf 134152566751396)) (lf 8523538463) (lf 3482023)) (node (node (lf 4228128799) (lf 135805524607056) (lf 4228128799) (lf 4228128799)) (node (lf 4228341791) (lf 1062958370958999622) (lf 4228341791) (lf 4228341791)) (lf 16175112361) (lf 1135001673762045996)) (node (node (lf 8412490009117514285188) (lf 108860778528776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12101424440460528091144) (lf 132507124990128) (lf 1135039057962696732))) (node (node (node (lf 7379382255801213173892) (lf 738675004706947098) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 1071941381092147226) (lf 16040452263) (lf 16040452263)) (lf 16711868629) (lf 140204578824383)) (node (node (lf 10268893321) (lf 990888681219186736) (lf 10268893321) (lf 10268893321)) (node (lf 2023575) (lf 1062939679261327396) (lf 2023575) (lf 2023575)) (lf 15504023779) (lf 3539325)) (node (node (lf 855771900802154638) (lf 1112519965682810988) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738221944865) (lf 130857722298476) (lf 35738221944865) (lf 35738221944865)) (lf 7449960547) (lf 1144031962760986710)) (node (node (lf 26940786663433) (lf 720654011073822734) (lf 26940786663433) (lf 26940786663433)) (lf 876635) (lf 1859795) (lf 1135039059036438572)))) (node (node (node (node (lf 1106053) (lf 806232303356608520) (lf 1106053) (lf 1106053)) (node (lf 11879653513) (lf 9529950222) (lf 11879653513) (lf 11879653513)) (lf 7449747535) (lf 9298276040562678857908)) (node (node (lf 97316511015049) (lf 806241101060374560) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318390276241) (lf 96767761055776) (lf 97318390276241) (lf 97318390276241)) (lf 16846135515) (lf 3359023)) (node (node (lf 2214830107) (lf 1062957276212330564) (lf 2214830107) (lf 2214830107)) (node (lf 9150449853405299277976) (lf 120958090969136) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15906676901) (lf 954870333990141982)) (node (node (lf 123705863938193) (lf 84671522357256) (lf 123705863938193) (lf 123705863938193)) (lf 1613893) (lf 139104396091565) (lf 7084324429206577840156))) (node (node (node (lf 1006706695) (lf 1071931485487259656) (lf 1006706695) (lf 1006706695)) (node (lf 7315267629) (lf 8707854072781503954958) (lf 7315267629) (lf 7315267629)) (lf 6443114568) (lf 8389615707)) (node (node (lf 5704687635) (lf 1071944680231256096) (lf 5704687635) (lf 5704687635)) (node (lf 1532083) (lf 10738073632) (lf 1532083) (lf 1532083)) (lf 9298167940976811344076) (lf 3539273)) (node (node (lf 6241624093) (lf 1112518863621029958) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311925) (lf 108864805060676) (lf 68723839311925) (lf 68723839311925)) (lf 15503777959) (lf 900805697045331996)) (node (node (lf 1351717) (lf 792708306576998408) (lf 1351717) (lf 1351717)) (lf 127008023060679) (lf 132507192058031) (lf 9298023790048298139676))) (node (node (node (lf 7305658333200028598407) (lf 78070694699022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61027123585039) (lf 7305793443383040573466) (lf 61027123585039) (lf 61027123585039)) (lf 14832804037) (lf 14020088513050675347516)) (node (node (lf 14429708439) (lf 1062947929356861476) (lf 14429708439) (lf 14429708439)) (node (lf 417831) (lf 1062939679261163556) (lf 417831) (lf 417831)) (lf 567503036843933726) (lf 3473779)) (node (node (lf 2080563215) (lf 135805658841168) (lf 2080563215) (lf 2080563215)) (node (lf 12953575611) (lf 120959567364166) (lf 12953575611) (lf 12953575611)) (lf 16712081577) (lf 1026919680751468596)) (node (node (lf 1368103) (lf 9127460872) (lf 1368103) (lf 1368103)) (lf 13490512069) (lf 111830139851395718072385586) (lf 1080958479172468766))) (node (node (node (lf 7379454317793767399556) (lf 84666422288410) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403384938639) (lf 120956614574106) (lf 131403384938639) (lf 131403384938639)) (lf 15101239449) (lf 3514795)) (node (node (lf 12416393353) (lf 16577331248) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 8781641061171104284708) (lf 3825639449) (lf 3825639449)) (lf 59930162520133) (lf 107213927612460)) (node (node (lf 53328528793625) (lf 5682236760618164142088) (lf 53328528793625) (lf 53328528793625)) (lf 106115288670369) (lf 15906726115) (lf 131956831551590)) (node (node (lf 10920724719606218145828) (lf 6493992582353198022670) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1794253) (lf 2007157) (lf 9298023803242437673012)))) (node (node (node (node (lf 1204359) (lf 806241099449761800) (lf 1204359) (lf 1204359)) (node (lf 12550774947) (lf 8707745986390446866446) (lf 12550774947) (lf 12550774947)) (lf 5302181903) (lf 974935)) (node (node (lf 96766755192968) (lf 882793495881351200) (lf 96766755192968) (lf 96766755192968)) (node (lf 7084346957107568115856) (lf 1071944679626866720) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1126020867820241050) (lf 3506487)) (node (node (lf 6241361947) (lf 13153894451) (lf 6241361947) (lf 6241361947)) (node (lf 12819325083) (lf 891820483057057852) (lf 12819325083) (lf 12819325083)) (lf 134706081079493) (lf 954870335466537012)) (node (node (lf 8265006124671624773776) (lf 8781370829800298774536) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 54981219098690) (lf 8855504637150434525356) (lf 9297933718055750565916))) (node (node (node (lf 2617368583) (lf 12013600776) (lf 2617368583) (lf 2617368583)) (node (lf 7315365933) (lf 129751902421006) (lf 7315365933) (lf 7315365933)) (lf 14295916691) (lf 16980599003)) (node (node (lf 46182978256914) (lf 792723697793630244) (lf 46182978256914) (lf 46182978256914)) (node (lf 33538930286629) (lf 8781713116566119088160) (lf 33538930286629) (lf 33538930286629)) (lf 9298154428528259072156) (lf 3375461)) (node (node (lf 14765260957) (lf 13289021510) (lf 14765260957) (lf 14765260957)) (node (lf 2361457992901419434012) (lf 13153992772) (lf 2361457992901419434012) (lf 2361457992901419434012)) (lf 16711999717) (lf 1008893187614048286)) (node (node (lf 234211372563734562) (lf 882780298319200264) (lf 234211372563734562) (lf 234211372563734562)) (lf 8486466154191170060422) (lf 8855513644349823500462) (lf 9150539909450900865052))) (node (node (node (lf 21991843241990) (lf 990869989521514510) (lf 21991843241990) (lf 21991843241990)) (node (lf 12819243183) (lf 107762474844186) (lf 12819243183) (lf 12819243183)) (lf 1098999269653364932) (lf 1139548161054703836)) (node (node (lf 2214797335) (lf 11006828580) (lf 2214797335) (lf 2214797335)) (node (lf 1564857) (lf 8707745998485074772004) (lf 1564857) (lf 1564857)) (lf 6510223393) (lf 3449251)) (node (node (lf 88521357615247) (lf 2023504) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325103) (lf 1071977664975962192) (lf 12819325103) (lf 12819325103)) (lf 1080990369708572840) (lf 1144013271063314484)) (node (node (lf 11745435815) (lf 129751499767816) (lf 11745435815) (lf 11745435815)) (lf 13490512009) (lf 2007251) (lf 9297969755648862617644))) (node (node (node (lf 42884040736783) (lf 84667764465690) (lf 42884040736783) (lf 42884040736783)) (node (lf 35737416622121) (lf 7231862355198526914592) (lf 35737416622121) (lf 35737416622121)) (lf 1008923978503880856) (lf 3375385)) (node (node (lf 405355854314045467) (lf 108863664209980) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 8120705081) (lf 882802288551755824) (lf 8120705081) (lf 8120705081)) (lf 64328745918501) (lf 125357412974692)) (node (node (lf 288248520107065368) (lf 7305550239107557474312) (lf 288248520107065368) (lf 288248520107065368)) (lf 106115624206496) (lf 16846282987) (lf 8264843990133075312664)) (node (node (lf 92919941079177) (lf 738668409583337486) (lf 92919941079177) (lf 92919941079177)) (lf 1925327) (lf 8389566565) (lf 1135039060378615872)))) (node (node (node (node (lf 1597587) (lf 891811141637423112) (lf 1597587) (lf 1597587)) (node (lf 128655344107682) (lf 8117459183229922230286) (lf 128655344107682) (lf 128655344107682)) (lf 16040714439) (lf 2023639)) (node (node (lf 188435) (lf 98417028759584) (lf 188435) (lf 188435)) (node (lf 8855301943827497287824) (lf 107762877497376) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 68725987057693) (lf 3375425)) (node (node (lf 4093911069) (lf 108863664291910) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026797) (lf 655420) (lf 35738222026797) (lf 35738222026797)) (lf 1892455) (lf 131956428505155)) (node (node (lf 2617548835) (lf 7305649318299359805448) (lf 2617548835) (lf 2617548835)) (lf 8412670170696942895236) (lf 1957999) (lf 7084360458003596869660))) (node (node (node (lf 9597689991) (lf 1112477078420455438) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577765) (lf 87971265249306) (lf 130304007577765) (lf 130304007577765)) (lf 6241820755) (lf 16846119099)) (node (node (lf 1677910023) (lf 882803944261713956) (lf 1677910023) (lf 1677910023)) (node (lf 134702591025317) (lf 7231916400593078714404) (lf 134702591025317) (lf 134702591025317)) (lf 8523620439) (lf 3408231)) (node (node (lf 18144022421519) (lf 135804450734160) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592315) (lf 8781713136357328388164) (lf 4362592315) (lf 4362592315)) (lf 16175128745) (lf 810742500590780460)) (node (node (lf 450388552992489509) (lf 8707745983091911983112) (lf 450388552992489509) (lf 450388552992489509)) (lf 40136939708425) (lf 16175194349) (lf 8412724189696705167388))) (node (node (node (lf 92918464454791) (lf 9529876494) (lf 92918464454791) (lf 92918464454791)) (node (lf 105015240155279) (lf 8781541976481743814682) (lf 105015240155279) (lf 105015240155279)) (lf 14430134471) (lf 1139548161054703836)) (node (node (lf 3825410057) (lf 1112497971423395888) (lf 3825410057) (lf 3825410057)) (node (lf 1466535) (lf 8707755005684329529380) (lf 1466535) (lf 1466535)) (lf 15101296800) (lf 3375485)) (node (node (lf 87421577519247) (lf 14765416540) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 15972810832) (lf 17114325167) (lf 17114325167)) (lf 1925227) (lf 131954281414720)) (node (node (lf 15503515783) (lf 84671925010446) (lf 15503515783) (lf 15503515783)) (lf 13490495625) (lf 2023635) (lf 9297996777246626889772))) (node (node (node (lf 113811198713999) (lf 990890334647713818) (lf 113811198713999) (lf 113811198713999)) (node (lf 35187660800044) (lf 8781388857392947822624) (lf 35187660800044) (lf 35187660800044)) (lf 1117015867118911640) (lf 3490073)) (node (node (lf 102815008776339) (lf 2023484) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 107763951239216) (lf 12953526453) (lf 12953526453)) (lf 13134604253569890156580) (lf 136352529252472)) (node (node (lf 432380750814478360) (lf 8781289765007005958152) (lf 432380750814478360) (lf 432380750814478360)) (lf 565315) (lf 1941613) (lf 7895918118056491204636)) (node (node (lf 11342766217) (lf 7305703364793423233038) (lf 11342766217) (lf 11342766217)) (lf 1053962173398220994) (lf 16712114389) (lf 12013461584))))) (node (node (node (node (node (lf 548871) (lf 1112467182413004808) (lf 548871) (lf 548871)) (node (lf 11342749833) (lf 882783596854083598) (lf 11342749833) (lf 11342749833)) (lf 1695823) (lf 16443547861)) (node (node (lf 927837191354318991) (lf 10335739930) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 106114751783081) (lf 8117360113933724549152) (lf 106114751783081) (lf 106114751783081)) (lf 1007707) (lf 3408169)) (node (node (lf 981886983818403986) (lf 107760126132292) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526425) (lf 1062946276331094064) (lf 12953526425) (lf 12953526425)) (lf 130307497681061) (lf 954870333855924252)) (node (node (lf 88521223381137) (lf 693629114774667272) (lf 88521223381137) (lf 88521223381137)) (lf 1630403) (lf 68177036607532) (lf 7379454319987958022172))) (node (node (node (lf 13221798021) (lf 990890333439754248) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 1062927584633421838) (lf 59926672416805) (lf 59926672416805)) (lf 52781994590280) (lf 2039993)) (node (node (lf 945853788618670227) (lf 1062947929088426016) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 417827) (lf 990879885126402080) (lf 417827) (lf 417827)) (lf 121510733455517) (lf 3408201)) (node (node (lf 499741) (lf 1062958370958917683) (lf 499741) (lf 499741)) (node (lf 68723570860077) (lf 891820483728162884) (lf 68723570860077) (lf 68723570860077)) (lf 15504007367) (lf 783712106733486108)) (node (node (lf 15235063971) (lf 90169080578056) (lf 15235063971) (lf 15235063971)) (lf 3173191301036161646598) (lf 567514583058202670) (lf 9297969746852769595420))) (node (node (node (lf 13355835527) (lf 98415820636174) (lf 13355835527) (lf 13355835527)) (node (lf 34637904994319) (lf 882790193923850266) (lf 34637904994319) (lf 34637904994319)) (lf 14832804051) (lf 68727329366077)) (node (node (lf 14429659287) (lf 90167940087844) (lf 14429659287) (lf 14429659287)) (node (lf 466995) (lf 882795691481989156) (lf 466995) (lf 466995)) (lf 567506335647318094) (lf 3359091)) (node (node (lf 17044242358287) (lf 130849266335795) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 1071965570347958342) (lf 4228243487) (lf 4228243487)) (lf 16711983305) (lf 837768496401563700)) (node (node (lf 8412526037914533249156) (lf 990866690986868744) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1477220814650114056) (lf 958515) (lf 1144046257217454108))) (node (node (node (lf 7379454313395251101828) (lf 806234503587856410) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226767) (lf 10335420442) (lf 12819226767) (lf 12819226767)) (lf 14430150809) (lf 140204511772910)) (node (node (lf 101715631349897) (lf 1062947930162167856) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361316282518) (lf 1071946878650286116) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15772459235) (lf 3383707)) (node (node (lf 855771350710796430) (lf 15839158380) (lf 855771350710796430) (lf 855771350710796430)) (lf 11806208975238779568160) (lf 8255299691) (lf 131956428898400)) (node (node (lf 31339370061861) (lf 8707583856803861233678) (lf 31339370061861) (lf 31339370061861)) (lf 58280156708930) (lf 1859763) (lf 1144046258291195948)))) (node (node (node (node (lf 1204357) (lf 738665109102297096) (lf 1204357) (lf 1204357)) (node (lf 12416524425) (lf 7305793436785970806798) (lf 12416524425) (lf 12416524425)) (lf 5436465167) (lf 991351)) (node (node (lf 97317584773263) (lf 87964957171744) (lf 97317584773263) (lf 97317584773263)) (node (lf 132504104607917) (lf 882793492458733600) (lf 132504104607917) (lf 132504104607917)) (lf 14832853147) (lf 3359031)) (node (node (lf 2214830107) (lf 1112518863486812228) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 8781713125362212110384) (lf 1531963) (lf 1531963)) (lf 16443547845) (lf 131951999082526)) (node (node (lf 106113677861009) (lf 7231844327605877866504) (lf 106113677861009) (lf 106113677861009)) (lf 55531042054213) (lf 139104127590573) (lf 7379472334386467536924))) (node (node (node (lf 2617319431) (lf 1071955126732570632) (lf 2617319431) (lf 2617319431)) (node (lf 4094009381) (lf 8781641049076476379150) (lf 4094009381) (lf 4094009381)) (lf 6107603027) (lf 8389615675)) (node (node (lf 5704687641) (lf 10737836064) (lf 5704687641) (lf 5704687641)) (node (lf 1466531) (lf 8707854082677108604960) (lf 1466531) (lf 1466531)) (lf 8265136760400524181660) (lf 3408215)) (node (node (lf 121506840682651) (lf 1071965570347876403) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311917) (lf 990899676335702084) (lf 68723839311917) (lf 68723839311917)) (lf 131407143297191) (lf 131951865495580)) (node (node (lf 29139809902627) (lf 8707655911099364409352) (lf 29139809902627) (lf 29139809902627)) (lf 8486466157489772093634) (lf 132507191861423) (lf 8265042150715703230492))) (node (node (node (lf 1122313) (lf 98415820800014) (lf 1122313) (lf 1122313)) (node (lf 11142112670088899641358) (lf 882790194729222170) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 16443482325) (lf 14020088513050675216444)) (node (node (lf 14429642887) (lf 1071946878650048548) (lf 14429642887) (lf 14429642887)) (node (lf 417815) (lf 11006345252) (lf 417815) (lf 417815)) (lf 1843297) (lf 3539315)) (node (node (lf 4228112399) (lf 655411) (lf 4228112399) (lf 4228112399)) (node (lf 12953575599) (lf 129755660517446) (lf 12953575599) (lf 12953575599)) (lf 16174882985) (lf 1035926880006225972)) (node (node (lf 3154452519) (lf 8781641045777941495816) (lf 3154452519) (lf 3154452519)) (lf 13490512069) (lf 2023669) (lf 6862999537914772619308))) (node (node (node (lf 1171471) (lf 98416625942554) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 129752707727386) (lf 131404458745999) (lf 131404458745999)) (lf 16711852233) (lf 3358983)) (node (node (lf 828750302635278472) (lf 107764152565820) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639541) (lf 120957285662756) (lf 8120639541) (lf 8120639541)) (lf 59930162520101) (lf 107215269789760)) (node (node (lf 53330676293663) (lf 5903597689503081414664) (lf 53330676293663) (lf 53330676293663)) (lf 869299194036617376) (lf 16846266603) (lf 136355549151352)) (node (node (lf 10920688686960707141640) (lf 738668408241160206) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1925325) (lf 8389599349) (lf 1135039059573309492)))) (node (node (node (node (lf 1335431) (lf 74770817638408) (lf 1335431) (lf 1335431)) (node (lf 102266259734690) (lf 8781532962685419290638) (lf 102266259734690) (lf 102266259734690)) (lf 909391) (lf 2040055)) (node (node (lf 96767761850510) (lf 891811143248035872) (lf 96767761850510) (lf 96767761850510)) (node (lf 8855301943827497320616) (lf 10737909792) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1810525) (lf 3522871)) (node (node (lf 4093878299) (lf 13154803780) (lf 4093878299) (lf 4093878299)) (node (lf 16845856923) (lf 13153894460) (lf 16845856923) (lf 16845856923)) (lf 134706081079461) (lf 954870336271843392)) (node (node (lf 8265006124671624741008) (lf 87970057289736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 8412670172896167502018) (lf 9298240007368015970476) (lf 9371720694350722990108))) (node (node (node (lf 4764852231) (lf 16577003528) (lf 4764852231) (lf 4764852231)) (node (lf 11879686309) (lf 130851414065166) (lf 11879686309) (lf 11879686309)) (lf 14430134419) (lf 16980598971)) (node (node (lf 46182978256920) (lf 90163980427300) (lf 46182978256920) (lf 46182978256920)) (node (lf 4094107701) (lf 129753110380576) (lf 4094107701) (lf 4094107701)) (lf 9298167940976408625308) (lf 3391845)) (node (node (lf 1302559) (lf 13288529990) (lf 1302559) (lf 1302559)) (node (lf 4575080794195117834268) (lf 8707854102468317904964) (lf 4575080794195117834268) (lf 4575080794195117834268)) (lf 15504023721) (lf 1144001176435408926)) (node (node (lf 450384154677518370) (lf 9127297032) (lf 450384154677518370) (lf 450384154677518370)) (lf 8486466157489704943750) (lf 9372026984762365821102) (lf 9298113862040845713436))) (node (node (node (lf 39584029286406) (lf 990890333842407438) (lf 39584029286406) (lf 39584029286406)) (node (lf 11879702671) (lf 891797393983979546) (lf 11879702671) (lf 11879702671)) (lf 1761367) (lf 139105000128748)) (node (node (lf 1677910025) (lf 96761050193968) (lf 1677910025) (lf 1677910025)) (node (lf 1515687) (lf 107763145932836) (lf 1515687) (lf 1515687)) (lf 53332555735073) (lf 3473785)) (node (node (lf 105014166282395) (lf 1071977669606621276) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325087) (lf 14764703824) (lf 12819325087) (lf 12819325087)) (lf 1117019166727536808) (lf 864793392700719162)) (node (node (lf 15503532199) (lf 130851011411976) (lf 15503532199) (lf 15503532199)) (lf 13490512009) (lf 2007219) (lf 9371756731943835041836))) (node (node (node (lf 87420906365063) (lf 98416626106394) (lf 87420906365063) (lf 87420906365063)) (node (lf 288257317273960488) (lf 7305649331493499338784) (lf 288257317273960488) (lf 288257317273960488)) (lf 1117015867253227672) (lf 3408153)) (node (node (lf 405355854179819538) (lf 120952453562419) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 3825541145) (lf 1062946276330930224) (lf 3825541145) (lf 3825541145)) (lf 59930162274341) (lf 126456924602470)) (node (node (lf 432363708182921240) (lf 639585919246123016) (lf 432363708182921240) (lf 432363708182921240)) (lf 869299194036617376) (lf 1958123) (lf 6346391613663047041048)) (node (node (lf 11342766245) (lf 8117306060842591354894) (lf 11342766245) (lf 11342766245)) (lf 1794243) (lf 8389566549) (lf 135798813253640)))) (node (node (node (node (lf 1597603) (lf 74772159815688) (lf 1597603) (lf 1597603)) (node (lf 128655344124066) (lf 8707754993589701623822) (lf 128655344124066) (lf 128655344124066)) (lf 13893165199) (lf 206716307161204)) (node (node (lf 221203) (lf 87968916832288) (lf 221203) (lf 221203)) (node (lf 8855301943827363070096) (lf 891800692518862880) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 432396697558745116) (lf 3440961)) (node (node (lf 6241394717) (lf 108859637760070) (lf 6241394717) (lf 6241394717)) (node (lf 35738222026781) (lf 1062970465587003452) (lf 35738222026781) (lf 35738222026781)) (lf 61029808365639) (lf 702645114417414168)) (node (node (lf 6644080675) (lf 738665111048454152) (lf 6644080675) (lf 6644080675)) (lf 8412670172895966150788) (lf 69826438324327) (lf 7379508363183486566428))) (node (node (node (lf 10134560903) (lf 738668407637180430) (lf 10134560903) (lf 10134560903)) (node (lf 129754184655012) (lf 738675006653104154) (lf 129754184655012) (lf 129754184655012)) (lf 5704933445) (lf 2072701)) (node (node (lf 5838675991) (lf 882795694904606756) (lf 5838675991) (lf 5838675991)) (node (lf 101167217918116) (lf 7305703376888051138596) (lf 101167217918116) (lf 101167217918116)) (lf 6510272543) (lf 3457383)) (node (node (lf 2214846487) (lf 129749620490291) (lf 2214846487) (lf 2214846487)) (node (lf 4362592303) (lf 129755526299716) (lf 4362592303) (lf 4362592303)) (lf 16711999657) (lf 864785696119324716)) (node (node (lf 125906229502117) (lf 107761266884616) (lf 125906229502117) (lf 125906229502117)) (lf 44535120453641) (lf 132507192107185) (lf 1080987066340999196))) (node (node (node (lf 92918464454789) (lf 12013649934) (lf 92918464454789) (lf 92918464454789)) (node (lf 131404458762415) (lf 108861986488346) (lf 131404458762415) (lf 131404458762415)) (lf 14430036119) (lf 139104597410012)) (node (node (lf 10330428900450345598984) (lf 96762392371248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466519) (lf 8781541981979301953572) (lf 1466519) (lf 1466519)) (lf 6913040483) (lf 3391869)) (node (node (lf 105014032031887) (lf 14764925020) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 8781713149551467921500) (lf 17114325151) (lf 17114325151)) (lf 7449976939) (lf 1135012668878323776)) (node (node (lf 8486285992611741450374) (lf 6051252710184853962766) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1646729) (lf 2023603) (lf 1080969475228434476))) (node (node (node (lf 113811198828687) (lf 1062947928685772826) (lf 113811198828687) (lf 113811198828687)) (node (lf 35187660783656) (lf 90170691190816) (lf 35187660783656) (lf 35187660783656)) (lf 1794139) (lf 3440927)) (node (node (lf 120409073868947) (lf 891820490371940420) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622761) (lf 891809488611885104) (lf 12416622761) (lf 12416622761)) (lf 15906676963) (lf 878287699444989976)) (node (node (lf 88521357631633) (lf 78074452492296) (lf 88521357631633) (lf 88521357631633)) (lf 581699) (lf 68726792478821) (lf 8264852999531353325596)) (node (node (lf 97318121808009) (lf 792711605111881742) (lf 97318121808009) (lf 97318121808009)) (lf 14832738501) (lf 16712114357) (lf 135804450734131))))) (node (node (node (node (node (lf 286739) (lf 806229004821676040) (lf 286739) (lf 286739)) (node (lf 101716705222793) (lf 891790796243042318) (lf 101716705222793) (lf 101716705222793)) (lf 5436465223) (lf 16443547829)) (node (node (lf 927837191354310790) (lf 738678303241830432) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132503030849705) (lf 8707655924293503942688) (lf 132503030849705) (lf 132503030849705)) (lf 745499) (lf 3457321)) (node (node (lf 981886983952621714) (lf 135802840023108) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711688377) (lf 1071953475720052784) (lf 16711688377) (lf 16711688377)) (lf 16443613413) (lf 131951864864796)) (node (node (lf 106113677893785) (lf 8707556831907562078216) (lf 106113677893785) (lf 106113677893785)) (lf 1728707) (lf 139104396091627) (lf 6420241642551826022428))) (node (node (node (lf 107763146489989) (lf 1112510063367127048) (lf 107763146489989) (lf 107763146489989)) (node (lf 4094042157) (lf 1071934784022380558) (lf 4094042157) (lf 4094042157)) (lf 5436457032) (lf 8523849851)) (node (node (lf 3556974611) (lf 1071944679626792992) (lf 3556974611) (lf 3556974611)) (node (lf 417811) (lf 1062937480238071840) (lf 417811) (lf 417811)) (lf 121510330736797) (lf 3457353)) (node (node (lf 761885) (lf 1062958375723958342) (lf 761885) (lf 761885)) (node (lf 35738221977645) (lf 8117459212916736180292) (lf 35738221977645) (lf 35738221977645)) (lf 16040911047) (lf 810733704497758236)) (node (node (lf 1368227) (lf 7231916385199915925512) (lf 1368227) (lf 1368227)) (lf 3763487111394867298310) (lf 567514582789767214) (lf 7084387479601361141788))) (node (node (node (lf 13355901063) (lf 882803942785318926) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 990876586591354906) (lf 61026184060943) (lf 61026184060943)) (lf 14295916741) (lf 68726792364093)) (node (node (lf 10671546515) (lf 135800692539428) (lf 10671546515) (lf 10671546515)) (node (lf 466983) (lf 891802890870947876) (lf 466983) (lf 466983)) (lf 432395048022818846) (lf 3391859)) (node (node (lf 2080595991) (lf 130853897093200) (lf 2080595991) (lf 2080595991)) (node (lf 8523341871) (lf 13288210502) (lf 8523341871) (lf 8523341871)) (lf 16711983273) (lf 864790094165835828)) (node (node (lf 8412526040113556504708) (lf 1062924286098538504) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1477224663142154248) (lf 1007667) (lf 6641602572536254922782))) (node (node (node (lf 7379454317793297612932) (lf 792718200235491354) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583343) (lf 8707854079378573721626) (lf 16040583343) (lf 16040583343)) (lf 16711868569) (lf 1148555360443678910)) (node (node (lf 10805780617) (lf 1071955129416925232) (lf 10805780617) (lf 10805780617)) (node (lf 1515577) (lf 11006509092) (lf 1515577) (lf 1515577)) (lf 8634112179769926238370) (lf 107212585435160)) (node (node (lf 1318945) (lf 15972810803) (lf 1318945) (lf 1318945)) (lf 11806208975238511067168) (lf 13355992209000642732130) (lf 1144037460319125600)) (node (node (lf 26940786647049) (lf 8781370833098833657870) (lf 26940786647049) (lf 26940786647049)) (lf 1695949) (lf 1728691) (lf 7084387492795500675124)))) (node (node (node (node (lf 1335429) (lf 806234502379896840) (lf 1335429) (lf 1335429)) (node (lf 6789194545579406164104) (lf 882783597659455502) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 647239) (lf 1040503)) (node (node (lf 97317584773257) (lf 882793492458659872) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030833297) (lf 990879885126238240) (lf 132503030833297) (lf 132503030833297)) (lf 14698569883) (lf 3408183)) (node (node (lf 237595) (lf 1071964475467087940) (lf 237595) (lf 237595)) (node (lf 34638710399003) (lf 129754184122416) (lf 34638710399003) (lf 34638710399003)) (lf 16443547813) (lf 878307491996762156)) (node (node (lf 8264866511433774596240) (lf 720650712538939400) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 46184320770114) (lf 9298240007368016167116) (lf 1080958479038251036))) (node (node (node (lf 4764803079) (lf 1112519958971924488) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 120955809267726) (lf 59927477723173) (lf 59927477723173)) (lf 3320801289020732096530) (lf 17114833147)) (node (node (lf 28589181566994) (lf 12013797408) (lf 28589181566994) (lf 28589181566994)) (node (lf 1466515) (lf 8781641058972081029152) (lf 1466515) (lf 1466515)) (lf 9298167940976811344028) (lf 3440993)) (node (node (lf 10738704538) (lf 1071965574978715718) (lf 10738704538) (lf 10738704538)) (node (lf 68723839311901) (lf 1062957271447371844) (lf 68723839311901) (lf 68723839311901)) (lf 9076870067985174806694) (lf 1134992877669023772)) (node (node (lf 55528894275619) (lf 8781442887394336833544) (lf 55528894275619) (lf 55528894275619)) (lf 7896134315035445444742) (lf 9372026984762366017742) (lf 9371846795140289593372))) (node (node (node (lf 22541666164743) (lf 78073312182286) (lf 22541666164743) (lf 22541666164743)) (node (lf 11142328850567662002214) (lf 8707745992987516633114) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16443416773) (lf 139105067180253)) (node (node (lf 7895918115861830975622) (lf 1071955128611618852) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 7305793448880598712356) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6510321745) (lf 3375481)) (node (node (lf 86440483642843358226989070) (lf 1466448) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953575583) (lf 130855172161606) (lf 12953575583) (lf 12953575583)) (lf 1117024664420122824) (lf 131953476108340)) (node (node (lf 6912548903) (lf 120955406614536) (lf 6912548903) (lf 6912548903)) (lf 110514274869385) (lf 2056437) (lf 7084360466799689891884))) (node (node (node (lf 42882966872070) (lf 882803943590625306) (lf 42882966872070) (lf 42882966872070)) (node (lf 8781505959783715618958) (lf 130852219371546) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16711852185) (lf 3383707)) (node (node (lf 1269787) (lf 135802839924796) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 129753378816036) (lf 4362543145) (lf 4362543145)) (lf 55531981545509) (lf 109964250185800)) (node (node (lf 53330676293661) (lf 6051171642093026263048) (lf 53330676293661) (lf 53330676293661)) (lf 106115624272048) (lf 1941739) (lf 138554572406908)) (node (node (lf 10920724719606218145800) (lf 7231862345302922264590) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1695939) (lf 8121131109) (lf 9298023806540972556346)))) (node (node (node (node (lf 1597575) (lf 98415417982984) (lf 1597575) (lf 1597575)) (node (lf 128654538801314) (lf 107761669537806) (lf 128654538801314) (lf 128654538801314)) (lf 647183) (lf 2089207)) (node (node (lf 96767761850504) (lf 1112497970349654048) (lf 96767761850504) (lf 96767761850504)) (node (lf 8855234388183685070992) (lf 882793493264105504) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 68725987057755) (lf 3359035)) (node (node (lf 6241361947) (lf 16577495108) (lf 6241361947) (lf 6241361947)) (node (lf 1126004372998078618) (lf 990900775847247932) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 130307497435301) (lf 131954483134528)) (node (node (lf 8265006124671490523280) (lf 738665109706276872) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 7822338331541218279556) (lf 9298226494919463764140) (lf 7379481341585722294300))) (node (node (node (lf 4765048839) (lf 693632411363393550) (lf 4765048839) (lf 4765048839)) (node (lf 15906250925) (lf 7231844337501482516506) (lf 15906250925) (lf 15906250925)) (lf 8043744303020015894674) (lf 17114816731)) (node (node (lf 1237015) (lf 98417297031204) (lf 1237015) (lf 1237015)) (node (lf 3825639461) (lf 130852622024736) (lf 3825639461) (lf 3825639461)) (lf 8523620443) (lf 3457381)) (node (node (lf 18144022454287) (lf 16577511494) (lf 18144022454287) (lf 18144022454287)) (node (lf 4575067281746565627932) (lf 8781641078763290329156) (lf 4575067281746565627932) (lf 4575067281746565627932)) (lf 16712081639) (lf 774711504548495400)) (node (node (lf 450388552724029474) (lf 882780299124572168) (lf 450388552724029474) (lf 450388552724029474)) (lf 1646665) (lf 9372026984762097385646) (lf 8265105201110486532124))) (node (node (node (lf 39585103028230) (lf 1062947927880466446) (lf 39585103028230) (lf 39585103028230)) (node (lf 16040468655) (lf 8117459189826991996954) (lf 16040468655) (lf 16040468655)) (lf 5839151175) (lf 139105000128732)) (node (node (lf 2214797321) (lf 882803945067020336) (lf 2214797321) (lf 2214797321)) (node (lf 1515671) (lf 891802891542118436) (lf 1515671) (lf 1515671)) (lf 1585320401323032608) (lf 3506553)) (node (node (lf 88521357582479) (lf 1071977665580089436) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325179) (lf 1071986461069115472) (lf 17114325179) (lf 17114325179)) (lf 1117024664419893416) (lf 131953878761530)) (node (node (lf 15503515811) (lf 693632413309550606) (lf 15503515811) (lf 15503515811)) (lf 1646789) (lf 2056439) (lf 7084387488397454164012))) (node (node (node (lf 96217938927759) (lf 84670381948954) (lf 96217938927759) (lf 96217938927759)) (node (lf 288257317273960488) (lf 738678305187987488) (lf 288257317273960488) (lf 288257317273960488)) (lf 1117010369560772760) (lf 3424537)) (node (node (lf 87421711769747) (lf 130849266171955) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639529) (lf 11811651632) (lf 8120639529) (lf 8120639529)) (lf 64328208785445) (lf 16107307075)) (node (node (lf 432380750814494748) (lf 8117206978352254140424) (lf 432380750814494748) (lf 432380750814494748)) (lf 106115221553312) (lf 1925347) (lf 1080958478769815576)) (node (node (lf 97318121824393) (lf 8707601871202370748430) (lf 97318121824393) (lf 97318121824393)) (lf 1925315) (lf 7852564565) (lf 135800423866400)))) (node (node (node (node (lf 873787397950718084) (lf 98415418146824) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1417261) (lf 8781541969884674048014) (lf 1417261) (lf 1417261)) (lf 16040714383) (lf 1693419988264583224)) (node (node (lf 679955) (lf 135800424103968) (lf 679955) (lf 679955)) (node (lf 1466419) (lf 8707755003485306273824) (lf 1466419) (lf 1466419)) (lf 558499136593936412) (lf 3522881)) (node (node (lf 4093911069) (lf 135802974240838) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311931) (lf 14764703804) (lf 68723839311931) (lf 68723839311931)) (lf 13208400242012121219110) (lf 756688309945958424)) (node (node (lf 10699552943005363372067) (lf 8117306057544056471560) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 1630279) (lf 69826438324271) (lf 7822230220953321111580))) (node (node (node (lf 11208302727) (lf 806234502782550030) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 90170288537626) (lf 1433647) (lf 1433647)) (lf 6241820741) (lf 68727732019293)) (node (node (lf 2080563219) (lf 891811143516471332) (lf 2080563219) (lf 2080563219)) (node (lf 134152768102578) (lf 792723699739787300) (lf 134152768102578) (lf 134152768102578)) (lf 8523620383) (lf 3539303)) (node (node (lf 34636831121423) (lf 129754385449040) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592287) (lf 130855037943876) (lf 4362592287) (lf 4362592287)) (lf 16712081637) (lf 131952939237420)) (node (node (lf 6641602578041397330052) (lf 891787498379329544) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 44535120437257) (lf 16175194289) (lf 9150593952646429409308))) (node (node (node (lf 110510650499205) (lf 9530433550) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403519221903) (lf 990876586591518746) (lf 131403519221903) (lf 131403519221903)) (lf 1108003719927611542) (lf 2089087)) (node (node (lf 88520954929289) (lf 96765009854512) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564823) (lf 108862657576996) (lf 1564823) (lf 1564823)) (lf 7181475939) (lf 3416479)) (node (node (lf 7010483411371519295630) (lf 16577691740) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1581121) (lf 129757136912476) (lf 1581121) (lf 1581121)) (lf 7315742819) (lf 131954818285640)) (node (node (lf 1384489) (lf 6493974567954688507918) (lf 1384489) (lf 1384489)) (lf 745551) (lf 2056403) (lf 9298023798844391161900))) (node (node (node (lf 783713206245908614) (lf 1071955127940530202) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751783085) (lf 7231916398394055458848) (lf 106114751783085) (lf 106114751783085)) (lf 761947) (lf 3391779)) (node (node (lf 837756402579759250) (lf 1112497972765573188) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622745) (lf 8117459201921619902512) (lf 12416622745) (lf 12416622745)) (lf 15369789637) (lf 954870333587488792)) (node (node (lf 106113677910169) (lf 6051225685288554807304) (lf 106113677910169) (lf 106113677910169)) (lf 680003) (lf 59930498072620) (lf 1080950782456741916)) (node (node (lf 11879653541) (lf 8117360104038119899150) (lf 11879653541) (lf 11879653541)) (lf 15906480325) (lf 16980549861) (lf 639585917299965960))))))
set_option maxRecDepth 524288 in
private def p22422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x67c34044c18aba091c63f807100e6130400283e49903091c5b94c7f8aba091c2d24c7b87a20ec2605c5270761081e02286a083ef07dc10382e4980b1074022808097a700ac0384bbd8aba0df41f24b6580820e145e946e5826a1b7e2438baa8dbb0c34369c41f18091b360cf868e83ab00ec0ea40c58c360312365c407189d1b2611a8c7a8d8f18445b245218c22148228fc6110a3d0e3e1bd838e87270dec1c946c386f60e42188c2a30621188630686208c3f183430f44598c2611621d4c37d07510e8e1be83a2874f0df41d343a586fa0e92358c41f18151a8620d8bbc8d331a8434c46898d421a22348c6d30d2119c636986708d531ac4354419f8d86067a35bc6c30d6d1a9e36186a68d831b7c363466d8dbe19b235ac6df0db91a4e36f86b480731b9401c468b8dca1a2a2e5c6cd0b951a4636485ca8d1f1b2c2e545678d82159a167c693059d1a0634882ce8cff1a3c167419f8d02067a336c67f033d00e633680388ce319c401c4b7388262dca63ec02307312ec61c18bb0976b0e0c5da4b958c2e2e521dac38507690eb61c283ac8ccf185c3334437870e10da1cbc383072d029615780a4857f0aa415f41d98c320762297c6190a5d0ece1c283b2875f0e141d744e78712139a1cac38307290e761c1839c87370e0c1cd439987060e625bbc41b16ed117e30d845e9887107c6214b9784722e5a63dc08d04aa054c04283f30d3531e623f83e498ef023463ac045083a2e0a109c01904260412639c2350d3531c61e9806298df08d40e14c6d83fe070a5f4c4d917d131ae20d83fa987f122c61f4bd380422f4a5f4c3fd17d131a60158c67829201ba32cc09d17590da61f383f10959096604681530cb2064c00980a106d20dac03f825905c9319611a81c098c713fc28685e898c308d412a81a3042a1a6c1f98579062e02120d6c1ad015d2f3e20f8bce98bf023c625c3dd189502f601a837d00aa015c0378071074a02f41a281cd16f5317631a821a98b300f462c4c5b86d2097414d4c59807e0b9262bc55d0b492dee02b805505ea2dea5cccb9903d531561dc842698a71154068847298a304b432c4c4f877a109a626c23f042d312e073806b841601a6034800b00d517fe2ff865498930e0c1fe844b004a0e5a623c3df188b191c24f4b7d859e172c5be868e8393080c17241c18392003c0e04c43808609ac0414c4182b60b9261fc4890bd12ffe2078bfe987b08341724c3b857202ca34ac2cf0d421a525fdc57717f530e62ac855709c614ba5d4c38307fa0f6c0118ba8986f0e1c1fd4c35870600941cc4c3381ae01525b4c2ab16d130c631b8b6a985f189423d4c2d84ca0b9218bc2ab06aa0c5a615c26916cd30a61558316984f191c5174c2586c609ea611c5790bd130860d1821a983f15d410c4c1d8326063c182836e983708f4134857517911b1e36385ca983300540e14c0584d215d46024c1789d215fa60ac23f04f5304e21c84b298230c341994c0f83460712606c5790aee17a2605c26917cd30262b985710bd1301e1b18176980b087400a808698070e0c01183d90731300600a821c97ff102420a8b4497fb102420b8a1897f706a410e4bf98c6a08725fbc3890bd12fd606b805297e7068c0df4bf186060dba5f7c22b17a92fb611f835f04f52fae21c84a097d3112c2564bcb8aea08745e5821897cf15d42da4be58aea087400e83fa97c715d41fd4be1810a021c5efc03b012d2f7613485750d352f6e300865497b300ec044808097af15d410e4bd587c216025e9c1a3003d2f460468bcf84be020a5d5c10f17552f360868baa9797068c11e4bc9834608725e3c02300cd2f1602083cf07612f0e32382330b012f0615782ad003d2efe0f381b2977b149c1e683b082e303440b880671777077c13e4bb984d2020a5c7c401171d2ede0ab815905c92d960e78b64976b00941cd46698c2e0d5c3344bb38c6a19525d8c02307b20e6a5d7c2a905fe0afa0b2c2d705a605920afc2d705a6057a5d6c487029203c25d5c09d01e12ea622583968dc718445b2469f8d3e1a8437146978dca1a5a5d3c2df01d92e9627e85e89747039c0314ba181ce06425cfc4450bd10d6e1ad85b296f707ac1678b7b0d05199630182c08c5f185c31786648da30aa417d8603057d1b1636986d085870aa416146bd85520bec15f46778cee037235cc6c30d7919be33786c50b9519a631c86688d1b19bc34682ce8d3b1b9435c46778cee1b4c34e468785ea07bc06e86870d8619e25cec52905c92e6e07380668cf70ee440d466b8cd619ea160c2a905812e6635c86e50d052e5e2b7869b8346085a32ec1a103b919662468100857b0aa415e43778cba173c32c4367867a0d9c1678b7b0d350dce1bb82d306e52e561a8866887630e141d84309844609e20eac0810106019403180cb06b20c240ea4b9384ae16ca5c8c37b09ea0e425c7c56f07f52e362b483fa9717091c0384b8983ce2e1e1dd8b85805e015a5c1c25501052e0600a800f16ff082c0324375860a0dd2356c5cb0d5a2df636f86c696f71b943464b7983fa01925bbc01d002a149c1d84b7581ae05d25b9c03500e12dc6102806496df18bc5b54b6d81be0b925b5c6170cd1075630c81d505c92da61ab8639062d2d9e20f808683b3076429740c588be031423d41f9841207e41724b6589ba147a30ec60d0c39) (ReplayFast.packedGroup 6 0x185c2dc4ab9846608c455c4ac195962bd41168ac09597089c1118aca9c0b113461f4e0384e607341b34e01881a01ca6ffc407084d37f630c86170b5d37ee04e8c3a9bf300ac02b4df790ae2dcc4934df598b2019a067c00d0016033a1d5c45f075611ea6f9c55d08160f926f8c42b0afe0edc274839a9bdf08ac2c04ded824e12726f5c463075d37a61c78425087213341f544b58d161a0a257c035074d0fae25783eb0969379e031806503a636621d2c0350749379632384a0999312046644de38ade086a6f0c41f17b1377e18682149bbb006410d4cc5805e0e9230ec37b087e049c66283e488cf0f4c0338467075d16662f7861c8b2316441f685989bb702e40b580dc8c6718c431983fa81a704f406981749bb30f540208cfc9baf0e0c1fe83fa87230dec1df83909bab15d463945f18be2187a614c34b1851374e022841d01050d061a08364867f0cfc1b24dd181f20c5a6e7c40d084d37362b4859485eb2e4417a86c298db00940d1851118d9372e2de841f0b65318626784228d931b24630469b846a068c1fc848d09161a6c10d825318511b1e31e84aa85eb00bc02a8057074e0bd43634c8b8b7e322a12cc12d04b13726096848d095903a611f8b7281c303a407082e4873b0094288839c9b8f13542124dc5882e05040394dc38026019a0dec607037934d62ba8d349b8318d46144dbf844a36826dec4f5072536ee01a841300dd36e622e83ae9b6f0f7403441bd837a0b0267bc3db19ed36d62638455075d36ce12380729b6308140e241d587a6107402083b103aa0eba5c5c419171536be01783bb186536b625884ad0c0218c42f44dab87a233f26d4c491091e140a289c4e90371140e28185130bd1369e22583cb072d369628881c4815702ac0dc4da3882a168a6d0c4f51aad367e2918d049b3b10042c94d9b83be06ca6c5c43f1b15362601d8d88987b07ec61e4d9981d6038c1724d9781d6038c6164cfb811633ea6cac4f51b2708c46ab4cfb84aa33ea6c8c0190132071415880ae9b1f170c2ac4d8d84d609b41724d178346345a616c26118592de6010803b01162de26c5c4d116d936260458b829b0f13440ba4d8584aa08726c1c02f1865360617286250ab135fe2888bb49afb15742d14d7b827235e62438bcc8d331a642e54d7785a60582078c48701e135d61af8294835b06b40044d73881e0e9a620c26d17c12e660ae8c408d8f073c5cc86c69ae3018c033820b012935be00a81c49adb1a346b5c68303dd35a62da85310b71359e28483949acb0084031806703fa02526b1c04905c9358620b8d529abf02740584d5d8b82164a6adc0350826354a6acc035082604dc0374d578aba15fa6aac4ab0c7a1612637c1a318dd354e0a0806e9aa300ac02a4d4f8a4e154a69ec64f0bd234f42928d4d8352139a0d7c1af0165348e2b78d229a9705245d5406b811e01aa6a4c251042d351e20b814900e5351631a83169a870d341b74c438112107c6218bb717b13506044803b1773107c5dc4d3f89b2063a5e8c41f17a134f62b6856b0bd134ee30382c2975b02740878bac9a730e9c11f851b0b6534de61f85e90ada0fea68cc41f0b7615a42858d189a6b09a410e4d3387060ffc1fd4d3189220c540824d2f8b6634b611f8d269a5708dc2c946578a0e195a68fc3ff1a3d32462b4841b0b763242694c41718cd348e69185e89a4f105c5e94d25834a348e29284e69a4300640e14d1f8a2e30d268ec1e71709346e18082be9a3332346824d178472070a68ac48b091a30a2689c1e700ad34462b78237042d343e19f82749a1b054c0434d0b891e17a2645c08d1916097c621815902ae2edc0fc836b053534261348b969a0f00bc1d38b850d860e3c26e81cf0a3e17dc349c6bb0d2613e2682c4010b1e30de328864f187e30dc2f44d0388720e3a680c4010a0e13f461f84b1095a193c5cf4ceb8ad208ec6754cff8472164a67ec41b181533ee11b820b0b820a5a66cc2390346081466c4cf988aa11ca348c4a107ca159e31486910acd1c8e1c78723015a1d2267bc3ff0a1231f2667c56f046e333a665c023199533d60f383088c73020c0be808686af0d5c31c8666974b141c5d24cf3882a31e2678c4f90d6e1a3a677c3e707e6164a340c6b90d0133b611f827899d716f42c94ce98b821652656c4191959339e2b485bb0b2533961dd8ccc99c7121c07a4ce184aa2e5a66fc48707c93376223844f0bd12db623f849c81cb03945b64cdb876e2e8a66cc0210a16070a66bc5c10a16164a66ac23f172d334e1a98c2899a3180432b4ccf87fe17042848592999b10fc1c74ccb879e01040314cc9813a044c0784cc789b212c20cfc4eb033d33166508cc38afa1282660c6690b7132fe29383ac997b0e641cb84470c0a13fc2f44cbb847e01c265cc3db00c532de020801e996b11941d74cb383320022658c3bb071d32be0738068995b00ac5c54c8d834a3232655c6c10d7532a61f882550109329e20e8045047e021a652c23f18e5328e1f1849e994310fc1c94c9f8876115c04f842e993b036c02940df81be07da64dc4811933027407a4c9787b601a2626cc4d16e532562ba8c938836324629385b2991f00ac0374c8d8a02148c2734c8b811a097c20f8084835f06bc0044c89883a01145dc4c878d3e1932642c41d008a021a0eec52903b9320e1028066833f)) (q (ReplayFast.packedGroup 6 0x100410585c10042335c2858ceb038606840d283f307ba00542a9855908ce14ba35ac22d1d31172628588b481bf0f5406f43a586f60a9c15280350011037e1d280df0232049444640df80da037c1d28041009a0e7c16682a705960a9415080af01a2359474785c9111a221c04a822d04e21a1c0d943a581be317c02681670af63a5c16682c5054e171c2e282a305421d341d288f50d6a238a1d2c40109b20e94609c48d025a12c23a6c2cd058a0a9c2e385c505460a84433886b0d6b04941138337015e037432486b50ce90e9615182a10c7a0e94433886b0e9704941138336874b1364200848d025a12b421c8725024a0e92391c439066e18f425945c9809a0b3416282a7059617241508725015e034406e806300d219cc010869d1c8e1c8c1c685210e9614d43a647f9887213642564725854e0a8405940df9826237406f8bad10e5037e74b893908021c9411f80de8e4b08dc2b782a505422e5c58d88c1045a3a7a06fc4170ff20a7c03981350282226458d808f025a31440928725001a094c06f4c139d2e24e42008385054e0a8c1508d4b080a0fc420d8967048e01cc6a3814110e622640968b1b024a089c19b8c130165352e74b8939171e11f42468d4b10e53a7e0dc8d5d89d2357274ec2231d313a6e10280688b3f167c2644a95844e2a521adc35b0b5d39ee0108e7a9d2f0a9c150843f1d2d3a6615282a103713a5e09380b29d2b1034749c3bf084d2fc61e78c7c977f00946d34b23854a0a845df4b1f85460a840958647066d2c6615282a103652c5609280ae95ef0e342134a9585460a8408f8a0a94930a9c152800894170d8c19941f7880e0ef471540df83ee018c06f806483ef00fc01e80e503ee01a24dac4d111f311fc6f645b7848e0c22211cb1b074b16dc4da8a9518be2a5447c8a0b081a0e941db85b7136a2bdc2118b1507722c6407380411bb22c8c1238e43085201cc6a38b1f099a04d45248c51091a04b4081800d0322019c1a58bf0884723e4505840d084610a254ac8f914162a54747c4d31cb12e8e6cc806691f30e941db85b7136a23e458c83b9080e2c545d48023163e23ec7318a9491f700ec0448ba291f316dc4da803b074a0edc47d88f9083a0ebc22e8e8f152a02240738bd900d23a460ac8c3c9d1f16dc4da8dd916463a3620587d696ff008c1ed8b7e884716dc4da84cf1d190e963ef8b231cc22a542db89b5074a350450543a58fbe2c8c21185b7136a10346ec8b19006a0e9425e806e9d1b2ea458f4bb38c062eca2dbc5b7162a3a341df8b1a9d1b38fc58d4e7f868a073405c8b7a9abf10042564c618812318268dc56f1b392fde0228daa964300ac6b045fd8bfa346a36dc47f093d193633786db0c992b361c38bf68217042c6af45b787ae2c6c73f8e8d16323a445668b211646106c7228b770aea1a842938b93141600a411e840d0b6d2e4e2ba85bf17252c8673f8b21046215742bf84e91c5a3a3a748c511004a0e641fe8e8f9c862c7a746c6cb16353a2e1be847f081e0f92742c4e9072939fe58d8e7f16323a146ff4e89891a04b45f44e878a1238b2742ce7f16320ef458d4e8388fe128273fcb1b1cfe2c7c267847f1bda10e4740c3ff0796359a6dac4171b6939fe22583cd1cfb14243e74dd580460f3c1cb4da787fa369a65dc3bb07491a7e268847f098d19de20b806e8b6f32ec10b43058076022c5e7417f82fe0c122d8c5b707e616c2325c2571ba917b63048bae867f17bc17b861e85e302e41788677067d0d962f6861e85e70bcc2f6831f0c5a0d9434f864a8ccb0bec3324e7b83fa070a167c2cf0cd6376a73cc40d191d39de27486c29ceb02740594301860217f41604d39882634e2378c6f1003d379e1ac8de6826f04dc0394e7384f20bbc13d4e7184423092737c21f17b939b6295865c9cd7079c111827c9cd3011400f4e6799822f5a732c41718d1398e26a84289cc3134c2154bf583ce2fd238fc0d70e3d0bfe17f82bc9cbf15d42dc4e5d89a6390272dc20d00d1396620684289caf0c4c10a44238812108a09dc031027601ba60cc00b183139562088e2a9ca700846374e5180de014c214813501a2393e26681949c9b2edc03f4e4b848e09e20a8c0a102a20402724c73b0e6e391e17e82bc9c8b011467e451583e606840df45058a2a14142f44e43899e390620484289c7f10242134e3d80460e6a71dc6471c7315742c04e37839e38d626e85209c67102c2144c2184723082718c55d0aca33c2618c569080230c41fd4d39806a34e40384e2f8246134423f8c449c5b0f5c22587ce9b6b11fc2688d61028200a46da4e2b805e0e9a714cc3f0955389e1f08e25846215fa609c63d1825388e2858590986b0f3461a4d63808e358a710c35d020d387e0158c329523049408c8a9085230a445f84e1d822a1962062c0c508e1386e01783bb00a938660ff81c098d715d41c28c6a9c2f011420e83ae997f106c65f4305860a0dc270ac3cb07292e9e0058d6e8fbf102c21347db860a2e9c1b847d789a610a23e9c41307491f3e1fe83948eaf1d3c3ad83190ead1f363e687df0fa60c643ed47cd8f9a1f5c19187ce8f9b0c7c19587cc9c27039c0494e11881a01c2707c26304ce0b92706c4ff0a463532705c22b15811d4e21484bf0ea5382627e8c3e9c0f032400f41a9855a06a461f4af5834600840e24acb8c32) (q (ReplayFast.packedGroup 6 0x334e2298476994f136409681909907008447d4c7b8aba310620a8cde985707243128d8e984b332436e8c208227120421f811309392f3e11486470b092e8e31e843907d52e161ee88fa964730f40728068963302240738e5b18852a561348c84951f107463d4a0b8c4a0b92496c5631c6123de11e821691eb15d473348f182a63142471c607057d23560fd83dd187a0a64466c61508f123262ae8cf2916b18f41f548b397ee2b5a453cb4117ee2d4a450c55d08220f9236ec1350db90b2620f82690d620b2404340a981520022349c4dd0d26147a0e1c1df0385223633786ce9113107c30b861904d2397a443cd7b14c521ce01083dd190521ae050801e840300ec61541f3840207cc1724863890610ba42dc5c30aa5214e1148c248c930f745d140c7818e1922425c11b180d210e0658160906f30b4642482b826a329a1dac41d0769205615c8a0a901b0ae419946e1847a1b823fecb430776271a32ecb990a5219723fcc2b916351c96572872514791fde0d381dc8feb09b41358d988dc300ec20f82690aea2d9c10b815b02ba003c0d38c3d0dc2019a32ecb9900ee19720e4c1f503911d2e6cb80668e4b157466f47238a521972370c0eb1b322e6462046d19b7e29da35ac11d1b1519f624681028ce30d8c58d422589ea08942bf4665808a10741d7845b08ba0ec42958021040a2d9403380a501d62e646168be08c930d5407d81608b9312c470283ea82ef047c0bb42098ad208222e3c03b00422f022e2cd7b14c90a760e086d1053916560068d20876b186430d8045076913260a98102895b049c0928a8e88cf023412d815900fd10ae2b78d2a874b18641da42cd880234da165c3e707490b166bd8984854f102466f42a381ae30cc00080ae8543170471140f3890e04e407941b78ade095410c40f5893e128c1ef838d0849037e15782ab020900e606f885b0cca10042568039036e1ff201cc039043e03d4211863d05460a8423340f58072087c1bd82a5054e00243328401092a037c16685c70596171415182a10af61fd42ca80f5066e192437082c519c608e44318b23127219c2162c12d058903d62ca87f50072199415382a3099208e409688b510d63a7407a872508fa10aa2cac109024a13263fa86650072087c11c8409116a37a45918b19076e20540ef8089195d12b601c8665095a08dc41544ad807212b401c82370e9512b611b88dc885710e420084ab099a0e3421542c9826a197c264403981be00e442187f7054e0a8c74b885308020b24406883685933a5c3fc8852858b123466341b7854e0a8c58d87f9101a21ca0a7c1a30b2100e60db84ad09d2212c35a8167095a13a40db80df059a0b1415382cb05920a94150837b0b2a3a7436183bf0772172411380090ce200e433e867301ba053c3918115015d053e0b380ef02a6053c3e387751107181c5d748678922342a35ac4ad09d206dc2ca8e9d0d6a1722425c8dd1d3a142c46047238a16218a35aca950a16221a2cac4e911aa1ad428588b2895b06dc33284010fee20ac2568b1b0ff21652256c1b70cca1fdc4158401095a108c2cac595044e0a8c150863d066e045444145918436334c10b44ad836e19943fb882b08020a8c150812d091a12b411381250e461c92256c665091a1fdc0a9812d0202006c200859109b212c4256858708720fec1c7841d077223c2415c401054e0a8c46a87f910ce203608a8ce28ff304b424681250ff21c923fbc1b70fee23743fecb1b152a22623fbc1b70e961fd62118a9511591d2e72e88888ccb3a5c4ac45958ade165a2c8c1b70b2218f468d8e9705460a8447a874b11c5119e0928336836f17040db80df1096037c0db84670ffe0efc73b80df036e3a5c68d885289c30fbc00f42998c36032c17242098a4e13820dbc56f04aa085c00a82190b8206dc03f8083052e0a641a783e70412165431a8c2902a60dc20dbc82b0b8233842b78467011a06dc40688c1110e0efc2058dc70d8623242748d9c836f15bc12a8217002a33842e0808d0432119c3fa81b7052a199427486b507222052332c2a10b2616441f384010c6a19940438dd10f421fdc446812b11411fde08f812111e91fd644c8d4d163506de0ef87f509d206da3fac82b081609542e0808d0ade085c00a821908ce0a7c2c9859107ce100431a808706aa0c5c0ad81f90fea1fdc3fe83bf1b8d06de15282a1036d20ae2e0856f04aa085c00a8467114e2f3c63a82971056251449681df077e2e12453c5c119c215bc0468cd7119a229c47b8d4d823e353266bc2550432248633486b0907b14d414a44678b82037c67d892119ae119c41e4cd781be33ec42181251a9924e61dc8dfe9243170449080df19f6210c06f812b1a9a336441e492181be214c66b8405083a24e462a89209a9b0a8c150822d0d6a352e19b8ceb89d218f42c84cd79b12214a65ec2331c7532ee1778e02993f0f5c65e42f182d20bc264cc10f1931326e1be8c9e88cf08ec2334b1f84662c7a646c413197531b62f7861e957308ac55c46c9811a1b22270c25f1b950e061c084e08cdb0a94336442f86fe10ba0bfc34f02fd14560108514895f104c25745778aee38322f8c23518d90bb617685f09843044c64d48318ade30823a6c5771a9915c62b88c8c874b0fcc2ca40df81be0dec15382a5001200ac41840df874a2eb406f893088cf) (ReplayFast.packedGroup 6 0x146c6d144858cca2d6c03b80b7012e322205bc665016e2d1a1d3c05301b6035433f86c10cda027c00440b7816e0e9c1dd86c309d613c45c381e3071e2e241bd8485005e15744508def1caa10b4315861101520a9615286cc890b0eec1c7802f06f602a433686bb0a3e35ca1d3c66500ee272a185c6df147909de312830a83bb121c64c40a9815201520ecc087026a054c36f8984834b272c1dd8b4681a7103c66f40b780ee19943fe89c7168602dc0698b56827b089c58d40d388222e244a0893d06f60e3c21e84431caa1b0c26e8e3109f20f9435984850cdd02de5a18b890b36103c68340778cca0e2c01d80770112039c05b841d07a60ebc6028c8300d2117409a815902a6034c1158bf7019e26b46d0894681a71b7c53040b780ee039c044803b0cca02dc1ee8b7111f601a400681df1a822ffc115837b01a615741f28dbf08fe07644788ae081a72b9427a87f90375033e10681fb07ba039c2ed40b780ee039c044816700760134332837b127a250449f89431686103c1ee8b7111f601a4571800d03be07ec1068223176e310c5ec807f16ae0fc411f8c2d016e033c22a80d30aca04f40d28a6111e2041c5a88357042233cc58d82bd0b3a0ae43ea41a5890e337c2ce8277098a0d7c727413d881e0e8c1d48003000206d40d984f709de0e3415b80b101ba19cc431866e81a70424087810114c101de332813d00ee2a9c5fb8aa90b8e1b4203bc13d07a6107401d83b1075e11741da866517ee14ac03b80d301d60e9c27081a503b917165cc8c84874f171c09e40d384560f4c20e803b076214ac5fb851b075e11741da887309c20e9c64280d3185913864618dbf128d0e9e01d8873045607745cc80d385ce2a041bd84f509e213ac57288c1118a157420a811907ca16842d18565090612dc33082430d82034c33f41dd86f607646df888683b32b9420a872480ef04f41e9841d00760ec429583af08ba0ed4332893f00ee03ac6bd8a61034b2e6441b40778cca24fc20e83d300760ebc22e83b500ee3214616820d1af61ad4530881516a101de332803b07a610741d8852b00ee08344d440778cca00ec4398ae304460f4c0338069001e01dc08c8b1b047a0d8c15c8ddf066506862ba88f6827b00ec33288d5027a2a740d08aa9034a0344554841107ba08ac6ab8dbf09d229dc102885b0a362bd41588b1b024a02bc05a8001071a0e9a0d2c8730da1068609e86650076227c44d81a10fea2d9c07180eb113e226c01d81350dbe28e40ae8b99187a26ba0d0c13d0cca00ec43983dd113e226c1348b670dc204d436f8a38827b2354115866503ba04f407580e30402068455e8d57128e252c5728119185a2f8458d823d07e60d8c4c941a18cca235411581dd027a08041ee803b004208140d084e915010686068885b034204646c841a1828614bc0ec81a109c1050e1c481a5003d04f61ee803b0cca21cc100822b157a355c572894512920e4c1c58119088610f458d823d06c60ae419c85c5037606e43208143027a07940f0819d16f9171621c87750f9202b43e386070582146416b86250bc6117c23b41dd83ba046409a80d10cca19c40b941dd91aa08ac01d866510e6077455e8a8083bb2354332803b10e62af41c9838b0b8a05740ad8ae7111207744a78c3c83bb056c01d8873026a0f740338069001e01dc0ee8b190c4a253c5cc4b19823210e4115847b08ee133422a845f02ea174c2f180ad0a3206e42aa8003168e146c71383a889c313845f04abd89ea2b9a540cd5716b526be13587f6935b230c4638c3c9353250c49f8135173235e453049938572304410c4815891a04641ee887300ce2b8c0068223020e0c3440a8b1a91ab19945ac45658aca12141f2466586f638fc1db83bf0772235433289a9135a011420e83b117ee146c4d788db881234da332c8d51c7e0edc01d8993083a0ed41d7845d11b602240738bd900d204d40ac81530cca30f246dce3f076e235446d899306f62a04204841d00760ec428d8e5d1a6e2a22540ce5d150d264e46a8e3f07722c024c4c4f51c49236e5fb88d51c7e0ee41db88db11b22c6471f83b911aa3974540492b84622af246ace3f07720efc1db899311aa24ac022841d0762146c6958c0b081210a46c4841d008a0ec428d83af08aa0dec4c44d89847e35f44ea4989990a04d40a98989096e37cc4ea498989960f8c24385a1131134de2ae8df31b1238ca605c41d076e01146054d2b876e0ee446a83bf13a524ae71f83bf076e0ee44c989c311ab00ec641808901ce01a40ef88d5083a0ed41d78c051ba611740ac823f061224ac11582789257232c61e48d583be039c044803b125608ac13c823f010601fc202841f02b2055c21484cd041a23544978dbf117d24ae0ef808900762b6c493892b061207ec106823f1c99264e71f83bf076e34ac6c580971a6e011420e83b11ba62fdc28d823f1afa39744c94d7d881635f26c5cd2b1c7e0edc1bd803b1a6e10741d8851b1cba10242148d8b17ee2ada6c5c55d1be6362625b85a09a6f38fc1dc8e5d154534ae6958d370816353621484d3156934de72e8ab29a5738fc1dc8bf716992af67378abc9a432edc6424d0b880e0bd2669c22315b5176e46a8c3d053213642e685db0c2a334a332c6df10d1171e1e983b5070a171c3324ce385560ab45eb4b7180422dc266bc1351755)))) (q (q (ReplayFast.packedGroup 6 0x33ec5c08c5f16f200ec041807f080a0f9c1f883f302fe0a4c10e835502c20c5407c8369043e11aa1b4c3f107ce0da45ed84b088d7133423584b30c7a10a45ac8ae709ea1612392ccfb01160edc105806918be2de401d830504aa020c03f840502fe0a4c10f87250f922a9c35a8b508f932c6c57384f50afe16142ae864716a51c961dc87c90e4a2a7a3e4ce6316951c961dc872509ea29d2392c3b9153e355c5504723824a043c4c146d1888a10da1b8c883037d0ac61298e5685430ac473a429d85420dc46668dcf16a908ee11d829c86e30dc436846e185721f42027c1b30002013c05742a18da20dc46668a2e853b17040ff850b053a0a82368c6d104b2373c5ac46d184b238fc51246cd824a2c7208bc1170cb11a1662e85908ccb133c4e7437186e21b0a257c1a704390e461ea83ae86e313a42e0840108550bd62e08cee84b30bd412c430b997a2d5217ac2f5005909665c88ae7005a0c2c182825886171b44016820b17221b0c3ef84e915e216fc6ec83dd0aa6146c56f84af13f10c1e41f8b73117d0bd673b8836856b186430a855685470aa415681be852f16fc12b8296853707e46c0405984ae2f5a02bc25717cd00b6016829b139500b6183802d03fe0bd4361402d97220a6c02b8271005a2b9418588b2805b0c1c5c8829b04e223044628b1b0d8613ac278837b0aba047c20a83e50aca120c360868501ae30cc1518059005a0ad40f5430785360c1a1a8c25519090c1e05b8aaa85370a6c1838b910c962692183c7df13a90a6e5c887df04e2342c14d8351060e2b7a17ac4e905e90d4614d82710fbe342c5c880b714ea192c550404380861c8a183c39109d207fc17ac11905460ac4632429b9cc2015c14d87df172202dc17a8255190a192c11a8c73034608542bc8dd1152604941e8878c85eb2fdc53d429b9cc2015c14d8233043e02dc3ef8bdd15250a6e1198b9105361b2c563429b8cc209663ef87fc80af096402b8975016e02443708b91133a07fc3e487f480af0964514802b00ae30cc5c880b704e2226444e8a9d0cca0bd202bc259016e02443708a290056015c0ef86c309d22e4414d82710d990a6e2df8527053616c42a88351060e0dc212ccdcf110207fc13882590e4922065c880b71cc22772370c23f0dc222044b9897516e626fa4b9c973047e387c05b8a9d08262f4a4b9c0b713c6360c50c48818dc222046e7893912e522066e786e10fbe095c3658a1e8dc31b844e586e11a5a28a2370c3d1016e02443af8dcf04b316fc37040b798be02dc04688811ba609640d2c1a507720efc4e14a3982a6041a4c9c2ab055a0872440c255016d096651c8ccd1722096405b8e3f1325096612c888117222b946ff8adc84b302dc1bd855d0d8613d471f8ae11186231c26c8259188228f251cc6c9016d26a65e8801504be222464582ab17ad264e46388c31915220663b80b68eeb15741f2466d90fe220417243a7882e0f9205bc3a7016e1dd462f89cb077619845a343a78eea0efc1dc80b718be19844e140b793262d6c05b8c5f1326272a05bc0b70aba234c2bf40b789d61dd41c684f109d202dc0ff899311a60dec11a81c1082a0ac458d8a2917a60924125855d07ca00ac0d5866d0bb618ac4a68125074e014405a49938eea0efc4d488d31aae02dc2748837046a1dd41c681ff03820ac4205899308520dec6f984230972049403789af800202ca4c9c775077e25f205bc77511a602dc4c989a998be27524c9c8d31b421dd446980b718be269205bc37b077e02dc5728a2709ea00ac58d8815057206ec0dc8051000e06b205bc3bf0aba02dc57349498a3215524a2c2b90e75235600a800f00c5234e119842291a3273c453c4cf0851221e02083b290c7140442dc5250e9920de0fe8e52902b049458d46178c2e16c23fcc51b1af91f563128d628f9309c42df87c88eeb1f543fc87748ffb2e4457847f984e2317c368840d1722269446988d10056354402b8bd31cfe01ba3fac235052d1f563258c5f03561dd413887c99b9e1b323e3c231046627b23bace3f14511c964be86e10722166c2748d0b0db62882370c7df14691b6e1e88d4e8da32e4457342f588260bd2336cbd50cda1602366c9cb129a25443328b5a8d670edc33fc08f03fa32ba332c419005601bc038866500a919c643381068cdb156c6528bd28ccb02e41a2824916f5198620d85271725183e2558607889a2e7a2f1c045075d176e30786110b41171e10e8bfb184513860f38058890b146c2aa43e389a21b6a185c40f05e907661ee8b7080ef199403b8b08816f13d42bf407791aa08ac24280b7008a19941bd80770aba36fc6ab84e903b208fc27041d9876a0114642813502b2055c0a98a8f07a214ac1858c410b3621d461582e480ef23543328077016e12140ec822b076a1074022839f0b8e251c54783d10a560ebc22e845b0bb6321411f85e304ca038413d860706be0f841f1861d194e229a303c665016e0ed4642841d008a0f441d7845d128e30b4312823f11aa08ac13c857f03be13a46c745e3847e251c531810f013a099461680e10c4a178c21c843f0756136445345e384560e3c058805104f1176e09a81530dbe298a2e3cbf7016d1676096867c89f311fc6f241d9883a01140ec823f04d213e44e44485816e01dc33280971ba608fc5ac848509f3157402284e1951e) (q (ReplayFast.packedGroup 6 0x249a0b1c0251196079c11180ed0d9609e4493823f190a04d40a986df10f903b616d82d105ba058c138888b107201dc40588a512160e0c2838097105222545e080251196083c07681e70e3d2256445880b1072058c13880771216141c41488a5008a220c493480b82c609c4445883900ee0ab4154822b1152202c28388bb004208140e284e91aae2114487480b9c7e058c13880970456222c41c8077076e202c1c280451ba610741d88bc1047e146c13c8d7d108a2184012890e90170edc497880b1cba2252405c8a9080e1b2c214880f1016135462488249153230445486cb1cba202a454c8a91072058c13888c1012e374c499492f82c609c4445883900ee19ec6ff88fc9183058c138888b107201dc46048a982c609c4445883900ee22a4460c507122922a60b1823f0612079c0d58271111620e403b880b103209a4430840b1cc625cc4124845855a0aac69a4839908a397441c4845908a08fc4458163055a0aac12388af04562f5c4c988a90ab60fb41fc840d055e15fc2c08dcf1cc610a431e8955099a12ac225890f18aa0efc27a892f105a2d9446748af855a0aac5eb8960908b222c0b182710e8e087c42288a51182215a429c8571bee2f4c6ec8828908b22bc0b182710e8e087c460885310892306206807304f605b42144085883e2d9c5ef808491470ffc284858e9117108c0b188af06c60ab42b782ab043a08fc13d875d843e1d5615682ab1bc51c3e1b1870e8e8f0b6c16c82ad0556085410d857504dd0c8e3a3875506461d72430c82d03ce233a0b1ce5d02c51f266ec88fc8f570ef46e74059855a0aac02c47a7855a0aac11b8de28f2b08d4151471d847e2f5a18bc2ad055236920b1c31702c5179e1df829c82c720e416c82dd05560abc0b18bad10c2177608380ff091a04ca151c1fd05450c5e38e8e5d0116202c18b8891077e0ab412c85dc862f022c4058317008a179a18bc08b10160c5c2f3c6cb11290c5e045841d0796385c1d88bf711520c5c71945dd8bb2229218bc5e50bce177416e84cd099e0c5c451467b8cf620641de88fc8cf70efc33d478789b611ca38ece5d1115178e15682af070a32da283c03b0f3912d63d583230f4d037e24680de859b141c16643ab89b611ea1abc4e908720e6a091c1230f9107ae746808b139607ac0168b4683d71054022841d03d60f341d8851b0bc6046406b855d0b4608fc6428135019605d42668045083a0f341d885250bc60ed4045845b068e0c5e1c183fd1c5a112c2868533062d0d1e2688b54862f0eac07682d1187e17a431984aa83d7397404581eb0aba0c5c4db898913390c5e0f58b3316362b9c06b823309ea072e0e5830b800e1b320f5cb1b046607aa15dc45b0615093615d850f038107ae0ff8b1b023600b42cd827104aa068c6398235042a15e45a38c85062e0aac0d5806d076a01146428e6d1ba22e641ab82e70f061e1c3ca81cd068e093425a81ea8da3141c7044411877209621c0c3f109650c2e05186d083730edc624402d870200b404589ca805b0c2c0dc838101160eec017802d19c22302185c1b90702022c18585f1136d0c2e0dc838108220c2c55e83b7166600941fe839886170e0438e830b15412af62888b3286170c2c58d4aa183720e042f88b2e8823360c0dc83810be22a5a1c0c38108211b1e61f86c6882306e42088883011626f44b189cf09aa38ca208c1b9011610442f8898c92c7144471648818a220f5c2ac471d99c206e604581b90e3a0e0453b8daf13391c760dc838b0e3a06e41c0c3b9070106e60dc8ae7011610444d241b9910210440dc45138c6617a2208c3bd0703104421341b99556258c440851301ae04640178b1b02660e0411682b90fea0a0461983b7039602d40038439037213a41ca839b07ce0fb4005800f010e04d410e8175061a0cdc523c49916a9144e58d844b005e08b406b82b91866072c1db80070a261f3a440c963148e220254fc56f1a65291e6678a4695270c340db4a47948e022c4ca84111cc6273a523c08b12e6274a512cd5709d238b2440c963144a291c0458a25138e220453ac43914e70ffc1eb8d66948f112c04589c707ae39f2512c37d144a25ce1eb8972944b022c2ae8cf31389260e186833692e708c42ae844b182e1f3a4b1c08b12c62664568888314e5258e4a486cb0e39252604589bc91070ef46c1471d96661c7444183bb1b5e333455248838116271421f8881938a26d44c7471d9666220444183bb005e1c74460cc33154d220e04589c70e3b100458d85c1045a1764215819909d21b321c0cb1b02660ae439382ff0e3906760ce838091032ccc0458d95133a1ff61dd82588feb1dc417f87888f93191c25146038c060b0a3d7c02307b223ea3cec38300462f023cbc15301020fc408341b7846e06da3c2c5df0ca9072e08d82b9015d022e62f808b00762dfc0e58b330116072c01d8b7f0e4b397454d46cd857206e22ecc2551a210a8e01082a28b9b0bfc034446b821e291a182c1270d990ba64b0896305c9072e1ee81ca83df10fc5b641cb98be09541c5846b04b2022c01d808307e601fc105806901c603ac5c08b79060a0134138806d19f6264c10e85cd057a2a441ab835505ca05840e580f90f3a1ebc3cb878505d20d1c12684b503dd173630a86190b9a17644a4446b811631d412a872501160edc105806901c6) (ReplayFast.packedGroup 6 0x1dee3be877b09761e02587c6351851229e20b88a69617039c64b4b0981ce36da57dc04101ce31c24b2c47f099e2592545c3e70b65235e0a088d6948714dc23d4a038a7e11ea4d8c35b16dd23ae0a08ac091d319a42d848d9996608723e7c257183d074e0e9826e838f18240e34591883e2e3210cc56f0431144e31d859089cb043432c44e3869e0dba067c0cf15f6138c63f8a8a89c7033c57d8c7f161623644d8851316123a242258a43013a043c6448a0301e204d427183bd160239145478a73190a2c4428d8b0f047e35f2271c8eb11d2033c57d8c7f16162c2428984d911b2112c3e78c8914063a245218409136210945ed8b0105d2385c20e84e308b6143461f84e4991326c463f8b0b0a26033c57d8e89148631a62048c6898ff2c2420488a716112b0e2038e6295172ea458548d9819e0f5c57d40cf9612033c4d8828588123a4a067c51315162c2c1428a43025a033c501808902a6039c69f40cf850a290c5458b0b16120e2c47488eb18fe0edc1dc8b0101ce01046ec887316222b0c0678d95161d033e02082bb09b2039c246812d02a2100446c8d011b9212c40aa80cf089a193c03385e9001e14944304c7f95162c2c1428a4318fe2c0402080e709b2322458784011a063722644cb9110e62b0a63fcb85161131ce0928422850b043c142865914050a165458b0b013a043c142813501e10a16044803b09b2039c03f8195050a36da30ec47f082e1872545c43f041e2c22289ca8b1cba2c220a7c56f029d13961c183fd1bae12ac2728512965f0064083488787da2cba055c00701551fa60dd8051015d09b61368b668fcf0054198c66917ad0c9619883250fcd0c9e18a85c686370c6c19683270fd11fde02083cf0046332c03284650a6a221a2f1c023079e010403341d58bc607520fac1670059010e0fa804281a70df4069433b84c61fda179c33b05e5319623f8c9a8eab106463f4317804a0c5a247c0210ea90936101824c8577123c15d4a8f808a2a3a44dc0ed113524fe0b1893e817b104c05e4c53801a3642616c3f91b5930ae0f381b50006014a611c0230a2208141cd81c10bda2f1a60bc4091cc5302e0a08e7897f7054c0468c0496ff023c5bf4be78a222ec25f0c44b18a518c6318868497bf08fc64a4bdb877a103c2438bab097a33125eac41707ca00146b04bbb8aba368a450c37d1141127624e84391be12e7e0d18370970b0ee46e74b8187b2347a5becbf11c7a0f9c65a4b7b80822dc227ec3dd1d350b3627e82cc96f3079c6fc4b2f8ae6327a58ec3bf19992c66350800b10152bce2ae8dee95bb0d7c5dd4ac1883236ca55ec02319712ae63238422954308ac66949898dbe29724b2c43f1bd92586093849e925f2ae4560492791ca2cf2473c34d06b20652142c2850606350a354c6a90dad2396118822b1575236607384d90b3a3144096800d1742063c033829186960a4246bc11902e9233e03b80928c5301041d8853500c9137e26f857d0c5233c239ec3730e79230665185829153022c14e487d90fa089c1118ac490fb2bcc1168aba90d30b2c2da48618ad6139a236c46d1bd5215e1348c9090a7020c1ac8080909300846b7806681930ef42038dc6814b10d406480a48cef00ac33b47c981da240a3a9c7970f92199c0768163016e212440c840d0ea62f4a424c3b70cfe03b23e4c0ed02c602dc33388468f2f01646e787df10b11d4e11f8215855a0aac11a82148ccf00940ff8316860f10e405942e9808a10741d8416382c60ba41838849055620c443e88bb11da08fc3338cf51031199e11f827105b60b64333884704de2dcc3e4466781da178416c82a90076022442287970812199c437848717560ae43a948498f4e235a183c2e90f4e0c1a414c3d10a4e155a183c30705d20aac4188829101e0efc2138dcf081620fc42288ce905320a41df8832905321f411f84271b9e102c414830903ce2184420c845100120a6473884510811c7e1df87de8bc70ab415783851cd10c1e1748307001620a42f18dcf0e3e0ee42cd884881bf04b406f4849926637644b4482981da02243cb88290eba03b404487971092039c1ee806903be214c49c887090a733b46e9484981da21241dc8853083a24ca424c0ed1092214e3728bd890931014213482981da022443486df026a301449c88d88bc71c7c6ec8828860f03b41838b850bc620a649c88488e3f0b6c16c871e860f0ba41558831060d1d5615682a90a1636c2183c40d00da0ba43aa887d0bc6087c11f83071b9e0ee447982b9024a01c400180010d9a16961c680b285d3230441480ed18be058c48588c11052232c42b840d05b60b6416882dd11ca22a4039885305d209bc21489930ab612fc2d248cb811601da460c40902c63a4c48548af881a2f4a454c23f048e22ba445c55b1325202e1ff880a82c7058c4458964914b0f5c68f488b87fe142444548958f4e2592445c3d70731202e28483cd0731058e0b1880b10ae14245398e2d0872083c42a404f8006013a405c80b12ca10345e9823f10fb15bc4c94839847e338a405c1630046002c414880b10020ab41558bd7047e1a845b9881a90170b6c16c87a70e3f15bc137899282c7008c419871f02c51e5e15582af0f2d1c7e71f871f1d0210e4225820f12b51c7e1de850914e638b421c8923041f133c47c416381da058c4728c770d96))) (q (ReplayFast.packedGroup 6 0x41224dc255093512b61158e4a8343099c0d04375879a32fa1b6c059033a03fc4484303823212b201ec03d10d5061e0c3837485130c0c144836c8f3b0f645e34797831206043bd4795899e29923b7c2f918d91d7600c8bd68eb30ffc28b8592867b0ffc1cb42ef867a07341778d6c8b5f15a42dd85ae8ea72704494892503be081456d8aa1035e02ec01980dd0ce61a341228d0f00e50cee19d86488e8f370410e47398c362332352c64b1a1201da336c5190b21055e58481571d210a9e21c82a68cb715741f2800517150eb630d8619075917966318e2c8a630ff4244848b18c60e5422885308bab088c615453187e20fe461f852509ce00541d8452d8b7a3732224cc3f089230246eb451989120fc416641c788a6143c0e344df87ee0fa4674449b811a23c40a9801300fd126623f83a6807f16fc105808f18b600fa216c4391d090f1e1158d56868301041ea806685b31ec464942d18a220f5c5da42ad844e108a154c83b076a225a151c5f309bd0126024852d076107de3ef869303ed08562b1852082df0f6c62440e596d22f5a040cde7010103360b7849b190e0d02031c0cd1c0d00fe031803f007a2c8a031c06300ca07ec072405981fe067410a884700b2037c5d6886e842b067407f88ed033a03fc067808d05460ae410a88ba85470704154874e80b303fc0ce890911da067407f82a31216191c06782331c720162155c63d093d0a9e2748392833b067444a80ce85471e9c067429f8aba10641f2419d821e067440f80cf054e226c12c83b70776246c151894710ba0a7a151ce45053f2c84426419d8eb2033a087c0ff0bca175406787a70f2a1464151893f021e15741bd859b011601340e082db053e0a7405b83b701da1fec42688c30a62106427a820b0726154c1f2851b0a5e160c216819d073e17d431586c10d4a0f1a151c0ff1206058c2bd80cf0f92023c04581c10bca175415487530f8214643b4874f0362082c39c405980b2243a087c0cf01fe0a8c0878947121e02dc0b142a781fe033c05b89028547033c0768746821f016406740ff819e043c07f414588722ec2087c08b18be03b444d884d0f3a358207fc0cf01fe043c076808d055a0aac3de814504aa08742ad81c10dee0a9a0a2c80701da31dc3658870821f1e9c02c893f128e2174434875d10ea0ab4155825518ee087448d855b01a503fe40c810f01fe207c426841705560abc5e982d10ced03fe06f82ab055e03fc41982a310aa05142068bd305a304d411f810707f2264a151c163157211fc267849e81ff0aac157810901fe04d4151812710490a8e09381458cee2152087c0cf103222d43a98797028a0b6416882a3077a043c43842d9821e049c43d42d182c60b6c16c82d105ba043c43282311b4e38b400584e90d42355c33642a3821e201a0a2c0cf0ea612640a2865b02c60a8c0b18da71c5a002c27486a11aae21fc5d688588cb7215432c887a828b033c3cb8499028a20941de8922828b033c0b187530f2e0a8c0b3865b1002201c407881710360df401a8dbb013a0ae40048145015e066c716868709d206ea32dc3bd11e622fc4388e2d013a0ae427487e88933058c3a982a305b60b6416882dd093221b43238e3900b219b224cc4810bc212542ea81630af6196c0e082ab05522ae424f84a1099a108c21c84990ede1fb43f8831903121fca45ac84d175a21d241fc63d17d52066076884d103e2c8444d47bd811a1d760a98ca905560abc51c474780b2251a38ecda7001636aa10ac255042919ee1de80bc8ccf08fc45741c18382199c33d821f0e8e170a333c75d0cf507063d3893f03820a8c33d45318462230a151c231046622da0e0c67b043e0ab415482a30b82199c0ff893f037e070400585410a621c7440f88190eb302dc076471d8e3a03b436487528e3b087c15682ab120609641dd821b0f7a246a33dc7590cf620fc15685d9127d19ee38e867b116a32f4512895a916b22d438e8759107e21a463a88f2916b1d6441f88b5129e022c1de8832916b1c743ef894e8cf724543ac883f01161c7451b867b116a02dc016467b923623f445f867b172128de3ac871d107e21a463a49158eb21c7441f886901160aa433381ff10ba24546e98283038214c42a082e8922b02dc45ac9030cf61f7a434c08d10bb07ac44d483f929e058c38e8d57107e058c3ac885d09ea245242ec16301da02dc3e0483f8e3a058c6ab84e91c5a256c0b187c38aba2f0c2114497892e22823e0c75311751c7638e89688f3b00a43ce47bd87e60ec23acc71d0b8615ec0b1894e8e8f21143a3471d8b7e1ef44228759103e21340158417055a0aac38e80708eb3033c15682ab17ae08fc419828504f2077c0f388af108e0c5c41f47518ea20c643ac47bd9bb20ab41558bd7108a08fc4998b7310b91ee61c98439116a16123d8c6a100160f3465f83ed0ae60e5c1cc843118c51cd639a8a8489331ec43de84990f851ede2b48868869f025c4658094869b0d3c1a68793807601fa2a8c50b0aa11d9e58d89b3077a2c4a3b1c01904391cd626884cf15051cc624684aa89871aa41e2438187ce0e0225dc4c30ec61cd425d87308ec712f425f87628ec30a7450b4733823e045451b446b824a049c23544c38ece1d8426187328f03142c2ac477d8466191c3c9477b8ef61df43db84c30f811df625f84bd0f71) (q (ReplayFast.packedGroup 6 0x19b46824385805a2a8a1c1c56f04390de6044879286e312045e64365887238f20edc48d1abd075e00881d703b6007a19fc3bd1a390cb62fc844f1c790c96020841b072108a61148ac4845f08bc21142fd8c3611c2066c32f01990be65c4881e85ef058c46142f1987a15620e1c2d505fa070a040c08101050b1e1a9883085830bdc1b2426b865a0c9212cc5011a4907de2888c34808709ac0214017833a005a024c41b009107c6087881280eb01d432e41ed845a1b320f5c205135907461f68c2c83870ad461c411f87b6308a07ac16703d502ee20a8564815b052451d401d83a21b8a00dc1f1058e07b200bc0590f9100461c18017002226f400e86cb1665005e00b801d0022006c1c280bb13a62ad40568d82817700441c280bb0b82069407a40bb802202ec1fb83e9070a164c27481a50d8503d600d801d03ee37fc5554017803a004400d8383002e2a6c4de8d83003a00441c181c3002f005c008838501e9005e06780110176006c1158016803b0e141c18b2b01760fdc1f4801d019e047c12c86c31aba2d3208fc38507062cac00881a481eb069412c401d870a006c551827103ed005e04b86ea8023006c1c282c1154607dc1c282c107062cac00d80bb003a0044045829d076e005c10580f515be0dc473d40f5870a0b041c18b2b01ea2d3405d823109ea355c5a785bf0e2103d61c282c107062cac00d8aa307de0fa4499838907ee24dc1788c371696108c08f863d168e135407a8ca085e302ec26f42c185e2006c160838302e50bc672e82c180362aac16081f7819e0ab406780bb003607dc21142c181760fdc00e808b189a28a20fbc3730e1d05ae089810b02d6332200bc011002e35c20e1c9bd077a2cca06dc6810a3d02ee00d80bb07060e1406d8aa302e724e454d40db9cba02ee00d8aab01760e145a38d5b145102ee211801b1556047c4a7895307ee0074008801707de02ec067837306c61bb404b80db076e070c043813502e60344033820d03f62e6410e8a65061a03ca0e1c21f0022005c11f827503be1d2a06dc01b043e108c55580bb06e6033c1b18c1500362aac1c18b330176033c1b1838f087201dc1fa83e9002e0fbc043813502ee1c5c266858b0956291c38c40bb87062ccc1c28b4700362aac04589cb034a360a056cb4d0776274a053c6090585006e19f80db070a070c036801b011e069414e401b838601b419f80db07ee0de400e8011002e006c04980a7082600d405680bb058204240be806f16e608fc10b821f084607dc6288b55199a10fc65083b700ce077c1028ae7057206bc175c00703650b0605d81c3014e00d420983f5003601bc09a810103ef052453240bb867e070c5c280a6815b070c0368e1301b5029e0e1806d01b6024c07380a7038601b406d85410125029e0e1838500da036c049804d019e0cfc008801715be088c0fb83b701ce019c0ef820d014e062c0be818901760b04175847b0a8e0bc41c681bb015a1c02178c6ff0e261c2c38a82b905e10bae06d817d02120e141c18387003610e42298c51084637ec52e40bb84460fdc1f483850c4611ec21c86050c0236f45a6858f0b76392c5a740a7870a070c03680db01262d1c073840d126e24cc0268167014e2b342f5862318e61bf438482f90c3e1b5c33580dd017202ec03740a7870a070c03680db01262d1c067833f081a2b7c00881f7076e005c0738067041a01340b3838306f20e1c2e782c118e61bf438180ad05d6029c6de83930e0a1d4c29c845283ef0e145a38dcf03870cfc06d83850386135c06781f715be28841118089034a270c1c781e709c2344c00180ad036507de26b80cf03860cfc06d83850a8a022403b81a50af6153457381f71349153619f80db0a8a022426b80cf171224e44e54545867e24e451444d7867e036c1c183850a8907de361838f170e17dc0f181f683870cfc06d801d00220e1426b8b471452022404689cb119e08e428581c3170d135e19f80db07060e1426b8545811e02340d2876089af0cfc06d838509ae151404486a5034a1f7c49c8b4e8a8b336404944d780ee24e4510433f81b60e0c1c28b331656101c19f8a170112313c4de433f867e036c036809309ae039c2a0c01710e5135e1c1833f019e0e145958b3301b60fdc1fa83e9003a0fbc36589bd0112285c5b98c81047e2cfc5f2821709ae19a42da44d78b7608f219fc38507062cac59980db011e02344de87ab142d036e1c184d716660cfc1c28b2b01b6033c1fb801707de1f7c59f85bf17a234e450b427781c209da26bc0db019e005c1f7838509ae2e0c14e453987ea1ef226bcc5f03490cfe1c183850f52135a06dc383070a1fa406d833f09af069459583bd13790cfe3f480db0dde135c2a086f30df2152429c854d0df61bd4374833f0d9e1a743658e368a831bbc2a086f889af0e146ff89c281b71fa41c1838516662d1c4e581a517122b9c37787ed0dce0e145a383831666059c00e8011002e006c06d8ccd16aa136437884d7170e1abc0ef86c50c421bec2a285fd03891fb61c28b47005e034402a47e98f520f7437747a98022005c66d44b580820e4218cc4b506320cac3d447c187fa112c70a47858ba61e123dec4010c9e331a282c0351aa50abe15780a30a09145616a82bf0a2910de005800d08b610dc1f883ae88e3185423847638846089c06741058ec6) (ReplayFast.packedGroup 6 0x285a165c059092e036a041c08d036e176412a8015010601fc16581531a89125e1cf858b0d96317c72189b888a319ac68d405980b20e7c38843a18116285a02ccdff00b2036c66783bd01b60e841168c5f13650e8606d8059077a0edc62f84d90b8208dc37443798572049405a405981b60de46ff83b708a20e8201fc5bf04e201641058023056a00fa228c3fd04e2016426c8e2d0896143427f82fd072e30fc00784ab16e608fc17e827100b21e142e3865487430ef462f89bc86f30de46ff4055805e1364203805486f3036c1de83790742022c74389bc8743317c743897086f30ef406d837d06f2022c1388059074220d464543a1811626f44ea89d31d121574620898a86f309c402c8c5f09b225c44bc880507fa38b422582310dd9036e2038c5501b507ee11e863081b7033c37f845101b638cc2038427076e320424b839f0742058c2668e5d0b16039c39c8a1701122c240ef820d03f60c245db83788743114411180db1aae13cc2768e3906fa37cc31584070aba176c2bd84970dfe109c640839f1cba34dc241858b0742292433786cf0b3208f450b808916121cfc2a587408e07133c59c4379847e0de237fc4970dfd036e24b80db167d125e2288703092e2ea424b82230d96289474389d2892f101c21383b719020e7c3898cf7092e2d7c731858b19ee008c47d8a32892f101c21383b7092e008c640839f0e2223ec51747138d961c163328e328e07114406d82230d961b745d487031d0e2742381c82f105a0ff42038429099a112c71686ed89d2143427f87028dbb390c5b0445195aa036c57884510dba2ea474386cb13411b76203839f0dba162c44186ed19ee398c57446ed9cc6267a36ec6dd0f5e1b2c4d246dd8d961b7467b8c8113ed1b76640896e88a308ac51284508a032ea44b74451880e0e7c38484510f5e1b2c1158501133d114664089f886df08340fd8bb706f20654473836e867f008c1ed8889067d11262438c990dba1b7a19fc3fd083e0e5c1cc845109fe112206dc33f01b60e7c50b87111a821bfa374c70513650cfe06d86ed019e0f5c1fe844b072e002c71684ff0a1a13a45d48713067e025c5dc86cb0dd10cfe0b183d707fa112c71684ff0a1a2ea474384d905fa30fc255833f083e146432a4713880e10a411586cb099a0bf42c2863d0956210461f47119cba162a387ccf70f5e28ca376c0db0dd91c263eb858a8ddb101c1cf86ed08521c24385c4d30b151c2620384290f5e1c062678a2e8dfb1bcc4cf403d883e00f2299c0891886083458440db8dfa14cc06d8035073e184c0b183dd175200d407384d90e7236ec69481350e02294a382c2b908ea1f4206dc5330dfa2ea447280cf175200d42cd840706fa0e7c6b0858b09b21c142148a4900e236ec6948241048a04d425e83a90c22036c0f2827d06be0d845d0812d14891c165d48ad48e0312340968c510b3a05442f5831318791bf629986fd0e021eac4d34703987e3552380cdbb006a101c1cf8d5b1a52162c7448981077a331425e84248dfb1bf437fc6cb13791bf61fe844b1d0e38b41eb84e90a1a13fc37e8035073e1b2c5d68d61130e3a242c546fd806a101c1158429099a0bf42c280710c7a20e471445338de61bb459c8e59073e356c2c580e7080e00d4038823f1a520f6c266873912b629ac2ba85770dce337471e8a030a651bee731858a8df3120464c809d061a2362373c4910dcd14ce1ed80231c7a0e5c23d853315151bd60cc83828de7133c2038428890b12141d4436589d20d92378c23d0e7d1bbe32387e28b8f18d42e344a387fe142445183950c7a10e409384a28ddb1b2c375c40711a1036e01a837d097212f40a583a701b60ea22b2ccdd07290b5616a88e2845f0ae42b24229845e08a2374c50912f11b9e18a86168daf13542c540db8abe036a362c827139a322c4bb46af84ae1f3c5b485b0867f28044bc833f13ed17b628883db1c7a0814010803b0bd91a960108511040a0f6c35245ed8bda2f1a352ce3d00ce17b62f68c0e8ba7107c29c40c58ba611340624387883e15a42dd8dfd070d19b60f286948cd71b44289465d891a144a2fdc5fb133118ce29e835b1879187e2e680ce85130d34144414589d2051230bcdbb16e604d411f875d020d181660f821b04ce098c30246139ac2162a302cd9911a917ee4f7808b157517e612f83f48747184430983a28bd700346e145d1826a08022e7c52310c117361b184228b270c34406411f9832047a2c8c47f0591162e0b98aa28a9b0f6c2888e3d0bf6082c2a645658e5e180c393454d8c4a11bc15f8848838b0f6c10580230a2238f42f681c48a93186430a855487231384214417382e60e444ca84070852133c5d48ab0807b30fc29c4011802200f2031c01100c515160088590859b00441664541802230c229cc01117c5147e0088bc08a330044319451380222e3a1fdc01107f5007e008801e892f157411884968a03157424bc4070852125c2c044e787b6144410284e71d3638f42f68ba689cf0f6c5b844e1899e2ac226fce470b990e1e00885bb0ad210042c883870a32174429181a909cd135e1dc88a888eb0b0c18082ff089a11ea238cc3d0675114e289821a87ef26c42d743f58c32185a02accc500aa0f5c5f043ef845a108a1f4c4730a9211d21c8c6cb15450e260958c44870f00442b4841f0802))))) (q (q (q (ReplayFast.packedGroup 6 0x2dcc122823f006a049c66683bb087e328401c837d01de01d40b3803d044606bc003809b16360de415c81b303ca09cc06e8339066619cc3168697062100f61be8b97118a11fc01e83a680eb00dc093806d0b760254099872c806f16ec2b4801b024e00dc4fe841f0162047c57c4037824e16ec2b4801b016200dc03a8a0f13ae228c240863d022501d609385bb0ad2006c20f811f00e900de0588037024e16ec2b4801b021e283c451863d08fe044a087c5bb021e054c35886d3062a0c4c5b5410f883e16ec2b4801b021e04fc4db8a97028700bc5fa413f824e047e4518d330c7a11f4089ca750941043e04b841f024e16ec00d80c9021e24144808a9707c63a2c63282a30ed1043e2dd8569114634cc31e847d114a25842688a768193142c2848ad0816300dc1cf81a5199900f663282a3094100de00d8cf7006e283c01e8075984a293201ec01b19ee048c54b803b0b7601d201bc04d0b7615a400d803919423364064810f007a00dc20f811f17b211fc66b8874806f10fc093837d109e275c240809d1756044c61081af016602c405c8343006e0adc167411f883e37f4299403d821e006c08f843f0079047e23f86b5147617445d5410f994213bc27b84e9199a049c21f80390af6166c00d811f021e048c427847f1d1631942b384a0823f2114426410f876e16ec2b4811f04d2043a08fc9b513c5043e20f8dfd010a16cc0ad815d0a52282c17840c98af627cc17b88c70a661ad453b4075881e11fc26882c880d736a41fd40438c3e2aaa01ec9e302d6275a00dc6cb007a010c6ff81b900361baa021c6cb127226f400dc03d00ea07f4203839f0192006c0b783db0a22047c03583030266162c6dd80430a9a1562021c28f051a10a40b68728803701d41cf8175028603245b984070086046401a806f027e059c03a8411007a08d411f81350036234c097848d106e13a42878d57021e16fc59f410f8a2a0f74138810f03fa008414a86bd037e006400a82cb020d050e203804301922dcc08c803500de04fc0b38075007a04cc11a801b83fa0134469827103561e0c00d86830d121a2c36c814309d2166470c85fd0f21050e3c181cd04e2355c12740c9807a01d41cf80c900d6162c01e8075019205bc045866a819301d402184110741020611984d51b8e0edc064407598e6033c0e1803d080e0e7c21383b70852133403a8035040a144471e80810c26042e10280e709ae11e2075c1c509f101d60e18075007a0d2c0b786f3145d020622a8463090901d62038043084e0edc0e1803d0a2238f421c820502de08ac214839f0b16135403a808100762e9c15089d88103144471e843902de00840b8810b14d501d62c584d50a22300c1f382051c7a0c5c0b78a2f040a1524010803b010221cc0b880e301d611bc62980750aaa050c0eb852e838731cc0e141f58bd6314203acd8d00ea02120e1c1c31bfe101c1cf842903ea1c2c1db803d1b7604d45c2820501ce17ac628865914a507d60e1840708522e1438141c3819e37fc1dc83b7007a070c6418a168387010c2038dff077200f41cf858b142e08ac21483b7040a008401d81710386355c2748c530d89070e59f857b018d047e288811e82eb317c2c54043807a1ba42f8804303ea00f40b789391679010e01e804302ea0f6c2888e3d040a07d42cd839f15ea182415f85fd0b86070a0bac1f512721bcc59a41118b5216b41fd4043808607d40ba8271009a0444136804303ea09c40268111007a101c1cf83d90cfe1bea0bac67b0087010c3748035007a101c28883db040a1a9471e8ba70c1217f45d785550a360ea42148455099a11e2021c6e90dda010c518803b02e909b65d48b5c82eb1ba4352803c80871ba45d486e90dda00f41cf8305040a0f6c288854902c60084387858b09ce0254021803b0c922f1c13680d1026a134c0ba46ed970200f2374c93903ea2cf2367c3730eb51b160d1801e818f022c01d8021034608045ee801f018e306a33dc64b007919be28585fb8472339a280c0e70a1608142dd83dd0f02135e2fe8848838b05145e7406b96fe0f6c00a81c500d50ef6096872c86970f6c64141f599b200f2091c1531bc104464e88b0d09ae2cea06dc25711d21f3a041c35d04d9016604e8111016501562e08237010500f649c80551106016406d805515aa00f45618aec807b356c1fe816701da14045d48e2d03ea204428684ff007a268a02ac059024601541cf858b01b61eac1a5436584662b221a5c34b18be1bf21a5cba91d122eb44bf40558246036c02c839f0b1609c41b6837d00aa1b2c62f8811133e25bc645847f134637cc66789a080ab0d941a580550bf608cc4cb436586ca0d2c2fd8055877a01522fdce8713410d961a585fb00aa0d922fdc3bd06cb20444b78c8b144a268a1a5c04d01161402091c05901b60e7c2c5812300b222f445c80db04e219ec62f8998824709c436585fa81930484323812306ca230202cc6cb0192356c06480db00b20d2a251c4cf09450d2e1cf858b1cb2317c33242cb84160ad414a834b0c91032636580c900b219bc06d82cb1586036c04589ce8cdf036c02c80c9059619ae5618a2e85970e7c2c58c5f04e203fc37982ca8c63222464542cb8e0a1b12064c05901b6032416544978416170411b82571a221f3c14a8015001e0d2c19d40c9892e032459c44979292) (q (ReplayFast.packedGroup 6 0x6bc4df80db15fa079c5a0811f143237e41db85bb0ad22c6c095818d164a142423f813c831b00dc0d7810f019226fc5a080db15fa079c58d812b0446041208fc41f021e032401b81af01b62d042dd8569163604ac0c6811f1649063609589bf15fa088c0f3810481b7043c0d780c901b600dc4df8b410b762c6c116812b046e095c6678b25053a04140ef8051052e0a540488189031a1dc20d7c10f163616ec20d85690a4e0d6c6fe8c91047e2c6406488570cc206bc0df81df03ce207c4db86db09d21b0c1db8cfd0faa155a0dfc22d19d906be4d58d2713f9065632c8a2882d701146e98d0d012d04f61ff858f107e0e52087c0c9006e15ec0b1810f027a05ac4cd8387032a3a1c56741959d2a27c209ec0c9032a05ac09e4123891612240914195821e15ec0b1816b070e3a1c01b8b2b077e179c5108b79019d05ae087841b0ad216ec29385af06b61502091c5030f81043e064803702d6043c4cd8195019205ac0878122832b2c644cc412392ca267a087c16b006e043c56c8123037e27d2091c16b021e00dc42b8ad8821f05ac01b8569032a048c4f8840d0b76133c58e8acf021e1092091c19502d600dc2b4841f163a2b3c26785bb024506560b58b1d10ae324458c823f115e27ba0b5c0c902d606bc0ca841b1922149c11f84091c7e0edc72283b112ee00a4038419582d606540dfc667192106560d7816b032a215c0e14195835e05ac1df81bf032a27fc0dc8d1283872c6450841bf8412179a0d7c16b0836133c23f85270b5e197c2048425076e06bc65f41b9805236aa035c3ff00d612442b241af88aa13120cac85702d505de6d580471ac607e4312882882d705ac01b8b4a82d7032409e8b1d006e15a42dd8c61076e128c5954123824e048a09ec0371385048e69988a308fa0aaa087c3b7094503266ec810f019200dc48d83870279043e6ec80c90246162c087857b02c600dc0b583871af6295a0b5c03b02d5048e6a080c8821f376409180c9021e00ec01b8177040204d40b58b1709a6212a0bbc037011600ec57f816b881213542dd8590824703240918dd90b1503266ec80c9006e2d1a064c037144205ac2c5857b02c6032430f84d3084605040bb417582d21dc20b5cdd902d505c61f789ed044e27aa0b5c037027a05ac50c8037123e246c0568bad14a905ae09e80370af6058c1ee80e709b21ce40568a21027f2eb452e413d806e2d1c01b8cf7165625945a540bf8572049405f40b1825a123405887a0822708fc2dc410f880212342a24105887e0ae405fc2eb016500de01b864b017d036e2de823712421f3a064c5bd04160f7415a8496817f032405f8037046e1f3c18a85bd01b60f9c334805681b708dc2de842b0cae14b2064c0bf01923a1c200848d0a8a006c428803704e2005c507829d0776125c4ba40c98036205401a80c9017e15a4200848d07f6101400d8b1b01b608b46a98a7681b702fc00d8b1b006e2dcc11f848d080216f411b8d1b0c2e14b4186863d01b60cd429a8d74819302fc01b8271002e123409681510b7a15a412b82371a36344408281a70626036c30c853505ca0dac14a40bf806e16f412b82370d5e1f3c5b480570f6e02fc17a401781fe005a05fcb0f107902c620082c30c12194425940ad891a100426c812d1b9234042588445089a339c32785e90426173a02dc141015900de06480370a0202c201bc0c9016200dc5d4810f0226006c09e8b330036136407383dd0e7228a401a8413007216ec2b4859b16e608fc1208245107236ec58d8135027e0fc40b5864f017e16c43348b95183e06542c685530c2e016c0ba40bf806a104c39c851b0a460ea43038cf880b71ce40ef805d00b602fc23c84730a7a1d3430340bf86fa115405283a9003e066400480bf02e105d66948a3c82e318440d981b505661a04371416b8802163c15384aa827f16ec20085690a7216cc3688d9e821f03246a080b1827e032401b801b0b760f74058810f02d6142c68c8021040a0254032878102df17f45d3416b816229dc1c38d5b13e504fe0898223006e006c2dd813f02d6278c01a8d291476123458d88150086164c30b416b812a006c58d83630d9d04fe20083870a8a226c2468d7b10e9044e00d80c9006e01340f88113150610041cf838713fa104c01a84d901ce2c6c092806f026a2eb4520848d025a31440a88dc90b3a063c0c8843308be19a43cb4113870e356c4fe40c9819e006c01b80c902d604fc1c58b890226263c1c38d5b12e905ae0648037003604fc1c58b8902260e1c0498975006a36ec09a8d29130a1364081c48d025a040c1898c1c827f00dc00d8e871665032600d803701922674200866e819303241dd802f0af6166c5c386c3071e078c2fb86931ae5032601b801b08023a1c06485fb15a1044e17c8902821f186417182e10c2a231c0f58550816315ec24782f6806f00dc00d8b5480eb10f422186c0807b30f43244037806e00f45b9823f024e00d403685bb0ad2006c1be8075012602c408781ab0df22934451863d163604c4117410f806a15a41be8b970df228f2058c037007a16ec2b486e70162228c6688a728163006c5994075803600f467b8b32807b033c00d803716e608fc2098035024e328421f80390af6166c1be803d00ea13bc27b81af013e027443b847f0d2101d600d8b97022e28f201ec01b006e) (ReplayFast.packedGroup 6 0x271451180cb082e2f4c5ef8b52803b05ac066801d03f7006c5a6416b819a00740b584091a9905ae0b580cd127e2efc1e683fd1b4e112c7168e8909b2003c21b82fd18c608240fd84aa85b3133c2698aac82d70074720801d019a133c5af40cd82d6007420480cd0e11084e10987f705b1033606680231b4e00740b58e431cba2ac216cc46505b22fc20b5c01d02d6033216cc3e7075d0a664fa82eb15d505ae204842902d62ea400d8203899e2d2a0b5c40908521ebc5d483d9099e37645b082eb145d056624683fd18d5033600e80cd08121c2400e80cd012e08ac39f83cb081210a40eb8c49047903361158203003a006c20480cd15be270c21481e7099e0c241eb8b4b047e0ff4744844b1c5a04fc4c4839709d2288409a800b1aae2d9c5a740cd8456080c00e8409019a10a43328e890f82262c2748487175a2eac6ab897d026a2a544ea40cd879608ac2048429099a03341fe8da708961f0400582fd09d236ac6ab858512d218f410484aa819b102421484cf07962bb44af895b03ce0c24735823f019a28bc17582d916c103362048429099e256c1158a8f17ee10740228e1702d6321428d852b16c218e422a8a6b026a056414c8af31aae236c24384cb05ce13cc06687068407007400d84090406109c21483b7099e31245a54203804a10246d388d1004a369c2048429099e257c4ad82d103ee113c1f6825919ba080c5178bad115e29ac11f81a304d9080e0fb83e705a200946d3895b12be2a3c5fb80450a3614ac5b0846d1afa220411f82031a41007600e8b58851f0ae45704187869a061a109cdd507ce008c1e786290735050e20a84c710562eea065c27d195a288a00ec01d12c62d541688439024e084a00ec143003a08ac0658da70f82002c27486a11501032e4e5822b051e2b9c5aa81e705da2d6c09380ca85db254c4a78bf70836149c3d88d2f1451032e2cd855d019609e4679841d008a0bba147c9cb012e2d5413e8b5b15562fdc5908a2884fb157437b8cf2828700740a1851105a210e44b1827d16aa2d1c0938e8b1d0615f43b4427d92c6024c5aa8b4703460bb20a1c22b028600741478e891c5a13a44e58a65175a355c13e8a28851f007414782f384561bc2147c22b01262d544e5828f08722d1c23f8e8b114209f40938cc2851f0f5c147839b001e2d1c176c47f11422d6c13483310d610a3e11584e91aae09f65738b5b03ce06d413486b103320cc20a1c01d012e0e2c1eb81430356312428882d1051e1d7c3b482ed04fa1db2176c5990bde1b5435b86a709f60f042af8e8a851f0f5c6248b5484fb11a40eb87648287007413e8143012e0bdc1768bb90d6209a43f3427d9c5a13a455589cb15ce06f606b85d482872d045528ae1028627120c6cdd916b5060e2d9818d1739042e0d08c58803b0bcc00e83db0a2208142ac8e3d08c611a4085410f85ea289a00ec2f905e6007401181eb03be3764065ca29095a2d6a00ec2f301ce0be411583db009a0e2c0658b09157a077c014875f037a0f2429e85470d4628a43b587690d3a105c256801d00e1032e5d482f904560bcc065828f16aa28a45a3847f022e29944508b5b0dce194c58d823d0ddd032e5d480e707b6043c21c80cb08f22d5426688f88197111c21c80e70456008c1ed861b08c2117c16b82dd05be032c6fa81df030609f41af8ba10212084e27c8b1a83072ea45aa410f9752039c1ed8bb108f611dc4a78b5512a628a427f850d0316060c109810f022e299217cc7af05e70f6c1798511040a38f42ac85ed012a11bc74d42f397520bca0dec75f0e7e1db41e486a903790bde0eb847f09b62d6c38d82f5882a1dd2176ca291556356c5a341bd8b321884176876905ce06f43a742f383ae08ac11e84db0fc1084e00c821281d704ac07542f187aa2dea0e3c433038d0bbe11f86390e0d0bae25681df048e0f1c27487f90aa50b8e01082e1840a07aa0e7c22b0aba091c20c83c7095a2e2c3aa8c81158239cc2d181cf1c6e00c41a4868085ab04d456042cf84561612165c6190c2a153a164c6ad08b10b1e2f58106857f022426c8b0901ce0dba0abc15718090ade113827a856b08dc22842b383be0412137cba51a45074e010883104722e5c1a981d304de2fcc16a8d1683870f440df81c285572e5c16381d282eb1e2c0ba8778854f0ed42e2426d8bbe09b2150c4d3156d084e0068212807f0f6c01f429787f2114a0b9c39f02e50a3e1ec832c851b100461b427384e60bba066c627019909b62eb832684130f3429840ad82561df201bc0ad114a02b466c80ad0a1600dc20085fa806f00dc1048b4716962cac58e89c284d719a41a985b0849f162c54e422f969632845954213886a018e031845e841308242dd841b0ad2149c1fb42098b7602b411c8e2283e304bc2e441eb80820f4c5cd41d781920d1c55541cd89a61cd20e2ca0f175a29320e1cd631b720b920cbc15503e5063e0c784e3032d06fe30d83a4832b065453241af86461d4418f832b0e8906361ae83590b6904f618c87a30f361e941798798823f2d546508b32821f219c08040db81b61f3413587eb06421fba06dc35f06361f32064c4d309c102b6056810f0192267401b8ad701b627cc6968c9081b7043c0568037116502b608780c9006e06bc4df891b01b60e1c50c891f1642399454e80ad14a9036e08780c9006e))) (q (ReplayFast.packedGroup 6 0x1be20abc5a503d902c60788cf701ce05941cf804107a621cc0ab80e709b21ce407880cf006e15ec0cb816308461d8c15f81e108161f7c71980b10427244c50b8b8b000a080a058c4d901ce00e41bd84230176080c4fc8423024a217c01c837b057202c44ed80b9890e027464c86df188202cc057830f0172158c1c68443087a07b40dd85cb033619b2101c24717162b0470e8e73006600c409a814d097212fc0c883e50b4e22142b186810a4107862118a3515e22eb415c8125016229ba0cbc0f108021364067803716b6253c5738423057e049415c8a29175a29945c58dc900020c1a0abc165019e03c402080e710e600dc2bd815702c6065c044c3b50111065e1cf81851672229c50b41858072065c1bd818512ca2bb20c2c40b030a10a40f281e1099e25745178b8b1582091c018814d097212fc34a83e50b4e1afc10a419792ca2d820c2c40b085216dc3804157806e2d6c4a9894f030a28a4044c08902ad06165aa841516660104073887315ce091c0388001084631cc21f8c3a82fb28545d68a5082d70aac68b416582ca03c401b801b126e15ec0b18e4316960afc2108a210a26123409f416581e200dc0678b5b168e254c4a78165057e32045144165966603c401b8b5b16aa05260678b1b0ec604ac66c8ae7190228a404482b31611040e4fe8149148103de32c8a4114aa320453140f1803a033a063cccb00820f3c10940a18c320eca00ec01d02062cf400e8103018e0594050809701e21bdc2048427076e39742c5804505d22ee428d88db153103c672084d31126223c2c5898d13c2073c4578bdf1531028607881650812040c00e80a114a6108c00d81151656109c20e8045076e0ba467e851b167e236c1778bba814303c40b28409014204b424681530992108c33481250f8a10a425f877e81e3031c081801d014203c45298bad142d03c6049812d18e61cb2066c3b511fd031e0b581650812040c00e80cd02fa03dc214840909a6162c51d822907a60ba428d80c716ca2a6404c855d0b4212fc07840f7881210a40c284d30b160f4c174851b0812031c5b28a990aba236c2d08707097e03dc386417d819a05ac0b2809504063902066c01d0206059400d816b014205f40668b2a82fb05f400d82e3141a2c4c70e8a4a82fb006c2048429091a04b40a880df0042133459583d301ce2bec0f58739032e06320b5c16b02ca040c00e817d0e4908a63998a8c830b134c0928a8c82fb0224179416b82ca040c050801d02d60254179416b85e608f4204804d02d610a40be8a05175a29120bec2290036102463984270f1e05f40c481850f961f743bb83611bb619e435383c482d708f4114812d18e61e3a0b2c01d1666040e03b81651466040c0b2816b1d2a274a0fac92f0de105ae0b2807714660594081801b03ea05ac13e41f58206006c0b280a103ea09f655a8b4d09a638cc6ec8b6283eb006c5a68aef07aa37645b180e7048e16dc5608d4703be04d40fa8a6c82cb040c0b2827d052310242148e9309a6265213ec10300ee0594204842909a627a42c588ad1162073c6ec82a08407134c0fdc2f10b1505960b28103081201dc0fd8e9312f907ee0b2810300ee07ec010801b05c228820fdc9f9003636545108dd9146905960b288cf0206028421184091d26387409283bd131505960b2810303f6039c2118021003638740a18a5c83f70594081840903f602820c8c12d18a2064456e85ea83f7039c27e80e709b204b4246815101be008421383b70e72063409a815500de07cc0148066831b039c26c812d18a216745d082910bd5059608180770142059446782f282cb063411e842304561cfc0ec87cb02ca05f40c082bd0f1e1f7419487d083b3006c0a48a5d147e36fc6ec8a6e831b04b411e822b0f1e1cfc0c687cb03021f74211832f063a0ca43f187d917661f420c6c1350b3a19a43f284bf09b21f82081cb5900ee28a4081818d15562c844e5418d831a01dc0818a2915560d3c6b0802903b1063603b810314522aac57384f51ab60f1c0c68b4683ab08f426f8944828708141a041038286028426c80771452272c4678677026a05240818a6480970b7416d804b0a3d050e03b80a1129e254c4a689511452073c5ad85751bb22d1c01a8dbb1a5204d45328c5109b2039c1ee812d091a0544373800d003217ac1b4863300c502860508b5f1c86050a0b5c2e303f5050e0508b588197006c595406388f611e421880628143032c0508117881203f600d82030851032e5aa80cb08fe02841bd807701fa11fc7458bfd07c9032e00e8b328143032c03b8117014210242148427099e0edc0a18dd916c2365414c414380820b8c1a78b70822f02840658409021f3a4c46840cb814200747218b388143032c00e80a1022e376403b837b021e2b846df8b52821f11fc08780fd074d045e596847f022e283c20b865b1bb22cc208bc47f083a0f546ec84b505d22cc422a851b04fa050c04484d1152d02860658041003a00841ea8dd9040a2dc405081eb069d02862018b2d166211fc0508a97012a13441748e170a3611540a140fd824e328421f8cc281430334507841716ca11fc48189070042196c08b8b31149a106c050853901fa2f2c13381f303d50336010808903a9032e00e8b3300ee233c59980cb139611fc13e837b1452105c5e983a7047e156c6498b5a8197) (q (ReplayFast.packedGroup 6 0x85c08882510bd20934172410183fe00ac20582331aae13a40378235175a04d42ca8c5114a5026626c840b02aa2eb4527812d08461234015822d024a0ae40378135020219f404c830d01662e8c19b41558056102c00d855d046215fc72c858109da13cc2ed88af00de092425f85a11c6a1ae4211864112261a3c25c837f053d03ae72180eb02aa0aac0c08e870b16006c5a780f516990606744844b09b20ff41eb839704aa0234005800f08ce2e0c1f883f30e8e12aa0aac0eb1c86055400b817d883a0ed41048dd7079a385c0bbc7c108b61434606415596c231dc08fc1d71c6503ae721811f02aa006c0bb80eb143e25cc4b189f081d700ac309801b1d1203ac5d68a5a81d7258c00d8e2d09d203ac6ab4177803605540bb8e87143905de0aa802b0c263a2400d8e87175a29620aac01b199e2d2400d817c823f390c00b811f002e06040aa87c109d20f2c62487c71aae28d20aac1770796369c00580a1089610dc00787c1115e055411f85e50a1a09b20bbc8af047e05da0c0c39f02fb05f45048a2d184e08cc71c417d881200ac0c08e59084622bc0378b610aba092471c8d570bb625643228641097e12e40be41818be208c41b2417d8b4237cc26e8e3506fe32aa050c61b014105de6d387c10a1a0f2c2258437001e0ff426c82fd18c608242e384aa82ab016c33b411f823e1024667842302aa0ff421484cd079a17c42258da70f820bf4007843718c614341048c0d058612ac3428635043a0a040bb4155945631a4533411f881205540488e41099a047c21182d9084e0edc2f8844b1b4e0aec71682fd001e318c28684750af20c54136821b02ef0a0c13f8756823f13341ff811f046e0324211816f045a1cfc22587c10b121cc20b7c4d314f905566678e8916bd05263df87730f5a07843dd411f846e15bc0128517172e1d641438c6e821709542ec801500fd03ae1198231158d03a620d83cb075a16fc29387b106b605da073c9e5006e279a06dc5c10529031623f8bd48173106c05883d1075902c62df8527083636ac0bb801304ba09ac1ad85b107f23882056c2370431018601d8289030e0182008c1a31062008418a8011055e07cc68b405f80be1ebc02e405f80be033a031c12b179e0d5c27c405f80ba008c05883d900be07ac29d8543178a0f9c63e405f884601745d48cf700be006c5a680eb0555017e02e8cf701622ea41ec80e700c6081443985111afe005463e854907da017c2aa85c3089e07042b885ab19ba09b40748b5480c7017467b80b10b8601745d480b1102a0ab458d83d901ce008c0568b0b11aa077c2a5854300c62ec4266843916da02fc57040ad80ba2ea45aa805d175202c467b82ad06ee08f458d83d901ce008c0e080ad0316062439c80b9110e077c29d85431c8e09e463e80db047e0f9c66040ad815a052205cc05d01ce1e7400a80b119ee0f6401181c10e72018c312810a81132d9418980a480bb033c02e80b119b2170c04480b100ba376410281a30042039c26c83dd10e6018c02fc53f02dd017602e80890162070407384d9057e0f7439c405d80ba017c05c80890162032c06281c110fa047a09fc2b91629047e20483d50036039c26c873901ee05f421482130845044609683151bba34c205cc0c50112044402f805d07aa02c401c81c101ce136439c80f7017227e4156811e817300e409f8c73146a108c11187df06f602ec42f89db057202e209fc22309b2039c01c811f80360dec2068e590846080c70e8a6e8223017c02e801b15be006c510808901ce006c08881971582003409a8c51027d044600d8b4e818b0174114405f81120f7402e82290162039c26c87390382031402f80f78802136409681db0576304c680844d1a790316514808900ba08a458d81250842144c24680f680bb0174062801b1bb22caa062cdd901121364073805d006e283c4938b251b7604d41ee81910389017602e8037011202c411e84d901ce15d40e08b0907ba08342a5873911aa18140c7847b034223dc68a84a7022101766ec803700ba006c5a6805d018a006c51081d91311031604484d9006e382c00d812d169a006c13e87b880bb376402e805f98e6065202ec0b1011200dc11e857503821234096815101ce136408f800d001e017c02e8c510342085c39c818104c6383c26c862504ee0314161411f811202c426c80e7025a12340a881c107ba063439c8155187a0cec6fa80150c4a018a044c11f016207040c281b103ca006c0448b26836306140d8811f05320aae00d8b4a8533259408f4185830a2ce40f2ce43023d06160f28cd9023e06140f2c229023e006c0f2822f9bb22d2a0f2c1e519b2079408f8185803600dc0c2811e842b006c51041e5842a008410281eb023e006c1568b4d03ca108a10ac11f0162085400d822f169a09f627a8ade8453170c05841e58256079210acdd90b85079632384f90b0a2fbc57b4149806e2d6208fcb33023e05240d8c0b1038202220a4c1e5006e2d545ad8149168d047e0f2803716aa28a45ad82470832336457385b7023e06c403841e58162170c6a08dd916aa2ccc5ac8a29168e08ac207847f006a108c55c812b00de0e242c284bd09f20e343e941979b9e0edc0cb41e189861dba0d8c43f024e06c44d74197848e0c240ef806700522e2a0b2c36103ca09d2074cb47145229941be803501d2) (ReplayFast.packedGroup 6 0x34404c84e91b2627d426988d6814b07f40118b9e813301041e78b7c80d7135421483df07c201aa00ec01d0812009c04581cd085100760138271003a0254063406b804e008c090849c804f009c05289bd0812006c05289c300d61c7405288d080d7006c05289c300d603dc7208027013208ac0528d5709d21f0433240f7814a2752065c3cb1b690326168857119b9029605280c907ae009c04c806b0456006c138857b022e38b427485850afe18f41f084290196134c12740cb87fa112c1cb800f18923a2426c84ab047a0a5a064c06b004e026411580a504e20f3407e809301ee03245df851103ee35fc1f383ed075a096406586a10a4e0dd402384630a9e15540e081df0392337413c86630225032e08788af089e08fc72189551cca33740d1826d14d1032608886a10016369c08a8e590192032c7218aec822b390c5174111879a08ac2048af1085233d4266823f02220ff43e0844b09d213fc28682fd0afe161444586c6822339ac204810f191e032c0b68e43155d043e7218a2c8197079c735835f019503f6052806b004e026400ec20700390296013801b1656009c0528e3f076e03f40878a1681fb009c04c8b3f195a285a052c02701ee1024052842681ef01ac2cd8027013200762bd801c819710340158e50814b0edc7228b3e8143170c078406b8142006c0358b4c81430284743802700d6032a050c06b006e2ffc07e406b81ee009c03580a5014225e44dd8e5d02222642052c0a101ee3a1c05240f781421024468406b8142058c4e980a5083a0ed454f8123014a0f2c70b82e9083a2a7c2b78045076a0e7c01385091d021494236846508c201ac332846b02620522052c02713790286013809904e202840368093014a2cf41388cad115e08fc07b871d027903de13880f70836149c2ba8cc1179503de7218b5c814b058c0528e87006e32b436e40a5806e00ac206806d014a32b4488815518ce03dc52840a5995a390c59b40a1804e028401b8b3d040e1c747218a2a8143009c04c8271014202942048427076e04545098093027b2efc2e181f4822b385c20e83b5004e058c59e820902dd02960508e3f014a009c7438a16814b0edc2b78163076a1074174851302ee1024292848b0da230fc1468d050a6e0edc21484cd0c0e0602050c0a1004e026400ec2710b860072050c027013238fc1db8115114a3a0421c80a1014a083c51640a59d0210e413881711c66133c4fa8a0903ce02fa050c80b00160284284885b001e0ffc74088a50ade058c0528597043e1b7470b84630ade10740b180a5004e02642b78d3302c638cc21184d319ba113c035863b058604c4235821d17da04f208ac027167e38cc0138702814b18041ff841d1c2e34cc28c843110ce124a013c01b050a270c052802707a2043a052c285014a2752087c41b0aea36ac2938b770052384411f8e66804f009c142811504e201dc4be40a5804e045413880770e3e0294205810f0456157421485db12fa091c0e78ac104f605b4404410f804e1c7c4e940a5804e045413888cf021e1c7c0528189025a13641238423056e0d7c16a8192831304b400d802704e201dc205837b12f21ffc401822b0aba10a42c084cd1be61ee431584f109d6120c46d84b70d82315c35d82430a41029608a871f081602940c484290eaa12fc5604189814a091c0138d47130d0296013827100ee0dec4bc8c7b12d5009e142801b13860a4401b8027050a2752013c10f004e0a142bd8163031a063a013c7df076e0ba470b857b02c60e2c1da810f008a10742b7851302ee123424584d9014a009c00f85250da206a414686070c46060623a860a821f102c08741158302045472e8994822b02640c080cf0312045400b818b006e126c24685130842063641a80f6822b108c0678099016e02640c080cf031a0ee40c889871382045463b865912f10646067818100aa063e391898b0cb225f20c6c37b053a023402a8255130e102424386df193204d466f830d00fe156c600418b816e274a0c4c181139e06240958422831302640c0866503dd061e1c98ceb09410606142809882fb134c4f44177834608e44188513052e0c4c68a40998132033a0b7c1771bad03ae13981b2813303ac04c89bc81d70264075801b138503ae00b80e9002e390c04c89cf01d605bc0be897b1d1a25b20b7cc7712f903ae04c80eb199e274a088cc730cb23a244c340eb8132390c4e780eb13aa2efc72c87c109d2364c0b740eb802e275474483cd07fa369c22587c109b2003c21b82fd09d2143460682090956355c10f868481330264075811117ee032a088c017013203ac10386310e2103ae04c80eb0cc2032a075c0991c86005c07580e90b162c8410a40eb81d6095c26c844b07fa00dc2df8e2d07ae0fd427f850d072e30fc00784ab0f0a19546048bf881d7006c0748b4a819b0ff424685d28133390c00b80eb0132006c5958111019a397454c40cd9672060400d80cd083a06162e082b48303044459e80f51535044600d8c771655026607580990221055650a8c0b1531044650b8b211535026600b8e4301d62cfc59c8099142e006c595891701ee2eb45294101845a1b8204cca171672006c04c8101121a2ca45698bad149e12340968151022104063ef8ad5020223bc5d6869b148a04b40a887670223068c11a82b1025a136443182bb03a2)))) (q (q (ReplayFast.packedGroup 6 0x9e441c80899b3215d41338089179105ae036816a84e7191c0cb403f807e017a110c48d07f5080e0b981fd0406073c0ed416b804a145c0b540db846e036a0c1c50b0ade33fa094c3f5030504160948104817f08b405f41858f4e06120b2c22102c9053e11c814e84db17841364243834e3522063c0e7018e090c0e781ee84d71a641884263845a09761bc842d061604fa003c125000e0a7212ccb65020720c418980108037006c081425180360a3a021c01b0085093600d82c48487006c40e42298036207a112c01b1281087e00d8b56843b006c4114217803621e210ac01b1285084e00d893a841f006c48e420d8036246a104c01b1551081e00d893c840b006c48c4203803622620fec01b113907ee00d894c83ef006c4a841f58036254a0f9c01b129507c600d889e83df006c4e341eb80362b8a0f2c01b1685078600d8b5883b7006c55341d980362c120eac01b0785073600d8af88393006c58341c580362c0a0dac01b11bd06c600d88dc8353006c470419b80362d420cbc01b16a9065600d89b68327006c592419180362cb20c7c01b1665063600d8a968317006c48141898036241a0c0c01b166105f600d89c882f3006c5a9417780362d6a0b9c01b150505c600d8aaa82df006c552416d803629320b1c01b14c1055600d8a628293006c51e4143803621d209ec01b14bd04c600d8a648257006c52a41238036290208fc01b1689045e00d89be822b006c56b411380362d02088c01b15f9043e00d891e8203006c5a340fd8036271207bc01b139503b600d898e81cf006c4d540c78036208205ac01b15a102be00d8abe814b006c573408f80362672035c01b14ed01a600d8ae080bb006c57240278036231a00eca2900370074013827100be01a400d80370542390200ece5d00d2007400d857b004e01740458c5f01cd01a6013806b00d2022c02f811e80d73a3401380690116017c2058429099a162c1ea82e90a4a10740b9801d0552006c200857b02c615bc289828d091a07c2034ce5d004e102c00e806b00be01a2035c01d004e317c4f4406982fa10a200ec01b004e336400e405d803600dc013805f15110076747806b003600dc00e808f014a01741508e5880bb01740ef85b7019d01762c5802707aa373c036809500d2034402e8422814b01ac2068391011e006c2e082371a36108c69d8100811f01ac53e401d80d6007454d405d824a001a00dce5d004e0174138805f00362ad202ece5d004e0174465808f053a029406386b3004d029600d80a5004e023c02e88cb053a162c0208dab156627942068a79009a108c548822d0572001c057838d03da06ec001819b00de052c34340af857208b4013804d017e02cc000809b1c2209243434007857202d4057838d000e07b2052c02718be023e00d802700be2a1a02ec01b003a2cf200dc4090fae023c02e80271196006c2c580a513be0d3c6ec82f113ce36fc4ee40a5804e023c02e858b1196006c07680a513b903b602e858b004e01046d58d9513cd017600e8027016e0172047ce5d003a023c013827100be2a6a047c01d004e023c045805f01f9023e00e8a1700371034047801b0852134c013806d04e2017c04a81fa8037103421484d3004e006c6ec808f01da103421383b7085201b4138805f012a08ac26784c114f6259c45584f5044a36f4167855f0ac217d421e81d50c99006e047840d01da10a4013827100be162c36b806d012a006c115827115be24c449a84f5044a36f4167855f0ac210f4221864d06c608f439e40ed881a10a4269801d01da023c013827100be224c44781cf1bb22a62047c06d004e03dc047810f00be0254178410f804e023c05280f6811f023c087802701ee10346ec87d7004e017c5388d951511043e013808f00be007407ece5d14fd023e747802701ee023c6ec80b714fa365455b408f9d1e00740478a9a81ef006c58080ed016e3a3c2c540ed8036007459540c78b16029601080810285023e62f802680d7009c00e805d011e01aa040c1fd004220dc11a8b9e80d7009c00e8c4b00b9007600e8037004e03dc035805f17520b64720406b822a009c04080f700be03b400e801b0b1601ac063833f1695020601380f700be162c03580c7003602045d48a1a80d703dc00d802700be162c040801d13f60294495806a814b03dc00d8111004d020608a802701ee020400d801d006e2ea45a4840d0149020608a810f0036103407e80270102108a088cba915fd043e01380f700be04542c540f7804e007401b80f70116044451940f7804e044c206810f01ee1bea087c01d004e376408741118222045601381139bb20072088c01b021e009c045801d0222281c095803f0b161b5c62380808223043c211840d003a009c040803f0b15043e00d80fd804e2ea45a540f7803a00fc013401d804e2ea400e40c7845601aa052c02700be1bea00ec0a5003600745a540a5982e009c00e858b0133317c02f401d804e33dc2048099003a0b642144099804e01045bf805e803b007404c8095018e009a04cc01d004e01041e78e4301ee02640528aea8133390c07b8aaf003a28b40a084d312ae009c4b3840900820f3c026823102763584700820b00062f1c068809902f213a413981b481ef009c00e83cf008203dc052cd65013208d405240f79c862ac4721801d004e0f3c020820b178e) (q (ReplayFast.packedGroup 6 0xc40c74051803601b4026809100a62c840ed823b00d608dc14e8423000e08b415c80511c91014e1bd802b0036024c1188dbd09ea031408c80d700a602ac0d640c5846200146ab8208812701b414e800500362c84104806b083207fc11a801b00da0134048842304662f4c39b823f00a208d439087db052500c604980310036037c04980c501ab2ea407b40c581aa024c0188cf7083203f4268847f028203142cf8dc481bf33dc07640d5812600c4002801b041205f41ec802317520cf40bc8099887226d2049c005003600ac04c80d501be035c049805d0392079c0294093803600c404c80df01ae035401583ff195a02bc61983b70125037e0028209195a05ca06ac099006200140b540a181ae0ffc61983b71a3e024c02e4099999e00c600d8099006206ac0ed804901420762018c0990036076c02481d903d60fbc0184049800a23ac10f40318132001410f801b03b600c40f584190276081c1128127092a01240f784230266035406880d91b8a092c12486950d5614140f783d9071607940ea8ccb0bc60a2c3c640d5839605141bc40498036012204cc0310132001400d8209019738bc21140998f8600c604c8197000a2ea4716896309d200c40be8d93011d00c61eb801b12c600ac0188d6100d500c600d806d17520244118803081932c84104403187fa108c01880d704b9026600d81db03362ea40f780d707fa0f5c04c809384c6108a00dc093003502862f881ea813307ac624819a812702f465680688037024c00d80cf199e0782049c01b017a01a40158b8b012602640674093803602f42ae816700d200ac5c5836d084608cc04d841917a609240cb8b1f03ee024a04dc3d707fa1364716844b09d213fc28682fd0d8e160a04cc5f10149024e11881270c8e0ae419c80930136035409f409386ce32ec64e401b80360014050818f016e078400dc0bd083201a400d8127195a2f4c11f8093039a33542e08d11046e02b405a8199061a108c11682b91a9607b2049c069017a006c6568127087e11fc06785c10131006e0c7801b00d201340cb81a5175a04c426c8401017a1064002806901be04b415d8c1308461944327862f024a323c09a8c510ef6006430d826e803703240c780bd083201a4026806d053a2f4c0498247038a04441e88c73191e1cac096801a81930014034806d073e2eb421080cb07760322065c18b031206440b6840109b204b46e48221088a15ac0e840c9817a1064034806d053a2f4c12381c50cba048a060c1e7017d02f6002817681732cbc1c140a3824e128204cc237030d01a604c80f68097087c01681e4807f022c0f780f502f900961c28208802709d40d9823f0de900160128037000a2eb40b14005975a108c0028025027a11fc323879512c10016009844b000a13641fe8025006e0f5c4b18e2d072e0bf428684ff001e00fc0258c3f095617fc11e857318b9012e5d68142807f004c1fe844b07ae0e5c0078e2d09fe14344b1800509b20bf4012827101fe30fc5f484ab021218f421182331c3a052415c825713062f5a012c03703c200fc00983d7000a017c07b80250836149c5bb8d2d11e900960098005007e01b402f8e89006e03dc04980a3004a108c4698377047a09cc3a1402580260f5c002803f00be01b401282d10a220e64025844f07ce0fb40d18bd3047e2b2c13680c8807f004c1eb803f006e078201fc01304e203fc0748013000a3a24325803f01ee028c0778069084631cc1398c8f17a60d1458f82331d0604040fb80a50876110474582b90abe1584135833680d3004c002827101fe3a24089821300d208c45e9823f1b7604d42bb86e7084631cc66e827304a20cdc1868bd70032003c338850d073502c631b8c9e800b00140b840318846112c1fe8c49072a01ac69d84e904c60ae40dd80510e910016018800500b6105c647824c800b00c401b80130162048459081ef000a106c06540b18062050420b80131ac2323c01a80fd02b2045a018c1710162046401b8031000a356c0f240059ab60012018c01300460f644da8439072e0f9c6da4005936a134423f8141082e083c1028d61088210ec24f8005006218fc24c869f0abe0b22058c0131752358401a822e814701b42098bfc81130dec63c4013806e063c00981e080932c840ed40138026012405880b7082e18740e280b917a6044c11f80a280270124044804d04e2233c00980b0817300ac2098b731b7632341228241018202e2009c02b082e2eb433b8d27026a05340a5823f048202e4009812b0147106c2938dab002a23d2009c4d9025a12342ce8c5102a219a400980a3097636ac22f40b986f629241dd8b89170e1b0c1c783a3015207a40cf40b1809200ac6b081708113067404480b1016e04445d68dab0246004c62881350ced02c60158bad1ac228ec12780b902e5022603683bb053a2e440da81b10179012602480f680cb356c0c940498092022402f806502e10226024806518be05c2032cd5b020101260328dd903de065410e8229011e13d465080fd016202245c88dbd09b20edc21c80491b562ddc0d080e1185e358a058cdd9045208740ca81ef016e03b4058824c80cb192c03280f6811303b40dc8d6080cb019402f806d00820f4c6b28049064a106c0df893f01110196010806d00be025402083d300ca077c1928d650092106c0df80cf0456) (ReplayFast.packedGroup 6 0xa9a018c00103ae065c0b8810108fe00b401940238046032c018403b8002095401d403f81ea078201ec031033500ee0eb819702e211fc01d803382ee00dc0f08121006500ee0008171032e03440168101190a04d408c8d86806b000404587fd01ed00ce6228422806300040b780f502f10076000801d005a17e40f9402b803a00b40f9402380960002010c2cb0535007e1bd80bb082a00bc1dd8cc51c5632c405484570a3a110c152400781ee001c0194013808a301470b8853108500360bb8bbd0201001e21180f7000e003400980a4803b0ed4087401399b2000400988cb0896063a006c001000e0294010803b002600340c788cb034608e400f400d8bda0002003c0f7023600040b3801d1752063c4658007025e00342b782b9000e059c09780011752063c4658401044201e403d800102ce2ea40c788cb000e04bc00984a507de02e418683330002059c0458042800f00040b381ab0026029c04582b9000d00760cb80f70132004a006c11b01ee00045d4818f119600dc5d4818f00460ae40d58013089a0b0c04583ef000e0074009848d000e12a401d807f0e76084408381af001a018200ec01309521234289807d01f208641c1800f0039001e0218006804700fc03b401f838e007a009c0230026000401b802a802700c4000808b00be04cc0008023002600ae465818e802733641ee80a5080200c4084802b0066108c11383630002022c02f812f091a0ae41998035061a1cc400984cd03be212c0bd813501a20b1a019c0010116017c0b84031806606ac0158423044e00c40008c73119600e401e81970572041421f8ca101661e7c27b84ef013e180c18087b50f66190c306888d058100f60008031119615bc01580010062232c211822718e600cc200803b057200d41c083eb09660884266847d007a301c09a8087047e39c201ec2b90002232c01c837b0116017c01d804d03fa082420a80bb14760f945d5809d00b2158c09a8147027e01d40438675047e059406e403588460004045805f0c7a010c19c4033814a00040188cd9119500c6011818e8057000404580ce80472f9c01a802b0002141c011808b19ee0f6c1cb839b07ce0fb4274803d015e07ac1158033006100f62748cf70002141c011808b007600f40d481d9046201041348d69010611c2020c001011633dc0ec8d57039100f627480010116017c1118033007a08246ab81da807b13a4000803b008e355c0f98041010e04d4028803d034e12bc00f80fb0091014609a800102ba01261b88154808f000401d82150082021c09a804902ba011a024c13500020854020803b007a069c257801f01f6011e1b88162808300ec1328261007900ce000803b04d2080444480331ad100d65d4819680670d74238403183d6355c02e402b97520004045805f00762ec41ec80e30f3a151c1d5401d80c206ba000c001003900a6045849501ee059c670823701ae04740158423026600a408a82b9045a1fd2014c4950116059c014813304aa06dc189811d01ee035c1388017076a0d440ad81f901b605fc0eb84db0ee500a60b3802b0bb2069c0db8271002e00a4018841d06a20d54002816080630dc4095402b806e022c07b8167005e00b46d780a1030100a601b8167026a0d4409c802782aa00b4095401b887e063a00cc3f90ad615b42c3860e802315bc110400786e61e6a002c2d705be011c0e14003813e10ba000c01b000a02f412380011b8a32041274001800a00441118007017a006c0368271012a00ac018801901da06341e98b8b00060004639842309be1b3415c85a50e91006600288eb0179004600380bd000a006c475806a800f068c002801b017a00ac5c58c810052001c008820d049e081408b810f041e00840e7801f02060122008c007017a0014138802b003623ac0f8889b01da09641014007817a0014560801b00b500160028177000e006c0b84007883200d4020813b000e00442118119002e00ac002801b00da006404a80e7035200cc1e982590572358426f80030002055c3a44019884600e408c802b1ac2371407b81f703ea000c11f8259015a0294186822d057203ac199401189ca04c2003c007006a005c015800500da00cc20c802b003608dc2b782430022023c01381151ab22dcc6dd8149047e04d410580191a220c4c00a800f0c9100465cb81a3047e094c0388b73026e00a408b810f02560084008801e8067039c0e980ae800f001c6ad8110800f01040d580350232006c0368423045a0ae40288007006608dc2b78052806701b402080350846001c06c82b9045a106409d8039005636ec0378073041e000c019824b0d1a35ac0d94053826a05a46088019843600642ee40518232006c036812f046e1e2415e82ff02be0bec0ba4041806a005c01881cd00ca00c402880b5005606540c48119083201041e98141046e15bc12180731ac208fc0018d11015a003c32c816d0626108c6cc822d0572366c0334051806233540288b73032501460158031032a006c036804107a6014201ac0530056006c0368d61006a02046ca8091053a029407b83b7005201b40284091869e031c08882f1015d02066b08035000200a400181190056006c03681d903de079414e83d3084601440f5822d0d9a0ae42d2405181023592015c051003600ac5908172805700ac002801b17160322028c05100a7))) (q (ReplayFast.packedGroup 5 0x108c005806280230024034802908fe00dc0bb841503ee07ec6398423005600440c7801b1942022401780a305460cac04f80b2802300a44528a73014a10e40604009832e00060008009002205c47448005026200b400a40118002004a004c009002200a40c783fd08960e7471684e9037a0292008c00100410026000802101aa063a000c00700321364743818f005200dc00e8001006207f4127820917122e1c0f1801e8003006426c840100120f44008800080633a1c0c78daf020100660fa8019091a122c0a78e870052001c2118227031e00bc0524019800e00c40e0801908020fec01980350896063c01881c1003210041fd8009006600d421c8cb1020100d60048031000e3a1c1f4818f01a2386c0804033880200c40e0801907f6101400484551d0e063c003810107763312018c423005600a400384011d0e063c0178183014900be09282b903ce013c0dd80bf071a344a006c13500190076026801c80330fb400c400180120002009c021031d00060098000805b11240004005800a03c2015c0050ec500a600280ce804f00040028084804b343400040239c2e0002010c001000a01da00ec005012d005e20f8000802b00142e1400f84d20002004c41d00010016000800f135200040078c77000a00540f04005800a0df408040058002003c0028009002e1b240a440178002003c05b80170d9202d200bc5f118f60172004c005001204ac63d811e801308c400780b704e2005c00280090aba3104464816d013604f2004c001000a022c07b802f02aa02740ee80d300120c342ad81991b0900560008055001f0004002800f1476005401286e506a100560008005001e112451d400f800235ec002802102aa00dc0b18bf7025600d40c783d7081e022c07b802f0b7e097c20f821704e2005c2ba8b9300ae146c07283a9002a003c22a8b67003a04a4061802307fa04f404c87868047000405885d28043000407a81e10002166c0158021083a00140118029030a04f2011c001021a2a4c07940218b3635ec0008005004d007616b8d76801b075c5ba8170800b000400e800504e2005c3188bfb17fe054c046819708fe003408581e0803b000424d8005805a0014000802302ed0016000802d005600741388017083a0aec54783d10a5600cc00280310b820b340104031800205c401f8176805b00045fb8001003a00dc01680cd031d00ae0158000805b040401a81e0804700b4080401d82e2000400e85bf0b8200f401d84db004626d454783d10872290a00ec001003a00ec26d8271002e00c454783d11c2e1174295803305ca189423d8439032e26d40b84033800209c400b82d304b6) (q (ReplayFast.packedGroup 2 0x229473580a48007063c0088009000e00a466683b71942339421f800100720dec093803708fe3a0c2f981f702ee040467980231cd624b422a8002800300040048007000a003c639800b001a009a008c0110b9a00a2002c015000900460b880110012002e0148005002a0784009801707ae003c0168131004a) (ReplayFast.packedGroup 0 0x22000400180070052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22422 : (runProg 6 (evenMask 217) (s22422,get4 s22422 0) p22422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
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
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h38 h47 h56 h64 h74 h85 h94 h104 h108 h116 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u177 := (R Z3773 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s22422 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z5958,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,Z7115,Z1029,Z1029⟩,(R u101 Z1939 101),(R u121 Z2978 121)⟩,⟨⟨(R Z348 u69 69),Z6288,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1230,Z7425,Z1230,Z1230⟩,(R u37 Z2285 37),Z3483⟩,⟨⟨(R Z666 u69 69),(R Z6537 u104 104),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1424 91),(R (R Z7659 u64 64) u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 Z2571 116),Z4100⟩,⟨⟨Z811,Z6767,Z811,Z811⟩,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2777 u38 38) u56 56) u182 182),Z5072⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5999 u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,(R (R Z7144 u64 64) u128 128),Z1106,Z1106⟩,(R (R Z2009 u104 104) u111 111),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u65 Z443 65),Z6325,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7459,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2354 u38 38) u174 174),Z3620⟩,⟨⟨(R u6 Z686 6),Z6577,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1505,(R (R (R Z7731 u64 64) u94 94) u128 128),Z1505,Z1505⟩,(R Z2618 u52 52),(R Z4736 u8 8)⟩,⟨⟨(R u65 Z859 65),Z6803,(R u65 Z859 65),(R u65 Z859 65)⟩,Z1775,(R (R Z2827 u56 56) u183 183),(R Z5123 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6122,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,(R Z7335 u104 104),Z1154,Z1154⟩,(R u10 Z2136 10),Z3167⟩,⟨⟨(R u27 Z531 27),(R Z6369 u104 104),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1357 u74 74),Z7509,(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u47 Z2398 47),Z3805⟩,⟨⟨(R u47 Z733 47),(R Z6619 u104 104),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u27 Z1560 27),(R Z7770 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2685 116),(R Z4810 u8 8)⟩,⟨⟨Z931,Z6853,Z931,Z931⟩,(R (R Z1839 u44 44) u52 52),(R u116 Z2898 116),Z5177⟩⟩,⟨⟨⟨Z188,Z6234,Z188,Z188⟩,⟨(R u85 Z1186 85),(R Z7374 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2250 108),(R u47 Z3231 47)⟩,⟨⟨(R u108 Z598 108),(R Z6464 u104 104),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1389 91),(R Z7540 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2511 u177 177),Z3876⟩,⟨⟨(R Z773 u111 111),Z6702,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1617,(R (R Z7842 u64 64) u128 128),Z1617,Z1617⟩,(R u37 Z2708 37),(R Z4876 u8 8)⟩,⟨⟨Z990,Z7072,Z990,Z990⟩,(R u37 Z1880 37),(R u121 Z2941 121),(R Z5490 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z5969,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨(R u116 Z1033 116),(R Z7122 u94 94),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u47 (R u37 Z1960 37) 47),(R u121 Z2982 121)⟩,⟨⟨Z384,Z6301,Z384,Z384⟩,⟨Z1238,Z7432,Z1238,Z1238⟩,(R u101 Z2307 101),Z3515⟩,⟨⟨Z671,Z6546,Z671,Z671⟩,⟨(R u91 Z1428 91),(R (R (R Z7666 u64 64) u104 104) u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2579 116),Z4180⟩,⟨⟨Z817,Z6777,Z817,Z817⟩,(R u101 (R u65 Z1704 65) 101),Z2790,Z5089⟩⟩,⟨⟨⟨Z88,Z6018,Z88,Z88⟩,⟨Z1110,(R (R (R Z7151 u64 64) u104 104) u128 128),Z1110,Z1110⟩,(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R u57 Z3110 57)⟩,⟨⟨(R u10 Z463 10),Z6342,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7466 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2374,Z3658⟩,⟨⟨(R u10 Z690 10),Z6591,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1512,Z7738,Z1512,Z1512⟩,(R u116 Z2627 116),(R Z4757 u8 8)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6820,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1791 u163 163),Z2836,Z5136⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6134,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R (R Z7352 u64 64) u94 94) u128 128),Z1167,Z1167⟩,Z2148,(R Z3179 u64 64)⟩,⟨⟨(R u91 Z554 91),Z6377,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1367 27),(R Z7516 u94 94),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R (R u47 Z2406 47) u175 175),Z3837⟩,⟨⟨(R u47 Z739 47),(R Z6623 u104 104),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u27 Z1572 27),Z7784,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u116 Z2690 116),(R Z4828 u8 8)⟩,⟨⟨Z935,(R Z6861 u104 104),Z935,Z935⟩,(R (R Z1844 u44 44) u52 52),(R u57 Z2927 57),Z5216⟩⟩,⟨⟨⟨Z192,Z6246,Z192,Z192⟩,⟨(R u85 Z1190 85),Z7386,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u108 Z2261 108),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u108 Z610 108),(R (R Z6490 u64 64) u128 128),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1396 27),Z7554,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2541,(R Z3988 u8 8)⟩,⟨⟨Z783,(R (R Z6710 u64 64) u128 128),Z783,Z783⟩,Z1640,(R u101 Z2729 101),(R (R Z4890 u8 8) u56 56)⟩,⟨⟨Z1006,(R (R Z7081 u64 64) u128 128),Z1006,Z1006⟩,(R u101 Z1890 101),(R u121 Z2945 121),Z5596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5976,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1070 85),Z7131,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u37 Z1970 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z6310,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1244,(R Z7441 u94 94),Z1244,Z1244⟩,(R u101 Z2322 101),Z3577⟩,⟨⟨(R u10 Z677 10),Z6564,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1473 u21 21),(R (R Z7687 u64 64) u128 128),(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u116 Z2583 116),(R Z4356 u56 56)⟩,⟨⟨Z826,Z6790,Z826,Z826⟩,(R (R (R Z1735 u2 2) u38 38) u162 162),Z2801,Z5099⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6025 u64 64) u128 128),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u6 Z1114 6),Z7170,(R u6 Z1114 6),(R u6 Z1114 6)⟩,(R u121 Z2093 121),(R u121 Z3136 121)⟩,⟨⟨(R (R u10 (R Z481 u2 2) 10) u138 138),(R (R Z6347 u64 64) u128 128),(R (R u10 (R Z481 u2 2) 10) u138 138),(R (R u10 (R Z481 u2 2) 10) u138 138)⟩,⟨Z1307,(R (R Z7478 u64 64) u128 128),Z1307,Z1307⟩,Z2379,Z3763⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R (R Z6597 u64 64) u128 128),(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨Z1518,(R Z7746 u104 104),Z1518,Z1518⟩,(R u116 Z2674 116),(R Z4776 u8 8)⟩,⟨⟨Z898,(R (R Z6828 u64 64) u128 128),Z898,Z898⟩,Z1814,Z2854,(R Z5161 u56 56)⟩⟩,⟨⟨⟨Z161,(R Z6140 u104 104),Z161,Z161⟩,⟨(R u85 Z1175 85),Z7360,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2160,Z3201⟩,⟨⟨Z565,(R (R Z6397 u64 64) u128 128),Z565,Z565⟩,⟨(R u91 Z1378 91),(R Z7523 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u47 Z2439 47),Z3860⟩,⟨⟨Z751,(R (R (R Z6627 u64 64) u104 104) u128 128),Z751,Z751⟩,⟨(R u91 Z1586 91),(R Z7805 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2695 116),(R Z4836 u8 8)⟩,⟨⟨(R u27 Z954 27),Z6881,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u116 (R u108 Z1852 108) 116),(R u121 Z2932 121),(R Z5439 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z6258,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨Z1201,Z7399,Z1201,Z1201⟩,(R u108 Z2270 108),Z3343⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R Z6497 u94 94),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u27 Z1400 27),(R (R Z7566 u64 64) u128 128),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2558,(R Z4024 u8 8)⟩,⟨⟨Z796,Z6738,Z796,Z796⟩,(R (R Z1655 u94 94) u128 128),(R u101 Z2738 101),Z4906⟩,⟨⟨(R Z1015 u52 52),Z7086,(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u101 Z1895 101),(R u57 Z2950 57),(R Z5703 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5990,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z7137 u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u37 Z1974 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z406,(R Z6317 u104 104),Z406,Z406⟩,⟨Z1251,Z7451,Z1251,Z1251⟩,Z2341,Z3596⟩,⟨⟨(R u10 (R u6 Z682 6) 10),(R Z6569 u104 104),(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨Z1501,(R (R (R Z7704 u64 64) u94 94) u128 128),Z1501,Z1501⟩,Z2592,Z4548⟩,⟨⟨Z830,Z6796,Z830,Z830⟩,Z1761,Z2805,Z5115⟩⟩,⟨⟨⟨Z113,Z6110,Z113,Z113⟩,⟨(R u85 Z1128 85),(R Z7299 u104 104),(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2117,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z518 27),Z6361,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u10 Z1324 10),(R Z7501 u94 94),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u47 Z2386 47),Z3784⟩,⟨⟨(R u47 Z728 47),(R Z6605 u104 104),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R Z1526 u158 158),(R (R Z7758 u64 64) u128 128),(R Z1526 u158 158),(R Z1526 u158 158)⟩,(R u116 Z2679 116),(R (R Z4795 u8 8) u56 56)⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z6842,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,Z1819,Z2858,Z5171⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u132 132),Z6162,(R (R (R Z167 u2 2) u8 8) u132 132),(R (R (R Z167 u2 2) u8 8) u132 132)⟩,⟨Z1180,Z7367,Z1180,Z1180⟩,(R Z2194 u44 44),(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u10 Z577 10),Z6458,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1383 91),Z7533,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u108 Z2474 108),Z3864⟩,⟨⟨Z758,(R (R Z6669 u64 64) u128 128),Z758,Z758⟩,⟨(R u91 Z1596 91),(R (R (R Z7816 u64 64) u104 104) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2699 116),(R Z4847 u8 8)⟩,⟨⟨(R u91 Z980 91),Z7062,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z1859 108),(R u121 Z2936 121),(R Z5450 u56 56)⟩⟩,⟨⟨⟨Z335,(R Z6264 u104 104),Z335,Z335⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),Z7408,(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,(R u108 Z2274 108),Z3436⟩,⟨⟨Z647,(R (R (R Z6530 u64 64) u94 94) u128 128),Z647,Z647⟩,⟨(R u27 Z1404 27),(R Z7644 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2563 u52 52),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R (R Z802 u8 8) u144 144),Z6745,(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,Z1659,(R u101 (R u85 Z2746 85) 101),Z5058⟩,⟨⟨(R u116 Z1022 116),(R (R Z7094 u64 64) u128 128),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u101 Z1901 101),(R u121 Z2974 121),(R Z5922 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5959,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1030 116),(R (R Z7117 u64 64) u128 128),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R (R Z1957 u70 70) u104 104),(R u121 Z2979 121)⟩,⟨⟨(R Z349 u69 69),(R (R Z6289 u64 64) u128 128),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1231,(R Z7426 u104 104),Z1231,Z1231⟩,(R u47 (R u37 Z2287 37) 47),Z3508⟩,⟨⟨(R Z668 u69 69),(R Z6538 u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1425 91),(R Z7661 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2573,Z4140⟩,⟨⟨Z812,(R Z6768 u94 94),Z812,Z812⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2778 u38 38) u182 182),Z5073⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6000 u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u6 Z1107 6),(R Z7146 u104 104),(R u6 Z1107 6),(R u6 Z1107 6)⟩,(R (R (R Z2032 u38 38) u56 56) u168 168),(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u65 Z450 65),Z6326,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7460 u64 64) u128 128),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2355 u38 38) u174 174),Z3652⟩,⟨⟨Z687,Z6578,Z687,Z687⟩,⟨Z1507,(R (R (R Z7732 u64 64) u94 94) u128 128),Z1507,Z1507⟩,(R u116 Z2621 116),(R Z4741 u8 8)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6804,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1786 u163 163),(R (R Z2829 u56 56) u183 183),Z5124⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6125 u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,(R (R Z7342 u64 64) u128 128),Z1155,Z1155⟩,(R u10 Z2137 10),Z3168⟩,⟨⟨(R u91 Z544 91),(R Z6370 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1358 u74 74) u94 94),(R (R Z7511 u64 64) u128 128),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,(R u47 Z2401 47),Z3830⟩,⟨⟨(R u47 Z734 47),(R Z6620 u104 104),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u27 Z1565 27),(R Z7773 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2686 116),(R Z4811 u8 8)⟩,⟨⟨Z932,(R (R Z6855 u64 64) u128 128),Z932,Z932⟩,(R Z1840 u44 44),(R (R Z2909 u104 104) u128 128),(R Z5188 u56 56)⟩⟩,⟨⟨⟨Z189,Z6237,Z189,Z189⟩,⟨(R u85 Z1187 85),(R Z7375 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u108 Z2252 108),Z3252⟩,⟨⟨(R u108 Z600 108),Z6469,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1392 91),(R Z7543 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2516 121),Z3879⟩,⟨⟨(R Z775 u111 111),Z6704,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1620,(R (R Z7852 u64 64) u128 128),Z1620,Z1620⟩,(R u37 Z2712 37),(R Z4882 u8 8)⟩,⟨⟨Z995,(R Z7074 u104 104),Z995,Z995⟩,(R u37 Z1885 37),(R u121 Z2942 121),(R Z5504 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5970,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1034 116),(R (R (R Z7127 u64 64) u94 94) u128 128),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u37 Z1961 37),Z2998⟩,⟨⟨Z385,Z6302,Z385,Z385⟩,⟨Z1239,(R (R Z7433 u64 64) u128 128),Z1239,Z1239⟩,(R u101 Z2310 101),Z3536⟩,⟨⟨(R u10 Z672 10),Z6558,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1446,(R (R Z7677 u64 64) u128 128),Z1446,Z1446⟩,(R u116 Z2580 116),Z4220⟩,⟨⟨Z818,(R (R Z6778 u64 64) u128 128),Z818,Z818⟩,Z1712,Z2794,Z5091⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6021,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u6 Z1111 6),Z7160,(R u6 Z1111 6),(R u6 Z1111 6)⟩,(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),(R u57 Z3111 57)⟩,⟨⟨(R u10 Z469 10),Z6343,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7467 u64 64) u104 104) u128 128),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2376,Z3660⟩,⟨⟨(R u6 Z691 6),Z6592,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1513,(R (R Z7740 u64 64) u128 128),Z1513,Z1513⟩,(R u116 Z2630 116),(R Z4758 u8 8)⟩,⟨⟨Z883,(R Z6821 u104 104),Z883,Z883⟩,Z1799,Z2839,Z5146⟩⟩,⟨⟨⟨Z139,(R Z6137 u104 104),Z139,Z139⟩,⟨Z1168,Z7353,Z1168,Z1168⟩,(R u108 Z2154 108),(R Z3180 u64 64)⟩,⟨⟨(R u91 Z557 91),Z6390,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1368 27),(R Z7519 u94 94),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R (R u47 Z2408 47) u175 175),Z3839⟩,⟨⟨(R u47 Z742 47),(R Z6624 u104 104),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u91 Z1580 91),(R (R Z7786 u64 64) u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2691 116),(R Z4832 u8 8)⟩,⟨⟨Z936,(R (R (R Z6862 u64 64) u104 104) u128 128),Z936,Z936⟩,(R u108 Z1846 108),(R u57 Z2929 57),(R Z5218 u56 56)⟩⟩,⟨⟨⟨Z193,(R Z6249 u94 94),Z193,Z193⟩,⟨Z1193,(R (R Z7387 u64 64) u128 128),Z1193,Z1193⟩,(R u108 Z2262 108),Z3337⟩,⟨⟨(R u108 Z611 108),(R (R Z6492 u64 64) u128 128),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1397 27),Z7555,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2547,(R Z3992 u8 8)⟩,⟨⟨Z784,Z6732,Z784,Z784⟩,Z1649,(R u101 Z2732 101),(R (R Z4894 u8 8) u56 56)⟩,⟨⟨(R Z1011 u52 52),Z7083,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u101 Z1891 101),Z2946,Z5606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5982,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1073 85),Z7134,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1971 37),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z6311,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1248,(R Z7442 u94 94),Z1248,Z1248⟩,(R Z2325 u111 111),Z3578⟩,⟨⟨(R u10 Z678 10),(R (R Z6565 u64 64) u128 128),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u85 Z1487 85),(R Z7688 u94 94),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2584,Z4436⟩,⟨⟨Z827,Z6791,Z827,Z827⟩,(R (R (R Z1737 u2 2) u38 38) u162 162),Z2802,Z5100⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6026 u64 64) u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u6 Z1115 6),(R (R Z7171 u64 64) u128 128),(R u6 Z1115 6),(R u6 Z1115 6)⟩,(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨⟨(R (R u10 (R Z484 u2 2) 10) u138 138),Z6353,(R (R u10 (R Z484 u2 2) 10) u138 138),(R (R u10 (R Z484 u2 2) 10) u138 138)⟩,⟨Z1318,Z7486,Z1318,Z1318⟩,Z2380,Z3775⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R (R Z6598 u64 64) u128 128),(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R Z1521 u158 158),(R (R (R Z7747 u64 64) u104 104) u128 128),(R Z1521 u158 158),(R Z1521 u158 158)⟩,(R u116 Z2675 116),(R Z4777 u8 8)⟩,⟨⟨(R (R Z904 u2 2) u146 146),(R Z6829 u94 94),(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,Z1815,Z2855,Z5162⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z6145,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u85 Z1176 85),(R (R Z7361 u64 64) u128 128),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R Z2168 u74 74),(R Z3205 u128 128)⟩,⟨⟨(R u10 Z566 10),(R (R Z6399 u64 64) u128 128),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u91 Z1379 91),Z7528,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u47 Z2444 47),Z3861⟩,⟨⟨Z752,(R (R (R Z6628 u64 64) u104 104) u128 128),Z752,Z752⟩,⟨(R u91 Z1590 91),(R Z7806 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2696 116),(R Z4837 u8 8)⟩,⟨⟨(R u91 Z967 91),(R (R Z6882 u64 64) u128 128),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z1853 108),(R u121 Z2933 121),Z5441⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z6261 u104 104),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨Z1206,Z7401,Z1206,Z1206⟩,(R u108 Z2271 108),Z3432⟩,⟨⟨(R (R Z642 u5 5) u141 141),(R Z6498 u94 94),(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R u27 Z1401 27),(R Z7633 u94 94),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2559,(R Z4028 u8 8)⟩,⟨⟨(R (R Z798 u8 8) u144 144),Z6739,(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,(R (R Z1656 u94 94) u128 128),(R u101 Z2740 101),Z4914⟩,⟨⟨Z1018,(R Z7087 u104 104),Z1018,Z1018⟩,(R u101 Z1896 101),(R u57 Z2951 57),(R Z5748 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5994,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z7139,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u101 Z1996 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z6318 u104 104),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1252,(R (R Z7452 u64 64) u128 128),Z1252,Z1252⟩,Z2345,Z3614⟩,⟨⟨(R u10 Z683 10),(R Z6570 u104 104),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1502,(R (R (R (R Z7711 u64 64) u94 94) u104 104) u128 128),Z1502,Z1502⟩,Z2594,(R Z4659 u56 56)⟩,⟨⟨(R u1 Z833 1),Z6797,(R u1 Z833 1),(R u1 Z833 1)⟩,Z1762,Z2806,Z5116⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6112,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1134,(R (R Z7306 u64 64) u128 128),Z1134,Z1134⟩,(R u10 Z2124 10),(R u121 Z3150 121)⟩,⟨⟨(R u27 Z520 27),Z6362,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1348,Z7502,Z1348,Z1348⟩,(R u47 Z2388 47),Z3786⟩,⟨⟨Z729,(R Z6608 u104 104),Z729,Z729⟩,⟨(R u27 Z1554 27),Z7766,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2680 116),(R Z4800 u8 8)⟩,⟨⟨(R (R Z909 u2 2) u146 146),Z6845,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,Z1822,(R u116 Z2886 116),Z5172⟩⟩,⟨⟨⟨Z173,(R (R Z6165 u64 64) u128 128),Z173,Z173⟩,⟨Z1182,Z7368,Z1182,Z1182⟩,(R u108 Z2198 108),(R Z3209 u94 94)⟩,⟨⟨(R u10 Z579 10),Z6460,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1384 91),Z7536,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3873⟩,⟨⟨Z761,(R (R Z6670 u64 64) u128 128),Z761,Z761⟩,⟨(R u91 Z1597 91),(R (R (R Z7817 u64 64) u104 104) u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2700,(R (R Z4855 u8 8) u56 56)⟩,⟨⟨(R u91 Z982 91),(R (R Z7067 u64 64) u128 128),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u116 Z1860 116),(R u121 Z2937 121),Z5452⟩⟩,⟨⟨⟨Z336,Z6270,Z336,Z336⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),Z7409,(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,(R u108 Z2275 108),Z3437⟩,⟨⟨Z656,(R (R (R Z6532 u64 64) u94 94) u128 128),Z656,Z656⟩,⟨(R u91 Z1421 91),(R (R Z7651 u64 64) u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2565 u52 52),(R Z4040 u8 8)⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z6746,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,(R u37 (R u1 Z1666 1) 37),Z2753,Z5065⟩,⟨⟨(R u116 Z1025 116),Z7109,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z2975 121),(R Z5923 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5960,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1031 116),(R Z7118 u94 94),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1958,(R u121 Z2980 121)⟩,⟨⟨(R Z350 u69 69),(R (R Z6291 u64 64) u128 128),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1232,Z7428,Z1232,Z1232⟩,(R u47 (R u37 Z2290 37) 47),Z3509⟩,⟨⟨(R Z669 u69 69),(R Z6539 u104 104),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1426 91),(R Z7664 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2574,Z4156⟩,⟨⟨Z814,(R Z6771 u104 104),Z814,Z814⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2779 u38 38) u56 56) u182 182),Z5078⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6006,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z7149 u104 104),Z1108,Z1108⟩,(R (R (R Z2033 u8 8) u38 38) u168 168),(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R Z455 u74 74),Z6338,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7462 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2362,Z3653⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z6589,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1509,(R Z7733 u104 104),Z1509,Z1509⟩,(R u116 Z2623 116),(R Z4754 u8 8)⟩,⟨⟨(R u65 Z866 65),(R (R Z6805 u64 64) u128 128),(R u65 Z866 65),(R u65 Z866 65)⟩,(R Z1787 u163 163),(R (R Z2830 u56 56) u183 183),Z5125⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6126 u94 94),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1156,(R Z7343 u94 94),Z1156,Z1156⟩,(R u108 Z2144 108),Z3176⟩,⟨⟨(R u91 Z548 91),(R Z6371 u104 104),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1362 27),(R Z7512 u94 94),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R (R u47 Z2403 47) u175 175),Z3833⟩,⟨⟨Z735,(R Z6621 u104 104),Z735,Z735⟩,⟨(R u27 Z1570 27),(R Z7774 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2687 116),(R Z4826 u8 8)⟩,⟨⟨Z933,(R Z6857 u104 104),Z933,Z933⟩,(R (R Z1842 u44 44) u52 52),(R u57 Z2918 57),(R Z5189 u56 56)⟩⟩,⟨⟨⟨Z190,Z6238,Z190,Z190⟩,⟨(R u85 Z1188 85),(R (R (R Z7376 u64 64) u104 104) u128 128),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u108 Z2253 108),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z608,Z6482,Z608,Z608⟩,⟨(R u91 Z1393 91),(R Z7544 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2519 121),Z3881⟩,⟨⟨(R Z776 u111 111),(R (R Z6706 u64 64) u128 128),(R Z776 u111 111),(R Z776 u111 111)⟩,(R Z1629 u64 64),(R u37 Z2714 37),(R (R Z4885 u8 8) u56 56)⟩,⟨⟨Z1000,Z7079,Z1000,Z1000⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R u121 Z2943 121),(R Z5505 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5973,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1035 116),Z7128,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u37 Z1962 37),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z387,(R Z6305 u94 94),Z387,Z387⟩,⟨Z1242,(R Z7434 u94 94),Z1242,Z1242⟩,(R u101 Z2311 101),Z3572⟩,⟨⟨(R u6 Z673 6),Z6560,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1447,Z7685,Z1447,Z1447⟩,(R u116 Z2581 116),(R Z4239 u56 56)⟩,⟨⟨Z820,Z6783,Z820,Z820⟩,Z1726,Z2797,Z5092⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6022,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u6 Z1112 6),Z7161,(R u6 Z1112 6),(R u6 Z1112 6)⟩,(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨⟨(R u10 Z475 10),(R (R Z6345 u64 64) u128 128),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7476,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2377,Z3718⟩,⟨⟨Z701,Z6593,Z701,Z701⟩,⟨Z1515,(R Z7742 u104 104),Z1515,Z1515⟩,Z2639,(R (R Z4764 u8 8) u56 56)⟩,⟨⟨Z885,Z6826,Z885,Z885⟩,Z1812,Z2842,Z5150⟩⟩,⟨⟨⟨Z141,(R Z6138 u104 104),Z141,Z141⟩,⟨(R Z1169 u21 21),(R Z7354 u104 104),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u108 Z2155 108),(R Z3181 u64 64)⟩,⟨⟨(R u91 Z558 91),Z6393,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1369 27),(R (R (R Z7521 u64 64) u94 94) u128 128),(R u27 Z1369 27),(R u27 Z1369 27)⟩,Z2435,Z3841⟩,⟨⟨(R u47 Z744 47),(R (R (R Z6625 u64 64) u104 104) u128 128),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u91 Z1584 91),(R (R Z7795 u64 64) u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2692 116),(R Z4833 u8 8)⟩,⟨⟨(R u27 Z941 27),Z6872,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u116 Z1847 116),(R u121 Z2930 121),Z5431⟩⟩,⟨⟨⟨Z300,(R Z6250 u94 94),Z300,Z300⟩,⟨Z1194,(R (R Z7396 u64 64) u128 128),Z1194,Z1194⟩,(R u108 Z2263 108),Z3340⟩,⟨⟨(R Z612 u74 74),(R Z6494 u94 94),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1398 27),(R (R Z7556 u64 64) u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2548,(R Z4008 u8 8)⟩,⟨⟨Z787,Z6733,Z787,Z787⟩,(R Z1653 u94 94),(R u101 Z2734 101),(R (R Z4898 u8 8) u56 56)⟩,⟨⟨(R Z1012 u52 52),(R Z7084 u94 94),(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u101 Z1892 101),(R u57 Z2947 57),(R Z5648 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5985 u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z7135,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u47 (R u37 Z1972 37) 47),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z6314,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1249,(R (R (R Z7443 u64 64) u94 94) u128 128),Z1249,Z1249⟩,Z2329,Z3579⟩,⟨⟨(R u6 Z679 6),(R (R Z6566 u64 64) u128 128),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u85 Z1493 85),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2585,Z4520⟩,⟨⟨Z828,(R (R Z6792 u64 64) u128 128),Z828,Z828⟩,Z1759,Z2803,Z5101⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6028 u64 64) u128 128),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1122 85),(R (R Z7172 u64 64) u128 128),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨(R (R u10 (R Z485 u2 2) 10) u138 138),(R Z6357 u94 94),(R (R u10 (R Z485 u2 2) 10) u138 138),(R (R u10 (R Z485 u2 2) 10) u138 138)⟩,⟨(R u10 Z1319 10),(R (R Z7487 u64 64) u128 128),(R u10 Z1319 10),(R u10 Z1319 10)⟩,Z2381,Z3776⟩,⟨⟨Z724,(R (R Z6599 u64 64) u128 128),Z724,Z724⟩,⟨(R Z1524 u158 158),Z7756,(R Z1524 u158 158),(R Z1524 u158 158)⟩,(R u116 Z2677 116),(R Z4783 u8 8)⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R (R (R Z6838 u64 64) u94 94) u128 128),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,Z1817,Z2856,Z5163⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),Z6146,(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,⟨(R u85 Z1177 85),(R Z7362 u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2170,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u10 Z567 10),(R Z6449 u94 94),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1380 91),(R (R Z7530 u64 64) u128 128),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2450,Z3862⟩,⟨⟨Z753,Z6666,Z753,Z753⟩,⟨(R u91 Z1591 91),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2697 116),(R Z4838 u8 8)⟩,⟨⟨(R u91 Z971 91),(R (R Z6883 u64 64) u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u116 Z1854 116),(R u121 Z2934 121),Z5442⟩⟩,⟨⟨⟨Z331,(R Z6262 u104 104),Z331,Z331⟩,⟨(R (R Z1222 u8 8) u152 152),Z7402,(R (R Z1222 u8 8) u152 152),(R (R Z1222 u8 8) u152 152)⟩,(R u108 Z2272 108),Z3433⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R Z6509 u94 94),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u27 Z1402 27),(R Z7640 u94 94),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2560,(R Z4032 u8 8)⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z6740 u104 104),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,(R Z1657 u128 128),(R u101 (R u85 Z2742 85) 101),Z4922⟩,⟨⟨(R u116 Z1019 116),Z7089,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u101 Z1898 101),(R u57 Z2952 57),Z5874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5997 u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z7142,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z1997 101),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z6319 u104 104),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1253,(R Z7453 u104 104),Z1253,Z1253⟩,(R (R Z2351 u38 38) u174 174),Z3616⟩,⟨⟨(R u10 Z684 10),(R Z6571 u104 104),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1503,(R Z7720 u94 94),Z1503,Z1503⟩,Z2606,(R Z4733 u8 8)⟩,⟨⟨(R u1 Z840 1),(R Z6798 u104 104),(R u1 Z840 1),(R u1 Z840 1)⟩,Z1763,Z2817,Z5117⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6113,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z7312 u104 104),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,(R u10 Z2126 10),Z3158⟩,⟨⟨(R u27 Z522 27),Z6363,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1354 u74 74) u94 94),Z7503,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,(R u47 Z2389 47),Z3789⟩,⟨⟨(R u47 Z731 47),(R Z6617 u104 104),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u27 Z1558 27),(R (R Z7767 u64 64) u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2682 116),(R Z4802 u8 8)⟩,⟨⟨Z927,(R (R Z6847 u64 64) u128 128),Z927,Z927⟩,Z1825,Z2889,(R Z5174 u56 56)⟩⟩,⟨⟨⟨Z179,(R (R Z6166 u64 64) u128 128),Z179,Z179⟩,⟨Z1183,(R (R Z7369 u64 64) u128 128),Z1183,Z1183⟩,(R u108 Z2205 108),(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R Z590 u44 44),(R Z6461 u104 104),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1385 91),Z7537,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u57 Z2490 57),Z3874⟩,⟨⟨Z764,(R (R Z6671 u64 64) u128 128),Z764,Z764⟩,⟨(R u91 Z1598 91),Z7840,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 Z2703 37),(R Z4857 u8 8)⟩,⟨⟨Z985,Z7068,Z985,Z985⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z2938 121),(R Z5460 u56 56)⟩⟩,⟨⟨⟨Z346,Z6282,Z346,Z346⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R Z7410 u64 64) u128 128),(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩,Z2276,Z3463⟩,⟨⟨Z663,Z6534,Z663,Z663⟩,⟨(R u91 Z1422 91),(R Z7652 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2568 116),Z4052⟩,⟨⟨Z805,(R (R Z6747 u64 64) u128 128),Z805,Z805⟩,(R u37 (R u1 Z1672 1) 37),Z2758,Z5066⟩,⟨⟨Z1027,(R Z7110 u104 104),Z1027,Z1027⟩,(R u101 Z1936 101),(R u121 Z2976 121),Z5930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5966,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R Z7119 u94 94),Z1032,Z1032⟩,(R u37 Z1959 37),(R u121 Z2981 121)⟩,⟨⟨(R Z352 u69 69),Z6293,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1234,Z7431,Z1234,Z1234⟩,(R u47 (R u37 Z2291 37) 47),Z3512⟩,⟨⟨(R Z670 u69 69),(R Z6540 u104 104),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1427 91),(R Z7665 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u116 Z2578 116),(R Z4175 u56 56)⟩,⟨⟨Z815,Z6776,Z815,Z815⟩,(R u101 (R u65 Z1703 65) 101),Z2781,Z5088⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z6008,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R u6 Z1109 6),(R Z7150 u104 104),(R u6 Z1109 6),(R u6 Z1109 6)⟩,(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168),(R u57 Z3106 57)⟩,⟨⟨(R u10 Z462 10),Z6341,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7465 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2373,Z3656⟩,⟨⟨(R u10 (R u6 Z689 6) 10),Z6590,(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨Z1511,Z7735,Z1511,Z1511⟩,(R u116 Z2626 116),(R Z4755 u8 8)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6819,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1788 u163 163),(R (R Z2831 u56 56) u183 183),Z5127⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6130,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,(R Z7347 u94 94),Z1158,Z1158⟩,(R u108 Z2145 108),Z3178⟩,⟨⟨(R u91 Z550 91),(R Z6372 u104 104),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1364 27),(R Z7513 u94 94),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R (R u47 Z2404 47) u175 175),Z3835⟩,⟨⟨(R u47 Z737 47),(R Z6622 u104 104),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u27 Z1571 27),(R (R (R Z7775 u64 64) u104 104) u128 128),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u116 Z2688 116),(R Z4827 u8 8)⟩,⟨⟨Z934,(R Z6860 u104 104),Z934,Z934⟩,(R (R Z1843 u44 44) u52 52),(R u57 Z2925 57),Z5209⟩⟩,⟨⟨⟨Z191,Z6245,Z191,Z191⟩,⟨(R u85 Z1189 85),Z7385,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u108 Z2259 108),(R Z3259 u128 128)⟩,⟨⟨(R u108 Z609 108),Z6486,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1394,(R (R (R Z7545 u64 64) u104 104) u128 128),Z1394,Z1394⟩,Z2537,(R Z3976 u8 8)⟩,⟨⟨Z777,(R (R Z6709 u64 64) u128 128),Z777,Z777⟩,(R Z1631 u64 64),(R Z2722 u21 21),(R Z4888 u8 8)⟩,⟨⟨Z1001,Z7080,Z1001,Z1001⟩,(R u101 Z1889 101),(R u121 Z2944 121),Z5587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5974,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1036,(R Z7129 u104 104),Z1036,Z1036⟩,(R u47 (R u37 Z1969 37) 47),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z396,Z6309,Z396,Z396⟩,⟨Z1243,(R Z7438 u94 94),Z1243,Z1243⟩,(R u101 Z2320 101),Z3574⟩,⟨⟨(R u10 (R u6 Z676 6) 10),Z6562,(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨Z1450,(R (R Z7686 u64 64) u128 128),Z1450,Z1450⟩,(R u116 Z2582 116),Z4328⟩,⟨⟨Z825,(R Z6785 u104 104),Z825,Z825⟩,(R (R (R Z1734 u2 2) u38 38) u162 162),Z2800,(R Z5098 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6024,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1113,(R (R Z7162 u64 64) u128 128),Z1113,Z1113⟩,(R Z2086 u169 169),(R u121 Z3132 121)⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R Z6346 u64 64) u128 128),(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7477,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2378,Z3760⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z6594,(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨Z1516,(R Z7745 u104 104),Z1516,Z1516⟩,Z2646,(R Z4766 u8 8)⟩,⟨⟨Z892,Z6827,Z892,Z892⟩,Z1813,Z2853,Z5156⟩⟩,⟨⟨⟨Z149,(R Z6139 u104 104),Z149,Z149⟩,⟨(R Z1170 u21 21),Z7359,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u108 Z2157 108),Z3192⟩,⟨⟨Z560,Z6394,Z560,Z560⟩,⟨(R u27 Z1377 27),Z7522,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u47 Z2437 47),Z3858⟩,⟨⟨Z745,(R (R (R Z6626 u64 64) u104 104) u128 128),Z745,Z745⟩,⟨(R u91 Z1585 91),(R (R Z7796 u64 64) u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2694 116),(R (R Z4834 u8 8) u56 56)⟩,⟨⟨(R u27 Z945 27),(R (R Z6873 u64 64) u128 128),(R u27 Z945 27),(R u27 Z945 27)⟩,Z1848,(R u121 Z2931 121),Z5432⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z6254,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨Z1199,(R (R Z7397 u64 64) u128 128),Z1199,Z1199⟩,(R u108 Z2265 108),Z3341⟩,⟨⟨Z618,(R Z6496 u94 94),Z618,Z618⟩,⟨(R u27 Z1399 27),(R (R Z7565 u64 64) u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2551,(R Z4012 u8 8)⟩,⟨⟨Z793,Z6734,Z793,Z793⟩,(R (R Z1654 u94 94) u128 128),(R u101 (R u85 Z2736 85) 101),(R (R Z4899 u8 8) u56 56)⟩,⟨⟨(R Z1014 u52 52),Z7085,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u101 Z1894 101),(R u57 Z2948 57),Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5986 u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z7136 u64 64) u128 128),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u47 (R u37 Z1973 37) 47),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z6316,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1250,(R Z7445 u104 104),Z1250,Z1250⟩,Z2332,Z3589⟩,⟨⟨(R u6 Z680 6),(R (R Z6568 u64 64) u128 128),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R Z1496 u94 94),(R Z7699 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2586,(R Z4540 u56 56)⟩,⟨⟨Z829,(R Z6795 u94 94),Z829,Z829⟩,Z1760,Z2804,Z5105⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6105,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1125 85),Z7297,(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2112,(R u121 Z3143 121)⟩,⟨⟨Z512,(R Z6358 u94 94),Z512,Z512⟩,⟨(R u10 Z1321 10),(R (R Z7488 u64 64) u128 128),(R u10 Z1321 10),(R u10 Z1321 10)⟩,(R u47 Z2385 47),Z3780⟩,⟨⟨Z726,(R (R Z6600 u64 64) u128 128),Z726,Z726⟩,⟨(R Z1525 u158 158),Z7757,(R Z1525 u158 158),(R Z1525 u158 158)⟩,(R u116 Z2678 116),(R Z4784 u8 8)⟩,⟨⟨(R (R Z907 u2 2) u146 146),(R Z6840 u104 104),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,Z1818,Z2857,Z5165⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),Z6158,(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,⟨(R u85 Z1178 85),Z7364,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u47 Z2181 47),(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u10 Z576 10),Z6454,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1381 91),(R Z7531 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2461 u44 44) u64 64),Z3863⟩,⟨⟨Z755,Z6667,Z755,Z755⟩,⟨(R u91 Z1592 91),(R Z7815 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2698 116),(R (R Z4845 u8 8) u56 56)⟩,⟨⟨(R u91 Z977 91),(R Z7060 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u116 (R u108 Z1858 108) 116),(R u121 Z2935 121),Z5443⟩⟩,⟨⟨⟨Z334,(R Z6263 u104 104),Z334,Z334⟩,⟨(R (R Z1223 u56 56) u152 152),(R Z7403 u104 104),(R (R Z1223 u56 56) u152 152),(R (R Z1223 u56 56) u152 152)⟩,(R u108 Z2273 108),Z3434⟩,⟨⟨Z645,(R Z6525 u94 94),Z645,Z645⟩,⟨(R u27 Z1403 27),(R (R (R Z7642 u64 64) u94 94) u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2561,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R (R Z801 u8 8) u144 144),Z6742,(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,(R (R Z1658 u94 94) u128 128),(R u101 (R u85 Z2745 85) 101),(R Z4962 u56 56)⟩,⟨⟨Z1021,Z7092,Z1021,Z1021⟩,(R u101 Z1899 101),(R u57 Z2954 57),Z5894⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5998 u104 104),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1095,Z7143,Z1095,Z1095⟩,(R u101 Z2000 101),(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z6320 u104 104),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1254,Z7458,Z1254,Z1254⟩,(R (R Z2353 u38 38) u174 174),Z3619⟩,⟨⟨(R u6 Z685 6),(R Z6572 u104 104),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1504,(R (R (R Z7722 u64 64) u94 94) u128 128),Z1504,Z1504⟩,(R Z2616 u52 52),(R Z4735 u8 8)⟩,⟨⟨(R Z852 u21 21),Z6800,(R Z852 u21 21),(R Z852 u21 21)⟩,Z1765,Z2821,Z5118⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6114,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R Z7319 u64 64) u128 128),Z1148,Z1148⟩,(R u10 Z2135 10),Z3166⟩,⟨⟨(R u27 Z524 27),Z6366,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z7504 u104 104),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,(R u47 Z2392 47),Z3792⟩,⟨⟨Z732,(R Z6618 u104 104),Z732,Z732⟩,⟨(R u27 Z1559 27),(R (R Z7768 u64 64) u128 128),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2684 116),(R (R Z4809 u8 8) u56 56)⟩,⟨⟨Z930,(R Z6848 u104 104),Z930,Z930⟩,Z1831,(R u116 Z2892 116),Z5175⟩⟩,⟨⟨⟨Z180,(R (R Z6167 u64 64) u128 128),Z180,Z180⟩,⟨Z1184,(R Z7371 u104 104),Z1184,Z1184⟩,(R Z2222 u111 111),Z3211⟩,⟨⟨Z596,(R Z6463 u104 104),Z596,Z596⟩,⟨(R u91 Z1388 91),(R (R Z7538 u64 64) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u57 Z2493 57),Z3875⟩,⟨⟨Z771,(R (R Z6672 u64 64) u128 128),Z771,Z771⟩,⟨Z1606,(R (R Z7841 u64 64) u128 128),Z1606,Z1606⟩,(R u37 Z2706 37),(R (R Z4864 u8 8) u56 56)⟩,⟨⟨Z989,Z7070,Z989,Z989⟩,(R u37 Z1879 37),(R u121 Z2940 121),Z5462⟩⟩,⟨⟨⟨(R Z347 u69 69),Z6286,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1229,Z7424,Z1229,Z1229⟩,(R u47 (R u37 Z2278 37) 47),Z3479⟩,⟨⟨(R Z665 u69 69),Z6536,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1423 91),Z7654,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2570 116),Z4088⟩,⟨⟨Z809,Z6765,Z809,Z809⟩,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2776 u38 38) u56 56) u182 182),(R Z5069 u56 56)⟩,⟨⟨(R u116 Z1028 116),Z7112,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u101 Z1937 101),(R u121 Z2977 121),Z5957⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22422 ok22422)
