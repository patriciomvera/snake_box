import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s17950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648446742556) (lf 57349) (lf 57349)) (node (lf 892965) (lf 1818718) (lf 892965) (lf 892965)) (lf 14967070875) (lf 1153061709118423230)) (node (node (lf 918820095354028164) (lf 9150593950447406153752) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16711622837) (lf 108862657576996) (lf 16711622837) (lf 16711622837)) (lf 123710025212113) (lf 3547567)) (node (node (lf 103914654638221) (lf 78074452492296) (lf 103914654638221) (lf 103914654638221)) (lf 12819325087) (lf 909419) (lf 13087801408)) (node (node (lf 11208532131) (lf 129751768203276) (lf 11208532131) (lf 11208532131)) (lf 14027432077) (lf 8389566517) (lf 1135009370007896122))) (node (node (node (lf 1335435) (lf 102266258800686) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 140753058660456) (lf 7449485359) (lf 7449485359)) (lf 9298167940976811344076) (lf 17249067261)) (node (node (lf 10268893331) (lf 7822176178857304195102) (lf 10268893331) (lf 10268893331)) (node (lf 104466222637210) (lf 8191345257408394657840) (lf 104466222637210) (lf 104466222637210)) (lf 15369789603) (lf 3342673)) (node (node (lf 88521357615255) (lf 90169080578056) (lf 88521357615255) (lf 88521357615255)) (lf 106115557171377) (lf 13503584176538450182222) (lf 17046790270)) (node (node (lf 8412526037914533249156) (lf 6936696425724523053070) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 184724396580942) (lf 1153058410180968632) (lf 117661167542358))) (node (node (node (lf 4764852231) (lf 138551351017536) (lf 4764852231) (lf 4764852231)) (node (lf 4362477615) (lf 140747824168986) (lf 4362477615) (lf 4362477615)) (lf 123710025195679) (lf 3227913)) (node (node (lf 828750302635278472) (lf 9150593959243499175976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311925) (lf 127558113624156) (lf 68723839311925) (lf 68723839311925)) (lf 1892455) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 84671790792716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1859779) (lf 16040927409) (lf 1008893187278503966)) (node (node (lf 1384489) (lf 120956614574106) (lf 1384489) (lf 1384489)) (lf 16376307922) (lf 2072701) (lf 1144037459983581280))) (node (node (node (lf 110511187370119) (lf 126458870415456) (lf 110511187370119) (lf 110511187370119)) (node (lf 1515687) (lf 114359947362336) (lf 1515687) (lf 1515687)) (lf 70925010329693) (lf 3326241)) (node (node (lf 33537319477275) (lf 9372062987713613070400) (lf 33537319477275) (lf 33537319477275)) (lf 1135012671898730652) (lf 1621361843598295080) (lf 3383707)) (node (node (lf 106113677910173) (lf 6493974566855176880140) (lf 106113677910173) (lf 106113677910173)) (lf 127556839325832) (lf 1153051262549885104) (lf 864786795295408174)) (node (node (lf 128105521160357) (lf 103365904662576) (lf 128105521160357) (lf 128105521160357)) (lf 8120885273) (lf 139104127525053) (lf 1144052856904466556)))) (node (node (node (node (lf 286727) (lf 136350046027806) (lf 286727) (lf 286727)) (node (lf 4094042149) (lf 2097280) (lf 4094042149) (lf 4094042149)) (lf 1810525) (lf 70927023841401)) (node (node (lf 1216014782356905990) (lf 9297942725255005323292) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12416524441) (lf 130852890460196) (lf 12416524441) (lf 12416524441)) (lf 123710025113761) (lf 3260743)) (node (node (lf 846764701413228684) (lf 96766150443016) (lf 846764701413228684) (lf 846764701413228684)) (lf 17114325151) (lf 16846282987) (lf 14228217940)) (node (node (lf 6778331173) (lf 8191291194421656813580) (lf 6778331173) (lf 6778331173)) (lf 5436465223) (lf 16712114389) (lf 109964250579008))) (node (node (node (lf 1597603) (lf 105565196386356) (lf 1597603) (lf 1597603)) (node (lf 7449468943) (lf 9445453626350655242266) (lf 7449468943) (lf 7449468943)) (lf 9298154428528259072156) (lf 17249067233)) (node (node (lf 10671546515) (lf 8264925063722461151272) (lf 10671546515) (lf 10671546515)) (node (lf 137451705688218) (lf 120958896275516) (lf 137451705688218) (lf 137451705688218)) (lf 1876069) (lf 3162463)) (node (node (lf 88521357582479) (lf 8117360100739585015816) (lf 88521357582479) (lf 88521357582479)) (lf 106115288670369) (lf 110621361574202983892762670) (lf 1008913529116033048)) (node (node (lf 3154452519) (lf 103363622961166) (lf 3154452519) (lf 3154452519)) (lf 22549364817) (lf 8523849851) (lf 138551888470140))) (node (node (node (lf 13355786375) (lf 16644636792) (lf 13355786375) (lf 13355786375)) (node (lf 12953460911) (lf 9445777885523826507802) (lf 12953460911) (lf 12953460911)) (lf 140202699612375) (lf 3326221)) (node (node (lf 10404369013426366930962) (lf 9372080988917983051816) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8389107741) (lf 127558247841886) (lf 8389107741) (lf 8389107741)) (lf 131407143526599) (lf 3424633)) (node (node (lf 18144022470681) (lf 108861046964236) (lf 18144022470681) (lf 18144022470681)) (lf 12027736546106338197510) (lf 17248919785) (lf 878297596123529256)) (node (node (lf 57727649128457) (lf 114359947362336) (lf 57727649128457) (lf 57727649128457)) (lf 122609976631495) (lf 114852675792889672658419772) (lf 1135032463510175844))) (node (node (node (lf 756688309476966532) (lf 126459138850916) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1368215) (lf 129753110380576) (lf 1368215) (lf 1368215)) (lf 53332689952801) (lf 3195179)) (node (node (lf 51131384569883) (lf 1117018065336205412) (lf 51131384569883) (lf 51131384569883)) (lf 4362592315) (lf 16712016101) (lf 13087473688)) (node (node (lf 123708011454623) (lf 8191075021639542636556) (lf 123708011454623) (lf 123708011454623)) (lf 1679555) (lf 2056437) (lf 1144009972192886830)) (node (node (lf 8560118009301034123428) (lf 120958090969136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8120967193) (lf 9445872513899808129212) (lf 92369446043676)))) (node (node (node (node (lf 1204357) (lf 13423149096) (lf 1204357) (lf 1204357)) (node (lf 7315365937) (lf 129756331606096) (lf 7315365937) (lf 7315365937)) (lf 68725718556701) (lf 70927023808577)) (node (node (lf 95667109314694) (lf 8265006121918684200988) (lf 95667109314694) (lf 95667109314694)) (node (lf 1531963) (lf 108863462883376) (lf 1531963) (lf 1531963)) (lf 141302345474209) (lf 3195211)) (node (node (lf 990895282651873420) (lf 122054918258696) (lf 990895282651873420) (lf 990895282651873420)) (lf 70922862567457) (lf 1639378441399517284) (lf 15033524320)) (node (node (lf 125905424130211) (lf 9445732841830971326476) (lf 125905424130211) (lf 125905424130211)) (lf 6375989319) (lf 16980549813) (lf 1035935129564659776))) (node (node (node (lf 2483101701) (lf 13423296570) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 8191147086930162090010) (lf 131403384938639) (lf 131403384938639)) (lf 53332690001951) (lf 17249050817)) (node (node (lf 7895918115861830975622) (lf 900825489865179176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 114362497499206) (lf 68723839311931) (lf 68723839311931)) (lf 130307497681061) (lf 3457381)) (node (node (lf 122608365609119) (lf 120955406614536) (lf 122608365609119) (lf 122608365609119)) (lf 9445602264933595480224) (lf 17114718383) (lf 837755301926486044)) (node (node (lf 11745435815) (lf 129751902421006) (lf 11745435815) (lf 11745435815)) (lf 14698586323) (lf 16980599003) (lf 1008923977362178134))) (node (node (node (lf 13355901063) (lf 123159530176596) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447589) (lf 6936768493214165762080) (lf 103916265447589) (lf 103916265447589)) (lf 1144037465621479638) (lf 3260687)) (node (node (lf 120409073901723) (lf 8412670162993851039802) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399665309) (lf 130857722298476) (lf 103916399665309) (lf 103916399665309)) (lf 1044962122311188646) (lf 3187075)) (node (node (lf 53328528793625) (lf 127552744914956) (lf 53328528793625) (lf 53328528793625)) (lf 1035937878814244998) (lf 17248919729) (lf 878307491728326696)) (node (node (lf 89464347826477860678582280) (lf 103365099356196) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 122060220809366) (lf 139105067180253) (lf 1144040762276560998))) (node (node (node (lf 900812294652502150) (lf 139654889193596) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3825639465) (lf 8191345248612301635616) (lf 3825639465) (lf 3825639465)) (lf 6510321697) (lf 3359031)) (node (node (lf 51131384569869) (lf 9150548947436481200212) (lf 51131384569869) (lf 51131384569869)) (lf 4228341791) (lf 136904835899561) (lf 11275427880)) (node (node (lf 123708011454617) (lf 8117360102938608271372) (lf 123708011454617) (lf 123708011454617)) (lf 1794243) (lf 2056403) (lf 1008913530995081268)) (node (node (lf 483375) (lf 114361826410556) (lf 483375) (lf 483375)) (lf 6241869851) (lf 14093889002893577404478) (lf 105563585773596)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (node (lf 7315169293) (lf 130856648556636) (lf 7315169293) (lf 7315169293)) (lf 123709890928845) (lf 70926889394241)) (node (node (lf 14161207443) (lf 9150593952646429409308) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751533025091610) (lf 129754184122416) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 9445746397716005126304) (lf 3178833)) (node (node (lf 52229017165851) (lf 6936696422425988169736) (lf 52229017165851) (lf 52229017165851)) (lf 96718788228421268288241696) (lf 15906676941) (lf 16644137080)) (node (node (lf 125906229436549) (lf 130851414065166) (lf 125906229436549) (lf 125906229436549)) (lf 6375989263) (lf 9298276040562678857908) (lf 1135014321366990912))) (node (node (node (lf 90169349832837) (lf 138550948364346) (lf 90169349832837) (lf 90169349832837)) (node (lf 1071953480082833550) (lf 120956614574106) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 105785658228184424664186958) (lf 141303956119745)) (node (node (lf 101715631349897) (lf 1026930677478359080) (lf 101715631349897) (lf 101715631349897)) (node (lf 4094124061) (lf 130855172161606) (lf 4094124061) (lf 4094124061)) (lf 1062977070778040484) (lf 3211631)) (node (node (lf 122606218043535) (lf 8560280116893024223240) (lf 122606218043535) (lf 122606218043535)) (lf 680003) (lf 17248936173) (lf 1116978478823964700)) (node (node (lf 15503515811) (lf 87971265249306) (lf 15503515811) (lf 15503515811)) (lf 14698569875) (lf 17114816699) (lf 1117015862219309152))) (node (node (node (lf 1188963496369373188) (lf 123159664394326) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134153036562613) (lf 8117414157129253093408) (lf 134153036562613) (lf 134153036562613)) (lf 1144036915530088606) (lf 3195163)) (node (node (lf 8043618171440365453450) (lf 9150593972437638709312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 9445732879214366670928) (lf 139101174472861) (lf 139101174472861)) (lf 66527500755045) (lf 3416479)) (node (node (lf 10625612834976808796184) (lf 6936669403027247153164) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 128107132035209) (lf 15638077617) (lf 1035935127954047016)) (node (node (lf 101716705222821) (lf 122056797306916) (lf 101716705222821) (lf 101716705222821)) (lf 8120885333) (lf 141304224653501) (lf 1144050654123114616))) (node (node (node (lf 1269899) (lf 8412670144302153367576) (lf 1269899) (lf 1269899)) (node (lf 8120639529) (lf 96768029491236) (lf 8120639529) (lf 8120639529)) (lf 8657838161) (lf 3350935)) (node (node (lf 121506840682651) (lf 9372063005305799114848) (lf 121506840682651) (lf 121506840682651)) (lf 12953575599) (lf 136904835670185) (lf 12080734260)) (node (node (lf 1008911880453079196) (lf 114358605185036) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1925259) (lf 8389599349) (lf 1144021519816441908)) (node (node (lf 401421) (lf 140750105870396) (lf 401421) (lf 401421)) (lf 16846135515) (lf 140204578824415) (lf 123155772080156))))) (node (node (node (node (node (lf 155653) (lf 116558836432926) (lf 155653) (lf 155653)) (node (lf 499725) (lf 1900648) (lf 499725) (lf 499725)) (lf 14698569883) (lf 1153061708313116862)) (node (node (lf 112159649513604) (lf 8264898035527627112476) (lf 112159649513604) (lf 112159649513604)) (node (lf 12953526441) (lf 120957285662756) (lf 12953526441) (lf 12953526441)) (lf 141302345490653) (lf 3162439)) (node (node (lf 121506840682637) (lf 84671522357256) (lf 121506840682637) (lf 121506840682637)) (lf 17114325179) (lf 16040960235) (lf 1638539)) (node (node (lf 15235063971) (lf 130851279847436) (lf 15235063971) (lf 15235063971)) (lf 15906611405) (lf 7852564533) (lf 1135014320964337722))) (node (node (node (lf 1597579) (lf 13423198254) (lf 1597579) (lf 1597579)) (node (lf 61026184060943) (lf 6493974574551758274586) (lf 61026184060943) (lf 61026184060943)) (lf 8265136760400524181660) (lf 141304359002337)) (node (node (lf 10671562903) (lf 8264898036627138740254) (lf 10671562903) (lf 10671562903)) (node (lf 137451705696443) (lf 8560280138883256778800) (lf 137451705696443) (lf 137451705696443)) (lf 15772475619) (lf 3227993)) (node (node (lf 88521357615247) (lf 8117306057544056471560) (lf 88521357615247) (lf 88521357615247)) (lf 106115557171361) (lf 13503516619794991923246) (lf 17047249022)) (node (node (lf 1026919682161262724) (lf 90169483231246) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 22549241934) (lf 140754200461496) (lf 125357748936804))) (node (node (node (lf 9597689991) (lf 139650862661696) (lf 9597689991) (lf 9597689991)) (node (lf 4362477609) (lf 8560280126788628873242) (lf 4362477609) (lf 4362477609)) (lf 140202833862871) (lf 3326217)) (node (node (lf 101165808427144) (lf 9298167911833444024360) (lf 101165808427144) (lf 101165808427144)) (node (lf 8389140541) (lf 129757136912476) (lf 8389140541) (lf 8389140541)) (lf 61029942616135) (lf 3391859)) (node (node (lf 8191210140627843104910) (lf 87970325725196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1630279) (lf 17248936145) (lf 1134993976845107230)) (node (node (lf 26940786647049) (lf 140747824168986) (lf 26940786647049) (lf 26940786647049)) (lf 16376365269) (lf 70926889492573) (lf 1144037463741677664))) (node (node (node (lf 92919001325701) (lf 136354475212896) (lf 92919001325701) (lf 92919001325701)) (node (lf 1515671) (lf 120957017227296) (lf 1515671) (lf 1515671)) (lf 6510338129) (lf 3375401)) (node (node (lf 51129505521691) (lf 9372081002112122585152) (lf 51129505521691) (lf 51129505521691)) (lf 1135011022429913244) (lf 15638257893) (lf 3408255)) (node (node (lf 123705863954589) (lf 6936696424625011425292) (lf 123705863954589) (lf 123705863954589)) (lf 127557309112456) (lf 1007733) (lf 1035935128356700206)) (node (node (lf 128104447385737) (lf 1441840) (lf 128104447385737) (lf 128104447385737)) (lf 8120967253) (lf 9445872513900345131228) (lf 13423018008)))) (node (node (node (node (lf 548883) (lf 138549069316126) (lf 548883) (lf 548883)) (node (lf 3288637453) (lf 120960238452816) (lf 3288637453) (lf 3288637453)) (lf 68725987057749) (lf 70927023841377)) (node (node (lf 1216014783430647814) (lf 6862999529118679597084) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16711622825) (lf 8707854084876131860516) (lf 16711622825) (lf 16711622825)) (lf 141302345490593) (lf 3293511)) (node (node (lf 990879889489084556) (lf 1114120) (lf 990879889489084556) (lf 990879889489084556)) (lf 1581121) (lf 1941613) (lf 14228676692)) (node (node (lf 55528894308389) (lf 9445669791436188024844) (lf 55528894308389) (lf 55528894308389)) (lf 6376005711) (lf 16712114357) (lf 1008911878976176192))) (node (node (node (lf 7158066364012550996100) (lf 123157382692916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524477583) (lf 90170288537626) (lf 97318524477583) (lf 97318524477583)) (lf 9298167940976408625308) (lf 17249067201)) (node (node (lf 14429642899) (lf 900822191330246696) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 127555966140476) (lf 1548349) (lf 1548349)) (lf 64328745951333) (lf 3277151)) (node (node (lf 122606352326807) (lf 8117414143935113560072) (lf 122606352326807) (lf 122606352326807)) (lf 141300197695649) (lf 17114718443) (lf 1116999920173121560)) (node (node (lf 6912548903) (lf 120955809267726) (lf 6912548903) (lf 6912548903)) (lf 15101206729) (lf 8389615675) (lf 139651400097918))) (node (node (node (lf 10134610055) (lf 16913072252) (lf 10134610055) (lf 10134610055)) (node (lf 12953460905) (lf 6493992592248802672672) (lf 12953460905) (lf 12953460905)) (lf 122610245099679) (lf 3162383)) (node (node (lf 87421711769747) (lf 1008916279371497518) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557187765) (lf 129757271130206) (lf 106115557187765) (lf 106115557187765)) (lf 131407143297191) (lf 3449251)) (node (node (lf 35736342749213) (lf 114358605185036) (lf 35736342749213) (lf 35736342749213)) (lf 127008023060679) (lf 15906709713) (lf 878300894658461736)) (node (node (lf 57728185999369) (lf 120957017227296) (lf 57728185999369) (lf 57728185999369)) (lf 118211661586583) (lf 114852675792889672658288700) (lf 1144039662764933220))) (node (node (node (lf 900803497552822404) (lf 136354743648356) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 104465954029718) (lf 130852622024736) (lf 104465954029718) (lf 104465954029718)) (lf 70925010329633) (lf 3391797)) (node (node (lf 33537319477261) (lf 1117019164847833190) (lf 33537319477261) (lf 33537319477261)) (lf 4362592303) (lf 15638241481) (lf 10470121500)) (node (node (lf 106113677893785) (lf 90169349013516) (lf 106113677893785) (lf 106113677893785)) (lf 1794253) (lf 2007267) (lf 878307492533633076)) (node (node (lf 8560081976655523119240) (lf 127555160834096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1549304248956272664) (lf 9445872510601273245884) (lf 95667980976156)))) (node (node (node (node (lf 1335429) (lf 116559507521576) (lf 1335429) (lf 1335429)) (node (lf 7315267597) (lf 140751448047696) (lf 7315267597) (lf 7315267597)) (lf 12839492374438441861148) (lf 70927023611969)) (node (node (lf 95668115988618) (lf 9150449837458353291292) (lf 95668115988618) (lf 95668115988618)) (node (lf 4094124059) (lf 120958090969136) (lf 4094124059) (lf 4094124059)) (lf 1153045214564942032) (lf 3244363)) (node (node (lf 990895282853224588) (lf 127552476479496) (lf 990895282853224588) (lf 990895282853224588)) (lf 70922862469153) (lf 15906726117) (lf 15033172035)) (node (node (lf 125906229436579) (lf 90169483231246) (lf 125906229436579) (lf 125906229436579)) (lf 7449731143) (lf 16443547861) (lf 1116998270033264704))) (node (node (node (lf 9463472261) (lf 116560715481146) (lf 9463472261) (lf 9463472261)) (node (lf 131404458745999) (lf 103364428267546) (lf 131404458745999) (lf 131404458745999)) (lf 69825498701855) (lf 141304224555201)) (node (node (lf 1253401) (lf 8265006128515753967656) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 122059079008326) (lf 4094124085) (lf 4094124085)) (lf 130307766132901) (lf 3408231)) (node (node (lf 105014032031887) (lf 122054918258696) (lf 105014032031887) (lf 105014032031887)) (lf 9445602264933327044768) (lf 131407411994799) (lf 864776899690758172)) (node (node (lf 11342766215) (lf 130851414065166) (lf 11342766215) (lf 11342766215)) (lf 14295916691) (lf 16980598971) (lf 1117010368419266646))) (node (node (node (lf 13356032135) (lf 125358553464916) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460773) (lf 8191147090228696973344) (lf 134702859460773) (lf 134702859460773)) (lf 1008928926708973726) (lf 3293455)) (node (node (lf 6862900449933387776138) (lf 9150539925943575281722) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021021) (lf 8191345269503022563398) (lf 139100906021021) (lf 139100906021021)) (lf 1071984270166769830) (lf 3219847)) (node (node (lf 53330676293663) (lf 140746884644876) (lf 53330676293663) (lf 53330676293663)) (lf 1035945575395639430) (lf 15906513073) (lf 109964250382376)) (node (node (lf 97318121824421) (lf 1343524) (lf 97318121824421) (lf 97318121824421)) (lf 118211594469526) (lf 139105067180221) (lf 1135043454868357240))) (node (node (node (lf 900812294652502148) (lf 9150395792063801491480) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4362543129) (lf 9445723845626832846880) (lf 4362543129) (lf 4362543129)) (lf 70925010313297) (lf 3408183)) (node (node (lf 10478164998020239958042) (lf 9150593983432754987092) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 8523341883) (lf 16712016073) (lf 13087604776)) (node (node (lf 864779649745649816) (lf 103363488743436) (lf 864779649745649816) (lf 864779649745649816)) (lf 1925315) (lf 1859795) (lf 1026927929504596020)) (node (node (lf 1342130966965370914) (lf 120958896275516) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 6376087579) (lf 14093889002893577273406) (lf 13423050780)))) (node (node (node (node (lf 1335431) (lf 136350717116456) (lf 1335431) (lf 1335431)) (node (lf 7315365901) (lf 140752253354076) (lf 7315365901) (lf 7315365901)) (lf 139103322218709) (lf 70926620958785)) (node (node (lf 14161240211) (lf 9298167905236374257692) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 130853695766576) (lf 105016045559963) (lf 105016045559963)) (lf 1153045214430625952) (lf 3211601)) (node (node (lf 52229017165839) (lf 87970057289736) (lf 52229017165839) (lf 52229017165839)) (lf 106115691421857) (lf 16980484301) (lf 16644595832)) (node (node (lf 810740302977712260) (lf 6493947546356924235790) (lf 810740302977712260) (lf 810740302977712260)) (lf 7449731087) (lf 8658034793) (lf 1144019867797536832))) (node (node (node (lf 1105927) (lf 13423345728) (lf 1105927) (lf 1105927)) (node (lf 1071961176731410574) (lf 122056126218266) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 105784551419033653416149022) (lf 17248821441)) (node (node (lf 87971199107208) (lf 1035937876733116456) (lf 87971199107208) (lf 87971199107208)) (node (lf 8389107771) (lf 140750776959046) (lf 8389107771) (lf 8389107771)) (lf 1099005867797004452) (lf 3244399)) (node (node (lf 122608365592719) (lf 9445732839631948070920) (lf 122608365592719) (lf 122608365592719)) (lf 811075) (lf 16040960209) (lf 1134992877333479452)) (node (node (lf 11745419399) (lf 96767358402586) (lf 11745419399) (lf 11745419399)) (lf 8043744303020015894674) (lf 16846250171) (lf 1117015865977405536))) (node (node (node (lf 1188972292462395396) (lf 136353804124246) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 134152768102564) (lf 8191201133424225517600) (lf 134152768102564) (lf 134152768102564)) (lf 1843297) (lf 3277083)) (node (node (lf 8043618172539877081226) (lf 9298167925027583557696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971869) (lf 8560289170271767347292) (lf 139100905971869) (lf 139100905971869)) (lf 57731273498665) (lf 3441021)) (node (node (lf 10625756950164884652056) (lf 84671790792716) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 127557309112518) (lf 17248690353) (lf 1116999921246863400)) (node (node (lf 97318121808009) (lf 127554355527716) (lf 97318121808009) (lf 97318121808009)) (lf 5839167513) (lf 139104664527069) (lf 1144050653250650179))) (node (node (node (lf 1155085) (lf 9150539907251877609496) (lf 1155085) (lf 1155085)) (node (lf 12953526453) (lf 8117360116132747804708) (lf 12953526453) (lf 12953526453)) (lf 6510223393) (lf 3375425)) (node (node (lf 103914386186381) (lf 9372081019704308629600) (lf 103914386186381) (lf 103914386186381)) (lf 12953575583) (lf 9150634525732254580904) (lf 12483387450)) (node (node (lf 1008911880453079192) (lf 120955675049996) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1053962173263921290) (lf 8121131109) (lf 878307492936286266)) (node (node (lf 892977) (lf 1622086) (lf 892977) (lf 892977)) (lf 14832853147) (lf 140203773386943) (lf 125354795368476))))) (node (node (node (node (node (lf 548869) (lf 117658348077086) (lf 548869) (lf 548869)) (node (lf 892989) (lf 1933420) (lf 892989) (lf 892989)) (lf 16846119067) (lf 1148555359906676926)) (node (node (lf 112160656171146) (lf 8264925057125391384604) (lf 112160656171146) (lf 112160656171146)) (node (lf 12953526425) (lf 122056797306916) (lf 12953526425) (lf 12953526425)) (lf 123710025212065) (lf 3211591)) (node (node (lf 121508719763613) (lf 87970057289736) (lf 121508719763613) (lf 121508719763613)) (lf 12819226783) (lf 15906726115) (lf 1638467)) (node (node (lf 1351717) (lf 140746884644876) (lf 1351717) (lf 1351717)) (lf 14832738445) (lf 16980582645) (lf 1144016569262653498))) (node (node (node (lf 1335443) (lf 123156980039726) (lf 1335443) (lf 1335443)) (node (lf 3154436111) (lf 6936696432321592819738) (lf 3154436111) (lf 3154436111)) (lf 9298167940976811344028) (lf 141304359002305)) (node (node (lf 10268893319) (lf 9150539910550412492830) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065261210) (lf 8707854091473201627184) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 15504007331) (lf 3178845)) (node (node (lf 105014166282395) (lf 9445471630853560107016) (lf 105014166282395) (lf 105014166282395)) (lf 106115557105825) (lf 13503584176538449985582) (lf 954870333587488792)) (node (node (lf 1026919682362613892) (lf 96766553096206) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 184724396580942) (lf 136905574121656) (lf 126457260564582))) (node (node (node (lf 10134560903) (lf 15034024032) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 9445723842328297963546) (lf 106114751783081) (lf 106114751783081)) (lf 123710025162911) (lf 3195149)) (node (node (lf 32437673631771) (lf 9371954888128416448552) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 130856648556636) (lf 4094074909) (lf 4094074909)) (lf 13208364209916567371814) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 103363488743436) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12027736550504854511682) (lf 17248936113) (lf 1144001176099864606)) (node (node (lf 57727649128485) (lf 103364830920736) (lf 57727649128485) (lf 57727649128485)) (lf 1761367) (lf 68727329366109) (lf 1035953271707844708))) (node (node (node (lf 110511187370117) (lf 138553498501216) (lf 110511187370117) (lf 110511187370117)) (node (lf 1564839) (lf 122056528871456) (lf 1564839) (lf 1564839)) (lf 8657838175) (lf 3457321)) (node (node (lf 33537051025421) (lf 1026943873765376096) (lf 33537051025421) (lf 33537051025421)) (lf 1135012671898681500) (lf 15638257865) (lf 3211649)) (node (node (lf 106113677910169) (lf 87970325725196) (lf 106113677910169) (lf 106113677910169)) (lf 876635) (lf 1007715) (lf 1116999921649516590)) (node (node (lf 101716705222793) (lf 108863462883376) (lf 101716705222793) (lf 101716705222793)) (lf 6510256153) (lf 9445872513900345131196) (lf 123155503644696)))) (node (node (node (node (lf 1106053) (lf 139648580960286) (lf 1106053) (lf 1106053)) (node (lf 7315267621) (lf 122059750096976) (lf 7315267621) (lf 7315267621)) (lf 53332555767837) (lf 70927023841345)) (node (node (lf 1216014783430770703) (lf 9297969746852769595420) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622809) (lf 103365904662576) (lf 16711622809) (lf 16711622809)) (lf 141302345474257) (lf 3342663)) (node (node (lf 990895282853224602) (lf 114358336749576) (lf 990895282853224602) (lf 990895282853224602)) (lf 35738221944865) (lf 8389501035) (lf 14362435670)) (node (node (lf 6778429477) (lf 8707854071681992327180) (lf 6778429477) (lf 6778429477)) (lf 7449747535) (lf 16980549861) (lf 1008913531800387648))) (node (node (node (lf 1089541) (lf 138550545711156) (lf 1089541) (lf 1089541)) (node (lf 105015240155279) (lf 6936768489915630878746) (lf 105015240155279) (lf 105015240155279)) (lf 1826911) (lf 17249050873)) (node (node (lf 14429708439) (lf 7822257249148155150376) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 129754989428796) (lf 35738222026805) (lf 35738222026805)) (lf 59930430971941) (lf 3318163)) (node (node (lf 105014166282383) (lf 8560136001704948105224) (lf 105014166282383) (lf 105014166282383)) (lf 7121298999747529801888) (lf 17114718439) (lf 1134990678310223896)) (node (node (lf 6912598055) (lf 122055320911886) (lf 6912598055) (lf 6912598055)) (lf 123159329734856) (lf 17114833147) (lf 963886881576763476))) (node (node (node (lf 11208351879) (lf 17047289982) (lf 11208351879) (lf 11208351879)) (node (lf 105564995961000) (lf 6936714450018637217824) (lf 105564995961000) (lf 105564995961000)) (lf 140202699612319) (lf 3211535)) (node (node (lf 102815008792731) (lf 9297996781644673400884) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187741) (lf 130856782774366) (lf 106115557187741) (lf 106115557187741)) (lf 1071984270166999238) (lf 3473785)) (node (node (lf 53328528793629) (lf 120955675049996) (lf 53328528793629) (lf 53328528793629)) (lf 1035945575462789314) (lf 15906709681) (lf 878304193193394216)) (node (node (lf 89464347826477860678582308) (lf 129753110380576) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 122609976533143) (lf 114852675792889672121417788) (lf 1117019164512288870))) (node (node (node (lf 900812293645844612) (lf 138555109113976) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1515577) (lf 140748226822176) (lf 1515577) (lf 1515577)) (lf 6510321745) (lf 3473717)) (node (node (lf 51129505521677) (lf 8265105231896812109908) (lf 51129505521677) (lf 51129505521677)) (lf 4362592287) (lf 15638241449) (lf 13087506460)) (node (node (lf 123705863938201) (lf 8117306059743079727116) (lf 123705863938201) (lf 123705863938201)) (lf 1925325) (lf 2007251) (lf 109964250480692)) (node (node (lf 8560118009301034123400) (lf 140749300564016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1794139) (lf 2089087) (lf 98966515908636)))) (node (node (node (node (lf 1597573) (lf 123156577386536) (lf 1597573) (lf 1597573)) (node (lf 4093943821) (lf 122060555403356) (lf 4093943821) (lf 4093943821)) (lf 123709890977949) (lf 70926889590881)) (node (node (lf 783713206178758790) (lf 9371810766343270563868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228341787) (lf 122057602613296) (lf 4228341787) (lf 4228341787)) (lf 1013431976714698912) (lf 3293515)) (node (node (lf 1302559) (lf 129751499767816) (lf 1302559) (lf 1302559)) (lf 96716463925156082222497824) (lf 16980484331) (lf 15033983072)) (node (node (lf 99517145063557) (lf 1163278) (lf 99517145063557) (lf 99517145063557)) (lf 5302181903) (lf 16443547829) (lf 1116999922857476160))) (node (node (node (lf 11074084997) (lf 123157785346106) (lf 11074084997) (lf 11074084997)) (node (lf 855780697969049742) (lf 8117414153830718210074) (lf 855780697969049742) (lf 855780697969049742)) (lf 69825364451415) (lf 17249018081)) (node (node (lf 2214797321) (lf 9150449844055423057960) (lf 2214797321) (lf 2214797321)) (node (lf 33539064504349) (lf 127556637229126) (lf 33539064504349) (lf 33539064504349)) (lf 134706081079461) (lf 3211625)) (node (node (lf 122606218076303) (lf 129751499767816) (lf 122606218076303) (lf 122606218076303)) (lf 9445602263833815416992) (lf 1144045712696983726) (lf 954848892238331932)) (node (node (lf 15503532199) (lf 140747018862606) (lf 15503532199) (lf 15503532199)) (lf 14698602707) (lf 17114816747) (lf 1026943873429831776))) (node (node (node (lf 1122313) (lf 136353669906516) (lf 1122313) (lf 1122313)) (node (lf 103366442524836) (lf 8781442900588476366880) (lf 103366442524836) (lf 103366442524836)) (lf 1144037465621479582) (lf 3326223)) (node (node (lf 8043492070650799079562) (lf 1008916280579457088) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557138589) (lf 8191345275000580702288) (lf 106115557138589) (lf 106115557138589)) (lf 1071983720075411622) (lf 3375485)) (node (node (lf 35736342732825) (lf 5903651734897633214476) (lf 35736342732825) (lf 35736342732825)) (lf 114912455614601) (lf 17248886993) (lf 1008898684836642856)) (node (node (lf 92919941079177) (lf 114360215797796) (lf 92919941079177) (lf 92919941079177)) (lf 122060220711062) (lf 139105067049149) (lf 1135043453861691459))) (node (node (node (lf 1155211) (lf 7896161310237346398232) (lf 1155211) (lf 1155211)) (node (lf 8120705081) (lf 9445732852826087604256) (lf 8120705081) (lf 8120705081)) (lf 53332555735073) (lf 3359035)) (node (node (lf 88521223397517) (lf 9150593984532266614870) (lf 88521223397517) (lf 88521223397517)) (lf 4228243487) (lf 16712016041) (lf 11678081070)) (node (node (lf 1008894837821505688) (lf 8117414146134136815628) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1925339) (lf 137455329886418) (lf 1116999922052169780)) (node (node (lf 401445) (lf 122058407919676) (lf 401445) (lf 401445)) (lf 14967087323) (lf 141304358887647) (lf 116558702215196)))) (node (node (node (node (lf 1597575) (lf 138549740404776) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 129757271130206) (lf 1433647) (lf 1433647)) (lf 139103322218653) (lf 14167680482238421467232)) (node (node (lf 115459056910483) (lf 9371954881531346681884) (lf 115459056910483) (lf 115459056910483)) (node (lf 138001528627387) (lf 8117504237917893689392) (lf 138001528627387) (lf 138001528627387)) (lf 6913040483) (lf 3244369)) (node (node (lf 17044242358287) (lf 9445453616455050592264) (lf 17044242358287) (lf 17044242358287)) (lf 106115691323553) (lf 1135037413930598604) (lf 16912572540)) (node (node (lf 1026919682362613922) (lf 84671925010446) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1712209) (lf 13872528070710125199416) (lf 1144021520621748288))) (node (node (node (lf 1006706695) (lf 123158187999296) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 129752707727386) (lf 1450033) (lf 1450033)) (lf 105785658228184424664121374) (lf 3547567)) (node (node (lf 101165808427158) (lf 1117002670025932840) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723570860061) (lf 129756331606096) (lf 68723570860061) (lf 68723570860061)) (lf 1099008066820260004) (lf 3285391)) (node (node (lf 7010483411371519295630) (lf 5903597691702104670220) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1630403) (lf 16040960177) (lf 837756401438113822)) (node (node (lf 15503581351) (lf 103364428267546) (lf 15503581351) (lf 15503581351)) (lf 134155184283858) (lf 16846119099) (lf 1135030260728823904))) (node (node (node (lf 1188972293469052934) (lf 139652339056726) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1396149973103722518) (lf 8560136014899087638560) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6510338141) (lf 3375389)) (node (node (lf 1286173) (lf 9371954901322555981888) (lf 1286173) (lf 1286173)) (node (lf 864795044787683484) (lf 8781650099156684619868) (lf 864795044787683484) (lf 864795044787683484)) (lf 66527500754985) (lf 3539325)) (node (node (lf 10625756967207516209176) (lf 8117261023746805940236) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 114362699792520) (lf 1153052362330144976) (lf 1135014319756378152)) (node (node (lf 128104984289445) (lf 129753378816036) (lf 128104984289445) (lf 128104984289445)) (lf 8120967255) (lf 139104664527037) (lf 1144050657881211000))) (node (node (node (lf 147336437276676) (lf 8265105198911463276568) (lf 147336437276676) (lf 147336437276676)) (node (lf 12416622761) (lf 103365099356196) (lf 12416622761) (lf 12416622761)) (lf 8657838113) (lf 3408193)) (node (node (lf 121506572230797) (lf 76974940848136) (lf 121506572230797) (lf 121506572230797)) (lf 17114341567) (lf 7449976939) (lf 13087752250)) (node (node (lf 1008911880453062808) (lf 122055186694156) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 14832771277) (lf 8389566565) (lf 1008913531397734458)) (node (node (lf 499749) (lf 1704016) (lf 499749) (lf 499749)) (lf 14967070931) (lf 1153061709118554334) (lf 136349911810076))))) (node (node (node (node (node (lf 155655) (lf 123155906297886) (lf 155655) (lf 155655)) (node (lf 892941) (lf 1949806) (lf 892941) (lf 892941)) (lf 9224371956933029675162) (lf 2105473)) (node (node (lf 1171471) (lf 9150368772665060474908) (lf 1171471) (lf 1171471)) (node (lf 16711688377) (lf 129753378816036) (lf 16711688377) (lf 16711688377)) (lf 141302345490641) (lf 3227975)) (node (node (lf 121508719730829) (lf 90169080578056) (lf 121508719730829) (lf 121508719730829)) (lf 17114325167) (lf 16846266603) (lf 1638595)) (node (node (lf 3557105701) (lf 8117504218126684389388) (lf 3557105701) (lf 3557105701)) (lf 15906480269) (lf 16712114405) (lf 1144021520219095098))) (node (node (node (lf 1597587) (lf 102266661453876) (lf 1597587) (lf 1597587)) (node (lf 4228243471) (lf 8117288053041151606810) (lf 4228243471) (lf 4228243471)) (lf 9298167940976811278492) (lf 17249067257)) (node (node (lf 14429659287) (lf 8412724190796216795166) (lf 14429659287) (lf 14429659287)) (node (lf 137451571470490) (lf 108864268189756) (lf 137451571470490) (lf 137451571470490)) (lf 8634112179769926238370) (lf 3195229)) (node (node (lf 122606352326811) (lf 96766150443016) (lf 122606352326811) (lf 122606352326811)) (lf 141300197728417) (lf 13503584176538181550126) (lf 963877532842246168)) (node (node (lf 1368103) (lf 8191147080333092323342) (lf 1368103) (lf 1368103)) (lf 184724396580942) (lf 140754200363192) (lf 136352865214584))) (node (node (node (lf 11208302727) (lf 15302459492) (lf 11208302727) (lf 11208302727)) (node (lf 11879702697) (lf 9445732849527552720922) (lf 11879702697) (lf 11879702697)) (lf 140202833862815) (lf 3260685)) (node (node (lf 10404368998033204142098) (lf 9298275998224501112872) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8389107765) (lf 140752253354076) (lf 8389107765) (lf 8389107765)) (lf 128108608413863) (lf 3408249)) (node (node (lf 1318945) (lf 1146892) (lf 1318945) (lf 1318945)) (lf 12027664488512300269574) (lf 16040730801) (lf 783718703467708456)) (node (node (lf 57727112224777) (lf 1310752) (lf 57727112224777) (lf 57727112224777)) (lf 6376054855) (lf 68726792364093) (lf 1117018065000661092))) (node (node (node (lf 110512261243017) (lf 139653010145376) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564823) (lf 127554087092256) (lf 1564823) (lf 1564823)) (lf 70925010329681) (lf 3522857)) (node (node (lf 51129237069837) (lf 1035953272043389028) (lf 51129237069837) (lf 51129237069837)) (lf 1564735) (lf 128108608430249) (lf 10201686040)) (node (node (lf 123705863954585) (lf 8117288045344570212364) (lf 123705863954585) (lf 123705863954585)) (lf 1486246157188972610) (lf 1666398940121808978) (lf 1135014320159031342)) (node (node (lf 128104984289417) (lf 114361021104176) (lf 128104984289417) (lf 128104984289417)) (lf 8120868889) (lf 9445872513900345000124) (lf 86871887822876)))) (node (node (node (node (lf 1138821) (lf 95668786282536) (lf 1138821) (lf 1138821)) (node (lf 4094042125) (lf 127557308317776) (lf 4094042125) (lf 4094042125)) (lf 68725987057693) (lf 70927023808609)) (node (node (lf 86871016292486) (lf 9297996768450533867548) (lf 86871016292486) (lf 86871016292486)) (node (lf 9150449853405299277976) (lf 8117414165925346115632) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 123709890896033) (lf 3162443)) (node (node (lf 8117414157133615939724) (lf 120955406614536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 70922862567473) (lf 8389501029) (lf 14362894422)) (node (node (lf 99517145063587) (lf 9445723834631716569100) (lf 99517145063587) (lf 99517145063587)) (lf 5436465167) (lf 16980549845) (lf 1026927930309902400))) (node (node (node (lf 872488965) (lf 105565599039546) (lf 872488965) (lf 872488965)) (node (lf 131403519221903) (lf 8117360110635189665818) (lf 131403519221903) (lf 131403519221903)) (lf 69825498701911) (lf 141304224751841)) (node (node (lf 14429642887) (lf 8264979106917989695528) (lf 14429642887) (lf 14429642887)) (node (lf 4362575931) (lf 130854501072956) (lf 4362575931) (lf 4362575931)) (lf 107598678076773038304280612) (lf 3391845)) (node (node (lf 122606352326799) (lf 108860778528776) (lf 122606352326799) (lf 122606352326799)) (lf 9445602264933595545776) (lf 16040911023) (lf 756690508633669660)) (node (node (lf 11342766243) (lf 127552879132686) (lf 11342766243) (lf 11342766243)) (lf 14430150867) (lf 16980599019) (lf 1008922877850550356))) (node (node (node (lf 13355835527) (lf 117661971955796) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950966136868) (lf 90170691190816) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 140202699579551) (lf 3244303)) (node (node (lf 120409073885339) (lf 1008916279774150708) (lf 120409073885339) (lf 120409073885339)) (node (lf 139101174472891) (lf 129757942218856) (lf 139101174472891) (lf 139101174472891)) (lf 1071984270166999206) (lf 3539321)) (node (node (lf 35736342749209) (lf 122055186694156) (lf 35736342749209) (lf 35736342749209)) (lf 963880284776317062) (lf 17248919761) (lf 864783496760524840)) (node (node (lf 89464347826474012186542088) (lf 96768029491236) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 122060220809414) (lf 114852675792886373586534460) (lf 1135033563021803622))) (node (node (node (lf 7379454317793297612932) (lf 139654620758136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362543157) (lf 9445669802431304302624) (lf 4362543157) (lf 4362543157)) (lf 8657838173) (lf 3522869)) (node (node (lf 51131384602653) (lf 8412679184486756958292) (lf 51131384602653) (lf 51131384602653)) (lf 8523358271) (lf 136904835899593) (lf 10604339230)) (node (node (lf 123708011454621) (lf 96766418878476) (lf 123708011454621) (lf 123708011454621)) (lf 1679499) (lf 2056419) (lf 1008905281906409524)) (node (node (lf 8560118009301034107016) (lf 1540156) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6376104027) (lf 70927023726687) (lf 102265050841116)))) (node (node (node (node (lf 1138823) (lf 125355600674856) (lf 1138823) (lf 1138823)) (node (lf 7315365925) (lf 129757136912476) (lf 7315365925) (lf 7315365925)) (lf 139103053766813) (lf 70926889590849)) (node (node (lf 10403111059) (lf 8412724189696705167388) (lf 10403111059) (lf 10403111059)) (node (lf 8254873627) (lf 127555160834096) (lf 8254873627) (lf 8254873627)) (lf 1153045214564941984) (lf 3342667)) (node (node (lf 18144022454287) (lf 9445426594857286320136) (lf 18144022454287) (lf 18144022454287)) (lf 96718788228421268288241712) (lf 16980484325) (lf 15436636262)) (node (node (lf 125906229469349) (lf 129751902421006) (lf 125906229469349) (lf 125906229469349)) (lf 7449862223) (lf 16443416757) (lf 1135012668542779456))) (node (node (node (lf 11074117765) (lf 136351925076026) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731410598) (lf 108861986488346) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 69825364418591) (lf 17249018049)) (node (node (lf 88520954929289) (lf 9371810772940340330536) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570860085) (lf 129755660517446) (lf 68723570860085) (lf 68723570860085)) (lf 1099008067021611234) (lf 3195245)) (node (node (lf 122608365592731) (lf 130851011411976) (lf 122608365592731) (lf 122608365592731)) (lf 581699) (lf 16040960233) (lf 1008892087766876188)) (node (node (lf 11745419427) (lf 8191345238716696985614) (lf 11745419427) (lf 11745419427)) (lf 14430134419) (lf 17114816731) (lf 1035951072684589152))) (node (node (node (lf 9740061028098481635332) (lf 138552693194836) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1098981675520925860) (lf 103364830920736) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1144037465621446814) (lf 3162395)) (node (node (lf 8043618172539944263818) (lf 8412724209487914467392) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139101174472885) (lf 9445723872015111913552) (lf 139101174472885) (lf 139101174472885)) (lf 1908841) (lf 3391869)) (node (node (lf 53330676293657) (lf 6493947545257412608012) (lf 53330676293657) (lf 53330676293657)) (lf 128106595147913) (lf 17248886961) (lf 1008913530189774888)) (node (node (lf 97318121824393) (lf 120957285662756) (lf 97318121824393) (lf 97318121824393)) (lf 6510272597) (lf 141304224653533) (lf 1135043458626453624))) (node (node (node (lf 1171595) (lf 8265096191712208519192) (lf 1171595) (lf 1171595)) (node (lf 3825541145) (lf 9445777888822361391136) (lf 3825541145) (lf 3825541145)) (lf 70925010313249) (lf 3522875)) (node (node (lf 103914654638235) (lf 9298276029010826690656) (lf 103914654638235) (lf 103914654638235)) (lf 12953575611) (lf 15638012073) (lf 13087653934)) (node (node (lf 8265006124671624773784) (lf 108861046964236) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1794187) (lf 2007157) (lf 1135014320561684532)) (node (node (lf 499761) (lf 129754989428796) (lf 499761) (lf 499761)) (lf 14832853203) (lf 141304358756543) (lf 117658213859356)))) (node (node (node (node (lf 1204363) (lf 139649252048936) (lf 1204363) (lf 1204363)) (node (lf 3288719375) (lf 140752387571806) (lf 3288719375) (lf 3288719375)) (lf 139103053717661) (lf 141304359002361)) (node (node (lf 2080579607) (lf 9372062967922403770396) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393243) (lf 8191291214212866113584) (lf 138001394393243) (lf 138001394393243)) (lf 15504023779) (lf 3293521)) (node (node (lf 52228882915343) (lf 6936714436824497684488) (lf 52228882915343) (lf 52228882915343)) (lf 141300197744801) (lf 1957999) (lf 16913031292)) (node (node (lf 1026913085091496068) (lf 6493974567954688507918) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 184724396580942) (lf 140754200461544) (lf 116561655914580))) (node (node (node (lf 4764803079) (lf 136352327729216) (lf 4764803079) (lf 4764803079)) (node (lf 3288719401) (lf 130852219371546) (lf 3288719401) (lf 3288719401)) (lf 105785658228184424395685918) (lf 3178761)) (node (node (lf 101165338640520) (lf 8412724196293774934056) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575925) (lf 122060555403356) (lf 4362575925) (lf 4362575925)) (lf 1099008067021611172) (lf 3309935)) (node (node (lf 8191075032088930599054) (lf 78074720927756) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1728707) (lf 17248936169) (lf 864777999202385950)) (node (node (lf 15503515783) (lf 1261594) (lf 15503515783) (lf 15503515783)) (lf 14765695186) (lf 9372081034554964132026) (lf 1135030264486920288))) (node (node (node (lf 1188972293469052932) (lf 125359358771296) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1564857) (lf 108862389141536) (lf 1564857) (lf 1564857)) (lf 53332690051153) (lf 3277089)) (node (node (lf 18143888236557) (lf 9298276011418640646208) (lf 18143888236557) (lf 18143888236557)) (node (lf 1135012671898730676) (lf 9445732885811436437596) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 66527500738601) (lf 3359103)) (node (node (lf 88521357631641) (lf 9445426597056309575692) (lf 88521357631641) (lf 88521357631641)) (lf 1044949476249747592) (lf 1153052362061512880) (lf 1144021519011135528)) (node (node (lf 101716168319113) (lf 130852890460196) (lf 101716168319113) (lf 101716168319113)) (lf 6510272537) (lf 139104664395965) (lf 1144052853146370172))) (node (node (node (lf 85771370446980) (lf 9150548914451132366872) (lf 85771370446980) (lf 85771370446980)) (node (lf 12416622745) (lf 8117414159328276348964) (lf 12416622745) (lf 12416622745)) (lf 70925010214945) (lf 3522881)) (node (node (lf 121508719730843) (lf 78074452492296) (lf 121508719730843) (lf 121508719730843)) (lf 12819325103) (lf 893035) (lf 12886040640)) (node (node (lf 1335331) (lf 127552744914956) (lf 1335331) (lf 1335331)) (lf 15906513101) (lf 8389566549) (lf 1116999922454822970)) (node (node (lf 303117) (lf 1802332) (lf 303117) (lf 303117)) (lf 16846151899) (lf 1153061709118554302) (lf 138548935098396))))))
set_option maxRecDepth 524288 in
private def p17950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x50c0a38119051a1bac0a681490dbe1c443738483050a2d22146c1190286043c146814702ae1c7416c862506610a360a1810f164a1c720abc37708aa21ec228414b8da61ada0a1c14302960a340a3807900ee0ddc09f8451015a17cc38886ff02ae02f4373428d821e1c74146814b00f2051c03b813f088a17cc0a1862913da18bc38c89a70dcd18a63038af70cf90a365bd814a829f01e403b8b648297050c087814700f201d40a5872d029e1e5c314873e829f27b408787210c22053c38c828d0e391cb60a589ed02860ddc22a81190e821cfc30987448297050c1bb899b028e01e403a870d0296120c0854629823225a424086df02161cca0a1c10f028e01e403b8a310c4218a43cb87bd02a61cb40a187429463051c5b08b47021e1c745188969828e25a424d4b6193da11f45b0878a851b0a3457b499b88aa1c3243dc07900ee0bec056813c8e7b13d45ba415185fa18ac199410f821e1c4439e887b02a21b9a43dc70d0e7a043c0a3887a8e1b051c03c8077027e266a0a8c077028e01e40a886ef05f604f405683df0e1921ee142887b01792d7e21386de90f7008c010800f002e029c43d473d821e051c38886ff16be055c2f986e70c73028c05e410f8c72043c37f46398e7a051c31c833305ee255c5b5c6f503e21bea5a4c33304ce02f2517c7190c121c8231cc73d13da0a1c142863902321c6437386090e42110c4d3c3e10e1918e631c86ee92af01dc17c8b488e7b043c31d86fe8dbf01e403a8b7912ae03b4517467b818a0a6231cc10f028e01e403b813f088a19ec38686ff05f618e409e871901460f84373467b828e043c13986fe8be701e403b831784c6097c09e427380f201dc5b5410f828e043c4f6860d04e62d1c390427396ee1bba0aac2e905de1cf43378744821f181c5bb89a7028e01e403a80770dde2d1c09f842d0e4216a45bd82ef0be61b9c36f815504e61b84375867b021e0aac18b4b7b80f2051c03b80a3027a097c05e4b7981be038c4b84b77934e0c2c0a3807900ea0454085814a94630eac38149a796ee269c24189ed029e185c38c8b1109e61c0a4d3cb7713371bbc08cc07900ee04645188117134d046603c80770232046c4cd4b77828e01e403b8b47027e120c4f6860d0e411e4e59b879296eb0a2c2d04b7387e6047c0634b7184ce0cca5b7c16f06612db62c485ea96d70bec199826302792da627c8b1296cf0fa43734b65860a08d4134813c96c71a1c362864e967f01dc59f467f8cfe1a0436e4b61828e01e40118021001e005c03b8b5f027e113c184813d10f61c440ab86e696bf1bbc0a98710829f1bbc0a786e696bb1b8433a472d8f7a055c3964b5b860a08d24b4c41d02971bac0a586ee927b01e403b807512d2255408f893c96b3039c4df4b3589da2cd25abc2410de919f637f87190c221c820dac1b509a10c5633e831496ab271c4a380df137d2d4e1458b26968b06c41228234968313c42d045e38b1a145c2f14b3985f60cca440c5710bcd1b2e2c68b388ce30a0c17e824b065d198e3658880839b073412e86710cc51b2e5a086ca8cdf0c0c5a2463d8c7a19ba5a8c5ad0bf9052e0a586fe964b10740b78b24969f0b5c13d8b4d8b220962592c07900ea2c925a5c71d0c2e1bfa332c6c10cc92d26199826104692d1e03c8077088e04fa5a2c0790b720aa2365c79b0c361f02364c6cb0d912d0e2c685e69683183c308878a967f14c411c4b2f80f22cba59ec5ad0bc92cee13d82589673145c2f24b37966e1ef430b878a966f185430d87968287028c184813c827f04fc1338142966b163428b84b70ade178a599c9bd01ce27ca598c5910bcd2cbe17b82a0965b162c14085a08cd71b643354b2b8b721802594c1bd0a5e134a593c5850b411e1607689b88ed31da40f88784964b0b640874b238b2a096a590c0e701be272a3ecc5b90ae91f4e3e987d90c1a1e4a45bc6190fa508ee2d685fe847308e4132823a8bd70ebc1e045e987f603522b5c125024209aa25fc5eb0ad217a225cc5b3054d12961d783d0866b161c43f41b98372129426740c3897215ac25f40bb8186098c05d4331866a097c19848b5916e22cc30788b4963f0bf43004289851207b258ec03715d12c6e03a8387006e020a58cc28303da2c5e132832e962b0a1c2d34351867a0d42589c28b0b4d22063ec87b90c261e4a35ac283051205ea270c4e10d6e1b4c35a43c38a560dec1da84490b6e0f441338600877f0efc2b683c283df15a42b883bc83d707ac13081ee90ff0a2c2d2487b814602842298377005521de43b887b10fe0f5c4404b11851a169a43ec28d0b4921de43a887d07b221da43ac3dd07c621d2587c0770121127e0de849f099d2c362c3859e961702b4227830907a215c43004ae980ea2ba2584c031038e016a583c50306f52c161fe85749607176c2ba46698da619a2580c04115ff088c0454afd88020dea57dc1c315f300fc02d4af78b0a168a57ac1e700d91b0e36c86c28d071b4434146718dc219c2579c1db00d92bc6020808a95df078c0364623861216b43114aed8da2192a575c0b704d5195e368865695d30e040414623888e188c3004ae7836a09aa572c3030b720a9226ac1bd09a92b8e0da84ce90f30f8c1f483dd10f1139e0da84e706961342477c26f031a0afc127487990f223bc570c0a707a121ce137827310e5) (ReplayFast.packedGroup 6 0xe6408d80889737140c57ec07915f92be60e38af8818309fc0604297816a295214ac0330101069614a829703492e661c38b97806e02025cac38701092e062c58b8083c700d40f14b938b1609621a2c3c706892e461cc811f01192e3e048865d0e7d0d161c984c306892e3628385050ae92e2e0cd819f096a09625c4c3c7068d2c0e1c1837b084e141c5814b878e1a15d4283837a970b14043484b83899e15cc1e84057966e17d402b4b818502168a5bfc1eb10212df6012819e96f70a0412c46b3880615d2354c6b30d5212ba513c5db0ba21c34513857496f30bfc43d41d783ae01a22dcc3030b7218125bbc39b045221d25b9c08f009609aa59bc39b166d2dae2cb862e96cf0fc40644aeb81722baa5b2c3cd016110ee21d86ab0d112d862c785e696bf00dc03f41e383c601a25a4c3b301390a962de82a4968f2bb4044465b8cb619440444b45824a0364151887b0ae215a45a0c3c108512cfe0238068966f00f457f4b2b830200aa592c6ad0a45002e32b83f10016031a578c65707e20324005c00b0d1d2b5e261834895ab0d24547c52314b31ab43454a53806a294a52ac03d00b1294e0ed806894a300bc03e4a4b845e2c3a51ac3c70d89256601e808891df08bc0494875807a022a3a1c04f01291b66000808a8daf16e418182a28da7088c35e46d1823e2dcc003c00701110796242874283af075c0f2826a8d8b01041a346c1809e023a13bc02f04ed1a061c483a28cf30fa443a4345866e0d121a4c33706910d1e19b83468cef1a0433b46678d02199a32ac6790ca91a4636986908d631b0435846af8db21b5a354c6d90d5d1a8e36286a28d0f1b14343468f8da21a3a349c6d10d510d9e34983668d231a441b346958d2a0d9a347c68f06cd21ce03c8077027d1f4e07a808106d6035235ec39515e1053e31b814e8c830edc320467185162d022f4c62b0ce1160e03c85e881af01e406b40d380f2034a06cc07901b1036e03c80da86a70cf41a9434d867a0d3204ac077012913c613a887281ab01e406a43bb867e0eea042c075010901fe03a807e894f160c477434f867a0d3a176c341094d023e03b808e810701d4041408180ea02020aac2ed02a90cd627883348d571af4355470d87f22562342c3c706ce0d1c34886d30d091afe115826a8d5b1ab435f46c38bde1492023c045008e09aa339c075070a1c32321c4fd0a4909de3708059039b09dc0e6456780ea0e1408187d280e719e4321407180e20034039425d8b8e104a0aec0b508e20572118c03f12b9069612e85670d8619ca0cec1a500260672048c077009a08c4048495987ee15d232cc6d30cb1037e06f896312b2038c4ba40df9496037c0768a34949729640738a248c8b1b4c3224a31862620ea513c33f06f5259e18989f8919316dc30048c7918e230c30788c8854b0c04152495d816a01624aac95501d60384077895c92ab259c07880e912a9259e4b380e5144d28be421883d0c1e20fa516c4770825056632f81589447098411b49e982f205d4142832e933f00344cf49bb875e15d24d3c01b033d267e00d819a933702d40ad49698d4e1a6a02fc32d04ce02fa02ec05f000201724b2c1b1046d1e5e03b8453011e0ebc3cb496180862c3a0a4c3f50291255e021803300d9198633c8660812701dc04948b78bf6115243dc5b305451f7e1a085748fa700cc040479b8b760a8a32fc6bd0cbd1a9e36986a68f2f012c1e9479387fa0f4a3a2c0770e5a0034047474387ea1152398c0750e611d0607784128e7f01dc398c043011d1cb61c280770e1b040c04046e78a360b92370c02f00b5196e35e865a8dbf11ec4b2432b88f6298a18fc31f065609aa35bc46d08f629c233ac6750d2e118c2368ade8d2f19d456b845d15b119d6232847908de2b52337cae706a11976094812d04d5192e23a83a88c930dd4229452b8a560dea320c0ab07a118ce1818b2a8c5f09fc12c46298fa618a43cb86090f3518a630886170fbd189602c85f58c961b4431f45f38f262cdc45b87b8851b098c12f814482df2d2c38c4149890a109a0a1c69706cd046632486790d41043e18082a081e7046403c814913da1c74146816f02d2050c37586ef05560c8c18d85f3081203cc37d866f05521c842b486090b461c62079c10f0b560bc406282990cea1b8432e80f28be71bac03c89e908221c242f986fb018a26ea2f9c07903de0aa2146c71d029227b4388860b0e4219bc59f8b6a84e71b1432041578e321854388414f850e13cc2d3414d85920aec398414982320c9c597871d0df6050c0a781610dde18dc38c814d0291053e388871d06ee0dbc21386eb081e0af4547414d864e050c3888b2f0df60314375816b16cd052638e8079057628b20a1cb2f0df601e40b781690dd61bbc15e80c51459046608c863b13da255c0a1833305ee2daa0a1c11902860a1c517871c828719bc17e8b4702861bba08cc10f00ee267c03c8a230232047c52981570cde0bf40a1c10f00f2288c03a89610042003c03b86fb0526031452886eb05aa07c40ff86f514962d140cd4119821e01dc4cf80790dde04fc139814f02ae17d437a822914a9043e087871d0232050c0a382d9029a0cc208cc1190286051c1468149029b05340a181470c4a055c386428d829a043c1bb836f16be1cea0a6c10f0e3a04640a181470c66052613986ee8233)) (q (ReplayFast.packedGroup 6 0xe040424c75870a31d2607c2d51915095e16b825690e309fc60746718b0e19c2421c86f1086185c4384cb784b2067265ac04906aa2bca610c47b1841326601a8c9899671a645ea434987120d22658c0f7053604940694b63824e100407b80d4960301041ca8b6316012bce01a8af2995f12cc0cf4c4f989e09aa656c38f17f9309e1c58c2699570dec3efc33f0fbd1e6e07e83fb070201d45ff8011002a1e6a654c0310386016a653c7e507c221622c4c5890b3d32961f188148d1f0cdc1f783910d1d289601f8a2499472944601c645180525660e3803118ad0a961c7895917a9034606882a499430e3c5ea4bd380822f4a5c4c0431495106620c83be96570e1c0404a5b867a014c5954a2587222e2233fc6030c660bf417042ef8b5219fc1774955944a047c52d45cb8b56172a06fc95501bd327e161850f0b9132762bd84df0b3b09e42ce44f98b1213e218cc2750af20ac42d583190cff19fc2e44c9b89ea2c4a12bc27b0b22095a64cc1db033d325e17f82a8992b00840078b8116260682292c39b0a49324e1838bf29923165c2f54c8f84fa16540cb825a8b4b162c14085a4991b0a042c582569917165c59d4c89867a0cfc6174c878e2a1c44015405f850a05ac02f47d382461f4c642c019011d320e41e814f10c532062cd886298ff162443e4c7d8bee04c422a4b6396c62b5a63dcb11162601c263cc03504a2077c0cd4c778066313263ac107172d31ce03584f700d131c6322869b17dd177e2ef857498df0ff42284c6d86e614d20aec30d01de0572635c04d046d016e01f805a98d312241d6405b80b61a023a2c12f0e89148613f8254887b013c34f843d0d5a0d9429045258a4a022a633c04900d931960208ad692d325a42094c6386e600aa630c3c710b1317e55b8ad1155b08bc310463f8b1618ba02cc63f00b105de01e802f07461a6c34c869d0c8a2bb41398a510112016406e8115016605da4d3c98104062ab2194c0910651194e00689a68a4b194c356852498bb006c0dc835095f300c457c4a8f87262a3c1a44c5b86aa3166024835098af0e3c01e83a300b72f3402d46e187462f343704c55801a2ba2629c03315d131461c280fd0529313e04b812101a93136080807e989707540c0819a8a4f12d42588574887b1a7c34c86ad0d2610f421c8115078a02541a9821d0982149a1d3c45f074d312619383250abd311e1c6838b1599311613f80be98870e341d24be188f602d45f04c41833e06740c182530ae9031e1f880e3018d30fe1c183750a2a10a21a4c03f069130f624083ac987702b41e844e389c6127a61cc1230d8130de09786c0973f01445cf4c358146114a619c33d06f530c6027834e985f029c1e947f78ffa1fd41ec87f697c300f41c78be100b130b63fe83e30ff130ae23d83a0985300940d04c2788d20e82612c4f703d5308e15788288d8b0e543624c21871e0e8260fc3850206021260ec5e10bbe12da60dc4470612180a60cc385020e020260bc3d10cf1029608282e081430294050802a982b0e3c0454625807a189404546d18cae2bb41cc86d0982701045fa4c11815600aa607c59704b530362d485f10b961abc3714c0b871e023247ac463074f0e2c1d348f3871e0e8a31ec63d0db923c65ae86d491db00f402d4877807a2fd233cc8770cf223b41ef83db11e523b647883e511e919e61f3867907c223b2604c4fd071a1a3a603c115078a10fa602c1350e7d300e34d8bfc88570fbc1c58690884b10941b5842a98030c1411b4bff870202025fec46d07412fee01988e897f3041c0424bf7802202025a2c0f90b05075e57581d690eb048c04742f5968a035213bc02f007a21d404486e100b20bd404f823f035209da475c03f068d23a61c3808290ff066c0cf84e9165913e627c887e91cf06f426745b18802035a0dbc02b036e09aa2d7c5af0b620dea45ec51909d612da45dc00d0036068a119c233025a024a310c04f161d17c62d485f084771884183853104750bbe30682ef063114ae29585fe9173239c45e88bb09b222e2473c8e909be137447348e991d6136c4744bf5871e0e8c5eb808a97e716b43004bf187ea0dea5f7c38d07452f4e19b8bd297db00fc5f5cad717961a025f4c3090c092f9e01b80828c93192422883090bfd19b6332866c884703e41fd842282332f9408c8bd497cb00bc076807c97c70e24118c47b04622f865e683a0968f040c5ca463f968e18fa5efcb4f03392f76097808e82f304bc0bc4bdb843a024a5ecc475022e0e3c4ac83a097af195435049598d322bb44ac4bd588ea0e825e9cad709fa0d9a5e8c699073d2f3e0188af90d022f3603986a097971a1c34e4bc987e21a425e3c12f11dd0ca6477822f0cba0ca40ec824c978b120c2134b2584fe02f234acb250d292e161c98b84827304e40474bc380820e5404443678d0e0d9a5e0c4ff0d212efe398830512c12ef6111808c95ff0e6c57f4bbb870a03f404046bd84521af25dcc269046d1e6e3cd8582976f04d43984bb58d5e17221a6c053099e0d325d9c0ad07a92ec61cb868e8d7f023c35f8b0e975f010c5294bad827204ec13546bf860a1afa5d5c03500862bca3cdc13306f61e6c06c4ba987920eea0adc0b302b52e9e0c9802a95af0e4c56b4ba58dae116232dc3f1022e196c0634ba3867a2c1a5d0c11b02b52e7e029826a973b) (ReplayFast.packedGroup 6 0x29e24abc67510b2218c1ec88509083182442049118bda219a176c50505d902a605480cb1691196e5878305011d16fe01a819f04fa33940238ce880b300f408b865b00060162055c3b7015602721b6c36d06d60bf417b85be921f013c1a8490597ae1af2481c101172923d6281838317e122f641a882b056e2192414c0330105016e0e4805a8e7f20a441782b710811afe10f8c128caf195c34c8ca08d772bb4659465795da195c00346b98d322ff234ac38317451a3620080da8d0f013c19e80771862317467041d981c630020e9c04f03a607645d6808e894704544cd442b894a10a21cfc4a3099d0d1e2ca85748463081c4a3403f807e271a039c42b198d00fe00489fd00e6242c01f86810d3a09cc4e9803112b901ce4e3807317ce0e141b58b5f163627f4004868707260cdc48a890f09fa11d41cf869b0d3210ac3418c091222240c1188ccf078a00ec1a3468780e62c6c50289fd00e62f9c1c2836b16be0e4c19b8bef0d321a0c66b83c513fe2ec466f8a01137e08c607d8135174a3212039c23100e6252a190c27f19f101ce1188009121a00bc01f8321046229845078cd300e61a32190c2310a9a081c5084231928e0024190890b072600bc118432186421a1c10389cc8d0f2fb42a68a6686b323d4512432180122412116c3f101c628b2086c5c31a21002669a80091a662ebc05b8043199a1afa004c359073a32546998009021a08ae58d8a04821b34cc1168980801334cc01a81db192a00242858359073a2ebc5d5804317121a1c5af8be712ae0e144b0808f177e08ac051826b06b609fc190819b033a04340c181b9117a333c1a9856d15c11a1e2858d33175625dc1ab8205064225ca004cc95001232546998957128d0d6664a83591a661a1c1168abc8d0f34cc58e855313010d6664a8d330d0e0d6465a8b1d12ed0d6669983590a162ac4190820513e11a1e64a835900130e4c19b834309fa34cc5d581db006a2ebc1ad89610e7e2c7410e863912fe0a1413f84c30a461a5435c86bb0cd21a1c1a28ad712fa002460281f312b6081414883f1033606744b982df12f6060c60e43599a6600d4021835912ae25e264acc95073a34cc103822d1409325664a8d3313fa32d44fd4c958686337426b8c951a73154c69bc2071409325664a8d3299bb33745014d359712281a630c49518c134ce4e982011a5e34c65fd8a049a5f251c696c1ff13a534ae03482610c7123d634388f49a530804103896a9a4f029c1ea4d25928e081c2a68a0499cf080c0ff8a7c99bb15644fe495783ce255c019804300d21cc431c827f19cd08b62a68bab06b608b431048818ada2202599cb3301ca03c44e0422d83b615345d7822d0456010c5c4807706b61b04051826b04fe067424f85190a260d4c6928cdd076a0f42692c35b017a0cf413f837b0a2606722efc0db01aa03dc15145d58baa177a56fc47515bd348e0638b7c9a4318bc0cd40c783b2074c1354007822e001c06341bb80920d541a741b7836e06ec1354d1f81da27ca68ec0b51399346e2c285e68ad715ac06a4d1987fa1162039c07312b9272e2f083830a3912862f089ca86432ebc3608621014608b405e8c7904a20c8466884a1096e15a42c68cb905520b7a633c35518cd345e5c0819c9a2b03fc5be85828bdb17b451786110c26218a335c32504990c5633583148c5f165431741dd83ba00d45c744a989522df2292c5ef0a49344e5cf83cd06a5344627e851080b300f402c427795da09cc13b4d0f871e23cc5eb808c9a1b03c450d4b7795da2dda685c6b301b52e3e1ab8c66967f2bac59f4a2d8b8628b243dc043199a2e3a167c2f7059e21ea684c58d0979341e13d826a95df00d45774d05806e3132680c621037a2c823e9cd010fa5340e24283f5116d3406006887497a311b4604838d17a133fe5e08cc699fb0fc42368cfd073d104e2e380e9082533f65e0869a91eb1a7447a4cfb8b2a096267ccb6b04b216442124cf78c820d4a666c035017233320f4c1b103d133d617c832e99e70be411b4cf18c760cc2301c2fd0c0533be2dd82a6978b132c1a946a987ea2f12262c5f90b7d127624e86a9098933b605e806898130fc46044ceb877e19e25dcc267177133a604b802a99cf13ac0ce4ce583be07541354ce3804a066a642c135190a036a670c6410055337e1f88bd518121a62600cbd500161a62590c6c1180218823c2cb210f0a27025d3c199174d2df60088b7c99bb01dc19e804f0d8218841bd849f08960d4a09cc04b0271336e19e835f0e0d30fe19282e48253013c36081290d7d272e1c18c3f0a3927164e580f1138929d622f847314e933661ad806c970f0e0c5c34cd7872623aa66ac19d1176091c5874bb187de14045d84cd3807e2b5a668c1d9197d2b7e234847f15bd333e09a808e999b077c03446b3880a1aca665c36b19930dd428e4cc78d360e9a662c36306a1330e097809299830054014819a997f09440ce4cbd85be03dc154456f8ad215bc25d4b7399760d4a32ec65d16e532ee056826a99730b7c06682e4993f0e0c2f0810502911b0e1cb86c2992b0d6c5d54bd387262f4a177c60d05dd196e071865a8f2f1b043cb467f96a219fa645c57d193d0c6630b831895eb0e245ea435986b22bd263ecb0d192928d62458c7c872b0e5451a4b6580a22d92625c03518952fe61c28bf8810b))) (q (q (ReplayFast.packedGroup 6 0x341a031c27f00c606ce14c83250179053e406840a80c73114031814f10e2060401a819e829f0a6416b814f0f020b5413f826506420b2c25082b90a72140c199851d02ca0dac06b81b281cf286c0738952836706cc206840f0fea203450d440f881e104406287f90c2a1ffa208c8390c2a20d2207c8070c2a202a206c7fd106e031440441b39482270440681b30ff218543fe42b985320b5c13f826505aa0c840a78781057202f218fc36f06f2147215cc4a104ca082c0b2832718921b8c1bf851d075a0de41ba850706aa14ac22a82b91a4e1fdc40689b715b62a845698b0115b9082e1b483730a39053e14c82d504fe0b5c132832100c615242a58537066605941058b9d10e21284622804700da0d5c0a7825b0ada15a461785ff12ae0bc62188cc908a9082e13f820b006a02fa105c29904fe09942a4833302ca14dc2a582d50642018c438825b094215b42b4858b0bfe02fc03284fb098e30bc22b895680c709fc1058063017d082e13f820b05e221c2105c29904960b5459584a1063e31140ea8a831526082c4bd431f85320b5413f82d704ca092c190831f08150c860b8863b06650c7e14c82d70496099413f831f066618ec406431f85320b5c0b8880c835f0dbc1b481ae853309fc18f82990a420bc60ea80be857b321c38c83e30e110a665a78298857310b4693842e853309fc5c98299057a103441b827f05720c7c132832d02e210341f18834857b0a6413f82b9063e099419681710c7e0cbc3038165064210442bf82bd0b56172c36d86d50d922d7412c859505e2103c1f188a3193a229a207c2b904fe0c7c132832d02ca2022178c2f10cf50c8613f82b9063e0994196817110ca1cec14ccb6b10ae09fc15c831f04ca0cb40b5817116d61094428863f04fe0ae418f8265065e181c1968165081a2dac2078321114a234c17880c5057a16ac14c86770dba09642bb85ca864318fc207827f05720c7c132832f0c0e0cb40b28171081a2dac2bc85cd1142137c45682bd13c207140e48a7f125600d412c856d0b2a21e43158320915b2dac13f8cfb11a12286303840f0af2167436386af1066172e15e85ca8b9b228445682f1018a0af42d585cd0b9518fe31f82b9063e09fc132832d02d605c45b58bab97561fe23fac7f907c61fd25d5cbab0fe92eb63ff88010c121ff235bc23f0fd1073e13c81a9039d0c7e35b82b916d60c7c198817102d61fd45c08c2c97570f8c3fe4b078c2a182c44f431f84fe0c7c05e47e782e233c2219c7f90fce10cc4004a439132225c26f88828d6f09fc5d58a4288c7118c35b432181ba0c842d884310102296a521c0dd1a0e0bec5d6840d16d609fc12c8b4f064215b44068a430b622b842178a1494870374190852116be296a406c0dd160e06ca402ca430b36291239dc3e310d910c61b58454885f1cec218880d085e201242ec9f913ea119c4f84431886210cc42e4bbd811e08d239cc27f17551cd639a8738976b014c5e247358e6a0f8c39b4baf870a2f9a5d5c17101792e760c0819e9667162c65b8c8c94b72ccc5ce89448f0318dc596473b90ce216421b8806899f296c26742b984fe33ec5d5414d829a1e0415c873a975b0bf46834bab84fe02fc13f852119320604683831d01792e961028972973b2ccc4a080e912992e2630488c4970b34344a94b078822103c4284ad787b21c3a551c2f705451b8e026808e8be30f5c387440d84fe0bdc12c85690545102e0d987f908161fd20d9c7ff10ae103443241af836606ba179c5ab05e617c437181fb17691426284837a91e301044788ad694f7046c52c493987560d6a0d7c1af005524b62da85fc925301dc58343d58d82023c02583d4924724a453d892d124524a64948aa3038624e2494c1c5038e24a24d0c4ad1581255619e8360904311145d942eb92aa2682174c2e905d62082524c9f905262922545c5011515195e1c78656919b174428a85db1955173e244812f0272024c2e788cd07a528a617d832e91e32f2c4794381870231a2466c57107fa19b422a45cf88a6115c1ff866c8b9b23c414c45638b9a158c2e7488f852628a2446c27d04d5222e44582b3058e0b14447488b911a222c16488cc911b0aec15c888c96b30abc16182bf11992d265ce8bd7184d2bee0188afa923f247c577c1c3125b07244ed491f925a071448f48db8c22236a53ac47514e90c66174831895630cdc5c241838962060a4aec28712b92a3e1be8c3c8cdf04c4681465d801a2eea264cb9f0cdd10f61cb843c87e716d41bd43998a5a114208fc11f07e6118c1cc4395871e0e52119c09104661972176c04915dd001e34d80070d31060e0c184c905d92a2e2618221151d29661cd8bbc82b3056432844e38a5e138a2c1c051012e0d3c05685828a47319452c84c309fa0e4c2914a61940a251c10989e28cdb14c418385fe84e32d644ff401b84e219b2009c01b002601b2516c20b04262a2a512c65b046d28461238964860b0be4182817a939b15cc570499b8c16236246dc6090c1e236a4bcc245050633d2299c977008224fa146c28d0d6907a612381e8837b14cc0de839e872b118c1d08bcb0729001e32c8aed000d128e251874292c3039c52846c5871a2ff221dc11717850e661cc83c708761b124aec63709d21682336c24f0cda073a4adc4e91619085610a820f041629f210aca8d042a) (ReplayFast.packedGroup 6 0x1f440da875e8f070d0419e8791036a1d42364c51714120d0419e87c5099a1344296862b04c209943e5832f0c221e3a2cac33d09ae0d04157876d0f061b24266853b0a5a28241ad85948d93282419e87cd0f9e137c30a87c50f4a1b243db47838eda0abc26b8a090e2e0d0419e84cd06820cf40da852d0eb61d74304875e8edb135c1a0833d0eda134413085a68ef71d74306875e8edb0abc38b44258b5a1f7a10ac26f08490826041821512e625bc104896a855f135c157853b0ed70cf440145958f4e1ea430487aa855f091c157880503f221aa157c33d1536130c5484247802a00742a6876d0a7a154c40b851710ae0abc123880d11d22c3c42a8818855f215c40b85170a9a14f43b68a09103e20e4419885915560abc3ca8341067e1dac3c18799057e18443bb85950fc11dae1a0833f058e0b0c304876b0ef61e742cac5950fb1216642c84dd0f2920ce419875c8f2b1f5c161879490d70cf44bb84c3130520e600a801d049223a4587881910b2080c41c4859867a2a9c2618aae9033206455548578aa60cf42a683410a7a133442b481f868200a400a887f0b0e12ea40bc33d0a9a0d0429e84cd0eda207c40b855310af0cf41ad87a4903f2aac00a88e91033080c4bf481786e60da428e854d100a154c3b687790052005419e8c99033e0d7c5a987a309b21e9a3bccce70ef225ca3b6c54d14120dcc1b48341002a007419e853d0c56133428e88170976161c3b682470496020c587881f1032215619e8839109e130c429c1ff1501213e0ff8a88903f207c3e74839867a25dc4c18839127d1db61b983690c5614741a084bb0b0e165419e853d099a154c1ad876c907314cc280822909860e4a40cc9db03fe25fa3b6c7530f4e1db43d284dd030e276a40bc37306d21534315851d0a7a154c0148015101a21fc19e8341099a206440b48338ea2185c3ad481f8f9a185c3c84819867a0d6c00e8af2902f0cf41af87530f4e1e9426e8a02901b282419e81db0ce2092c1af880b8f121e9c30b87a88ef307f44b546e98ee2184c3bc424585060912312c33f067a1c6c1f483dd0dd230bc38742bb805e1892157c2af05761e62403c369002a020a402c01511d1200e1ad87068feb0cf41ae87068aff07242bf450980ee0ffc28447eb84c62dc23c2c22918151e0603c83fb0d291d9e1df83ba8e7719c443f473997ae2fba363c09b0a4d1ade50d86b188ce2852077c1f913cd03ae39c86b701d603bc4a646af87fa149a30fc3ff0a4d087e54d821f13650e4e1c98ad48bcb16b42c2861f0bc9159616b863104f6092467a44af8312143c2be84df193a1b3436386b10d5e12bc2b28c8a8e7327144a147098b0e12da0ebc25f04c2098c0eb46dd8ece185c3b246b78dba347c35b89748dbb27144b1404580f2011467446db85f60be404945638b2617aa122c2f9048a0cca127c5630c7a093a36ac58712b91b3e5cf83528a570fcc29546c9875613ac1ad46b781de2512003c38f000e0e9233dcac313422a0a33bc86509a7218c30b883c837f134c59481bf161d199e47c88fb0c2e237231fc5710ad216f45a0462b8ba617743ef45f586ca14422e6c1c3006215fa2e5c26504be07b22d5c44b187501c60188be280cb100406a401383b601940098d2100e1168e5e18bd70d01162e1fe837a8997132c44988950c1e2242265c4cb113e184c44c44cb8c22186c44e41418cb60502029c05309960d422bfc03d11da17d457f40a1814202f2290c0971a450a1e14385a088930bf446444258b020b04127428185022cca1f1c3ff08a10f0616d8b30877b162c5bd43b3819a043a12dc58b0502096a057c0af1821079e0f38b8e820f041c5ca436f88360ef20a1c4fd0736050a193c169011d0af60278cc4853300f41148bf4839f22d4463860d0c2e186447c41b38af2073c30486670d9e16720a7c61713f1031640d881909b2205a031c4491191018643188650c12219a023cc450e72018c14c82d505ae09fc592831b1646323c0cc80c5029e0184023414f884a16541e0833f07ee0ecc213836f174d03161df829900c606cc39c8b25064e09fc591819303320af4647831b02ca0b5416582d7029e011c0628baa808f011c03640c580c20f8c401870b10aa214441980c509d600ac1ee88050a42213a1f1c3e310c6321c41a880707b213ac06288590a4220121f1c3d707c61c6c42d802b015614861db85b115c10af600f8017077e0af2263c6b70fd51286304881e885b0be41248332882303044a343218f0a0c844a6440b8b6e2c12031cc450532018c438827f08160ae601a82b8881f271c07189be8643250c071894080ff00cc03f40c193fe03b44e340638e720a6416a82d7029e018a032c1db0641018e0d9806505320b5c422884b00c6143c250886a80c703040318a168367162c14c827f0822168a032cc45081e1ce421680c100c60a6416a806500fe06cc552820712e106ce13f81b289430f8c429442d85320b5416b814e881f09fc05f8299164a0c6c0338065081e2e74683440f85322c9463b81710182018c16a82d7029e28b42074411864e02f2207c98d041a25b21bcc37918c510360198c1881831ce4622829905aa0b5c2128871006a030415cc1d51739030614c82b91649018e13f829900c60304205c2b901790c8601a865300d90ae618d8aea8183018c14c80c10636)) (q (ReplayFast.packedGroup 6 0x6c19f836e80371c7c0118187002a00741b4806900da01546448029004e18d431b830b09e6169443e8577010617c43ab87b50ee21e340d584db0316006a041c187002a00741b4806900da009c2798c7f0e15006e160801a804f009c38d4029830e005400e836900da008c38b8341067a1394266854306b5009e041818706d200a40138015003a321c0348c8907ba1c3a041c187002a00741b4802300da0cf431d83ab06b6135c29f84e501060c9c12187008107061c379871f0af2008c303836900aa020c13c859d0d9a19940e881a7055a06a21b4c0230fea15544aa8706864f061c379430b8b0e005400e806d00d213bc43e42ad803a0ab20c3c33d067e008c18581870756123424383cf004618d438d87a107b20efc3cf430384c609a40f6418780460c2c1b483ad030e0c9c1818370864f0dcc27c83db0e4e0c9c39243db87b60c9c1ef87ae87b71ec41f287ac86e70f6c1b987b107d21eca1edc7290e560f74393437186e20cfc19e83cf07a602b422a418786d20c2c1d68565030d0f5e02a836086e70f841ef87ba864f0f6c1eb8728861715943b543038c4e0a2e0148015003a009c14542ad944a08e2145c625190d061e03389548107061c0118369002a155c2a8855b19b6020c0ed81e8830f005400e833d0046155c2ad818685030dd43244257867e162a125c3870a390926024834e848f0ed42d5423b84c6344a0d4c1a903561d8a118c2f704f60b2c19741a193de26fc0728946831b2814040c1fb13c5008e0118a05031a03741b48015010208c20c6c20b14120d040148015067e1bb41238257031a092411d824b0342107414085ad0baa1b2c0d141a1805200543ac828b0341092e1248257048e1bb40118a090682092c25b85690b1a0ab42ca866d0dba07c43bf86d7060603fc15442ad804628241258341096e1634156424b847606340148015034508ee12b823b0493092c0c6c18d04b6063412b823b848e1bb40118a090e36185c38f8a09083a0b6c2c88b3d05010636011824904760634502830b0a1e1f5a185c18d14120ab612b86170e3d0636504825704761bb4123841d083e09241a0833f0baa0c2c30d8775031a0a041b48a7d06220ab4527877f08462b92185c7af0f760f9c1ec872919121ec2140c2810f8618443dd42818c36184c3ee423b84ae091c3768023141208ec20e858505020c2c2f2873d0eae184c3af430b848e0d0419f85d4850308ec3768247083a092412b8023141216141a0833f0baa1f7c2f285b30dd2062c53e82ad0efa184c3c3423b849208ec3bb87a905022da43ae4281848e062c14084f313b50a061b8836909ae162418584208477092412b8a090c320a04157823b0ee10abe18587068503095c504861919361d5c18587528493095c12386ed004628241578341083a092468487b50c361f1a124c341067e0a043da861304921f2a157c25714120abc3e486170c321f1c3da87a306170cf42798938855f282401180c304160a2a12bc20b0e01092e011834104961c240148015055d092e014801509d213d40cf42479412008c12386ed004600a400a871f097e0b6c1258257166a068a125c71f0dda008c25f82db005200540cd824a85030d0414042af8346067c27a8b2c8503161c25e42578046092e1b48015010607a2124c5d50bc9091e4ff85c31409082e403802314c22814124824b0dee06d46948cc105960aba104c4470c6507a66948a04836b269c1038ba4831309c44a34023804608220c3ccd919b5008e0118537048e0a02011c023061614dc0c48247030e07a417c8a230859061e5048187036a082c12b87c30c121efa12bc60f0c2a1f82105c7d70fba182c3dd41b5803a0c9a0c3c01d17ba180a011c1890416008c0e08517036a095c0c3862b03ee29f2185c4f30e0d0a0611c821f0ded08ee0c589d2836b00a400a8cae831306d43804187830e06243b9420b848e278a0dac1b5048e2824185823b05022a5c145823b04150a2e27584e910150a061218022847708ec12386fd141108ee31589ee80470dcc11d84d115ee2e04145862b0e96008c3a682ad13dd08ee1b982810476282410484d109da1d6c27b87a689db18443af84f70f55134626882090ea213dc3c4436f8b1e0dba1b9c4d10412282427683728b2b1f7430687d686e713441048a09106613cc3a9428189a208241238a09003a16543a8874905021d743bd86190eae14dc60d837285032824123820909a216543a886230052005428b887f0c560a0436482bf0e95188e3a48751003a20cc3ad861b0c221d5c3af86230a6e0dce04a821e80470dcc1b48341004616cc5138d1a8eb313dc405421f843e08a411089a48dfb0c3c4f146c9951a07d453e45958412159627b870689db13dc27a880a89a3082437984d109da082a268c6f30506091c268862b065d134617c82f70dee0abe0f886fc841306d450141e9803a2c3a0dac24706820cf426b82af0eda165428b82090d9207a426f87a5036a1d4a104c3410052005419e87cd0f8e13340da852f0eb6067c3b28189047e29e20f4c5950a2e0abc26b824706e60da41a08029002a008c36484df03d216b4513862b1662068c1b48015041107a628b8a090f1e1844307878309a21d643db81e9075631b42af41e9850600a400a8565034607a2268c341067a1344315879184c22c5a3c7c341067a) (q (ReplayFast.packedGroup 6 0x8ae2e284ab0a2108861f884128293004461441038a0e088207ac3b5079d010623c8c80804f251c0208027006e03d2013c027008203f4081402780f605241b8822b0206009c0208385052a0e741e1841f007e24dc5e78a888457010408183fb070a168c08a8bf701a9052602081030ce600441c28bf9023f0fec17a40f59776040a013c9e30082040c6288041020603f41c28b97020601ec1ce834301ea1f4c013837081eb108c47f8ca91325038e24c884480e303d45af404193fe01041158041076e08144f780fb16bd01761f7845f12d20e9a02dc6d701ad01064ff804102060e241ce805b047a274c02e8071138e2f5434e827315f2038c004803f126e14f410083dc81c724045fd807f1362085c4d44071808201c4081405b808201744e9805b040234c202dc9d302060e2402d87d3138e2f5434e827315f2242a02ec041020601ec1a1805d00e31f4c4ca404180f60d0c08f805d01c6271c0208beb140e01045f58b49020605240388a05070e0cf45fd8932829301045a4810313ba0e1c4ef89dd067a2762071c07b0686047c02e89c7029227fc340869b02961a9c081847513a612b4071890b06b301fc4f7429384020e4a105c20113a1052603d8343023e052402e411f8206047c105814902060804490807f040a2742105c0f502b72e54502411f823e082c503411f82b60f7a081c9bf083a047c0818baf028e01ec1b88149979e274a081c41d070a040c5f3838510520804483411f883a307c4e34103820610741c28be707b1040e1498bfb0292040c0a3839d023e14f41f488ff17da2662149c37b13c5052620e8103028e01ec5d78370823f0dbc081c9c7020610745fc8b4713ed040e4e3841d0206047c2438745168e265a08fc41d06b21092081c41d0686271c15581030ace0e141ce829306ba047c2438149097220c2243cb47143910962b38b4712290dee212841d06f6084663a821113dd009e26b823d06be07ac013442584560dee212837b00aa0e741a1807b06e2135c1af81c9047a015426b8b7e887708f4155830d066222c2212c41d07e6242a1bdc41d0ace0dec01b872d0d7e26521bdc38906f60e8a022c4c3008910764ff83b7876e10744e389bf07e20e245ea843b0d3510764df8425076e107468284691409107619b89d3140a2f4420e890b00663134234c20513dd10765038bcf02b50ede4df838717ce10945fd8389073a121c23489c717aa195c34e82730a7a0edc57c841d1201121e03d834300ba11a6481843593a607f60fe89ee884b10944df86810d360e2419b83f1163610d221dc337086b2f045024425884a2fec1c48337140a33f44df442593c60e244858bfd0d3a09cc57d89d288471afc4f141d183a20e9a1efc21513c50f0e4808bcf1345009e40881c9004d016e4d189a500b624021a4c36b0bf604c422c422187fe0972040c205155d017602e808102b7150450140818102280c29b8a0480bb01744e3899502b611d450389051885056e4ca820b143101764e3834906e201740ad8983129e0fbc23a822107510d261b8805d129a056e4e3815b04560cdc57a869906922ec4500434995ea1a6c1c4833707be2b32110cab10d35078e58d8ad082b7056c4e3839d15822b1401f8abf08d2309c34d869f0d321ab434182211262010c0f18d2718c108865498389066e23ac1108bc1086a190a0adcb1b158501761b8894700ba02041ce83e881c7171c2fa83c280bb280c4e3847b071201745f3838708460e8449a86a1176e1cc40218661147a04540f180e302b501764e380b5140a01541ce835d096627fc57a86990d3a1a0c139834900ba13040e084fb033a15245c04423870e2b0a1eec3dd1269107e32e8a4a86df0dbc61043d993ba2fe41ec436f97ae10ea188c36f13da0c444f0441d807e24da1f9c38510510fa601f8a06855b0e1403a82ac876f0edc544437186e20f9650283e18402274a1d2c3a50d360f7e1f78bc080ff03ec03f43dd9362002454c43db8402275a1ecc1fd13ed0f0e2e38740876f00fc4c9439383f6273a1b8c37107262fec2a6897e87270dc44e3854d13b601c4489437b8d3a09cc4e98afb12150dc61b8896b03ea25ba1b8cbfb06e10dce0fa89e286e3271c1b881f500e224221b8c215139d0dbe1868966842b07d44e940458082085200ac01500890da600a85088683005429540af802a02ba050c01501410cfe00a8928867b00545cd4327802a16fa18ac01511e90c2e00a8ba6856b00545c342af802a16ba156c01517e10a9e00a8b028517005457e4279802a0f0a12ec01506f500ae00a802a844f29d45394215845214041c9420b8e721af20e8c6d10d3107362de82a6838b0ee4293405b8062016a0dbcbcd074d027e078825c811700f41c786990d3a2bb4139808b011223b452a8227044a027c0e641ab876a0edc5d184ce8353164c4dd41a78c1a1844436418b97ae29ea0c3c2b7056a1ffa041c015060e06da036c01511920fcc3004029866e0fbc3424027838a2482011c2c10b02085431e85c8803b03ec595401b84820c54253401580360abc00e80150e0d0076011801a802b0cf400d83ab06b6005400e835d18e63224014401b804e282400d862d051500a638d8ad70e15009e013806d0e0200a438a406d8036161438a80270e02006c30984250e4500a630d871a804f006c318820a8047) (ReplayFast.packedGroup 6 0x34e0248063169a332c15c83bd006a01a45be80d314b616742d240d38ad618e406a40cf8846017c1b985390a7a140c0ce8b1301a603740898111077e03a42e0851b17460a2c06784930cea165441a82b3105503a61b98035034600940ce81df0092140c28e859901d2083c0b5832f06da2dbc551830500d503a60c1842f0dae342a069c373006a068c012819d03be108c28180e90a360abc0668b61024e25e419782cf0a6a0bec0698a5b0fe60d2c3fb4127824e059419e816682cb124c33a891081d30dcc01a81a3004a0ae40ce85030a3a332c1b981df02ca0cc42f4832f06da2a8c2b58a5b175a03a20bac6091001059609380d10a6210bc36b80d30a7e296c4f0858f0fe103460d38164819b0124296827906a5018e01a81df04fe01a202fc539019a14f4211851b055e2cc45d185c100be2c64281806301ba0444067828b0a7e1652031c53d00be172c21180cd0a362e8c29c8373055e2cc445d806316262c6409380d102cf296c075c7f10ffa184440040d18a7214f402f8b19019a108c28d82af1662049c2e58ba306e622ec03185e70ada2c4c281828b01a203ac0b9828915c22ed2075c0eb0932132a068c0d10a7e27c4249852a824f27e45c287f1057e1fb2066c53d0a72017c5898b190562033408881130a7a14e402f8b130b962c64181842306e6332c09380db002200940d181871119049e06e81630196049c0b384f704fa063c0ca8b9f0055059e4fc885d09a61652066c53d0a72017c5898b190a1605940d386d7019a296c2438318819b033466580d682cb27e45c281498fe20b0c3ff40cd8b960dcc66580d9002200940d1827d09e9017e29e84230a720dcc16080cd1622104c0b3805f02ca1f9c4f4826705fa0bdc02382090292034a0b3c3730a720334588853d0582059c088815f19962df415880da82cf03341b9853d0a720b04665819d16fa0ef42d28a5b01aa03640b381270dae155c5c28342819b0dcc0668bdf019a0dcc29e8539058205d40888161199606745be823101b505d606683730a7a14e416084dd02ea137c0ce859d877a09ec118832f05fa082226fc59d0802124a26ec3730a7a14e417d832f04f60672268c9f910ba0182104ca5b09a103361b9853d0a720824088807908260334665819d16fa036c1de82b18dae083e0d38580819b0dcc29c811100f2104c29e82c102c60334093819d077a0d0c1588581034e14b426e89eb041e25421a1c9e110ba0d0a104c3730a720824209842380f2108a104c53d06e614e4160817d02e6137c1de8ccb16fa169452d80d90412168a2d2c7f10fd21fec3ff87fd0c2e12ba2d1c1a7170a27e226fc19d06e50b0619880eb02261fc43f487fb0dd60c442d184130ffe0b043f683bd0ffa185c26f8a768827146c209819c8b47278448c81c914b9167606a80d70462052227ac36300a613d22cac9f113ea01745544593801e00840cf4591822214e429e837319962df406d86d705e219d42b485808b1f090444386171111163623986b08b172c6433e858089bb031426f84dd10d10ac641b886d056220fa0d3c843034e210441f458782ea28a40be456582e60ecc11884c50ae910de4378809086e216a250c81d0942206a268c7e90ff61fbc3fe87ff1002137c26843198fde1ff43ff83190fe1139e45788b311820c6446144cf899e2c3a22cc8c717122302217c049085d043e087813102561314135857507922ed20d9c8831136226444e8a4303662212217c52d16160d4a184c30900d90ece1e483fd06a614b422c4305860a14e41b981830a060ecc2f481610a6a0bc4273842f0cea22f44fa43b382f60ecc18485648b0327b40fb89f880471dbc01187bc88f327c44fc84790ad113161ff84c48aef19d403040638a5a018c1a944a78a5a129a2b2c4f70ac903c63ff8b070ff103a64fc80e901e115a633388db11ee183446c45658aae27e2048c621012214bc5b945578bda210a2a4c83d0482209229fc53f0566308a29fc827057e20ba295c9f513f2119c488450f84d6061e1b1805281e31fb40c387ee81d303c4074898e81e303c40728a4487d3261c1f489888a131acc06a44fb83a226f227cca47127625844c840e981d2257a27bcb590e7d117e22f84f7157d117e233845f158d13de2398a1e89eb32ec279cb9f069d089e56f822689df177428e44ed8c120bca274c5bd05450dce1b989d289cb17742ba43738a7a0dca26dc619056227e225bc4b7116513463048a48899f14bc15e44cd940625644ca44bd86122fca25cc6b3174512de461860d118912ae18a83630e05110e2218498894f113c1a9448d878a10e20dbc1b7161105060a0808e800f11d400389be890f0c443f844258066007214ac29513f50f9e1f388508847044452d86ea883f19d4388441d860a08d2177c57d05dd047e65e8c3e81f30e0c07c811e88270abc598410982121baa205c131116d0fa6230898a87bb090c46f899b11c10f6648f89e0852b14ec14a43b980560dee1dc809c86d30cfc1b486ae852b27f4013c027040e0a54502854d0a7a0dec5018bed140d0f3e205845686f70dec48543c38a82281a1c9c1db0cd50dee0138207140a0dec1c98294876f2e3412e43938a9a002450188f113290dee14a8a050a7a281a1b8c49300810dbe5128b0e86bb03c44f74343902a0bd6121883c852b009c11ec1f913c5))))) (q (q (q (ReplayFast.packedGroup 6 0x146c16f86e701d222ec29e853901aa034c000818302c60d8c1df83b306a216643ec852f034e27b441d8241104503a6000851906e60d8c38181951745037e12189ec81a700041b980150306140c06f80d30a3a17742e98575002f0f241fe84531866114400b84a681a70dcc00a80df0a7214f400080e901a6072419982fb032a22da0e4c373002a000429e80df01d207c4069c51706d20cf4281832305060c5c0ca8455186614c406940e98002037c29c853d0392145c1b983690a06065461980e9030e1bfc13288b713da2d6c5ab41f186e6065420580e883930dcc281826104be0da428b8157032b0ff430f41579866061c37f8137846a2d5c4f640df8a7a000400a837306d6146429c80df026e04f419982fb116d04f61418cbe826f037c28c8373002a0e1c000836b0a3604f407488b7026e0c0408582e0827b098c12f825111763314297852d0c4210c465c813c81bf005428c800106d6146c20580e90646037a074cb9f01d2114c253845081d30f3428740df828e0dcc155850b04da32fc12886b51176129c1b1884d1096211c177883a81ab2cb4589819c80a30d241b184f2800314e42498373163614f40288373002a000429c850301aa14742e982d7163e03a40ce40d58a2e005429e8001032a014429c80d5009e037c3f5814081bf0c8c11940d586e6000429c8051096a0a1c0ca80d5027e055c06f8ba30892071419081c881d30a0c07441c981e210cc1138ad8838b0c843fc41578a7a0dcc00a80010a72014425a82870556147c166841f1746112433a806190ce218c41a886500c215e417989ec81bf1c4406f86ea81ab014400a8323063614f41b980010a7212d414385031412055c036806101d2035422f84a1141e0724486415782ae1c72028c539092601420d7c50306e6147429c8c33001e008403a81a301a20b6c3754051800206540288539141106561b980150306140c03c8ba308061014359852709dd014629e8373002a000429c8503032a14742ee85d3021e06bc5d18407076a0d8c02841c1945e17b4488861b10dd01461a788bb00a2194c12885cb099106be00780210cc6067c2e58bf2832b145c1b1884b108a186441d4187801e008439d85f282eb061c0ba8a0c830f11fc53a846714e105d62308a0a8003146c000416586d62df420c83ba821f2cb45ba819c81bf1a5c06884730d6d00061b980150a7214f428c800104a2037c087852d05fa2c7c0b286cf0ae20c0c1e8410f8a0614f41b980150002037c16582d50a722cb41288519070e0dac0748b7d01b2124c155851f0aee27b406887ff10021fec3f7857d05e5037e29c8001002a0dcc12885190a7a0e1c08785310a5a18cc1708165032a172c0f686cf035e02ac07b80df088605d206fc0910b1a037a0bac82502cf07c441a41658ca63312087c5390926043a0a7ccb1189d043e29c8001165a043a0a4c8d7048622fa08fc8971106224444c84af113504462b481cf01aa0f7412188db0c2a238a087c557141103be40a883d10ca12bc43140018a3214f41b9819d00020a0c0c381ec80030dcc28c8015033a14e417282df052218cc0778001093103be281853d06e6146400a819d0a720b7c31980e904c20b9458985cb11760e1c077810b0aae32e44f68bbd01221522074c5cb060607b457381b10a69000600a80f701ba14e458981c1070e116c0d38a1307521a6c322865901ce000400180e9143503be00a837305ca03dc28c819d1176133c14640e989f22d9c1c589170dc2257a073c64500fa254a06fc0ef07d1035606a846108e62a7a06acaa108ce2a72068c0e71385033e192811e802b0dcc58d80148123089c509401586e6060c29e8015096a033c01a8049029214e428c851700c6044452d8091199a0964068832f05ee0bf44458bad13f103461b984b50092024466682590306146403181110a2e14e428180d501a2019c0748c5881a3161c0b9810f092502461b98183096a146403181110a2e14e419880910c5e03540338c590a5a034206ac373006a066c01080d481230cc4024803500d2065c24d809101bd052643e8049066a01a20a2c3bf0e69049e0248035005607145d1411386160dec5d140e98a5a083a06ac53901a9037e4fc85f3019a11e206ac0cd041d033e1b98015096a14f40c185390a32145c031811114b6033c36a8b191676108c5d181cd111627844fc84c70ffe1ff42988174819f005428b85190a720dcc25a80d5077a09640c981990c5e098c12f80df0846033c0be8173174611040a240df80ee013c1dc833e81ab296c00a85170a3214e429e850b08462e8c0e684f713c227e43f8831304860c6433887e881a703cc378823f0de9033e06f81490ffe1fc40a787fc81970f2c058409d8df61be415b871c8123024416282c9105902463f682c70ffd00460088ce280c701e425c405f80ce2b84124405b811e196c048401580be01241b980350a7214f421180cf077a018c5a682590ada165c02d8113022202740c7802b002a0c9c06580d3041e05ac5b782f1182d034e29685fb19ed02761b9805f006a14f429c80cf00b6044c0248063169a0ef4034816b02be05b42c8405b8092018c12c856d169a0ef4211803501a6063c015805b013a02ac13383530b020cbc29681a680b7063c0248063169a332c1de8423064e016c068823105f6035a02dc42f00b5) (ReplayFast.packedGroup 6 0x1ac1a58bbd10c2218c42f8825035a13642bd849c80bf008c1b98015000614e400d80910932000401a82b90092060c65f819d16fa09ac1298bfb00d2028c053835300be0b6c28481c480bf018c29e89ed01de0522011c373000614e406a401b86e6000401a801500060ae429c80490306140c29e801b077e035405c802300de2bac135805f02562d9401281a3169e0b542b2406f8bf604c4030857507923462030c5030ba60a74262405f806a0ae40c1850315d609ac0958b65004a02640d1857502e6174c0f8401b803600040018015063614e458a837305722bac1df86750926014e43183e70fc9006e29c84930035008e12985dd0b31006e1b98183002a0004001802300a614e433a801a80a701e407b805304a6063c35983270536049406b405381ee00d40d182e505ba00942ee829b0a120484672401b80c2008c1b98001006a012400a8c77000614e400d80d100a6063c02f802b01560d3c0338cea80bf0c7c16d873680a70dcc00a80030a72000429e8061004600d443d81470572140c1df805f00ce2bac62c82e7055614bc029405f809205ec0358b5b0cf20d2c5858534803701840118373002a14e4000801b00be019c0bd817d05b601ba02fc18f009200d462c834f015600ac2968662803701840118373000200d402480030306068c010801b00ce31641a7805f00c6146c0d5401b86e60004001801500c221ec29e8147057214e4155841d02f605f403782d3107a20ac42f882509e20ba400d406f885e15a2031c52d0ad1018601185391625014e47288cf11aa232c137801a80470dcc00080350092005400182b900a60c6c011405386e600040018015006a14e4249819f004206745968253009214f463b81830a06014c28e8063174603342e982db0aea0ed41a9852f038227b406884c680a70dcc001801516fa32fc00082b906d6014c07b814e80a7146c1b980010006005429c867509260674596853d028e142c28f80530c66139c41e886310ca217c33b84ae80a719d42498b2d18ee0aac08880d1023e0b44030402395d601a2001c00106e600d400a8183096a146429c80630006008c586849b00a6076c0cb81df03aa01bc19982fd05f6065422a406f86e614e42818369032a145c00b82df0392055a029c503032a30cc010807503360c8407382d50289008e0018373000212d400a85390556147c24c8023050e024402981db03be0ccc17b82fd0a2e0182029c3730a72000c25a8023050e000401a850300a6099c12f82fd05f214d402483bf017a01bc1a580a0812305d4048405386e6005400085190a7212d401182870006126429e87eb066631e414280211746014c29383b5076219e2029c57103de305a011c373002a146429c80030932000402480350046065c0c8867100a602bc093801f10e6321c37786ff0e32054c30d822714dd02be2e9829d05bd014e29c84990cea145c1b985390ce206440ea819703b60b7c31980c90c5201dc09b878a8047145c1b98015000214640018539030612d40318b0d00a614f413380230cea126402480df015e044c16f40af86e6005428c8539174600040668267161a00d400181830a060bfc14e85350a4e06ac1d880a1893202f433c40538a2e0dcc0c184b5006a018c01185390cea1264024853d02ca037c0c98113015e0efc0508678804700d412f825102ca174c15482dd1636042a001c373000212d428c80150a7203a42d0800300a60c6c0118503008e06546728c330256007c5b240238636008a029c3730a7a31dc0c184b5006a018c0c381af0a2e140c02481951866007c0cb82e505be05b40b18b650766014a0e4c29d0a4d06be29c8503032a30cc00f802103360efc5d485270ba613142fc82d10c5227b4068872f04861cca0c3c37318ee060c25a803500c6140c073819703aa145c00b819505be149c20587d907c60f3413540e78a72140c0ca8c330042066c1df8517002e061c29380d1098a0b4439a400386e6005428c8539096a000407485a10006124c1b98035009214e407381910cea06bc066801f190d06be1b985390cea064429e851718ee0aac28f8061030612d40318539059a03243de87b90f821cdc30480d081cf0c6c1b98023806a01240238068800714e42498373002a146429c80010cea12d407485a1030a142c28b8003032e064416f86330ad203243c587bd0f8216a401140c9974616f409340038a2e0dcc00a85190a72000433a84b501d2168429e8c770306018c02480df174603341f68569035e099c089867505be0b9414880dd14260ea434d865901ce000c06489c2835f00d40248183096a018c0b283bf0616044c32080b70cf1037e3c58755030e037a0b2c19b05be008415485bd174503a658680b983be094419180b9051d034e1e680990ecd014e293829d19c901461e68c34808f02dc0238c4b15d500061b980150306140c000853d01a603a429c80d500a214742ee85d302ca04f402941658aea0f241fe8bb5186607b42c940538a060dcc28e85d30bba0cf40c182510aea22ec1fe83b3186606bc223867c80a30dcc00a80e90a72034c029813d00a1014e29c80d30392014624d837303060054074853d0002034c0b2851b0a72140c1b1805303da01440ce8653079a111412980bf0aca15d40f8c2d1098905961e48bb503da05920e4c53901a6126c1b9801504a2)) (q (ReplayFast.packedGroup 6 0x324065c001140903260f18a88817b00dc05e8a01132a00f45a489c6817b00dc05e807113a502f602880bd040a28ca05ec081040a27444d48b5f01ba0742040c20513e9014668289d2806f00dc013839d0192080455c800118bd00de040802700a2271c05e83c31636009c62f8037073a032c55c88ef0a8a192c09a8abb0d3628dc353822c81972ab431081d3057a06e424f819e817b2d7c58d802718be0f0c013839d017a2acc1af84ff0e0a01ca05ecaad0d8229ac623811509fe08140ec8aaf01f628fa040c39d0fa602f419b838901022a245158001178e0fc45438cff1509020658d8d050652020456840bd80a22c6c6828c5f0652020201dc03b128d01465448aad150100ee05e803b03fe248201dc0bd007601440ff89a30d8a2ddc34c4051817a0e7402881e8807702f401d80cf019600ea067c02710a60e34601896103fe293c61c8a2a80770e7401d80518002213a01dc03b17ca191c32f80ed08ea009c028822f019e128c55b40cf804e033c1008a80819f08bc01d8be50c8e197c07680ce80a32a241008ad080770e74028803b149e0864534403b804e281c5258aad178e150401d8a81156606dc55a40d197c226ca066c20314ad02f64a380bd019a242c1ae8a510c8a1a6c6568994819b02f448580cd071a0d7465140cd921603341ae802717ca191c32f8a07045e27ec067c475094503360138a07019a2ab449740cd86ba009c52886450d360e9c55689c7178e2aca065c38d023102f64a380bd12162f94322869b0c9502f605e894681932ab450340bd9a6e102405880bd0822032205ec0bd132a0a6448540c9923631c452840bd864a01dc03c812904be094466885190a2e144c16f80cf017316f412e40b1873a0142057c9e3015b029c5fd81fb1409029e0fc894681471584000855e8143088c291409d935208844ce405f866e017a04cc02713c9024632680050d2101e601389fa80bf017c369406f804e2522033cbb307a9006e092829b0035018e56484ad150901861ab82ec80bf19540a14053925a17f42db825c808f013c2f7838b08ce1a64023843d0d2608742608743180e0d4a028c001140d011e0278467072e17bc34f8699087a1ab434984c10d860d4c1b2848c804700f41148c1480071614001810e803703dc06b401789d20a8403c825c802b2c3406a4013806a004a007cc370b9d000e5c08af703c20672000c2950a6e0004007831506e6000c2e885db003e0fd41c181830a0615d45d4841b002d000e29c8001001e0c541b9853d00061c74281802318fa1bfc38c86170af209d44f68015062229b200ac409030a142c15589cb049e1be412181970de1000e0008373001e000c0248781199a14e43378c9f0a7a0cbc00a400f80060dcc01a80010706060c281800f0036176c2f08a270042145c59d81a28037003c29e801b0a72008e00183730002060c281851f06620aac4e584b512b61c3434a802101e631e438e8719066605442bc82f70e4213b437d401b8a720dcc00180490002003c29e83830a06006c34a801f00462cbc6668b15065e33d413382fd05f6011c5b7842b029a1da44fa89f9086e182438e40478092333419782fd162a2cbc213842109a2303c04e4023806a0e0c4e58105063610a4213804702d201a42b180b119c9006e1b980010706140c011400f8006003c1b980510042006c01a85170346067c13e8b4c801f14e4028837700ea006c00083830a06003c029851c80b73244210400f8a7a003c000405380a2006c1b984b50b3e008429e8003009200043c08053032e016c27b816f13f1016e572820e80a7333401a8b8a80a30dcc00083830306140c5138c3300470fe41fb85270a39006e29e800306e600043c083830812060c281851f0556272c2f08539096a256c3868695067e006c09f86ff0e321c740aa8b4b0af227b46068b570a621c8200dc95b0092041405282e5085218cc0cb85eb0c520d4c4f6852f0036090c120874680371d3c11f8760800700042558002802b0c5464f84850cde1c4415086fb0dfe1c7429c84da801f1e041c18695067e21cc37f86ef062226e449e82eb01ca0422001c00306e6000428189cb070614f429c81830a3a0354513800f0042067c2e58bf30b15000e1b984b50002060c386836300021c0c34a400186e6060c00a8001006a012400185390036008c24d8051027a014c0ed833305fa0bec03082f107661392029c503033a2df45a782cb077e332c2628ba9188101461b985390936060c02885fb00c2014c2ba83c918dd014e12985dd05be0c04178405186e614e424d805103be0ae40c1826b079a08ec02985dd0ba615d41fe80d280a7332c1cc405186e600d40248183197e06741298069017a18e41e683cf00a1008e00d8373002a000c29c800100aa12640488023027a014c0ed82450666209417b816680a704f429c842d027a14e40c28503033a2df45968b4f05960b541258ccb01b214f40a883210365008e29c801b01221264000802300b6099c02f886300c6019c65383d1075e014a031c53900360244071405f80b6097c133801b000201241b9803519d9016e0118373002a000c29c801b0122126400082b90092060c285851f00be076c0ef8ce500de0d3c1a9806700c617742e985750132032c3b3840300b604fa031c0630a5e15244f6406f809200d40c280a7015a) (ReplayFast.packedGroup 6 0x140048995000e02c401081f9000a01fc005801100c20262010c00700fe2c6c002807f00160184037400b80220104005838f004e00ec012802100450106043839d000e000410f403b800e0e0c043801100160e74013838f0002087c05185d700461a640108aed01ba0234354811b1401009e013800b007601044a3403b80760ea2020c08700220e740038001043e002c1c780050d322bb40468117008210944df404193c607dc4f7403b828e11d41954027807600441ce8027014500ee008800b000a01fc01a8bbb08f60ea40408117137d009e008800b028e021c03286df012d00460058063002200941c7802304520082012c1470181008e610800a80431a6c34c864515da1b6403e4011801601fc003802109623084031807f000a076c005869915da1e1408a81170236080c4df8a01002227ba010c00b000e01fc00281db193215445be817f11e61a6c34f86990cd21ab45768a090a0208a43c2802303e6045408b8a0105221a344df400b938e018c0108409000e0e7400280af00fe076c2a8854d071e005423680270092294c05983a10d3a1a8c5048a030b360fac02083c5092605b40b887fd049a0d741a9827109c6002a010c007073a0014057807f0aa21534010802515822b1c00a8370804b2fbc34c8a0115da0e7400280af00fe001c000854d03b6154400a8027009233341c1802507260c9408285e10076087405281a71a1e2e4431f8115148202745a24025800e01fc00280af03b601ec01a8b8b004a03e40d086d1137d009e013839d06b601ca010c9ff000e0014057807f0aa2153403c8005015e012452980b70041011e58d894680430014529800703b600d46668c9f1716011c012802115d60c74098824d0106079204ec6c71a29025e1ce80070002120c11c821f1049020634c8aed14b2278a032c14712de01940c5897c80ff34b40314079873a0014013835b18f601ce4248ab50b362aea031c005000e2fec4a3401181fe0042003c007140901760568004800f081c003405b80f607a2003c0ab000e02a402d400780b6001c4be8005015e018c4bb81dd00b9018e00280af00120e5449f405d840225aa02dc007000a01e44a380af00b60014024839d001202e404b8463092a1c4c0318b5f14a6037405983a10d42198404e807f00e6143402e407f800a002453289ad0cae28ec03f8080813b26ac55f8ba114c5018e1ce8495000a118c38980090172030c42f867b074a018a04bc005001202e402d8033189a025c5af807101ba0e8c34c80bd08da02e41d1869b0d4e081404e84fb13e902f64d58abf0da228e205cc38b071e26b2003c007015702bc002408997ce2d7c0ed803300ea3134038801300a2076c275865280a30dac0eb8069016e05b40b5815f049a10c422980ab0105001e4a3805101120014003806100f1001e4ff8005017208141ac80050012001a05cc00517ce2d7c0ed8033073a3134009835b0092294c0eb816d02d6057c0238b3f049a0c1c21840a9800a00cc0f380788113251c02883db012e02240028009041601fc003c995000e271a04bc005006631344f78089842e274a02dc3f3000901460028051081a251a028c00507e606d2023c181193218bc62540398086023c09d8b0f12ca34ac11b4005800a07ec01c403f837a097201cca0500722c6c05380048073274c0fa8004805f2ee40a0400593c6001448540238a02008a002c02f000a27fc1c28be713a62fe40fe402f805e251c1ce80011a6d00be002802f128e27fc6928079140e01441ce8363121e30c462e808b070600fc01c85e1008e016c1fd80ff0b0610aa023c38d14ca0e8c023855114d900e61ce83630d0e0e0c618890f00ee033402d83fb04ba00e41cf826904c20f442b6851304b2335202dc38d18561a6c3228b5514a100fe1c1804f00ee0fd41e4810304ba14140de8b8d15c61d0c2ed8445007e016c15380a903520de40ce803880a3009c1ce805106c60222045cd37128d014661b805104062a9a044c129121e30c41318261170501460828325090a05e2017c9470112265414c802f00a10226503808b073a0014044894706c6025c14c89af0aa226d42cd81ff134600544244097812e0e341ce81b5064a05dc248855c8117281c2a689470116025e10389b08117251c0ff84d7071a2fbc34c82770d3902264d582991589019636f83a8807f0fd41e48445056a176c210403b8b7219fc2ec82e0800b00144f140379a020d4a011c2290d85006e2dd80b8802f0a8c2dd80168017100400d852116c50016485803b000a002c04484690017240c68283e4800b001401d803700460e7401f840f137e27ec280838d0d82045400586b88047271c002899500460e3435d4037806e0194044ca0503fa2c6c4e9406581f6056a01bc46901f62d7c1f040059216281c2a08005007600dc266405181a229aa002c005140e0e740654005807600dc02880bd140e0224002401180ca16c404d801116fa0a7c1a3408993a611a44ca80fb138e13fc32582a50d3604540a5854500ca16c450480970536170c06384a90a2100164ca80890192135c1c789b909fe32b434d808b000a2f22044c08901932f644df4089807a0e3c4dc8a6709fe21dc11283a30d361a640a58bc915da08ac002833b0672022462b811d039606942078af080a30e74064805108d102f605e839d0193))) (q (q (ReplayFast.packedGroup 6 0xdba016c397078e130c1a2868b0d121ab43558439087e0d9408a8bdb0a5100a62ff813b00510056183806c800b0e1c03a80150a0e0abc28e8015006e00b400240378a0e0e1c2e9851d004200b658d854b0add005600a802d020e001201acc9705520c0404a402d8aa6002400a81070f3600b401980430002159c01c802e805b005460f854b0002002458d8015020e0f640f5854f066200dc4fa89e113f21e6c1c38075005a00ec12e802f001a2ffc20b8415096e11ac01a402f805e2c3a01dc3d903d627844fc833100760eac01a8311116100ee1ba8515039e162421040378012041c58d838700ea0c54156874509020fd4547854f0a9614546128421004627e419883d916da1e5c22781ce802b00544f7403583ea2932016cbe90c0a00a61838092802b002401080150a06240c5ca88e901f6003458780290282154c5dc4029802a002401088e9001a023c587865b17f6240c58d85050a0600a42a588e7077e0d4c222844f0aa62c844b2854f0a2a098459c85a7005a07044f6402d805a00d40e78a6c806b248c577807d123900b6016892308e20bd2016c813194a206a014c021001223a40068b0f002a2e5407d8c970aa60024474800d161e141428184d50cb62fec4818b1b06ea0e1c03a836f12ca0984289854f0a9614541a0842d05be096c01489c7005a069c510803515de031201ac1f5124900b64f689eb08ee22e41d585688053248c2508a1a802b00841c3807504ba00a412b8403005a154c00a89f28063013c01b401593c227d41da85730ada002458d854f0002152c44089f917f617f40f583d9097611840188035075600540df859f117100d622c8287096d00c60fa89da805b002448188e9001a0504134855300020dba014c38700ea0974000802d005227ca016c54b17f60e1c03a825d000200a458d855303d60f64016854f13f200c41988a57062211dc459403180121f4c0078406805b00241c3807504ba00b43e98489080d00b61c38075001209742a7849708823154047402980120e1c5fd8b9511d203ec0068407011e110422583ad0aa6152c1b08037001300244ca402384ba0a04228801f87fe16d412e401d803e026c35983b6802b0d341a7401186fa1082004c009140e0004008401399de073412e40118042151c0c64009801200840088c53121500260048072802300444e3839b016a004c0118b370c9e1944139865f052e00b400a8029173200744ff8c7501fa27bc02e89be803b02d402c815d13de00744df4029804602d401889d2802b008c0098029002a281410889fe802b008405a8055002211c400a4029804602d401881fb150d008e00489e28027251c0088029138d0026009890b00460024014c0b5073601e2009c013004232d40128553005215645674029808a2ada012c2070045004e02b805b004500260098553004600940088009002615645334009804601ec69780110012246c65a804514bd0096008839b0452081c68e82ba8047015c502894700422c741f0401581761f8c1d587e480270024008c013047a004402383df0027015c008ca05002600840088559163a0a4a008c08700260084008851f002a2c740f58239043e008c04089e28047249c1068920802b004c0088021028e01ec0118b1d1216156c0374013940a081c01280150022008400988fd007a155401d402580c6005627e8011002601c400a8207073625f447e896f12fe0fbc59b80910afd0056103807109fa34bc01080130736147c4be897f07de11742ad8985002a170c2f7859b0c3a1b9434887d516a21f6a008c01118a60082008ca05004a022469780130022018450083ef13c6017c4fd40119a5e00d401080130a3e00441aa80490376316c633804100d500460448025010e004c008807f07de020c028401192ee25fc008896e804b02246978021002632d42ac802515962adc56783ef0a020192012c0211a5e32d40148393043a0092014c021011200a427e8d2f196a004c04683ef013a2a9c5e98aaa813b11741f7809f0d4a1a3c4fd408d843627d2014c4fd010e34bc65a801312fa25dc2998028811301c4502407f84262a52038c147040e008a028ca9717a62a42012c9fb0a46280a009c147010e147c009802500f6008c028802109120e042a98b1b0a9e240c612854b00e2088c11c81f700fd0206577880e80ff27e41ec846f115101c602880210aa6278a028c05100420094009890b0b9a2c744e94051810200940288021163a278c0a3807b0046156c502806f93a6280c25681c700de2822028c013121500964a381f9011a251a009c07f004a2c74682803300ea02bc5f38071002602245af81db06b601240284025804a314c03f402580fe00cc626800517f6009c10b8024800314ec0004029872200a204cc1470875025e28d88cc811b008469c89e280ff02b403f408393f62c04501407f80fe0206010855913c501fe69789e30042280c65a804513f501f6237856880f308a415d4073814e278a037c59b09c20432032c39b066e0d9c63240638ab2008202bc553004100c6018803d0386015a02ec30d022e03840ac8a58807725bc4c0897d00762612020c9cd15c500ee11184fd0a49001600289f0804f001455e4025800a2752011c9ff138e307c4a34021800a27f2008c981014224fa005c00513cd002600289c8800f252c002c05d13c6) (ReplayFast.packedGroup 5 0x5e64984bd00c1005600a801f0bf6021c298844d00c1004e16c806c8013006c171400780160024003801183f201d2004c001070600842a7854b020e01ec0048023004e00bc02f80250022005a004c021020e01ec1c180130a96153c58d800500ea010c5778c1f00da00241eb8099115622c4187888e80130084083807b163600140008383009e01e4023803100fa00940318247011e095403f8064800f00a40118001070600ec003854f005e017c008801712fe25dc4be898300122612008c821005a01141d78010805300a401dc54b000d00a64bf80070a9e261403a8053070600fc2cd83ab0052250c189847d007500a60148053800225fc4bb8069130500f602680231176194c13e80528067020c03540278046017c03e803d0066009c5ff404180a2014a01aca110339009e508815f0081002e045800b163a0f92005c00b03f6009a00dc01b006901be028809080cb01bc15184f680c7098412f8070807b008c02e402f807a00fa014c00f091e0004017802880ab015405f405380aa0192021c05500c50106020890a806700cc48540238086242a004c4650011007e00f8052802f0df40114013802e004a034ca8b00e901060218068805f00bc02340298002004401880370949007e00f8028805f091c018402d87ea03d2004c02d00110096012802f001100c601280310011006e020801a802f005c004402980520022048c02506de002201ac035001100e601c8008811f010408140118022002200fc041003d004e0208012811b009467940538082014a044c0250f21021e020834081071b6c004408190ea002203fc041012d01f632d800880f71e6c00440798c42002203bc041055d013602680088097012c0044075804a278a039c04104b9002e012800a80e3009411b406f804a0cb2036c025066101ae012833280cf00941974065804a07b2021c0430011018e01281ea8057010401540618126002202fc08f00110176587800880b7048c0044059825a0022027c04f00110116004804500cd015e0048025173a194c1b740378012009401b4051801201340d88b0e80930094130826506650056020800906120054049402580ae009201fc009008230c448786210d82091c01f4025804a2812011c04109020fd401140478d820022022c13907a5010603b8008807b0d54485403b99060eb200bc01702660bfc049400f80120084007803d004230dc09c8793146a156c661812f0dc600ec11b403d808200f45ee40418ab6008201ec48b025e115c2fb803b18d6330a01dc0210a86003a01cc37510ea048c00c809301b60bfc2ef401180ee025c008402d8bde00b201bc2690096)) (q (ReplayFast.packedGroup 4 0x5840c480f0800b0084001860700160dfc00084b5096600540088005001a066402e805f0122018c0078049011205840408008801f181c2d0800e8023181c010800b06fe0054001800100a22dd4048802300820a0c0d34005800e0084005800109660dfc58e8607000a02444cf8075165a0044041827b011a019c019806105aa016c0c484c68023181c00a800f8006069a002c0210016000401b837f096212d40268181005600741bd851300e5000e0078607002e0984593800300920084005837f002a00440028b1d00ea07041d58a311285005e003800f0042002c1bf80770c0e00142f18013800200f4048400f8042152c00540059a5e001c010800b06fe01dc001860715d20214002800d00260f04155805d16f214fa001c021003e34bc3038021003e0094001808100b600640268061001632c400d40038016145c00380210c0e007c012800b004e017403e8029001e005c0008003142206740c48b4f09960eac3f9402985b6000428b8034804f181c010801f004a002c2e9800f002e00a401382db0a2e22ea014c02305ae0c8c45d899f09660102013c0070312181c013805905520b745c080ea804f008c025806102e6325c02a827f05b9009600384bf0ef20dfc03b8b31168600040ce88bb00dd007e58e8085020210d200dc00100e1) (q (ReplayFast.packedGroup 2 0xc0108607163a0014000800b06fe14742a580150a0e00e401e801300be01440ce8b2d0312002400740018022005c006805d00060084303800b06fe000400a80630066069a00bc0050042002c000854b00ae01440094011800a181c64d8d16801f000c01085570756058c3f94009800e017c001808102d2) (ReplayFast.packedGroup 0 0x42000c0008a088007153c00540018002085403a4001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17950 : (runProg 6 (evenMask 217) (s17950,get4 s17950 0) p17950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h34 h36 h38 h44 h72 h74 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6193 u10 10) u34 34) u74 74) u98 98)
  have u89 := (R (R (R (R Z6194 u10 10) u34 34) u74 74) u98 98)
  have u59 := (R (R (R (R Z6195 u10 10) u34 34) u74 74) u98 98)
  have u123 := (R (R (R (R Z6196 u10 10) u34 34) u74 74) u98 98)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s17950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4767 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 (R u21 Z1102 21) 22),(R (R (R (R Z7252 u10 10) u34 34) u74 74) u98 98),(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,(R u101 Z2317 101),(R Z3260 u123 123)⟩,⟨⟨(R Z295 u72 72),Z5039,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u91 Z1424 91),(R (R Z7522 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2463,Z3620⟩,⟨⟨Z711,(R (R Z6738 u34 34) u98 98),Z711,Z711⟩,(R u91 Z1591 91),(R u37 (R u21 Z2716 21) 37),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),(R (R Z6998 u34 34) u98 98),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1935 101),(R u57 Z2953 57),Z4506⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4814 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1152 21),(R (R Z7289 u10 10) u74 74),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2376,(R u120 Z3292 120)⟩,⟨⟨(R u91 Z541 91),Z5199,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z7673,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u121 Z2523 121),Z3696⟩,⟨⟨Z751,(R (R Z6796 u34 34) u98 98),Z751,Z751⟩,Z1643,(R Z2827 u56 56),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z933,Z7071,Z933,Z933⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z3100 u123 123),(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4857 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1203 22),(R (R Z7361 u34 34) u98 98),(R u22 Z1203 22),(R u22 Z1203 22)⟩,Z2412,Z3353⟩,⟨⟨(R Z616 u108 108),Z5400,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1513,(R (R Z7755 u34 34) u98 98),Z1513,Z1513⟩,Z2594,Z3830⟩,⟨⟨Z773,(R (R Z6901 u10 10) u74 74),Z773,Z773⟩,(R u101 (R u65 Z1704 65) 101),(R u120 Z2892 120),Z4226⟩,⟨⟨Z989,(R (R Z7182 u10 10) u74 74),Z989,Z989⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3158,Z4670⟩⟩,⟨⟨⟨Z176,(R (R Z4884 u8 8) u72 72),Z176,Z176⟩,⟨(R u91 Z1380 91),(R (R Z7445 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2438,Z3475⟩,⟨⟨Z674,Z5751,Z674,Z674⟩,(R Z1550 u86 86),(R (R Z2673 u36 36) u56 56),Z3881⟩,⟨⟨Z806,Z6934,Z806,Z806⟩,(R (R Z1868 u98 98) u108 108),(R u120 Z2911 120),Z4378⟩,⟨⟨Z1030,(R (R Z7227 u10 10) u74 74),Z1030,Z1030⟩,(R u44 Z2233 44),Z3204,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4781 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u22 Z1106 22),(R (R (R (R Z7256 u10 10) u34 34) u74 74) u98 98),(R u22 Z1106 22),(R u22 Z1106 22)⟩,Z2329,Z3265⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5113,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1428 91),(R (R Z7529 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2470,Z3647⟩,⟨⟨(R Z718 u74 74),(R (R Z6752 u10 10) u74 74),(R Z718 u74 74),(R Z718 u74 74)⟩,(R u91 Z1598 91),(R u101 Z2740 101),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R u22 Z896 22),Z7011,(R u22 Z896 22),(R u22 Z896 22)⟩,(R u37 Z1959 37),(R u121 Z2975 121),(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4827 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1164 21),Z7306,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2380,(R u120 Z3298 120)⟩,⟨⟨(R u91 Z550 91),Z5333,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7691 u34 34) u98 98),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2541,Z3750⟩,⟨⟨Z755,Z6823,Z755,Z755⟩,Z1649,Z2832,Z4096⟩,⟨⟨(R u27 Z941 27),(R (R Z7118 u34 34) u98 98),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R u57 Z3106 57),(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u120 Z1236 120),Z7394,(R u120 Z1236 120),(R u120 Z1236 120)⟩,Z2420,Z3380⟩,⟨⟨(R Z643 u5 5),Z5417,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u22 Z1520 22),(R (R Z7759 u34 34) u98 98),(R u22 Z1520 22),(R u22 Z1520 22)⟩,Z2632,Z3860⟩,⟨⟨Z778,(R (R Z6908 u10 10) u74 74),Z778,Z778⟩,(R Z1788 u36 36),(R u120 Z2896 120),Z4260⟩,⟨⟨Z1008,(R (R Z7194 u10 10) u74 74),Z1008,Z1008⟩,Z2207,Z3180,Z4688⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4889 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1390 91),(R (R Z7450 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2444,Z3519⟩,⟨⟨Z681,(R Z5776 u36 36),Z681,Z681⟩,(R u27 Z1554 27),(R u120 Z2684 120),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z813,Z6941,Z813,Z813⟩,(R u101 Z1890 101),(R u121 Z2931 121),Z4418⟩,⟨⟨Z1037,(R (R Z7232 u10 10) u74 74),Z1037,Z1037⟩,(R u44 Z2242 44),Z3208,(R (R Z4752 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1110 22),(R (R Z7269 u10 10) u74 74),(R u22 Z1110 22),(R u22 Z1110 22)⟩,Z2348,Z3271⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5141,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1447,(R (R Z7643 u34 34) u98 98),Z1447,Z1447⟩,Z2477,Z3663⟩,⟨⟨(R Z722 u74 74),(R (R Z6759 u10 10) u74 74),(R Z722 u74 74),(R Z722 u74 74)⟩,Z1622,(R (R Z2774 u38 38) u56 56),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z913,Z7030,Z913,Z913⟩,(R u37 Z1969 37),(R u121 Z2979 121),Z4536⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,Z7338,Z1193,Z1193⟩,Z2389,(R u120 Z3305 120)⟩,⟨⟨Z560,(R Z5363 u36 36),Z560,Z560⟩,⟨Z1504,(R (R Z7733 u34 34) u98 98),Z1504,Z1504⟩,Z2574,Z3780⟩,⟨⟨Z760,(R (R Z6842 u34 34) u98 98),Z760,Z760⟩,Z1656,(R u120 Z2841 120),Z4142⟩,⟨⟨(R u91 Z967 91),(R (R Z7134 u34 34) u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u121 Z2096 121),(R u121 Z3137 121),Z4624⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4869 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1344,Z7423,Z1344,Z1344⟩,(R Z2429 u103 103),Z3386⟩,⟨⟨Z660,Z5674,Z660,Z660⟩,⟨Z1532,(R (R Z7766 u34 34) u98 98),Z1532,Z1532⟩,(R Z2644 u123 123),Z3866⟩,⟨⟨Z784,(R (R Z6913 u10 10) u74 74),Z784,Z784⟩,(R Z1814 u103 103),(R u120 Z2900 120),Z4272⟩,⟨⟨Z1014,(R (R Z7204 u10 10) u74 74),Z1014,Z1014⟩,(R (R Z2219 u108 108) u123 123),Z3192,Z4708⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4903 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1396 27),Z7474,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u44 Z2448 44),Z3572⟩,⟨⟨Z691,Z5793,Z691,Z691⟩,(R u27 Z1565 27),Z2688,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z822,Z6976,Z822,Z822⟩,(R u101 Z1898 101),(R u121 Z2940 121),Z4444⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),(R (R Z7240 u10 10) u74 74),(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,(R u37 Z2285 37),(R Z3233 u59 59),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4794 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1114 22),(R (R Z7281 u10 10) u74 74),(R u22 Z1114 22),(R u22 Z1114 22)⟩,Z2366,Z3280⟩,⟨⟨(R u65 Z447 65),Z5175,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1470 u25 25),(R (R Z7649 u34 34) u98 98),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2485,Z3689⟩,⟨⟨Z728,Z6782,Z728,Z728⟩,Z1629,(R u120 Z2791 120),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z929,(R (R Z7051 u10 10) u74 74),Z929,Z929⟩,(R u37 Z1973 37),Z2998,Z4548⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4847 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1197 u85 85),(R (R Z7356 u34 34) u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2403,Z3309⟩,⟨⟨Z608,(R Z5376 u36 36),Z608,Z608⟩,⟨(R u22 Z1508 22),(R (R Z7739 u34 34) u98 98),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R Z2590 u98 98),Z3820⟩,⟨⟨Z768,Z6870,Z768,Z768⟩,(R u37 (R u1 Z1677 1) 37),(R u120 Z2887 120),Z4178⟩,⟨⟨(R u91 Z977 91),(R (R Z7173 u10 10) u74 74),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2109 121),(R u121 Z3144 121),Z4662⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4876 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1356 u74 74) u89 89),Z7438,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R Z2434 u103 103),Z3443⟩,⟨⟨Z669,Z5735,Z669,Z669⟩,⟨Z1542,Z7811,Z1542,Z1542⟩,Z2649,Z3875⟩,⟨⟨(R Z798 u8 8),Z6921,(R Z798 u8 8),(R Z798 u8 8)⟩,Z1863,(R u120 Z2904 120),Z4296⟩,⟨⟨Z1026,(R (R Z7210 u10 10) u74 74),Z1026,Z1026⟩,(R u44 Z2226 44),Z3199,Z4726⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5023,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1403 27),(R (R Z7502 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u44 Z2452 44),Z3613⟩,⟨⟨Z701,Z5851,Z701,Z701⟩,(R u91 Z1584 91),Z2693,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z6993 u34 34) u98 98),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u101 Z1903 101),(R u57 Z2947 57),Z4468⟩,⟨⟨(R u22 (R u21 Z1098 21) 22),(R (R Z7247 u10 10) u74 74),(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,(R u101 Z2310 101),Z3251,(R (R Z4761 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4775 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 (R u21 Z1103 21) 22),(R (R (R (R Z7253 u10 10) u34 34) u74 74) u98 98),(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,(R u101 Z2320 101),(R Z3262 u123 123)⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z5081,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u91 Z1425 91),(R (R Z7525 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2464,Z3642⟩,⟨⟨Z712,(R (R Z6748 u10 10) u74 74),Z712,Z712⟩,(R u91 Z1592 91),(R u101 Z2729 101),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨(R u65 Z866 65),(R (R Z6999 u34 34) u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1939 101),(R u57 Z2955 57),Z4508⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,Z7295,Z1158,Z1158⟩,Z2377,Z3293⟩,⟨⟨(R u91 Z544 91),Z5201,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z7674,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u121 Z2525 121),Z3727⟩,⟨⟨Z752,Z6800,Z752,Z752⟩,Z1644,(R Z2829 u56 56),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R Z934 u86 86),(R (R Z7085 u34 34) u98 98),(R Z934 u86 86),(R Z934 u86 86)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z3101 u108 108) u123 123),(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4858 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1212 22),Z7384,(R u22 Z1212 22),(R u22 Z1212 22)⟩,Z2414,Z3359⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5401,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u22 Z1515 22),(R (R Z7756 u34 34) u98 98),(R u22 Z1515 22),(R u22 Z1515 22)⟩,Z2600,Z3835⟩,⟨⟨Z774,(R (R Z6902 u10 10) u74 74),Z774,Z774⟩,Z1765,(R u120 Z2893 120),Z4246⟩,⟨⟨Z1001,(R (R Z7187 u10 10) u74 74),Z1001,Z1001⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3172,Z4672⟩⟩,⟨⟨⟨Z181,(R (R Z4886 u8 8) u72 72),Z181,Z181⟩,⟨(R u91 Z1381 91),(R (R Z7447 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u44 Z2440 44),Z3508⟩,⟨⟨Z675,Z5752,Z675,Z675⟩,(R Z1551 u86 86),(R u120 Z2674 120),Z3882⟩,⟨⟨Z807,Z6935,Z807,Z807⟩,(R (R Z1870 u98 98) u108 108),(R u57 Z2915 57),Z4404⟩,⟨⟨Z1031,(R (R (R (R Z7228 u10 10) u34 34) u74 74) u98 98),Z1031,Z1031⟩,(R u44 Z2235 44),Z3205,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4782 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u22 Z1107 22),(R (R Z7266 u10 10) u74 74),(R u22 Z1107 22),(R u22 Z1107 22)⟩,Z2341,Z3267⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5115,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1429 91),Z7554,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2471,Z3649⟩,⟨⟨(R Z719 u74 74),(R (R (R (R Z6754 u10 10) u34 34) u74 74) u98 98),(R Z719 u74 74),(R Z719 u74 74)⟩,Z1606,Z2753,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z898,Z7015,Z898,Z898⟩,(R u37 Z1960 37),(R u121 Z2976 121),Z4526⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4831 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1180,(R (R Z7310 u34 34) u98 98),Z1180,Z1180⟩,Z2381,(R u120 Z3299 120)⟩,⟨⟨(R u91 Z554 91),(R Z5353 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,(R (R Z7693 u34 34) u98 98),Z1500,Z1500⟩,Z2552,Z3754⟩,⟨⟨Z757,Z6833,Z757,Z757⟩,Z1651,(R u120 Z2834 120),Z4112⟩,⟨⟨(R u27 Z945 27),(R (R Z7131 u34 34) u98 98),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u120 Z2054 120),(R u57 Z3112 57),(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u120 Z1245 120),Z7399,(R u120 Z1245 120),(R u120 Z1245 120)⟩,Z2421,Z3382⟩,⟨⟨Z645,(R Z5544 u36 36),Z645,Z645⟩,⟨Z1527,(R (R Z7760 u34 34) u98 98),Z1527,Z1527⟩,Z2639,Z3861⟩,⟨⟨Z780,(R (R Z6909 u10 10) u74 74),Z780,Z780⟩,Z1799,(R u120 Z2897 120),Z4264⟩,⟨⟨Z1009,(R (R Z7196 u10 10) u74 74),Z1009,Z1009⟩,Z2211,Z3181,Z4692⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4891 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7451 u34 34) u98 98),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2445,Z3564⟩,⟨⟨Z685,(R Z5780 u36 36),Z685,Z685⟩,(R u27 Z1558 27),(R u120 Z2685 120),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z815,(R (R Z6949 u34 34) u98 98),Z815,Z815⟩,(R u101 Z1891 101),(R u121 Z2932 121),Z4428⟩,⟨⟨Z1038,(R (R Z7234 u10 10) u74 74),Z1038,Z1038⟩,(R u44 (R Z2248 u36 36) 44),Z3210,(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4790 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1111 22),(R (R Z7271 u10 10) u74 74),(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R Z2353 u38 38),Z3274⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5145,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u21 Z1455 21),(R (R Z7646 u34 34) u98 98),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R Z2482 u108 108),Z3665⟩,⟨⟨(R Z723 u74 74),(R (R Z6760 u10 10) u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1626,(R u120 Z2780 120),(R (R Z4023 u8 8) u72 72)⟩,⟨⟨Z918,(R (R Z7039 u10 10) u74 74),Z918,Z918⟩,(R u37 Z1970 37),(R u121 Z2980 121),Z4542⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4840 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1194,(R (R Z7343 u34 34) u98 98),Z1194,Z1194⟩,Z2392,Z3306⟩,⟨⟨Z565,Z5366,Z565,Z565⟩,⟨(R u22 Z1505 22),(R (R Z7736 u34 34) u98 98),(R u22 Z1505 22),(R u22 Z1505 22)⟩,Z2580,Z3786⟩,⟨⟨Z764,(R (R Z6843 u34 34) u98 98),Z764,Z764⟩,Z1657,Z2845,Z4146⟩,⟨⟨(R u91 Z970 91),(R (R Z7135 u34 34) u98 98),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u121 Z2100 121),(R u121 Z3138 121),Z4640⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4870 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1351,Z7429,Z1351,Z1351⟩,(R Z2430 u103 103),Z3388⟩,⟨⟨Z665,Z5677,Z665,Z665⟩,⟨Z1536,Z7782,Z1536,Z1536⟩,(R Z2645 u123 123),Z3868⟩,⟨⟨Z787,(R (R Z6916 u10 10) u74 74),Z787,Z787⟩,(R Z1817 u103 103),(R u120 Z2901 120),(R Z4276 u36 36)⟩,⟨⟨Z1016,(R (R (R (R Z7205 u10 10) u34 34) u74 74) u98 98),Z1016,Z1016⟩,(R (R Z2220 u108 108) u123 123),Z3193,Z4722⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4988,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1400 27),Z7478,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2449,Z3574⟩,⟨⟨(R Z694 u10 10),Z5799,(R Z694 u10 10),(R Z694 u10 10)⟩,(R u27 Z1566 27),(R u120 Z2690 120),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),(R (R Z6982 u34 34) u98 98),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u101 Z1899 101),(R u121 Z2942 121),Z4448⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z7242 u10 10) u74 74),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u37 Z2291 37),(R Z3234 u59 59),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4796 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1115 22),(R (R Z7282 u10 10) u74 74),(R u22 Z1115 22),(R u22 Z1115 22)⟩,Z2367,Z3283⟩,⟨⟨(R u65 Z450 65),Z5176,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1476,(R (R Z7650 u34 34) u98 98),Z1476,Z1476⟩,(R Z2487 u108 108),Z3690⟩,⟨⟨Z733,(R (R Z6783 u34 34) u98 98),Z733,Z733⟩,Z1635,(R u120 Z2793 120),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R Z930 u86 86),Z7056,(R Z930 u86 86),(R Z930 u86 86)⟩,(R u37 Z1974 37),(R u44 Z3069 44),Z4550⟩⟩,⟨⟨⟨Z88,(R (R (R Z4849 u8 8) u36 36) u72 72),Z88,Z88⟩,⟨(R Z1198 u85 85),(R (R Z7357 u34 34) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2404,(R u120 Z3310 120)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z5377 u36 36),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u22 Z1509 22),(R (R Z7740 u34 34) u98 98),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R Z2591 u98 98),Z3821⟩,⟨⟨Z770,Z6877,Z770,Z770⟩,(R u37 (R u1 Z1678 1) 37),(R u120 Z2888 120),Z4182⟩,⟨⟨(R u91 Z979 91),(R (R Z7176 u10 10) u74 74),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2112,(R u121 Z3149 121),Z4664⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4880 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7439,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2435,Z3446⟩,⟨⟨Z670,Z5736,Z670,Z670⟩,⟨Z1545,Z7833,Z1545,Z1545⟩,Z2651,Z3876⟩,⟨⟨(R Z799 u8 8),(R (R Z6922 u34 34) u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,(R (R Z1865 u98 98) u108 108),(R u120 Z2905 120),Z4304⟩,⟨⟨Z1027,(R (R Z7211 u10 10) u74 74),Z1027,Z1027⟩,(R u44 Z2227 44),Z3201,Z4727⟩⟩,⟨⟨⟨Z247,Z5026,Z247,Z247⟩,⟨(R u91 Z1421 91),Z7506,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u44 Z2453 44),Z3614⟩,⟨⟨Z705,Z5852,Z705,Z705⟩,(R u91 Z1585 91),Z2697,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R Z6995 u34 34) u98 98),(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R u101 Z1904 101) u103 103),(R u57 Z2948 57),Z4472⟩,⟨⟨(R u22 (R u21 Z1099 21) 22),(R (R (R (R Z7248 u10 10) u34 34) u74 74) u98 98),(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,(R u101 Z2311 101),Z3257,(R (R Z4762 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4776 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 (R u21 Z1104 21) 22),(R (R (R (R Z7254 u10 10) u34 34) u74 74) u98 98),(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,(R u101 Z2322 101),(R Z3263 u123 123)⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z5108,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u91 Z1426 91),(R (R Z7526 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2465,Z3644⟩,⟨⟨Z713,(R (R Z6749 u10 10) u74 74),Z713,Z713⟩,(R u91 Z1596 91),(R u101 Z2732 101),(R (R (R Z4011 u8 8) u36 36) u72 72)⟩,⟨⟨Z883,(R (R Z7000 u34 34) u98 98),Z883,Z883⟩,(R u101 Z1940 101),(R u121 Z2973 121),Z4510⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4819 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1160 21),Z7296,(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2378,Z3294⟩,⟨⟨(R u91 Z546 91),Z5282,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1496 u89 89),Z7675,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u121 Z2529 121),Z3742⟩,⟨⟨Z753,Z6805,Z753,Z753⟩,Z1646,(R Z2830 u56 56),Z4088⟩,⟨⟨(R Z935 u86 86),(R (R Z7108 u34 34) u98 98),(R Z935 u86 86),(R Z935 u86 86)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z3102 u108 108) u123 123),(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,Z7387,Z1232,Z1232⟩,Z2415,Z3373⟩,⟨⟨Z621,Z5402,Z621,Z621⟩,⟨(R u22 Z1517 22),(R (R Z7757 u34 34) u98 98),(R u22 Z1517 22),(R u22 Z1517 22)⟩,(R Z2616 u59 59),Z3854⟩,⟨⟨Z776,(R (R Z6906 u10 10) u74 74),Z776,Z776⟩,(R Z1786 u36 36),(R u120 Z2894 120),Z4250⟩,⟨⟨Z1002,(R (R Z7191 u10 10) u74 74),Z1002,Z1002⟩,Z2170,Z3175,Z4676⟩⟩,⟨⟨⟨Z182,(R (R Z4887 u8 8) u72 72),Z182,Z182⟩,⟨(R u91 Z1387 91),(R (R Z7448 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 Z2441 44),Z3512⟩,⟨⟨Z679,(R Z5768 u36 36),Z679,Z679⟩,(R Z1552 u86 86),(R u120 Z2679 120),Z3888⟩,⟨⟨Z809,(R (R Z6936 u34 34) u98 98),Z809,Z809⟩,(R u37 Z1885 37),(R u57 Z2923 57),Z4412⟩,⟨⟨Z1032,(R (R Z7229 u10 10) u74 74),Z1032,Z1032⟩,(R u44 Z2236 44),Z3206,(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4783 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1108 22),(R (R Z7267 u10 10) u74 74),(R u22 Z1108 22),(R u22 Z1108 22)⟩,Z2342,Z3268⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5125,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1430 91),(R (R Z7633 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2475,Z3651⟩,⟨⟨(R Z720 u74 74),(R (R Z6756 u10 10) u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1620,(R u22 Z2762 22),(R (R Z4018 u8 8) u72 72)⟩,⟨⟨(R u22 Z901 22),Z7024,(R u22 Z901 22),(R u22 Z901 22)⟩,(R u37 Z1961 37),(R u121 Z2977 121),Z4528⟩⟩,⟨⟨⟨Z35,(R (R Z4836 u8 8) u72 72),Z35,Z35⟩,⟨Z1182,Z7332,Z1182,Z1182⟩,Z2382,(R u120 Z3301 120)⟩,⟨⟨(R u91 Z557 91),Z5354,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,(R (R Z7694 u34 34) u98 98),Z1501,Z1501⟩,Z2554,Z3756⟩,⟨⟨Z758,Z6835,Z758,Z758⟩,Z1653,(R u120 Z2837 120),Z4114⟩,⟨⟨(R u27 Z954 27),(R (R Z7132 u34 34) u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z2059 u72 72) u103 103),(R u121 Z3132 121),Z4592⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1248 u72 72) u86 86),Z7400,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,Z2424,Z3384⟩,⟨⟨Z647,Z5596,Z647,Z647⟩,⟨Z1529,(R (R Z7761 u34 34) u98 98),Z1529,Z1529⟩,(R Z2641 u123 123),Z3862⟩,⟨⟨Z781,(R (R Z6911 u10 10) u74 74),Z781,Z781⟩,(R Z1812 u103 103),(R u120 Z2898 120),Z4268⟩,⟨⟨Z1011,(R (R Z7199 u10 10) u74 74),Z1011,Z1011⟩,Z2214,Z3182,Z4700⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4901 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1394,(R (R Z7452 u34 34) u98 98),Z1394,Z1394⟩,(R u44 Z2446 44),Z3568⟩,⟨⟨Z686,Z5789,Z686,Z686⟩,(R u27 Z1559 27),(R u120 Z2686 120),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z816,Z6953,Z816,Z816⟩,(R u101 Z1892 101),(R u121 Z2933 121),(R Z4432 u36 36)⟩,⟨⟨Z1040,(R (R Z7237 u10 10) u74 74),Z1040,Z1040⟩,Z2276,Z3211,(R (R Z4755 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4792 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1112 22),(R (R Z7278 u10 10) u74 74),(R u22 Z1112 22),(R u22 Z1112 22)⟩,Z2359,Z3276⟩,⟨⟨(R Z352 u103 103),Z5147,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u21 Z1461 21),(R (R Z7647 u34 34) u98 98),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R Z2483 u108 108),Z3668⟩,⟨⟨Z724,(R (R Z6761 u10 10) u74 74),Z724,Z724⟩,Z1627,(R u120 Z2781 120),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z923,(R (R (R (R Z7043 u10 10) u34 34) u74 74) u98 98),Z923,Z923⟩,(R u37 Z1971 37),(R u121 Z2981 121),Z4544⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4842 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1195 u85 85),Z7347,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2394,(R u120 Z3307 120)⟩,⟨⟨(R u44 Z583 44),Z5370,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1506,(R (R Z7737 u34 34) u98 98),Z1506,Z1506⟩,Z2585,Z3794⟩,⟨⟨Z765,(R (R Z6845 u34 34) u98 98),Z765,Z765⟩,Z1658,(R Z2858 u103 103),Z4154⟩,⟨⟨(R u91 Z971 91),(R (R Z7136 u34 34) u98 98),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u121 Z2102 121),(R u121 Z3142 121),Z4652⟩⟩,⟨⟨⟨Z141,(R (R Z4873 u8 8) u72 72),Z141,Z141⟩,⟨(R (R Z1354 u74 74) u89 89),Z7432,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R Z2432 u103 103),Z3390⟩,⟨⟨Z666,(R Z5710 u36 36),Z666,Z666⟩,⟨Z1538,Z7803,Z1538,Z1538⟩,(R Z2646 u123 123),Z3873⟩,⟨⟨Z789,Z6917,Z789,Z789⟩,Z1851,(R u120 Z2902 120),Z4286⟩,⟨⟨Z1018,(R (R Z7207 u10 10) u74 74),Z1018,Z1018⟩,(R (R Z2221 u108 108) u123 123),Z3194,Z4723⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5021,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1401 27),Z7482,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2450,Z3589⟩,⟨⟨Z699,Z5820,Z699,Z699⟩,(R u27 Z1570 27),(R u120 Z2691 120),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),Z6986,(R Z825 u72 72),(R Z825 u72 72)⟩,(R u101 Z1901 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4460⟩,⟨⟨(R u22 (R u21 Z1096 21) 22),(R (R Z7243 u10 10) u74 74),(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,(R u101 Z2304 101),Z3245,(R (R Z4759 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4797 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,(R (R Z7284 u10 10) u74 74),Z1148,Z1148⟩,Z2371,(R Z3285 u56 56)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5177,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1477,Z7661,Z1477,Z1477⟩,(R u57 Z2490 57),Z3691⟩,⟨⟨Z735,Z6792,Z735,Z735⟩,Z1640,(R Z2804 u86 86),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R Z931 u86 86),(R (R Z7058 u34 34) u98 98),(R Z931 u86 86),(R Z931 u86 86)⟩,Z2011,(R Z3074 u59 59),Z4552⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4852 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,(R (R Z7359 u34 34) u98 98),Z1201,Z1201⟩,Z2406,Z3339⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5379 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1510,(R (R Z7745 u34 34) u98 98),Z1510,Z1510⟩,(R Z2592 u98 98),Z3823⟩,⟨⟨Z771,Z6886,Z771,Z771⟩,(R u101 (R u65 Z1698 65) 101),(R u120 Z2889 120),Z4206⟩,⟨⟨(R u91 Z980 91),(R (R Z7177 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R Z2164 u98 98) u108 108),(R u121 Z3150 121),Z4666⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4882 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7440,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u44 Z2436 44),Z3451⟩,⟨⟨Z671,Z5737,Z671,Z671⟩,⟨(R Z1547 u86 86),Z7835,(R Z1547 u86 86),(R Z1547 u86 86)⟩,Z2656,Z3879⟩,⟨⟨(R Z803 u8 8),Z6926,(R Z803 u8 8),(R Z803 u8 8)⟩,(R (R Z1866 u98 98) u108 108),(R u120 Z2906 120),Z4308⟩,⟨⟨Z1028,(R (R Z7212 u10 10) u74 74),Z1028,Z1028⟩,(R u44 Z2229 44),Z3202,Z4728⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5029,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1422 91),(R (R Z7512 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u44 Z2454 44),Z3615⟩,⟨⟨Z706,(R (R Z6721 u34 34) u98 98),Z706,Z706⟩,(R u91 Z1586 91),(R u37 Z2703 37),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),(R (R Z6996 u34 34) u98 98),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u101 Z1933 101),(R u57 Z2951 57),Z4488⟩,⟨⟨(R u22 (R u21 Z1100 21) 22),(R (R (R (R Z7249 u10 10) u34 34) u74 74) u98 98),(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,(R u101 Z2313 101),(R Z3258 u123 123),(R (R Z4765 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4777 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 (R u21 Z1105 21) 22),(R (R (R (R Z7255 u10 10) u34 34) u74 74) u98 98),(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,Z2325,Z3264⟩,⟨⟨Z300,Z5112,Z300,Z300⟩,⟨(R u91 Z1427 91),(R (R Z7528 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2469,Z3645⟩,⟨⟨Z717,(R (R Z6750 u10 10) u74 74),Z717,Z717⟩,(R u91 Z1597 91),(R u101 Z2734 101),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R u22 Z894 22),Z7010,(R u22 Z894 22),(R u22 Z894 22)⟩,(R u101 Z1941 101),(R u121 Z2974 121),Z4512⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4826 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1162 21),Z7301,(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2379,(R u120 Z3295 120)⟩,⟨⟨(R u91 Z548 91),Z5292,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7688 u34 34) u98 98),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2537,Z3743⟩,⟨⟨Z754,(R (R Z6819 u34 34) u98 98),Z754,Z754⟩,Z1648,(R Z2831 u56 56),Z4092⟩,⟨⟨Z936,Z7113,Z936,Z936⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z3103 u108 108) u123 123),(R Z4580 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u120 Z1234 120),Z7391,(R u120 Z1234 120),(R u120 Z1234 120)⟩,Z2418,Z3376⟩,⟨⟨(R Z640 u5 5),Z5415,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u22 Z1518 22),(R (R Z7758 u34 34) u98 98),(R u22 Z1518 22),(R u22 Z1518 22)⟩,Z2630,Z3859⟩,⟨⟨Z777,(R (R (R (R Z6907 u10 10) u34 34) u74 74) u98 98),Z777,Z777⟩,(R Z1787 u36 36),(R u120 Z2895 120),Z4258⟩,⟨⟨Z1005,(R (R (R (R Z7192 u10 10) u34 34) u74 74) u98 98),Z1005,Z1005⟩,(R u44 Z2175 44),Z3178,Z4684⟩⟩,⟨⟨⟨Z187,(R (R Z4888 u8 8) u72 72),Z187,Z187⟩,⟨(R u91 Z1388 91),(R (R Z7449 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2443,Z3515⟩,⟨⟨Z680,(R Z5774 u36 36),Z680,Z680⟩,Z1553,Z2683,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z810,Z6940,Z810,Z810⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4416⟩,⟨⟨Z1034,(R (R Z7230 u10 10) u74 74),Z1034,Z1034⟩,(R u44 Z2239 44),Z3207,(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4785 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1109 22),(R (R Z7268 u10 10) u74 74),(R u22 Z1109 22),(R u22 Z1109 22)⟩,Z2345,Z3270⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5136,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1446,Z7637,Z1446,Z1446⟩,Z2476,Z3661⟩,⟨⟨Z721,(R (R Z6758 u10 10) u74 74),Z721,Z721⟩,Z1621,(R u22 Z2771 22),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z911,Z7026,Z911,Z911⟩,(R u37 Z1962 37),(R u121 Z2978 121),Z4532⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4838 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,Z7337,Z1184,Z1184⟩,Z2388,Z3302⟩,⟨⟨(R u91 Z558 91),Z5356,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u22 Z1502 22),(R (R Z7695 u34 34) u98 98),(R u22 Z1502 22),(R u22 Z1502 22)⟩,Z2563,Z3776⟩,⟨⟨Z759,(R (R Z6839 u34 34) u98 98),Z759,Z759⟩,Z1654,(R u120 Z2839 120),Z4126⟩,⟨⟨(R u91 Z964 91),(R (R Z7133 u34 34) u98 98),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u121 Z2093 121),(R u121 Z3136 121),Z4596⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4868 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1329 u25 25),(R (R Z7401 u34 34) u98 98),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2427,Z3385⟩,⟨⟨Z654,(R Z5610 u36 36),Z654,Z654⟩,⟨Z1530,(R (R Z7763 u34 34) u98 98),Z1530,Z1530⟩,(R Z2642 u123 123),Z3864⟩,⟨⟨Z783,(R (R Z6912 u10 10) u74 74),Z783,Z783⟩,(R Z1813 u103 103),(R u120 Z2899 120),Z4270⟩,⟨⟨Z1013,(R (R Z7203 u10 10) u74 74),Z1013,Z1013⟩,(R (R Z2217 u108 108) u123 123),Z3184,Z4704⟩⟩,⟨⟨⟨Z191,(R (R Z4902 u8 8) u72 72),Z191,Z191⟩,⟨(R u27 Z1395 27),Z7467,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u44 Z2447 44),Z3570⟩,⟨⟨Z687,Z5790,Z687,Z687⟩,(R u27 Z1560 27),Z2687,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z819,(R (R Z6972 u34 34) u98 98),Z819,Z819⟩,(R u101 Z1893 101),(R u121 Z2939 121),Z4442⟩,⟨⟨Z1041,(R (R (R (R Z7238 u10 10) u34 34) u74 74) u98 98),Z1041,Z1041⟩,(R u37 Z2278 37),Z3219,(R (R Z4756 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4793 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1113 22),(R (R Z7280 u10 10) u74 74),(R u22 Z1113 22),(R u22 Z1113 22)⟩,Z2365,Z3277⟩,⟨⟨(R u65 Z443 65),Z5172,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1467 21),(R (R Z7648 u34 34) u98 98),(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R Z2484 u108 108),Z3670⟩,⟨⟨Z726,Z6778,Z726,Z726⟩,Z1628,(R u120 Z2790 120),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z924,(R (R Z7050 u10 10) u74 74),Z924,Z924⟩,(R u37 Z1972 37),(R u121 Z2982 121),Z4546⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4846 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1196 u85 85),(R (R Z7353 u34 34) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2401,(R u120 Z3308 120)⟩,⟨⟨Z596,Z5372,Z596,Z596⟩,⟨Z1507,(R (R Z7738 u34 34) u98 98),Z1507,Z1507⟩,(R Z2588 u98 98),Z3811⟩,⟨⟨Z766,(R (R Z6846 u34 34) u98 98),Z766,Z766⟩,(R u37 (R u1 Z1672 1) 37),(R u120 Z2886 120),Z4162⟩,⟨⟨(R u91 Z973 91),Z7158,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u121 Z2106 121),(R u121 Z3143 121),Z4656⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4874 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1355 u89 89),(R (R Z7434 u34 34) u98 98),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R Z2433 u103 103),Z3441⟩,⟨⟨Z668,Z5732,Z668,Z668⟩,⟨Z1539,Z7807,Z1539,Z1539⟩,Z2647,Z3874⟩,⟨⟨Z796,Z6920,Z796,Z796⟩,Z1854,(R u120 Z2903 120),Z4288⟩,⟨⟨Z1021,(R (R Z7209 u10 10) u74 74),Z1021,Z1021⟩,(R u44 Z2224 44),Z3198,Z4724⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5022,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1402 27),Z7485,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2451,Z3596⟩,⟨⟨Z700,Z5850,Z700,Z700⟩,(R u91 Z1580 91),(R u120 Z2692 120),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z826,(R (R Z6992 u34 34) u98 98),Z826,Z826⟩,(R u101 Z1902 101),Z2946,Z4464⟩,⟨⟨(R u22 (R u21 Z1097 21) 22),(R (R Z7245 u10 10) u74 74),(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,(R u101 Z2307 101),Z3247,(R (R Z4760 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4798 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1151 21),(R (R Z7286 u10 10) u74 74),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2374,Z3291⟩,⟨⟨(R u27 Z518 27),Z5191,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1483,Z7662,Z1483,Z1483⟩,(R u121 Z2516 121),Z3694⟩,⟨⟨Z739,Z6795,Z739,Z739⟩,Z1642,Z2806,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R Z932 u86 86),Z7070,(R Z932 u86 86),(R Z932 u86 86)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z3099 u108 108) u123 123),(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4856 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1202 22),(R (R Z7360 u34 34) u98 98),(R u22 Z1202 22),(R u22 Z1202 22)⟩,Z2407,Z3351⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5397,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u22 Z1511 22),(R (R Z7754 u34 34) u98 98),(R u22 Z1511 22),(R u22 Z1511 22)⟩,(R Z2593 u98 98),Z3824⟩,⟨⟨Z772,(R (R Z6891 u34 34) u98 98),Z772,Z772⟩,(R u101 (R u65 Z1703 65) 101),(R u120 Z2890 120),Z4210⟩,⟨⟨(R u91 Z982 91),(R (R (R (R Z7178 u10 10) u34 34) u74 74) u98 98),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3155,Z4668⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4883 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1379 91),(R (R Z7444 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2437,Z3472⟩,⟨⟨Z673,Z5750,Z673,Z673⟩,⟨(R Z1548 u86 86),Z7836,(R Z1548 u86 86),(R Z1548 u86 86)⟩,Z2662,Z3880⟩,⟨⟨Z804,Z6931,Z804,Z804⟩,(R Z1867 u98 98),(R u120 Z2910 120),Z4312⟩,⟨⟨Z1029,(R (R Z7213 u10 10) u74 74),Z1029,Z1029⟩,(R u44 Z2230 44),Z3203,Z4730⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),Z5033,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u91 Z1423 91),Z7516,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2455,Z3619⟩,⟨⟨Z707,(R (R Z6731 u10 10) u74 74),Z707,Z707⟩,(R u91 Z1590 91),(R u37 (R u21 Z2710 21) 37),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z830,(R (R Z6997 u34 34) u98 98),Z830,Z830⟩,(R u101 Z1934 101),(R u57 Z2952 57),Z4504⟩,⟨⟨(R u22 (R u21 Z1101 21) 22),(R (R (R (R Z7251 u10 10) u34 34) u74 74) u98 98),(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,(R u101 Z2316 101),(R Z3259 u123 123),(R (R Z4766 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17950 ok17950)
