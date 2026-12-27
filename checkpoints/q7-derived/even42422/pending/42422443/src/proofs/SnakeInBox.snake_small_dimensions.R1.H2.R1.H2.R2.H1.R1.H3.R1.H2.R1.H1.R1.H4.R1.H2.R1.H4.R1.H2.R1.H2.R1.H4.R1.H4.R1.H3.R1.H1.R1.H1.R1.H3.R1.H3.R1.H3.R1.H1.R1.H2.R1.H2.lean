import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s14272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153052355081388046) (lf 57349) (lf 57349)) (lf 1459212463387459588) (lf 2007157) (lf 1116999921649516590)) (node (node (lf 2080579607) (lf 14898937936) (lf 2080579607) (lf 2080579607)) (lf 14295916691) (lf 115457138711704186634747966) (lf 1134993977180651550)) (node (lf 15906250925) (lf 70925010329681) (lf 3162395) (lf 1466448)) (node (lf 8120705081) (lf 132506789159081) (lf 3309933) (lf 96760244731916))) (node (node (node (lf 4630585349) (lf 13153894432) (lf 4630585349) (lf 4630585349)) (lf 8486466154191170060422) (lf 16443416757) (lf 1035935129564659776)) (node (node (lf 85232590957989897410068490) (lf 1062957271447273532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 122609976631495) (lf 70926889590881) (lf 16107765904)) (node (lf 1369121227842879528) (lf 59930162520133) (lf 3309873) (lf 74768535633928)) (node (lf 68723839311925) (lf 1941613) (lf 3383707) (lf 891809487940616204))) (node (node (node (lf 1188972292462395396) (lf 1153051255569743904) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1925325) (lf 9445854497302812360888) (lf 131955624009812)) (node (node (lf 1297089473536073758) (lf 1153051255569743952) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 1794139) (lf 141304224686273) (lf 1117015866312949856)) (node (lf 8855301943827497320616) (lf 1099008066820260036) (lf 3522881) (lf 96766150443016)) (node (lf 17114341567) (lf 13503516619794991923246) (lf 125357412974692) (lf 140746078945292))) (node (node (node (lf 1206988890263601156) (lf 15838576700) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 7449731143) (lf 17114816731) (lf 1117019164512288870)) (node (lf 10920940896786378440712) (lf 69825498701911) (lf 3178761) (lf 417806)) (node (lf 1515687) (lf 66527500755045) (lf 3293521) (lf 1152996279988125704)) (node (lf 96718788228421268019740704) (lf 132507192074417) (lf 131954482855966) (lf 15838576654)))) (node (node (node (node (lf 548883) (lf 13288128538) (lf 548883) (lf 548883)) (lf 7822338331541218279556) (lf 8389566549) (lf 1026927929504596020)) (node (node (lf 14429659287) (lf 17180917840) (lf 14429659287) (lf 14429659287)) (lf 7852433477) (lf 141304358887647) (lf 864786795630952494)) (node (lf 61026184060943) (lf 6510223393) (lf 3277089) (lf 1071986465699643500)) (node (lf 16711622837) (lf 9150666052579047833768) (lf 3309935) (lf 140746078552076))) (node (node (node (lf 1613957) (lf 15570108448) (lf 1613957) (lf 1613957)) (lf 128106595147913) (lf 974935) (lf 1144021520621748288)) (node (node (lf 18144022421519) (lf 1062957271447371844) (lf 18144022421519) (lf 18144022421519)) (lf 1108003719927611542) (lf 14167680481138641207360) (lf 131956831551590)) (node (lf 106114751783081) (lf 13134604255219359170628) (lf 3359031) (lf 1071931485486956552)) (node (lf 4362592315) (lf 1639370194860933164) (lf 3277185) (lf 107756703416332))) (node (node (node (lf 92919001391241) (lf 108863462883376) (lf 92919001391241) (lf 92919001391241)) (lf 1794243) (lf 2056315) (lf 131955758227542)) (node (lf 3154452519) (lf 2056411) (lf 141303956119745) (lf 74774776741896)) (node (lf 417827) (lf 61029808365639) (lf 3227973) (lf 9127460872)) (node (lf 17114325167) (lf 140203907735727) (lf 138551552508028) (lf 262158))) (node (node (node (lf 9961593105864873598986) (lf 13153992772) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 14966972615) (lf 70926889607277) (lf 139654084452478)) (node (lf 1044931881915957384) (lf 105785658228184424664121374) (lf 3178765) (lf 417824)) (node (lf 1466535) (lf 136904835916005) (lf 3244383) (lf 9445804897225986129928)) (node (lf 140750441922736) (lf 141303419347121) (lf 1008913530189774888) (lf 891809487940616206)))) (node (node (node (node (lf 1204357) (lf 15838576666) (lf 1204357) (lf 1204357)) (lf 1630279) (lf 16980582645) (lf 109964250529850)) (node (node (lf 1253401) (lf 129757942218856) (lf 1253401) (lf 1253401)) (lf 16443416773) (lf 9445881518900173848766) (lf 1008908580776837178)) (node (lf 11142328850567662002214) (lf 17181712606) (lf 3424553) (lf 9126903816)) (node (lf 12416524441) (lf 16040960235) (lf 3473779) (lf 13288128524))) (node (node (node (lf 2617368583) (lf 999906875724562464) (lf 2617368583) (lf 2617368583)) (lf 1044945627757707400) (lf 2023639) (lf 125357748936804)) (node (node (lf 14899470486) (lf 999907975236288582) (lf 14899470486) (lf 14899470486)) (lf 5839167513) (lf 141304358969585) (lf 1144052853481914492)) (node (lf 132504104607919) (lf 134706081112293) (lf 3391803) (lf 999873890375385096)) (node (lf 4228341807) (lf 9298240007368016167116) (lf 107213927612460) (lf 1153029265336860684))) (node (node (node (lf 6198790635083801870468) (lf 129754184122416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906480325) (lf 8389615675) (lf 1035951072684589152)) (node (lf 15503532199) (lf 15101239501) (lf 9482770506746634698944) (lf 12012601356)) (node (lf 1466531) (lf 128108608413863) (lf 3227975) (lf 130851011411976)) (node (lf 35738222010401) (lf 8855513644349823500462) (lf 109964250251288) (lf 130849265942542))) (node (node (node (lf 1441937) (lf 130855037943876) (lf 1441937) (lf 1441937)) (lf 184724396580942) (lf 17249050875) (lf 711652313672171544)) (node (lf 128655344124076) (lf 140202699579551) (lf 3293453) (lf 107764152565792)) (node (lf 2023615) (lf 132506789404841) (lf 3391845) (lf 108856348885004)) (node (lf 581699) (lf 1153054011731804336) (lf 1135014319756378152) (lf 1071953475719790606)))) (node (node (node (node (lf 1597587) (lf 129749620490266) (lf 1597587) (lf 1597587)) (lf 127008023060679) (lf 16980549861) (lf 109964250579008)) (node (node (lf 10268893321) (lf 891809488611885104) (lf 10268893321) (lf 10268893321)) (lf 6376054867) (lf 70927023841345) (lf 1116998270368809024)) (node (lf 1450033) (lf 15504023779) (lf 3408175) (lf 1044909887320064008)) (node (lf 137451705688242) (lf 16846282987) (lf 3187075) (lf 15838576652))) (node (node (node (lf 13355901063) (lf 1153030364848504864) (lf 13355901063) (lf 13355901063)) (lf 876623) (lf 113643749955258445950943288) (lf 138551888470140)) (node (node (lf 53330676293663) (lf 1062971565098647632) (lf 53330676293663) (lf 53330676293663)) (lf 8120967253) (lf 141304224751857) (lf 900818892795314216)) (node (lf 106114751733905) (lf 9003074085041039229124) (lf 3309885) (lf 74770817482760)) (node (lf 8523341855) (lf 1957999) (lf 13423370384) (lf 1153030364848504844))) (node (node (node (lf 106507) (lf 13288128572) (lf 106507) (lf 106507)) (lf 6376005711) (lf 17114833147) (lf 1144037463741677664)) (node (lf 57727649128457) (lf 1843405) (lf 3318163) (lf 974860)) (node (lf 134152768102578) (lf 9076870068535266394278) (lf 3178833) (lf 9445615746041636225032)) (node (lf 70922862534705) (lf 132507192107241) (lf 131954482806808) (lf 13288128526))) (node (node (node (lf 1482905) (lf 127556637229126) (lf 1482905) (lf 1482905)) (lf 22549364817) (lf 17249050861) (lf 954849992085504030)) (node (lf 33538393350157) (lf 9371950412022486253726) (lf 3244303) (lf 140754065293344)) (node (lf 3825639465) (lf 132506789388489) (lf 3539303) (lf 213004)) (node (lf 1630403) (lf 2007267) (lf 878307492130979886) (lf 1071965570347876366))))) (node (node (node (node (node (lf 155653) (lf 262170) (lf 155653) (lf 155653)) (lf 1459221259480481796) (lf 8389599349) (lf 1135014320159031342)) (node (node (lf 5838675991) (lf 15570108496) (lf 5838675991) (lf 5838675991)) (lf 14430134419) (lf 115457138711704186634616894) (lf 1144001176435408926)) (node (lf 15839133869) (lf 53332689952801) (lf 3195163) (lf 974928)) (node (lf 3825541145) (lf 136904835670185) (lf 3342701) (lf 107756703186956))) (node (node (node (lf 4630618117) (lf 13288128544) (lf 4630618117) (lf 4630618117)) (lf 8486466157489704943750) (lf 991351) (lf 131954483134528)) (node (node (lf 1302559) (lf 891820483728162884) (lf 1302559) (lf 1302559)) (lf 122609976533143) (lf 70926889590849) (lf 139651399680126)) (node (lf 1369129474381430828) (lf 59930430971973) (lf 3375413) (lf 74768938287112)) (node (lf 68723839311917) (lf 68726792478821) (lf 3408255) (lf 999895880608120844))) (node (node (node (lf 1188972293469052934) (lf 1153052355081388064) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 1695939) (lf 1153058410315284664) (lf 1117009268907638868)) (node (node (lf 10625756967207516225560) (lf 1153052355081388112) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 6376087579) (lf 141304224555201) (lf 9150621006130030886998)) (node (lf 8855301943827497320592) (lf 1099008067021611204) (lf 3547567) (lf 9127297032)) (node (lf 12819325087) (lf 13503584176538449985582) (lf 126456924602470) (lf 1044957166320730124))) (node (node (node (lf 147337511018506) (lf 15972810812) (lf 147337511018506) (lf 147337511018506)) (lf 5302181903) (lf 17114816699) (lf 1135033563021803622)) (node (lf 128104984289417) (lf 53332690001951) (lf 3211529) (lf 1466382)) (node (lf 1515671) (lf 57731273498665) (lf 3342673) (lf 8781650052977196253192)) (node (lf 106115624272048) (lf 141303419363505) (lf 1116999920575774750) (lf 15972810766)))) (node (node (node (node (lf 548899) (lf 655386) (lf 548899) (lf 548899)) (lf 8412634141899923931268) (lf 8389566517) (lf 131954483036212)) (node (node (lf 14429642899) (lf 127558247841886) (lf 14429642899) (lf 14429642899)) (lf 14295916741) (lf 140203773386943) (lf 864790094165835828)) (node (lf 61026049777679) (lf 8657838113) (lf 3326241) (lf 74767730311176)) (node (lf 12953526441) (lf 9150666052578913616040) (lf 3482023) (lf 11811553292))) (node (node (node (lf 1006706695) (lf 15838576672) (lf 1006706695) (lf 1006706695)) (lf 128106595131529) (lf 2040055) (lf 116561655914580)) (node (node (lf 52229017165839) (lf 1153029265336959044) (lf 52229017165839) (lf 52229017165839)) (lf 9076798001593970114710) (lf 141304359002361) (lf 136355549151352)) (node (lf 97318524493969) (lf 130307766132963) (lf 3408183) (lf 9127018504)) (node (lf 4362592303) (lf 1639378441399517228) (lf 3309953) (lf 891820483057057804))) (node (node (node (lf 110511187435657) (lf 11811815472) (lf 110511187435657) (lf 110511187435657)) (lf 1925315) (lf 8523849851) (lf 1117010368419266646)) (node (lf 6912548903) (lf 14967070931) (lf 141303419248833) (lf 135798812934152)) (node (lf 417811) (lf 108203214782563847118798886) (lf 3342661) (lf 122054918258696)) (node (lf 17114325151) (lf 140203773452463) (lf 139651064135806) (lf 5368971278))) (node (node (node (lf 81605370723245044522893318) (lf 122058944790596) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 16040714439) (lf 70926889492541) (lf 1135043458626453624)) (node (lf 1044936280432255112) (lf 140202833862871) (lf 3195149) (lf 1466400)) (node (lf 1466519) (lf 128108608659625) (lf 3318163) (lf 114700)) (node (lf 1153027620231119024) (lf 141303419314353) (lf 1026927928699289640) (lf 999895880608120846)))) (node (node (node (node (lf 1335429) (lf 15972810778) (lf 1335429) (lf 1335429)) (lf 12027736550504854511682) (lf 16712114405) (lf 131954483085370)) (node (node (lf 2214797335) (lf 130857453863016) (lf 2214797335) (lf 2214797335)) (lf 1745093) (lf 2105473) (lf 109964048859200)) (node (lf 11879702695) (lf 6913040483) (lf 3457321) (lf 74770817318920)) (node (lf 16711622825) (lf 16846266603) (lf 3252619) (lf 655372))) (node (node (node (lf 4764852231) (lf 1071964470836232224) (lf 4764852231) (lf 4764852231)) (lf 1044945627757707400) (lf 8121131113) (lf 126457260564582)) (node (node (lf 122058542669974) (lf 1062958370958999622) (lf 122058542669974) (lf 122058542669974)) (lf 8120967255) (lf 141304358904033) (lf 963880281621315608)) (node (lf 106114751766673) (lf 130307766132933) (lf 3440955) (lf 1062924286098096136)) (node (lf 8523341883) (lf 8855504637150434525356) (lf 107214061830190) (lf 108857020432396))) (node (node (node (lf 7379382255801213173892) (lf 130853695766576) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1941709) (lf 8523833451) (lf 131956429316192)) (node (lf 15503515811) (lf 16980386005) (lf 9482770504547611443392) (lf 12012699660)) (node (lf 1466515) (lf 131407143526599) (lf 3342663) (lf 792708306576998408)) (node (lf 35738221944865) (lf 9372026984762365821102) (lf 954870333587488792) (lf 11811553294))) (node (node (node (lf 11812348040) (lf 140750642741316) (lf 11812348040) (lf 11812348040)) (lf 22549241934) (lf 16980599021) (lf 774706006990356510)) (node (lf 128655344107682) (lf 9371954918371161194702) (lf 3326221) (lf 122057803939872)) (node (lf 2023575) (lf 136904835915977) (lf 3457381) (lf 122052099031052)) (node (lf 680003) (lf 1153054011597586608) (lf 878307491996762156) (lf 999906875724562446)))) (node (node (node (node (lf 1597603) (lf 140746078945306) (lf 1597603) (lf 1597603)) (lf 8486466157489772093634) (lf 16980549845) (lf 954870336271843392)) (node (node (lf 12416393353) (lf 8707755012281399296048) (lf 12416393353) (lf 12416393353)) (lf 5839151175) (lf 70927023808609) (lf 1135012668878323776)) (node (lf 26941189365801) (lf 15369789603) (lf 3440943) (lf 1062924286097981448)) (node (lf 35738222026805) (lf 1958123) (lf 3219847) (lf 15972810764))) (node (node (node (lf 13356032135) (lf 140746078945312) (lf 13356032135) (lf 13356032135)) (lf 12175328519692063621130) (lf 141303956283625) (lf 139651400097918)) (node (node (lf 53330676293657) (lf 1153043558988234832) (lf 53330676293657) (lf 53330676293657)) (lf 6510256153) (lf 141304224751841) (lf 9150422825756193669166)) (node (lf 132504104607913) (lf 1099008067021611234) (lf 3350935) (lf 999873890375434248)) (node (lf 12953575611) (lf 69826438324271) (lf 116561319952468) (lf 122052099571724))) (node (node (node (lf 122891) (lf 655420) (lf 122891) (lf 122891)) (lf 7449747535) (lf 16980599019) (lf 131956697751652)) (node (lf 57728185999369) (lf 2072801) (lf 3326211) (lf 108863664209932)) (node (lf 93696104730989123072213014) (lf 9076843046387410583718) (lf 3211601) (lf 8191246156226359771144)) (node (lf 70922862469153) (lf 141303419363565) (lf 1116999920173121560) (lf 655374))) (node (node (node (lf 1745049) (lf 129755660517446) (lf 1745049) (lf 1745049)) (lf 5839167571) (lf 16980549869) (lf 1008893187614048286)) (node (lf 59927477755949) (lf 1843297) (lf 3260687) (lf 12013928496)) (node (lf 8120639541) (lf 136904835899593) (lf 3309929) (lf 107756703137804)) (node (lf 1728707) (lf 2023651) (lf 109964250431534) (lf 1153030364848504846))))) (node (node (node (node (node (lf 155655) (lf 11811553306) (lf 155655) (lf 155655)) (lf 125908377215173) (lf 8121131061) (lf 109964250480692)) (node (node (lf 5838725143) (lf 15838576720) (lf 5838725143) (lf 5838725143)) (lf 8043744303020015894674) (lf 115457101795695841518534718) (lf 131952670801960)) (node (lf 1433647) (lf 70925010329633) (lf 3178785) (lf 15570108467)) (node (lf 8120639529) (lf 9150666052579048063144) (lf 3211631) (lf 122052099178508))) (node (node (node (lf 1122437) (lf 655392) (lf 1122437) (lf 1122437)) (lf 128106595147973) (lf 1040503) (lf 1116999922857476160)) (node (node (lf 18144022454287) (lf 8191246189211708604484) (lf 18144022454287) (lf 18144022454287)) (lf 1108007568553951430) (lf 70926889394241) (lf 1144037460319125600)) (node (lf 1369129474381414440) (lf 64328745918533) (lf 3391797) (lf 9126920200)) (node (lf 11658900736126696718380) (lf 68726792429613) (lf 3441023) (lf 1062946276330831884))) (node (node (node (lf 1188972293469052932) (lf 11811651632) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 1794255) (lf 1121531563521933496) (lf 1135023667417153620)) (node (lf 1859747) (lf 1827035) (lf 141303956250849) (lf 74770213339144)) (node (lf 434227) (lf 1892455) (lf 3178821) (lf 107761266884616)) (node (lf 17114325179) (lf 140203907735783) (lf 16107724944) (lf 1153049056546455564))) (node (node (node (lf 9961593097067773902854) (lf 17180917820) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 6375989263) (lf 9372081034554964132026) (lf 136355549569144)) (node (lf 128105521160329) (lf 69825498701855) (lf 3227913) (lf 129754385448974)) (node (lf 2023609) (lf 66527500738601) (lf 3162463) (lf 8781713103371979554824)) (node (lf 1153027620231119024) (lf 141303419347177) (lf 878307491728326696) (lf 17180917774)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14898937882) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8412670170696942895236) (lf 7852564533) (lf 1116999922052169780)) (node (node (lf 14429708439) (lf 129757271130206) (lf 14429708439) (lf 14429708439)) (lf 1745107) (lf 9445881521099734106302) (lf 864793392700719162)) (node (lf 61027123585039) (lf 70925010214945) (lf 3375401) (lf 74768535617544)) (node (lf 12953526425) (lf 1925227) (lf 3359091) (lf 491532))) (node (node (node (lf 4764803079) (lf 15972810784) (lf 4764803079) (lf 4764803079)) (lf 127556839325892) (lf 2089207) (lf 117661167542358)) (node (node (lf 52228882915343) (lf 8560289157077627813956) (lf 52228882915343) (lf 52228882915343)) (lf 6510272597) (lf 141304359002337) (lf 1135043455203901560)) (node (lf 132503030849705) (lf 128108474425541) (lf 3424567) (lf 74770817433608)) (node (lf 4362592287) (lf 139104396091621) (lf 107212585435160) (lf 999906875724562444))) (node (node (node (lf 110512261177481) (lf 122057602613296) (lf 110512261177481) (lf 110512261177481)) (lf 1053962173398220994) (lf 8389615723) (lf 1135024766928781398)) (node (lf 3154436103) (lf 16846151899) (lf 9482770506747171700960) (lf 98415417753608)) (node (lf 1482931) (lf 108203214755541699262988326) (lf 3162439) (lf 127552476479496)) (node (lf 1581121) (lf 9372026984762366017742) (lf 878296495538143256) (lf 122052099178510))) (node (node (node (lf 1187976) (lf 127556503011396) (lf 1187976) (lf 1187976)) (lf 16040845519) (lf 14020102025499227619388) (lf 1144050657881211000)) (node (lf 102266259734690) (lf 123710025162911) (lf 3244301) (lf 974880)) (node (lf 1564839) (lf 136905372803303) (lf 3195235) (lf 96760244584460)) (node (lf 140750441873584) (lf 1085498367919587504) (lf 131954482937896) (lf 1044931877552914446)))) (node (node (node (node (lf 1597573) (lf 96762392346650) (lf 1597573) (lf 1597573)) (lf 12027664488512300269574) (lf 16712114389) (lf 1116999922454822970)) (node (node (lf 2214797321) (lf 140753058660456) (lf 2214797321) (lf 2214797321)) (lf 2007253) (lf 70927023841401) (lf 1008911879311720512)) (node (lf 16040468655) (lf 7181475939) (lf 3522857) (lf 74772159496200)) (node (lf 16711622809) (lf 1941739) (lf 3408249) (lf 14898937868))) (node (node (node (lf 10134560903) (lf 1153029265336860704) (lf 10134560903) (lf 10134560903)) (lf 127556839325832) (lf 8658034793) (lf 16107765955)) (node (node (lf 14899724447) (lf 1153030364848586822) (lf 14899724447) (lf 14899724447)) (lf 6510272537) (lf 141304358904001) (lf 1008916277895102488)) (node (lf 132504104607917) (lf 134705812644037) (lf 3473723) (lf 1071931485487054856)) (node (lf 4228243487) (lf 9298240007368015970476) (lf 107214464483380) (lf 999907975236206604))) (node (node (node (lf 7379454313395251101828) (lf 140749300564016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1695823) (lf 8523833435) (lf 1117015865977405536)) (node (lf 15503581351) (lf 1843413) (lf 9482761497348356702400) (lf 12012748812)) (node (lf 11363716799950966136882) (lf 131407143297191) (lf 3162443) (lf 1071931485487333384)) (node (lf 70922862567473) (lf 9372026984762097385646) (lf 963877532842246168) (lf 491534))) (node (node (node (lf 11812348040) (lf 13288210502) (lf 11812348040) (lf 11812348040)) (lf 184724396580942) (lf 141304224719085) (lf 864777999537930270)) (node (lf 128655344124066) (lf 8265145767599913156766) (lf 3162383) (lf 130853897093152)) (node (lf 9076653869361316282518) (lf 128108608430249) (lf 3359079) (lf 129749619949580)) (node (lf 811075) (lf 111830139851395718072385586) (lf 109964250415148) (lf 1071964470836232206)))) (node (node (node (node (lf 873787397950718084) (lf 11811553312) (lf 873787397950718084) (lf 873787397950718084)) (lf 7896134315035445444742) (lf 16980549813) (lf 963877535526600768)) (node (node (lf 101165338640520) (lf 999895880608383024) (lf 101165338640520) (lf 101165338640520)) (lf 6376054855) (lf 70927023808577) (lf 1144019868133081152)) (node (lf 35737416622125) (lf 15504007331) (lf 3457327) (lf 1071931485486940168)) (node (lf 68723839311931) (lf 1925347) (lf 3391869) (lf 17180917772))) (node (node (node (lf 1122313) (lf 1044957166320730144) (lf 1122313) (lf 1122313)) (lf 1695949) (lf 141303956185273) (lf 963886881576763476)) (node (node (lf 1297071879269629976) (lf 1062977062656868432) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 8120868889) (lf 141304224751809) (lf 1008923977697722454)) (node (lf 132503030800529) (lf 1062977070778040516) (lf 3408193) (lf 1062924286098145288)) (node (lf 12953575599) (lf 69826438291503) (lf 117660831580246) (lf 127550328799244))) (node (node (node (lf 221195) (lf 14898937916) (lf 221195) (lf 221195)) (lf 5436465167) (lf 16980599003) (lf 1135032463510175844)) (node (lf 10920940896786848227366) (lf 1135030266031145164) (lf 3547567) (lf 130853897093132)) (node (lf 1515699) (lf 9076870067985174806694) (lf 3244369) (lf 999873890375827464)) (node (lf 96716463925156082222497824) (lf 132507192107185) (lf 1135014318682636312) (lf 14898937870))) (node (node (node (lf 14295670937) (lf 130855172161606) (lf 14295670937) (lf 14295670937)) (lf 6107603027) (lf 2089087) (lf 131951999713310)) (node (lf 59926672416781) (lf 6510338129) (lf 3293455) (lf 1466428)) (node (lf 4362543145) (lf 136905372803273) (lf 3178861) (lf 122052099129356)) (node (lf 1859779) (lf 2056403) (lf 1026927929101942830) (lf 1071978764487606286))))) (node (node (node (node (node (lf 548871) (lf 13153894426) (lf 548871) (lf 548871)) (lf 8412670172896167502018) (lf 8389566565) (lf 1008913530995081268)) (node (node (lf 10671562903) (lf 15972810832) (lf 10671562903) (lf 10671562903)) (lf 1744981) (lf 141304358985951) (lf 131952939237420)) (node (lf 26941189316623) (lf 8657838161) (lf 3211553) (lf 15570231400)) (node (lf 12953526453) (lf 8855486620552901755048) (lf 3285391) (lf 129749620097036))) (node (node (node (lf 13221568645) (lf 14898937888) (lf 13221568645) (lf 13221568645)) (lf 110514274869385) (lf 974951) (lf 1135014321366990912)) (node (node (lf 52229017165851) (lf 9445624786226239815748) (lf 52229017165851) (lf 52229017165851)) (lf 1108007568553951382) (lf 70926620958785) (lf 131956697333860)) (node (lf 97318524526737) (lf 13134604257418583777378) (lf 3473717) (lf 999873890375286792)) (node (lf 1564735) (lf 1639378441399517284) (lf 3539327) (lf 1071953475719790604))) (node (node (node (lf 110511187370119) (lf 107763951239216) (lf 110511187370119) (lf 110511187370119)) (lf 1925327) (lf 1153058410315186360) (lf 1008923977362178134)) (node (lf 1368103) (lf 1794259) (lf 141303956250817) (lf 98415417589768)) (node (lf 483379) (lf 61029942616135) (lf 3195205) (lf 108860778528776)) (node (lf 12819226783) (lf 132507192058031) (lf 136352529252472) (lf 5368922126))) (node (node (node (lf 9961593105863866925062) (lf 108864805060676) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 7449731087) (lf 2072701) (lf 138554572824700)) (node (lf 1044936280432255142) (lf 105784551419033653416149022) (lf 3326217) (lf 1466394)) (node (lf 1564851) (lf 1621361843598311524) (lf 3211615) (lf 9445795890026731372552)) (node (lf 140750441922744) (lf 132507057856689) (lf 109964250382376) (lf 882802288551657486)))) (node (node (node (node (lf 1106053) (lf 15570108442) (lf 1106053) (lf 1106053)) (lf 8412670172895966150788) (lf 7852433461) (lf 1135014320561684532)) (node (node (lf 7895918115861830975622) (lf 140752387571806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 14295916741) (lf 9445881521099733975230) (lf 109963646206010)) (node (lf 11142112670088899641358) (lf 17248821471) (lf 3408169) (lf 74768938270728)) (node (lf 16711688377) (lf 7449976939) (lf 3391859) (lf 13153894412))) (node (node (node (lf 1543626759) (lf 1062946276330831904) (lf 1543626759) (lf 1543626759)) (lf 110514207752328) (lf 2023655) (lf 123158725681248)) (node (node (lf 12751986838) (lf 8781713136357328388164) (lf 12751986838) (lf 12751986838)) (lf 8120885333) (lf 141304359002305) (lf 1144050654458658936)) (node (lf 106114751783057) (lf 130307497681093) (lf 3473719) (lf 74772159610888)) (node (lf 8523358271) (lf 139104127393965) (lf 107213659177000) (lf 1062957271447273484))) (node (node (node (lf 110512261243017) (lf 127555160834096) (lf 110512261243017) (lf 110512261243017)) (lf 1679557) (lf 8389615707) (lf 1026943873429831776)) (node (lf 6912598055) (lf 2072795) (lf 9482770506747171700928) (lf 16577003528)) (node (lf 1532083) (lf 131407277777095) (lf 3211591) (lf 129751499767816)) (node (lf 35738356162593) (lf 9372026984762366017710) (lf 878307490654584856) (lf 129749620097038))) (node (node (node (lf 11812348040) (lf 129755526299716) (lf 11812348040) (lf 11812348040)) (lf 184724396580942) (lf 141304224768237) (lf 1144052856904466556)) (node (lf 128654538801314) (lf 140202833862815) (lf 3260685) (lf 12012978208)) (node (lf 1564823) (lf 132506789404873) (lf 3375461) (lf 107756703039500)) (node (lf 565315) (lf 1153054011731837104) (lf 1116999921246863400) (lf 1062946276330831886)))) (node (node (node (node (lf 1597575) (lf 107757508788250) (lf 1597575) (lf 1597575)) (lf 12027736546106338197510) (lf 16712114357) (lf 1135014320964337722)) (node (node (lf 3825475609) (lf 130857722298476) (lf 3825475609) (lf 3825475609)) (lf 1761367) (lf 70927023841377) (lf 131954281414720)) (node (lf 1071961176731410598) (lf 106993846205060452603936802) (lf 3359023) (lf 999873890375270408)) (node (lf 11585104751533025091634) (lf 16040943843) (lf 3449251) (lf 15570108428))) (node (node (node (lf 13355786375) (lf 108857020432416) (lf 13355786375) (lf 13355786375)) (lf 127556839309448) (lf 8121032761) (lf 136352865214584)) (node (node (lf 53328528793625) (lf 8781650087062056714310) (lf 53328528793625) (lf 53328528793625)) (lf 8120885273) (lf 141304358772929) (lf 1117002668952191000)) (node (lf 132503030833297) (lf 134706081079493) (lf 3522875) (lf 9127067656)) (node (lf 8523341871) (lf 9298226494919463764140) (lf 107215269789760) (lf 1062958370958917644))) (node (node (node (lf 7379454317793297612932) (lf 13153894460) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 5436465223) (lf 8523833403) (lf 1135030264486920288)) (node (lf 8486285992611741450374) (lf 16980385997) (lf 3252619) (lf 417804)) (node (lf 1387172460663054386) (lf 9076870068535266394310) (lf 3195211) (lf 8191237149027105013768)) (node (lf 70922862567457) (lf 9372022478413690945710) (lf 1008913529116033048) (lf 13153894414))) (node (node (node (lf 1237139) (lf 122059079008326) (lf 1237139) (lf 1237139)) (lf 184724396580942) (lf 17249050869) (lf 109961767157790)) (node (lf 1417261) (lf 9371954918371161129118) (lf 3211535) (lf 140749501890592)) (node (lf 4362543157) (lf 136905372803301) (lf 3408231) (lf 130849265795084)) (node (lf 1614019) (lf 2056437) (lf 1116999921515298860) (lf 999907975236206606)))) (node (node (node (node (lf 872488965) (lf 491552) (lf 872488965) (lf 872488965)) (lf 8486430125394151096454) (lf 16443547861) (lf 1008913531800387648)) (node (node (lf 10404368998033136959498) (lf 8781650074967428808752) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 6376054807) (lf 70927023611969) (lf 123158725263456)) (node (lf 35737416622121) (lf 1876069) (lf 3211569) (lf 1152996279987568648)) (node (lf 68723570860085) (lf 2056427) (lf 3416479) (lf 882802288551657484))) (node (node (node (lf 1188963496369373188) (lf 1153043558988234784) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1679555) (lf 1153058410315284712) (lf 1008922877850550356)) (node (node (lf 1297089471455674392) (lf 1153049056546455632) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 8120967193) (lf 141304224686305) (lf 1117010368754810966)) (node (lf 132504104607889) (lf 1099005867797004484) (lf 3440961) (lf 1071931485487104008)) (node (lf 12953575583) (lf 13503584176538450182222) (lf 123158389719136) (lf 129749620490252))) (node (node (node (lf 147335430619140) (lf 15570108476) (lf 147335430619140) (lf 147335430619140)) (lf 6375989319) (lf 16980598971) (lf 131956831969382)) (node (lf 10920940892388331929608) (lf 1826911) (lf 3383707) (lf 12012748814)) (node (lf 1564857) (lf 1908841) (lf 3260753) (lf 1062924286098538504)) (node (lf 96718788228421268288241696) (lf 141303419363561) (lf 109964250300446) (lf 15570108430))) (node (node (node (lf 954862087250788484) (lf 140750776959046) (lf 954862087250788484) (lf 954862087250788484)) (lf 14430150867) (lf 70927023726687) (lf 1116979578671136798)) (node (lf 59927477723149) (lf 6510338081) (lf 3326223) (lf 655411)) (node (lf 4362543129) (lf 136905372803241) (lf 3195245) (lf 262156)) (node (lf 1613893) (lf 9224480056518695862450) (lf 131954482987054) (lf 1071986461069115406))))))
set_option maxRecDepth 524288 in
private def p14272 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf9c19983b292d7089c01b805285e7122417949699196019227ec34f043504860c884fd01ca04824b3c209083f107c19d4965806e00724b1c02b11b525862b685768a6f14dc2d34959804e00dc1138054929f0d1c10b4945803e017a107c24f041d24b61128914922700ac032490381fa248247fc02b007d16ae01581908b53018400081908b4300cc2cfc29d0429167608488ce8a8702b42a1859b800a01921e1c38f02120f0a2ccc34f043d165e01982148b27093c47845918aee15ac236458f84ae257a2c5c25704e5161e07d89588ae707bc4a2451d80b2147204dc0250135150e02e88fe8873109c489434b884e0d2a1a6c427069908060f78200840707bc1014423884610e2241c4250905121621284848903109424040a180ba0282109c1f10425085e0f88216813f017404f406980b601a20abc14502ad01ae02d806a80cb016c032421583e2085202fc05900bd018e02c80628a4309ac290453b84da24b229bc5430a6d14562a185148a57165c295400d8a76003227fc53b09fd0c5e2cd83168477166c11d45718b1615ca2b6c59f0b1d15ae2cf859c8acb167c2b845318b3e14c228bc5a10a2d155e2b585aa8a7315ac29c45558b0e16a22a8c5930aa114b62cc852c8a5f16642b243f58b220fd218bc56d062d08ee2ab823a8a5b155411d415b8a5e056a295c52d02b5136e295815a801b136c00648cf84c6016c46748f1804e082a223c42b12050dc6263844681a310bc0684283885e0dc2045c28301150da61b488f08b2b12d42ca44b7885a12da473c42b11cd23ae21588ea844707e4111421b83f2086a246c42d09190a160fd8284888b10ac22244418856110221fc42b087d08260fb8208892310b424844438856110a1adc42f06b5231621788c486bb10bc1ae4357885e0d5a361c42f0d850d662178358844307e4110421d83f20872103c1f7040d08360fb820c841707dc10542a588620a92155c43105550a9e21882a68d77108c35d44eb80c213ac2cd894e8b1309ac12642c785920b1a19ac56b0b110cb6196833507fd019e019805b03e2138c27b854f007e01040328067042a020c0da80c912c1257e02c895e92c3246c01f81830a51146e0ad852d0b2e146c088457b8af603724afc01f12bd24560fb891489cf14ec273495f80be13ce279853b0ac609ca180c30104e92576016891a929700b44a548d382b60fd4469852a858f0b1c1ff44d78046135a4adc3970799140e2cd850292b303f43c6495789c625562cd84ea92a707ec1264199829e06624a8c61f0c52126c312446188c2123a28fc51f0245253e271803e855310c4154494d87fe0e5c0fe824c9297025401f4949873603c22c7c58f07e9251e0fb822b12290e761ce83fe928b008c19184d68aff15fc2cd855a9247041409140458046248c0304043808a0004021494385220a2c1cb420f852607dc014820e873b07f41ce824c8a1714ec28548fb886223ea1cbc399072e0ffa4a0c1d3018124fe0fe83fe927b0b14497493b8a7613ca49cc25910ed14262c38508926f0e6c08180f0926b0e6c1e949338ab624c61848278925f0e6c126492d891224ae162830f05ed24a61868278924f0e6c07a4925860e09e2491c4f30a76158c13c4921803e018248fc0e50ac10be6218842d05f12476218842d05e5246e00f80408f070c243c14919804e015a464c8c900c1245e0a981510039232646483aa8a430d3c112821e81cb15ac290409b81ca026c02b49158052093c149820891bf094c46f491381960d2a2c0c56b0b01022e04582a68a7f10b40e2853e891f10b42474911807e13d627a859909c1243e0f7802304e20804486c5470ab5242e0118061121309c4483c4f30a76158a1c1c42b070513962c984e4888f10ac0c7837d088d24162cd857e91af10ac46b4903832a235a0c9c37f032524060e084b503d5057e0b1815f015d064e2158193088123fe16180ad013d23f60b781ea91f3152c03045478b36151a28ec1ef004623e402f43838706147247dc27f055123e6100854b89e614ec2a548f78aa2164c27c437186e20346068835a91eb06fc0f548f383920f422cac18b038204ec0f2452981ba056c294850c82ab05140aa45138b16144a05ac5250b2902c6058816f01691506275859b0a0d137626e854091e310ac20988f102c211022c6c42b082e062422044df89be16341fa48f186320d6a292c59f0a4914fe231848e8a2314fc2cb85108aeb16842ba48ef829e10b423183fe82b305340ac48ed836223962288197828e065a2bdc5750b4214321fcc431011209fc15343438856239219ec42f01a60c741ac41ed867a0fe41a141e983da057c0f444b7896e070424744d989b215ea2a4c5930a9123ae0c78446843f07e410f48e9885614760c9844681d7162c28e40e981d2058407548e7832a111a472c1950889238e090851f89d6166c28f48e1822a0f4226bc06109da135c2a4820291bf0e5412648dd85960ffa46dc1090321018602c806091b300b402048d78822110a0c8c05b00cd039e0c880e691ab06340f548d38b3e163a2a6c5990a9923460ad85230a53168429448cf8066019a466c4e91197166427a45018b321402464c5810ad613c2463c40908d906660e2846303310f2e21683cb118b03541ae46c381a20d6235dc42708521b0a0d5c1a903561aea1a5c3130695) (q (ReplayFast.packedGroup 6 0x154e1318552816b05ec05a45a184c6168235ec0ff00c51ad607e86bc862f03f435a41f583ea0c5a506c025141911160d7844493c3098c4f049f986c627e221cc3630871022604488fa8d63091c1da46af8d5e1a7425186b0921b09cc486820293ff09a40fc856891e7076c09146c38ab60dae18489fc863323cc1e6414b86320dac361414984ba27fa006c25d03de016c0a5814900560084139800d0ac5291e11388f0897701844aa8a46888f12ec2234a1584ae28520cac1950885292601989a2948f156c4f8499d872a267229bc2590a6d291607e8572927f07ec49f443f81d21a1220ac415087d290e1cd83e111c129062ad858a947f0f441e781cb073228f6177848e947700b4274854d0b3d28e61ca80ee946f009c1138208946703dc0774537860609c2240c26500c9108e13f82a487ab0c7c10741b38366115c0cb853709010f3e1ea8247079d02d651980b50845167e12f859e86770cfc128833a946b0dfc4744a33880a0552518c4bd031e235a241c1c90921111624c84178896120a0c4c417031107860be81e101b906260c48444945f07e40fd8a0e945b16fc00e4a2b8956235a48fc4150685098613080629143247c09147af914203e43d74a29919615642c5405380a60e04028491b84ba00ac06c891a92c7258c4658559138d289e3d78a25803e288e03089550ab6271a510c8cb0a8527ee13289fa943f07e449e439787fe0e5c0fe89c8943b092c1eb4a1b8066253a270c02f0152019201fc4e1007d286601b821e942f0c641ab404184ba00ac13984e70081246e13984e7123525762c584e712b9283603b809900fd27e6065834d86260d3218dc0210ab615642ae85470a9a139418d8202852f098c14b49ab8612025450644618722094c4e48461049921864fc88608aa7168401989ab0aa5165e010820085eb08ac47842978a9a232c019859700ca0a5c17a4a15805a085a4dac0fd00c1010e18480950085241e162830f1369056620b818902b10986483858a842b098410a4a139386055a4e9c90900bd16260fc858889eb00ac12e891309ea274a508c31311a513f613584fc941f02241544043808613942ae8278941b00ac12e8969007d13ae01584ea9417085c4d982729413095c503c30904e12816131859694070974500c02313ff13cc02f49fd84ba09c24fdc0ad1225081e1278206846b0bbc0e58490809f013c1c0823489d7007c27549d3804200fa488c02300c1064601589110321150e2ac82728a03140446582650a85263e279806090c30c8c10146c187b62732195c32b058d1afe011898e8d7b03fc42246b790a21ad607c886088db112c4e9846d0ad6168a359c6b30d7a1ad415986b68d7b0adc15a86c08d671af435982bf0d7d09de17e825904ed27e6486827293ef03643a74423880a108a4fac02311f323e410049f3885e10b41e649f184ba09ca4f7c039043d1fb601589ce8fcf1fb43b685730fcd233e46588ce93cf279c127886c93db0e3c12d852c93cf279c44142f581460bd22cdc59b013d279e4f389eb8ab627a6498882893cf2554288879693cb220c12e87de93c7241c28849e18066085a4efc0fd00c5276e4aa88cb13b6017a23fc47f05d127761ca80f293b7000403249d9921a0802288c02300bd12de065836301c1117622c82eb096d078628881e088b7116c22e824c93af06dc2404599845200dc2cc49d583ee093c12644d783de135a4e9c44b0901077e24c81af03bd27461e28490939f097413984ff032127361c883b49397116424744e389da25542a484e304052726162826d049908e613982390751271e12d8272938b162c27f88ce8af7253c2a7c9b30b15138e01684e30a9e00fc0208217030615ea4cbc391132e09324e1c5130a4d270606e83270aca143a179c30f05e526fe272894a92d3139c13842f384da0bca270c96909c125be199896e937b25544de855b04e126f601684e909da15342728215056a00fa4ddc25d137609c227fc4ff0ac526ee2ac88cb122526e60528064936f156413744e789ce158a18dc31b042d26d623c82dc936715442ae49b1920e017a4d7c01f11b3162c483806086370d8c46c408b83f20c6c18c801d0442087c134808a873f232c4d642a785160a9a166c2cd073d26b6019826300c926ae27f8998931b08ac4c649a9821201a246dc26711b5108e0bd8422934f118c0e2848c934b0cbc19b83fe873f0e7c12649a3855a08524d0c0a51225267e1138914933b094c1d94569858a237a2b3c2c3014e0b9c2b385690a06154404f800504290a1615082849337029c161809e929f09844a7457b819615ec21c495383f2254a27dc0bf0a1213ea4ccc265015601924cbc1fd076126560198263014a0194466805e93270e3c1d4499180460c8c4c7c54b00bd1666135859892ff105c4bf498d84a20ccc47849899312233a089c11301dd262e13280ad00d1152e2a58202931313dc4aa8060930f0fa44c2c4790769260e199820e930304041d9497d84ca25f24bfc1890885254e1c8858888f7085c47b88ce88e70e5408080ee8763094c1d8847b08e60b1c4a983fe92fb02b4032496d872a04044b6496b804e25aa4bdc479076125e627b897792aa018a1acc31906b10fd6193857107e925d611e8247076525ce13f82a692e30e441ee83b292c7099c4b1496f87220f641d9496d84a2) (ReplayFast.packedGroup 6 0x2694523420b83ee093c4e441d584a611e436041d181f201820cfc02b090105a62a78a1482a309742d540ed8722094c4e4406984a20ccc112820a808f0f8c0a8814f00d2041402386d10212249c36e4047808e0f8c07686e501fa05a44bb855a82d303b449886de81db01a4082804707c605440a7810901da249c37a81d113bd03b60a8814f124e1c22034c3e3023203b407b816900d202e436f41238ab615644aa88cb0b5102e64e78001097501a61f1811901da03dc0b486e304ba25e42d4806909e22554072855b024602e413a41698daa1b4412e816900d2232c2ac8a0682d31b4405286d2808f1bf40b4825707c6011c0e98151072a053c07a810507f62284139416982d20f8c02381d302a20e540a780f5020a0fec36d851f00c505a61f1804703a604640fc81d502a20e540a780f502ce05740f1816900e2045c0cf826b075e0b3c49743fb81ee07560a8814f13b9011e0ea86f10d9a05740b5891505260fec04e80470d85075636a83e30dde03e434581d50dee297427786f28d9b1b541f186ef01f21b7c01486f1004a0e24366468b8daa0f8c37780f900c613c40728151029e0e5449180f48be7074c2f940ed82d2059c0a8814f01da03cc1cd8116833f053c0a6868b0d1a067c34d46eb8212273a1f1c6fb0dd60f8c37146e7803e263a1f1c25d07c61b9c052836b10af156c4ed85588d8f007c4d540b7803e02da1f1c3e30da5157e465855906d50f8e052825d07c61b7442b89a1135a1b1c2af86da90af232c18489b687c705440a783e2873f0e7c27440bf814a02fa37fc2570dfd1f1e129895282a705440a981f912c91c0e465855913f9157e0fc8037004a245a1a8c96d0e9d0cc61a8806286570cc41954555895215542af46ff803e0c244a546c383ee009c48b46b9936214da292c247047a261a289c0ff10ad14264aa805e89df0b14129830f08f223e21dac1010769138e05387c689c3095c4de447f84b61ff21c5c02313450e264fa802312ae0974537438783221f7c5018882832306440a4c09b02921f821c2c35d07090996132803e86a325542ad8a0683a32554361419187ce1afc18f82530d61052604d8023029222120adc8cb0b55055e13382c3015a11fa04dc1570136008c0ad806109da152452d820282b7056c0ab809b004615cc03089550ab60dac3ef415b9322055e07f885b01fe026c011885f14f61f5206fc2ad140902f60e083d28137064452b84e30136242c1af802300c213a44658a5f0fb629cc4d6409b8322295c271890b1492038c011806109ae13c4274831f0b0215345368389070e0e2c1a28159017a026c44340bd8fb6278443a409b8322295c4fa8287141a008c03084ef0a1213a446584d7064a009427180e306be00f408c803706a2015c04d885b0fb61c0438186ff0122099c0ba84e1034e29cc05e806903a2042c0ad84db0a26149406f81570d7129ce052880a94db0fac443885b14da2222524c02304521f6c43a89951015242e41284e394ae242c0c88023144601844aa855b06d6138a485ca570322008c3e4806104ba27d451184e9121620b42a685991492208a52bc0ff10b6280c5324389885e10ac1c44a4f8612242a4c8c0230f9212ec41248e187362382271c7db0fc6162c2cc87d887c70454493419193220f8c0c8888287c706441f18a730ae61d321f1c19114fa008c03089550ab6046452b857309c6135c4498a4f10f224a429b826b112a222c1f18489126902de03089550ab613a4465825d12ae244c05b89fc926b045449a4a7d92c2299253dc25d10c129e62a684e894e3150402f419183221d240c88a7101fe216a0c8c023032229e453984ba94f306443924a7593ea29be15d890a832306444b0c9f1128b156c1f0c955128906460c8835f0232008c5328a2300c2138c3ec8a65004601844aa855b14461f243f1853707c20d3c3ee83cf091225820d2c46b03ae06920c8c105032229bc53a4a7786121cfa53ac02314e6288c08a875094e703fc3a14a6f820a1fb40118a6f144604543f14191822a0642538c0230fb6255c04a882494df041453741918e92008c44388250fb60254133819092c3008c25d896094df1fb45324a6d88d60eaa535ca59066a15844e34a69806e0882533c38f074d00fe015803e94cb03fc3ea4a4d949a271a4d1c06104ba00cc274890b13ea15344d1426f84ae09ba4ecc2bb11fd25864b087e492af24844ab88fe92c30c1c022445588aa25822a8c9d904e513e627c85510b41138e01184e2948709ac1a78a4294c7255428848f980460b7414388f8877f109421383be94c3008c46c4a5f9106166443a49f793ee224252ec25905fa242a499c02300c225544994a5b8646220a1a0c4190681238e47189b494b3096c1e04a5784b6260252ac02310c1138e12b84e287830e3c1e049b784b626da2cfc2771366167a529c1ed0d4d25a60de81e488e3132c0f4439788e211dc1cb494b92d2252a1d5c38f075514b602e852c846f08dc35045778ada15dc21c49bf8042162c4df855c8b2f151c2cb4a51856e1922527c323105102d60d080b487f7054c0a6807e811f0e3c1fd4077813201dc0474a4d93da15621fdc05d07f5292e0eb80c09303008c4c746b1872a2602111c42f0445159e11e86b08a5b09641fdc2c30a590c0612c830081170fec045425f84be159a2d4c25d0b51))) (q (ReplayFast.packedGroup 6 0x646101826f032211ec36a41918f3a008c119819107ce084a0c8c79d00460b8c125823f07660c7c2a5879d0a8e08cc0c8879c8467080c119871f0f8a1b5418d87c08467008c11982138daa180410988d91075151e300891088f723043b389bf108108ce23d82330c6911ee119838703f2080c13786d503fa11ec1ee83570c660d1c461831b0ed111ee460831b0ecd08ce0fc8203046509be0fb88730f3a026c3ce885501fa0b8c10180750b61080e0fc820310fd084e300885505c617cc432420391121e7432182e304ae080c30085f50b6229d402585cc8407190c3ce8023008e07dc124824303f20e1c0a4835f045a1b7431b82130df21f24019826f0af6080c421831f07ba11ea109c25700462824184855b0ab2243c2a3854d055e080c1b082128be707a42f946e58c6e1b8e159862c8dbf174415f86368dbb005400b88e711d2015a36dc1fb03f2171c15f82b30b5a283c2de438b91ee110a171c0f711120b8c0fc838b0ff6097419887b88717222407b838b14c21e721c5c88904ae03dc17181f706621ec2171c1f703f21e2441c883507161f22137c1f91072092412182e304de20fa06fc0df0a211b560fc887e8da707dc0fc822f0b71190e0fb88728c7f07e40fb822c8c7b18b451785d08ba718fc321835b83f607e415f82b30ba6283c31e42e585ca28b2148c16311f90a2e16281f705220a2c1ad4441897a1102368c7b10eb2163c453460190ca03e442a412181fa0484084800111c513ce11284fc891b1c4404d874e881b06fc0f1418586ca0612059c60309461802043c08703960bbc059440b881605544e1848c87c713cc03143d3881a0f8a0c3c18703c90e761bc822c81ab0f3406a83d286b70b341ce432381a60d6c0fe801c852b0e441ec83cc851b0a3414a894c85930c8c0174245804626d20a9ca631481022e1278a3705160a445238037044e009c12282c90436054c04583fe8d9b03f44c74583921226d210dc431085e086a2bec3dd139911be2378475127d157606783bd0695047e064811f01b9152607e89930afa160c465893b11b600044da45258202149446f414b804e052a2a2ca29135909be2a28549052e157417d826e8d8704244e2435581f2207a01dc03b06aa087a1f2c3e513091b060a281ad11a21ae2255c4ab139511060c784408d73102c0d0815481c3103450980e08d6f097412d87768d370d8c01741218212099c090448f808e1c021fec25d0dcd0bc617881cb011a123c1fe82aa88cb119449f41eb837a04c40f541b18362065a19dc33f067608221d1c25d0745105e052885685cb0ae42e341b985ca06e420b468b848628720c2c185091916ae534821d04d60cf22d4c66506ca17b2156c2ad0b7916863d780fb81f603f43d445198a6214622a7c58b136628120a5c54f029512a61cd82ce84cb02ac13243f5806612a44a742638066098c1fa458981560c52171c25d0a8a1524465854d0aba26b450282e304e115de29f83ce8abf04544a4431d863a0a1c28e40f1872a03c2119c1f70465037e28e895501be157a2b6c9ad09fe09ba2afc55b04dd155e1348a1e80d3094451b4029805201a22a0c0230d71139e4f689b689b714042748510895326cc4f840df81be13a205ac36501691236064811b01b9052e01b8227004e25ac02a83f9029629a202ec02700b90f0e4cc84ff0a6d036606c802e80ef099c1e14035806a01da033c26300cd11ee129899688a7150428840df8a9a037a20fc02313290fd61e983cd020a0d1423d43bb84ba107a1d1c27309ce23fa021c0d900850e4e0ed8864862b099c4d4429993de25ca144c25d10c200044e7423b81fa21ea100c3c9039212320ecc17907c506de35a86b6819b04a40c5896880cb01943cb40b981fa211a032c3230f3100be017888280bb291c113803701160fd2017c7df072621b40f780b91116203c161805d13ca0bf4138855b0476156429788cb0ac2155c2a387050e0e02b44c5806505d20b9c06681b7077600040178453053208041018289055e0c541d1856d0b46146426d89d70222076425443938abe0e4c43c80330fbd0e4e2af899f07261d322afc0b91116203c17e89e50fbe02b43818064883f0bf413889b30b4102e63ef88830f2e02e4427838710da107c414806d133e21e42af8443101d15a601089aa817302e43cb439380561f7a167c26d07ae0f4424483f281731f7c2b4889101fa220c05c8569112203f444182cf10da04242648892859f27944c042478726091c01b8a37059e09fc10e4569910615a44aa89ea8ad315a42bb886d00461e5a2bbc56913ca20a43cb801f0e9a0a4c4cf831d10f22254441830d101e09c42ac88cb08861f7a2b4c05f0f2d153e13484ef806e087c0a58054883f1e5c277886d0a22220c4aa855b083d13be40784ef04d21f7c44188790a9e156446584431051153e1b5882889df13bc4aa855b13d2220a277c79703ee15a444886bd10bd107e20f89c7112513261cd820a890307e40fb822d0b71107e162841f0902279c1cd85890459107e0fb826d083d1206162826d13ce16e4497444d9286082a20fc9e712790fd6523841f146d0e8e18a83a3089a0fd218ec253120d034e069831d06b5110e05289ac87f7063c20984c9088502d625180b487c705544e180e0875f109c18985768667125434d431b805a095c18d8272859f) (q (ReplayFast.packedGroup 6 0x187c043862905d6187406382b70b9d031e03e80870c52064431284a10c3e0bac30e807b0be5021e03e819108fa021c35c80c7092a18940c8849503d204fc2e340c7810e19ac06380eb0c8a01e415e85dc81d7021c03e8627032211f435c80eb027e1722075c47d091e01f431380c70842061c125824902e206ec23240c7810e064423e86b9018e03ac1c0833e81d70644043847d01d5031e043819108fa031c075c63f067d031e2f880870cd6183c202817b00fa189c0c8847d0d7207dc0fc835f018e197419f836f0cc608bc189803d096e143428785750aca157421c83270c060ee41d0813107dd031e043819108fa1ae41bc833e810f06440418087018e0b54320897f021e183c20788eb07f60d7c0758638821f064404380c705aa1904204808311d60fec1af863501d70e0c1b981910cce1094225860b0cb617b432f814502f20c4c0758a2f0c9209ec26f85230ade0554235832681d70a1c31040c78cce125c329408781060dc431c80eb0dba020c1b88086816718bc16a862a810f020c0c788eb06be0db41bf86330bce25fc30281790196064424b862f010e145406e811908e1021e2bc855d03d617ea041c07d0c461b5430c407d832201f423e84990c36080c36a863880fb07340c880830cde031c119866b021e197403e835f06c20d5c137407d810619bc0c880c7039a19ac0c0810f0cba08fc11981f703f201f41e48117016615e428a822d0702047c171407d810619bc0c880c70bde07343358181021e197411f85cd0c9a08cc0fb81f9134e185c15b82af045e08b42ee8645007a0dbc1c0807d04de0b8c043860e822f08cc1dc83c9078a02cc13780cf0695043e0c881cd018e08fc0638191039a08cc0fb81f90739031e04180c70c720dec31f40c78106199c04180c706fa18e2063c0830cde031c33186390706197434d85f0818f0db41ab40a986fa1052043c3630196066c1e940838322129404380a90106190c379820107ee064c06340838152021c16a810f022e1b541e3863b0b9a08041fb844908c606540c985e70c5618c42e8862d0c2218cc0be80cb0812020c214827b028e06a45084117821e06440fe81f90406190432d85cd0796102431a86490cbe0e0c214827b0a960c4c4bf860b028a11ec291852709be15c42348326821f0644209819501d6080c32085d90b9a1b42054c087032202a408782d5022e047410186d50c750476125824303f2173434582350dee1124096811d06d203ac1e8412d848618fc36a8373147d04761dc86350bce18ac318862d0c220f14204827b028e0ebc3194117870618ec37b83f7032618d2087c191094a045a063c10f018d02a60438191094a02a408bc6430de628d408b80c7818e03ac327411783221bcc087c37d0c5d031e2f483570d361942054c087018e28d404380c7015203ac0d186d5021e0d7c1b681170bfa17ac0be840b12fe182208bc407074a179c2fd8633023a05f406483131381043e06380a9010e03ac36a858d0c62068c31d85e70bf618141ab817d08160d8c31940eb86ee0c6a063c0870322080c2ff85e10b9a192421480850c6a0e0c2f6897f02fa0324360860a8153021c36a85f5026e16e2043c19109460734119861b010e18542318201015217dc09b85c68153092c00d8a32810f021c0c881cd094611440ce812d0bca02a40bb80790c1902a60c881ab0bde051c0e6861b02da178c0d680a909060bac3258085032e14cc08b852a815306ac0a385e3035a073411981fd03f202cc2e381370bee04740d885330a6a14c4075853d03ba02a406380cf06ba09ba054c52b0152043a0d5c5e3035a186c0e6823307720f141e4826f0166033c2e381370bee04740d88519022104b60a381cd0322128c2f7861b02da021c2f181ad046605fc04081ab0a56045c1e283c904de033c0594117818e064411981fd03f20d7413780cf019602cc17181c9025a045a0b6c191046607f40fc8427085209bc32583c506ba0bac0b684908357064425180870bc606740d6853311c9021e0c8861b0bde073411981cb0c020bbc4e883c904de02cc0e582ef0322128c34586150c020f240d581f905e2274435d864b010e064425180cf033a051c2ed817f010614ac29988ec8def072c51e46f5856218b2377c6ef0c451bce33384a50ca5196632c89508c37186c251849d0cdd1bc62168459091e24fa336c653094e199232cc66d0cb2127432a466d894e127c33646ef8cd2127c32946dd8c621b560fb81f906fa08b22e6c1fb03f2173209bc13700e11b4615886488d73199433484950ccd02f61258243037a02f2345c2ef0a7d198609a824b003604c4077435783fa07e41ab45a98b52196a32bc37d0b710f1e0fe81f9078e2312321c6430cde127c32b4643894a126432c45ef8bde19ac25386568c43005400c807e8c3719b424c866a8c0306442f784a3093208d433645f980a208ba2f9c2af0c3517be25184a50ca917962ed84a30b9d0d5e1e283568b9b0bac152454b86c617b22a3c42d08b224fa23dc1770d71033606685950d150ece025807e867f18dc31c84950c7502ce05985f885c70b8c2f8431b83fa07dc209833e84df09bc33142e38bca128c2f7426f8cc2128c310423f8c3218dc25186388467199c33284a30c45084e329866709421992101c6690932199a0c8c1f70322080c0fc86d11155) (ReplayFast.packedGroup 6 0x1f400d804b0876013c02a80868113013c2f64087809e176400b8087023201c2043c01b06be013c00a801900fa124c0f0864901760ac432982d50c8101e61b9803480ab07f40fd81af035219a447786128097013c00a801900fa012c267404f83ee07e401a804f0459014e01083a2809f005c00a801900fa0fac038404b802a006403e803509aa199403f85cd0239006e0fb81f9045a00d200cc01700a601c200ac01703ee005400c81f9006a013c16d80790036064432c86ef06fa02a4118858d0765006e23c82db009e01e40258055010e092c00d80f3002e092c00d80890205021e0a7845f0169012e01a80bd006a0b6c00b804b0972033203cc0170166021c26080788167005c01a804d027201ca043c017010e04640f484bd05b6013c01a8073002e012c0aa4087802e0b6c0278035049607f412181f9091e014c0f48087097a11bc03980d103c6058405987d3109216a41318385005d034600b804b00aa09240fd824303f205bc0df82f7055604ca066c04f02a902f600b81f703f208c41f5806e816b10ac208893e816707f40fb834080f304fc0f4404f806a07e4027807902d6057447d807f14560b4c099407f802e07dc0fc807e809f00d400b81f703f2013c03fc04b045d013e00c842d08b2013c00a807e8113049c07a407b8212008c4c440558252134c0c8404f83fa07ec02a40358c6a123c01a804f00f6022425880d100f9022602780890c5d01ee30c862f0c7601ec044c6370dbe18bc0fc82b90c560224371407b893e064425c863900f606840ac860480f7127c0c884b90c7202cc2d384dd0b4615ac22588c70c5602d40ef80bb00f6174205ac17d02fe179c2e8837f123d02ce22280d705be0b842ef81370c5900d6027803500a602cc0e084af11aa123c08b8546816700d4027862f0c7618d42608191093628c431b4053802e04bc05940358c7200d402984b50c6902ce077801680a718e401a804f0c5e051437284c70c69013e31a804f0c6e0b5431582af057a18f2027c2fb03f607e426280b3006a18e422388d70ba2058c15486f4802f171405e804f002e16e2027c0cd009d005e2e281f703f208b400a8017045e014c51780b480ab053420e83fe809f171402a8191009e12e408f40b58b8e16ec15785bc80ab015406a85b7016a16fa094c66d0c450356027841101aa16fa08bc41b0822045a06ac0550b6e013c24f86f10b9502d625385c6810f05940b881e280ab013c02a84c10b890156027848f00aa106c2a385cb010e02d42df40d18822151a066c2d3009d02d602782d300ab01542dd40798836151a02ac01b002a005c00c805500f228b40278459085a07f40fd848f07fe104436d4079809e015422e85bd0b8a02f415785c680ab172c2e2804f03fa07dc02a8419075a0ce41bc85b880ab01e404385bf017a171c02a81f703f217042dc8365019a16cc068855d016a170a068c0cd0b6602f42e380550b8215e428a81850b6204d423840cd80f202f42e38131037a235415e85ac817b1b542dc40878322013c24d85c70b8a195c0434079809e006c00a80170032130c25e82e480ab16bc02a85c5009e04ec26085b907020fc202ac5af009e07f40fc80550506130406640558b5e092c121807901aa01541e64079817a01e40c5804f095e079203cc24b03fa090c0fc813b02520f44068805586ea16e2027c5c9009e04b400a80170da6014402a803d0b8a28bc0bb8079098a131c0ba837d03120d0c200817b055a17a432786070c3e032c1b1817882f704b400a80170da6014402a85c500f20df448f85ba82f306840ec407980f2171a0bbc5c5025a005400b86d300aa170c0fb81f9016b0dbc116407980f204b4369801b0032005400b8a2d00a228bc15985bc80f304b400a80170da6013c02a85c503ee07e4265839d02ee16dc2e4812d002a005c36980510b8202d403c85b482ef04b42d741758826005400b805500a20dec1a140d58496005400b8243003207e406a8323079905b6215842d099d047608e8648825b04b42e241178ba6045c15e82bb0ca9045e2eb81170bb505560a2813382aa04cc32382bf0c9505562eb85db056617520a2c24903f6090c0fc82a50552023417b413783f607e404682aa82670adc15a8654825b04b4240411f8036005400b8019023d04b61c085b8823f1b6c516407d80fa00d431340e182f2038208bc2b906b5043e01b85aa813b063404e40d7892e06e2063c25112dd021e2088440807709ac01d403588ce00d2033c01f00cd020e1208246809f172401ac0830322031c01a8213010e04fc027408783d2020a027c01b002a005c00c85c7094228b201ac1170106047c0c681eb021e07e40278017003607dc116836f01ae08bc025831103f6283c24780870b9610b40e082ef006a05d208fc1170106021c096811f03d104b60878117010607a42ca81f7002a005c0fc813f0bf1047e09f85ca822f043c0fb81f9045e045c2ec810f0096171208bc117010e19a42e68a50823b0adc2ec4117818e1992077c24b003604cc077410f8c6a031c0418191021e165419f410f810e18ec08b8015002e020c087818d00ae01cc2dc41178cc2020a063c083010e063c06386d50c76043e480813f0b71031e041818f010e079c0e086688107020c0c8807d0c4a128430f80c7062103ae0568802818f01f40c886250942)))) (q (q (ReplayFast.packedGroup 6 0x156c063807f010a054408283d106a602a2042c0470fba0c0404287e4818f031c3eb880713f6049a063c253018e03dc4b8831f0d7d031e49083fd12aa156c08f87e500fe0c043ee40ab815603b2054c26b04a60e444a983b1066e0b1a042c085066e0cbc16387c6806b011c01a401587b20d3c14a831907220f644f98253015200541958084811701fc04540c5909a246c3ee40bd8f7a10d43e04049857a19c2009c07f0026012440587930fb6136c440408b84d60226066812e8027012400988688077166401d407d8a0e141428188cb0b35013605280ab10190126024804d00fa1f24288811f12aa156c49487e480fb01243b5404d8092004c3eb404980fe0134024807d04ba02240528857023e02f44fe408984ba0224406407d809a012440184db104d013603f877f0f2a1de403e8536809301fc02680490026097443580898156215c29b40138116004a026c07f00260124045877b0f5a1ea405283030a0214144a080ed0f3e03343d840498026267c410401381be21d406f87d901be004c3c8898d10ce097400c835f149e03dc1c3807100320e4412983e500fe07a4184808901e9004e06f887501be1f6412e8013109200643c880c710b1004e1ee81150202157c239801301a6031447083cf04da159c4ba81c50a7e11d406d84af095604b40a08049009a0cec21186b282631f5407c87d2825f0f74080855f0a7e24d2096c3dd022a04040a140e7909203e442c408b81161f1a01dc22712d6256401d80e6823f02140ea831f01ee135a076c305149503ae05580ea806700cc0764117901625f444040df802e01fc44080df0fb503d6188869481db13e44be40df8aa62092067c0cf0e21036e25689ca81ab1d2406c884a819f03643c540c781f20cc202cc36703ea016205cc69f01da1a82042c25307b6035200bc0b9002e037a02fc30109fe27ea02cc4370866234a01ac25307220f7408a81010d6228e42be81d50832034c0628084802f00d406380590b16156446580b908862034162826d002e09b416282d90195016602c803507ea00cc12b82110b16156446588131372006201ac0c70fba00d402f807f0fc500d601a80c700be1f8c0a480ce80bf01644e3805f0af5031e13b859f00bf156c0008508806b017c01a83bb00b20fd407a805907760fd412b80c700fe098407c885c818f047c1f1403580be0eec02c83f504ae00d44288853109a0e6c52a820b108d00d602f83bb00b20fd4019835f04ae271401a8105068a031c13080fd09522232063c111112d017e06380db0b16156c4aa807f0fba017c2cf40db80b2162c2ad89550fc615ec02fc00100bd031e3e980c70fc2016412b8a550d9a00042cf80cf87361f5c10587dc818f1f4c3f1805904ae15ec00086cd0fc1021608a855f010a15da02cc0db00b20e1c05c86ff00b200bc05c80c704ae0c2413885591196045c067844306a2263440840cf805e033c096411781720c2412b82710ab6255406386bd02521d0a067c98d0fc1031e12b830904e21f5c2ac88cb0886201a05cc2110031016606d815300b21e2c02c82110172045c3a040b98252211c02cc0b900b221c44e38559119616743eb4059805e031c05c80cf00b2163c094812d93061d3a08bc6ff003101664e38559119616742a68561066a156c482805904ae07c407e838f0d9a29344c983ab077e00042278407042a085c14d8349065215bc37084de819f00bc08b8897019e26bc08fc0f910c5045e08b89470ea1031e05c879b0d861daa05cc0c701721f4a063c0b90fae047c05c80c70253251c01740c7805e1c9400f811709c21f840638920823f02e43b5411784ae007c36640b9805e045c4a3812901b6045c4a380b904c1036e10880da822f045c08f40c781ee031a08fc84707760e6c105884c822f045c08f412990de0eec093c07f10d5045e08b8745022e0eec1cd820b0e95047e3c7824f077602ec3ca411d8b4a121208bc01f04ae25742c5898f0ab2046c467411181fa0f8a07ac84d00fe214a079c17302e202bc17c40ef849e0342076c30f07dd037e504855911961dac221877881b71dac00c83090ada035e052877881ab0e444bd40d1858a032a05dc39b0175033e0178871131a1d42044c08910aa075c42240bd861a0c0c447408584da02f4042408983a60e4a042c26d13e623740544067836a044200cc8230032021403387c909920222066c10103a9005600a84608197005449740bd802a116a05dc015139102d600a82cc8167005446f40a9802a093200ec0150039006600c8085128e1cda042c8210efe037c3e4407f802a03b203ec5010ab1019e3e4803300fd00b60cc807c8033019c0428119104600b437486ed005e1dfc2bd87c90fda25740b480cf01b60062033c35f010a046441186e90dda1dfc3e483e100cd02261dd8826810b021440e4087858a0bca042c8230efe0d544d7407f905a15ec017407d84da24d203cc0150a4901564b388f0809f126424e86ac809713fc2c4403584ae282a00dc979088500662a2854f138a02140da851a802f095c14b8542802b005400b8019009a00d200cc1f703f208bc01a4015802a01fc01a4015809e005400d801900fa012c21d816d03f6090c0fc8055054a0aa40b5808d127e121c49540558112021c02a80cb0096006c02780790cbd021e02780190c45015604480150032) (q (ReplayFast.packedGroup 6 0x2c044884c801700143c54009800a1f4c00280170012002c0ac884880171e844ff87a4801304d4004801f0d6a263a004c0b50f4d00160028007818a1d12002c0c50286031400380050e4a09744f88737082e1caa002c70b04ba1c3c135824f0e1a0dac052855b0ab2140c46589b901960014160809e800f123c06287250012001c12e800b00b2271c53b89fc80b3215c074874a801709744ff87650e7a1ccc20b89c6801301b4003820f0d961c6c387870d066e0cbc18480a5058e27fc03c80b1062219ea003c20f063e24b4149824f0012001c13482c504ba083c18f89d5071a27c42ad8905075203fc42b872d014a1ce2004c70f0e3a0c241c7813f08ce002416282dd061e1c7c2358712800f09744f885590e96232c395808f000e25f2004c25d00b61b2436287190e1a1c7438b82fd015a0b0c1c7827709ce156c2b085590016001c00481f3120a140c26c88cb0a5e01ac0508a6705d20b9c086810b08a20ef414f8058818b043c062801312c21f84532892112aa156c13c83090f91043e062878f01ea04e4075c10f04e61564465876b122603ac3be89a10f0904e6127855681a711e41f48140818b03143c78151003e04e2066c78304f1031606280d3029e03d2062c14d018a054c06689ff02a21ffa066c0cd029905664ff86c71055054e06280cd02a61f8a066c0c5003e05444d5882c818b05643cd80b5938e156c482838f058a093c149820f063e0e9c3c6846708d60b74187879c802309a4112821b044a093c13480c5016a08241038011019a0cb20aec9ff0ee905664ff879882ab03fc42c414f803e26ac00c414d829a053a0a9c01f14ca288a0a8c945138d053e3b581030f2a09cc2ac88cb13f61de202ac43100a90536081895e829703ac0cf413f827e09e20a2c095105d04d612e81348287005c3a340e981d603a20a0c395076904fe2bf83a6820b075c082413b8f9e004c3e84139827220ca078c10101e104e64d587f4802b0f7c00a413784d202d209ac25b0fe1040e12c810282671bac3cd412f919a0c52096c0f91445049e1f9801307e1043e12e82590ee5041618384350aaa2492081c25d08fd018e4f189c680bf0e7c031401580060054428402d805a1db200ac003002a212c3c586b504b20f8a02ac42f0441000e001805500be21ba02ac05f0fc2040c02a805f002a041438d84db0e65041601583c31055040e02f87e1020a040c11480710d41040e00a805500be040a082c01500be000c0f6810480970c0c025410580e21a9c03284db1021040e00b87b704762972074c723014e1c82047c72b011e1d42069c0170fb1033e00b887c80bf01c402f40a9802e1dc202fc1030b0e1a1a02ac885002a01c402a80b100be040c339404b809609e202ec0170f5500ee00b8866800700ec001805d00eb005c43d403b933e24b4001807501d227dc342400380ba000c01d80f48007017400a8259002e00ec00c83030a6e160c2ad80030a06266c404403b819e00dc113807112d600ec08280a907f2034c52340f5802e1e42069c23d0439033e02e801701a61e4403a892d01d2033c34240d380ea03f40818686803b00dc140827f021e007202ec88500ba03d403a80d2822f025427540f5933e03d2082ca37047a009c113820d007613ba07ac01501ea0bfc41240f5802a209443a829d04be202a02ec92d128e00543a488750f2628ec481405581fa1e4a00ac0151099010e01780550f2900e6127805c802b223400a88810072010a042c2c914a5010e3ca80fd00860156522886a808720f449988ac802b220402a803900ea010c04283090029021641e87cd12361cea00ac0e9022e021400a40438f0a1f0c021871680ab220401c805501ea089c038824f020a164a02ac0f504d600dc113821f06a6009c1278054823f08941a7826b053213ca08bc583003e1d2a08ac10914b100e64268039111904160548a368073220401c8071020a045408b87850f5a1dcc2b48716822f03f408b8023097624cc3e6411790621fcc05b8756822b08a43504105802e229406387b501ef008c3664039910201c400b8039020a03dc11286a0820b093c013822b05ea082405488768073005c1278105022a089429084fd001e00e41538208822b005c00c87f70f6a1b1c3ad41058b3221da07bc8b70f6a1d6c07e8a2481eb005c43b40ed84a2291c054806881bf008c4e940ab88a602aa06dc01310e1035607c851f1221034e07480d50d0903361658284818f095c49c40c5849e0a2a059c013059d02a6102814a8107089c041408b8042010203fc019106d017e07584e30f95013e357804f06661a6201ac431044500b601583c2802b09743934013802600543a487db005600b43c9884b003e216c0e884e9119601fc08b402d802a037c0458874802b004c06f80150f221d1c016835f006a260c43340358fb2097400f838701ce263a016c0df002600543a3802f0f2200d4424891b0fb10056023839104d60054016877900261c44045878b01d21dac037808507b601fc3ce805f0f2900b61358047072200541358013005a022c3a080a9018a1d143678047041e0cbc19b82c7016502a612c80a8818b260407c8742815301fc3a5402d805e00b4044807f0189022612c895e810b0364342402d84d6021407b83dd0abe00b4044408584d60e441ee89f3008e248427489551196) (ReplayFast.packedGroup 6 0x9c3f7825d001e00740db8a4e804f00340a4801d800a1e62007c00510550036004886f000b001400e800d008a003a002c00d001e001404d87d2803b00143e44019872e0a3416e401180121f5a007c0090fae0016006800504ba03dc0084005801a007400c8005001e097452a802f0b3220741148071004e213426d8804804f0c2405c401980320076006814900230084008800d04ba0cc2008c00d0012144a007c017109200340a4801c801b003c008800d0102001407a85990f35003e007800c80430024410401d801200ea008c0050022003407a8599001f01943bf876b0003097448682730002003c2ac40198012211a008c01101ea00643cd802104d200141148a19068a00243c1879f003a09e200cc00907da00643c740218f161b6436b80310ed500762b08335022a1dba00cc00900e20212008c0050d6e03d401b800d0efe004411480e3004a015c04882730ac61dac3bc850b061202fa008c77f0d6e0194139890d0ab200043b5800f919626e43bc400d80121e3a005c05d0013002400980050016005c004800d002621ea006c005001200342cc8013007100360068017001205541cd820b018e0f8a006c0090026001407a800b8b3200e2004c009019e005c004801900121e4412d87d913e2105c4044009933e0012003c22704a223c419b832f01da01a401b8055010626340138101003a001c1ff8a6907f22464095813d01e2117c0a04007867a044c1ac4005800a00240034005800a0964007874b049e001412a80d10019001600780170e8e0014006826b01de0042002c2750ab6255400480050016277c010400d801e00a412d800c8053008400480050222002a010c00f0e21004600782fd06121cea007c02100120014005801101fa003a008c0eb0012001408c806f0052002c1d0801109920fb2014c02b002e00a43c8402b80520024002800b01fa007c03089550ab6005c498807e805324b4010c009000a002c07d878f07fa1f5a005c0170042002c3a34021801601d40098017001621f40058009000a005c3c8825b002e046407386e680170084005874e8043002c0098751001600240028725021227fc388874b0e8603e40918276801b0974394400b801600343cc400b801a002c004800501b2007c02087e08023046406c843e801b002c0068009000a0044009802b0265004648d802e801b1dac0098009000a04644ff81030021002e004800500160034496886e801b00a4009896310e1002e0048047001a004c005886e801b0034004800502061dac08c8011803e04c44c7400d808e0024002801113fe168451388ae80130034016802104ba0024139855b12aa0914388402d8012014c3a740218e4a0026004805b005a0084035405b8012016c3b587c9008b0c2407e804480b7014c3f0403182120a2402d801704b607bc4e386eb149a29ac2b0800100620cd4486855100ee0c94190834d04fa1152036c1d301a9019e28880a5025d014e029801300ce1d54009805300ce1c7400680f90026014c033871d122225542ad89310e7d019e0298711001a014c3a180230259014e02980590012258c029876a80b3004c3cd402d805a0e22029c0090026018c029802d0fc5014e031802100260e8449089550ab612ec09d85370ffa0c744948800805b09744f8808b0ab2046c0ad400d805a00340048067000900b600b80090e8e0014004800d091a27fc01680590e7100b60808103016201b4016870d0e1e1c5c38582c3014e0c0c03e867b0ce6030416d81a30d0100b628884e9011200b439a80530e6100b628884e900c600b2044c7231006140439d40678026123202cc7130a822172029c30304b6037a016c7290a021d8a006c7410013001402c8089001a01640048005077201cc0ff802d06be1f4c12e802b0116014c13989cf0192060c2ac80dd11961434489851700cd00b60938236801301640028009011e00b2004c09f0a76028c02c80050112005c01081ff0142002405487ef028a13d2004c0090ed902a635a84bb0fcd02861ef82c5061e09b448e8489010e14ec24780a108ee02a43d0889b0fd2006435a80b681431334268843d0819027e00280590112003600681350a3a1444276895509ca156c138802113b2028404f40a984da0a841a7895a801b1e9c3d2800d0ed902863b686b50fdd027e3b68a250fe1022602c8013013e0224002802d94021e8c0168780813f016400289ff002e1e8400c831d128a24a442a408f84ba09643f5408984b6096444f408183de271c1c785590f2a14b43bc4059800a016404081490026040c044808f00c615043e8408f8026018c3fe40899442052c363882681031dac02c802b0f2a0f0c3bf407984a6034a02cc00500b2052400b801300f2018c4ff87f880f3052436389ff0031016602c807902ba02a203cc059000a005c3c889ff004226ac3c3400984ba26ec27a8009122501ae4d5877e80b3001404d876b000a008412e886100d600bc00b809b00b21e6a035c00501361dac006c38f04b6271c2b08335077e1564465802110c200ac0458053001a273c489808103060434085852880b3290c3c840098576165c27b4005800a1d040048005108d003e49089550ab613c42c0820f063e08e2004c00500121f4c009878b003e09740db898e8017093c29084f3044a003c2188209089a047a004c009000a))) (q (q (ReplayFast.packedGroup 5 0x2c433d84c5097e132c259867f0d0219d4341840303a6073c23640018232049c00086aa803b03f408b40098012001200bc4fb1359004604a801f14e202fa004c0090292005a004c011001200840078039049e02ec01940118012251c01040098042002404a801f001e0e6c10582650039003e007800780160044003800500ce015a003c0050022009c0038023008e136c4ca805d13fe00b2013c083002200fc1c7810904ce001401182450a9203f4090806d119201ec02a84f1064a0f0403b80e513f2112c47985908023009c010800700e200441dc8009131a03b404f802e80ab25dc2c24027807e008400380710022009c00283b9128e083c4cf83ed063e285c2a486a901020d1c0444027804e023a008c011001500fe00b80078016001c008c095000a007c13380a1007d001e0038005070e00840038010807702044ca8058802304a40044007815200ec00389ff00f20014005802100220074055809a8077001c00280210076029c28840078152027c0048251091e0ee40348227006e291c1478055134a09442478006815300140a48021013e267c004409f801600ec04f8056802b004c00a40038232000a013c027010a0f542a44007826e001a019c01d00ae00cc01d40a794f2286a050c0a500ad027e1c58a1a8003000405e409b8002216a048c0010f7d023e0008714811700043e04089800222f2042c0010ebd020e000888481030004459407f800222e203ec001118101d600087ba80df000445d406b80021d72032c0011151018e00088a280c30004455405d8002227202dc001102d0166000881880af000440540538002206a025c0010e5d011e0008814808b000445f4041800222c201dc00110e900c600087b2805b000444c402b800222d2014c0010ec1009e000875280430004434401d8002220200bc001109500460008888801f0004443400d80021f6a005c001104900260008748800b1e4c000c009000a004c00087e280130084004800104b60c2406f876a80130044000c0010042097400e80088003000402c80048013003c000c00900c6000400580210f16012c3ca400b801a03d2004c0010042005c002800910ce211c02589ff10d500060008a0300150076011830913a50006005802100020c7c0028253072a0404069899d076e1e741f3878d08ce0414017400b800a004c0048871001600841b5802104ba002442b80a5100d002e0108009003a1ec418680270ab214bc00587ad02ae1dea005c00d0015009e00480cc80431dfc01080050026018c416401d80f20012007c00901b60012006c9ff000b00143f0825d001e00740068027062e293a013c00d000a) (ReplayFast.packedGroup 4 0x160048119000201cc00182ff061601fc021801500dd0006000824f0176267c0104001800200140488065004600ea002c009003e0004016802b000a076c01e80fd003609142b984f101ca14e44798125020e135c07081a50135006e02d801b00c5005e01581db05be04640388007014602bc00b81a7038e06fc0e1848b0126025c344868d0d3a041c0a38457084a14ac08e402d810e14ec046802c8057014c0158061083e022a00bc01703b6030c283850512aa232c4d68063048a00c200bc017005500b608c853b015e071c0e18936804f0464093802703b61a5a000c01f0012020c08c807104da00dc01a859900020c2c0138087054600b2013c027011500b618582fb0232001c043853b09120a840578167038e06fc0e180190166009610c868f0d4600b43494019858a09b412083990031000601b8599023201c4012800700660144017812711d20002017c087054600ba019c599023201c40038099005e049c4738001800203f401981db03d21a5a019c0610ae60112017c493061e14ec24480af0d4a06fc0e186950d2200b60e981b2804f01845228044803f007c010c02100fe154c040402180120464038804d00060bfc03a804101fa017a00fc009023201c42cc800305fe010c03f40038162013400480070cf60c440018493009a)) (q (ReplayFast.packedGroup 3 0x93c05d8009023201cc00182ff00d601fc00e8074800b002408c800100e60014003822f005a00540ed830b0d260a44008822f023201cc00b801b0ced001e00280090002001c00a830b0032004604880590022021200cc009000204640398005000e005418581db058a09b400c801b0cf619d433e80cb05a20a4409386790cee0df404e80490cfd006e05280d7003a012a00cc009000204640398005000e005418581db058a09b40af80cb11ea1a54013869705ae0bb4177804f06fa13f2003c2c504da03cc08c8073000e124c18780870a76122415182a1015e059c0e381bf0386006401283d6802b01f4014801d0115) (ReplayFast.packedGroup 0 0x6800b001e004c0078001000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14272 : (runProg 6 (evenMask 217) (s14272,get4 s14272 0) p14272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h56 h71 h74 h78 h82 h85 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u14 := (R u78 Z671 78)
  have u77 := (R u110 (R u78 (R u74 Z704 74) 78) 110)
  have u80 := (R u110 (R u78 (R u74 Z710 74) 78) 110)
  have u70 := (R u110 (R u78 (R u74 Z715 74) 78) 110)
  have u94 := (R u110 (R u78 (R u74 Z716 74) 78) 110)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s14272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7172 u71 71),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1734 u36 36) u38 38),Z2946,Z4412⟩,⟨⟨(R u27 Z518 27),(R (R (R Z7541 u18 18) u82 82) u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u121 Z2100 121),Z3233,(R Z4782 u8 8)⟩,⟨(R u85 Z1125 85),Z2443,Z3441,(R (R (R Z6370 u18 18) u82 82) u104 104)⟩,⟨(R u27 Z1401 27),Z2692,Z3816,(R (R Z6934 u70 70) u80 80)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z7401 u18 18) u80 80) u82 82),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1815,(R u121 Z2982 121),Z4536⟩,⟨⟨Z644,(R Z7694 u94 94),Z644,Z644⟩,Z2207,Z3276,(R (R (R Z4864 u8 8) u36 36) u56 56)⟩,⟨(R (R Z1224 u8 8) u56 56),Z2547,Z3550,(R (R Z6732 u71 71) u77 77)⟩,⟨Z1513,Z2753,Z3881,(R Z6973 u70 70)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z7487 u80 80),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u101 Z1892 101),Z3100,(R Z4608 u56 56)⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z7816 u104 104),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,Z2276,Z3305,(R Z5771 u36 36)⟩,⟨Z1249,(R Z2592 u82 82),Z3619,(R (R Z6794 u18 18) u82 82)⟩,⟨(R u91 Z1586 91),(R Z2829 u56 56),(R Z4028 u8 8),(R (R Z7015 u70 70) u104 104)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z7519 u18 18) u82 82) u94 94),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u37 Z1970 37),(R u121 Z3143 121),Z4700⟩,⟨(R Z1013 u18 18),Z2388,Z3351,(R (R (R Z6113 u18 18) u71 71) u82 82)⟩,⟨(R u91 Z1380 91),Z2649,Z3694,(R Z6862 u104 104)⟩,⟨Z1631,Z2892,(R Z4240 u56 56),(R (R (R Z7092 u18 18) u71 71) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z7311 u18 18) u77 77) u82 82),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1760,(R u57 Z2952 57),Z4448⟩,⟨⟨(R u91 Z548 91),(R (R (R Z7545 u18 18) u82 82) u104 104),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u44 Z2131 44),Z3245,(R Z4815 u8 8)⟩,⟨Z1158,(R u44 Z2453 44),Z3472,Z6702⟩,⟨(R u91 Z1424 91),Z2698,Z3824,(R (R Z6945 u70 70) u80 80)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z7407 u18 18) u80 80) u82 82),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1854,(R u57 (R u27 Z3015 27) 57),Z4552⟩,⟨⟨Z729,(R Z7745 u104 104),Z729,Z729⟩,(R Z2220 u108 108),(R Z3290 u56 56),(R (R Z4894 u8 8) u56 56)⟩,⟨Z1232,(R Z2565 u18 18),Z3572,(R Z6746 u71 71)⟩,⟨(R u27 Z1554 27),(R (R Z2776 u38 38) u56 56),Z3890,(R (R Z6982 u70 70) u94 94)⟩⟩,⟨⟨⟨Z184,(R (R Z7503 u18 18) u82 82),Z184,Z184⟩,(R u101 Z1898 101),Z3105,(R Z4636 u56 56)⟩,⟨(R u27 Z941 27),(R u110 (R u101 Z2310 101) 110),Z3309,(R Z5955 u70 70)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z2606,Z3635,(R (R (R Z6798 u18 18) u82 82) u104 104)⟩,⟨(R u91 Z1597 91),Z2841,(R Z4044 u8 8),(R (R (R (R Z7068 u18 18) u71 71) u80 80) u82 82)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R (R Z7523 u18 18) u82 82) u104 104),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u101 Z1995 101),Z3160,(R Z4720 u56 56)⟩,⟨(R Z1038 u82 82),Z2406,Z3372,(R (R (R Z6293 u18 18) u80 80) u82 82)⟩,⟨(R u91 Z1384 91),Z2675,Z3753,Z6883⟩,⟨(R (R Z1656 u80 80) u94 94),Z2900,Z4288,(R Z7109 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7317 u18 18) u77 77) u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1765,(R u121 Z2973 121),(R Z4476 u36 36)⟩,⟨⟨Z565,(R (R Z7561 u18 18) u82 82),Z565,Z565⟩,(R u110 Z2160 110),Z3262,(R Z4842 u8 8)⟩,⟨(R Z1170 u21 21),(R (R (R Z2486 u80 80) u104 104) u108 108),Z3510,(R (R (R Z6717 u18 18) u70 70) u82 82)⟩,⟨(R u91 Z1428 91),(R u101 Z2729 101),Z3839,(R (R (R Z6950 u18 18) u70 70) u82 82)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7448 u80 80),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1867 u104 104),(R u121 (R u91 Z3041 91) 121),(R Z4568 u36 36)⟩,⟨⟨(R (R (R Z772 u71 71) u77 77) u80 80),(R Z7771 u104 104),(R (R (R Z772 u71 71) u77 77) u80 80),(R (R (R Z772 u71 71) u77 77) u80 80)⟩,(R u44 Z2227 44),Z3295,(R Z4903 u8 8)⟩,⟨Z1236,Z2578,Z3591,(R Z6774 u77 77)⟩,⟨(R u27 Z1564 27),Z2800,(R Z3992 u8 8),(R Z7000 u70 70)⟩⟩,⟨⟨⟨Z188,(R (R Z7509 u18 18) u82 82),Z188,Z188⟩,(R u101 Z1937 101),(R u57 Z3112 57),Z4656⟩,⟨(R u91 Z971 91),(R u110 Z2366 110),Z3314,(R (R Z6030 u70 70) u71 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2630,Z3645,(R (R Z6804 u18 18) u82 82)⟩,⟨Z1618,Z2855,(R Z4084 u36 36),(R (R Z7080 u71 71) u80 80)⟩⟩,⟨⟨⟨(R (R (R (R Z403 u70 70) u71 71) u80 80) u104 104),(R (R Z7529 u18 18) u82 82),(R (R (R (R Z403 u70 70) u71 71) u80 80) u104 104),(R (R (R (R Z403 u70 70) u71 71) u80 80) u104 104)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u110 Z3187 110),(R Z4734 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z2427,Z3378,(R Z6310 u80 80)⟩,⟨(R u91 Z1389 91),Z2680,Z3776,(R (R Z6892 u70 70) u71 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z2910 u104 104),Z4308,(R Z7116 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7374 u77 77) u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1799,(R u121 Z2977 121),(R Z4516 u36 36)⟩,⟨⟨(R u74 Z593 74),(R Z7652 u104 104),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u44 Z2171 44),Z3268,(R Z4856 u8 8)⟩,⟨Z1201,(R u121 Z2516 121),Z3538,(R Z6727 u70 70)⟩,⟨(R (R Z1496 u77 77) u94 94),(R u101 Z2740 101),Z3866,(R (R (R Z6956 u18 18) u70 70) u82 82)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7460 u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u37 Z1880 37),Z3074,(R Z4584 u36 36)⟩,⟨⟨Z787,(R Z7809 u104 104),Z787,Z787⟩,(R u44 Z2235 44),Z3301,(R Z5342 u36 36)⟩,⟨Z1244,Z2588,Z3603,(R (R Z6782 u80 80) u94 94)⟩,⟨(R u27 Z1572 27),Z2806,(R (R Z4012 u8 8) u36 36),(R Z7008 u70 70)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z7513 u18 18) u82 82) u94 94),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u37 Z1960 37),(R u121 Z3132 121),Z4672⟩,⟨Z1008,(R u110 (R u78 Z2370 78) 110),Z3326,(R (R (R Z6047 u18 18) u70 70) u82 82)⟩,⟨(R (R Z1355 u82 82) u94 94),Z2642,Z3689,Z6847⟩,⟨Z1624,Z2886,(R Z4108 u56 56),(R (R (R Z7086 u18 18) u71 71) u82 82)⟩⟩,⟨⟨⟨(R u78 (R u74 Z497 74) 78),(R (R Z7535 u18 18) u82 82),(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R u110 Z3198 110),(R Z4775 u8 8)⟩,⟨Z1109,Z2434,Z3385,(R Z6348 u80 80)⟩,⟨(R u27 Z1396 27),Z2685,Z3792,(R (R (R (R Z6918 u18 18) u70 70) u77 77) u82 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z2932 121),Z4380,(R Z7143 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z7293 u18 18) u77 77) u80 80) u82 82),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1735 u36 36) u38 38),(R u57 Z2947 57),Z4416⟩,⟨⟨(R u27 Z522 27),(R (R (R Z7542 u18 18) u82 82) u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u121 Z2106 121),Z3234,(R Z4783 u8 8)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u94 94),Z2444,Z3443,(R (R (R Z6371 u18 18) u82 82) u104 104)⟩,⟨(R u27 Z1402 27),Z2693,Z3817,(R (R Z6936 u70 70) u80 80)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z7402 u18 18) u80 80) u82 82),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1817,(R u57 (R u27 Z3003 27) 57),(R Z4540 u56 56)⟩,⟨⟨Z724,(R Z7733 u104 104),Z724,Z724⟩,Z2214,Z3277,(R (R Z4867 u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),Z2553,Z3563,(R (R Z6733 u71 71) u80 80)⟩,⟨Z1515,Z2758,Z3882,(R Z6977 u70 70)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z7488 u80 80),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R u101 Z1894 101),(R Z3101 u108 108),Z4612⟩,⟨⟨(R Z802 u8 8),(R Z7817 u104 104),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u37 Z2291 37),Z3306,Z5829⟩,⟨Z1251,(R Z2593 u82 82),Z3620,(R (R (R Z6795 u18 18) u82 82) u94 94)⟩,⟨(R u91 Z1591 91),(R Z2830 u56 56),(R Z4032 u8 8),(R Z7027 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z7520 u18 18) u82 82) u94 94),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,(R u37 Z1971 37),(R u121 Z3144 121),Z4704⟩,⟨Z1034,Z2389,Z3352,(R (R (R Z6114 u18 18) u71 71) u82 82)⟩,⟨(R u91 Z1381 91),Z2651,Z3696,Z6876⟩,⟨(R (R Z1653 u80 80) u94 94),Z2894,Z4244,(R (R (R Z7093 u18 18) u71 71) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z7312 u18 18) u77 77) u82 82) u104 104),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1761,(R u57 Z2953 57),(R Z4456 u56 56)⟩,⟨⟨(R u91 Z554 91),(R (R Z7557 u18 18) u82 82),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u110 Z2148 110),Z3257,(R Z4827 u8 8)⟩,⟨Z1167,(R u44 Z2454 44),Z3475,(R (R Z6713 u70 70) u71 71)⟩,⟨(R u91 Z1425 91),Z2699,Z3830,(R (R (R Z6947 u18 18) u70 70) u82 82)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z7408 u18 18) u80 80) u82 82),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1860,(R u121 (R u91 Z3029 91) 121),(R Z4556 u36 36)⟩,⟨⟨Z733,(R Z7747 u104 104),Z733,Z733⟩,Z2222,Z3291,(R (R Z4898 u8 8) u56 56)⟩,⟨Z1233,Z2568,Z3574,(R (R (R Z6765 u18 18) u77 77) u82 82)⟩,⟨(R u27 Z1558 27),(R (R Z2777 u38 38) u56 56),Z3891,(R Z6992 u70 70)⟩⟩,⟨⟨⟨Z185,(R (R (R Z7504 u18 18) u82 82) u104 104),Z185,Z185⟩,(R u101 Z1899 101),(R u57 Z3106 57),Z4640⟩,⟨(R u27 Z945 27),(R u101 Z2313 101),Z3310,(R Z5956 u70 70)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2616,Z3641,(R (R Z6801 u18 18) u82 82)⟩,⟨(R u91 Z1598 91),Z2850,(R Z4048 u8 8),(R (R (R Z7074 u71 71) u80 80) u104 104)⟩⟩,⟨⟨⟨Z326,(R (R Z7526 u18 18) u82 82),Z326,Z326⟩,(R u101 Z1996 101),Z3173,Z4724⟩,⟨(R Z1041 u82 82),Z2414,Z3373,(R (R (R Z6294 u18 18) u80 80) u82 82)⟩,⟨(R u91 Z1385 91),Z2677,Z3756,(R (R (R (R Z6887 u18 18) u70 70) u71 71) u82 82)⟩,⟨(R Z1657 u80 80),Z2903,Z4292,(R Z7113 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7318 u18 18) u77 77) u82 82),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1786 u36 36),(R u121 Z2974 121),(R Z4500 u56 56)⟩,⟨⟨(R u44 Z572 44),(R (R Z7562 u18 18) u82 82),(R u44 Z572 44),(R u44 Z572 44)⟩,(R u110 (R u74 Z2161 74) 110),Z3264,(R (R Z4849 u8 8) u36 36)⟩,⟨(R u85 Z1175 85),(R u57 Z2490 57),Z3512,(R (R Z6720 u70 70) u94 94)⟩,⟨(R u91 Z1429 91),(R u101 Z2734 101),Z3854,(R (R (R (R Z6951 u18 18) u70 70) u82 82) u104 104)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7451 u80 80),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1868 u108 108),(R u44 Z3066 44),(R Z4572 u36 36)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z7773 u104 104),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u44 Z2229 44),Z3298,(R Z5013 u36 36)⟩,⟨Z1241,Z2579,Z3593,(R Z6776 u77 77)⟩,⟨(R u27 Z1566 27),Z2802,(R Z3996 u8 8),(R (R Z7001 u70 70) u104 104)⟩⟩,⟨⟨⟨Z189,(R (R Z7510 u18 18) u82 82),Z189,Z189⟩,(R u110 (R u101 Z1939 101) 110),(R u57 Z3116 57),(R Z4660 u56 56)⟩,⟨(R u91 Z977 91),(R u110 Z2367 110),Z3315,(R (R Z6038 u70 70) u77 77)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2632,Z3651,(R Z6821 u104 104)⟩,⟨Z1620,Z2856,Z4088,(R (R (R Z7083 u18 18) u71 71) u82 82)⟩⟩,⟨⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),(R (R Z7530 u18 18) u82 82),(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R u110 Z3192 110),(R Z4769 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z2429,Z3380,(R Z6330 u80 80)⟩,⟨(R u91 Z1392 91),Z2681,Z3780,(R (R Z6896 u70 70) u71 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z2911 u104 104),Z4328,(R Z7132 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7376 u77 77) u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1812,(R u121 Z2978 121),Z4520⟩,⟨⟨(R u74 Z605 74),Z7657,(R u74 Z605 74),(R u74 Z605 74)⟩,(R u44 Z2172 44),Z3270,(R Z4857 u8 8)⟩,⟨Z1202,(R u121 Z2523 121),Z3539,(R Z6728 u70 70)⟩,⟨Z1501,(R u101 (R u85 Z2742 85) 101),Z3868,(R (R (R Z6957 u18 18) u70 70) u82 82)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7467 u80 80) u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u37 Z1888 37) u38 38),Z3089,(R Z4588 u36 36)⟩,⟨⟨Z796,(R Z7811 u104 104),Z796,Z796⟩,(R u44 Z2236 44),Z3302,Z5529⟩,⟨Z1245,(R Z2589 u82 82),Z3613,(R Z6788 u80 80)⟩,⟨(R u91 Z1580 91),Z2821,(R Z4016 u8 8),(R (R Z7011 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R (R Z7514 u18 18) u82 82) u94 94) u104 104),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u37 Z1961 37),(R u121 Z3136 121),(R Z4680 u56 56)⟩,⟨Z1009,(R u110 (R u78 Z2371 78) 110),Z3327,(R Z6066 u70 70)⟩,⟨(R u27 Z1377 27),Z2644,Z3690,Z6851⟩,⟨Z1626,Z2887,Z4112,(R (R (R (R Z7087 u18 18) u71 71) u82 82) u104 104)⟩⟩,⟨⟨⟨(R u78 (R u74 Z498 74) 78),(R (R Z7536 u18 18) u82 82),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,(R u57 Z2067 57),(R u110 Z3201 110),(R Z4777 u8 8)⟩,⟨Z1110,Z2435,Z3386,(R (R Z6354 u18 18) u82 82)⟩,⟨(R u27 Z1398 27),Z2687,Z3799,(R (R Z6922 u70 70) u77 77)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z2936 121),(R Z4384 u36 36),(R Z7144 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7308 u18 18) u77 77) u82 82),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1752,(R u57 Z2950 57),(R Z4432 u36 36)⟩,⟨⟨(R u27 Z531 27),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u27 Z531 27),(R u27 Z531 27)⟩,Z2112,Z3237,(R (R Z4795 u8 8) u56 56)⟩,⟨Z1148,Z2445,Z3469,(R (R Z6385 u18 18) u82 82)⟩,⟨(R u27 Z1403 27),Z2695,Z3820,(R (R Z6941 u70 70) u80 80)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R (R Z7403 u18 18) u80 80) u82 82) u104 104),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1847,(R u57 (R u27 Z3012 27) 57),Z4544⟩,⟨⟨Z726,Z7736,Z726,Z726⟩,(R Z2217 u108 108),Z3280,(R Z4888 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),Z2558,Z3564,(R (R (R Z6734 u18 18) u71 71) u82 82)⟩,⟨(R Z1526 u14 14),Z2771,Z3883,(R Z6979 u70 70)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z7501 u18 18) u82 82) u94 94),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u101 Z1895 101),(R Z3102 u108 108),Z4616⟩,⟨(R u85 (R u65 Z875 65) 85),(R u110 (R u101 Z2304 101) 110),Z3307,(R Z5953 u70 70)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2594,Z3632,(R (R Z6796 u18 18) u82 82)⟩,⟨(R u91 Z1592 91),Z2837,(R (R Z4036 u8 8) u56 56),(R Z7033 u70 70)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R (R Z7521 u18 18) u82 82) u94 94),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u37 Z1973 37),Z3155,(R Z4712 u56 56)⟩,⟨Z1035,Z2392,Z3353,(R Z6158 u71 71)⟩,⟨(R u91 Z1382 91),Z2662,Z3750,Z6881⟩,⟨(R Z1654 u94 94),Z2896,Z4272,(R (R (R Z7094 u18 18) u71 71) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z7315 u18 18) u77 77) u82 82),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1762,(R u57 Z2955 57),Z4460⟩,⟨⟨(R u91 Z557 91),(R (R Z7558 u18 18) u82 82),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u110 (R u74 Z2150 74) 110),Z3259,(R Z4838 u8 8)⟩,⟨Z1168,Z2455,Z3508,(R (R Z6715 u70 70) u77 77)⟩,⟨(R u91 Z1426 91),Z2700,Z3833,(R (R (R (R Z6948 u18 18) u70 70) u82 82) u94 94)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z7409 u18 18) u80 80) u82 82),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1865 u104 104) u108 108),(R u121 (R u91 Z3038 91) 121),(R Z4560 u36 36)⟩,⟨⟨Z739,Z7759,Z739,Z739⟩,(R u44 Z2224 44),Z3293,(R Z4901 u8 8)⟩,⟨Z1234,Z2570,Z3575,(R (R Z6768 u77 77) u94 94)⟩,⟨(R u27 Z1559 27),Z2790,(R Z3976 u8 8),(R Z6996 u70 70)⟩⟩,⟨⟨⟨Z186,(R (R Z7507 u18 18) u82 82),Z186,Z186⟩,(R u101 (R Z1904 u69 69) 101),(R u57 Z3110 57),Z4644⟩,⟨(R u27 Z953 27),(R u101 Z2316 101),Z3311,(R Z5970 u80 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2618,Z3642,(R (R Z6802 u18 18) u82 82)⟩,⟨Z1606,Z2853,Z4064,(R (R Z7077 u71 71) u80 80)⟩⟩,⟨⟨⟨(R (R (R (R Z401 u70 70) u71 71) u80 80) u104 104),(R (R Z7527 u18 18) u82 82),(R (R (R (R Z401 u70 70) u71 71) u80 80) u104 104),(R (R (R (R Z401 u70 70) u71 71) u80 80) u104 104)⟩,(R u101 Z1998 101),(R Z3181 u46 46),Z4728⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2415,Z3375,(R (R (R Z6295 u18 18) u80 80) u82 82)⟩,⟨(R u91 Z1387 91),Z2678,Z3767,(R (R Z6889 u70 70) u71 71)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z2908 u104 104),(R Z4300 u56 56),(R Z7114 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7335 u77 77) u104 104),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1787 u36 36),(R u121 Z2975 121),Z4504⟩,⟨⟨(R u44 Z583 44),(R (R Z7563 u18 18) u82 82),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u110 (R u74 Z2162 74) 110),Z3265,(R Z4852 u8 8)⟩,⟨(R u85 Z1178 85),(R u57 Z2493 57),Z3515,(R (R Z6723 u70 70) u104 104)⟩,⟨(R u91 Z1430 91),(R u101 (R u85 Z2736 85) 101),Z3859,(R (R (R Z6954 u18 18) u70 70) u82 82)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7452 u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1869 u104 104) u108 108),(R u44 Z3069 44),(R (R Z4576 u36 36) u56 56)⟩,⟨⟨(R (R (R Z774 u71 71) u77 77) u80 80),(R Z7775 u104 104),(R (R (R Z774 u71 71) u77 77) u80 80),(R (R (R Z774 u71 71) u77 77) u80 80)⟩,(R u44 Z2230 44),Z3299,(R Z5014 u36 36)⟩,⟨Z1242,Z2581,Z3594,(R Z6777 u77 77)⟩,⟨(R u27 Z1570 27),Z2803,(R Z4000 u8 8),(R Z7004 u70 70)⟩⟩,⟨⟨⟨Z190,(R (R Z7511 u18 18) u82 82),Z190,Z190⟩,Z1958,(R u57 Z3117 57),Z4664⟩,⟨(R u91 Z980 91),(R u110 (R u78 Z2368 78) 110),Z3316,(R (R Z6042 u70 70) u80 80)⟩,⟨(R Z1330 u10 10),Z2639,Z3661,(R Z6837 u94 94)⟩,⟨Z1621,Z2857,Z4092,(R (R (R (R Z7084 u18 18) u71 71) u82 82) u94 94)⟩⟩,⟨⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z7531 u18 18) u82 82) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3195,(R Z4773 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2430,Z3382,(R Z6342 u80 80)⟩,⟨(R u91 Z1393 91),Z2683,Z3784,(R (R Z6898 u70 70) u71 71)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u57 Z2929 57),(R Z4332 u36 36),(R Z7135 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z7399 u18 18) u80 80) u82 82),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1813,(R u121 Z2979 121),Z4524⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z7662 u104 104),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u44 Z2175 44),Z3271,(R Z4858 u8 8)⟩,⟨Z1203,(R u121 Z2529 121),Z3540,(R Z6729 u70 70)⟩,⟨Z1504,(R u101 (R u85 Z2745 85) 101),Z3874,(R (R (R Z6958 u18 18) u70 70) u82 82)⟩⟩,⟨⟨⟨Z141,(R Z7479 u80 80),Z141,Z141⟩,(R u101 Z1889 101),Z3096,Z4592⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z7812 u104 104),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,(R u44 Z2239 44),Z3303,(R Z5761 u36 36)⟩,⟨Z1246,(R Z2590 u82 82),Z3615,(R Z6790 u80 80)⟩,⟨(R u91 Z1584 91),Z2824,(R Z4020 u8 8),(R (R Z7012 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z7517 u18 18) u82 82) u94 94),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u37 Z1962 37),(R u121 Z3137 121),Z4688⟩,⟨(R Z1011 u18 18),(R u110 Z2376 110),Z3339,(R Z6094 u70 70)⟩,⟨(R u91 Z1378 91),Z2646,Z3691,(R Z6858 u104 104)⟩,⟨Z1627,Z2889,Z4116,(R (R (R Z7090 u18 18) u71 71) u82 82)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R Z7537 u18 18) u82 82),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u57 Z2070 57),Z3211,(R (R Z4780 u8 8) u56 56)⟩,⟨Z1111,(R u44 Z2440 44),Z3388,(R (R (R Z6358 u18 18) u82 82) u94 94)⟩,⟨(R u27 Z1399 27),Z2690,Z3810,(R (R Z6927 u70 70) u77 77)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),Z4400,(R Z7165 u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z7310 u18 18) u77 77) u82 82),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1759,(R u57 Z2951 57),Z4444⟩,⟨⟨(R u91 Z544 91),(R (R (R Z7544 u18 18) u82 82) u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,Z2117,Z3240,(R (R Z4809 u8 8) u56 56)⟩,⟨Z1154,(R u44 Z2452 44),Z3470,(R (R Z6387 u18 18) u82 82)⟩,⟨(R u91 Z1421 91),Z2696,Z3823,(R (R Z6943 u70 70) u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z7406 u18 18) u80 80) u82 82),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1848,(R u57 (R u27 Z3014 27) 57),Z4548⟩,⟨⟨Z728,Z7740,Z728,Z728⟩,(R Z2219 u108 108),Z3283,(R (R Z4890 u8 8) u56 56)⟩,⟨Z1230,(R Z2563 u18 18),Z3568,(R Z6743 u71 71)⟩,⟨Z1553,(R (R Z2774 u38 38) u56 56),Z3886,(R Z6980 u70 70)⟩⟩,⟨⟨⟨Z176,(R (R Z7502 u18 18) u82 82),Z176,Z176⟩,(R u101 Z1896 101),(R Z3103 u108 108),Z4624⟩,⟨Z936,(R u110 (R u101 Z2307 101) 110),Z3308,(R Z5954 u70 70)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2600,Z3633,(R (R Z6797 u18 18) u82 82)⟩,⟨(R u91 Z1596 91),Z2839,(R Z4040 u8 8),(R (R (R Z7060 u71 71) u77 77) u104 104)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z7522 u18 18) u82 82),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u37 Z1974 37),Z3158,(R Z4716 u56 56)⟩,⟨(R Z1037 u82 82),Z2404,Z3359,(R (R (R Z6238 u18 18) u77 77) u82 82)⟩,⟨(R u91 Z1383 91),(R (R Z2668 u36 36) u56 56),Z3752,Z6882⟩,⟨(R (R Z1655 u80 80) u94 94),Z2898,(R Z4276 u36 36),(R Z7108 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7316 u18 18) u77 77) u82 82),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1763,(R u57 Z2956 57),Z4464⟩,⟨⟨Z560,(R (R Z7560 u18 18) u82 82),Z560,Z560⟩,(R u74 Z2152 74),Z3260,(R (R Z4839 u8 8) u36 36)⟩,⟨(R Z1169 u21 21),(R u110 Z2464 110),Z3509,(R (R Z6716 u70 70) u80 80)⟩,⟨(R u91 Z1427 91),(R u37 Z2703 37),Z3835,(R (R (R Z6949 u18 18) u70 70) u82 82)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7431 u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1866 u104 104) u108 108),(R u121 (R u91 Z3040 91) 121),(R Z4564 u36 36)⟩,⟨⟨(R (R (R Z771 u71 71) u77 77) u80 80),Z7766,(R (R (R Z771 u71 71) u77 77) u80 80),(R (R (R Z771 u71 71) u77 77) u80 80)⟩,(R u44 Z2226 44),Z3294,(R Z4902 u8 8)⟩,⟨Z1235,Z2573,Z3577,(R (R Z6771 u77 77) u104 104)⟩,⟨(R u27 Z1560 27),Z2799,(R Z3988 u8 8),(R Z6998 u70 70)⟩⟩,⟨⟨⟨Z187,(R (R Z7508 u18 18) u82 82),Z187,Z187⟩,(R u110 (R u101 Z1936 101) 110),(R u57 Z3111 57),Z4652⟩,⟨(R u27 Z954 27),(R u110 (R u78 Z2365 78) 110),Z3312,(R (R Z5976 u18 18) u82 82)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2626,Z3644,(R (R Z6803 u18 18) u82 82)⟩,⟨Z1614,Z2854,Z4080,(R (R Z7079 u71 71) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),(R (R Z7528 u18 18) u82 82),(R (R (R Z402 u70 70) u71 71) u104 104),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),Z3186,Z4732⟩,⟨(R u85 (R Z1091 u69 69) 85),Z2418,Z3376,(R (R Z6306 u80 80) u94 94)⟩,⟨(R u91 Z1388 91),Z2679,Z3775,(R (R Z6891 u70 70) u71 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z2909 u104 104),Z4304,(R Z7115 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7354 u77 77) u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1788 u36 36),(R u121 Z2976 121),Z4508⟩,⟨⟨(R u44 Z584 44),(R (R Z7564 u18 18) u82 82),(R u44 Z584 44),(R u44 Z584 44)⟩,Z2170,Z3267,(R (R Z4855 u8 8) u56 56)⟩,⟨(R Z1199 u71 71),Z2511,Z3536,(R Z6726 u70 70)⟩,⟨(R Z1469 u21 21),(R u101 Z2738 101),Z3861,(R (R (R Z6955 u18 18) u70 70) u82 82)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7453 u80 80) u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1870 u104 104) u108 108),(R u44 Z3072 44),(R Z4580 u36 36)⟩,⟨⟨Z784,Z7789,Z784,Z784⟩,(R u44 Z2233 44),Z3300,(R Z5018 u36 36)⟩,⟨Z1243,Z2584,Z3596,(R (R (R Z6779 u18 18) u80 80) u82 82)⟩,⟨(R u27 Z1571 27),Z2804,(R Z4008 u8 8),(R Z7006 u70 70)⟩⟩,⟨⟨⟨Z191,(R (R (R Z7512 u18 18) u82 82) u94 94),Z191,Z191⟩,(R u37 Z1959 37),(R u57 Z3118 57),Z4668⟩,⟨Z985,(R u110 Z2369 110),Z3322,(R (R (R Z6045 u18 18) u70 70) u82 82)⟩,⟨(R (R Z1331 u10 10) u18 18),Z2641,Z3663,Z6843⟩,⟨Z1622,Z2858,Z4096,(R (R (R Z7085 u18 18) u71 71) u82 82)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z7534 u18 18) u82 82),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),(R u110 Z3196 110),(R (R Z4774 u8 8) u36 36)⟩,⟨Z1095,Z2432,Z3384,(R Z6346 u80 80)⟩,⟨(R u27 Z1395 27),Z2684,Z3786,(R (R Z6899 u70 70) u71 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z2931 121),Z4360,(R Z7140 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z7400 u18 18) u80 80) u82 82) u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1814,(R u121 Z2980 121),Z4528⟩,⟨⟨(R Z640 u14 14),Z7680,(R Z640 u14 14),(R Z640 u14 14)⟩,(R u44 Z2177 44),Z3274,(R (R Z4861 u8 8) u36 36)⟩,⟨Z1206,Z2541,Z3546,(R Z6730 u70 70)⟩,⟨Z1507,(R u101 (R u85 Z2746 85) 101),Z3875,(R Z6972 u70 70)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z7482 u80 80),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u101 Z1890 101),(R Z3099 u108 108),Z4596⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z7814 u104 104),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,(R u44 Z2242 44),Z3304,(R Z5765 u36 36)⟩,⟨Z1247,(R Z2591 u82 82),Z3616,(R Z6791 u80 80)⟩,⟨(R u91 Z1585 91),(R Z2827 u56 56),(R Z4024 u8 8),(R (R Z7013 u70 70) u104 104)⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z7518 u18 18) u82 82) u94 94),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,(R u37 Z1969 37),(R u121 Z3138 121),(R Z4696 u56 56)⟩,⟨(R Z1012 u18 18),Z2382,Z3341,(R (R Z6110 u71 71) u80 80)⟩,⟨(R u91 Z1379 91),Z2647,Z3692,(R Z6860 u104 104)⟩,⟨Z1629,Z2890,(R Z4216 u36 36),(R (R (R Z7091 u18 18) u71 71) u82 82)⟩⟩,⟨⟨⟨(R u74 Z509 74),(R (R Z7538 u18 18) u82 82),(R u74 Z509 74),(R u74 Z509 74)⟩,(R u121 Z2093 121),Z3219,(R Z4781 u8 8)⟩,⟨Z1115,(R u44 Z2442 44),Z3390,(R (R (R Z6369 u18 18) u82 82) u104 104)⟩,⟨(R u27 Z1400 27),Z2691,Z3811,(R (R (R (R Z6932 u18 18) u70 70) u80 80) u82 82)⟩,⟨Z1712,(R u121 Z2945 121),(R Z4408 u56 56),(R Z7170 u71 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14272 ok14272)
