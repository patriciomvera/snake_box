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
private def s14284 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 129757942218856) (lf 57349) (lf 57349)) (lf 3825541145) (lf 16443547861) (lf 1080990367291850816)) (node (lf 10805715085) (lf 9445602264933327044768) (lf 3162371) (lf 573491)) (node (lf 1319069) (lf 8255135771) (lf 3457381) (lf 693631314737446924)) (node (lf 12483674274) (lf 66527500754985) (lf 9150548914451132366872) (lf 84669777969178))) (node (node (node (lf 4630618117) (lf 1044942872669372484) (lf 4630618117) (lf 4630618117)) (lf 9224227824150620029082) (lf 1121531563521933496) (lf 1080987070233313366)) (node (lf 810733705035399300) (lf 128106595131529) (lf 3277083) (lf 2023534)) (node (lf 1318945) (lf 1843297) (lf 3252619) (lf 9396011020)) (node (lf 130304812884109) (lf 1941613) (lf 900815594528817196) (lf 846764698258341920))) (node (node (node (lf 1188963496369373188) (lf 7382745168) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 68723570745373) (lf 17249050861) (lf 98415418392584)) (node (lf 10268893321) (lf 14430150867) (lf 3350935) (lf 630578719320277000)) (node (lf 123708011454617) (lf 126459139874978) (lf 109964048859200) (lf 1062926485121712140)) (node (lf 132503030849705) (lf 1648386740300103782) (lf 1080987067414741036) (lf 129754184122416))) (node (node (lf 1155085) (lf 17114325167) (lf 70927023808609) (lf 10737836064)) (node (lf 102265051635858) (lf 16510541974) (lf 3178833) (lf 9127706632)) (node (lf 10920940896786378440712) (lf 1099008066820260036) (lf 136355549151352) (lf 10335338522)) (node (lf 93696104730989123072213014) (lf 2056439) (lf 9298023806540972556346) (lf 13154238532)))) (node (node (node (node (lf 548883) (lf 17180917870) (lf 548883) (lf 548883)) (lf 16711622837) (lf 991351) (lf 1008923977697722454)) (node (lf 11879587985) (lf 1613893) (lf 3178761) (lf 974928)) (node (lf 12684861581) (lf 16980385949) (lf 3309929) (lf 7231844329804901122060)) (node (lf 59926672416781) (lf 128108608659657) (lf 900812294920142876) (lf 107762877497376))) (node (node (node (lf 1155205) (lf 107758448410692) (lf 1155205) (lf 1155205)) (lf 68723839311931) (lf 17114833147) (lf 1117024664016584800)) (node (lf 954862087519223940) (lf 15570903176) (lf 3277089) (lf 107764152909892)) (node (lf 10625756950164884652056) (lf 70925010329681) (lf 3375485) (lf 140746884644876)) (node (lf 61027123601455) (lf 1639378441399517228) (lf 7084387488397454164012) (lf 87967239110688))) (node (node (node (lf 110511187370117) (lf 140746079191120) (lf 110511187370117) (lf 110511187370117)) (lf 139101174472885) (lf 16980484285) (lf 12013633548)) (node (lf 12416393353) (lf 5704933445) (lf 3227973) (lf 693629114774667272)) (node (lf 1306097771362959395) (lf 64328745918533) (lf 1035933477075992640) (lf 1062926485121794060)) (node (lf 7084346957107568115856) (lf 132507057856689) (lf 7084387492795500675124) (lf 12617039932))) (node (node (lf 9887652997285959254020) (lf 70922862567473) (lf 70926620958785) (lf 846775146974248992)) (node (lf 33537051025421) (lf 8120967255) (lf 3293521) (lf 846751501434454024)) (node (lf 101716705222793) (lf 61029942616135) (lf 7895963151853741735960) (lf 10335666202)) (node (lf 1515671) (lf 9224480056518695862450) (lf 7896161332227578953792) (lf 15570108486)))) (node (node (node (node (lf 1335429) (lf 96763332050992) (lf 1335429) (lf 1335429)) (lf 12416524441) (lf 2089207) (lf 136355549610104)) (node (lf 97317584773257) (lf 11953940565910645915652) (lf 3178765) (lf 15570108467)) (node (lf 1302559) (lf 16913268892) (lf 3309933) (lf 8560009903114404757516)) (node (lf 11879686285) (lf 132506789388457) (lf 1117024659453181980) (lf 127554087092256))) (node (node (node (lf 2617319431) (lf 127550328799302) (lf 2617319431) (lf 2617319431)) (lf 68723570860077) (lf 2072701) (lf 1144050660901109880)) (node (lf 14429642899) (lf 22549364817) (lf 3408169) (lf 135805524607046)) (node (lf 88521357631641) (lf 6510223393) (lf 105562780467211) (lf 846753700457709580)) (node (lf 12819243183) (lf 138554573168868) (lf 1026930677746794540) (lf 1153009474127659040))) (node (node (lf 6198790635083801870468) (lf 4362592303) (lf 140754603163894) (lf 135799081844748)) (node (lf 50031738740763) (lf 14295916741) (lf 3211591) (lf 96766150443016)) (node (lf 2751782947) (lf 128108474425541) (lf 117661167124566) (lf 1152998479011627020)) (node (lf 8855301943827497287824) (lf 132506990739632) (lf 8265006135112823734324) (lf 129754989428796))) (node (node (lf 94568470151309) (lf 106115691323553) (lf 141304224555201) (lf 1112518861070893088)) (node (lf 10805813403) (lf 6510256153) (lf 3359067) (lf 8560172030501967134728)) (node (lf 1044936280432255142) (lf 108203214755541699262988326) (lf 9150359763266782461976) (lf 846761398649716762)) (node (lf 1466519) (lf 7852564565) (lf 8265105220901695832128) (lf 770128)))) (node (node (node (node (lf 89070240841860) (lf 882808888440160316) (lf 89070240841860) (lf 89070240841860)) (lf 12819341499) (lf 113643749955258445950943288) (lf 1080981572540874836)) (node (lf 1269907) (lf 125358554259588) (lf 3293453) (lf 15839158380)) (node (lf 12819112095) (lf 12913153249393756520478) (lf 3359091) (lf 103363488743436)) (node (lf 15906218125) (lf 9150666052579048063176) (lf 131954818482216) (lf 792721500716531744))) (node (node (node (lf 10134560903) (lf 129749620604998) (lf 10134560903) (lf 10134560903)) (lf 35738221912093) (lf 141304224768237) (lf 12013600776)) (node (lf 2214797335) (lf 22549364817) (lf 3309873) (lf 140754065293392)) (node (lf 123708011454623) (lf 6913040483) (lf 864783497096069160) (lf 882782499087351820)) (node (lf 35737416605737) (lf 138554371768492) (lf 7896161321232462676012) (lf 11811733552))) (node (node (lf 7379454317793767399558) (lf 17114341567) (lf 2105473) (lf 806232304564568090)) (node (lf 102815008792731) (lf 5839151175) (lf 3342663) (lf 9127460872)) (node (lf 8486285992611741450374) (lf 134706081079493) (lf 136352864796792) (lf 8560009910810986151962)) (node (lf 1466531) (lf 2023669) (lf 9298167918430513791028) (lf 13153992772))) (node (node (lf 1302673) (lf 7121298999747529801888) (lf 9482770506747171700928) (lf 12617932860)) (node (lf 10537361549) (lf 1549304248956256280) (lf 3277151) (lf 1152996279988125704)) (node (lf 102266259734690) (lf 135255501365414) (lf 8265096191712208519192) (lf 1062934181703106586)) (node (lf 2023575) (lf 16712114357) (lf 8486511185782886891584) (lf 17180917840))))) (node (node (node (node (node (lf 155653) (lf 15570157672) (lf 155653) (lf 155653)) (lf 8120639529) (lf 16443547829) (lf 1117024661869101120)) (node (lf 11879456909) (lf 9445602263833815416992) (lf 3252619) (lf 2023494)) (node (lf 103914654638221) (lf 12765696389844703002650) (lf 3359079) (lf 8559982881516640485388)) (node (lf 1417261) (lf 66527500738601) (lf 9150593950447406153752) (lf 1153006175592775706))) (node (node (node (lf 9463472261) (lf 1062957271447289924) (lf 9463472261) (lf 9463472261)) (lf 1548349) (lf 1153058410315186360) (lf 9150593984532266614870)) (node (lf 954848893111255172) (lf 15570903236) (lf 3178785) (lf 1112518862949941308)) (node (lf 53328528793629) (lf 6510338129) (lf 3375481) (lf 127552744914956)) (node (lf 1062952877965025420) (lf 68726792429613) (lf 6862999537914772619308) (lf 882793493264105504))) (node (node (node (lf 1188972292462395396) (lf 140746079060048) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 95509714830349899919622172) (lf 17249050813) (lf 806232303625043980)) (node (lf 88520954929289) (lf 14430134419) (lf 3547567) (lf 630578720930889736)) (node (lf 123708011454609) (lf 1876069) (lf 954868683783176256) (lf 76973196492812)) (node (lf 106114751766673) (lf 1648378493627318318) (lf 1117024660526923820) (lf 11812061232))) (node (node (lf 1206980094170578948) (lf 17114325151) (lf 70927023808577) (lf 12013797408)) (node (lf 1286173) (lf 6510272597) (lf 3211601) (lf 140746616209416)) (node (lf 97318121824393) (lf 1099008067021611204) (lf 138554572406908) (lf 10335420442)) (node (lf 1515699) (lf 2023651) (lf 9298167921729048674362) (lf 140750642741316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 882802288686039088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12953526441) (lf 1040503) (lf 131955758268502)) (node (lf 88520417976457) (lf 1459221260487139394) (lf 3211529) (lf 2023504)) (node (lf 1286285) (lf 16913268948) (lf 3178861) (lf 720652910891106316)) (node (lf 59927477723149) (lf 132506789404873) (lf 900825489059872796) (lf 10737991712))) (node (node (node (lf 13221601413) (lf 1062957271447371844) (lf 13221601413) (lf 13221601413)) (lf 33539064504365) (lf 16980598971) (lf 1135039062526099552)) (node (lf 954862087519273092) (lf 127556839309448) (lf 3326241) (lf 16576544838)) (node (lf 10625756967207516225564) (lf 53332689952801) (lf 3416479) (lf 7231916387398939181068)) (node (lf 1360121175547961382) (lf 132507057823917) (lf 9297996777246626889772) (lf 1044923081460154400))) (node (node (lf 110512261111941) (lf 139100905971885) (lf 2089087) (lf 9396215820)) (node (lf 101715631349897) (lf 7852433477) (lf 3293509) (lf 8707556831907562078216)) (node (lf 1368227) (lf 13134604257418583777378) (lf 131954281414720) (lf 76973196574732)) (node (lf 8855301943827497320616) (lf 141303419347121) (lf 8264979113515059462196) (lf 12617121852))) (node (node (lf 774704907479523460) (lf 70922862567457) (lf 14167680482238421270592) (lf 98417028677664)) (node (lf 33537319477261) (lf 6510272537) (lf 3342673) (lf 8707709954294892953608)) (node (lf 128105521225897) (lf 61029808365639) (lf 9150341748868272947224) (lf 792718201510559770)) (node (lf 2023609) (lf 8389599349) (lf 8265096213702441074752) (lf 15838576710)))) (node (node (node (node (lf 1204359) (lf 96763332132912) (lf 1204359) (lf 1204359)) (lf 16711622825) (lf 2023655) (lf 138554572865660)) (node (lf 792721505079361672) (lf 125908377215173) (lf 3195149) (lf 15570231400)) (node (lf 52229017165851) (lf 16913170588) (lf 3285391) (lf 8707583855704349605900)) (node (lf 15906250925) (lf 136904835899561) (lf 1144046257217454108) (lf 129753110380576))) (node (node (node (lf 4764803079) (lf 129749620490310) (lf 4764803079) (lf 4764803079)) (lf 68723570860061) (lf 68727732019261) (lf 1144052859924365436)) (node (lf 14429708439) (lf 22549364817) (lf 3522857) (lf 140754065293382)) (node (lf 106113677910169) (lf 70925010214945) (lf 13422952515) (lf 8560136003903971360780)) (node (lf 1433767) (lf 1135039063399366828) (lf 1035937877001551916) (lf 87968312967200))) (node (node (lf 7379382255801213173892) (lf 12953575611) (lf 1153061709118619838) (lf 135799081926668)) (node (lf 85232590831888008332066826) (lf 1745093) (lf 3227975) (lf 103363220307976)) (node (lf 6912548903) (lf 130307497681093) (lf 123158725263456) (lf 87971265249306)) (node (lf 417827) (lf 140753663525040) (lf 1080969475765305396) (lf 12617367612))) (node (node (lf 94568470126724) (lf 106115557105825) (lf 141303956250849) (lf 98417029005344)) (node (lf 10537361549) (lf 8120868889) (lf 3162463) (lf 882780301137838088)) (node (lf 1044931881915957384) (lf 135255501365474) (lf 7896071238244798824472) (lf 8707709964190497603610)) (node (lf 1564839) (lf 16980582645) (lf 8486466149786613104704) (lf 15570108496)))) (node (node (node (node (lf 1089541) (lf 1044938474622861372) (lf 1089541) (lf 1089541)) (lf 12685107355) (lf 1153058410315284712) (lf 9150548947436481200212)) (node (lf 1728659) (lf 1468229559387742274) (lf 3326221) (lf 15838666860)) (node (lf 10671579287) (lf 12913288357932669026334) (lf 3391859) (lf 107761535320076)) (node (lf 103915728511117) (lf 7449976939) (lf 7896161319033439420456) (lf 792721501656055840))) (node (node (node (lf 11208302727) (lf 140746079060038) (lf 11208302727) (lf 11208302727)) (lf 68723839311917) (lf 16980599021) (lf 16577003528)) (node (lf 31338296188937) (lf 22549364817) (lf 3359031) (lf 135805256188008)) (node (lf 106113677893777) (lf 15504023779) (lf 1144006673993547816) (lf 882782500161093644)) (node (lf 1369129474381430828) (lf 69826438324327) (lf 9150539918246993887276) (lf 11811815472))) (node (node (lf 7379454317793767399556) (lf 12819325103) (lf 70927023841401) (lf 1062947928685772826)) (node (lf 102815008776339) (lf 6376054855) (lf 3162443) (lf 9127575560)) (node (lf 1384489) (lf 1099008067021611234) (lf 139651399680126) (lf 8707583863400931000346)) (node (lf 1466515) (lf 2056437) (lf 1135039059573309492) (lf 13154107460))) (node (node (lf 1433745) (lf 9445602264933595545776) (lf 9482770506746634698944) (lf 16577429564)) (node (lf 12684861595) (lf 6376087635) (lf 3318163) (lf 84671790792716)) (node (lf 11678351522) (lf 1908841) (lf 9150539907251877609496) (lf 84668704227354)) (node (lf 9076653869361316282518) (lf 16980549861) (lf 1080987068756918336) (lf 15570108510))))) (node (node (node (node (node (lf 90119) (lf 140753058660456) (lf 90119) (lf 90119)) (lf 12953526453) (lf 16443416757) (lf 1135039060378615872)) (node (lf 10805715081) (lf 565315) (lf 3318163) (lf 655411)) (node (lf 10805813389) (lf 16980386005) (lf 3408231) (lf 693631315811188748)) (node (lf 33538393350157) (lf 1621353597059760168) (lf 1117024659184746520) (lf 96767761055776))) (node (node (node (lf 1122437) (lf 107759522070596) (lf 1122437) (lf 1122437)) (lf 35738222026805) (lf 8389615707) (lf 1080990368768245846)) (node (lf 954862087519273106) (lf 13490487432) (lf 3211553) (lf 135802840023108)) (node (lf 35736342732825) (lf 8657838175) (lf 3187075) (lf 129751768203276)) (node (lf 1433647) (lf 1639378441399517284) (lf 7084360466799689891884) (lf 882793494203629600))) (node (node (node (lf 1188972293469052934) (lf 127550731649104) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 139100906021045) (lf 16980549869) (lf 1112477078286237708)) (node (lf 10805780617) (lf 117661972979858) (lf 3178821) (lf 630578722004631560)) (node (lf 7084274890716363292816) (lf 59930162520133) (lf 963875883037933632) (lf 76972122832908)) (node (lf 132504104607913) (lf 1648386740300103726) (lf 1144046258291195948) (lf 140749300564016))) (node (node (lf 1206988890263601156) (lf 1581121) (lf 70927023611969) (lf 10738393120)) (node (lf 18143888236557) (lf 8120885333) (lf 3244369) (lf 792708307516522504)) (node (lf 128104984289447) (lf 1892455) (lf 139654084034686) (lf 127553684439066)) (node (lf 1564857) (lf 2056419) (lf 1135039059975962682) (lf 655430)))) (node (node (node (node (lf 1106053) (lf 882802291370393648) (lf 1106053) (lf 1106053)) (lf 12953526425) (lf 974951) (lf 131956697792612)) (node (lf 97316510998665) (lf 1459212463387459588) (lf 3227913) (lf 1466462)) (node (lf 1548445) (lf 15034122396) (lf 3195245) (lf 720652911562194956)) (node (lf 1351139265865973805) (lf 136904835915977) (lf 1080969474154692636) (lf 10738073632))) (node (node (node (lf 1613957) (lf 107759522152516) (lf 1613957) (lf 1613957)) (lf 68723570860085) (lf 17114816699) (lf 1144046261780856928)) (node (lf 10671562903) (lf 876635) (lf 3457315) (lf 12013256774)) (node (lf 10625756967207516225560) (lf 70925010329633) (lf 3383707) (lf 792710504929165324)) (node (lf 1450159) (lf 139104396091565) (lf 1080969475228434476) (lf 1062937480238071840))) (node (node (lf 110511187435657) (lf 9298023808194401632412) (lf 70927023726687) (lf 16577036300)) (node (lf 828750302635278472) (lf 14295916741) (lf 3342661) (lf 87970057289736)) (node (lf 1859747) (lf 13134604255219359170628) (lf 1116998270368809024) (lf 76973196689420)) (node (lf 8855234388183685070992) (lf 141303419314353) (lf 1080966177230372916) (lf 12617236540))) (node (node (lf 85771571798148) (lf 35737953509409) (lf 141304358772929) (lf 135800424103968)) (node (lf 10805813403) (lf 8120885273) (lf 3211609) (lf 882780298453483528)) (node (lf 128104984289417) (lf 61029808136231) (lf 7822194189957278826520) (lf 792718202181648410)) (node (lf 1564851) (lf 8121131109) (lf 8486457142587358347328) (lf 901190)))) (node (node (node (node (lf 1335431) (lf 96764405874736) (lf 1335431) (lf 1335431)) (lf 16711622809) (lf 2023639) (lf 139654084493438)) (node (lf 1204243) (lf 116561655931012) (lf 3244301) (lf 16577790056)) (node (lf 10805829787) (lf 69825364418591) (lf 3309935) (lf 720652913575460876)) (node (lf 12684992653) (lf 128108474212521) (lf 1080969474288910366) (lf 10738319392))) (node (node (node (lf 4764917767) (lf 7382630470) (lf 4764917767) (lf 4764917767)) (lf 35738221977645) (lf 70926889492541) (lf 135805524607027)) (node (lf 7895918115861830975622) (lf 2752593) (lf 3391789) (lf 135805524607056)) (node (lf 106113677910161) (lf 17248821409) (lf 139654083887171) (lf 882782497476739084)) (node (lf 1564847) (lf 131957302001836) (lf 1117002670294368300) (lf 103365904662576))) (node (node (lf 7379454313395251101828) (lf 12953575599) (lf 140754603131070) (lf 135799082041356)) (node (lf 85232590957989897477251082) (lf 2007253) (lf 3260743) (lf 107761266884616)) (node (lf 15503532199) (lf 134706081112293) (lf 126457260146790) (lf 7231844337501482516506)) (node (lf 1482931) (lf 140753663492272) (lf 9298023803242437673012) (lf 140750105870396))) (node (node (lf 11745239175) (lf 141300197728417) (lf 141303956119745) (lf 12013928496)) (node (lf 12684861595) (lf 8120967193) (lf 3211615) (lf 74772159971336)) (node (lf 1044936279962468488) (lf 1108013067185963174) (lf 8265006119719660945432) (lf 882790194058133530)) (node (lf 1564823) (lf 16712114405) (lf 1080981571198697536) (lf 15838576720)))) (node (node (node (node (lf 872488965) (lf 103361475559484) (lf 872488965) (lf 872488965)) (lf 16845873339) (lf 9445854497302812360888) (lf 9150593983432754987092)) (node (lf 14161240211) (lf 1468220762288046086) (lf 3162395) (lf 16577822828)) (node (lf 12819095707) (lf 12913288357932668993566) (lf 3473779) (lf 9395814412)) (node (lf 130304812916909) (lf 7449960547) (lf 9150539916047970631720) (lf 792721502729797664))) (node (node (node (lf 1237127) (lf 127550328914000) (lf 1237127) (lf 1237127)) (lf 33538661785629) (lf 139105067180221) (lf 98415418064904)) (node (lf 2214797321) (lf 6107603027) (lf 3408183) (lf 135805524623468)) (node (lf 123705863938193) (lf 15369789603) (lf 131952939237420) (lf 76971183226892)) (node (lf 1369129474381414440) (lf 69826438324271) (lf 1080981569856520236) (lf 11811930160))) (node (node (lf 106507) (lf 12819325087) (lf 70927023841377) (lf 98416626352154)) (node (lf 837756402579759250) (lf 16510542034) (lf 3195211) (lf 127552476479496)) (node (lf 57727649128457) (lf 1062977070778040516) (lf 131956428898400) (lf 96767358402586)) (node (lf 12685090997) (lf 2007267) (lf 8265006138411358617658) (lf 127556503011396))) (node (node (lf 95668115996806) (lf 9445602264933595545760) (lf 9482770504547611443392) (lf 13154803780)) (node (lf 10805813389) (lf 8255168603) (lf 3375461) (lf 693631313126834188)) (node (lf 12483674284) (lf 66527500755045) (lf 8265105198911463276568) (lf 1044919782925271066)) (node (lf 1515577) (lf 16980549845) (lf 9150593972437638709312) (lf 15838576734))))) (node (node (node (node (node (lf 155655) (lf 15838593132) (lf 155655) (lf 155655)) (lf 12416622745) (lf 2023543) (lf 1144046259633373248)) (node (lf 11879456905) (lf 581699) (lf 3383707) (lf 1466448)) (node (lf 12684894365) (lf 15101239453) (lf 3228009) (lf 87970325725196)) (node (lf 59927477755949) (lf 1621361843598295080) (lf 1144046256949018648) (lf 103364830920736))) (node (node (node (lf 13221568645) (lf 1153029265336877124) (lf 13221568645) (lf 13221568645)) (lf 35738222026797) (lf 8523833435) (lf 1117024663345496150)) (node (lf 954862087250788484) (lf 127556839309448) (lf 3244321) (lf 1062957276212330564)) (node (lf 53330676293661) (lf 6510338081) (lf 3219847) (lf 9396142092)) (node (lf 61026184060967) (lf 1639370194860933164) (lf 9297969755648862617644) (lf 882793495277371424))) (node (node (node (lf 1188972293469052932) (lf 129749754937424) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 139100906021021) (lf 16980549821) (lf 9395658764)) (node (lf 12416458905) (lf 1744981) (lf 3195205) (lf 84671522357256)) (node (lf 8265006124671624773776) (lf 59930430971973) (lf 1026926277821235264) (lf 1044912086343876620)) (node (lf 132504104607889) (lf 141303419347177) (lf 8486466139891008454702) (lf 107764756545596))) (node (node (lf 1206988891270258698) (lf 35738221944865) (lf 70926889590849) (lf 16577200160)) (node (lf 33537319477275) (lf 5839167513) (lf 3260753) (lf 7231970428395444469768)) (node (lf 128104447402121) (lf 61029942616163) (lf 7822176175558769311768) (lf 129752707727386)) (node (lf 1515687) (lf 1859795) (lf 131954818678848) (lf 770118)))) (node (node (node (node (lf 1204357) (lf 96762392526896) (lf 1204357) (lf 1204357)) (lf 16711688377) (lf 2040055) (lf 131956832010342)) (node (lf 97317584773261) (lf 1459221259480481796) (lf 3326217) (lf 2023518)) (node (lf 12684861581) (lf 138553499222172) (lf 3244397) (lf 720652912501719052)) (node (lf 12685025453) (lf 132506789388489) (lf 1080987066340999196) (lf 10738188320))) (node (node (node (lf 1105927) (lf 6308888646) (lf 1105927) (lf 1105927)) (lf 33539064438813) (lf 139654890217658) (lf 1135043461646352504)) (node (lf 10671546515) (lf 1486246157188874250) (lf 3375401) (lf 129754385449030)) (node (lf 10625756967207516209176) (lf 8657838161) (lf 3309953) (lf 792710505600253964)) (node (lf 11879702695) (lf 139104127590573) (lf 9298023798844391161900) (lf 87968312852512))) (node (node (lf 110512261243017) (lf 9298023808193998979228) (lf 141304358985919) (lf 98415686500364)) (node (lf 50029725442067) (lf 1745107) (lf 3162439) (lf 720650712538939400)) (node (lf 1368103) (lf 130307766132963) (lf 1144019868133081152) (lf 9445777877827245113356)) (node (lf 8855301943827497320592) (lf 140753663525096) (lf 9297996781644673400884) (lf 127555966140476))) (node (node (lf 94567664820356) (lf 70922862469153) (lf 141304224686305) (lf 1062947929088426016)) (node (lf 88521223397517) (lf 8120967253) (lf 3227993) (lf 882780300064096264)) (node (lf 128105521160329) (lf 108203214782563847118798886) (lf 7895981166252251250712) (lf 792718203121172506)) (node (lf 1466535) (lf 8389566565) (lf 1080980471687053376) (lf 17180917830)))) (node (node (node (node (lf 1335443) (lf 882808885755805756) (lf 1335443) (lf 1335443)) (lf 1531963) (lf 8658034793) (lf 8265105231896812109908)) (node (lf 1237139) (lf 125357748953220) (lf 3260685) (lf 15838576691)) (node (lf 10805829783) (lf 12913288357932669026390) (lf 3482023) (lf 96766418878476)) (node (lf 15906349229) (lf 132506789159081) (lf 1080987066475216926) (lf 7231916398394055458848))) (node (node (node (lf 1122439) (lf 140746078945350) (lf 1122439) (lf 1122439)) (lf 68723839311925) (lf 14020102025499227619388) (lf 9127223304)) (node (lf 1253401) (lf 22549364817) (lf 3359023) (lf 16576790608)) (node (lf 123705863954577) (lf 17181712544) (lf 109961632940060) (lf 882782498147827724)) (node (lf 1450033) (lf 138554573168812) (lf 1144024268058640428) (lf 107763951239216))) (node (node (lf 7379454317793297612932) (lf 12953575583) (lf 140204511772862) (lf 98415686828044)) (node (lf 85232590957989897410068490) (lf 1761367) (lf 3293511) (lf 9127378952)) (node (lf 15503515811) (lf 130307766132933) (lf 16107765904) (lf 720660608143589402)) (node (lf 1532083) (lf 111830139851395718072385586) (lf 1080987067951611956) (lf 13153910852))) (node (node (lf 11745353873) (lf 141300197630113) (lf 141303419248833) (lf 16577331248)) (node (lf 1286299) (lf 1549291054145634328) (lf 3244383) (lf 74774173319176)) (node (lf 1044936280432255112) (lf 1108013067185963174) (lf 7896161310237346398232) (lf 882790194729222170)) (node (lf 2023615) (lf 16712114389) (lf 9150548936441364922432) (lf 901200)))) (node (node (node (node (lf 4630585349) (lf 107758448328772) (lf 4630585349) (lf 4630585349)) (lf 16845856923) (lf 1153058410315284664) (lf 1144046260975550548)) (node (lf 14295670931) (lf 1468229558381068294) (lf 3195163) (lf 1466478)) (node (lf 855771900802187414) (lf 12913288357382577635358) (lf 3539315) (lf 9395896332)) (node (lf 130304007577741) (lf 8255299691) (lf 9150548923247225389096) (lf 8707709967489032486944))) (node (node (node (lf 1122313) (lf 129749620605008) (lf 1122313) (lf 1122313)) (lf 68723570810925) (lf 16980598973) (lf 1062947927477813256)) (node (lf 10805780631) (lf 6107619411) (lf 3309885) (lf 76974940848136)) (node (lf 123705863905425) (lf 15504007331) (lf 109962840899630) (lf 76972122750988)) (node (lf 106114751783081) (lf 69826438291503) (lf 9150548925446248644652) (lf 127555160834096))) (node (node (lf 221195) (lf 17114325179) (lf 70927023841345) (lf 135800021696538)) (node (lf 86871888846994) (lf 135254360342678) (lf 3244363) (lf 129751499767816)) (node (lf 10920940896786848227366) (lf 1099005867797004484) (lf 1144037460319125600) (lf 107762474844186)) (node (lf 1098981675520925874) (lf 2007251) (lf 1080969476167958586) (lf 129755526299716))) (node (node (lf 9731940489) (lf 9445602264933595480224) (lf 9482761497348356702400) (lf 16577495108)) (node (lf 12684894365) (lf 6376087579) (lf 3391845) (lf 693631313797922828)) (node (lf 12483657890) (lf 57731273498665) (lf 1080981568514342936) (lf 1062934181703188506)) (node (lf 4362543145) (lf 16980549813) (lf 9298167925027583557696) (lf 901214))))))
set_option maxRecDepth 524288 in
private def p14284 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe1424284d691cf23c415a450b8726142c1d444ef91ce16021a5c15f069613bc25848f78052042c03948f5891a22d245fc441117d23ce24784ea86ff0dfc14f48f189a61392477c85d00c50e9e1d388ed808e0ad2475c01d10a30ad442e806486ff0dfc42848e98806077a157c4d3055d231615088c491cf0974070408d811a067c03748e591c6087c21748e386a60d641f448e1832201ca46fc02505a6224405180a9080603240ef411d80fa046e08d811d09f623760fd80c9115102ce05982e089db0a3427682f69163059c4584457810e06b422b48db81ca0bfc089831909ea13dc24f84d301a6001c14e48ab836622aa46cc0f70132038246bc01d11ae22d2244c8b50066122246bc48b0926142246ac11305fe034a459c11d1165234e0a581fa91a30e6c1d348cf888a0b5418948cd814a0fa2465c021068e225644a8062919300a403948c7833201ca1a0c14d068123161ab82c291870b6c456420b841605c2460c42b044122fe19a8310915f052c00c48ad86d20a6a44ac487051d101605084050145215e1ab88908a5f120427a40ab83260ed2052c09b0589003e055800f014914b60c9817a8a0b1414277834a8a3b064c28e452b833201ba22bc19302da0f240e64131810a00dc0988119022e13ec028442d88820ec212fc25f085a115a279c34b09e612b2065c3c906bd030e06580c28a4f12440314525853a0a3426784c48a43096c452451f89f213521fec35907720ff414c451d87920d5c1da450f874e143c264828e8a37081c0ef448985b61224267829c880b10140ef451786d20a7a284c01d00c5141e010828c8a03062443a40bf817e031c0fd44ff85b60a7227dc16302d207ea261c2850a1112ee02e84ba8833061c45742f5850a225202bc02500ad0ba617a82e886e310341b8436f881a0dba146c28505190a46142829085170a14145428f850a0a3a204c4090831035e02f80d681ab017c06a429b850e0a6a14fc287053d034e02f80d2853b0a1c14e406380ba018a033c05d00cd01a602e806881db03b445644b3898612ca240c5270901052628b814889e7145c28044f18a56146a277c52b09fd12d629584b4860714b418144b78a5a12da26fc4fb0a5d12fe27d84be89bb148428344db8a4213ba269c52109a50e4e29283928017149400544bd8a4a13ca1ebc51f07ad12b628e83d6860713c418142af89be0aba240c4dd055d0e4e26d82ae83c312f40f04149895a0522005c48100150b0e013829681630b0c058421384260e4a1bbc41306ed144e20788568847103c211415588260552228c41108a1115e20884568843103c210441d881e107220dc40f083511562088454883f103c20f437388260dca1bcc41306f10b7620a82dc85c3105417044f98a2613e228ac4170ac10f1619e8018807b022406288a902d2058c288803d028909c627d8514837f11341e2403d8a22022413881bf03f600f403e48bd885605fa45dc2a910d1023e0478105032201c2260c05d098122e6045810500db008c036449b8042126a260c01d0935123e260848e8937018c06fc49b098213ac15a405b81e2037a02cc329056d003602c800d00b522de0198870916b00cc44f48b3823607ea241c021090522c60b781fa913b05bc44e4899916203ac44c48b18e1a03a43ab449f8a4e127a457c1890e31124e2938492914f00cc45348ad822a1602455c1b503f522a601b802500a108860eb825d0441229e00e889e914b075c11048a384ce06ea450c4930a4e122c44fc0bd0081227606480508a37146c1eb489b805203cc04c80a89133039c37f4897854221a244ac021068e120a449c0bd008914360898327017a04a2023c50d0a4e138a022c04700020112448c2d3005a0a62447c07f0af1223601b802300fe0152255c4c10955222e133812a911302f40974887841a09e2442c0c500a5220e260849a910302042bc44a98a2612a243fc4e310fb0cc415d487b86660aea43cc32f057521de040810500d921d600e806490e712e427445098a120a3a438c01d0085128628984a090df076c0ec801890db21341d4486b88620ea225cc4fb0971015e0b780c900ad21a601682d30529144608b811903f50b7e27d8510816302c416f43758822097c1ba4867850a0084159828d10cb131c271486380422186032885f8566217624d84c109d5216e032849500861236290848c90b3149c2864519890e0192263c527098d140e24e849089770084031828d090f126c26084cc8727103c1c9841c867f103c19f4429882210a422844538926149c25243dd890e14641eb437786760dda1bac42d08a50d8e24384bb03c10d762968502867f0fcc20e41df83aa077a10ac40f0429055e2098157067e0dd2141c35d07ba0d8a13fc28303ca09fa317c6030c5e117c318458382020b4c18645818132037a2bec1050af700ac036450989960e14242c4850a11132629084c884f707cc13d45798052042c0364423841e108a276c4c70a4e13b20bbc02b00dd05560aa837882e705cc0f381768aef15dc2bd858105c6160a10ac215084115de174857d05ca15e2174c2e905de15da42bc3f5083521561428347003e0a3a241c065092a120c264828e90a70314050406580ba0192428c0330085213e0b68054899f149426740c3818607ea24ec5250939213628884fb0931212e209815503f5) (q (ReplayFast.packedGroup 6 0x146c3e443a98d9a1b7c43e84e1099e138c263885911ee060c370839b075210c41b782c7051a000436d84ff0dad0f4e137844d08d50e361cd83a886df042c1894365867214141b742bf8e0e00d435f801f056a139424688b50e390a2e15a826d89c6131c49784e5091a1384267890305ce2472101c01f00db0ad447a84e4806b00d4345803504da19dc333820300460ad427484b900da069445185a50cf501b603f81f703f200dc03e806d023d080e011807f050a1ac415a84e10406065403542038d7a18d43388411081e101c0fb81eb08261054351827904ce1514298854b0a9a153c2a0854907a20e3c1cb83d307760dac2a3853908b20e4c1f68203057e109c1ee852284db193401ac88f006a1c7a10ec05f05fe14bc4c14035911e00d20fec78f0f2a1d4c1cd81e19302138415c41dd8656102416d84e1097a260a0e9c7bd0f861d74204839b1309029e0ed81d5014d06a61df855a829f0a8c2ab406b821201aa01ac0350e4902e601280c1012e028a05ac2ff12a501de06481dd0b4d00d638b87070e3a262c01b8285056a138c27484e1098e12e42678649006a06944518719036606d4393839b004a01dc05a88ab1162032403d8050816b00940608097016a0b5c14e8001051a0b1c08680a280ef009401b8077113a263201ac71d056a13844c582850e4e0e6c01a87211302015e2c086fa806b0cc41cd82b509c6131c323864b09d612ac27084cf09d209c401b82850222015c4c6814f0296059c0ac8365053e0a6c1e183c10002001401a82d903520a3c146891306920d14173842709e204b413681e080af0ad427184c70c9213ac25584e909720dec01f81fd00ae03241c680b903ba074c00b809b0b4e0b1c16a828b06860d041f4821d030102e619886470c961c6420c8267114624cc09681a9034e02e20e9c10d03a52636324898d1166017c37d498d8c9222cc37d896d0e41161616d898286c70e6c4c040b981720d8c2578160871b138426784e3098e0d941c6838b053e0a6c000828d05ce0b942c248a3830e228a4c5c7230e3a0ad444a84e10002133c28b872681b7030404b80b4815f00640c0807d015e036a28dc1130a35226e459858091170e6c287451b81ce222a285c39b0a15092e44d80f311ee092c28d498984de0cb40954987922613824c2c98109c1260e08982ff0631260602f896c81b7097406d811e92ff03ac095497d84ae073a243c069090e0a324bdc0890362046403e497984e609dc3ea4977818a22a24bac02110a125ce01b802512e30a8c02a496f833a2512432c865081125b617f839281ab0bfc08980d492d706b40be484f806e021c012884e92d30d0c2bb496786d224aa4b2c03712c70214442452182fe14840bd491f923e0a3217cc41705f125861ed83e506bd257e06088a892bb00842bb424d88520932498c01f113d241e00e89308c37062430d41d3804a241a0a4c1d3029125560cb89548267095c099493d804a24f248cc335123112c612284b0840b092410240b1882a02c2109c3f504252196432828e92b7110418849598892255a2bbc577051d01ce01580728b0303dc2c0491d806624724abc0fb0625255610c817c92a70c9c16d8318910b0094442495186d2130a294c0270542213a21bc3dd0a5210da28dc10b0052026444d80a306260ffe1ff851a87ef0fdc20d494f806613fa4a6c0330922133c27f440986560aca1c1c2c105b909f61a18890826704cc13e40dd81320372126c45506ea0964126420387da0e0c1018408840b08144a5c3ff03bd09861308454842b0fd410a494986260d0c1638290928f110c188424b84960c4a4a2c449076d250e19082b690e721cc0dd45a5832a16924a0c053072e014249fc4e30569111e22383e8896b03d425a4937821e00a40ca8072916f00cc45b82b48b1706b403e4191832224da0e3c58b038e14da479c44d0ab50cee19d8372916f23cc02140f9856a23cc45b406d81f201b249ec0970182029a1b8c33906e10dfe00f84e309c2139426384cf091a0dfc147493b843605f249cc39b073e13ca44ac577112924de04181ad00de00440bd4935834201c2499c267037924c60758068925f007c146492d85420b0a495c033053d24a621883a48a070624032409d813a0b121fcc50300c508261fc820903bd249e0158298924b005c00880a690bb0ccc42e492390be018a2d7c0e511fd09f6106827c8b57139415d45a9804e0a622d3c10d001d169608780728b47168c2d785a7044a16aa2d1c5a30b5208b42d245a3845208dc2d1492182020b4c01680a8923f2194159491d803e010248dc02100c92466083891788860c3a48ac101061d22561a3828e8c470d0c30ec0211129186e0c587b48c2f1f040c287d085730c8c15c457790ca0ad2178c15d0dbd0bae010851905190ba62bb82e905e20bac173861c85e3186c178862285d30bcc17482ed0c2d244e1cd83929223139c15b490f83120ea242ec2bb10ba23fa486c0e50312019a046c02301190846108817490db21b4034490b833205fa484c2db11b5241e064890583ba0282070c0e1002e05fa481c03305392406432828c91ff008403148fd80a6015405684fa896b026410d80e0883f115422881e507b6107a241c285090512c61ff842b114a07940ef418d82be063425a84b089af0da426b48fb806623e6473851689af) (ReplayFast.packedGroup 6 0x6dc005804304061fb2021c203056a138c249850901ca00c41f687608017062c006878b0f0e1e54019802100ba0a1434b82b50982257427184e109ca0d241a284c7091a002c146403180420ad427184e909ca13ac2638271091a12ac147889f006202f44498331025a07fc0af84af06ba12dc1b883c304a206aa005c2bd0cca198402184b50ea6033c180814900150376271849300c6039423e400d829e022406e8037035a01f408b80f912f60a241b3813904ee022401b807d022a25ec0e4818f12e200440c0822107c20f94006837302b100361b380c3054600320a7c1bf0112037401b81ad00fa045c07c897b0742060c1b381390abe072413b83ce8273056c27d86a10d06152434a40f981ba022412640dd829e037407c88450dee210442a84c5099e04e207cc0f912e9037604481ad05120e8406e814f10121a7c13b83cd03a205940b5828300fa00bc0ad80f90042216c3704283854a0e1a0a7c14f01f200841cd82830a1d053e0d680dd01f20bec04481bf04ee07440b58165029d0e1e08c81170a22212c1ec83e3081e0d841cc436783ae07640c0414f8736008419a8411081a10c40a7851106ce051a0a7c14f0d190d9e071886c837f03740df42fb879a06fa141c02110a20e7a0dfc9750ff1053e351868681f3037404481830316053c0d680f90042200c44a87f6829f02240d680dd0306062c07c8289054e0e6c1d0802100ba0a14141814f068e0a3c3a1860d099613141e782df04e2121417e839304ee1a6c20582fb0392056c2618549070e0d9c34083eb086d053e3e787f30dba1fa44028275029e22da07cc979039e07241e6815b0dc61fe407c87ee829f056c0e440dd81ba11641d083cf051202240a74059889a0e6c0c180210652016427184e9098e09c426f828f037e0e8c0d2846b04ca07223aec4e905691d0e3f387f10db61d0c35ec15b01f1157e0c18089057f06b40e640dd81120374126c16d12ed037606e824d12ea1b6407682be82731bdc4a7883481bb062c0c1845901ba00dc0b6897b08aa1d0c09c80890d7a1f4a09cc183011211342af81ad039204e403e455f864a157a3a1c0890f9a1af613981ad0391037606e824d8fee1b843f6826d10f1037614482a50316060c22c808901ba1b4c12686da81bb1d0c22682bf022a037412f855a857f1d0c02e82850d7a0a2c4a7876309a20bfc15f47438fe20a2c3f3424d820e093447946bd8fce1f943b082ff0d2d197e1a388028cbb197432f81fa8d370e6c1d2469780ba12b64c382b482a3005c00880a8829312b40a881488d1316043c04685831e072223ec4b50d8d1046207841108f919de1a3888a8c2f0b1c283c901056910ce072811313111036010830b06220b1c07184868817102c20683c0855703ec188416181ee0c4a01ac03502c21f0201ac2ab02c200d402e828508661ef43e1839b057213844b684b381da1d72219c4330c361e1419880210566138c249806301ca12d43ae44338a9e1e12178c0e511dd0aae3dd8161855605843fa416f810a00dc4bb816f02ce144403e88ab01b7036c160c2dd07be0b0405c893d01fe077a0b0c161006a0aac010850309220a143f880ed0a71058615587f5006a008415581610a06125424682f10db20f5e45a87e485e30aac3c64161855600d40b082f10fe9058615581610fe90bae18686770625058601a82ab0f1a0624175834506920d1c16482c70042140c24b84a9093212e416f803f0fee0e6c48781610042140c24c82df0736243c21887cb034f043418941618d121a140c480eb04ce228c21981bd034e0f5c2598161040204bc19387f0890700dc4af88ab015d0bc60c48482855700d401086b1006a185c155837b0042017414288070d2e1a6c15a84e3098e0a3c28383f10592051407684810ece0bfc3fe42ab806a008435883d105121af40b982ab0b320bc440046bd87a2185c1448085029d185e01a80210c2e1ac606f85028b4f169c0d146a38646218a33dc49310fd185e01a80210cf6185c3c983310576138c249806301ca12d43b3467b806a0084032849309c621f43c9467788860cda31ac0e901ca1e7a2d3c10d122d153e19888628a930d1c010895081bb03c406e4547873e120a29cc7f706c61d8a1fcc0e507f20e721cfc3470fe50bf61cf82fd07250e7607288d4828b0e7449c4035828a00a401a8877028b051438f43c387360f0a0f0c28503c1051601a8881028914c615c852f91e213fa291c8b1018600320a2c0350e4a148c15a84e1050a05143a1839b130203b437e414585160512291c145056a09b439f4145828a1afa02dc11500b5106627282b8828b00d408080c5004a19340a281db03aa02820a2c035018a00dc4b1808512ee040420c816f02ce144403e814504aa22c406d83830171106614482a283a70c8c2ae4035806a074c20c4505800e227a20cc4190f1913c604b8018884f09a43d844198db2007c3f884890fc90fb608885808753127c46a42bf8736120212cc25908a9074e01a82bf07520fb43688785050a0ad427184c703a624bc163824a86830d041f443ed8f820ea61d4841907da1e541cd82b509c62164263892f058e101a20cc3ed0f251056085830c882722ac0bd43ed87da21f2203c8f706de060c43543ed8752138c263892f058e13ac25584e5091a007c45a87e711ee092c19581950ec2))) (q (ReplayFast.packedGroup 6 0x2bc08d81630dfe1c34089815a8237021c01b85290e221d1c381832b016a030439940af815a01ac04380370a5200940d680af00fa055c08880b3023604740b1836900ba0a1c3ab88c305b60bfc26884d50b8e13e418f83bd090104763d5875905fe0c8c16d831909f2244208dc037010e06b403e81110a52009405780170236058c0ad87628237030446f80e30336102427184e10926133c031800109fd03061698138815b00dc0128099003200dc04381ad02960472035c037010e06b403e8025015e052c08d8049015a09740be8193031e1f6c02480c10f121d7c03587c6818320a4415839b0181046e043811a82db0bc420440ad810e00dc056807d004a23f408f82a302da257a060c2870f461ddc19381c4815b009401b8087035e06c4056816d09f60a8c060419b8f9603243be415b85fe056a0b1c1551185056e16d89530a3e22b20aac4d3083103e6428800111f1037619b862c81b3062c3e34047808e2342064c327016901ae19880b480930644024404b833601aa024c0490e4e012c0438977006e221414480dc8097012438f8289019203e40ad804900961c74383872306d20d1c390838508121374272404b8096012439240c980921c7c043816d1152032405b804b004a012414287250e3a1c1c1cd83310e420ac416d84e5043a136c37d82f7013203dc16380a906260bac4a540b585b6044c4c182ff01ce13d427b849f09a60914069404b806e012c4bd8289010e03144bb816d01b200940c9896b011a005c0a680b500d102360d6852c809705540c1808d00920a2401b8087039a03e4393871f0e0e1c8402584090796070427484e100fa09c425e81110391012e07c816302d200dc012886f010e012c0d8897d00f907360aa8183010e05b41e482be83931c8c38e87070e421ca41b4832b089a0f04156831a838b0b6c10e4155851206b422b852d02ae0a8c1a24127864e2422024c049010e25dc14480dd024d04ce0d6868481bb05b415140d9806e021c08a858a815b257c46e404f8042131c126404b876a0edc1fd835f07c60cf427881fa8093049c0678289006e021c0d6807d0092060c0aa817d002e00440a5814d04ba012c0b4816d009e02d405680d900d201743fa80dd0ecd03660be80d912761012056c1ad030605f412e80cf015a1e4c034c069077102b61b386671165012e0c1817d04ba0d9c0e681c900a20834056811f03f624ec09983cb0d3901260d68037010e01f409380cf051201240b4816302da012c02780af002e053405a8975035a0d9c3fa868b032625ac1dc88b304ba01a62158068816b0d7c2018401124901a625888a5048e0282024c0871152033c0438289024e0a8c22b81c5006e06b403e811106ce008402480ad015e052c06481fb1166095c0e4818f050601a424884bd10a21eb43bf8833016a20fa0e2c6b50a9e19c20aac1ad02f5049e4b281ad024d03060608052824f213c067828902aa0c040c18087006e01f44b5836705f614b412e81f907b20f8c008811f06be015406c83b50cce0f2c0e283370a8214dc0938552860300843c987f506620acc43384e3058e124c03180e301d60bac3e841558692213c144830102aa0d12180c3010693033c3c9854f0fe90d160c9896b06ce0bec2d085b304be0f641f1840f0b6e0d7c2da83bf0b620df435d4301806e021c02a80110a590aae22482aa85f700dc043807d032625ac0bd825d002223f217cc43f088d0bd6167809b01450af6308860f07021662141c6350ee603ac3ad4251865e0be2126c28f06860ee2122c00709fd06ae1d981ab0621086645e852083ff067407a41fd8396050c0e641d1919e0c4c21d88cc837f064c1db414f81d6053c37541ab81c6188a0b5c3430155059631180aa82bf02a41ff80a282b30914054414f81ca12d4365414988720fa2096c3c912dd048e00784b102fe005c00880a281eb11241dc40cf80b2033c006802101ea05243e5812d0245052607a8974825b03ac034849509920e7c14740f580b2033c010818b0f9622543e740598016021c02c816d019e00340108285004a22a406480f50a9e1f2c075806909221a2c34387f10a72226c0a5848281eb00343c6800b010e22a4064800d0016009401b82850cc6199c0fe8099115e226a02cc00b02da033c0c1818b010e06b43e981cd0f961f341e680590fa9033e06780f5025a151a091c7ab0cee1eba07ac12d0246002c0b68087001a008445487e5016e1fc419382db11b613b43b182c701ea0baa09cc10d05d504b606789748247033c006802110a21e3207cc08712e5033e0058037010e060c00681ad00fa24ec0bd817d0022086408f80ad00a2056c0b680cf01f2008444a813881f31e2c2a48794819f01743f9879101ba1d92021c495091a24c2018c8a100c5002e005803111960bd407c80e503161f2c25a8762801700c400587f28063002c01880cf05ea1b72018c00b025a06dc010803100860a3c30e84c9024616aa021c3470086197a018c0210aee0d1c32f828b006104b60068021112a1e42005c00b0db2002c09681490042019424a848d07ad0526005812d0273062c3e58021050a1fc425a87630a720394293412d801603e6006878c8017002c07c80cf0a9d0376072849a819f037406741178686257206ec02103161b4c06e82b481f3002c067c00d0d99002e010885106f6) (q (ReplayFast.packedGroup 6 0x6320c7c45b0c0906362338632828b0b4c125405f80be1fca059c0f7061901ce0ca807280bf1fec19182b309c2133c02f84ff0fd1017e0c687dd050a1fec059876505fe017c19182b309c6120426386910d260004146828f05960b240a28802831b063400080b30eca1fec1918869031e1c8c15984e30926018c07487cf01760aa440080090a061efa0c7c8690af201fc154418d8ff60c8c3f4852f0565049e27f851f12a502ce09380b30fba05f6013809901ee0b4c46f815982b2255a059c7fb06460a2415b84e10b02133c3f482a301660b6c27f85510c12182c0008085066e11bc48f82c702c1049e36e87fb0646049c3f4417991d20ec20bbc92700e60ebc189416d834223220b2c3270a350566086809902b2236207ec0fd011615ea0adc2c105c1053e3db81850f8d040e019837f056901d6473892a8017002c03a867c81bf0094429400b80161a6431c801f029e19240ad88508143040c49a400b804a002c0ea81db018a040405040a9801200d203ac69900ea02a40ad88ea8153033431c4075829e192200dc0810af9002e06f801b001606dc01a86a7019a18fc337807500da1aba00dc00b036e037c01a801b019a19f200dc00b00ea06240f181f103aa076c15a84e30926019c03280e3003602a203ac0750c91037e0b280de82d30d5c1d840df8cf2002c06f826703b2075c0c081a502b621cc15a415b8306056a06fc0df02cb065c0adc1d903ae05fa06fc0750c86002c334818502b6037c033415b83ae03a446c865882af06dc01a4075829e002c0db8075006a19f203ac157032a01d206ac15d116d01d606a81d903ae05dc03a817882af053c00586630cf207640eb8181034a1a6445184b90eb9053e0ec81d7121504be11b82290b990356015886e814f00b416980a6801719d406a800a824f0acc478894e80170644335800b0ce5035633a80d5025e053c356806d024d04be0c8867481ab19d406a819102ae053c0978031803a0fe407280070061055e0f781ed03c607c432e81d90182023432d414f80121904020863c825f193c093c0410cad03560eb88d8819b00dc06a40a9819a0282051c0a3040e02a208dc84d11a1030604d80490e3a002436b80c107360b4c4488343056a138c24988590a120e94072843102c21d82060c0cf003a207c204816d09c61dd4249850901d612d440b409b80921f9202cc4430f9501260c8800b8012010436680410016012402c400b80160104060805911d6060c169889106860d5c0d6811b021a04bc33786710135046e3c9818b0f0d030602087068017010402c800b009323ec3c8400b8016010406087890cce007433180490f25030632186450e261c2400f804880170104004870700161e2202cc78d0083064402c80410182049c004889106860d5c35f887d09c6124c42c814f0dbe060c004818b0da618e431d811a829f019c468814e80b3010400480c100b21b5435f805d02ae033c0c186df12ba126c1a180eb01ea1b4a0abc97501f21bc202cc0090082030402c83c901b6055c09686e7022f045c055415781d6059436a415581d619ec033405980b204e600486de80b3002402c40db80121afa02cc6bf00b21b52060c0db00830644060806d008104be1cd82b509c621644948312823706b404d40418082030408d851d11f61c8a08ec51d1175046e0208127008203044348891071e0e541a1811b0c9a19240d6818f0135046e19880bd0e4a1c641cd82b5035a0e9c27184eb0306216425581cb074a0994120812e80830104060806d0e35030608d80c10239049e00488ba823b1c7c3e580eb11ad046e02087d8813700b4086886905a622441c78351072a072c189824905f2026c05440bb821a1124169831280830644101811b0e3e002400587f5033a088c00f8033036e1124027824d0916134426688710082259c495888301760db40c680648237080c00f8033050e00240db87cb0e3e002c07584bb11fe1874248849507e2133c2468967125621c4020836d06d602ec1a540f391da234206dc0090db101b600e806c816b0d0c49440ad82aa253a043c4410765012e16d894f089a135427c831680930f2404681930156005c0a683b706860d5421d828f07d2131416782c5099e0b5c481403d855e253a004c0090d42002434180090d1e01240438037007a14a400481630d2901263458008807b0024024867e8013012401b8009007a0354354403d807a00243f6403d8012049c08d80870012036c013803d024e012c05680b503221c5205ac1dd0239012e3a587af1082012c2bd83270f9603cc05a8780824f00243ff8127007a002405687950ed20cac484413189ce0ae2093c03d00121ebc42080ad024e1e0208ec1910e09046e0c8874c81b7002402487e08013002401b802510dd0356013886e80d7113419282db063900260c8803d00d600243f340af832625aa004c03d00d602bc39e870b081202bc01e806b015a1bf417f870b0226017c024873509c6138424f81ad01821cc407380d501a6085c004817d1226064c3a040af807a01ac05680af0f161d840b68003073a128427382b4815f00f403587e4807b009401b808712f625dc01e84fb02d204c406d406b815e1c84057878f015a021c01b806b0a5202bc3fd811b056a138c2708493099e145c000806301ca03ac060877082371fc4057c06b015a) (ReplayFast.packedGroup 6 0x362092c7cd011201d613986bd0265015e04480af011a06b400a81cf00fa09cc1db811511810156169891880770a1c191803b130a0aca002c029000a1c5c092800500aa0b043da823501d603a425980d4800b015403a81250052001414586be800b017c01480050e4e00a415a84e1010a1c8401480570e520f1c035c33503a5015e25e802900d600ec08881c100ad049601a8054810f040445f4075824a021c02a8975030a060c01086b112ba01d41a186d301ea1b7a092c08700aa0494120844912ea05760c287d2824b008435882890329021e02a8021056a21440c18185010e00d44ae834301ea09b4369408780aa017c01086b1051221440ca82b509d2137c4ae8343030a060c120808701ea10c412483b50f9a10a4194844d07a611ac06a81b9010a14ec1cb855a80ab01543de812500aa02b43684125824a01543db414f887211e202ac15d00aa03863f082b509c6124c2708029050e1f6c158803b00022604281885100c61d7c3ef814f01c6038202ac05f02ba059c02a81b5024a215c36f41b5815a069642b87fc80ab0ad427084cf09d209c427188590926017c02e8287031201841cd86b1095a23441c6840b000210941f78531053a0a7c16c836b069a13f418183dd121a18dc02a866082cf017c34f86a1034a201c16b88eb030a059c3e941a580c2225c3704173836a0464146415d800a00a402f871b00aa057435f4055804e00dc1508085058601542ab415d856a13842678029129e1c82092c89700bd018600e86b0808b251410c4029821600a44708045034a22040198061000a23e43e140458216018447b8183034a0ad427484b909ca123444080d5007e06dc002837b02ba05cc02281bd024a0aa42c441a59102223c030800506f6069445d86d4834b07740d2424b8332092c10c42bb82ba135c4b3407f82c61ef203ac07f00e9054e00f886480ff007c45b8153057d001602f800500fe0aec38d82c9112e1afa164c0ad0e410aee1d082bb0e4d001603f800501a90a6e1a1819701e903ee07d80e0800b0a1c392805f0e4e192c323872110fa0b6c29884e10002001401984cf0d7e0a6c462836b0e3615dc28382fd05960b24279420385221b520d2c191006901fe03f820301aa06941718297111e1b52171c29700660ac2101c0d506620acc27084cf0406223c3704203929e1ffa0d2c1a507420aea0d2c3a10512069410186e085af017c3f088c50dc10b46073858c8577012401a407f83ba03544038049066200d43ef82bb00fe138436f84cf129e1ff207cc0f90f8a09ac3da42b18a621f6a156c45f0ac90a4600487b683b302a43af41a581521f8203fc05f054201fc496419581521f7a023c331008d01fe03f81a482cf065c0b340f984ce065206ac78b05621e1406a8291055a076407c82b509c6216413e88d081f3214400085310f65035614882ad01aa1b343c28793118a07643ca80f900bd0b0622482418482060c4ba42ad855a0ac606a80090d990abe4b483b485230a4438342ad85221e1438382990f11025e00b809708250a660ec8974852315e403f86cd01ab0354100c2910f29040e2bb8507056a040c03a88b706720fc42728153091a0d2c100891c81ab1e1414c87070f16035415887950f260a5e15a839b09c62164169840681ab1e1416082af0f160b0414b80d5055a215c3884297852e0ad4156826d0e110b063c582b102ef0b4c0858176857f15dc28383f106c90ac61458788855f007438342ad83b2214214cc1d911d50a5e00e801f0e110a46024878a851b02140fc41ab888206ac0c1840c849f0c1c182824e850723bc43d427584ea11fa033c0eb0316019a05bc0b7123909ee01a8736847707ac0fb8278846b017424d4107820e08d20e4c23b03910936010828e8497004429540c1824203020bfc19702fd086e0f3827a829f053c38d40e18436065c07042498faa06143e24013835a004a123c389067509162c084b08427084c1d94087878e021a120c04f127d08fe314862b08ce17ea11ac335128d08c628983f70531089e42f85028447065c4a24159805a0b4c0ac4055872201520d9c01f0aed016e0a581b302f5004e044805b022a004c03e421984320eda0ecc1890f2606140ec822301761e1a111c3430f1200842bb878c83b3060c0c280f50f0d075e0b9859880470664011419f833e23da0b3c02d07fa0d5c14b8299076a0ee4168838b087a0d02098c20f0839043e21483b68187043c224831080770b6c1568323026213e418b83bb057223c414d4039818600ec01c85228187014c02a81670185012e192804a83ab19d40ec81d7035a060208dc11b10e9037e0ea81db01bd087601085190521032e0658360841b095c12a81f8840f0a942ab41f9806e01f20f8c0eb01d21d520f7c8990f9507b6169841480df106c28983f30761008e011807f00dd049e1e3812682930cd4220830e824f0ed41db8355069e0522003c32705fe044c2c2812709ea001c1d441e38bb208942ff416d8bf217b417185f2821304240b641dd833223da039c10900e5073600e8488808f011c15b41c9847e08c42e4418f844e08ec11a85ce831b063c317818d0c0d07160ae805e831f112c0c74041824201020e0c287130106c604c84ee835f114c47f4091812214a20d2c88d0722155a0cdc3e706b5065613787d4831f18bc0c7818d88c6)))) (q (q (ReplayFast.packedGroup 6 0x106c28a813708b2043c0a1807901de1f4c1038239047a09142e940ab88b2043c1db84450b8218b42ae80ab040a04ec2eb858f047a08ba055c4590836066204dc06d0a3a017a041c131067e0d641d9407988b208ac13440758a3a01b603a87f100f201b422c804500ca0ccc061407980ea01143c7406580da01d40228459013620a442087a90e8a204c142805d004209bc11181670f9a09fc03280eb0a961264248858d010612e425f81bb077a0e4c03c859501ee1ea4409826f0e8a11643e680eb0ef60344121833708ba068204dc0750136000411187cd0fb61cfc075885c8137011403680750e1e1e6c14c87a480db067c03a806d008a2104024882e80db01d4022845900da026c0bc87cd01ba03e407580ab068606cc00486c281f301d404d806d08b201140bc87cd066609ac43d84eb09560fb409540dd84d60ccc39c887b09d612ac0e5409b80ea011438781170f4901b603a804500da088c3e6809b01ba03ac073870081bb1f34135833310ba002436182b309d612ac444409b8e7207c4141801d00121bba036c70f0f4a1d4c197802112de01b4491407583ba01d2041c45901b901d603a80450106026c0b581b50446116407c844d065a0cdc12541b58e9620540da878104de0cb422c81c10306246c24b84a902f21f2c0e5c3ed12fd07061378459128a1f2c13f81850b5906d621984530b5d026e0cf804500ea020c0da82230f96026c135832d0e9603ac47f8497095225fc08881130d1106d622c8045066e01d40418459065a20b4226896f0f9609ac1254179866e0aaa0b5c0750fb1057622c824b0c5a09942148261047e084c0e5408380ea011422c87af089a020c3cc82230f9609fc08180dd8c0e115412f81788107011403a84590f5e1134192819301b901d603a815d010606dc194804508b2030e19b80c30341057602280d482a706d43d0408380ea0ca402280d50002020420484e309d2124c26384df01060f4c218871d0042246c47f818301c625241d940838812138c24981b704de0ca422c8083066e116412581a10bf6112c22482ab03a21c1410781130502095c2cb40838492246a040c0010fad01d6040807503ba0004396407583220114040808301aa01d422c844d066e0ca422c815c810702040228459066e020a03ac07502d6054a0d0c27f01f217ea041c32908b2020c3958797101a1134316824b021e068407c4083865211640e080830e750706226815c8107020c2ae408183820ca4010808110c507060e0800110150706194804508b200240e0844d0092035415b84e3092609b4138c8170dda03ac284426d833a03720e0c7a70de6007449180eb12de206206ec10f01b902060c182ae808b02043f880ed0102070402287208383020411187cd038206144ba87da83831f340e0826d00121ef2136c03b0dc9070643c84e30382124c0748508838300ec3b74179885207940bc81c08103116404082590852046420f82a50c22184c23385e681030204226826d054a185208cc085023109b6042856484d3043c2e2411988aa098408c81f882bb092c31682650852107c11f40818fee09a411187e106520574040872682bb0adc271849302ba246a134c03b0f8502060408070849718b412c85fa8493060c0c289450fa508de0c9810e846710a4316422f8f9a11343e9422d8c5a165c18a86208457170c23185ac84530664114846908ca18c2114c1990c0e11843014207847208bc2ef40ef8b2203bc2c6412f825e081a112c45508a207941ed841c814315742b084610ac901c605080708433203c1948810840f18142c682330bbd070613481c083a318a40e8862a840715842b2845b0ac5078e316862b08be17ea0ebc42108f1074e2a582ad0ac5074622d862c839f152c2b084630ac907262b1856108ce152a0e2c017058907062ef85d3045a18120dec021090d06d613485fa834b06940f185e2834b069411b822d0bb906962e582290ba104be09785db044a17920ccc62d0c52118c2fd418f831e168c0e485d5045617820c7c265031e168a03fc02500fd062e199832b107504163dc81850f9103be231859280e3066412580ef00e101160828199118e00440224167830606140b3402f804e031408082f505a6224416e802e82cf25143e5415585520a52092c2a903ad040e3e580f9084e1e62070c2db0be1036e36c81c50f7503660c18343076902460c2815480ff026400c402988b20cda002c2a90126155a000c00100521c8401480010e4e058c002407580121b12000c001000a23ec05687fe8003000403a8001000a058c00486e080db03a43e6400180da001403f800501b21ffc47c800110a2061404887cc81b300140b18531000221440c287d301230b0405d80e080db0014036807f80fe1f0a036c06d100e1ac400085310ffd01b600288f902c6000435887fc805f0d4c0e84005805200bc39080ad005200bc06d800480af0f2401dc19300ad00be0178005036e033c01d8021020500ee002800900760124370403b80be00140178009019e1b7c1e482890112081a017c02f00da00bc002805f0076225c02086e080eb002436d403b836e01b4101402f80ea001406a805f005e225c36d88eb034a062c092402f805e02b4370803b00261b1a017c091005e14c203ac00500be06dc06a820311d6060c03a87df0792015a03ac08900ea) (q (ReplayFast.packedGroup 6 0xac37480010d8203540758234801b00e40098039011e00e4018802b001a00ac0188039051202240328138801b003435f4065832602bc01d80150792015e460822112c20ee201cc6d1006300c4015803503ba00c4000802b0e5a204401c80d508120cac27188630926060c47f804f00a703ac22487b48073000400f810101da1dac02987c50432248c01c886280a7007c19a84410c2e0c3a01cc1b3030603a41a180f50f6900c60c8802b003e075401880390002021c0c582b309c6124c263828f0686016447f80eb03fe1f2201cc28901aa00e40008057054e1fb40298089035a064c02d80af0a7e0de41ba81a90aa900e606a8289007602240d6819300b6004c0bd80af002a005c008814d04ba04044678039019602fc0344031805601ac000806510721d0401884090ef2138c24988ff01d6022a035c01b01aa033c076806b0e4e01f405686fc80fb0e6c0f0406b819e1c82032c0cf00b1014e1e580928057030c0298191005500e60418650805701f404280650002208415a84e30926142407184e509b60a9c01588230136035401c806b01ca02f422483cb0eea209c0b082c704a1026e4108825011222fc40f8827082e11342ac82250ab500ae0008825018200ac06a408b896a1f42032c0850002019441280d50182208c1e4806b80020074198887d10c2138c0c18493128a09c2032c001103e00ac41183c9025a0c8c032881700d6209a015c001103e022415282b90a661384009802a810f11041e581be80d7110403540858e6a02b439c407d80b201f408e80d5000201e406087ea80fb047400087ed117600744348891072a0e3c042839b00f9021600088390646160c4308183035a07f2041c0ad0ca901f603e82df09d2250c2c1407d820201c61698891016a0c4a035c277066a11ec23f825f0412069202ac2d30165014e00086d680a305340bd4045894a129c24f848d0a0a034a00ac1ad011a005403e400b808a225c022800b07a20f54220833505a62452022c08500160094062803712820a8c029402f830a2142005c02f008a2314013800b08b208c404280370232028410181cf0892086c0a0820b00a101160058045005f002c017802708b221a4150805f0462105c0428560805f00bc0548080805f1eec45c87f5005e03fc06f80a912ca020c151402f84f6062402e800b0f9610d405480ed10521ddc17f882908b205cc22a882d089a14d4285400b8006002c045807080170154001806b0742002c0008891018a0b4c080802f001e07ac20786b301ba23a2035c00300aa224406282d3014e04041ac802f001e07ac20786b901ba077a02ac0550006021c394405580aa026c3f187db010a01aa04dc003004201542bb80d910a1024e19a81aa81071a940b740558006021c3fc400581861eea001c0050006030a002c7bb0007001401a8003010100e606a80eb102d00ae3ba83631049001601a87d90007000c002801b80021faa001c003000a01d400d80d5081213ac2558001065600ac2d287c90a3605143b04003800a016401c8055000a01d400080d50656102411384e30006127c1ce817d0ec100e603a800500aa024c01380cd010a05cc04182a10c9a00e2041c3230e3a0b6c04d81630e9e0cd4041409b8136020e041862081370cd43a840938312000419187ef066a0b4c2d385c080ab0014000871d000a015404981890a7a01d40308323056e089c2718003093e068c36684b5073a1b1a02ac0550e52001402a80610dc50156002807500aa0166000871c80ab0c8c19a81890b8201540d140058fea016400280db0249020e1c182dd01a216a2002c00501fa001403a8083013602ac0d181070ff1037619a844304e902ae05585bc81630b6c2bf862705e61862002c0591176223c02c80b1000903461ef819a81631c7c03a80b1064e1e32058c0750f1a1f9416d88db02fa1d8a02cc0b1003602c444b807500b21f94055878d129e0c9c26a84f9028a260c3b140598df21bd436782d3028a1b24064805906dd02c644b80750db21f9438f894d0a01014e01b808500a502ae16d87e481370b840f4815a8107062438f40758fe200043f3406f80da215c03787f7089a0c9404d406f80da215c03a8459066e01d422c806f085201e422680dc80f300043f640758652026c226845900de01d403c8449034209fc0a9879c80f30ca42ae845900de10a40368445083608a409a8205045a02c4490406f80da05a41948079089a026c03a80010156116419b806d08b201bc041845504be09640f981e5076203441bb88e9027a0c4c0b8812f05260af440d40c380021ee203cc32908b201e4061833681a311640e4822503a5030e19480ab00f2000422c80d10106115412f825903ca0ec40e488e9027a04bc40e40ab817601b2041c18d0286080a03cc4590c56026c03c845b084618a203ac06d0a3a01d422c8083066e0ca40558629082e017a055c44508b2106a041c06d00ea0ca422c833708b2026c03c844b03a2083c061808280eb01b428e8075089a0ca405540d188b201ba04dc4590c5a0964214809a8157116405580d1085203762b2813f0b0e1114182841b0c3e0bcc31840d18156116403782370aca050c0c640ab88b2057411980c280f31164055407580ea064c03c40c388b215740e180ab83c6026e112823e80f325bc194845901360edc22280ab0612) (ReplayFast.packedGroup 6 0x1c00b80db024200641698025006e001c02980a9030600e4010c2cf05aa21bc07a894500420cdc23b8127049e0d7c04f83c48043112408683108033006c00382c7002e036c169805301520a6c10e4017803600240028007058e223c00680eb030a0b4c0de8052800f005c00380f70105001e447800d01e6002400b8007004e038c02b4017800e014c05480190052009c44780070012002c00b80c501a61d4c02680df00ad005e05480090016223c0148019012a005c010802b01660344018849d0946013406d8165004d01360cb8077012d00c608982ff11aa035c06f821702fd00860148019012a008403a83f90105006601c80310152009401b80190296028c43780b9115607ec4aa815f062500c60038052805300dc012886f0172001c03f8099014606c401480a90142234a014c15112b2233c0ef402780120012003c027052a0a84003802903d2002400581f50502009c118800907aa002c22a83370452013a014c459000e009c14a82a100120354220831303d216a408688e91279001e013829505420024014800708b20354220830a800f009c14a82a1046200241ea802900ca0b8400580e905d20134106805504520c34045805900fa02b407180068053002400583370052116401382950542002407e402980ca07940f98027052a0a842d4800901b600a405882e1019203541ac8171084201ec13280a5013a0eac12d81f9009a03ec018809100c502960fb80cd0b520d640f28027052a0a8421080a501b101ee0138295054216a40588029001203540fb80cd03e611041bb807b01ba0954129846d085e238c0e2818081bb0374033407b8162032403d8066819302c401480db004e0a5415085a903ca002412b826304ba032406a809d88de23a404e40c9800611041ac81d681630024005833680cb009c14a82a10012002c079806508b209fc00083d5046217bc19b80090016116413f80010c060bbc2fd40298012002c01440658012002c032817d023d02761d58477031d019603382e101c203cc004800b00ca008c048c0db0012099c04880c902fa01e2032c0090016008c06d8027052a0a842d480cd0012002c07f81030882091c03d80dd0476221c23a846d00ca041431283690162026a032c065013a239206ec0dd05b617d206ec07101360da4300407b804e0a5423b847300f607e402680dd020b0b6c03a40dd8bee15cc17985e880f701ec06e41038542002406a40ff8012002c08180ff064e01c408283f50842079c1bb816d06d2026a082c2e9009a0372081c88704f2083c17440ff8bd617c417282e70bfa08542ba40e181e60024005827f0002022c02c82e1066e02b419380e081e703cc086830c81fb02ec06a40fb81f603f417382e50ad606e42b840fd81fa0bb42dd81b90b3903f62b381b90ad903ee07d80fd05e6166c0dc85b881fb167c0dc85be81f715a40dc856e81e7002400583370886069a06ec5430a9a0b942a2406b818201aa028c05107d10366471844f029d03561e8800280af002c06d805711fe014a02bc4970952008c0b28074807b0bfc01e401580ae005205fc0dd009202fa02dc0d301aa030406c40418156026c020806880af06741398089001200ec046805b02660f2400b8011042203cc0ba4015811200ec0c980af002a0f2408a8056811f0614483406580e2023c064806481f321a442b82a881e703fc482402d805a0b4c07b809902b2057c0b040ef81b603ec041403d850e00f204bc1db012d03a6214830a8003000408140df800207ba06ec001108d036e00087ca81b300043a540d580021d22069c0010e19034600086fe8197000435b40c5800219b2061c0010fe902fe0008832816b00043d640b380021d12056c001108502ae00087a8814f000441440a180021a9204dc0011081024e000884881230004409408f80021df2045c0010f6102160008776810700043b1408180021dea03ec0010f0501e6000876c80e3000441e406b800220d2034c001105d019e00087e480cb000441840638002203a030c0010d550166000883680a700043ec404f80021fe2023c0010fed00e6000868a805f0004397402b8002194a011c0010f19006e00086d8801b1c7c000c00d0046000400d802b005e00e4120400d809e006c0068009008e008a027c00d0012002c06a40238056003401180588037006c0404047804200ac198854f0566060c2718493009e014c031403988921f22015c00d0056006c0ca402b808e018401c802b00c2006c006887d09c6124c033890d0f8e12d40ec406180360a44006402b8056223c00640478152003201cc00d036e002c00d8788805700ac01a801b0e3500c60058784803701e4000801b005605dc05d800d001603543dc871d01221f2200dc7eb0056006c01c827d006100e600680270b4900c601887b9030e1f22018c00d0016011c06a401b8056006c1cd8891068603cc15a84e310b200c430d871c80630434038402b8012003600086d7001a01640188039052e01e2006c00d0056018401cc0010dae006c0ee80310176003401580010e3a00040db810511d500c6040800d80021b5c0068157006100360068109000200e436082c1001b000401c800d03ba1b02006c03900020034374802f804200ba01cc1dd00b200c44ba8183000206dc15a84e3009e1124082400d80720644000800d0062))) (q (q (ReplayFast.packedGroup 4 0xbfc01480090036011c033804b010e013a008c0150022002445d8084802b009401482890026005400e40138052004c00880810056029c0108015015500ae014800901f1004e04d800900361244267801300e2259c0344013892a13240148013079200ac053806d049a02b41a1842c80571474014c07500ce009400980c300ba002400d803d0736011a013c025003b007401140258022020a00ec01301ca002400d801d05fe14340898044804316bc009c191001900460c8800d0b02045401580f70022160408a8053096a036c0098009054e0804012826b01d6071c036401181da06441008011017e03040234011804206b400981b703aa002404680af0326004410f83fd00a20b340aa40138026009c1e482010012006c0208191005a00c2013c02b0402009c004801b066e01040c8806f005200b60e6805a8057009c049804900b100a6100802700b201bc0184027804e00ac190802d00a6021c25a80db0b020444014819100b500a6004801b019e02d405e80eb005100c603580be8057009c0c880f712b6016c016802500a500a60d78128804f022408a827701e20cd40a34025819e02fa010c0610092032a00cc1890235005e00f85248017002400540078036005c06d8121003200dc012800705a6223c029802b0152065c01040198036) (ReplayFast.packedGroup 3 0x160048023000a002c0298007001e122c249808f0a02036c05d80c2801f002401188a7000d002e003803300860074003808f0b5e03ba004c00b00360404004805300ea253c16d84d9091e006400b82c7016e003a00bc00b003600cc00b40198012014c03a82db0016006c0198019058e005a00cc00900a60074080801908920c4a00cc00900a60074080814901da013c189806d12960eb406381228013002444883431102002c00d8005001a00640234009801603e406140038012000a000c009000100760048034802b002403c4013801209fa002c009000900460178009805200241e4803b004e004a004c0130022)) (q (ReplayFast.packedGroup 2 0x4c4488869028a042c1c782d10029000e22c8005001600440ee801d00a62244434838f00050036002800b126e0042005c005001a011c085800b05a60514434889106860024011800700e6020c06d826701ce0aec02f838f0b1a07b418984710025002e029801d03ba00240298023000a001c00f84890165) (ReplayFast.packedGroup 1 0x19c0048023000e00fc002800b0022077400e80531176003406d80050016004400481dd003a014c01180030002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14284 : (runProg 6 (evenMask 217) (s14284,get4 s14284 0) p14284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4005 := (m.poolC true [7, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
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
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h56 h71 h74 h82 h85 h103 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s14284 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7561 u18 18) u82 82),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z1402 27),(R u121 Z2980 121),(R Z5743 u56 56)⟩,⟨(R u71 Z381 71),Z1657,Z3317,(R (R (R Z6365 u18 18) u82 82) u99 99)⟩,⟨(R u110 (R u74 Z710 74) 110),(R u37 Z2296 37),Z3780,(R Z6927 u111 111)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z2656,Z5033,(R (R Z7375 u104 104) u119 119)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7737 u99 99),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1496,(R Z3102 u108 108),(R Z5819 u56 56)⟩,⟨(R u74 Z506 74),Z1860,Z3446,(R (R (R Z6396 u18 18) u82 82) u119 119)⟩,⟨Z777,Z2435,Z3854,(R (R (R Z6954 u18 18) u82 82) u111 111)⟩,⟨Z1141,Z2753,(R Z5421 u36 36),(R Z7442 u119 119)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R (R Z7810 u104 104) u111 111) u119 119),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,Z1520,(R u110 Z3198 110),(R Z6022 u119 119)⟩,⟨(R u74 Z593 74),(R u121 Z2093 121),Z3613,(R Z6722 u99 99)⟩,⟨Z822,(R (R Z2537 u97 97) u117 117),(R (R Z4849 u8 8) u36 36),(R Z7006 u99 99)⟩,⟨Z1234,(R (R Z2827 u39 39) u56 56),(R Z5490 u56 56),(R (R Z7509 u18 18) u82 82)⟩⟩,⟨⟨Z247,(R u91 Z1597 91),Z3270,(R (R Z6293 u18 18) u82 82)⟩,⟨(R (R Z669 u69 69) u109 109),(R (R (R Z2221 u99 99) u108 108) u111 111),Z3689,(R (R (R Z6804 u18 18) u82 82) u119 119)⟩,⟨(R Z1013 u18 18),(R Z2592 u82 82),(R (R Z4898 u8 8) u56 56),(R (R (R Z7311 u18 18) u82 82) u99 99)⟩,⟨(R u27 Z1377 27),(R u121 Z2935 121),Z5661,(R (R (R Z7529 u18 18) u82 82) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z7566 u18 18) u82 82) u119 119),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z1424 91),(R u57 (R u27 Z3003 27) 57),(R Z5761 u36 36)⟩,⟨(R u71 Z387 71),Z1712,Z3351,(R (R (R Z6371 u18 18) u82 82) u104 104)⟩,⟨(R u74 Z714 74),(R u110 Z2371 110),Z3799,Z6936⟩,⟨Z1111,Z2676,(R Z5078 u36 36),(R (R Z7401 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z7743 u104 104) u111 111),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1504,(R u121 Z3132 121),(R Z5847 u56 56)⟩,⟨(R u74 Z510 74),(R (R (R Z1869 u99 99) u104 104) u108 108),Z3472,(R Z6562 u119 119)⟩,⟨(R Z799 u8 8),Z2443,Z3873,(R (R Z6958 u18 18) u82 82)⟩,⟨Z1157,(R (R Z2777 u38 38) u56 56),Z5443,(R (R Z7463 u104 104) u111 111)⟩⟩,⟨⟨⟨Z182,(R (R Z7817 u104 104) u119 119),Z182,Z182⟩,Z1539,(R u110 Z3204 110),(R (R Z6046 u18 18) u82 82)⟩,⟨(R u74 Z605 74),(R u44 Z2119 44),Z3635,(R Z6771 u104 104)⟩,⟨(R (R Z852 u18 18) u21 21),Z2558,(R Z4854 u8 8),(R Z7013 u104 104)⟩,⟨Z1248,Z2898,Z5587,(R (R (R Z7513 u18 18) u82 82) u99 99)⟩⟩,⟨⟨(R Z272 u38 38),Z1621,Z3283,Z6306⟩,⟨Z679,(R u44 Z2229 44),Z3694,(R Z6830 u99 99)⟩,⟨Z1032,Z2600,Z4944,(R (R (R Z7318 u18 18) u82 82) u119 119)⟩,⟨(R u91 Z1381 91),(R u121 Z2945 121),Z5717,(R (R (R Z7535 u18 18) u82 82) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7655 u99 99) u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1428 91),(R u121 (R u91 Z3038 91) 121),(R (R Z5783 u36 36) u56 56)⟩,⟨Z396,(R Z1737 u38 38),Z3372,(R (R Z6385 u18 18) u82 82)⟩,⟨Z724,(R u110 (R (R Z2379 u102 102) u109 109) 110),Z3816,Z6942⟩,⟨(R u85 Z1124 85),Z2686,(R Z5187 u56 56),(R (R Z7407 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7772 u99 99) u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1509,Z3158,(R Z5870 u56 56)⟩,⟨(R u91 Z554 91),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z3509,(R Z6592 u99 99)⟩,⟨Z804,(R u44 Z2453 44),(R Z4005 u8 8),(R Z6983 u99 99)⟩,⟨(R u71 Z1182 71),(R (R Z2800 u102 102) u117 117),(R Z5467 u36 36),(R Z7467 u104 104)⟩⟩,⟨⟨Z188,(R u27 Z1558 27),(R (R Z3258 u111 111) u119 119),(R Z6068 u99 99)⟩,⟨Z634,(R u74 Z2152 74),Z3644,(R (R Z6794 u18 18) u82 82)⟩,⟨(R u27 Z938 27),Z2570,(R (R Z4860 u8 8) u36 36),(R Z7036 u119 119)⟩,⟨Z1252,(R (R Z2908 u104 104) u119 119),Z5601,(R (R Z7519 u18 18) u82 82)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z1640,Z3306,Z6340⟩,⟨(R u110 Z701 110),(R u44 Z2236 44),Z3733,Z6844⟩,⟨(R Z1037 u82 82),Z2618,Z4963,(R Z7348 u111 111)⟩,⟨(R u91 Z1385 91),(R u57 Z2954 57),Z5725,(R (R (R (R Z7541 u18 18) u82 82) u104 104) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z7695 u119 119),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u85 Z1475 85),Z3074,(R Z5792 u56 56)⟩,⟨(R u74 (R u65 Z437 65) 74),(R (R Z1763 u97 97) u102 102),Z3378,(R (R Z6390 u18 18) u82 82)⟩,⟨(R u71 Z758 71),(R Z2404 u39 39),Z3833,(R (R Z6948 u18 18) u82 82)⟩,⟨(R u85 Z1131 85),Z2694,(R (R Z5378 u36 36) u56 56),(R Z7426 u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7788 u99 99) u111 111),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1514,Z3186,(R (R Z5974 u18 18) u82 82)⟩,⟨(R u44 Z572 44),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),Z3550,(R Z6628 u104 104)⟩,⟨Z813,(R u57 Z2490 57),(R Z4788 u8 8),(R Z6996 u111 111)⟩,⟨Z1212,(R (R Z2804 u102 102) u117 117),Z5473,(R (R (R Z7503 u18 18) u82 82) u99 99)⟩⟩,⟨⟨Z192,(R u91 Z1586 91),Z3264,Z6234⟩,⟨Z647,(R u44 Z2172 44),Z3651,(R (R (R Z6798 u18 18) u82 82) u104 104)⟩,⟨Z985,Z2584,(R (R Z4865 u8 8) u36 36),Z7303⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u121 Z2930 121),Z5636,(R (R (R Z7523 u18 18) u82 82) u104 104)⟩⟩,⟨⟨(R u103 (R u71 Z335 71) 103),Z1653,Z3312,(R (R Z6358 u18 18) u82 82)⟩,⟨(R u110 Z706 110),(R u44 (R Z2249 u36 36) 44),Z3754,(R Z6862 u104 104)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z2645 u99 99) u119 119),Z5022,(R Z7367 u99 99)⟩,⟨(R u91 Z1392 91),(R u121 Z2976 121),Z5733,(R (R (R Z7545 u18 18) u82 82) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z7562 u18 18) u82 82) u119 119),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z1403 27),(R u121 Z2981 121),(R Z5747 u56 56)⟩,⟨(R u71 Z382 71),Z1658,Z3322,(R (R (R Z6368 u18 18) u82 82) u99 99)⟩,⟨Z711,(R Z2299 u46 46),Z3784,Z6928⟩,⟨Z1095,Z2662,Z5039,(R Z7376 u104 104)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7738 u99 99),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1500,(R Z3103 u108 108),Z5820⟩,⟨(R u74 Z507 74),(R (R (R Z1865 u99 99) u104 104) u108 108),Z3469,Z6524⟩,⟨Z781,(R u44 Z2440 44),Z3858,(R (R Z6955 u18 18) u82 82)⟩,⟨(R Z1147 u82 82),Z2771,Z5431,(R Z7445 u104 104)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z7811 u104 104) u111 111),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1524,(R u110 Z3200 110),Z6042⟩,⟨Z596,(R u121 Z2106 121),Z3620,(R Z6726 u111 111)⟩,⟨Z823,Z2541,(R Z4850 u8 8),(R (R Z7007 u99 99) u119 119)⟩,⟨Z1241,(R (R Z2829 u39 39) u56 56),(R Z5503 u56 56),(R (R (R Z7510 u18 18) u82 82) u119 119)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u91 Z1598 91),Z3271,(R (R Z6294 u18 18) u82 82)⟩,⟨Z671,(R u44 Z2224 44),Z3690,(R (R Z6805 u18 18) u82 82)⟩,⟨Z1021,(R Z2593 u82 82),(R (R Z4899 u8 8) u56 56),(R (R (R Z7312 u18 18) u82 82) u104 104)⟩,⟨(R u91 Z1378 91),(R u121 Z2936 121),Z5691,(R (R Z7530 u18 18) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7643 u99 99),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u91 Z1425 91),(R u57 (R u27 Z3012 27) 57),(R (R Z5764 u36 36) u56 56)⟩,⟨Z390,(R (R Z1733 u36 36) u38 38),Z3352,(R (R (R Z6372 u18 18) u82 82) u104 104)⟩,⟨(R u110 (R u74 Z715 74) 110),(R u110 (R (R Z2376 u102 102) u109 109) 110),Z3810,(R Z6937 u99 99)⟩,⟨Z1115,Z2679,(R Z5138 u36 36),(R (R (R Z7402 u18 18) u82 82) u99 99)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7745 u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1505,(R u121 Z3138 121),(R Z5848 u56 56)⟩,⟨(R u74 Z511 74),(R (R Z1870 u104 104) u108 108),Z3475,(R (R Z6572 u99 99) u104 104)⟩,⟨(R Z801 u8 8),Z2444,Z3875,Z6972⟩,⟨(R (R Z1169 u7 7) u21 21),Z2792,Z5452,(R Z7464 u104 104)⟩⟩,⟨⟨Z183,Z1544,Z3211,(R (R Z6047 u18 18) u82 82)⟩,⟨Z608,(R u44 Z2131 44),Z3639,Z6776⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2563 u18 18),(R (R Z4855 u8 8) u56 56),(R (R Z7014 u104 104) u119 119)⟩,⟨Z1249,Z2900,Z5591,(R (R (R Z7514 u18 18) u82 82) u104 104)⟩⟩,⟨⟨(R Z294 u69 69),Z1622,(R Z3288 u56 56),(R Z6314 u99 99)⟩,⟨Z685,(R u44 Z2230 44),Z3696,Z6836⟩,⟨Z1033,Z2606,Z4949,(R Z7334 u99 99)⟩,⟨(R u91 Z1382 91),(R u57 Z2947 57),Z5718,(R (R (R Z7536 u18 18) u82 82) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7662 u104 104) u111 111),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1429 91),(R u121 (R u91 Z3040 91) 121),(R (R Z5784 u36 36) u56 56)⟩,⟨(R Z405 u104 104),Z1752,Z3373,(R (R Z6387 u18 18) u82 82)⟩,⟨Z728,(R u110 (R (R Z2380 u102 102) u109 109) 110),Z3823,Z6943⟩,⟨(R u85 Z1125 85),Z2688,(R Z5189 u56 56),(R (R Z7408 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7773 u99 99) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1510,Z3167,(R Z5871 u56 56)⟩,⟨(R u91 Z557 91),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3515,(R Z6600 u99 99)⟩,⟨Z809,Z2455,(R (R Z4011 u8 8) u36 36),Z6988⟩,⟨(R u85 (R u71 Z1186 71) 85),(R Z2801 u117 117),(R Z5468 u36 36),(R (R Z7481 u111 111) u119 119)⟩⟩,⟨⟨Z189,(R u91 Z1580 91),(R Z3260 u111 111),(R Z6072 u104 104)⟩,⟨Z640,(R u110 (R u74 Z2161 74) 110),Z3645,(R (R Z6795 u18 18) u82 82)⟩,⟨(R u27 Z945 27),Z2573,(R (R Z4861 u8 8) u36 36),(R (R Z7293 u18 18) u82 82)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z2909 u104 104) u119 119),(R Z5604 u56 56),(R (R (R Z7520 u18 18) u82 82) u119 119)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z1646,Z3307,(R Z6342 u119 119)⟩,⟨(R u74 Z702 74),(R u44 Z2239 44),Z3750,(R Z6846 u119 119)⟩,⟨(R Z1038 u82 82),(R (R Z2641 u99 99) u119 119),Z5004,Z7350⟩,⟨(R u91 Z1387 91),(R u121 Z2973 121),Z5727,(R (R (R Z7542 u18 18) u82 82) u104 104)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7701 u99 99),Z35,Z35⟩,(R u85 Z1481 85),(R Z3099 u108 108),Z5793⟩,⟨(R u74 (R u65 Z441 65) 74),(R (R Z1786 u36 36) u39 39),Z3380,(R (R Z6391 u18 18) u82 82)⟩,⟨(R u71 Z761 71),(R Z2406 u39 39),Z3835,(R (R Z6949 u18 18) u82 82)⟩,⟨Z1135,(R u37 Z2703 37),Z5382,(R Z7429 u111 111)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7790 u99 99) u111 111),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1515,(R u110 Z3192 110),(R (R Z5976 u18 18) u82 82)⟩,⟨Z582,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3572,(R Z6696 u119 119)⟩,⟨Z817,(R u121 Z2516 121),(R Z4798 u8 8),(R Z6999 u119 119)⟩,⟨(R (R Z1225 u8 8) u56 56),Z2817,Z5478,(R (R (R Z7504 u18 18) u82 82) u104 104)⟩⟩,⟨⟨Z193,(R u91 Z1590 91),Z3265,Z6282⟩,⟨Z656,(R u44 Z2175 44),Z3661,(R (R (R Z6801 u18 18) u82 82) u111 111)⟩,⟨Z989,(R Z2589 u82 82),(R (R Z4867 u8 8) u36 36),Z7304⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u121 Z2931 121),(R Z5648 u56 56),(R (R (R Z7526 u18 18) u82 82) u111 111)⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),Z1654,Z3314,(R (R Z6360 u18 18) u82 82)⟩,⟨(R u110 Z707 110),(R u37 Z2287 37),Z3756,(R (R Z6918 u18 18) u82 82)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z2647,Z5026,(R (R Z7372 u104 104) u111 111)⟩,⟨(R u91 Z1393 91),(R u121 Z2977 121),(R Z5734 u56 56),(R (R (R Z7557 u18 18) u82 82) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7563 u18 18) u82 82),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u91 Z1421 91),(R u121 Z2982 121),(R Z5748 u56 56)⟩,⟨(R u71 Z384 71),(R u37 (R u1 Z1666 1) 37),Z3326,(R (R (R Z6369 u18 18) u82 82) u104 104)⟩,⟨(R u110 Z712 110),(R u110 Z2367 110),Z3786,(R Z6930 u119 119)⟩,⟨Z1109,(R (R Z2670 u36 36) u56 56),(R Z5051 u56 56),(R (R Z7399 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z7739 u99 99) u119 119),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1501,(R u57 Z3111 57),(R Z5828 u56 56)⟩,⟨(R u74 Z508 74),(R (R (R Z1866 u99 99) u104 104) u108 108),Z3470,(R Z6540 u104 104)⟩,⟨Z789,(R u44 Z2441 44),Z3866,(R (R Z6956 u18 18) u82 82)⟩,⟨Z1148,(R (R Z2774 u38 38) u56 56),Z5432,(R Z7448 u111 111)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z7813 u104 104) u119 119),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,Z1533,(R u110 Z3201 110),Z6044⟩,⟨(R u74 Z602 74),(R (R Z2112 u97 97) u109 109),Z3632,(R Z6729 u119 119)⟩,⟨Z824,Z2547,(R Z4851 u8 8),(R (R Z7011 u104 104) u111 111)⟩,⟨Z1245,(R (R Z2830 u39 39) u56 56),(R Z5505 u56 56),(R (R Z7511 u18 18) u82 82)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z1606,Z3274,(R (R Z6295 u18 18) u82 82)⟩,⟨Z673,(R u44 Z2226 44),Z3691,(R Z6824 u111 111)⟩,⟨Z1022,Z2594,(R (R Z4900 u8 8) u56 56),(R (R Z7316 u18 18) u82 82)⟩,⟨(R u91 Z1379 91),(R u121 Z2939 121),(R Z5703 u56 56),(R (R (R (R Z7531 u18 18) u82 82) u99 99) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7650 u119 119),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1426 91),(R u57 (R u27 Z3014 27) 57),(R (R Z5775 u36 36) u56 56)⟩,⟨Z391,(R (R Z1734 u36 36) u38 38),Z3353,(R (R (R Z6382 u18 18) u82 82) u111 111)⟩,⟨(R u110 (R u74 Z716 74) 110),(R u110 (R (R Z2377 u102 102) u109 109) 110),Z3811,(R Z6938 u104 104)⟩,⟨(R (R Z1117 u18 18) u21 21),Z2681,(R Z5144 u56 56),(R (R (R Z7403 u18 18) u82 82) u104 104)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z7746 u104 104) u119 119),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1507,(R u121 Z3144 121),(R Z5849 u56 56)⟩,⟨(R u91 Z544 91),(R u37 Z1885 37),Z3483,(R (R Z6582 u99 99) u111 111)⟩,⟨(R Z802 u8 8),Z2445,Z3881,(R Z6973 u99 99)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z2794,(R Z5460 u56 56),(R Z7465 u104 104)⟩⟩,⟨⟨Z185,Z1550,Z3219,(R (R Z6048 u18 18) u82 82)⟩,⟨(R Z616 u108 108),(R u110 Z2148 110),Z3641,(R (R Z6779 u18 18) u82 82)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2565 u18 18),(R Z4856 u8 8),(R (R Z7029 u111 111) u119 119)⟩,⟨Z1250,Z2903,(R Z5594 u56 56),(R (R (R Z7517 u18 18) u82 82) u111 111)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z1623,Z3300,(R Z6320 u104 104)⟩,⟨(R u74 Z698 74),(R u44 Z2233 44),Z3726,(R Z6839 u99 99)⟩,⟨Z1034,Z2613,Z4957,(R Z7335 u104 104)⟩,⟨(R u91 Z1383 91),(R u57 Z2948 57),Z5720,(R (R (R (R Z7537 u18 18) u82 82) u99 99) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7665 u104 104) u119 119),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1430 91),(R u121 (R u91 Z3041 91) 121),(R (R Z5785 u36 36) u56 56)⟩,⟨Z406,(R (R Z1760 u97 97) u102 102),Z3375,(R (R Z6388 u18 18) u82 82)⟩,⟨(R u71 Z752 71),Z2401,Z3824,(R Z6944 u119 119)⟩,⟨(R u85 Z1129 85),Z2689,(R Z5264 u56 56),(R (R (R Z7409 u18 18) u82 82) u119 119)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z7774 u99 99) u104 104) u119 119),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1511,Z3173,Z5942⟩,⟨Z560,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z3528,(R Z6620 u104 104)⟩,⟨Z811,(R u110 Z2477 110),(R Z4719 u56 56),(R Z6992 u99 99)⟩,⟨(R u85 (R u71 Z1188 71) 85),(R (R Z2802 u102 102) u117 117),(R Z5470 u36 36),(R (R Z7501 u18 18) u82 82)⟩⟩,⟨⟨Z190,(R u91 Z1584 91),(R (R Z3262 u111 111) u119 119),(R Z6084 u111 111)⟩,⟨Z642,(R u110 (R u74 Z2162 74) 110),Z3647,(R (R Z6796 u18 18) u82 82)⟩,⟨(R u91 Z971 91),Z2578,(R (R Z4863 u8 8) u36 36),Z7297⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z2910 u104 104) u119 119),Z5606,(R (R Z7521 u18 18) u82 82)⟩⟩,⟨⟨(R u71 Z332 71),Z1648,Z3309,(R (R Z6354 u18 18) u82 82)⟩,⟨(R u74 Z703 74),(R u44 Z2242 44),Z3752,(R (R Z6848 u99 99) u104 104)⟩,⟨(R Z1039 u82 82),(R Z2642 u119 119),Z5005,(R Z7353 u99 99)⟩,⟨(R u91 Z1388 91),(R u121 Z2974 121),(R Z5728 u56 56),(R (R (R Z7543 u18 18) u82 82) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7703 u99 99) u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1482 85),Z3100,Z5799⟩,⟨(R u65 Z450 65),(R (R Z1787 u36 36) u39 39),Z3441,(R (R Z6392 u18 18) u82 82)⟩,⟨(R u71 Z764 71),(R Z2407 u39 39),Z3839,(R (R (R Z6950 u18 18) u82 82) u99 99)⟩,⟨Z1136,(R u37 Z2712 37),Z5387,(R Z7432 u119 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7808 u104 104) u111 111),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1517,Z3193,(R Z5994 u99 99)⟩,⟨(R u44 Z583 44),(R u57 Z2070 57),Z3574,(R Z6704 u119 119)⟩,⟨Z818,(R u121 Z2523 121),(R (R Z4809 u8 8) u56 56),(R (R Z7001 u99 99) u104 104)⟩,⟨(R (R Z1227 u8 8) u56 56),Z2821,(R Z5484 u56 56),(R (R (R Z7507 u18 18) u82 82) u111 111)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u91 Z1591 91),Z3267,(R Z6286 u119 119)⟩,⟨(R Z665 u69 69),(R (R (R Z2217 u99 99) u108 108) u111 111),Z3663,(R (R Z6802 u18 18) u82 82)⟩,⟨Z1008,(R Z2590 u82 82),(R (R Z4885 u8 8) u56 56),(R (R Z7308 u18 18) u82 82)⟩,⟨(R u74 Z1345 74),(R u121 Z2932 121),Z5656,(R (R Z7527 u18 18) u82 82)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z1655,Z3315,(R (R Z6362 u18 18) u82 82)⟩,⟨(R u74 Z708 74),(R u37 Z2290 37),Z3775,(R Z6923 u99 99)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z2649,Z5029,(R Z7373 u104 104)⟩,⟨Z1394,(R u121 Z2978 121),Z5735,(R (R (R Z7558 u18 18) u82 82) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7564 u18 18) u82 82) u119 119),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1423 91),Z2999,(R Z5749 u56 56)⟩,⟨(R u71 Z385 71),(R u37 (R u1 Z1672 1) 37),Z3341,(R (R (R Z6370 u18 18) u82 82) u104 104)⟩,⟨(R u110 Z713 110),(R u110 Z2368 110),Z3795,(R (R Z6932 u18 18) u82 82)⟩,⟨Z1110,(R (R Z2673 u36 36) u56 56),(R Z5053 u56 56),(R (R Z7400 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7740 u99 99),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1502,(R u57 Z3117 57),(R Z5832 u56 56)⟩,⟨(R u74 Z509 74),(R (R Z1867 u99 99) u104 104),Z3471,Z6558⟩,⟨Z793,(R u44 Z2442 44),Z3868,(R (R (R Z6957 u18 18) u82 82) u119 119)⟩,⟨Z1155,(R (R Z2776 u38 38) u56 56),Z5441,(R Z7451 u119 119)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z7815 u104 104) u119 119),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,Z1536,(R u110 Z3203 110),(R (R Z6045 u18 18) u82 82)⟩,⟨(R u74 Z603 74),Z2117,Z3633,(R (R Z6765 u18 18) u82 82)⟩,⟨Z827,Z2553,(R Z4853 u8 8),(R Z7012 u104 104)⟩,⟨Z1247,Z2896,Z5561,(R (R Z7512 u18 18) u82 82)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z1620,Z3277,(R (R Z6296 u18 18) u82 82)⟩,⟨Z674,(R u44 Z2227 44),Z3692,Z6829⟩,⟨Z1025,Z2595,Z4943,(R (R Z7317 u18 18) u82 82)⟩,⟨(R u91 Z1380 91),(R u121 Z2942 121),(R (R Z5713 u36 36) u56 56),(R (R (R (R Z7534 u18 18) u82 82) u99 99) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7652 u99 99) u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1427 91),(R u121 (R u91 Z3029 91) 121),(R (R Z5779 u36 36) u56 56)⟩,⟨Z393,(R (R Z1735 u36 36) u38 38),Z3359,(R (R (R Z6384 u18 18) u82 82) u111 111)⟩,⟨(R u110 Z717 110),(R u110 (R Z2378 u109 109) 110),Z3813,(R Z6941 u111 111)⟩,⟨(R u85 Z1123 85),Z2685,(R Z5174 u56 56),(R (R (R Z7406 u18 18) u82 82) u111 111)⟩⟩,⟨⟨⟨Z88,(R (R (R Z7771 u99 99) u104 104) u111 111),Z88,Z88⟩,Z1508,(R (R Z3155 u109 109) u117 117),(R Z5869 u56 56)⟩,⟨(R u91 Z550 91),(R (R (R u37 Z1888 37) u38 38) u39 39),Z3508,(R Z6590 u99 99)⟩,⟨(R Z803 u8 8),(R u44 Z2452 44),Z3891,(R Z6974 u104 104)⟩,⟨(R u71 Z1180 71),Z2797,Z5462,(R (R Z7466 u104 104) u119 119)⟩⟩,⟨⟨Z187,Z1552,Z3241,(R Z6066 u99 99)⟩,⟨Z625,(R u110 (R u74 Z2150 74) 110),Z3642,(R Z6785 u104 104)⟩,⟨Z936,Z2568,(R Z4858 u8 8),Z7033⟩,⟨Z1251,(R (R Z2906 u104 104) u119 119),Z5596,(R (R Z7518 u18 18) u82 82)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z1626,Z3304,Z6338⟩,⟨Z699,(R u44 Z2235 44),Z3727,(R Z6843 u111 111)⟩,⟨Z1035,Z2616,Z4958,(R Z7338 u111 111)⟩,⟨(R u91 Z1384 91),(R u57 Z2951 57),(R Z5721 u56 56),(R (R (R Z7538 u18 18) u82 82) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7688 u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1447,(R u44 Z3069 44),Z5789⟩,⟨(R u74 (R u65 Z434 65) 74),(R (R Z1761 u97 97) u102 102),Z3376,(R (R Z6389 u18 18) u82 82)⟩,⟨(R u71 Z755 71),(R Z2403 u39 39),Z3830,(R (R Z6947 u18 18) u82 82)⟩,⟨(R u85 Z1130 85),Z2692,(R Z5294 u56 56),Z7424⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z7775 u99 99) u104 104),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1513,(R Z3181 u46 46),(R (R Z5973 u18 18) u82 82)⟩,⟨Z565,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z3536,(R (R Z6624 u104 104) u119 119)⟩,⟨Z812,(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R Z4758 u8 8) u36 36),(R Z6993 u104 104)⟩,⟨Z1201,(R (R Z2803 u102 102) u117 117),(R Z5472 u36 36),(R (R Z7502 u18 18) u82 82)⟩⟩,⟨⟨Z191,(R u91 Z1585 91),(R (R Z3263 u111 111) u119 119),(R Z6094 u119 119)⟩,⟨Z644,Z2170,Z3649,(R (R (R Z6797 u18 18) u82 82) u99 99)⟩,⟨(R u91 Z977 91),Z2579,(R (R (R Z4864 u8 8) u36 36) u56 56),(R Z7299 u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u57 Z2929 57),(R Z5634 u56 56),(R (R (R Z7522 u18 18) u82 82) u99 99)⟩⟩,⟨⟨(R u71 Z334 71),Z1652,Z3310,(R (R Z6356 u18 18) u82 82)⟩,⟨(R u110 (R u74 Z704 74) 110),(R u44 (R Z2245 u36 36) 44),Z3753,(R (R Z6861 u104 104) u119 119)⟩,⟨(R Z1041 u82 82),(R Z2644 u99 99),Z5021,(R Z7354 u104 104)⟩,⟨(R u91 Z1389 91),(R u121 Z2975 121),Z5729,(R (R (R (R Z7544 u18 18) u82 82) u104 104) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7736 u99 99) u111 111),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1493 85),(R Z3101 u108 108),(R Z5813 u56 56)⟩,⟨(R u74 Z495 74),(R (R Z1788 u36 36) u39 39),Z3443,(R (R (R Z6394 u18 18) u82 82) u119 119)⟩,⟨(R Z773 u111 111),(R Z2408 u39 39),Z3841,(R (R (R Z6951 u18 18) u82 82) u104 104)⟩,⟨Z1137,(R u37 Z2714 37),Z5394,Z7441⟩⟩,⟨⟨⟨Z141,(R (R Z7809 u104 104) u111 111),Z141,Z141⟩,Z1518,(R u110 Z3194 110),Z6018⟩,⟨(R u74 Z592 74),(R u57 Z2076 57),Z3603,(R (R Z6717 u18 18) u82 82)⟩,⟨Z821,(R u121 Z2529 121),(R (R Z4816 u8 8) u36 36),(R (R Z7004 u99 99) u111 111)⟩,⟨Z1232,Z2824,Z5485,(R (R Z7508 u18 18) u82 82)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u91 Z1592 91),Z3268,(R Z6288 u119 119)⟩,⟨(R (R Z666 u69 69) u109 109),(R (R Z2219 u108 108) u111 111),Z3665,(R (R Z6803 u18 18) u82 82)⟩,⟨(R Z1011 u18 18),(R Z2591 u82 82),(R Z4888 u8 8),(R (R Z7310 u18 18) u82 82)⟩,⟨(R Z1355 u82 82),(R u121 Z2933 121),(R Z5659 u56 56),(R (R Z7528 u18 18) u82 82)⟩⟩,⟨⟨(R u71 Z380 71),Z1656,Z3316,(R (R Z6364 u18 18) u82 82)⟩,⟨(R u74 Z709 74),(R u37 Z2291 37),Z3776,(R Z6924 u104 104)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z2651,(R Z5032 u56 56),(R Z7374 u104 104)⟩,⟨(R u27 Z1399 27),(R u121 Z2979 121),Z5736,(R (R (R (R Z7559 u18 18) u82 82) u111 111) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14284 ok14284)
