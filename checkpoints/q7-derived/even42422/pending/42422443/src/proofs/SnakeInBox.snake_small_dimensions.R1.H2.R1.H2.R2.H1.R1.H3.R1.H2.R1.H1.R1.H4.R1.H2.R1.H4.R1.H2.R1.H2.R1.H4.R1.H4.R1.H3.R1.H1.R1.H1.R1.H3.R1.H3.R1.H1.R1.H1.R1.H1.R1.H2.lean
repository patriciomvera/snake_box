import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s23733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423370384) (lf 57349) (lf 57349)) (node (lf 1548429) (lf 7895990175650529263644) (lf 1548429) (lf 1548429)) (node (lf 134155184283844) (lf 127552744914956) (lf 134155184283844) (lf 134155184283844)) (lf 16980549861)) (node (node (lf 106507) (lf 1135014320159031342) (lf 106507) (lf 106507)) (node (lf 4362543145) (lf 8265105202209998159902) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 130852622024736) (lf 69825364418591) (lf 69825364418591)) (lf 9335178535360133824700)) (node (node (lf 33537319477261) (lf 1135032463510175844) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953575599) (lf 9150422829054728552500) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079493) (lf 103364830920736) (lf 134706081079493) (lf 134706081079493)) (lf 3326217)) (node (node (lf 1859747) (lf 6420178589958019465240) (lf 1859747) (lf 1859747)) (node (lf 128106595147973) (lf 1144046261780856928) (lf 128106595147973) (lf 128106595147973)) (node (lf 2056427) (lf 7305793448880598712356) (lf 2056427) (lf 2056427)) (lf 3244369))) (node (node (node (lf 1597587) (lf 963877532842246168) (lf 1597587) (lf 1597587)) (node (lf 1360147564766552102) (lf 9297996768450533867548) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 6510272537) (lf 8707601870102859120652) (lf 6510272537) (lf 6510272537)) (lf 140754200461496)) (node (node (lf 96767761850508) (lf 131954483085370) (lf 96767761850508) (lf 96767761850508)) (node (lf 1531963) (lf 6862999535715749363752) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 122057602613296) (lf 1843297) (lf 1843297)) (lf 1153061709118423230)) (node (node (lf 990895282853224588) (lf 1008892088102420508) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96716463925156082222497824) (lf 8412670162993851039802) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 131407277777095) (lf 108863462883376) (lf 131407277777095) (lf 131407277777095)) (lf 3195173)) (node (node (lf 1368103) (lf 6862999526919656341528) (lf 1368103) (lf 1368103)) (node (lf 1794253) (lf 96766150443016) (lf 1794253) (lf 1794253)) (node (lf 140203907735787) (lf 8191345268403510935620) (lf 140203907735787) (lf 140203907735787)) (lf 3408231))) (node (node (node (lf 1105927) (lf 1008913529384468508) (lf 1105927) (lf 1105927)) (node (lf 132504104607919) (lf 9150611967044938924060) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832853147) (lf 8560280119092047478796) (lf 14832853147) (lf 14832853147)) (lf 2072701)) (node (node (lf 14429708439) (lf 123158725681248) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860061) (lf 8265096200508301541416) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025212065) (lf 122059079008326) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002361)) (node (node (lf 18144022470681) (lf 1116994971833925690) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602264933327044768) (lf 963880284305670208) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132506789404901) (lf 120959567364166) (lf 132506789404901) (lf 132506789404901)) (lf 3506485)) (node (node (lf 89464347826477860678582308) (lf 1008916277895102488) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695823) (lf 6936714436824497684488) (lf 1695823) (lf 1695823)) (lf 132507192074417) (lf 3539315))) (node (node (node (lf 1188972293469052932) (lf 878307491728326696) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 134153036562613) (lf 8264952079822667284510) (lf 134153036562613) (lf 134153036562613)) (node (lf 121510733455517) (lf 1949806) (lf 121510733455517) (lf 121510733455517)) (lf 141304224768189)) (node (node (lf 85232590831888008332066826) (lf 1144030866671910996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16980123837) (lf 7822257252446690033710) (lf 16980123837) (lf 16980123837)) (node (lf 59930430971941) (lf 140753058660456) (lf 59930430971941) (lf 59930430971941)) (lf 141303956250817)) (node (node (lf 106113677893777) (lf 136355549151352) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172896167502018) (lf 1117018065336205412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835670185) (lf 6493992588950267789338) (lf 136904835670185) (lf 136904835670185)) (lf 3375425)) (node (node (lf 8560118009301034123428) (lf 9298194924635115274264) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839167571) (lf 108861046964236) (lf 5839167571) (lf 5839167571)) (lf 1859795) (lf 3383707)))) (node (node (node (node (lf 548869) (lf 125357412974692) (lf 548869) (lf 548869)) (node (lf 15906250917) (lf 7084360458003596869660) (lf 15906250917) (lf 15906250917)) (node (lf 122609976631495) (lf 5903651734897633214476) (lf 122609976631495) (lf 122609976631495)) (lf 16443547829)) (node (node (lf 147335430619140) (lf 954870335466537012) (lf 147335430619140) (lf 147335430619140)) (node (lf 8120639529) (lf 9150593953745941037086) (lf 8120639529) (lf 8120639529)) (node (lf 123710025162911) (lf 107763145932836) (lf 123710025162911) (lf 123710025162911)) (lf 70927023726655)) (node (node (lf 10478164998020239958042) (lf 136355549569144) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325087) (lf 131954818580532) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229092) (lf 130852622024736) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260685)) (node (node (lf 10773348927599102173218) (lf 8412426949922274918424) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 127556839325892) (lf 9298276032309361573990) (lf 127556839325892) (lf 127556839325892)) (node (lf 200118431989860) (lf 8707709976285125509168) (lf 200118431989860) (lf 200118431989860)) (lf 3227993))) (node (node (node (lf 872488965) (lf 131954482806808) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 1135017067730141212) (lf 16040452263) (lf 16040452263)) (node (lf 8120868889) (lf 7231970430594467725324) (lf 8120868889) (lf 8120868889)) (lf 8523849851)) (node (node (lf 115459056910483) (lf 109964250579008) (lf 115459056910483) (lf 115459056910483)) (node (lf 1414197357230645274) (lf 7822257249148155150376) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 794719) (lf 108864268189756) (lf 794719) (lf 794719)) (lf 70927023841401)) (node (node (lf 88521357615255) (lf 864783497096069160) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115691421857) (lf 9150548933142830039098) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143297191) (lf 120958896275516) (lf 131407143297191) (lf 131407143297191)) (lf 3408169)) (node (node (lf 11342766243) (lf 8486313005409049673752) (lf 11342766243) (lf 11342766243)) (node (lf 1925327) (lf 127552476479496) (lf 1925327) (lf 1925327)) (node (lf 140203907735727) (lf 8781713136357328388164) (lf 140203907735727) (lf 140203907735727)) (lf 3228009))) (node (node (node (lf 4764917767) (lf 1135014318951071772) (lf 4764917767) (lf 4764917767)) (node (lf 16174817457) (lf 1135039057962696732) (lf 16174817457) (lf 16174817457)) (node (lf 1810525) (lf 8707908114877520871436) (lf 1810525) (lf 1810525)) (lf 70926889492573)) (node (node (lf 1677910025) (lf 16107765827) (lf 1677910025) (lf 1677910025)) (node (lf 68723570810909) (lf 8486511172588747358248) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709958095008) (lf 140750776959046) (lf 123709958095008) (lf 123709958095008)) (lf 141304358969585)) (node (node (lf 35736342732825) (lf 123158725263456) (lf 35736342732825) (lf 35736342732825)) (node (lf 1614019) (lf 1117024661869101120) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 130855172161606) (lf 132506789404873) (lf 132506789404873)) (lf 3424567)) (node (node (lf 97318121824393) (lf 8412670144302153367576) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989319) (lf 7305757404690416893960) (lf 6375989319) (lf 6375989319)) (lf 1085498367919587504) (lf 3424633))) (node (node (node (lf 92918464454789) (lf 131952669949963) (lf 92918464454789) (lf 92918464454789)) (node (lf 1564857) (lf 9297969747952281223198) (lf 1564857) (lf 1564857)) (node (lf 139103322218653) (lf 107762474844186) (lf 139103322218653) (lf 139103322218653)) (lf 141304224719085)) (node (node (lf 837756402579759250) (lf 1117010368419266646) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9298023808194401697948) (lf 9150422825756193669166) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 107598678076773038304280612) (lf 87971265249306) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 9482770506747171700928)) (node (node (lf 123705863905425) (lf 5829873772398985314328) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172895966150788) (lf 8265105231896812109908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150666052578913616040) (lf 8560136011600552755226) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3547567)) (node (node (lf 1433763) (lf 8264852999531353325596) (lf 1433763) (lf 1433763)) (node (lf 8043744303020015894674) (lf 129751768203276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121131109) (lf 3309953)))) (node (node (node (node (lf 1106053) (lf 138551552508028) (lf 1106053) (lf 1106053)) (node (lf 12684927117) (lf 8486313007608072929308) (lf 12684927117) (lf 12684927117)) (node (lf 122060220809366) (lf 6936696424625011425292) (lf 122060220809366) (lf 122060220809366)) (lf 8121131113)) (node (node (lf 10537279629) (lf 1116999922052169780) (lf 10537279629) (lf 10537279629)) (node (lf 12416622745) (lf 9298185920734395400222) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 127554355527716) (lf 140202699612319) (lf 140202699612319)) (lf 141304358985951)) (node (node (lf 121506840682651) (lf 1144050657881211000) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325151) (lf 1080989266974900276) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041038983332) (lf 108862657576996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408153)) (node (node (lf 12148056227) (lf 6641584554839210524696) (lf 12148056227) (lf 12148056227)) (node (lf 127556839309448) (lf 76974940848136) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104396091621) (lf 8560280138883256778800) (lf 139104396091621) (lf 139104396091621)) (lf 3162463))) (node (node (node (lf 4630618117) (lf 878288799225069596) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622121) (lf 8486466129995403804700) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376104027) (lf 8117450174931155845132) (lf 6376104027) (lf 6376104027)) (lf 16980599003)) (node (node (lf 5838725143) (lf 1026927930309902400) (lf 5838725143) (lf 5838725143)) (node (lf 16845856923) (lf 9150422822457658785832) (lf 16845856923) (lf 16845856923)) (node (lf 794717) (lf 108864805060676) (lf 794717) (lf 794717)) (lf 70927023808577)) (node (node (lf 122608365609119) (lf 1116985076229275688) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557105825) (lf 9150593969139103825978) (lf 106115557105825) (lf 106115557105825)) (node (lf 1071983720075411622) (lf 130854501072956) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3522863)) (node (node (lf 15503581351) (lf 7822257240352062128152) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398220994) (lf 108860778528776) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8855513644349823500462) (lf 8707908158857985982556) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244397))) (node (node (node (lf 13355901063) (lf 109964250300446) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607889) (lf 8264898036627138740254) (lf 132504104607889) (lf 132504104607889)) (node (lf 68725987057693) (lf 1441840) (lf 68725987057693) (lf 68725987057693)) (lf 114852675792889672658419804)) (node (node (lf 88520954929289) (lf 139651400097918) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559227) (lf 9298185926231953539112) (lf 12953559227) (lf 12953559227)) (node (lf 6913040483) (lf 130856648556636) (lf 6913040483) (lf 6913040483)) (lf 141304358772929)) (node (node (lf 106113677910169) (lf 136352864796792) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 1008923977697722454) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 129757136912476) (lf 136905372803301) (lf 136905372803301)) (lf 3359035)) (node (node (lf 128104984289445) (lf 9150548914451132366872) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040845519) (lf 8781541966586139164680) (lf 16040845519) (lf 16040845519)) (lf 1007733) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 1135014319756378152) (lf 110511187435657) (lf 110511187435657)) (node (lf 1564823) (lf 8486340030305348829214) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344028) (lf 129752707727386) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224522429)) (node (node (lf 981886983952621714) (lf 1035951072684589152) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8523358271) (lf 9150620984139798331438) (lf 8523358271) (lf 8523358271)) (node (lf 128108474425509) (lf 108861986488346) (lf 128108474425509) (lf 128108474425509)) (lf 9482761497348356702400)) (node (node (lf 8265006124671624773784) (lf 6862891440528599253016) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127008023060679) (lf 9150593983432754987092) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 8707655924293503942688) (lf 16040960235) (lf 16040960235)) (lf 3293509)) (node (node (lf 128655344124066) (lf 6641584557038233780252) (lf 128655344124066) (lf 128655344124066)) (node (lf 7852499029) (lf 87970325725196) (lf 7852499029) (lf 7852499029)) (lf 8389566549) (lf 107212988088350)))) (node (node (node (node (lf 1204359) (lf 878304192119652376) (lf 1204359) (lf 1204359)) (node (lf 1062952877964951692) (lf 7084387479601361141788) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6510272597) (lf 7305649320498383061004) (lf 6510272597) (lf 6510272597)) (lf 141303956283577)) (node (node (lf 97316510998665) (lf 109964250529850) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711688377) (lf 6641611585233067819048) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194702) (lf 103365904662576) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 140204578824415)) (node (node (lf 121508719763613) (lf 1008889889079164952) (lf 121508719763613) (lf 121508719763613)) (node (lf 70922862567473) (lf 1080969476167958586) (lf 70922862567473) (lf 70922862567473)) (node (lf 13208364209916567371846) (lf 129753378816036) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3359007)) (node (node (lf 125905424130181) (lf 1080956279746527256) (lf 125905424130181) (lf 125905424130181)) (node (lf 876635) (lf 8559919828922833928200) (lf 876635) (lf 876635)) (node (lf 16980484325) (lf 8117459208518689669180) (lf 16980484325) (lf 16980484325)) (lf 3391845))) (node (node (node (lf 13221568645) (lf 878307490923020316) (lf 13221568645) (lf 13221568645)) (node (lf 12953460911) (lf 1080987066340999196) (lf 12953460911) (lf 12953460911)) (node (lf 6376087579) (lf 8781532961585907662860) (lf 6376087579) (lf 6376087579)) (lf 17114816699)) (node (node (lf 14429659287) (lf 1135014321366990912) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 1035937876733116456) (lf 35738222026781) (lf 35738222026781)) (node (lf 1056865) (lf 129755526299716) (lf 1056865) (lf 1056865)) (lf 70926889394241)) (node (node (lf 999903581619609754) (lf 131953476108340) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7121298999747529801888) (lf 9298185936127558189114) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500754985) (lf 122058944790596) (lf 66527500754985) (lf 66527500754985)) (lf 3326257)) (node (node (lf 26940786647049) (lf 8486340027006813945880) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906611405) (lf 129751499767816) (lf 15906611405) (lf 15906611405)) (node (lf 132507192107241) (lf 9445804944504986124382) (lf 132507192107241) (lf 132507192107241)) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 131954482855966) (lf 22541666164741) (lf 22541666164741)) (node (lf 1387172460931514421) (lf 8264925058224903012382) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 12839492374438441861148) (lf 1802332) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 114852565098911132447113276)) (node (node (lf 101165338640520) (lf 1035944475614822484) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953559221) (lf 1135039058768003112) (lf 12953559221) (lf 12953559221)) (node (lf 8634112179769926238370) (lf 130856782774366) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224686305)) (node (node (lf 123708011454623) (lf 1135023663994601556) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940565910645915652) (lf 1117015866312949856) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835899561) (lf 129757942218856) (lf 136904835899561) (lf 136904835899561)) (lf 3522875)) (node (node (lf 128105521225897) (lf 9150593950447406153752) (lf 128105521225897) (lf 128105521225897)) (node (lf 2752590) (lf 90169349013516) (lf 2752590) (lf 2752590)) (lf 2007267) (lf 3416479))) (node (node (node (lf 7379454313395251101828) (lf 1026927929101942830) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362543157) (lf 1008916278297755678) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 107762877497376) (lf 1826911) (lf 1826911)) (lf 139104127525053)) (node (node (lf 51129505521691) (lf 1144037463741677664) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228243487) (lf 8264979113515059462196) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132933) (lf 129752707727386) (lf 130307766132933) (lf 130307766132933)) (lf 3547567)) (node (node (lf 1335331) (lf 8486204919017992585240) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 9150593984532266614870) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943843) (lf 9445723845626832846880) (lf 16040943843) (lf 16040943843)) (lf 3162443)) (node (node (lf 1941681) (lf 1080956280014962716) (lf 1941681) (lf 1941681)) (node (lf 120960574963908) (lf 107761535320076) (lf 120960574963908) (lf 120960574963908)) (lf 16980582645) (lf 107214867136570))))) (node (node (node (node (node (lf 90117) (lf 116561319952468) (lf 90117) (lf 90117)) (node (lf 1941693) (lf 8264925057125391384604) (lf 1941693) (lf 1941693)) (node (lf 1761367) (lf 129751768203276) (lf 1761367) (lf 1761367)) (lf 16980549845)) (node (node (lf 221195) (lf 878304193998700596) (lf 221195) (lf 221195)) (node (lf 4362543129) (lf 9298122870339612098590) (lf 4362543129) (lf 4362543129)) (node (lf 105784551419033653416149022) (lf 140748226822176) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872510601273245884)) (node (node (lf 51129505521677) (lf 131956831969382) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575583) (lf 9297996781644673400884) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 120957017227296) (lf 130307497435301) (lf 130307497435301)) (lf 3178765)) (node (node (lf 1351717) (lf 6641539518842936737816) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 9150621013826612281444) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 8191237164420267802660) (lf 1941613) (lf 1941613)) (lf 3260753))) (node (node (node (lf 1597603) (lf 1008913529116033048) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 9298023790048298139676) (lf 16040468655) (lf 16040468655)) (node (lf 8120885273) (lf 7231916387398939181068) (lf 8120885273) (lf 8120885273)) (lf 136905574121656)) (node (node (lf 96767761850504) (lf 1116999922454822970) (lf 96767761850504) (lf 96767761850504)) (node (lf 34638710399003) (lf 8486313014205142695976) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338141) (lf 129754184122416) (lf 6510338141) (lf 6510338141)) (lf 1153061708313116862)) (node (node (lf 1302559) (lf 1116978479159509020) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268288241712) (lf 8486457139288823463994) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777063) (lf 129754184122416) (lf 131407277777063) (lf 131407277777063)) (lf 3227941)) (node (node (lf 3154452519) (lf 7896017195049270280216) (lf 3154452519) (lf 3154452519)) (node (lf 1925325) (lf 107761266884616) (lf 1925325) (lf 1925325)) (node (lf 140203907735783) (lf 8707854102468317904964) (lf 140203907735783) (lf 140203907735783)) (lf 3424615))) (node (node (node (lf 1543577607) (lf 1026927927893983260) (lf 1543577607) (lf 1543577607)) (node (lf 12953460905) (lf 9298185919634883772444) (lf 12953460905) (lf 12953460905)) (node (lf 14967070931) (lf 8707854071681992327180) (lf 14967070931) (lf 14967070931)) (lf 70926889607277)) (node (node (lf 14429642887) (lf 125357748936804) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 9150539916047970631720) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345490593) (lf 127556637229126) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002353)) (node (node (lf 35736342749213) (lf 131954281414720) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602263833815416992) (lf 131954818678848) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835916005) (lf 122059079008326) (lf 136904835916005) (lf 136904835916005)) (lf 3522869)) (node (node (lf 89464347826474012186542088) (lf 1117002668952191000) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 647239) (lf 7305649318299359805448) (lf 647239) (lf 647239)) (lf 141303419363505) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 109964250382376) (lf 84122371432583) (lf 84122371432583)) (node (lf 134152768102564) (lf 8412526032412612132894) (lf 134152768102564) (lf 134152768102564)) (node (lf 139103053766813) (lf 2097280) (lf 139103053766813) (lf 139103053766813)) (lf 139105067180253)) (node (node (lf 85232590957989897477251082) (lf 1008923977362178134) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685058205) (lf 8264979110216524578862) (lf 12685058205) (lf 12685058205)) (node (lf 57731139018789) (lf 130857722298476) (lf 57731139018789) (lf 57731139018789)) (lf 141303956119745)) (node (node (lf 123705863938193) (lf 138554572406908) (lf 123705863938193) (lf 123705863938193)) (node (lf 7822338331541218279556) (lf 1117019164847833190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9150666052579048063144) (lf 7305703371390492999706) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408193)) (node (node (lf 8560081976655523119240) (lf 6641539521041959993372) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14430150867) (lf 120955675049996) (lf 14430150867) (lf 14430150867)) (lf 137455329886418) (lf 3408255)))) (node (node (node (node (lf 90119) (lf 126456924602470) (lf 90119) (lf 90119)) (node (lf 12685025421) (lf 7896017197248293535772) (lf 12685025421) (lf 12685025421)) (node (lf 122609976631447) (lf 6936669403027247153164) (lf 122609976631447) (lf 122609976631447)) (lf 16443416757)) (node (node (lf 147336437276682) (lf 1008913530995081268) (lf 147336437276682) (lf 147336437276682)) (node (lf 8120639513) (lf 9298167906335885885470) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862863) (lf 108862657576996) (lf 140202833862863) (lf 140202833862863)) (lf 14093889002893577404478)) (node (node (lf 10478164998020239958028) (lf 138554572824700) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325179) (lf 8265096207105371308084) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 96768029491236) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3293453)) (node (node (lf 10773348921001831055364) (lf 8486213926217247342616) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 110514207752328) (lf 1135043461646352504) (lf 110514207752328) (lf 110514207752328)) (node (lf 200119438647402) (lf 8117459201921619902512) (lf 200119438647402) (lf 200119438647402)) (lf 3195229))) (node (node (node (lf 2483101701) (lf 1116999920173121560) (lf 2483101701) (lf 2483101701)) (node (lf 16040583343) (lf 1144024266984898588) (lf 16040583343) (lf 16040583343)) (node (lf 8120967193) (lf 7305757406889440149516) (lf 8120967193) (lf 8120967193)) (lf 8389615675)) (node (node (lf 1237015) (lf 954870336271843392) (lf 1237015) (lf 1237015)) (node (lf 12685107355) (lf 8264979106917989695528) (lf 12685107355) (lf 12685107355)) (node (lf 6510338081) (lf 120958896275516) (lf 6510338081) (lf 6510338081)) (lf 70927023841377)) (node (node (lf 105014166282395) (lf 109962438246440) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691323553) (lf 8412724206189379584058) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071984270166999238) (lf 122058407919676) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3457321)) (node (node (lf 11745435815) (lf 9150395792063801491480) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 87970057289736) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 8707854103567829532742) (lf 140203773452463) (lf 140203773452463)) (lf 3309929))) (node (node (node (lf 10134560903) (lf 1144021518205829148) (lf 10134560903) (lf 10134560903)) (node (lf 16174686353) (lf 9298275991627431346204) (lf 16174686353) (lf 16174686353)) (node (lf 68725718605853) (lf 1261594) (lf 68725718605853) (lf 68725718605853)) (lf 70926889492541)) (node (node (lf 2214797321) (lf 16107765955) (lf 2214797321) (lf 2214797321)) (node (lf 11658630518499585720348) (lf 1080987067146305576) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1153045214564941984) (lf 122060555403356) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358969537)) (node (node (lf 53330676293657) (lf 125357748519012) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630403) (lf 1135039060378615872) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 140750776959046) (lf 132506789404841) (lf 132506789404841)) (lf 3473719)) (node (node (lf 128104984289447) (lf 9150539907251877609496) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731143) (lf 8117414143935113560072) (lf 7449731143) (lf 7449731143)) (lf 1153054011731837104) (lf 3449251))) (node (node (node (lf 110510650499205) (lf 131952670171176) (lf 110510650499205) (lf 110510650499205)) (node (lf 1515687) (lf 7822257243650597011486) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 108861986488346) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719069)) (node (node (lf 981871590655615122) (lf 1135024766928781398) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362592315) (lf 963880283097710638) (lf 4362592315) (lf 4362592315)) (node (lf 107598678058756990325784612) (lf 96767358402586) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 9482770506747171569856)) (node (node (lf 123708011454617) (lf 6198808653873847435288) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 8412679184486756958292) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 6936714450018637217824) (lf 1925227) (lf 1925227)) (lf 3195205)) (node (node (lf 1532079) (lf 8412426952121298173980) (lf 1532079) (lf 1532079)) (node (lf 1744981) (lf 130851279847436) (lf 1744981) (lf 1744981)) (lf 8121131093) (lf 3342721)))) (node (node (node (node (lf 1204357) (lf 139651064135806) (lf 1204357) (lf 1204357)) (node (lf 15906349221) (lf 1080962877084827676) (lf 15906349221) (lf 15906349221)) (node (lf 118211594469526) (lf 8117288045344570212364) (lf 118211594469526) (lf 118211594469526)) (lf 8658034793)) (node (node (lf 13758505101) (lf 1135014320561684532) (lf 13758505101) (lf 13758505101)) (node (lf 16711622837) (lf 9150620975343705309214) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579599) (lf 129753378816036) (lf 140202699579599) (lf 140202699579599)) (lf 141304358887647)) (node (node (lf 121506572230797) (lf 1144052856904466556) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 9150620987438333214772) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 120957285662756) (lf 1892455) (lf 1892455)) (lf 3490073)) (node (node (lf 12148088997) (lf 6862945483724127797272) (lf 12148088997) (lf 12148088997)) (node (lf 745551) (lf 76974940848136) (lf 745551) (lf 745551)) (node (lf 16175177957) (lf 8781650074967428808752) (lf 16175177957) (lf 16175177957)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 878294296783290396) (lf 4630814725) (lf 4630814725)) (node (lf 167129056133160) (lf 9150548916650155622428) (lf 167129056133160) (lf 167129056133160)) (node (lf 6241869907) (lf 8191237151226128269324) (lf 6241869907) (lf 6241869907)) (lf 16980598971)) (node (node (lf 10268893331) (lf 1035935129564659776) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065261210) (lf 1080969474959999016) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6510321697) (lf 120959433146436) (lf 6510321697) (lf 6510321697)) (lf 70927023611969)) (node (node (lf 855771900802187414) (lf 1134999474738790440) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197728417) (lf 9298167921729048674362) (lf 141300197728417) (lf 141300197728417)) (node (lf 1908841) (lf 140750105870396) (lf 1908841) (lf 1908841)) (lf 3211569)) (node (node (lf 15503515783) (lf 7896044216647034552344) (lf 15503515783) (lf 15503515783)) (node (lf 14832738501) (lf 120955406614536) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762365821102) (lf 8781713149551467921500) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3260781))) (node (node (node (lf 13356032135) (lf 954870333990141982) (lf 13356032135) (lf 13356032135)) (node (lf 8855301943827497287824) (lf 1080956280149180446) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 68725718556701) (lf 1540156) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792889672658419772)) (node (node (lf 101715631349897) (lf 963886881576763476) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557187741) (lf 1080990365681238056) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504023779) (lf 140752253354076) (lf 15504023779) (lf 15504023779)) (lf 141304224751857)) (node (node (lf 123705863954585) (lf 138551888052348) (lf 123705863954585) (lf 123705863954585)) (node (lf 1459221260487139394) (lf 131955758268502) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789388489) (lf 140752253354076) (lf 132506789388489) (lf 132506789388489)) (lf 3391803)) (node (node (lf 101716168319113) (lf 9298122867041077215256) (lf 101716168319113) (lf 101716168319113)) (node (lf 130856783569094) (lf 9445624753240890982408) (lf 130856783569094) (lf 130856783569094)) (lf 1007715) (lf 3219847))) (node (node (node (lf 110512261177481) (lf 878300895061114926) (lf 110512261177481) (lf 110512261177481)) (node (lf 1368215) (lf 9150422816960100646942) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811278492) (lf 130852219371546) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139104664527069)) (node (node (lf 1286173) (lf 131956429316192) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 9298194936729743179822) (lf 4228341807) (lf 4228341807)) (node (lf 130307497681093) (lf 120956614574106) (lf 130307497681093) (lf 130307497681093)) (lf 3252619)) (node (node (lf 8265006124671624773776) (lf 7822122132363240767512) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007083520135) (lf 9298167936022699835476) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726115) (lf 8117414157129253093408) (lf 15906726115) (lf 15906726115)) (lf 3342661)) (node (node (lf 1450149) (lf 8264898035527627112476) (lf 1450149) (lf 1450149)) (node (lf 121510330785989) (lf 90169349013516) (lf 121510330785989) (lf 121510330785989)) (lf 8389566517) (lf 107213659177000)))) (node (node (node (node (lf 1335431) (lf 878307490654584856) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 8264979100320919928860) (lf 1433647) (lf 1433647)) (node (lf 8120885333) (lf 8117306059743079727116) (lf 8120885333) (lf 8120885333)) (lf 141303956185273)) (node (node (lf 97317584773261) (lf 954870335869190202) (lf 97317584773261) (lf 97317584773261)) (node (lf 12416524441) (lf 6862972514117985091624) (lf 12416524441) (lf 12416524441)) (node (lf 8265145767599913156766) (lf 107763951239216) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140203773386943)) (node (node (lf 121508719730829) (lf 131951597060120) (lf 121508719730829) (lf 121508719730829)) (node (lf 70922862567457) (lf 1008916280176803898) (lf 70922862567457) (lf 70922862567457)) (node (lf 13208364209916567371814) (lf 130852890460196) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3440927)) (node (node (lf 15369412773) (lf 9150341748868272947224) (lf 15369412773) (lf 15369412773)) (node (lf 12175328519692063621130) (lf 8781280757807751200776) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9298240007368016167116) (lf 8560181066288524214332) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3457381))) (node (node (node (lf 13221601413) (lf 109964250284060) (lf 13221601413) (lf 13221601413)) (node (lf 11879702673) (lf 9298167905236374257692) (lf 11879702673) (lf 11879702673)) (node (lf 14967087323) (lf 9445615748240659480588) (lf 14967087323) (lf 14967087323)) (lf 16846250171)) (node (node (lf 10671546515) (lf 1144021520621748288) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311931) (lf 131954818482216) (lf 68723839311931) (lf 68723839311931)) (node (lf 794657) (lf 130855037943876) (lf 794657) (lf 794657)) (lf 70926620958785)) (node (node (lf 999903581619609750) (lf 109963646206010) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9445602264933595545776) (lf 9150620990736868098106) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500738601) (lf 127556503011396) (lf 66527500738601) (lf 66527500738601)) (lf 3375413)) (node (node (lf 57727649128485) (lf 9150422813661565763608) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832738445) (lf 130851011411976) (lf 14832738445) (lf 14832738445)) (node (lf 141303419363565) (lf 9445804950002544263272) (lf 141303419363565) (lf 141303419363565)) (lf 3482023))) (node (node (node (lf 1188963496369373188) (lf 1116999920575774750) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1387172460663054372) (lf 9150368773764572102686) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 12839492372788973043740) (lf 1818718) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 114852675792886373586534460)) (node (node (lf 101165808427144) (lf 131955624009812) (lf 101165808427144) (lf 101165808427144)) (node (lf 106115557138589) (lf 1144046258022760488) (lf 106115557138589) (lf 106115557138589)) (node (lf 1876069) (lf 140752387571806) (lf 1876069) (lf 1876069)) (lf 141304224686273)) (node (node (lf 88521223381137) (lf 131956428898400) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747322053) (lf 1135030264822464608) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803273) (lf 140753327095916) (lf 136905372803273) (lf 136905372803273)) (lf 3277117)) (node (node (lf 128104984289417) (lf 9298167903037351002136) (lf 128104984289417) (lf 128104984289417)) (node (lf 22549364814) (lf 96766418878476) (lf 22549364814) (lf 22549364814)) (lf 2007251) (lf 3441021))) (node (node (node (lf 7379454317793297612932) (lf 1035935128356700206) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825639465) (lf 131954818400286) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 120957017227296) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513900345131228)) (node (node (lf 33537051025421) (lf 1035953271707844708) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 8412553066105004310580) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 130852219371546) (lf 130307766132901) (lf 130307766132901)) (lf 3383707)) (node (node (lf 1351843) (lf 9150287705672744402968) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 9150621011627589025888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 8707863089876363362336) (lf 16846282987) (lf 16846282987)) (lf 3195211)) (node (node (lf 1548453) (lf 9150341751067296202780) (lf 1548453) (lf 1548453)) (node (lf 134155184283858) (lf 108861046964236) (lf 134155184283858) (lf 134155184283858)) (lf 16712114405) (lf 107215269789760))))) (node (node (node (node (node (lf 155653) (lf 117660831580246) (lf 155653) (lf 155653)) (node (lf 1941645) (lf 9150368772665060474908) (lf 1941645) (lf 1941645)) (node (lf 6376054855) (lf 130851279847436) (lf 6376054855) (lf 6376054855)) (lf 16980549813)) (node (node (lf 1155085) (lf 878307492533633076) (lf 1155085) (lf 1155085)) (node (lf 8120705081) (lf 8412724190796216795166) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862875) (lf 96768029491236) (lf 140202833862875) (lf 140202833862875)) (lf 2089087)) (node (node (lf 51131384602653) (lf 1117019164512288870) (lf 51131384602653) (lf 51131384602653)) (node (lf 17114341567) (lf 1080969475765305396) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 127554087092256) (lf 134705543946405) (lf 134705543946405)) (lf 3195149)) (node (node (lf 55528894308389) (lf 6862900447727854010392) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147913) (lf 1135039062794535012) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478821) (lf 8191345250811324891172) (lf 68726792478821) (lf 68726792478821)) (lf 3293521))) (node (node (node (lf 873787397950718084) (lf 1026927927625547800) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 131403519221927) (lf 1008916278163537948) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967253) (lf 7305703363693911605260) (lf 8120967253) (lf 8120967253)) (lf 140754200363192)) (node (node (lf 792721505079361672) (lf 1135014320964337722) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1414197357364871227) (lf 1080962877890134056) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 6510338141) (lf 130853695766576) (lf 6510338141) (lf 6510338141)) (lf 1148555359906676926)) (node (node (lf 52229017165851) (lf 1134992877669023772) (lf 52229017165851) (lf 52229017165851)) (node (lf 96718788228421268288241696) (lf 9150539925943575281722) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108608413863) (lf 140749300564016) (lf 128108608413863) (lf 128108608413863)) (lf 3309861)) (node (node (lf 6912548903) (lf 8264952076524132401176) (lf 6912548903) (lf 6912548903)) (node (lf 1695939) (lf 120955406614536) (lf 1695939) (lf 1695939)) (node (lf 132507192058031) (lf 8560289157077627813956) (lf 132507192058031) (lf 132507192058031)) (lf 3457383))) (node (node (node (lf 2617319431) (lf 131954482839580) (lf 2617319431) (lf 2617319431)) (node (lf 11879653521) (lf 9150620974244193681436) (lf 11879653521) (lf 11879653521)) (node (lf 16846151899) (lf 8781641047976964751372) (lf 16846151899) (lf 16846151899)) (lf 68727732019261)) (node (node (lf 7895918115861830975622) (lf 126457260564582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311925) (lf 8265105207707556298792) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474209) (lf 129755660517446) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002337)) (node (node (lf 35736342749209) (lf 116561655496788) (lf 35736342749209) (lf 35736342749209)) (node (lf 565315) (lf 1144024269400817728) (lf 565315) (lf 565315)) (node (lf 128108608659625) (lf 127556637229126) (lf 128108608659625) (lf 128108608659625)) (lf 3359031)) (node (node (lf 89464347826477860678582280) (lf 7896161310237346398232) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 778319) (lf 8707601867903835865096) (lf 778319) (lf 778319)) (lf 141303419347177) (lf 3375481))) (node (node (node (lf 92919001325703) (lf 954870334661230632) (lf 92919001325703) (lf 92919001325703)) (node (lf 134153036538020) (lf 8486313008707584557086) (lf 134153036538020) (lf 134153036538020)) (node (lf 139103322218709) (lf 90170288537626) (lf 139103322218709) (lf 139103322218709)) (lf 139105067180221)) (node (node (lf 102815008792731) (lf 1026938375871692886) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091061) (lf 8412553062806469427246) (lf 16980091061) (lf 16980091061)) (node (lf 64328745918501) (lf 140753327095916) (lf 64328745918501) (lf 64328745918501)) (lf 141303419248833)) (node (node (lf 123708011454621) (lf 139654084034686) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412634141899923931268) (lf 136355549610104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 7231970438291049119770) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440961)) (node (node (lf 8560118009301034123400) (lf 6862900449926877265948) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14295916691) (lf 122055186694156) (lf 14295916691) (lf 14295916691)) (lf 2007157) (lf 3539327)))) (node (node (node (node (lf 286727) (lf 16107724944) (lf 286727) (lf 286727)) (node (lf 15906349233) (lf 8264952078723155656732) (lf 15906349233) (lf 15906349233)) (node (lf 122609976533143) (lf 7231817308207136849932) (lf 122609976533143) (lf 122609976533143)) (lf 9298276040562678857908)) (node (node (lf 1206980094170578948) (lf 1026927929504596020) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12953526453) (lf 1080989265498505246) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 120957285662756) (lf 140202833862815) (lf 140202833862815)) (lf 14093889002893577273406)) (node (node (lf 88521223397517) (lf 139654084452478) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819226783) (lf 1080987067951611956) (lf 12819226783) (lf 12819226783)) (node (lf 9003056068993060733092) (lf 103365099356196) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326221)) (node (node (lf 10773348927599102173188) (lf 9150296712871999160344) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1044945627757707400) (lf 1144050660901109880) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 200119438647396) (lf 8560181059691454447664) (lf 200119438647396) (lf 200119438647396)) (lf 3277149))) (node (node (node (lf 4630585349) (lf 1135014318682636312) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176731410598) (lf 9150539909450900865052) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1549291054145634328) (lf 8117414146134136815628) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 17114833147)) (node (node (lf 2080579607) (lf 963877535526600768) (lf 2080579607) (lf 2080579607)) (node (lf 16845873339) (lf 8486340035802906968104) (lf 16845873339) (lf 16845873339)) (node (lf 8657838175) (lf 127555966140476) (lf 8657838175) (lf 8657838175)) (lf 70927023841345)) (node (node (lf 122606352326811) (lf 1008898685172187176) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197744801) (lf 8486511182484352008250) (lf 141300197744801) (lf 141300197744801)) (node (lf 1071984270166999206) (lf 127555966140476) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3522857)) (node (node (lf 15503532199) (lf 9297969744653746339864) (lf 15503532199) (lf 15503532199)) (node (lf 1925315) (lf 90169080578056) (lf 1925315) (lf 1925315)) (node (lf 9372026984762366017742) (lf 8781650087062056714310) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3178861))) (node (node (node (lf 11208302727) (lf 878300893987373086) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607913) (lf 6862945487022662680606) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725987057749) (lf 1310752) (lf 68725987057749) (lf 68725987057749)) (lf 70926889361469)) (node (node (lf 3825410057) (lf 136352865214584) (lf 3825410057) (lf 3825410057)) (node (lf 11658900736126696718364) (lf 9150593959243499175976) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 140752589668512) (lf 127558113624156) (lf 140752589668512) (lf 140752589668512)) (lf 141304358904033)) (node (node (lf 10625756967207516225564) (lf 126457260146790) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1728707) (lf 1144046259633373248) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 122060555403356) (lf 136904835915977) (lf 136904835915977)) (lf 3506487)) (node (node (lf 128104447402121) (lf 8265105198911463276568) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972615) (lf 8560136001704948105224) (lf 14966972615) (lf 14966972615)) (lf 1153054011731804336) (lf 3473785))) (node (node (node (lf 92919001325701) (lf 131954482937896) (lf 92919001325701) (lf 92919001325701)) (node (lf 1515671) (lf 8264979101420431556638) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344076) (lf 120956614574106) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224719037)) (node (node (lf 981886983952629915) (lf 1144031966183538774) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362592303) (lf 8486511175887282241582) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132963) (lf 103364428267546) (lf 130307766132963) (lf 130307766132963)) (lf 9482770506746634698944)) (node (node (lf 123708011454609) (lf 6420169582758764707864) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027664488512300269574) (lf 9150548947436481200212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 8117360113933724549152) (lf 7449976939) (lf 7449976939)) (lf 3227973)) (node (node (lf 1532067) (lf 9150296715071022415900) (lf 1532067) (lf 1532067)) (node (lf 6241820755) (lf 140746884644876) (lf 6241820755) (lf 6241820755)) (lf 8121131061) (lf 107212585435160)))) (node (node (node (node (lf 1335429) (lf 878287699444989976) (lf 1335429) (lf 1335429)) (node (lf 15906152589) (lf 9150395794262824747036) (lf 15906152589) (lf 15906152589)) (node (lf 122060220711062) (lf 8191075021639542636556) (lf 122060220711062) (lf 122060220711062)) (lf 13872528070710125199416)) (node (node (lf 918820095555379332) (lf 1144021519816441908) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953526441) (lf 9298194927933650157598) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 130852890460196) (lf 140202699579551) (lf 140202699579551)) (lf 141304358887615)) (node (node (lf 103914654638221) (lf 756688309945958424) (lf 103914654638221) (lf 103914654638221)) (node (lf 70922862583857) (lf 1135039059573309492) (lf 70922862583857) (lf 70922862583857)) (node (lf 61029942616135) (lf 122056797306916) (lf 61029942616135) (lf 61029942616135)) (lf 3162395)) (node (node (lf 11342749829) (lf 8264898033328603856920) (lf 11342749829) (lf 11342749829)) (node (lf 876623) (lf 6051162634893771505672) (lf 876623) (lf 876623)) (node (lf 16980517101) (lf 8117450201319434911804) (lf 16980517101) (lf 16980517101)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 878300893853155356) (lf 9463472261) (lf 9463472261)) (node (lf 167130062790702) (lf 9298122869240100470812) (lf 167130062790702) (lf 167130062790702)) (node (lf 8255152219) (lf 8560172032700990390284) (lf 8255152219) (lf 8255152219)) (lf 17114816747)) (node (node (lf 10671562903) (lf 131954483134528) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 963880282695057448) (lf 1548349) (lf 1548349)) (node (lf 8657838173) (lf 122058944790596) (lf 8657838173) (lf 8657838173)) (lf 70926889590881)) (node (node (lf 999887088878043286) (lf 1144006673993547816) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 141300197695649) (lf 1080989267377553466) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755045) (lf 108864805060676) (lf 66527500755045) (lf 66527500755045)) (lf 3260721)) (node (node (lf 8486285992611741450374) (lf 8264979098121896673304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480325) (lf 122054918258696) (lf 15906480325) (lf 15906480325)) (node (lf 9372026984762097385646) (lf 9445777922907221852254) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3309933))) (node (node (node (lf 891803995751907463) (lf 1008913529518686238) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1482805) (lf 9150341752166807830558) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861204) (lf 1605700) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 114852675792889672658288700)) (node (node (lf 87971199107208) (lf 1008922877850550356) (lf 87971199107208) (lf 87971199107208)) (node (lf 12685107357) (lf 9150620980841263448104) (lf 12685107357) (lf 12685107357)) (node (lf 15369789603) (lf 127558247841886) (lf 15369789603) (lf 15369789603)) (lf 141304224751841)) (node (node (lf 106113677910161) (lf 1008922874427998292) (lf 106113677910161) (lf 106113677910161)) (node (lf 1459212463387459588) (lf 1117010368754810966) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132506789388457) (lf 127558247841886) (lf 132506789388457) (lf 132506789388457)) (lf 3440955)) (node (node (lf 128104447385737) (lf 8486511163792654336024) (lf 128104447385737) (lf 128104447385737)) (node (lf 22549364814) (lf 1146892) (lf 22549364814) (lf 22549364814)) (lf 1666398940121808978) (lf 3375485))) (node (node (node (lf 6198790635083801870468) (lf 878307492130979886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 104465954029718) (lf 8265006123018195828766) (lf 104465954029718) (lf 104465954029718)) (node (lf 9298154428528259072156) (lf 90170691190816) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139104664527037)) (node (node (lf 18143888236557) (lf 1117015865977405536) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341791) (lf 900822192135553076) (lf 4228341791) (lf 4228341791)) (node (lf 125909316706469) (lf 122056126218266) (lf 125909316706469) (lf 125909316706469)) (lf 3318163)) (node (node (lf 8265006124671624741008) (lf 7895909108658213191704) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127008023044231) (lf 1080989269122383956) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846266603) (lf 8707709967489032486944) (lf 16846266603) (lf 16846266603)) (lf 3162439)) (node (node (lf 1548465) (lf 8412471988117571960860) (lf 1548465) (lf 1548465)) (node (lf 134705007206597) (lf 96766418878476) (lf 134705007206597) (lf 134705007206597)) (lf 7852564533) (lf 107214061830190)))) (node (node (node (node (lf 1597575) (lf 109964250251288) (lf 1597575) (lf 1597575)) (node (lf 61026184060967) (lf 8412553052910864777244) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167513) (lf 8191093036038052151308) (lf 5839167513) (lf 5839167513)) (lf 140754200461544)) (node (node (lf 97317584773257) (lf 963877535123947578) (lf 97317584773257) (lf 97317584773257)) (node (lf 16711622825) (lf 8264925063722461151272) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161129118) (lf 108863462883376) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1153061709118554334)) (node (node (lf 8117414157133615939724) (lf 109961632940060) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 70922862534705) (lf 131954818629690) (lf 70922862534705) (lf 70922862534705)) (node (lf 13208337187768711561254) (lf 103365904662576) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3490079)) (node (node (lf 15369281669) (lf 6862972505321892069400) (lf 15369281669) (lf 15369281669)) (node (lf 1695949) (lf 1114120) (lf 1695949) (lf 1695949)) (node (lf 1957999) (lf 8560280145480326545468) (lf 1957999) (lf 1957999)) (lf 3539301))) (node (node (node (lf 13221798021) (lf 954870333855924252) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 8486529180390187106332) (lf 16174686383) (lf 16174686383)) (node (lf 14832853203) (lf 8117459182130410602508) (lf 14832853203) (lf 14832853203)) (lf 16846119099)) (node (node (lf 14429642899) (lf 116561655914580) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 1117002670025932840) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838113) (lf 140750642741316) (lf 8657838113) (lf 8657838113)) (lf 14167680482238421467200)) (node (node (lf 999903581552459926) (lf 954865385248292922) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9445602264933595545760) (lf 1135039059975962682) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621353597059760168) (lf 129755526299716) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3391797)) (node (node (lf 57727112224777) (lf 9297996766251510611992) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906480269) (lf 140746616209416) (lf 15906480269) (lf 15906480269)) (lf 132507192107185) (lf 3359091))) (node (node (node (lf 1188972292462395396) (lf 1144021518340046878) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103366442524836) (lf 6862999530218191224862) (lf 103366442524836) (lf 103366442524836)) (node (lf 12839492374438441811996) (lf 1900648) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224768237)) (node (node (lf 1269787) (lf 1117009268907638868) (lf 1269787) (lf 1269787)) (node (lf 139101174472885) (lf 6862999539014284247086) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162520101) (lf 129757942218856) (lf 59930162520101) (lf 59930162520101)) (lf 141304224555201)) (node (node (lf 106113677893785) (lf 1135030261064368224) (lf 106113677893785) (lf 106113677893785)) (node (lf 125908377215173) (lf 1035953272043389028) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803241) (lf 6936696432321592819738) (lf 136905372803241) (lf 136905372803241)) (lf 3309885)) (node (node (lf 128105521160329) (lf 8486529178191163850776) (lf 128105521160329) (lf 128105521160329)) (node (lf 22549364814) (lf 103363488743436) (lf 22549364814) (lf 22549364814)) (lf 2056419) (lf 3539325))) (node (node (node (lf 7379454317793767399558) (lf 131954482987054) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825639449) (lf 1117002669354844190) (lf 3825639449) (lf 3825639449)) (node (lf 53332690001951) (lf 122056528871456) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345131196)) (node (node (lf 51129237069837) (lf 131956697751652) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 8486340042399976734772) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644037) (lf 140747824168986) (lf 134705812644037) (lf 134705812644037)) (lf 3211529)) (node (node (lf 15235063971) (lf 9297861658262689251352) (lf 15235063971) (lf 15235063971)) (node (lf 8486466154191170060422) (lf 1117024664016584800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958123) (lf 9445732852826087604256) (lf 1958123) (lf 1958123)) (lf 3178833)) (node (node (lf 1351821) (lf 9297915703657241051164) (lf 1351821) (lf 1351821)) (node (lf 134154714497220) (lf 120955675049996) (lf 134154714497220) (lf 134154714497220)) (lf 16712114389) (lf 13422952459))))) (node (node (node (node (node (lf 286725) (lf 123158389719136) (lf 286725) (lf 286725)) (node (lf 12685025445) (lf 6862999529118679597084) (lf 12685025445) (lf 12685025445)) (node (lf 5839052823) (lf 140746884644876) (lf 5839052823) (lf 5839052823)) (lf 16443547861)) (node (node (lf 1206980094170578948) (lf 109964250480692) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3825541145) (lf 8486511167091189219358) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862871) (lf 103365099356196) (lf 140202833862871) (lf 140202833862871)) (lf 70927023726687)) (node (node (lf 51131384569869) (lf 1135033563021803622) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325103) (lf 963880283500363828) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229124) (lf 129753110380576) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244301)) (node (node (lf 10773132748219717271556) (lf 8264852997332330070040) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595131529) (lf 1117024664419237990) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639378441399517284) (lf 9445804912619148918820) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342673))) (node (node (node (lf 1089541) (lf 1035935126880305176) (lf 1089541) (lf 1089541)) (node (lf 131404458762415) (lf 131954818383900) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510256153) (lf 8560081960708442816524) (lf 6510256153) (lf 6510256153)) (lf 2056315)) (node (node (lf 1204243) (lf 1144021520219095098) (lf 1204243) (lf 1204243)) (node (lf 11585104751533025091610) (lf 9150395800859894513704) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 70925010329693) (lf 107764756545596) (lf 70925010329693) (lf 70925010329693)) (lf 2105473)) (node (node (lf 86441664369572614550798358) (lf 1116979578671136798) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788228421268019740704) (lf 8265105217603160948794) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143526599) (lf 108864268189756) (lf 131407143526599) (lf 131407143526599)) (lf 3375401)) (node (node (lf 6912598055) (lf 8412526029114077249560) (lf 6912598055) (lf 6912598055)) (node (lf 1794255) (lf 122054918258696) (lf 1794255) (lf 1794255)) (node (lf 140203907735759) (lf 8781650085962545086532) (lf 140203907735759) (lf 140203907735759)) (lf 3539303))) (node (node (node (lf 4764803079) (lf 1116999920441557020) (lf 4764803079) (lf 4764803079)) (node (lf 12953460881) (lf 9298194926834138529820) (lf 12953460881) (lf 12953460881)) (node (lf 14967070875) (lf 8560289126291302236172) (lf 14967070875) (lf 14967070875)) (lf 70926889558109)) (node (node (lf 1253401) (lf 16107765771) (lf 1253401) (lf 1253401)) (node (lf 68723839311901) (lf 9150548923247225389096) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589668572) (lf 130855172161606) (lf 140752589668572) (lf 140752589668572)) (lf 141304359002305)) (node (node (lf 53330676293663) (lf 117661167124566) (lf 53330676293663) (lf 53330676293663)) (node (lf 581699) (lf 1080987068756918336) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 129755660517446) (lf 136905372803303) (lf 136905372803303)) (lf 3408183)) (node (node (lf 92919941079177) (lf 8265096191712208519192) (lf 92919941079177) (lf 92919941079177)) (node (lf 909391) (lf 8781388844198808289288) (lf 909391) (lf 909391)) (lf 141303419314353) (lf 3408249))) (node (node (node (lf 110511187370119) (lf 1008913530189774888) (lf 110511187370119) (lf 110511187370119)) (node (lf 1396149973103722518) (lf 9150395795362336374814) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 123709890928797) (lf 103364428267546) (lf 123709890928797) (lf 123709890928797)) (lf 139105067049149)) (node (node (lf 120409073868947) (lf 131955758227542) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091037) (lf 8486340039101441851438) (lf 16980091037) (lf 16980091037)) (node (lf 59930162274341) (lf 140753461313646) (lf 59930162274341) (lf 59930162274341)) (lf 9482770506747171700960)) (node (node (lf 106113677861009) (lf 1135043455203901560) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670170696942895236) (lf 138554572865660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579047833768) (lf 8117414153830718210074) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3522881)) (node (node (lf 8560118009301034107016) (lf 7895918118056491204636) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14430134419) (lf 127552744914956) (lf 14430134419) (lf 14430134419)) (lf 8389599349) (lf 3277185)))) (node (node (node (node (lf 548871) (lf 136352529252472) (lf 548871) (lf 548871)) (node (lf 15906250893) (lf 8412526031313100505116) (lf 15906250893) (lf 15906250893)) (node (lf 122060220809414) (lf 8117261023746805940236) (lf 122060220809414) (lf 122060220809414)) (lf 2039929)) (node (node (lf 9731940485) (lf 131954483036212) (lf 9731940485) (lf 9731940485)) (node (lf 12416622761) (lf 9150611968144450551838) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612375) (lf 122056797306916) (lf 140202699612375) (lf 140202699612375)) (lf 115457138711704186097745982)) (node (node (lf 103914654638235) (lf 1135043458626453624) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114325167) (lf 9298167918430513791028) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 107763145932836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375385)) (node (node (lf 125905424130211) (lf 9297870665461944008728) (lf 125905424130211) (lf 125905424130211)) (node (lf 127556839325832) (lf 1144052859924365436) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175177963) (lf 8191345257408394657840) (lf 16175177963) (lf 16175177963)) (lf 3293533))) (node (node (node (lf 2483134469) (lf 1144021517937393688) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 8265105201110486532124) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 8781496932788888633356) (lf 1794139) (lf 1794139)) (lf 16980599019)) (node (node (lf 5838675991) (lf 1008913531800387648) (lf 5838675991) (lf 5838675991)) (node (lf 12819325083) (lf 1080966176425066536) (lf 12819325083) (lf 12819325083)) (node (lf 6510338081) (lf 130854501072956) (lf 6510338081) (lf 6510338081)) (lf 70927023808609)) (node (node (lf 122606352326807) (lf 131952670801960) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557171361) (lf 1080987068354265146) (lf 106115557171361) (lf 106115557171361)) (node (lf 1044962122311188646) (lf 129754989428796) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3440943)) (node (node (lf 15503515811) (lf 900822190256504856) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 103363220307976) (lf 1925339) (lf 1925339)) (node (lf 9372026984762366017710) (lf 9445732885811436437596) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3195245))) (node (node (node (lf 13355786375) (lf 878307491057238046) (lf 13355786375) (lf 13355786375)) (node (lf 132503030800529) (lf 7822176178857304195102) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332555767837) (lf 1343524) (lf 53332555767837) (lf 53332555767837)) (lf 68726792364093)) (node (node (lf 10330428900450345598984) (lf 138551888470140) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115557187765) (lf 1080989266169593896) (lf 106115557187765) (lf 106115557187765)) (node (lf 140752589652128) (lf 129757136912476) (lf 140752589652128) (lf 140752589652128)) (lf 141304358904001)) (node (node (lf 106113677910173) (lf 16107765904) (lf 106113677910173) (lf 106113677910173)) (node (lf 1859779) (lf 1008922878186094676) (lf 1859779) (lf 1859779)) (node (lf 136904835915945) (lf 127558113624156) (lf 136904835915945) (lf 136904835915945)) (lf 3522871)) (node (node (lf 97318121808009) (lf 8412679151501408124952) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714439) (lf 8560181037701221892104) (lf 16040714439) (lf 16040714439)) (lf 1153054011597586608) (lf 3539321))) (node (node (node (lf 110511187370117) (lf 1116999921246863400) (lf 110511187370117) (lf 110511187370117)) (node (lf 1564839) (lf 8412553054010376405022) (lf 1564839) (lf 1564839)) (node (lf 8265136760400524181660) (lf 127553684439066) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224653533)) (node (node (lf 981886983818403986) (lf 1026943873429831776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362592287) (lf 8486529190285791756334) (lf 4362592287) (lf 4362592287)) (node (lf 128108474425541) (lf 107762474844186) (lf 128108474425541) (lf 128108474425541)) (lf 9482770504547611443392)) (node (node (lf 8264866511433774596240) (lf 6641530511643681980440) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12027736546106338197510) (lf 1080987070099095636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255283307) (lf 8191147090228696973344) (lf 8255283307) (lf 8255283307)) (lf 3260741)) (node (node (lf 1925307) (lf 9297870667660967264284) (lf 1925307) (lf 1925307)) (node (lf 6241820741) (lf 84671790792716) (lf 6241820741) (lf 6241820741)) (lf 8389566565) (lf 107212853870620)))) (node (node (node (node (lf 1597573) (lf 878288798956634136) (lf 1597573) (lf 1597573)) (node (lf 15906349197) (lf 9297969746852769595420) (lf 15906349197) (lf 15906349197)) (node (lf 999917328870719638) (lf 6493992581253686394892) (lf 999917328870719638) (lf 999917328870719638)) (lf 141303956283625)) (node (node (lf 88520417976457) (lf 878307492936286266) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953526425) (lf 9298275992726942973982) (lf 12953526425) (lf 12953526425)) (node (lf 140202699514015) (lf 140748495257636) (lf 140202699514015) (lf 140202699514015)) (lf 141304358756543)) (node (node (lf 121506840682637) (lf 109961364504600) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221944865) (lf 9298276004821570879540) (lf 35738221944865) (lf 35738221944865)) (node (lf 57731273252903) (lf 127554355527716) (lf 57731273252903) (lf 57731273252903)) (lf 3490077)) (node (node (lf 15369314469) (lf 8486258962213521129496) (lf 15369314469) (lf 15369314469)) (node (lf 647179) (lf 6493884492663606050824) (lf 647179) (lf 647179)) (node (lf 16175177933) (lf 9445615774628938547260) (lf 16175177933) (lf 16175177933)) (lf 3375461))) (node (node (node (lf 11074084997) (lf 878304192388087836) (lf 11074084997) (lf 11074084997)) (node (lf 167130062790696) (lf 8486511165991677591580) (lf 167130062790696) (lf 167130062790696)) (node (lf 6241869851) (lf 8707745985290935238668) (lf 6241869851) (lf 6241869851)) (lf 17114816731)) (node (node (lf 10268893319) (lf 1116999922857476160) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026805) (lf 1026930677478359080) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321697) (lf 127556503011396) (lf 6510321697) (lf 6510321697)) (lf 70926889590849)) (node (node (lf 8191210140627843104918) (lf 109963243552820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 9150611983537613340730) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273498665) (lf 120959433146436) (lf 57731273498665) (lf 57731273498665)) (lf 3309873)) (node (node (lf 1384489) (lf 8412553050711841521688) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 127552476479496) (lf 13758931085) (lf 13758931085)) (node (lf 9372022478413690945710) (lf 8781713150650979549278) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3342701))) (node (node (node (lf 1122313) (lf 1026927928028200990) (lf 1122313) (lf 1122313)) (node (lf 11363716799950966136868) (lf 7895990176750040891422) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12839366271999406669852) (lf 1622086) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 114852675792889672121417788)) (node (node (lf 101165808427158) (lf 1026937276360065108) (lf 101165808427158) (lf 101165808427158)) (node (lf 16980091067) (lf 1117024660258488360) (lf 16980091067) (lf 16980091067)) (node (lf 15504007331) (lf 129757271130206) (lf 15504007331) (lf 15504007331)) (lf 141304224751809)) (node (node (lf 123705863954577) (lf 131955623592020) (lf 123705863954577) (lf 123705863954577)) (node (lf 1459221259480481796) (lf 131956429357152) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835899593) (lf 130856782774366) (lf 136904835899593) (lf 136904835899593)) (lf 3506491)) (node (node (lf 101716705222793) (lf 1080987066072563736) (lf 101716705222793) (lf 101716705222793)) (node (lf 22549364814) (lf 87970325725196) (lf 22549364814) (lf 22549364814)) (lf 2056437) (lf 3391869))) (node (node (node (lf 7379382255801213173892) (lf 109964250431534) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1515577) (lf 963880282023968798) (lf 1515577) (lf 1515577)) (node (lf 9298167940976408625308) (lf 103364830920736) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139104664395965)) (node (node (lf 33537319477275) (lf 1135030264486920288) (lf 33537319477275) (lf 33537319477275)) (node (lf 8523341883) (lf 7822257255745224917044) (lf 8523341883) (lf 8523341883)) (node (lf 134706081112293) (lf 127553684439066) (lf 134706081112293) (lf 134706081112293)) (lf 3514795)) (node (node (lf 8265006124671490523280) (lf 8264843990133075312664) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8486466157489772093634) (lf 1080987070233313366) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941739) (lf 8191345248612301635616) (lf 1941739) (lf 1941739)) (lf 3227975)) (node (node (lf 1450125) (lf 8486258964412544385052) (lf 1450125) (lf 1450125)) (node (lf 1098999269653364932) (lf 103363488743436) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7852433461) (lf 107214464483380)))) (node (node (node (node (lf 1335443) (lf 954870333587488792) (lf 1335443) (lf 1335443)) (node (lf 61027123601455) (lf 9150422815860589019164) (lf 61027123601455) (lf 61027123601455)) (node (lf 8120967255) (lf 8560027917512914272268) (lf 8120967255) (lf 8120967255)) (lf 1153058410180968632)) (node (node (lf 96766755176584) (lf 1008913531397734458) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711622809) (lf 9150368779262130241576) (lf 16711622809) (lf 16711622809)) (node (lf 9371950412022486253726) (lf 120958090969136) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1153061709118554302)) (node (node (lf 990895282651873420) (lf 954848892573876252) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 70922862469153) (lf 1117002671233892410) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777123) (lf 107763951239216) (lf 131407277777123) (lf 131407277777123)) (lf 3326241)) (node (node (lf 8412526037914533249156) (lf 9297942723055982067736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679555) (lf 90169080578056) (lf 1679555) (lf 1679555)) (node (lf 69826438291503) (lf 8191246189211708604484) (lf 69826438291503) (lf 69826438291503)) (lf 3359079))) (node (node (node (lf 882795696314450053) (lf 963877533110681628) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 97318524493969) (lf 1080989265364287516) (lf 97318524493969) (lf 97318524493969)) (node (lf 16846135515) (lf 8560181039900245147660) (lf 16846135515) (lf 16846135515)) (lf 9372081034554964132026)) (node (node (lf 10671546503) (lf 117661167542358) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860085) (lf 7896161319033439420456) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490653) (lf 120959567364166) (lf 141302345490653) (lf 141302345490653)) (lf 14167680482238421270592)) (node (node (lf 1318945) (lf 1008908580776837178) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 9298276008120105762874) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1621361843598295080) (lf 130855037943876) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3473717)) (node (node (lf 57727649128457) (lf 963880281621315608) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062970472097415308) (lf 6493947543058389352456) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 141303419363561) (lf 3391859))) (node (node (node (lf 1188972293469052934) (lf 878300894658461736) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1098981675520925860) (lf 7896017198347805163550) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 139103053766869) (lf 1933420) (lf 139103053766869) (lf 139103053766869)) (lf 141304224768221)) (node (node (lf 32437673631771) (lf 1135023667417153620) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559197) (lf 8486313017503677579310) (lf 12953559197) (lf 12953559197)) (node (lf 59930430971973) (lf 130857453863016) (lf 59930430971973) (lf 59930430971973)) (lf 141303956250849)) (node (node (lf 123705863938201) (lf 131956697333860) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182341) (lf 131956697792612) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789159081) (lf 8117288053041151606810) (lf 132506789159081) (lf 132506789159081)) (lf 3350935)) (node (node (lf 6789194545579406164104) (lf 9150620972045170425880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 2752608) (lf 107761535320076) (lf 2752608) (lf 2752608)) (lf 2056403) (lf 3359103))) (node (node (node (lf 7379454317793767399556) (lf 1116999921649516590) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8120639541) (lf 9150539910550412492830) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701855) (lf 127554087092256) (lf 69825498701855) (lf 69825498701855)) (lf 9445872513899808129212)) (node (node (lf 51131384569883) (lf 1117018065000661092) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575611) (lf 1080966177230372916) (lf 12953575611) (lf 12953575611)) (node (lf 128108474179749) (lf 90170691190816) (lf 128108474179749) (lf 128108474179749)) (lf 3227913)) (node (node (lf 1368227) (lf 6198817661073102192664) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 1135039062526099552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925347) (lf 8117414159328276348964) (lf 1925347) (lf 1925347)) (lf 3211601)) (node (node (lf 1941669) (lf 6641611578635998052380) (lf 1941669) (lf 1941669)) (node (lf 1098999269653364932) (lf 122055186694156) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16712114357) (lf 13422952515))))))
set_option maxRecDepth 524288 in
private def p23733 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38e014805c800b001407184b107660f0c65f40e3800a0f0c65840dd82f60862002ceb707420e74250800509321a4c071400589763b3c75b8eb11c5e3acc1e3800501b9038e1e380dd89621eb2002c3b309420e841ce8693093a037425880e301f60012071cc7b025a31b206ec4b1195500161c98397073a0e842508693093a048c00280dd07660f141e383950962333c2c5808b0c8a1c2c38187930fa21cdc38a80e305461a4c1d980850d4e333c2c582bb023a053c63d468f8b8616ca0a7c6930766327c76383370b860dc45a1411d87460e7411a82370436068c2db822106e21cc43b487e50d1e2d14515814f02393b3e75b8eb11c5e021475983c7072e0e541c984a107460e841ce83bf08921eb465c8ca70d261ed425d849d196e31e4091812d18d203ec002808b0b161624385870309c21e4c3e88c890e6e1c5407182a1057605ec0f881f31d9b086c11a8c9a9d9705ec0f84eb19d620ecc1dd8bde9d633afc1db8eb09d931a4c24e4ebf89622f8a717ceb71d660f1c25083a1073a021425887ad0d26127424c87b50182102425d8e2f077e31ec666833302623b1c1ba85270a520dc413a86610dd61bb414e829f0cda170c5d28c9f013e3afa336c03900f51986330866d0bc53b1e3da8ccd07460e742db85ad0436170c64f8e01174a3b06027838306f538be1d0839d0d2612641d9867118f20ccc08c86eb08e217f471747b587460e742df85210b591eb665d83b319a100163d687b50fa21e4c38a870b00093aee76080889d6f3aec75b4ec58c9e041c2c58dd101151e3e752878e9d870cb419a82749d8337442c54ebf837e24aa75ec4b1097635da75dc3b3078a12c46654e01805206fc7004eb98a420e041bd4eb7878a32d275ac6f10b521baa759c3b9076a3ac62588cb29d5f1e4c39b4ead897212a42588dae9be30ee46f84eab80f201dc14d80d69d5306946df4ea7896e0f7a752c7930f693a8e01e83669d43169c2d083b09d3f02f42084e458616391274ec2d70c6619f274dc29d03c93a6614882609d2f09b4134813c9d2b13042394e938ed61dfa748c0311d1f0224746c3d71d171c343af87869d130c1419d4e8780ba3a163e186fe9d070a6472dc55b0c491f7e72d87de9d031f4c3d74e479c8e096273fc29f1bcd39de2ae8e769cfb0c1436783409cf7037c1534e798fc21f7a73bc29d0c3d39d613883409ce7058419f40879cd20222002c087000a03823b5c7d30ed539ae1a280311cd6021a738c561080139be0608e6d87c6104a735c3551cd31c343af87728ecf1d9c3b487dc8ea31f843a841ad8a9606b429747118e220962733c13904b139962ac861e958b0bd406f828b015a2b12731c30f0b61393e3008e4e9cc30a54182824d06752b160938267158a1c6a3a1c1071a591be637c87429cbf18b434e42dd85ba0a3472ec60504c1396e3f087c48e571eec3954e598b2a19fa72bc44f1cab037c67947c98f961f22729c5530b9d394614682609c9f164433e41398e7a1f1a09ac13504e204e2726c24b0b9d33b667680fd1a51392e37c87668f4b1eec3d24e498bf63924135861e8f7b17fc149861e8df71bec3de85d48e231cf43884e4989a614ba723c7630e7b1f6439e4e458c721a823a2c6fb0e8a099a3cfc7e10f3d390e25a8d129c8317e430f4e3f820633a271ec62d0bc538ee3b083208e2703f407a8d028def1bdc3894e398c72178a71bc2f31c6b18ac1524e338c5a1a7a718c0b301b138be1f183fc8d071104075467f8d06175c33f4e2d817238ae1f184109c5317ec4e54e278c021a042ee85089c4b180c3404ddb85da0c9c1338ddb0ec1388e0d784d70a5914462eb85df07f5142e25c84b119a50d0e28585d90a21036e1f78c5881ab036c13680d4867f0d0c134833e9c4319bc378846d1c3f0a7470ec5fd0c45386e5a48b8b0d5a2e3270cc1171c2f00ec04a4e158c0e141a709c6d11c230c143504e0f853607923d5cdfb09be1dc429e86f58dea1eaa6fccdf91bf61ec43b6c7c30ed93836137833a9b930a643124ac780763722397c72f158b1f2c3a4437b86960dea200c29d0c49079e0f382710d450fe61fc85db080127462eb85df07ed079e20885df0d39078e0f1826b03cd272e14e8622938f271c4e589d108322762561c29f0c492b0614f8622957f2afc5638acd08322b0a55fcabf158a106c5604abf883e109455f49c79c16273420d89c69c17107c21289c49c1306c4703c4d30a5938162fd861c9c0710442ef86a09c0302241198dff8e0a1f4c3994dfd844616c26fdc34509be00b41ab46f381121c1c379876d06ad37e626f85889bef1ee43c64df5868a139c01983569be700ac0de805c9be315dc1d847258ee21e4c3924def8886178a6f6c447076106a60d481e08e4700bc3918089810202226f5c1b91bd3011c02e4de78bf218826f2c1db00f1378e14d81e09bc30a5c1a04ddf8fb21efa3bac7d10ee93776133873b1bb71f843a24dd9839e01e26ebc1d500f1375606882749ba71f4438a4dd18f6a1e4c385472383161c1c3e187229b9f13842c4444d889a17c432a4dcd87a216d26e5c30b0c720aca0ccc18f033200926e4c3b706c9371e2d58dc5836214c25c3cb871b8714dc56b4b6b835a14b24e4c4250856107c4e48b6b03b302e420841cb83b2072c13a4dc180a20dfa6dfc4d10a3536f613c82831355) (q (ReplayFast.packedGroup 6 0x941be837b079a3a7a7c6c4bf08e53e2e1e68e2c9ddb0d2c7764f89879a0dea7c3c44702752d161c08b449f0b0e3c5634f838e4a062a2c0c70100b9111622285809f0311142218f6e9eff1d3c3e74f7d8066139c1ac4f5d870e3d727bdc40d1d553bb61e78eec9ef309fc30a4f7788e611bc301862f0bc53dd631c830b0d3d3dce3d486529ee30f8c1fd4f6f89e614042f145818b020ec2259c3ef09653db62738f629ed7030420a41dd839a07727b4c43b1be10fa61f38412879710241f4436f87960dba7b3c01b033d3d361a58f4c839f00dc03b807b039e02827b2c05304e93d8e2b685889bd306f46f44f559eaa02326f6c57d1bd9075e1e781d6894f129c22a4f61806a025c04a4f5f830213627a7c5ff1e9d3d761da84f91e4d3d6e2ff82609eb313142394f5780623d4a7aace6906ad3d4e0438f429ea30d241da83b09e9f0a4c3104f4d8ae23c9278ac29304c1038e2858f1501c51c8e00687229e1f19cc3318f191e1e178a79ec0391e793d2e0e480749e930ee47a3c66f0b35140e1da83830a063c9a7a2c7a50e9537560698dd49e6310c47984f4389c60d5a7a0c6930f693cfe2c487b10eda0d5a79ec383009e01da24cc693093118f631e8c0e9e7702ec05f80249e7319242c64f378a420dda6f6c3d11bd93cd61b18f338c0e1422798c4a308ad3cbe26d83eb06d13cb6324858a9df738b41bc4ec9805606e402e46fd8dfa0d5a758c3d11d613aee78f80749c2f0edc70b44f182fa13c275cc03107de0d52735c58b07321162710c4f50a0a178a3e5c4470f95382e2fd854309a614226e1c0d10391145601c804f070601e21b7c51506dd36b61e7837889e313c428f84d8958b10141b641d78a420dea0e4c1c903ae09d23f4c3b31e4d1f9e027834b02391f861dc8e208fb30f0c1ec47d7868a3bea3e9c14115891f460408e6a8de70d1437947cb87a23b2234dc3d10d351f0e30583fc8f8310ac7054355868a0d521acc34506b10d4e1a2835286af0d141ab436f868e0dba3ddc5351b85038604180e086db0d1c1b6408b8102022a046c08101191ee61e18dac8f2b0f3c75c476987a23aea3acc7690eb11cb63b4872c8e931f2c3a4439b8fa60e6a390c7d30e411c5e3ca87168f371eec3cd472f8fb21cba3d4c7d90fad1e663ec87988ea71f643a947198fc21c623c9c7930fd11d763c9875c8f231ee43f347898f861ea23bdc7c30f111dde3e187768e9b1f443a647798fa21e422eac7c10ba90e6e3bd839a8e9b1de41cd42678e9a099a3a5c74b04cd1d263a482668e8f1d1c1334f2780720d92741c6e11d053a7e1f38e9e9ccb0a747324ea386923a8a724c5431c9139863678e6086ff0d2c1bf437786960dda6e0c34b1b8136f61428dbc87d30d341f4436386920d8a1bec34b06f90de61a5837889b30d3c26c436186920d821b4c34906d10d9e1a4836686cb0d241b24e2986923c9a2acc5591c512b1e1a48ac69e57007c0f680ee9e53184c29f46fd8ed61bf2793c03d07660fd428283689e4b0f3c1d84f19887e3c62095c61312c1047601b811c8253075c0e4812b025209d2791c39d074e11ba790c4ef09fa178a379c03109ce1bca78fc04b1e3d094e195822704a53c6e04b8f1a9e3f013413a4f1d89b6163278dc3bb022e1d7e01a80948e031d7c3804e1987663862386c70d0ebe1e1c1ec468382221a0a03fc4ad07b501f603e801100fd3c060238f009bbf099c2ea8ddf0e8d3c6621e85e29e2f00c437941dd83ba09d23a7c2670ed21d3a771c57f1dc535766ae8c11181603e46164d5d9aba03d40818d669abb35cc07e8d5c9e2b1bf4382c7d30e093c4e0cb81e29e23032c06a891a9e1f0d341d84f0d863e34ca6cbc349007a0d926cacd950c92365a785cdcb03e11e3645788bb0d5e22da3b7c78d0f721dba784c5a91da53c1e31b86a09e0b193c2c54dff805206fc0448dff046d357e13480d8981f0c241594c099812040407b8105181d30266af810701fe30226afcc1301f6357a3d9c3950726193c3d94f03862e08d2780c0cb00b53bfe2c085e29dfb0f0c62b4eb19d763ac23d1c7cb0f451ce63af87388f7f0f8c2f147b38f66162a397c7bf0ba91c763ca871c8443099c39782209ddf3bbc2f14efb8062137c37944b38966115a77cc4571def1e2c3bf47af8f5e1f4c3bf4ef58e1a1d7c3c38ea68dff00c4322808880c31f0c37f805f80c2000402f4ef384e20ce2775c3f507e63baa778c17b033d3bbe1a7857f07613a5621d8e948e3f1d7c38f4eed87623bae2bd85790bc536ae3268daa829b0c5c0a64ee9878a33026d6c3c7078a36b2773c1bf00b93b9622380ec9dc706040f84ec989863b2234dc69b09393b861a785e29dbf10ec7674edd8372344276dc31304693b661d781f09daf0fac22d475b8f721d6a06ec57d01ba07c23c5c7d30f153b562be85b29da715f40f8802307613b4625d83de8f671ecc6fb84589d9f15f41d84ebb88761a4c75d4ec788763aee25f849c9d6f12d41ef4eb189823ac2759c4bd07bd3ac61dd81170876127423784730d3238be301867c98db041422c4b4586920edc01d84ff06c928ae3bf87308f5b00a40a747378afa07c2398c4b907bd1c5622380ea8c8b1c343af878707bd142e0148088872f0f7c11b82a39d5e1e120a7c3951d7504760bd8024800b04741d980050a15047625c80051979) (ReplayFast.packedGroup 6 0x2fc05d81811ebe0d7c0124a438de21bb4311869504da04f250ec22b027a09b43118eb48f77079422f816f088210ec1d58333065a0cdc09e80bf01763c640c080251fba00ec01e835f16be086226cc5271b81079622f816f088210ec1d583a70bb20fd430385fd0c162d7c26c863d0f76055419a832d066e04f413980c1017e271c06e8b69018209cc2998dc107122adc0f081e5006e3f424e3c533074e07f478d81e107220de42978ab68f77110431e8b5f0a6610ec37586f10d2a168c2d485c3027a1cdc06e826d04e605ec78d81e107222ada26cc53306660ba437586f102ee080412581fb061207b42d1809f027a012c1368273017600940f0806b156d05be21f844108760e840b8831306660cdc7dd89c708e20fac26c83f50c0e182c5af816f0b7e31743dd8a43143a314a521ca8d1a7128765218a1d177e2a42521c0fb1522290c06f8b3905922bea548c4df09c6300c0fe8d1894872a4453782bf14c528765218a0f057e2872546ca7b0f0a3abc2548b7107223d8476680dc94f732d451fc4a907bb0f141ee47bb888210ec3dd8cf4944f3a4c1ec47bb888233e467784df078a0f641b8ce9306a50aa64f689e9085625a20b7c9c708e213643038b5f0bfa05c4220843f06663eec19b832d066a10f421d86e702de16ac39b80dd003e006c0bd817f1e3609d40ef80c5081e14841b88fdf144e33da0b7c9c708e213643038b5f0bfa0fd40b88441087e0ccc7dd8337066a0ebc1d385b1045205bc0fe8f1b03be158c1c88a7b170d05be1d783a70b6208a44e3847109b2181c5af860b0bfa0fd41f58171088210fc1998fbb066e0cd40b7821905523f847f681e51a761eec51f8b3518162a32154c17106660cdc4e384d908e2181c2fe8b5f02de3f845698171088210fc1998fbb075e0cd419b89c709b211c4303860b16be08641d385b1045205bc2248d59170e3fbc0f282a9037e2ee27f7c03700e63bc25c3c441144e31c2569c171066e271c26c847107ea0fac5fa8bbf1a3d1eee3dd8b870a762b4a7f6c0371de201cc53d4bc5837e06ec5e24d3b98022efc69d4b5f875e0e842dd859a89b3271c5af84d89ef317b47bc4fe98df21f726b2c9f3085625aa605c0df18160b0415e8b14981735945df8c0a85532b6452989f9154a2abc31585f30582037c32c82a91f2f1d443ea49978856265a5afc5bb075e0e842cd8471087a10fc5af4bbf8062021c1aa4b5f9ede0ff226cc9c702e20ccc19b832d066a0ebc1d38b5f09b216fc36785b7043608a42388171088210fc7dd831302de10ec5df8c5d1f2e027c0fe8fe918a208d43998eaf1d021e147f5c3d9072a0f142c484e1191d3fa621d83af1e323d7c1a1835d16e212a466b4f9787423d8421e843f075e3c647cb8f5e9fcf060478c4bbf888231bc21e843f08820ebc1d38f1904ea3d7c7cb81fd1e360d0c1ae8bbf1fcb01441bd4f97843238841fe44d982e22d7c4e3816f075e0e9c2d8821b045213647cb4fe19fc2158a7eec43d07f93e5e0b88337074e3e5c6e08ec29f2f05c46b1c313170a31426b0c44118de2efe5c28d631ac237a45df4b85846a3bf47578f9689b30ccc19b843d08760ebc1d58fdd082e030c05e8f1903021364012819d17093f762388333066e10f421d83af07560e9c7ee8e9f0822030c78c837b03021364012835d033a0d0a7eec43d08760ebc1d58e9f0822030c78c818109e200945c2c08f04312de61d783a70d961b842d64b5f82e20cd44e38441087e0ccc7dd8b5f1e312dc65128a7901be2c6a5b6c40509522d425afcfd716d22c7628f862293cb27bc4f182bf13c929ee5af8c5c944f2c7451380df14f52d7e5af8c5496232e1459a82bf16212d7e26f8b5e96d316ac2d286e6938f05c41d783a708be19ac36b86c70db616b47ee87c1938e1f045b48421083a2dc25b4cb6d084e2de23e0c4290f82108c5b44fe39e3e01ea7f0c21903aa027a7efcabb16be14ec5b24fdd887a10ec78c8527081d3f6e220843b018204f431e8fd9861a3f5e7718f189fab15b41e3874c873710c41e2839a896710dc07c84b288ef1c1c382876d0efe0d541eb83eb094211c623883a108ed3f4e25883d69fa302fc05a80769e9737547a54fcf86aa1dbc22b4f4b813a3d2a7e6c4b107de0f5c7e5ce9306a93f26018808c9f8f069429b81c29c2718b42438e128c6318bc31883b085f70bec3454fc58a6a36fa7e1c385009e075a7e0c34907660ec27dfc3bb022e11ba7dec5591c3e0d9a7cac02f09c23e5278bc3451e2d3eee17f82b29c6717c42298654981f17c414182c504b12d8e361830f0b5238ca5b0c6ad064b0bc41924b5d8b461a8a55ec2ef06492ae6750869e81cb03946074ab796ba2af455c8535156d2d765b0853b0a722d725b0cb630a6e2d8238cc7190e1d3ee62c2874c9bf337ec6fc876d1f6f0e543c083d89f6b10ec1e883b09f6700bc0444fb1878e0f626e6c6931b993ebe31e87369f33040c7cc8f9c9f5b12d41ea4fab8e561cfa7d4c1111f4f11042374fa5897e12627d1c2791bbd3c067428f009f431104077449987a212627cfc66f098a11cc1d7859a8ae715d42b983f507e6178a7cec4b707ad37a60158de90fb21c0638087869f3719bc23647778eee1e027ccce8b01193e5e3c283d89f2b16246e880889f2700a47c8c7d91d1602227c7c437073513561a584d509a6))) (q (ReplayFast.packedGroup 6 0x45c78d80d91c6202d405b8f19004a147c5bc808f02e5136614f86230b7e0ebc1d384d90a8616c41118f1909e213b410c44d9875e039478c42cd8cde2d7a072c51f1ebd01be034829f087619ac2fe86170bf611c45af80f30232045c03780e482eb08a41158dd481cb2f5462f808b0e0a1dfc53d808b0e0e1db4018816f18b901be21f8441074238a41b08369002a01bc06c827105661cdc05fc223043101a605f85d9074e0ebc220843f00d2046408b8463087a1364166822f0eba270c0ba80dd1b960acc07289570b6e09c4137809f0c2e14bc054804f023a1c320bac06901e61d74166808b0e163abc26c80bf074e0464231821b045208ac5468a911396022c382877f0e163abc11786170c3217fc2fd8275046a08cc18981b71de206a400887bb072205d4060837915a73bf41ec4a9180d20464166822f09b2045c10c4a8d80d20464166822f09b202fc08b8e290431272e76d8eb49387136462f475d80d2045c5ea411d87560472166c4d9017e0e8422080690232045c231846113860b3430b85ff18a20cdc11185c303e61bb46e58737002a0da43ae8c0317e62fdc58884e709c230d23aec0f30e1a32e46ac838f09c63462386c0f30876022c38587051d4a1dfc7f58c5c8c1b1c3404442cd9386136405f8441087e01a408c811708c61184079843b085e183448d895704aa037475a8bf506260cd4040825d1c52347c1a28fc90e161c0c3ae8c991942328c16683c51f723c5a4e1c06908c602fc2fd891b18a1255e6e58fbb0dd5246e19b85c30de1136605f806908c611842dd8b5f0bf61bc40b0891b12ae10a44b0416f89be0d5a072c0e51f7605d205fc069017e3f5c111816f03fe1362392c3570e4a063226cc463022e03cc26c49bf837606e45db44d997aa2d7c26c843d087e24ac7b78d1e9257136c1c744d996be086c0bb84db087a10fc7b784d9071e32da26cc08b0e163abc11981bb071e32220f2c70d011505de2768f1882df02fc7eb822300d2045c08c821901e605bc04f817703ca2f521c7c0311ea907960458efd0e1905be1d780690232045c05f8fd7044608640b7819d89e23c620b7c43f00d2046408b80bf1fce3f5c111821902de06744e18175032e08ac114843d0876388419a83ab074e141c2698ec316f23aec0f2805106fe0c2605e802483cb0e34207838e832b2534495853912a105be05f8fd7044601a408b8119075e3f9c10c8463032a05bc0f2819f007a3c642788f5f0b56169429386ed02c20e344a741e5875e3c64111822909e23d7c74d8b6882df02fc7eb822300d2045c08c821908c606540b781a982f600dc0cf41959ca209841498eb482ef10f422083a70fce02a405e84d91e3105be0ea83af00d202fc7eb84631e323d7c4e58b68817f110421f80690232118c6e582b31f761bb437582690b7e188a05dc52706fd01ae305826280d301ac21d844102de3a5c05d8069138619ac50e847103ca2d7c30585fd02ee0ba475a86f1048a037439b85bf03fa06a2034c43b088205bc03580bb1d2e0e8400a81950e6e08a411181e103be3d840348177066608643378b5f09da287478c40bb9d2e0eac31e830905a207b40fd81f5027a05dc13980bf0176077c034802480d705bc220843b075601ac4df830903da3cec09e49bf80d605bc4e1866b137e11c24e1c44108760eac7ec813d017e02ec7eb81e9004926fe0b7806b08be0794220843b074e182c50e83f50bfa0ba47788b5f0dd61bc434a85c30b7e168c09e821901823c6c6e08a9083cb110421d83a107560554199832d066e025409e80bf017600940bd81e904323f5c50e8b5e80d700540b7844100d607d41118fae80d72bec0b7843b088200544e1813d018207941998671040607ec0bb8471151a10f404f806b137e0ff24e0cc1f09ce31224dfc5fd071d079657d81e5138205bc21d8441002a270c09e80c1075e0e841d3863d137e1cdc7cf85ab043237047af8037007a3c6433584710bfa2b4a57dc1e5138205bc21d8441002a270c09e80c1074e3c6c0478201007605dc31e89bf0d8e1b2c39b8b691b822b4e2b18a91871a0e3a0f2c16f0876110400a89c3027a030474b83af074e067450e8f1909b2134c0f285bf09da16c410d822303d62a4410c808f1ac605da548c3330ce2098c17441e583ca31724e0c3af074e27040ce8a1d1e32134c2d685bb0b862a342df8342951b2a3401d8039013d2a360bb8333066e386410c4a1d8cd6181c23849c182de10ec2208015138604f406083af07420e9c4e085b31f3e088c50e845f0ce21eec0bb86d70f8128761d783a70b5a10ec2208e9708e21b9c2fe8b1d1e31270e18683090e6d27062df843b088205bc74b89bf066619c42388e1d0dd526fe2df85c30b7600540b7844108760ebc1d3863d0f761cdc0bb822b0b4a1b6c370813d1b823d7c2388f1907ea0e241c7c38f137e270420f89c2937f108c2108b58871f2d444df842b16a9079621d844102de3a5c1d583a70a660794238866f0ce219ac31e8fdb1fb204f413980bf01763c647eb818109b2088c0128a1d151a14cc1c7803907112a3629983af074e1eec31181770d8e1b6c2d684d31fbd28760ca81e08f77023c10c8037013d07960b7853303ca1eec50e8fdc948708c40d18dda943b117c21d84411d2e10f41d783ab143a290c31186eb0d2a168c7eb813d1c72) (q (ReplayFast.packedGroup 6 0x1a5c098849c96ab09c42084b4192a22b0c200807c96730b7c19f4b358632193435f4b1d8206022a588c107011529ee53d842c960f01dc2af807495f700a4575c0890e0a1dfc7d846778cee178a55fc34b1dbd2ade1d685b6956b1c041ef405d8cbe178a023c04700ba1f6212ec29104b92a460278078951b0f1c25a864d1f5a29f677b845894f71dec3c04a798bfe3a624a9c64d0cfe254a53bc01b1c460dea521c04f06f50176380805c938f0a3c12e43dd894a0f72002c3d9000a0f7a4e1c333066217324dfc3c7078a369a4abc03906cd251e13f825a92770bd43a7451d834a134428e491b85c219fa48bc3c707b51ede2b883b91f6a3c1c1d8416f944e05ba3b7c317046d16263d785888ebb0e1c793470d86aa1dbc22a46fd81aa032c48b468f81723aaa31ec60307f5077e25d80cb03be0f7a2d5c43b097e3e6a28fc3811b2d13b61e38d5680a301447b24377876e0d8a1afc37706bd118e0898fa688c3059c03880d486d300ec1b4445f9de208621bbc31b06ed0e9e3c183d686ff1c140444377863235c21afcd75063e3622166c57d04570d2c792422989a2377a0f4c0f51f91077e380805e836b0f3c79b419d8172104a0cac379079a13320c0c923084a24820bac3b306d105ce123833e823b0f0c25d83d6817f3d9c03a40b78abe078a047c03906d10186030870680df0ecc1b0406988ca180c33d4067891a0c44351406380c6322464884df1925018e03184e309ce3372031ccb909c232da02dc4131f12104202ac28b015a1d2201fc3af007e19ac047819d007e19ac22f805500de01a41d783a700b6059c19a86c70db616b42d98f190a4e05d4386838d017225144a8841b128d016e034803f0ce219ac05b808f00ce016c231843d088205cc031809e816f110421d863d1fb202da031c0d100c602a408e408f807e19c4335806700b619bc10c406788820ebc1d382230b863f5c6e585b280b73c6c01f867100d210fc220805b056609c46af405b807e118c0fe81f71e3619ac02a806f00d2110421d8fd7043608a411580b700b616ac2d28f190dde147c293831302ce3b0c05c838d00cd016e21d844100d200fc3358fd7045602dc23181e903fa19bc78d864100aa10f41d783a71e323d7c26d83430b7e16b43638173011e016c5dc858d1d4a2e9c3c28a3e816f02d409e405b818e0eac05b80a9004a010402d8d3d0b1a3a943c28a7a80b700b437e89c2807f015421e80bf07fa0e8401f80bf08c201a40c08167012a004421d8e2d074e01bc220843f00b607f41008957002a1cdc5b4837f12363c6c11481df0436054418980550c0e0e2c3ae806780ce358448e80df12750606034806f123602fc01f81fd088210fc02d806b0402255c1028f1b087638b402a83a7027e1a9c37886eb1d6a16fc34a85a30e6e3b8c0f18343003605fc4e3837f04ea0e440558d55198610145758ab516822c1c13d8a42807f016c05f805500de01a40c083330de21bac75a86950b46065421e8441075607ec0f6803f01a2375478f80a9036a01b4012403f807e02dc06c419588c20ba43058fd68303016c05f806f00aa01a421f844112ae06040ff82cd0c0e3f5c7f381750e1a00fc05b418180d201bc48d8441087e255c5488167074e10ec05f8e2d00aa03741148b69030205d47618dc10716253a0c0c5bf00de110421f8957123603745b480691522059c196805501ba08a46ea80dd0452383c1c8819518b9016e05f843b00d201bc14b86f10b7e034c02a8391074e10f40ec86eb0b460ddc14d85bb1d6a016c2ec8e15156e35545b68cc280cf29e453e841f14ed016e02a843d07fa1864347405580de01a41d7805b08be0fd402a835f00ce0a5c78c86f10dd6168c7af406780b601541af818100de117c48d83f508c2019c034843f08820ebc06c80b51e323d7c5b48fd712ae027c199817280ab016c1fa845f00ce01bc03480551d6a0cd406c8fe7016d015602d83f500de117c21d80691c5a019c21e843f08820ebc1d583a71fae3f9c78c8957016e0ccc06c80a90de21bac13580250b463d7c1ae837700a9060602d83f508be11840378069087e110470b816704023ad44ab8fd680b7016c05fc471022e2bea02dc61900ce01bc034843d088210ec1d083ab0c8219bc33584ed017e07dc0fe803b06d2136c28481d90302134c05b805b0d1f11041d783a71fae372c2db40b7875602ce05b80b30049016e10d81e3018e02a4012804100b61a3c6ac8bc5157d1a3e2c687b71d4a1ce43c28233137e0f641e28c8e80b7348c2c68ba10f623a1402d802b1a1502fe33584ed0cde186421e843f075e0e841d380bf06d2388454644ed875e13b205fc66b0cde11041d783a7007a02fc7eb8dcb0d1e0862546c50909a62a3405f85b0951b170c10c406780d210f422083a107563c6c068803901522a341b4836300ce0e1c08e802503022bec337866b0a112bee30c806f00d210fc22084711236255c0ae8a918de23ad42dd80dc951b110421e806901a202a401c80d300de10fc22f83f5151a1bac1998fbb00d205d47eb4a8d87561a547f38f1f0049272e74983d6938700b402d47bb806202223aec5bf0ad11c36114822b04e9186608c867108e113660dd8ace80df01bc034829f087a0ebc31184d9023219c423883fd09db3c64072c4ef01c913660378069053e188c7f383ab09b2) (ReplayFast.packedGroup 6 0x3d3250cca23057e286282ec091024137467d98dd11ec5003e0de805e8017002c0078fd488bb041422e505b8de21bb430d869704e941661c0905589fe415227bc02f1f3105de27b817687370e6c79250579ec63a948194fff85223ffa82ac03d07660d92829c4bf07f141462bb8f5086c313e41b050318c9240c222ec64f08b9413e07d808d805e02323c1c78307b9413625c8b7aa0970ecc2394d0f805e343a3d7c7af1ec53a5e0198e969f5f00cc7d74c15896e129460a503787de2ff203ec25d00f933b667680fb020e33ca33bc5750d3d199e33386769b5f12dc6d74baba06e2eaa680cd0118f604046554f879f0e03ba824c3eb1e45411e66c8fc31981040e0818d28a08b07e48214f838cde13147c150438de6317a680c1031a0105fe0bf81f0a0830e141bc4f379e6e0d5a81fc3911295089e205849a844b08941134ec5853e3b1281ec4bb1d2137f62be8dfca077119c1fc4227844e09d281ccfc3191540de0808bae9dab1a4c1118ed48dab1b547a750358e0a28aa819c7851f61380e29081b51fca16b47318e029faf3f5c38541d183a2027401b8a9086fb013c1be50318ada161a3a1c7431a9d40be27384df1a2d40b621884549f4f3e9c7d84fd9873211526fac4e71fb237d2815c10718b140a6631902789721bfa812c3950b1537660278dd8855704b408782ab1dc93c5e0318f16a0472bac66f50218062407e5758d1a8b5f3b8c2f141d78b8e0f3c29081d71fca16bc0e541d78b8e075a80ec39d09353f2e7e583d895230e14548501b87de323280ccfb10efe1dac06d83548acf0fbc5df41d7879e14840eb85671fca014c30d82750b5f089c34a85ae8de71bcc77fc1f3189d369e1e785211b4d39a6018846d08e60fac0798e68895707c47718efe80c306e40308fb2887312ac21c5017884e2efa80acf4108d938fe1e284a91d2104460888e3ea0270f1c7c45011823211c2745c7d91d163eca807c28d04e936de1e28db69f2300c47c84dd7806e375a806c4c108761a6a805c4c50b951e3e3c7858ca00b37d42739004958b104c24f4777947e1ddc56250098f5e0f524afc34312bd401e327858ca00b193c7ec500383ba375403e4fef8f3613a21a2c3ef09620d1451f877f0ed63fbc1aa80030735400630482609fff357c130860508e13d56254895a81a700dc0698f549ffb1ebc2c64ffb8dca0cfa7fcc405117d3fde18286a29e770fbc2588f3a9feb0f140b745138a260dea7c6c43b1f193fce3278ff18ada162a735c64f020a39aa7f7c3990ed61e2c2c2c3530b0a11527f6cfb717e53fae3d287cc9fcf0e444a74fe18e5e1e845c34f018fb23c043c04fdf8d0a16da7eec82912123f6e21188e69fb31dc47ebcea50b1932462738c909397272c6fa4fd18d2612fc3774fc9858a04e27d7c4e71f5d3cfe01984e71e7d363e25b8d8e9f7700cc7e64fb987b20a8c1194e938fb23a4c76d41d383a6071c13a411d9bea1db43c0811c8873101421c4a279bea0f0c51340f7824a03da7dbcdf50066139c3b68fb71e7d3ebe2b68f3e9f5b1dfc3b5814d9bea2fca07bc0f70299115e21b84569f3f3e7c2c6445781f2115a00ac0150e6d3e9e7ea877c8907044c22084748873049421c84829f3f08dc74087329f37044c71fc44101d916262c487728e271c4c71f8cf29a07340c680c1071a0139a60468e6906a93e26018860c9afb129425a8d7c9f070ee42cd83af08d93d9675587729ebf0f1c6304daf895e12f46d7407f878a01fa7aac1d300e93cee1aa8f379d260f7a792c77f07b938661e38e189d1b3a340464ef7818209d274bc4e31d2d3b861dc867902323a5276fc3571d260f72762c0b501ad072604e81c8992300cc64847678d5a1d9a040c0811d8904e613f813896b3130c5ac403f898a00fa76dc0331e853aa60158f42983f0bc460f451d8a6e14724a3c5ed128d02ee1e780ba81cb15fc0724619898a18623e5c12d0f952e1e29b8ea885b70b6c5c3437780760dda1b4c3b706d13b362bf8f5e80d70a440354ebb817239b2278c57909e139962fd8e649d6b0f64755ce9306ad3a8e1e6834b1ed13a6e220811108e53a66180822c9d2f0d5c7498fb09cc7398c2d64e899e3e01da2a2c4d30a8a2daa73fc4ff1d4539461c18f269b871b5473f41c9839201dc6e18078839301340258dd5039201f26ecc0371bb138c614f86209c3b3e747458b1c9bcb00e41c38de49c3300c47e64e0f879a0ec23b9c3c50ee537ee1a68ee08b0306fc2c08dfa9bbf00b47e64047805606e40234ddb8bfa18726e0c00d0315369e2be85c11bf9365e2d885af062215ec6c4c48d0d4135d674287811fa50e9e22b83c51bee0e9a6b8c03907060d8a231c3bb08c532467c183568ee712bc1eb45818b021dca2dac3e3081d16be2da83a90b5d04e664881391ef12b161e48ac49ac702e406b47678c521d9c5b04d618c5619526aec5f504b130266048d5c9abf182c74c4d578bd214ec69dc2890c2904f6060813c99ef1d4471a4cf58ea21cea388c711019d328e2f982588ecf1d9c3294c998aba1002648c5ed04ad097e302825e986b1b5c14c8de6983f1ab4346c6290d19302e32a87a90f8d2f1633884728c4717fc1498622976f0a4c2ff825e8eb71d6c3844b878c1639425bcc34b069a06725b8c80700492db614c86cb1d112da603c8fd103b92d7e2fe8ac096b3)))) (q (q (ReplayFast.packedGroup 6 0x7346ea4959878e2faa4aac4db010d250623383f6927f11941fb493d8a6e425a493c27f1c35045608a8e169243125418880c10d42177c20b457b8f2a00441c081b5074615ec1b1836507c63c823eec2f9015a1d123eacb3101be2a221accd6f094a35b2043c031010e0d623acc34d06920e7c23983fe8e2718fc6fd468d860209041a0453b860a1b2c1a040f98e2603e45fe42918c6e37ba074c2d901d103e65f880f917dd09565cb8c27037a305a07ecd5301fa301a0c8c16b0dca0d02074c0e903260972074c2dd01d10606212880e81d30a447ad819103020a4485280e904de0ce40b3825512820a4485280e904de0ce40b3816b04aa109449f418183220a4485280e904de0ce40b5818106761a9c0a8853b08a617c4160862b12421f6c3ea87c90ea20984304865b0d1a10945288d5715091a36852829101d209bc19c815102ce249a32dc2f51cf514ee14890a501d209bc19c816702d625740c890a5052203a4137833902ce259a0c8c291214a03a4137833902ce357c4ac8291214a03a4137833902ba05ac6af847102ce25540c08291214a03a4137833b0d4e0ce40a882551abe11440c88a7f164a0bd406f82c10c560a9c3ac87dd04c2179449041918302114414890a501d209bc19d86a7067205440b582551abe179c32d868d0a7624f41608d1d037606fc6bf8bcb1e3e00dc13085db0c1227245ba86cf032124f66af829120022c82346c167127911fe23f82fd0d1924f635384510bce34ec3e387a9127a24861608d608cb7293c55482f501be0b04315865b1ac1060653c90a501d20a44137833902ce05740b58d5f030224824fbc83b0049248e4918f871481248e49189f50a6a27da491c5390a7628f248fc3a5156d0606491891e81d303a48528d5f1d860cfc0b5816702ba247c7a78180924710944914ec39d86427a76cc16b1ff503a614890a101d13af62548ebc832303cc12e8ee52056064401283a507561272074c0f3201e0c0c8548255215e03a4076801f1db142be0798fff04ba07f467650ad8582429a4b3c42512cd42ae1ce83a1093942a6180900ea0570a4481547a38f46146a853c6b51a6542960f9825ca1472f9c8228cb6a14305ac06b5091873e0eac2374ced99da42445fb4e23873a0dea6d1c37d06f20f3c7114d959b4636546974da38c9a192c6d14925860a403a099c92502650c361868908a13f0a4406b509199da2fbc07f8bfca05709842ed80a89f0f291429b89fa924b3e1c074475b875a113e01181f0861b14ec436425584aa0972165c45308a2235212ac29105fe09540f9833885431064402425582ba059c0b582a11abe0c4c12a8fff05ba07f40ff830d18a640ac165875b01150c365ee8bfd1806193c4928959089e25720d5c1ab061941d683a909094f70fbc53d8fd296b719245ad509d8c3a38142fc859aa1371d4471a4f7388ca0fe26aec2bd1ab9327631a869c8fa30ee421d866f0b5611cc1f587d0831b3f0c64e41898bda3de47b987c6800f063400381889ed712247b55099891a04da1bace9f004a0dd40618414a12f061468b4581805a160255fc3cd157d1f4607987d0a12b00bc74750938e0a1dfc83fc4b107bd3e5e1da8d708f5f1ebc48b4e4783e2007c078465b9f2e0a9a32bc53b030a3f222e8c6570ba2196a71ac2f51c692ede0c98bb6864b09e472383249ccf0ac42554e1b8bda399c7bc4b8fa0fe386c5c78b4ca123013c1c180391e7a01e4716854506f941f601c907c9bd700ac6f54e6f876a39ba845c0390706013c03d4bc197822f360dc81bf1a2d2f065e681bb178141fe342907e9eb30ee47ac4d7d896e35f27dfc4c11f7d1d7e04b875ea0cf17dc8334d0f8062343a806c13120190fa6060908a817b02f41f44f77875e3dda5a0c6131681423e30383fa9bcb02746f24fbf88763efa23ec47d1a553be61ed83eb1df13f961c1804f03aa13fc3368efb9ca2255c1ce8efa9baf013c6eb4f378066138c79b41d78702075a2f0c795002201b2284c5e10a1117662f085d907f538ae7f28e2aa11b0f0c7e6508b891238aa844c6490c9e34ca843c61316c94216083808ca10710ac29f430f8b520c3c34f508184f641a283fce1b171e41fa186c30d04592e3e3588b8ea0ff1aa45a54b8f8d6e2e3a4e0c9c109be138c610507b877a41ea75cc7070eda3ae283ece510706013c26a8f329eb319bc7ac43a7894a10c41d347839bee1e0a83dc10d1ec141e626d83688aff00e479383630c0e15fa83bc3d10b6e16c434985ce8aeb15d41d4804f1ae239bc1f183789c1f111c1a58e0ea0eb0f34839c04f06f6151403c457f8afe1422341c12d0d053d9e2de8ed587a23b52775ceeb1ecd41c625b8f9d0efe1e2c7408e6a9e6739447998d708b570ee42d544d7835e135c297506f812e385a836c25902121c5c3a0506b853217ec37186209f931adc7e4506984ae3eac0e1506784fa096a7f0c4d11fc139be7b78e50893310ec24c8e6f0ed13d9e1a483b31f69122e01b8f6700f51216245848507610f9e1f380bd015141962fe86209bb30e0c6ec4f95805e3e541ca860ca0c715c41dc8fb48ebf0edc086875e80db0ed427c838106c9019603680650049246615183de88ef00c41c7808901e611da065c0cb123141861da84f90b3524560658914a0bf0b1415d8afe9e9b00a43064361876a0e041b04a238772) (q (ReplayFast.packedGroup 6 0x37c5478a67152e17d46ae8fe90cb1099e38e8251060a1b3c73082d9067609ac06e86370c6a18b42ef8e7302e6059c0aa871504da05b44138ff704ce11e438a80ed128e124c11687d3130a26546998997130e1ad44c7499781be319a4cac2c1057a26b24c4cd33096a359a4c2c975083e25da3e9c7d30856261249dc0ad127526162118a2e8fa726143e9842b08462a024c2c1a5034e10ac54e494789360ec41a58412904f18dc39ac5a90b4e1cd4769471d84a20c143678e6105b20cec13580dd0bba18dc31a89231ce605cc0b381550e2a05b45b6871d0b52169c39a882707611c7612883050d9e0b645b68e611ce605cc0b6816702aa0cec38a826b01ba177431b86351246400c3168ff708f208b44c2871d128e4134699498594ca26a455149478e3a34cc4a389d50d6a27824a3c42b150e2b24576900f146d209e48288f10856209a491c5a316ba14c41a583cd0f230ec4133c5970b95037612883050d9e0b647308e7302e6059c0aa8715067609dc0b6813f16da0c4c350830f0d3e11e477285a30e6a0374801899709b6164c7278e9504ce1e445bd8b13148a2a4c5c484510e3a17cc48dc0df20d91e463c8891b05820afc508491b9a6634bc32486b51ace2a1c06f8a368f23291c54a8af3201e278238ec2bd057e291a133cac915462b544ee898881bb094418286cf05b23984739817302ce055438a830f0d3e1cd4350833b04ee05b45b680dd04ce164c7278e53163e2bd415489b512e21af638e89bc855310ac58d429194e629b4215898484cf1674133829114ba29cc5378b87030a1e8439e8946852306942ce8291166e26ec5748b87015a0aa2148c1a50b3a0a44056842b16562b8c5c382a985f23d12148c1a50b3a26dc4ce8819170e0be475087a7091e1d3c05889b284cf264c555842b1561096e0198fca81bb094418286cf05b23984739817302ce055438a830f0d3e1cd42d1859d0d423b9423c833b04ee05b409f8b6d0d0a0c4c15486bd01ba164c12d8dfb1d423b34148425b8d421c54187869f0e6a165474a813f0b3a0aa42d08ee503e2164c2ca81a50b46167423c80231d420814676848f1246096c3c8826681bb0c4c12886850d9e0c1416c8b6d1cc239cc0b9813f02da059c19d8277061e1a7c350847902aa1c54772859d05521af439a80dc8e3b1ad41648d3284cf099c4d340dd834a167477283d108f20c14367833b04ee04fc5b682d91dc603747698eb1091e0a442e7891b0a66096c3c882671346269420f89aa84cf0bd405682670e3a049c06f899194161084506479185ea1e44056874f04ce1d243d3871d0eaa146c09385d301be0a9415f8a3b1496107c51a479185ea1e44058874f04ce1d243d3871d0eaa146c09385d301be0a9415f897c8f2327344e789750c0e395c4e2425b834a2e1c3d3893b015a02c412d89a28e6b024c2cb80dc84b72e1c3d0873d030a17d412d46bd85ea1cd435e879113f62a7c4cd81a720a91e4629a8d65057a037c6998d1d1ad208dc2dc87331d5e34bc740878507be0f6435a90248e6b27c44c88aa713ca2a6235ec9dd1a66347411b8735132a1e444fd8acd0d7a037c2288ffa932b26244f98995153a27960d387d293bb0af415f89fd1c9e27d24c4cd331a3a1ad411b87331d02163469785950b262b42154c2a914aa2944215897e85530aa44ee898914b62a3c4f682f31c9e0af454b89df194526262f6898913d22a1452c82bd1c9e0bcc545825913bf33dc39d4989931227ac72789ef13ca429a4c4c2bd1a661ad421589891c9e263a4eeca6714c2298c4f18e4f215a29a2154cb870f421cf4154898314ce10ac53042a98bea061412b82bd0551265e34f85a30d4211e41879003132e2a4c4c5842b150d265e4ee8ac9132e2b524eec9a913be2e0c4ee8aef201e28f24efc2f515be2bc452289df034641566ae902b815a377256fcadf13aa25e415e84b91a652b7e56f842b146d2b7e3e981a308562bb24d4cadf162628444d4900f83461f4a801c9b9167610ac59647158c7239146e5869f0e2a111c009801900423a84049859708be173c04f855300f50b6614682d9067540062438e109ff717cc164906c9f0f154c1c44f5b8b5a06c42d94eef820a2fda297c4451ddd135e26b852f069e0092798c5710b7216b278fc4b520123ce2322c6451f652f162628bc49e2b12a474744d5876635c41f983f51ca2013c1c18039087e13542f14f078b461baa0bace051bb605d2780c3b300720e1c3ae836309de13f41f98f190cce11ca4aac3eb12a93b0e01f84729cf709b4134813a8ceb00b475a465d8cba19a46fd46658cca19d46fd45878732161a253c4310c92129a717c6311c5d386e0d3859f1b7d0a9e17a82a7024e1c743ab4def860604ea6bfc1a3046207026b7c02b1e0135b61db907c84a717040ed809d04a6012a6b0c04f070a01ea613c03920e9305e25087ae979718ac32d4b9787ce0de23e8c4bf0fa12c963098ad68a533c4c55d405380a614a41bd445588623cc416384549643136c7a44abd8166035a55bc38720a92aa61778ddd12cd050e0a18abc94ff0a6430f4a4f85321b8c83249c9860a3c1a33bc3b920c619dc24249678be60b1412b495d8bfa38c2184c16320b90a4e2ff8f14839b17fc14982628187030c184407787c6016a026c3eb20f1012e03b804d0096400a03bc07700f2) (ReplayFast.packedGroup 6 0x10644b9435b860a1b3c34f86350bae3fdc076825100b20ad416882df05c202dc06e81b104ce0cbc2e585970762124c21584210c4228ca076c251060a1b3c16c8059056a0b7c17080b701ba06c40b6821301da25dc4f48a3b06b628321bfc5df0bae144482583fc86b70a4484d873a852309f465140ed836205b405b805905c20ad412883050d9e0b64148837f01da0d6c5858b7304fa17cc5e5849199ea0962076c0b706fe037c12883050d9e016415a82d105be0b8406e81b104ce03b40b6813f0426276c3158bcb0eae1c5c248859719fa04243248cf889231b3c1828ea115723fdc31a847907620a9c24980b113990d6e05b837f01be0c143678059056a0b4416f82e101ba06c413380ed02da04fc056849106b63a847fb869f08f2189c153435b99fa33cc0498597077e33e41ad8b5a8923037c239809307662fbc37f8cee86ff094418286cf05b2016415a82e1016e03740d8816d04260dfa148c251060a1b3c16c8059056a0b4416f82e1016e03740d880ed02da084c342831307d611c4148837f930e2984545827d19461cec3a88e3704ee2962148c0df0522276c154c45319e50a466798ceb19fa114c58786bf04fa17dc3f582590e721cec11b86550469099e076816d04a20c143678213073e11cc1338ff70d3e175c31387590522215442088f701be0b2c679429188f20e7c23980ed027e0a441548e57084e205a154c853103e037c4134291902a109c41e4267873e0e9478441b180b208040d8422d906620d40c288428363094405040dd80b20b7c16886cf060a09440aa834104da03740998def004212441338ea0827717d40c2906881bb055418282510d9e0d0414c821300b20b8416f8ff70d3e019c06e8491092a175c3ac87c0816f1b3c1828251016e05541a0826b027616a4116413b827602dc0aa830504a21b3c1a0826d0426016416f82d1036218dc1488ff7026e03bc00f87368523094418286cf016e04ec109805905a2123434c80dd113e10ac40c41b18d42123424a81b1136a107c4d941b1884610ac593413b860a094436780b702aa0d0414c821300b20b444dd813b0d42123424a8b3108422ca209dc059060a094436780b702aa0d0414c82d1114609b406e86990275037631a863704a21b3c7fb84970f2102de02c82e105be0b4415a8251060a1b3c16c80b701ba06c45808a73143e2cfc13e8141015a328c39d87410dee033c02b827715d2196459d85a30b96085c04f427780b21b3c12885a90406172a0d8c0dd04a20c14367805905a20b6414c8e7d02da06c413b85e50bae17f42fd830f0d3e167414882a915f2109c57b42a984a20a6473e816d00b20b4415a82a906fe121439d879f1b7e069c571842715c1121613e825886ff1b3c2998dc8855309f45728259034e12aa148c5fd14da109c53542778d9e0a6431041b185321b3c18286210bae17f434f85a3165a109c59140dd8d9e01641688251060a084c05b89bb1d0626ba05bc251060a1b3c109805905c20b7c16882b505b20374187869f0b3a168c13b816d052226844b889bd133a26e44da827f0d6a069c4d780b7132606c429c848485230ad41458291016e0aa213bc3050d9e094410980dd0d3e168c18786a100b20b8416f82d1056a0b641a08277052a1774148900106fe108c44e429185222a8452e8b0315ba2bf457c80ad0bce068c17c85390d6a19de7bf8614852317b412c873b05222ab45268a9b0cb3069c3ee42918bda096439d829114e22b9c32ac1a30fb90a462f682590e76183c14881a50fba10ac57145dd8b4616744d0881912e226f44ce89b91326068c29c837f136a06c435a84858ba63de47f5851a86ff1684242826781260282109c1671bc1037602c82d104a20c1436782d901ba09fc14589a081bb01641688251060a1b3c06e816d0426206426784cd0cee1a642e542138846133c26684870d32227433b85ca836310ac13389b881bb016416882df05c2094418286cf05b203740d88b1b016f01cc2af80b70426173a0d8c2b506fe196431385d70bbe10ac4d089bd0bda1ad422884250caa26c43ed87c91ef214d41fe89af06ba26da06ec6350c6e177402c82d1056a094418286cf05b203741bf8b2d15f229b44da89230bda06840d8825915c612ae3ee873a86ff18d431b85dd0bae177c21589b9124606c40d784aa81bb189c307805905c20b7c16882b504a20c1436782d90522037432c82678856264c4d089bd0a7217b435a84511816185206ec6350c6e016417082d1056a094418286cf05b22be4555889f136a2ccc0d28ca308461cec59387dd15c616a47fb85cb0926165c1d8405984a20c1436782d9062605cc19d8b6d1cc239cc09f816d02ce055413b871501ba18b438e826700b20a441bf8af914362aac4da8b33034a0b246518d1d0e761f7448c823486ff0dfc32cc42b12e10dfe21586bd1341016658089bb15622cc45398a1f167e069405684510592328c68e873b0e821f7437b8717046a033c085873300b20dfa133c71d01ba18dc12883050d9e0b647308e7302e6059c0aa8715067609dc0b68b6d04ce196439a8ff68cb318dc3168627027e11e434c80ed0b9617342c185930b2e14cc239865913f627b45208a1512f606940c284d10bea24ec3ce84e88cb31f4c32c8a890faa2764413c0ad054d1f4e16082bd162d19666998989096a))) (q (ReplayFast.packedGroup 6 0x20a421488da903333b442245a5869e0d2c2d28dc4902f205c48986b311ed205e35c86ad11f11e763ce890f0d7623da3f5c41b11c513ee011801709f6067a3edc603127d1f5648886ad121d1f4e03a838a8f83106c45547a382c6203a3cec6b70d7223d23c8c82b0d6e206a3c7c41b115914ae2d1852a8ea709ac706474f890e103a3a4c53710d91ce63168dfa8e6f09e44b34735875a0e9412682950d1a16da38dc71b11851cce1a4834b00e60e3238ec8cd119e1aa4468426784ce21d238cc71910e11c6e29a88cc8c3f0eb41cf8e410c3e17ec2cd47158e2a241a38cc8610d6e21ba38ac9050d6e22ca388c8a9119a1adc467470f921a242435888b48d7b21b40c2888e8d43242c48486b711691a7e479890b0d6a242233bc90d0d5a242a32cc8cd0cab107c45f4621903a10ac46645dd869a0d2c407842b083e1fb40ce880481e30eac078449f87560e945bc849e8ba718140cf45d1910a0afc44b45af873e005c16f80948b4f136c75a45a186920d2c1c588008b2f20042c7c34b06920e222bfc8b911260adc452452f917e2de440e451b91aa2374255c34d069610ac20f881f033a234a24dc34907f106060c08b70892f106c2148820892b20e444b82c11171033e0568145019d124e1368e74891f013c820447180720e842218f27211e0d8a235ca19056e0b14510445b874615fa16ac44114450a2e21d834907ea0fcc29740f1804203ac16a80f0821f043c0968ee482070a2c0818101020a2ff2205c6d714fd0efe2588b4e86ff12c45ab435b813e253a197c377158e0fac26d878f08b506d61c081b485e73a043c584b50c923f64796424d852a093473e42a78d5218a4719423d85ca08f468e428b9a062fc2143c2b905862bfa069c09701a509de134826b04da3d2a133c8810d6e21fa081c26702063bbc61642679a06304205ac0b9016a127a113c0ad05de1d120c9c28703863eac83341278ba23fa412b40fd88d203b636c8e5881bb024405040d988d63892059c29b0166019406c40b78cfe3c6c10c40938326271a02cc29504860ce200fc43b08e5006e18280590362005436789c9091e18dc34f85a301ba0c3c23c82df05c20e8474a844702da04fc05b825104260ad416c822700ae025c00d801f0126261c4c7845119e612e407e409381be33cc04989cd08a2274a049c0df016205fc31580ed13b5007e00f809301da037c2108a5e81db33cc25a8cfc8127298458780df015a0a9a00fc27d003e024c17980ed15022a2c54380af0522069c6ee40ed85e6108454189df0521024e52c842114ad007e13e82f501be02b40938719019d006e18286cf002a18dc18789c9091e06c40b682510426016416f801b140625b42108a0080370c1436780150c6e1a7c2d189c9091e06c40b682510426016416f801b146e25e42108a30803702dc179805905be1b3c00a89c9091e0c140d8816d027e0374128821305c20ad416c81a70036099c4be89750162007c12883050d9e084c02c82df05b225bc13f80ed0125099e4c880ad04fa196438780ce844f01641288201013d03b613f827b12f615744b540939b9225ea00fc7470ea638d200dc9e913ce10844b4401584ee0944367805903620ad416882df05c202dc06e82670036005404f401b842e024c2e5401584a21b3c02c82b505a20b7c17080b701ba06c41338015138612542e7401583620c1402c801b01da094436782b505a20b7c17080b701ba099c0b68213060a1b3c16c82b505a20b8409f832f002a0b7c168832f05c20c143678621003e163c2cb85b91eba11cc7fb869f13a21f0424983b0803f172c2d085a71dc612ac00f86991d5a0dfc808401f8d42089c2f140158a66015c2ed85e50bae1a8434f84790b3a168c2d38fc30936005420980ab003e0d6c1df842b13060a2c4d643bf962e0a2c533435b9932156c7f1401f803e09f4388401f86b60efc179801f034e09fc13d840b01be05fc09385d30f461c6a205c98d193225fa1dfc9810516267a153c62b054d0d6e4f0898b051718ac0bfc0df054d007e17981a70e9e1d243d387550a36174c152401b81da094418286cf05b2016415a82d105be0b8405b80dd0362099c0b6821306b6168c2d485a10b4e024c00d85db0bca175c350849b003e0a2c4be896d12f23a8417981a7013e165c83b853302fe3f0c4bd841304fe1ad4055867685170a2c2d085a90b46125483b428b84fa16a42d1859d0a6605fc2158a45140a27b40d3893b0f4e109c6df8a2d0c0e29020bfc5b9012617f42a8855b08e23a841df8957013d007e2d085a90b4616744f1896f13fe28440d38ea10b2e41dc299801f127610ac3d38a151b7e1544507401f85160a1c50a8c9913e1006e02c82b505a20b7c17080b701ba06c4133835b0126102c24a80590d9e09442e78e110bbe16842d481b1065e0374182821305a207c40bf801f0036027c13a80c51f86103a205c05905a203740d8835b0b4e16a40b686990936102c1f185ae8127024c750440b81ba06c40b6835b0b4e126c34c85a10b52168c1828059056a0b4416f82e1016e099c1978471092a125c7508093077e03942f1840b095705fc13a449784a241da24ac5971d410d6e0768251060a1b3c02c82b505a20b7c17080b701ba06c413382131fee1a7c2ef85d70c6a0d6c2e585cd0b2e085c77083b1092625d404f8f5d07ee) (q (ReplayFast.packedGroup 6 0x1a1449d8349069614cc0e08901030a1c742a489070716134402b8fc70e4e1ca43cf87991c362e1c27488810b3a160c12085ca838302ac63186851276154c38e419384de09ac12880c982da0d02055cc630046005c08580ab0382089c46d8f4f0326224c2fb8dc920d614cc06488ce8327318c05581c1044e236c2f8810b0046005c6e4906b0a66232c064ce710a9a067c631890b0d0a0e941d685ad0c52223c47e886d120609ec0c284d1034a03245bc88e707c21bec39d879704ae192c27440c9911e09ec41490670326346c39d868901921d120e0c90b0d5623ca055c10b1d06233c24d897102163a0c0558153844e22f2055cc630d56042c1a6834b1182372429985470aba231443181a51e9e221c13d818502a622fc2098b791ed602ac40e885120ce0bf46ee4153830a09ec0d28c630d5623042f7862907c2054c37c872d083a095c0e0881d056a08bc76c415389a21752085c0d7116a25bc45440d798c6035c34286ad0faa19dc4b788ce81af0c4c63180d71226054c350890f0452240408585330a6a14ac38a410b81ae244c63181530f3a0c4c487828504522404388874f11d61a841a4834d0696042c2d482eb04ce1e9c396841b0712237c2af87c30e32224c0c28d7e8217035c4898c6302a61e74189890f050a08a448087110e9e23ac3508349069a0d2c7ba88a508360e2c1c488df00ae15242af87c30e2a1c64085889285d71a842ce85a90b46099c38a81a71b7d08a6631831302a61c440a98c6306261a841a4834b1f0d054e06b8153119e155c2c7415381ae054c485422786920d344a3415381ae054c2ad88ce82a7035c4898153120e1ef44678e7111262404011801710e2067c49e41538a8e14aa0a2c55b1bb5042e29b81a5056e04ea06bcc630d72035c0a9810b028a205c4bb830f0bae39dc19041458216035c0a98227028a141c4b785a511a21d3c18785d70c4e18e47188e7710c622f4461881d117e22644628281034a17c405783e105d608a2283c14518c60d3c1a5867711b623f43a78dc70be2232c47389031ce20f843a484d110da3d3c44781850e6e1cec39f86fb0f36190c274414598c617ec718849b0cee236c414874f127d042e06b815318c6051428382270aa2042c33b896f11a1042e1d683a506961d3c033810b0c4e191c2fe8e49093616c2323c3a50b1e25bc2a68d968bfb16744658863117a230c45f85a30be20f847f088c48aa339c4468810b0bae39dc465450798c61ae42a843218a0e0c820a2c0d702a6318c35c81450aa3205c4bb8c990aa20c86190849b11dd154663189770a0f156c460432189b6219c01180170f7a14ac0cf888b127a23c2188c8d710f2215c47d888d104a0bb40d382792056303a0a2c0d706220512113c349069a17f4190884907ed05160a98c63069e0d3433b887d10b21d3c17688e70162141c47e8e650bf621b47188e390502068c11888291142051415d82271c75141e4658e7110da3d3c14081a3111e0614554431181ae054c4b7883b01ae054c4b7831112d6200224dc5930a0d0c861a4834d08ce25a2188c0d702a625bc0b1880085370d3c1a588c5035a218a0a9cc630d6e0c4c42386a10f3a1e8c4b5880e82170c446c440d78aa2191c63186b70936035c0a9889081af03cc631879d0faa21d418986a1058e1adc1a78349069a0d2c13c8ca30e76042c3c88ebb11d20ff42eb8607061e23fc13382ed06421c640d6829b0e2a035c0d3874482170b1c13c8ca30e821c5c24d844907d625ec0a48bbf0215191e0798c63058e1adc1d5839f08ea23742298d29040226045fe455181e6008c00b898509363d3c4c5898f0aa2155c2ad856111fa067c46d888f10da06142298d128aa314cc7a780f3130a126c1638c631196151c2ae85511322192432384531112236443288d704f2328c26881851fde1cfa4c8cd2904022ff24c7c0f3130a126c2c7898e931703cc4c2849b06920d2c4c58389131f318c35c88c1117a2344561874f103a263620e88be931703cc4c2849b1316114c46d855b1179262e0798985130325ec1a58f911a811cf61a4834d07ff182c1ff415381e60eac1cf8349069a260206bc0ab0162035c0a9885a86430bb413c8185034608c439b873b0e7a1d143b180ab01620c8442d813f062242624c4c3f911b925d64ba88b4930f17e439c498587560e7c1a4834d128e11d24bbc90b0d7223ca0e6c1cd04220a4a3c6c9770f19260e1008dca913f0eb4011889e90eb0eac01080ef10ea03aa3eac7d50d6e1ac448949818f8611d24bfc1690ff525f63018349069a0fda4bdc34918a9141e1a783490bf61544283497991e61aec484497792ee23e435888f492ef1aec359891092eb243435988f292e70d3c1a6866692e3230c4b7c3490696156c1c4496d8852206a3a7c34d06961d3a304c6090a1d25ae048824b014125a62fe83f692cf107441f484998c60eac1cf8349069a212423a86b7108e251e2fe83fc927f1074473493b92122434354890a9247180c1fe4759875617f43ac45d38046005c30085d292330e7c00b8247012922ce2d485ca8b5f16bc124833e913f16a40f8489d9092211c35a884090eb1234722452b869e0d2c295430d861a23f242ac85510ea23e435488f690eb1abc35a891290ab243c48886ab11e9210e1a4834b07150a8e15187d89067156c40048279212) (ReplayFast.packedGroup 6 0x6c416880f10fda1fe406f87ee818b09341a48017003a0d2c0a040678162042402a801b0692005c00e834b00ce04dc12680c5028309443e940c590ea0cfc06282d30eb504de08480af00aa006c0558911105e217405a83030682050473d4067821202bc02a801b0156019c488882f10ba0c0c05a8493026e0506244842311d902d6128881280cf02c4084805500360d2400b801d0696093403380b5018a1d6a033c25100ea0e343f885c100cd037e0a080df19d10426058834906960e2c0848829016201c44064109821202ac486874f1fb5042e2118828821302bc48440b1919602bc02a801b18c602c4126871c818b39f413585a91d3102c605588d1018a005c00e8055003602c414b807b01462002062c24900a902be02a801b01560a64057896f11a202c673e8251100102be02a8299003602ac057833d060a2432057c0550532006c055890d03ea14ea056c1a3034a21ea02ac10b18c6035c00d88b70d6a22bc26680d718c622dc35a88af00aa221413f80ab1176121c24688ad109e02bc44b862b057e02b2057c0b101ae22dc63186a1015622ec1a7834d0c7238e47ba830f0b3a168c133871505f2069c3a587a51f8a106c4588607115502b606b80ab1176318c45b86b5115e121c456848d069202b481d87c0815b035c42788b700aa221413f85f305d620e202ac0d71e9e22dc02a88ad04821f0202ac34d069e02ac06b88bb015e38e47a788b718c61ad445780ad10720d2c243892103b2213c02a8141103502be06b801b1e9e22dc63186b5115e02b41d5839f0c1611d426740ad81ae02ac45d8095115622dc3a7878e812b0d241a6846707fd006e06b801b012a02b445788b5015e0a7c72d88a8815f22d440d80af084e22aa057c145115102b604a80d70036089c05588bb0e9e22b44bf88ab083a206a04ac01b07560e7c057822702ca05b423a8095015a02ac40940ad86520ad40b28021044e05ac0b68159053200743a780c504ea068416887f91e9e00841d580eb015a213441a888901be0aa2056c021075603ac084817f08a6207c056885282ff33cc06f87f0821320c440a80ad85ea09f40568ddd052102560b28021002e0e7c0b680950756056407584a119da0702057c01b01560eac1a683a5069602bc138830506060bfc12b832911f2229c42e849d0bfe105c44a88ed057e11f2057c0af00360a6419d810900360b4405780ab075a008c0f882031d0622cc46841519a823e445fe4109815e006c14c833b07560e7c16882df08e61d64114810902a200841d580ef11e622840bf884482a3005c00e815102aa2da42b0807484530a644bd8a7f0c3e17ec42288fd0596353c26f8d5082ff236c72b885882130d241a5838b119502be1d68239089e02ac124890d0662006c1d58349002e00741d280210696372c7228f75025a37f407582470486057403a88cb0a9a0e3200dcc63015e1ad405580d7003622ec45781091c8a121c456842312fe206a084cc63015e1ad406b801b115e04240ab87fa8213035c00d8c63015e1ad4457813f00aa058c3fd405581ae213c44b862b069220e424a865b01be1d5c38b81090892114c1fc88aa8037318c05786b50156008c00b801d0042015442a869f00362dc202acc630d6a0704079813f075600840ac816d02d603ac3f888130fda015405a87f880ab02b4182880d0c560b0417a865b02fe1d5423c80551fee2d742d4880b034e1fd20e0c1c102ca05b43f741c18046005c00e8021108205845b840b585a2372a057c0ab01ae22dc4888305015e0b6406b88b718c60b3c114869e815f035c45b88910be602bc19881c1108e246416482cf108e2244055891101ae22dc09f8c630d3e05640b5887510b620ac6e58ced04fa228c224891a815f224406b88b7015e0b2414a40af81ae22dc4488229015e02d4148882a852b211c0e0c161101d02d647a80d7116e02ac488830507560e7c010829702a2057419d885b01d6211c239845105a2395445140af81ae22dc0558911060a1cec3a880af10560a5c0a8815d0676216c4238bcb05a2228a057c0d7116e08a447a83ab073e0d24407816108e6109c4c440ab81ae318c34280ab10aa24ec05a86a9116e0704057822982da203a057cc630d520b3c05782d1067d02be63186a9112218a41d683ab0046008445182f7059e0cfc16f884701de02bc43782950d1a07c2057c493057e17cc13d822910fe068c05783410606216c175c4910cb502be13482971056328c39d87dd015e1d12114c27b057e0c042d2868d120a0a5c0d2882b19461cec3a887450cb602be057885b11d2122409b41c18156035c63180b50d5222dc342893b10aa0eb4011828d03821a3411481f0859f09444074229851a0bfc167833c83830a3463186a9027e05640b5816510b620ac42380ad0382228c17f82cf04920cea0e0c629069a0d2c160817f08f2120420788e8816b318c055868510aa035c45c890f038208a446f80b501d310a441640b587560e940b580e9016a1332114c0ab01ae22e46318685127608a4128881084531a1463180ab01ae22e40e0860b04ae215414682290681095e1d683ab05fe1c4a120c349069a1f0a114c16d102107060558c630d0a24ec0e082290abe1c72114cc6301561a1411441c18156318c34281c10453163c38e41c190e202ac48788930bda09fc06b88b918c6))))) (q (q (q (ReplayFast.packedGroup 6 0x233c08482c50fca221c7258bb70312218c14083268297232c06f80950296069c0d6c6c9130e035a0d3c095033623020a5c8a9118223440a5819b919a1884460834b084a22f475d865482971acc63186d3119e051c15a82c50576221c44c8bb710c608c40f58876828f1acc63186d3119e04243f28e4b0fc61ea4314844d117a066c5b0813f028e052c4288ec51039066e140828310c620742ae8b5e8213307c084847908f6214411488be8313052c53c881c82a70adc6978fb70271037e04a805501be03c40a983050d8e084c14a873882a7037c04a88c111a2232c36d8c630d5e30d446640df919e006c06f86cf119503c6123805481bf233c00d8095118208e432c86e111950256465809510c60a6c0cd88cd01be1a9c37286d90d9a22a446788d10c5206242aa8153034e03c443b40df812a218c0cd88cd18c6006c46780df11521ac446887390c0609320cdc6df1931054e00d86a70bce0d3c1a4834d0fc61ea40a988bd0c0e0fdc70a84490b061942078c2f10c52006c3538055069a0d2c60f80f10d1506261788629050a006c353860f00aa0d341a588c30e360a443e2879f1cf2386c60f868b10ee03c623c859d081e03c445f848110a1037e36c834f069606b402a824f02da0cfc26787350cf2172a04ac05501be233404a822f0312066c46786d918c6099c454816d05c20cfa133c6b1046223445b188768337037c46688c3069a0d2c00d86a70dca1b346ab88a911a21f14118879f1cf221dc60f85a508f223142078ff90a39062613388cf0036179c35386e50d9a22a446882310c520bc443b85a50b2623140cd8539110e34ec16281891f921f1479f8e790ada1a2a04ac0df119a0a240118017003a008404a8267119e006c37286cd1152234413e89f7049a0d241a68607128109f6178862900361a9c2f3834f06920b1c19187650ec61f243d48615054e194c29988bd0b063852133c0550db218041338c630e72234435888a904a205b40508211067d025606f88cd118609f404a8249119d02561448023002e0074010801b0d4e1b943668d57115223443e7865705e2392c4438323012a0b1c4fb427d81be2334126c8bd02a7106c214852e81bf0d341a586df02a6006c4678dc31bce207413684131319015640680df00aa09f44004055849a015213ec80d06920d2c1c48017003a0e2c5838b7904f906ae42382c31121068630285e280eb08e44be81aa80ab203403a8c6300aa1b4c0d0427d901e200c20d880484cf0d3c1a485910a1d01d603a827d0ff6099c403429f92f222d213ec0550bf209f4403429782ca146c5bc84250fd50a5630185f902c901e61a7834d0cc201e42f142918bd214d430a427d80ea1fec02a86b30e72204a133c6bb101d068e676883c80eb015403a86db101901e61d580210c66197c0778c0880eb015403a86030e72204c03c81a3100d093602a824986920d343ed41a380aa0d241a687db00eb01d440141818c061ce203ac023002e0074010807503022dc402a862d069e0d342f185f90bb9060602a80751c26201440680df0836203a03ac813101a01d403c880701be203c02a84290fda09241708ed881bf25bc400407998c60154357880f101a20cc06f407580aa008c00b801d00421b7436b818080ab204402a81a3002e00742d0807500f2015c4068b7904fa093436f86e104ce156c3118ac10bca0a54150886711de222c45781a50a6e061414842958346005c00e85a100ea01e4406824d0ab62d7c4014291858a4202126c24d101d09f640681a3002e00742d0807910160d241a585490711093612681a30b42008c0108017003a2dc403a8b79083e2012126c1a3002e00742d0805500f220341a4834b0dca3e1c1c485330a9209f43fd80550d4e20442f38d3b0f9a1cac14481a3002e00742d0807500ae2034404880b049a195c7e387ef0fee060c171825c849b0b1c35385e70c2a1f1c3d48349069a1b3440982a71006249c3e187f68337066c126427d83461fca0b5c16b1bc109d66e381f0832306444384193832615fa133c5fb002e007403c80750aae2b0212bc3ad002e00741d2802106963d6c26b85ac849b0d3c1a486088327064c2e8410b8216239a121c8ff104a108c47241a3834620320b2c51b02ca10a421388f482cb208c0b2882a8357090c41081ab103d090e12181ab08422352121c8e3084e234a11fc6e10d9e06c611c823f0362238c21588e8847f208c415841f104108e61d5834d074a0d2c207841301821272114c34d0696030420b41b18846108447a41ab883a106441141a38346165a0d3c59f05f506860118017003a00840d041a38abe20020d0c5dd16e1035e06b801b117102ae00d80ab1225064e16282bb1105064642f82c510c105fe182825682cb1094255415982322f120a2c04f1b4505061e48438826f1b940c941098d5611fa07ec2e701f903e627f851e81e308fc0d540df8bf2102a029c3cf00a5006e320801a818b0f3c70140b5874615d2058c3a31eed02be25f849880cf00bc57540559022006e02a8c63015e019c42a869f00360eac1cf802104922ce40d8833f113a11cc2d782d101de03e2033c055003604240338297099a092473e81910606127a033c10900aa006c0558067016220bc05a833f02462ce416880f11096037c45340b180ce048c058810900aa006c062833f1672) (q (ReplayFast.packedGroup 6 0x25423080548193008400e8055048e1b2c00d88df05320c1402a80c9042603a206fc0df121d03a6416842711ed0086010801d012a08e405586e50dc6209a06fc0e911bd008604a8055045a00741d5839f08da00840b240d984da3bca010c01d01560d241a588430042036430b838881b300740788299075a0eac0bf833905a21c4a010c0ab00aa0eac0108097066605840aa80eb19da068c0e08427102902de1a6834b052e146c0b288f50832067447440758aae0252034c01708bd007602a809501b20074076806918c61e344ba855b034101a604a80d9003a01d4076814700aa210c0b9865f00d101d604a807500aa037c04880b681bf025400e805500e21b4c06f40ed80ea01540b080f101b901d600e8349069a01d4491909081bf03640d84075812a01541a4834b0452007406c8074816f01541a4834b071a171c04f4079884620fa034c07100e9007604a83ab06920074010834b00d2181412482e501da02dc1308265021218cc32f80ef00f20e2c06980db034501e603482e50c0a09940fe83ab004202dc03480950daa0b9430282490472042431980ef01da197c03c80df034503b603482e51cba318c03480950daa0b9412486050472128406c8055075a0eac1a683a500420d2c136828d02120604387863301fa0684125859501de052c2a485cb04ca16dc0fe841301da3bf40998319092e22da099ce9117ed03b611e8bf501f633aa06fc8150852211a067c0550abe1cca034c069016f11a402a816312fa133c36c80db11b501a604a823906920d2c06f8069016e18cc7b9883d106a20e440a85f704f609e424287410dee210c02b80cf083a20c47b5883e816f03b404a80690c66189c06f80d9016e31441258054816f0d247b980b681db0d2404a8f7300d218cc31380df01b202dc1a480951ee601a4319862701be036402a86d912de318c0c0814901da055c099831f189905260a488b7110a225c40d85eb057a196c67a8484829309f46de81490d6210a441741499122228c2fb82ea81db216c42786b110b902de02a8023002e2434450888f116a099c41488db0bee09e412c8149064a1cec353870f0ea239c42c785570cb606b40cf885902ae33fa034c09506920d2c1c580df01b205cc0768c630e1e16540b980ed00d2036406f8c630302025402a870f06920d2c1f78f87016e092c0a9809712e605420c0c8e111ba1ac4455415380aa080405040b78046025402a8073002e067c06c8c630e1e190405b824b04e902de04a805500e2318c11780b7189a0c7c455813392da22da076c1730302037c06c834f069a1a9c36c80ed04ae37ec32e86610a66180c33580db02a503b60c08095069e0d241a6834b034e09cc1378dfb0cc219ac1c586d901da036401081f10266062426441f180aa025c40c41a7869e0d2c2988173034e18046fd41a78db207c404a418181da036404a83ad069e0e941a581730302318c36c81a70b660b5c159826f1bf614c430081f180aa0d241a58389071601cc2b141a7869e0d341838661056506060b980df01b20154387824b01b205cc06f870f0d4e025402a81eb0b2a08ea076c0df01b2025402a83ab004203bc075863302ae05cc0f582d703e2060410280ed034e318c387823b8342172c2a4891e81db008404a8055075603ac0ab80d901be03bc31982d703e205cc051807101da0d2c7b58fdc83e305cc02a824b03ee1c3c63188450206069e3358dfa8303028402a41738bf237ea06fc05502da1b74170817281b3069c06f862d0212025402a83ad07560e7c01180d90abe1b0c2a98b63049606042e581f10476080433f824f08dd08c6442885f046221ca13acd231bea342a11dc0170c5a042402a824b113e0b5c22f41f180aa005c173809108bd036602a82750122036404f904517a9036602a8275034e08ec31680d903e21b043628287012909d611d81f10d821b1404a805506920d2c13a860307160a1e038816484fb09ec41a82b9110509ee16182b7106d06ae0d588b682a7222446e889b02a622aa13ac6c5034e18b41d5839f06920d3434083fd08dd08ee0f8834f069a19820f8c987034e037c316809500aa0eb41a78023069608ec126807303e20b5c4b9867b0c0209d42b141f18c5a042402a83ad069e008c00b834b0cfa19fc30186010ac6117c6e3809103e2424443a8dca8477318c04a8055048e08ec14f4267850e22d211dc05504760eb41a7834900460d341a5838b013a133c3338469049f21d478541a783f2025402a83490696069c039838a849b210c04a423980aa08b61a4834b045301c41c541a78b32069c31681090b2a06b635e88fc834f18b408480df09f61a1432083ad073e0d3c1d2865d0cca3c3c631834b1a1a34447218d0b06320f0c1eb87850f261afa06fc05501be1b0c0d0c5951c99037e316809500aa0d241a5838d00e21ccc4c381811bf6174c06f830d034e06846ac41a781be18b40848dfb0ba6261c1868d1700aa19a4339866518c6069c1168d4f1a5a1d0c0828c01012e34120d3c05501220c240908161053d068681788d711fe10a4412419b91722214164883883130eac1a683a506962b120a5c84b108e1ac441c4147853e1bbc631413b84f604ea064c0550192035a084c34f069a068206fc6010e71025604a88c101be232c0a5819b115206b446886b305e2051c63182b50da6) (ReplayFast.packedGroup 6 0x2e82024c3c303761dbc29e80070a7e08dc11985170bda09fc12c82ed0e761d14024840706d907ae757876e830b137c0c241cd87320732041c083039b12c41f78584838b3a0479c8f2f05e5070e3278fd91e0906be2e18dcc834f085462f419383f62f720a0c141009a11720c8c13503fa2f520c2c3ef06a505fe0fd8d5f1de105063278587032504d608e8bd4824b25244a785c5099904760c281a7035e047462a819118ba313425d838706ee16d462d840516a213342df8b52823b3134092811d189d04966268c4f035e317401983bb026a0494089844118b61dcc3bf876b06aa0fac2318475099a19bc62f4135841e317a092c033026a316c25787731eca1df426d8779028215c42dc82171e9213340bf833f14ea04946254141828231c20e0c5711e8d06ce1dd81b1887605220d7c3bb035b15f409c41a7830a06946308c4d034e31540c884bb122e1dfc74083bb1ec6136c3ae8c5c834f069c0d5cfaf189d069e08e8d1a834b081462f417f82fe349418d8d1c819712ec06541a3956a3b220c2c18517aa317c62c8c4d078641c41008c5283430804653419d9f6e31520cdc2011a5d06667dd8cb8832331340c88b9c8327193c63641919ade313a0c4c2011a1906166268205031206147ae8c00830b06141028bf883132fcc6b78b92830b3164077c0ef189d06064a484cf0b8a253a0bfc3171e19020e0418f8e82e70f4409b40b39ba233fa00ac015016505ae00a8e2e818700540614165802a2af2032c01500c9054e00a837482a300547b4414b802a1eda0a4c0151d9d051e00a8dec827700543184139802a3ed209bc015088904ce00a8df0821700540cc4109802a0ec2012c015004903f66be8d7880fb271c03e40f1802a418a077c033211903b67e68c7a81d7170c76a40e987ea13f41b440df8fb213847fe40dd899a2d1a06cc0331d69035e327832e812b13840dd8094819f10c4252878308b103262e28f48818310ec7d240b79aea37aa056c64f0b161ecc80440ab802a0edc0728ecf087e10f478c8f2107ea0da204ac58d000e0b1411b40798c160a3c131407585ca097a034c66f077239a423b83af1641016679a8f2680ab181c3df402387d6255a010c015035e06cc012401da1263eca00dc43b08e1005e78386f0802b25ec00a8055049a01cc04a40158042005c00d801d002a035c034861706920d3403a4017804601e400e801501ae005c1cf83ad00b200842cd834d06960fbc055840f097e333a055c02111cd01e6011801b003a005406b80690c2e00841a6834b0dda37ec348840f11cd008e0108095047210744144017849a005c02a80710129005e010801d0036005406b80690c2e01541a4834d074a0d2c03c840f082603046fd86911d8e0fdc04a8843002e1bcc04c8bfd07de236a00bc05500b2008400e834d0696006c00a80d700d201e420983ad0756185c6fd840f0d2218fc1d286ed012a15340f5834901823b1c1fb84c30046005c05081cd033e02ac4588311120102ae01084e72036236a03cc0211052007400d801501ae01a430b8349069a239c20e807587fa236a034c021003a005406b80790dd1008600d80210ab60252010c349069602541c48055003a005406b83ab073e0d341a585c7004201a403a840f01560284264809108e902ae04a8239003a005406b805502c61314055881f1056106c41040ab8156259c41e40ab803a037c1a4809506960e2c02a80970156237421188d28157114c0a84075804202da034c021016e11e4010801d002a035c29986cd097e31641f78059003a005406b86a711be22ac46b88dd11c217bc14286150fbe307a010c34907f20d2404a834b00aa0e2c02b8239003a005406b85c70b8a152429980cf00b20d3403486eb098a119c25f80a1081e090c06c860b0402008c00b8059033e008400e801501ae1a9c0f58075032206ac0cd8d57050202b43e6872b038a070c0c282308043005400e802105d201d66978fb71a1901a61a48055003a005406b85c50b8e033c1d5839f069a1b3423983fd0c1625ac02c8119022e01a202cc01b00b2154c04a40598036016403a8079803a005406b80950de2242411c874f0215016600d801d002a035c03a86e88043005400e819280370d241a583890129005601080150036025403c8239047d008600e807900420eac1cf834900b211cc1fc4059873e0eb400e802101ba181c2cd80790192005400d80ab0dce0c1402a8161002e091c16f809100b2117a06ec02101b30d241a683fc8157089c0104015803a0364487890b003a01541d586e1002a02aa06cc01d00f223dc1a6834b01ba23ac0ce80d881bb01e400e841f11ed0366215882c81930eac1cf82db08e61cf203cc0210482007404a8349069601541c4838b00ae01cc064888f003a0084527809506920d2c02a83890716015c03980c901d20364123807881b3242400d86a706920d2c02a83890a660e2c039834d02720ff430381ac80f300740108a4f012a0d2c02a80e9047205b415a82c901b239b403c805501ba211a03cc34907f2119c03c881481d30d241a58239149e0d34487882d084623ac3a7840f20a602aa064c53300aa05b412886e5026e15242a98493067e006c05589071202249415a8871034a04ec4494021803a008418280c901e203a4368816b0e9e006c475890f084620b2074c0c902ca))) (q (ReplayFast.packedGroup 6 0xaec504414ba0be2c5415b8b3c826b180c71e401d83fe007207ecb8116fa1ac45a340f1895e12946b940519dee01446d640e39b5e03f2041cd250c26364203fc19d07b901d64978aaf012227e415e82b905822a945598ad9051a01d2030c4b91a4900761028001010634440418bf3079e01842b88135010600745d6808300c2007403f81e3013e038c2dd850b0e0a28ac64b40e3990a2f34497407f8a161c143bf80e301e2323c03f814b192d038e644820d05aa142c3828c65190e1dfc07d8213192e03c403f8c8e8107007404180e3172505de18c84ad072d020e03080e3003a03c40418bb481c7038c5ea414b834e14042798f191445038e04180e300c200040788d4281c7038c1e281c081c701841e7857101c604d62dc85211e62398c2b883b90212052c0bb81a681c701840f4813501e206f428580e30e0a136c3bf81a703d71cc466d4135879e0ee42b8810901e210fc21e813483d303c47ab8d54838300ac30641359b4a3ecc7b78705034e1dfc3988db481c71c8c0714061989e007409a8ba517aa020c0304191805e3c520b8ce3f17a901865ea8135017600740c880610a6606f40f1809f0c8a24bc2dd84b919a5018605d813502e202ec5ea81350322191464f901700c106460c881c1037a14cc2b885bd199632cc1da8f6719a642743098ad7048a25820e0cea90eda1e0439885bd19963b546694191a08a05c665985e1199904d6258864517a904ce7e18216803b081400e40f580663cea00ec0bb1f86007409982d503d604d40b880f518de07a4382877f0ee603c466a40f581ea3d5c63240f581ea07a41c782130e0a138c3bf8eb3192d05c60188c751ea631fa09ac1eb017604cc7e183cf003a05445ec8be709c600cc0c88bd6826708fc05d408d9a02023205dc00118ad007610281c11f86013c00e824102660ad477080bb02e2090c65b8e3f0269090e1218c89196a020e1e2808282e32f9c5ec8bdf17ca2fb401984e31d5601fa099c1c104820b547e183cf003a05c40998247196e409c6704247848e3d5c8138c96848f32246538c69197a40d48274171848207047e183cf003a2f9c5ec8bdf09c63b6c3b886f503f204cc5ed8bed027b06ec79440bb8cf2046477082d5034e16ec2628333143a1bb4378850d15821a5405d813d02e104ce01f813284873d5c6274241838208fe5ea81eb1f86159c6468f57199908ee0838e8c83d7007462a41c18382000400e8bfb047600040f5823da04e33220f5c4c503d508ee5fd8d811f661c143bf80f1147e367a0f5c5710b7619bc01f81ea838300046458001003a2f846588001038232fa11ccc8b00023d5c661401d803a08e426a8a22847300740008bfb1a2203c40178ee90c1900761da801d0706013c6b88e511b5a14047b842319c5a08b684581e104da104200ec001197e0004645801d17f5089e0008bfa842f0e0c79e851500a6378a109c92b034d06763bf878b0339011e0238b9883e30b145b341eb8772166c4aa846c83cb030c20a413182621a6a0e0ceb91f6506be2518454808f011c0dd8b94835b2f0468e4047979a0952000c0471f26000202ecbaf020e2eca000cb9d035e00040e0805d156e011c0f28c58800306bc0e087d9008e1dfc3be87050eea0224000877703d631641d98c5d18b60dbc0d68c6083d7011c02e81e5820e07ec62941cd820e34720e0c047078607920d7cc551f22011a097d00d066e03043b48fd1025e186c1128ef70a4606ba0d3c3b90b7607020d2c4df07de0dc20cec4a52059066e312812a83330fc41f6872e83233d945f24141820e0e9a02ec05d008d04d66568ee119a9043601c825281df3f345f14047808e2f5206bc5c51f0502de5d68f5d1a31020e017860c80bb3a2c627402389b6008a023c1f718a2081404181fd06d6011c78d8c4d010a04d405b805d192502de0238f1b189a084c627408383fa08c202ec1bb1da21e140f5819a809311cc1f9805c808f07f462c8c4f0092011c1078c5f144e3152024c04701ae011c024808507860dac0c88c4f010641ec0ce8198810702dc023c1a5008e01240778c4d021a084c0fb8082821b011c02480ef189a1f643bf8e81096e1e2c0a0818881df1f643c08e85021a1d7c70b809b01de07c2023c08506d60644024875f173a313c024810d1c2e026c0238c508107080404140df839a3c12024c04903ee3142024c0df009231340d3821303fa313a109c3c307b21df43ba87850dea3abc3bf87210425069e1b5808503fa04d208ec1bf0edd037e0d38c5f00920dac042811d042e3134627822718a5035e6278e9318a9012602481fd1e3608c2024cc5903ee0122041c0df1a3901260fe80d718a2312c042836b03220f0c6268f9d0efe1e2c25b808308ae0fac62a836909b6313c1e18f9d0efa1dd43c286f51d5e1dfc390804881af020c06b8c51045a1f643c28eaf0efe1c847408097040a315408a8c5f189e0254629422d846207c206bc083045a081462f8c4b012e10dc62a906f022a03cc62e8c53070e035a116c22d18a108c65ce8047189d03be0778b9c845b0f0c5ce8fd30f023a14077cdeb189d037e32780de81073164625843701de0f0c1a387d90efe1e2c3b5808284533edc62740ef834e03bc1028d50816f08a41e18ba3193602dc64442298786377c5ce422783760a8c3b7421389c201220f8cc851bd2) (q (ReplayFast.packedGroup 6 0x12a41e283db0efe1e1474087211d5e02940f180e68287013403a81e3179a039e051892e80eb00f4038804d18b60f1408b8075070203a4563837709b60984100826509520f6c3d7877f0f0a3a04757858d177634c407382370372346a073c2c7058a284a03ac03d00e2013462d83c503c6080425483db0efe1e1474087211d5e01d45e680a5835a2ea404a8b9e80eb080408b803b076e2b2c4fc82370466131410d8d3300ea029416381ef03da039c7f8858d1b0e13846dd40a5822e2b1c1bb84db07ea0994116407182b2013401e8c5b040201c41c08ac706ee136c13084a9014a1ebc66840a5958e136c1ee877f0f163a0402387af195d01c610083c5095201c41ed877f0f0a3a043908eaf191a333404a8caa811732342708ccc80e310c40f1820100760edc1e283dd0efe1e143be878b1d023abc02381ad10d621a4565892f0e9a3f540b1816902ae05b42b5856f13f226645298ab305060bbc0a182330ec2086c3a88e79054a1a2c5578adb0c7207b418586a501ce08aa026c1fd0079011e803804d038500f601e8047044d00f601e8c5b078a00040528047189a12bc0384047814a00f4023804f0706028479e813304fa08fc04540a58002315c01e8047009e0e0c05081cf0a2a09f40cb808b9c5a022c728403d98b6011c052803d044d033e8398268814b0294010803d0952033c1c18b5702f72fb42628be2819f3f0c21883c507b61df41c188c9118e3f545f5408b873a0de201ec3c50002033c01e84a900e34254688403d82fe0f1425483db0efe1c14045819f0766000401c8d4b007a05ec2628d2703ca256c5ab8b77042e01c47d489d706ba108c1438b7c833f0f1425483db0efe1c140008d41162207ec69340cf878a02942549095189d02967f280a8808f011c0678b9317e2029478840cf808e316c1e280cf095242545d683c509520f6c3bf8705011607ec5d540c589c237046f9405d8af60312023c047180e316c02383c51e9a2ef2023cc5b00ba0a240008bfb033e078c023809f125d0a261e280cf0952024e84a8bac80bb017462d8001033e024c5fd40cf878a3d32049c001078a3d345d8405d98b6017426284a90511017662d828b094201745fe84a100ba2e4c250805d078a12841ed87851d5e027c0fd8c01037e08dc4978bf70126193c49c82c3019d01761e283db0efe1c140fd805c8517316c146828b17f90a361e283d90efe1c142858bb305171294144c09f12b5011e5e6804680bb142c02e808a804b013c1f283e3028a0092142c39d1ae108b655289f905860b247cf41d9812e09ea010c383009e00e483e839d06f23b0474f802103b20f8c142895683b3076411642878c46387c0d442858bb6142213dc3b71ae2394428a827b047d0a0627084d884fb35c41ce803907060d9c28a907304f7065c09940e381c6256a0bfc38709fe255c0ea803902fe0e1c27f81d50ad2122c0fd829280f70e1c03c908b00f638b4247837d073a150c3ae407b807235c41b3839d1c163b0203cc04f070e15642a78e230eb901ae035807900f50886021804505da0882115c529158d039e1e7822b0b6616c44c1837301ce0092054c383009e00e43f38e9f1b5a0df41bc839d07520d941b184d30a0a382470383e50bc63b2c13982b1015109e60278e2d07ce042c8454275a05e257a136c039009e0e0c79e868f1b5909a6716895684cf025c131c3851bad09861c08521079e38ac0da425f805a3cea0cfc38106b505f62648ebd16ad056605184c91d7a256a072c75d1f8608fc6b840ab870a253a024cef5163900fe08b84c501d20ecc07280ab007e0124791403d8ce238a401e83b30666056430c84c5087e10f478c86f11c4205f43118e1f033d054e53b815284b30f3c01f814884ab0ed4728823f1f2d063e5c7816d031d094e1e38dde849f03fc21b8a8c83c308140f08be503fe078400e8cd9078e323c25c909483c307840ff801d095a0f14127868704a6095484a8bdf006642541dc83db0f0a1e4c2bb820317ba0c6435f86410b4e166a12ac1f917ea07e41e284ad1d22326a129c1ff17e60f1425683db0efe1c143dd8c88849f0f142568253192907860ff801d049e095466c83c703c22f9466584b5212907861e38c1d1b0a00c40f082031a55095625683c5049e095484a82579f762f8a12ac1ff049e0f145ec8c8d006207841018c8684a742545f5424f83fe007412789bf07b61dfc382825318663ecc6c14253803a26fc0fc824f03fe32ec1ed87850f261dfc38286871912080c7d98c3118522cd4611423b83fe2fca0f0c4b5047506f61da801d037a2e3c04f86a3193a1a7413782690b36177c31b8e0703c23d441e98383211607641be425194722cbc15e8b0c81fb03f412886bb0d662e32128c0fd169a1abc5a4424f896a12b46d041f1968607c4584424d8bbe399a106c6a7041904361c3810c8497110c1e5424987863ba2123c3b30515049e2f98126848700cc39242418d4e365211fc35d184d02d61c180b481e303c4695421781f633c20e6cc25039a362a0b0c16102da11ca071c20d01c5084e02780531baa01ea106c4bd1afa12b46bb41e986b212bc6c7418f92c2259435489628187013c01b807b1b5a063c06181d2838325843588964837b258c4b086b71285052e0a58b19160a0afc5a5405180a601420d3c3e7004906762358a07142e) (ReplayFast.packedGroup 6 0x1a9c0728001197e04f4095410f9586043a0aec6a7098e063c1e6848706f104f61c1804f01521f9c15583cd172d04ae1c1864b0c92367425c8613022b2d5c5b28169021f01e4845410b8706013c08a8d7112ae0e74282810b06f219ec74f83e70c66043a08ac6030a2219ea05fc0bf03f6008a072c387012902fe02586a70cfe258c02586a70cfe01cc05f80d387062d9a05fc0010d4e19fc25c8b7f02da2d2c18c8d26815b2b0c7a784011c0a02fa04ac1d509fe39fc2b48f4f12ba122a035c0ad0f660e6453e83d48047012c039802303b23c6c25c8097022a3bf4353867f076e00e41ea877f038a00040ae402380e6012c06980230256013c1c18039076635c403583f31ca2136c26a907d1f8603944ac84b907b61ebc3bf8e811e421634320864b02c230bc08c80948047034c025807302562f8c1c18023145504ae069822680473a0401182f281a7012c62780b5a06a3eca055c3c517c9025615682e880f300e403c402380463ce2039c0730156348a039c04b00e60254055804b00e602d41088d2f06323c6c3538097042219fc69789631286034c32682671b62372409540d38d4e19fc69780011b56258a05ac0ab009601cc78d8c93199e00cc1f78fcd06aa0f0c1e38771198a338c37a8fc319ba018c09e40ab80e6012c0558f1b0d4e025c108867f12c606b405a864b009e099c6ce80d3033502ae039804b0156025678d809704021a9c120809481573c6c04b8275015608040d6c0010d4e19fc05a815d92c6192c6cc414b8786272a093c3c5095a4252079cc89197612e41e3909480e701cc62a40bd996e3e54644407397aa409c025407182da2d2a034ca4902c62dfa025c073009607640d68073040a01cc02581d91e3601a477e8c5903fa07c4261809720de03cc08a8f1b18be12c4629864f015a2dfc1cc8e2700e1012e039804b040a3c6c04b82011aa619fc6ad80b5a112258a025c073040a01a42618073012e00d405a8c55017a013c1e683851522012c1bd40bd80e63c6c1fc806900e6130c78d822b001102d60398f1b00d2130c62a83f90456333c66684df01b62dd40fe83428097074c025407380d2049c03980bd076a000466483cd1ca23e0405a8f50817b301c00e81ad079a054465e8ce71c32334a039c127003a08b40f7817f024e007411681ef00d2049c1168001076a00e47ae84c303ca01cc2588c3d1dc210ec2d5866f1eb215cc61580bd0296166c196833502ba05841ae8e8880e73d7461f895b16ae01cc56581ff037630620f2c127003a00041198fb10efe1c147d981e4846700046a4422d97aa01a4093801d18aa00c43e89019197600c43e88f3b19a1049e6318069045a02ec11983cd024e3162119c38309860dfa118cefd0c19077629281dd1baa422a116cc5f17aa31543eb80310176183462e8fc31ebd08ae06d84b116dd085e3eb8cc2834f0de453b81a683e3025c08a84c31e3600d41c383770a223894025827104de0cb482d41d38d2e0cb42a786ee82971bb43788dcb0c46052a096c26f1c0d049e1d982471ae101e603c8fbc817b10ec09686831d3602f480e4069833e08140cf801d00d2049c0f88255039e074c60341f1824e089a0f7c25503a6073a093c069033e085c2c183b500723d7400e81ef070635c4281804f04aa01ac0e9817519b611241e284a9212a2d5c5848b6502da119413f81f1024e2d9a0f7c001003a1ee46a1800103dd085e0cf80690002085c0e78d42842f00041e281cf03df12a484a81e583fe34420e9c4d5076a3d74262866f1eb205840ad87e12115073e1da80391eba0e0c6b88e510a0200941fd41c384e608c2034c06917a906b60008d4a80d306b40cf801d00d226fc0ff8d0f0c1901a60cf801d006238fc276806915d636e2034c4c500d106b60cf801d035a34e40188cd9078e3f346a641ad9c7e315203fc3dd0efe3a0403f83eb1e3a0da20cfc03d18a1033e79e804f070600e47e180e5073a033c1bc417f800234820becbcd1575055e0e98212807b00f462a8c5f02ae07f411441719f6e34420accfb71a2d055e0b88c5a828707546b04087806e07546b08fff0fce117c74f84db091e4124043411d87de00cc27181bb04861c341648fce81d3018c56740e7996202967e18cba812b19fc4b14075800234d2026c0011a8d00fe1d98d7107e60e0c793860709aa3bb201ecc5f017600fc01e83b718b609ec7288d71012e136c303804d09aa0fcc03a8fc3095202543d78201078a0f6c3c3871f0f0a3abc6578f0301ee086c67d8f2102263cac12640958f5e342203ac1fd0041013601e803f04f6025c1c1817c807f00f462d804d00ea025401f80011762313400081fd1dba077a01fc3c509520f6c3bf8e81000207f41008ca9014a03a410082650002045c51c8b0d04a20b247f88b7f1a9200fc74e40959f0a039c626877300021dfc3c28e810e423abc08e8bcf04022f2404a81fd1785047608e8bcd03bd04763b987851d5e00041088d45023a349a073c4db076e0f1408b8f13000212a41ed87af0efe3a042c6864101ce2f4c5e884c51d85039e00081fd179a2b2c052c4c5199101d662d803d009a12a400483c507b61dfc740878b008e00041008ca88013000465f4003800600241cd40719df20da2026c03d18b601c403a804d07020ddc0518e1708ce3d52026c075009a00f462d81430402)))) (q (q (ReplayFast.packedGroup 6 0x2d45ea805d0002007403c8cc30106331203cc087016a2f5402e8009000202243bf87051f6601e2044c0010b821cc451f8cc9025e330202ec01d18be017407080d301123e5477f408980ba022402e8fb30e0a1dfc51f8cd481c3007466781f3199a037e7ca8d1281a70ecc55f406f878e36da009c38107660f34123813706c601bc009824b1e4102fe7518be8816b2f54056cafb18c102a625484bb1af5029e2548bfe810f021c628409784363f7a043c087173902565cd8fb3178d023e1018c5e811307cc68b405d80ba17041e88381036a148420684090af616b4731869903963c842b2408783ee021c5ea405d8b820e040eb805c810f12c41ef877f0e0a142a041cf9500f307cc645407783ea2f7203ac381158e13bc1bb83b7036a09840b98054801f3ec4380800e80e331e48388ca680a315b4040403f809a132c07140238d4e00862df819e803716342c584db07323b5c1b34017802e00fc05d40178046006c00b82030b91005e00d81fb0096006c011804d003a02ec1e78ec10a4e168c1c1804f1b5a0ccc01c80211e66130c20483a1215619840988051002e0a74109406b800230f201fc04b1eba3f0c035401b817600fc02580bb0036073c035c04b070600e401185c90b9601a484580d100b615040ee8e5106ce0e741d0848f16b238b202dc383009e3b041be80770509006e02580bb004600747e1804d0036076410c403f80960e0c01187e9007e016c2c985c880b70ecc6b883f307061fa402780690a82422c1be80d100b500fe01f804a80d3152c2aa8ec1073a394200dc0a90706013c6d683cf081a006c5ac807480cb193c258806a8097314462a804b00ca01e2033c3c509d90196032804b00e207ec011803700ce07fc2e584c503aa00c478d80890e0a1dfc041826302860e14034408380023ec4663406982b63ffc0d4854100d2021a038c065009607ec01880711f8608c2038c01d0002008c02680710fce029c01880890c1a1c0c1c983c51ba6020c6978cd70f961da4638812301f60382041c7d718b901d601b815680cf07fc2e4406580963c6c03a8bdf00ca01d46448067197501d6025807500f33c6c5ea4075804601d404185c5009601e4751803100ca407c0188aeb19b2049c673408380ca00c48108fb30e0e1db47a1902280f301d403c80230b8a000411e4079800208e203ac0650062407c0188fb715d6338a032c065000201d47e18cb080eb012c78d806517be007403280bd1a7901960258f1b00ca3f0c00e80751e2e2fa203acfed0fae0562032c001003a023a025c079040a315403c8075009e025c01a802300960e141318a91160e06dc2a583f914860df41ce83cd1d3e3d84032815f02f2020c6678c911919012e03c820103fa31640258cdd1a5e324c01984b11f9a0e4c08e404b812a40140258d170f621db40c24095990e00cc79f83951f9901d603a8079040a002403c809504223bf400083d90efe1e2c740876b1a8e037c69340958002023e0b88d4680f3315403c8c5881070fbc1df40798ace2f52038c217198901a61e68a42809b173c00e85cc809740bc80340238176008c03c8ea300961a9c02680bb00463d7403c80711f2e0fcc26a8503003a09540ec80690cc639ba03cc04d0176073c0114069876a1a9c0b081bc809b02ec011804b03c20f340a88023040a012c011801d03fe01341e3806917be01ce12b8bd880d3409c079404d99762fac2b38cd08047008c691804b00e601340ec802307061a9c034809500e2421c66e40718706043a034c4b900e23f0c6018069192501c61c18071184231240dd908700f22aea038c0b5192501a684a8061878e338a026c04d0047008c0fe802300e6012c03083b300d201c426a8e511ae213d41f980ad011e0464333847302d2020a047c0ad1a3a192c04740ad876635c47288383009e3cf428a823f038e36b4716900d1ba9023e1d98d7107e6394427a80390d4e2adc0ba80d308ca04d407e81670107065c845407182fe01a60398061076601a4041807080d301a4320807300c200e402586a700462adc0ba8e29076601c41c184d51ca235c40b084f507e62e3c77685e30c6a3f041e686a303ce09bc296837c80e3012c034864b004607ec0008ca880d301cc03083b300d201c4041c4d51ca235c4166823e80e301a4025807300c200e43538023156e05d471481fb12c61a9c33e862f0c6618b4765821b03822e12034c02303f6012c039806100721a9c0118ab702ea38a41d98069070613547288d7109ea0fcc069867d08ca18cc31680fd0ea60554776813b022214b41e6827906f901a6025807300c200e43538023156e05d47148efd00d219f431984b9156e00e4353817500d200041ed877f1d020ecc353858d09b6023c2328d27063201c2034c0011716020c18c84b900d1020e3098d9a80e32d1c16e8e7304a101a60388b7e80c3008c039803900961a9c05f80e500c202b4034864901062582034c04b0d4e01cc011806112c619fc034810b0a2901a602586a700e600e401180e500c202b405f800112c2184c6c64061817e012c353806100e6008c072800100d219240418d8b07060452034c001017e012c3538061004607ec039804b0d4e19fc5bf806902d207340278383211601e40ae40bf804601cc02586a701ca02fc324864b025600241c1813d0d4e2d046ce412b8c92) (q (ReplayFast.packedGroup 6 0x64a008c0430176003403681b508121e540208011004600241c0806f011e1e0474280459d922f62021c00d017601b41c0806f0026008c004822f013e003c2c1894f0b962f8c5ec84b1037225240ef84c317ad00360fe8043001a10ec05d83cd077604242b5857d008a045c74a86410046003c2c58ea5206632ea022c0230012020c0dc8c88808702ec009800d817600345a2806c801b02ec049852100ea025c2be8087004600240dc802b001e32cc65e84b120fe19240d183970efe00340218045062a0c74740872105e6062c3a3858b09ba15bc0cc40838046020a049c093004600240078095012e0f1c01581b9196612c483f90571f720e5c0d1877f0efa139426e821d043e0034021800b0e42061c21a84331f45025e0118c88812b008c65d4093817600ec1db838106ca080426d800f0126415c6684093808e415c0074047801e12c483f877f0f163a040238cae811341c408287b280df0224037402180460024117800f0b0612e40108eac8113008c03680890702142c382877f015a1e541308011000a0d8a044c02300da2bec1c0850b0e0a1dfc0448795036a0044204808f800a05cc7908364811341fc0098cd08107077c63c406f9dfa3d32007c0bb00de003c5dc406f840a07fc007806f003a3a8c0338b9f174e06445c8406f840a07fc0078ba5003a12c41ef877f0e0a02541e380931725003e62f8205001e317a030c22f179a078c497400f803a01840118009045e01bc04f81ff17d62f645f38bcd03c624bc2e686a703be2f5c0078be302f63a8c053892c801f2f5c497907f0962003c3bf892d019a1e2c26186e50db21b7c3668be5125224cc49889350c2210a40d7876680df00740378ea300ce3d32037c01d0a161c143bf8f4d07be12c40414061811e0182036c02318a901860118009045e018400e857d1a5e34f402e8381013e2fa46678b110e0a01b47928cd680db00746678d2f0a42021c4a98ce480c301b4037806d00c2008c004857700ce3d345ef8be517ba416427c8bd9019206e40bb8bec80db018401180131d46026a030c06100da01be0378f4d17d101b6030808917aa01b41b083eb004e2bac6578cd102823362044c02317f200a44df860c80c302240308089012e2fa204dcda915f630da04bc0291d1e2bac2588db281133d7c2bb83cd004602242238f5118a902260118009045e02242e280970702047c676809f1239025e1ec877f0e0a142c61c8c29186230341278c3a8113008c04483d90efe1c142858bde811315dc1e6905106c24184221863c810f0f4405e406b8962018e0d283de8047008c5ce402d896e12bc665402380c608bc04d802d010e31840448097004601aa04bc063045e025c0518089099a03540658c4c81130d44031822f012e028c06080d7016a0004043808901ca0e4405f84bf129212ec63f8581037e1eac020851281cb035c21d80870002022404b80c118c2038c07284bb0dfe2f52072c02d17ae183421d8bd70f5a1bfc8138bbf0c82128464183eb2029038625d86fe812f018c060809b0002021c07080e5012e07f40b8409781360384016806b010e018c04d822f01823edc0708c61079e0394011852118b60f141ec877f0f0a3a0475787930952313c631821118a6192c18c858b046a1afc2b5809681cb31845ea822f005a142c30687d70e0a0f1466a877f004607aa070c0d70002021c0448c610366038462b40e387760522070c0c101c237e462e40e197aa021c06080d718c2130421d802d0c1a053c5df864107d611b47a0902881af097c62c40c18136317a043c0c103fa026c04340c18182404c5c940c181c22f5204dcb9d040a026c101820500c603040718bdd04763ec43c28eaf005a0f1c7e583eb0cea136c0dc8e970ede08dc5f38bd70632035c5f6409b8136038e06980e1805a2baa060c0c101a7007463040c1805a406205fc04d1fcd02d605a8c4c80c7018c62840bd8d2616fc2d640b587161bf2057c0011d46315a031c1f700c502261e883cd198d01e61dd81171d2a3efc1e8816b00f202ba031c00900c62f54821801d00ce3e22031c009208a022403180bf044d026e00e8c04811300243798bd480c702d400e8c5f016a002401680c100c6316c7fa8c5c80d7316c1e2808880c7002403580b518b2030405e80c1013607cc00e835100c60d0c81f40c19b4e02ea05ec1f3001200b41a8801d00c60d5c3b687811d6e3a9c0758c82816b3164004825318c102c662e8e97189d022662e816f18bd021e6278faf18bd020e1e38cd080d70024041801d2086020c00e8009016201ac6018087015600b40b78c471dbe07cc817408780020222035c0ab01060074004802d00d6021c62140b1810600245f180b1003a00b40f980eb13820d5c3b687811d6e2fb2058c001010602266d38be0810f05bc6d38c408107318400490450012094c5fe4079877604e42bc83cf022e3efc2608e95016205ac20480c080bb0ecc3ca838100220d8c775826080130024628401f8b3a14cc1c081b50a4203e427f84f1081225344a584d10a321e843cc84eb0bca17a42fa85e312a224dc34c87b51e9d00265ce81f7001100661bb83b702263e6c00f8f8d1f420fa400c8194801300240008cb1016a2f54004801d1972369c0f980bc80132f5405a808700ba01e46268009076612ec0148e8f078206c41244079810e) (ReplayFast.packedGroup 6 0x3b042938f3307420054008800b065635b412e8dad00262fda00ac129055e391a009c11f19da0f9c0ce81ed0029002e713867f01d6002a008c1f3000e0074001800f1f860082007c0010045001e6308001001e315c0018f5d000e0ecc01c8383009e13546b88e5104aa140c1f984f31cde006400b80a100260044845854506fa070c02d40199ca213cc12a8d711eba02740088245211500461c18039005200446b180b904d614b402d401180220df2007c01f18ae000c00b8007076600e41c1804f09aa35c472883f507e608fc0078ab71c42172405082110026067c353833f0c3a133407e81e70d4604b41be401387660f3409d81a7021218ec00c400f8006001c1d98d711ca208fc00b80210056028400982010152003c0cf86a706be0cfc06e402b8006001c01083b31ae2394411f84db002e1354015803b002601ec007819f0d4e0cfc26680fd1cbe0244239403b8006046c60b8f008057000c00b80a0803f007c62b402383ee2fea00fc003000e0ecc6b88e51004608fc04e801f0056341c00183b3156e394426d80b317ad007e0018007003e00ae0f98020805329dc7c5814480430ecc83e401f800e007c25d8003156e0f1c02b83db0efe1c140108fb3016d008600183b3156e394426d8dd1189d007e00180070046300c25d80030766394426d87ae801b32b48428d16800f02ec00f800d000e317a00fc1cf00050046703826b02c900360018383009e00e400b8de5013a072428a827104de016c7038b6b0bb2255a003c00700ce00342c1801103d20f6c3bf878b1d02007c0508c9f0b06003c0cf800307060ddc1f58021094e364a00fc01f000500862c1800307062b1c00784db2062067a008c02119a207cc0084021804200a40248d088053000c0118bea8043001c008802900a2008410380f08043000c7f280208053000c003802300223f9460a80208023000c00385830022000c1c1804f03b619b400584db1d7a1eba011c38301322b1c11f83768023013c1c18039002241f2010c003009e0e0c01c87af09b63c9c008c39d1d82054c1bc400b809e0e0c77d4007801633440058c810092002c00180071809002e0088021001607cc63d84bb122e1dfc3828fb31a2500860088003000e2ff2008c00b002200840f984b10ada020448b877f0e0a3ecc0fa8d6a804300441e38e1c8023000c0038009122e1dfc7408ff10c9e01dc005c00b000500362c18003045e0034010822f002200342c1800307062b1c00784db033e08343d74011801a08bc2c1800300220086050801f819e172401f86a7033d00460068067045e160c0018383158e136c007819f1e3e3342007c00307060ddc563804f0b9201a42a0866d1c5a0df2006c003045e002e00380a1000600e41c183cd009e3dec1bc4009896212ec60940078706013c1e6837908123b041db8ac706ee134c30381370bc5000e5ce80230012000c014850b0e0e1c14742877f001a06fc6ff8e011dce3ec402f82830441001625d84b118f5000e5ea800503fa000c01180090002003c645800b15a500160038003804631540fe80110076008c0048003179a08bc0f183b7000a003c2c1801f004215f412c813902ea0134592819e8043008c0048003179a08bc0f180a301aa2454626401f8022000c100802300122f341db8005001e160c65681df18fe01e466a817704b23382008c1fd001a008c00481bf0006003c008808b191a002c1ef83d9072a373c3d88e850f12420c02f4011840200341db8005001e0044327807f001e008c004806520fe03fc0058c65028e323a008c0230012003c643800b20fd00360018c5c80171e04742877f0e4206fc01580c4800f00040018d44800b003c2c180030046002411785c9000a07f4001800f00460024117858303c62f341a180e8800b07f400383bb001e160c0018023001208bc2e481e3179a018443588690146045c0028fb11f4e415c3bf8785085e136c7408eaf06d23fc411b86411d2a11cc0cf84c51bb61adc56b4005804600240018bcd045e078c003803b001e160c2e4800b000a067c35381751649001600380030016008c004800f0b0608bc2e4800500c2028c0f18fbf06ba0a0464a400b8006337a003c06d03fa000c007800719a23ec43bf8e8101163d8a003c023001208bc001800f0b06172403080a3179a078c008800f10d221ac258907f1f4e2b2c3bf81631d0227e42258ff0800b08bc0f1817c800701bc003806d0006001402e8226800b01bc003800117f6008c004800500de001c055800300420f6c3c08e8500da0e043ca82611cfe01040224003800e01bc113800700da000c82c838100460024117809f00de003c006800b0ada2f8c3ff87fd07350036003800500de2f92001c06d0702000c0078023001201bc002800717ca08bc04f858317e606e425481df129e25248058bd68017001c0378bea800701bc002800717ca2fac5f1800f0ada001c0378023001210c41ee800317b21df43c081b900163a1a003c06d017600141c08b45158e0ddc26d826100ce003425480230012003c3d783db0efe1e1474087211d5e163468d81b9000e08dc16282011a6100461008046801b019c00783d90efe3a047b18cd8800b02ec006806d00460024000822f0022027c0028183003d0016006802300da02ec00880f920b201bc00780050efe3a046028be31fe6))) (q (ReplayFast.packedGroup 5 0xa43b9877f1d023db46274029801200a400a401b80120084007801d000632842578c850056006c0a5818d194900ae0078009194215b400d84e70b1100a67d78d148043002400a8bd503fa0082011cbd503ee0072010c021004640bc1e280d91a2d008601183c503ee00a4257802080530f14001801702de00cc67f40239f6e323a010c9cb189d00660038cb4801b12dc044400980120064010800d0006008c01b802b006a02ec1e6848f080608a40a180c7096e00a4753403989ce1eba015c03700120064010800d0006005c050822704c603d45ec402380060024009401d8006004e00b8c4c801b00740018017000e00346268013014a0f1c8388007034100860048015003200ac01b8023004212dc753877f0f163a0473582011a5900de00c8c58805700ac001801700d631fa015c003002e31ea010c4b700c500260fb8008803b001c69b40098042003400e801900462ff40048003006e089c1e68fc3091e050c4ac8403018e29ea014c7810ef600961f7842c8043003400e8019004200240148003004a3f0c4ac8fad07ad00960008024805300040018c3d18363f0c7d78c448043003400e8019001200a400390a307de0082014cc411e6e306a00ec00d0002000c00c8023003a07445fd401d800602740008007206e0fe40a689450eda0e143c0801d1fa630f2012c01d1f763062011c00d003240dc600802189be0d4c3b687811d7e0f7a00ec3c317c1006621d801907a2038c5ea401997aa07f400c801d003f3edc68d401d800e34fa00cc1fd0031006e0038d1e803306ac00ac00718a9004e0008011800e32c2007c1f717a900365fc80078006001c05d400b9e3e33242df803c800f002c00b800d000e003c1e78ec10a4e013c1c18dad1f8600e41db8ac706ee015401281731c5a2d54061400f814209b2006c00700060f3c76085271f860e0c0058017003a00e40998059076e0282005c007003a317c0fa800b0022000c00380bb1f860e0c007803903e632b400681070c9e1c2c3848ea51bee006a005c0110176006400781f30016012463b864f18ea13847eb808c8017001c00e80bb00060f3c76085271f8607cc79983a1044615f400c8383009e36b40078085007202740e48f3d0a2a01f4195800b002a004c6294019800e0f3c00183b309aa0522008c011000e02ec0018fc3003a07cc0108d4e8023000c00380bb1f86003c00e81f30042037a007c00f04162f52007c1f7000e00745f48bdd000e00440078003044e0e0c5f1864f0012040c090801d1452289433f80eb0991003e001809d001e14546ec8007003a04341c1845b009e3cf40298dd5007209dc0688225079e) (q (ReplayFast.packedGroup 4 0x319200cc00d001e12ec09f8021000602840008019070a2f8200dc00d001e12ec00a83c700420024001820f03b62f8c0008f9d01de2f843c08027079a35843bd848f018e100c012400f801a00541e38003001e005c5eb8029003d003e0068015078e0024107801b00e50036006802300560074000813f0042000c05084bb001e2f82015c0af0011008601080d3001100a610a8008804300840ff8008804302c400a401f8006005c63a8fbb18f500760fc800880370824004401983020022007c385024a0022006c2050011002e0048007000607e4025400998be002c00480e10029002e0048015189a001c00186f3009500265ea81fd0012003c001801717aa008400e8029003200ac3b9877f1d0200340058fc3003d002e004802117aa003c00e801b0032000c00b8029000200ac3b9877f1d02003401984e7078a32fc0058cc6801b3db4646800d031100ae004802117aa000c0078017003a00a400c802d0002323c01c9046803300641e28003002e001c659820100e100a60038c7918f60d1463e401d8012003c0018bd500420eec00e801b000200a40159047095e1dcc3bf87871d021dac38f803309ce3df42c683eb0c82120c01a8fc318e6080407b8cae806b31ac10080f7195100ce81c8c948057000400380e7000500a6007801d002a) (ReplayFast.packedGroup 3 0x480d3000200240ff800d078e000c09f800700623e6464680052129001e0068003000200240ff83c7000e32cc27b8c888007000400683c70006002c0189045002e03b2000c00d001e004c000800f095e003400481ff078e001c644802f0406329c0808e8c801f00040068e3f00150006006800f000200440068013878e40f2008c009000e32d47518010801f000c00990450017001c0058c78801b0054006800f003204fc26484bb0042000c05d8385000e036c1fc8b4e803300340078015003600641e384bb07ae1dfc3c580bb00120ef406d8c59096615dc0fe825b1c1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23733 : (runProg 6 (evenMask 217) (s23733,get4 s23733 0) p23733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h36 h38 h44 h56 h71 h74 h85 h86 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6101 u7 7) u10 10) u71 71) u74 74)
  have u89 := (R (R (R (R Z6102 u7 7) u10 10) u71 71) u74 74)
  have u59 := (R (R (R (R Z6103 u7 7) u10 10) u71 71) u74 74)
  have u123 := (R (R (R (R Z6104 u7 7) u10 10) u71 71) u74 74)
  have u40 := (R (R (R (R (R Z7045 u7 7) u10 10) u71 71) u74 74) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s23733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4012 u8 8) u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 (R u85 Z1129 85) 86),Z5107,(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z6913 u10 10) u74 74),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4416,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1399 27),Z5285,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,(R (R Z7080 u7 7) u71 71),Z2401,Z2401⟩,Z3209⟩,⟨⟨Z685,Z4688,Z685,Z685⟩,⟨(R u91 Z1584 91),Z5595,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2584,(R (R Z7191 u10 10) u74 74),Z2584,Z2584⟩,Z3359⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4923,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1847,(R Z5849 u56 56),Z1847,Z1847⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7522,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1174 u7 7) u21 21),Z5136,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u44 Z2230 44),Z6956,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4500 u56 56),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1447,Z5340,Z1447,Z1447⟩,⟨Z2435,(R (R Z7113 u7 7) u71 71),Z2435,Z2435⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z723 u74 74),(R Z4761 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1627,Z5674,Z1627,Z1627⟩,⟨Z2626,(R (R Z7229 u10 10) u74 74),Z2626,Z2626⟩,Z3489⟩,⟨⟨Z936,Z4979,Z936,Z936⟩,⟨(R u101 Z1891 101),(R (R Z6736 u7 7) u71 71),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2834,Z7754,Z2834,Z2834⟩,Z3786⟩⟩,⟨⟨⟨Z88,Z4164,Z88,Z88⟩,⟨Z1236,Z5180,Z1236,Z1236⟩,⟨(R u101 Z2311 101),Z7023,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3158⟩,⟨⟨(R u91 Z557 91),(R Z4564 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1510,Z5383,Z1510,Z1510⟩,⟨Z2465,(R (R Z7140 u7 7) u71 71),Z2465,Z2465⟩,Z3291⟩,⟨⟨Z778,(R Z4846 u8 8),Z778,Z778⟩,⟨Z1657,(R Z5709 u36 36),Z1657,Z1657⟩,⟨Z2674,(R (R Z7259 u10 10) u74 74),Z2674,Z2674⟩,Z3569⟩,⟨⟨Z1011,(R Z5014 u36 36),Z1011,Z1011⟩,⟨Z1958,Z6795,Z1958,Z1958⟩,Z2892,Z3841⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4272,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5240,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2362,(R (R (R (R Z7051 u7 7) u10 10) u71 71) u74 74),Z2362,Z2362⟩,Z3188⟩,⟨⟨Z640,Z4620,Z640,Z640⟩,⟨(R u86 Z1541 86),Z5523,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2554,(R (R Z7169 u7 7) u71 71),Z2554,Z2554⟩,Z3308⟩,⟨⟨Z817,(R (R Z4898 u8 8) u56 56),Z817,Z817⟩,⟨Z1759,(R Z5776 u36 36),Z1759,Z1759⟩,⟨Z2693,Z7308,Z2693,Z2693⟩,Z3614⟩,⟨⟨Z1037,Z5049,Z1037,Z1037⟩,⟨(R u57 Z2067 57),(R (R Z6892 u7 7) u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2942 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4028 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z1134 86),Z5116,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2207,Z6917,Z2207,Z2207⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4436,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1403 27),Z5295,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2415,(R (R Z7085 u7 7) u71 71),Z2415,Z2415⟩,Z3220⟩,⟨⟨(R Z694 u10 10),(R Z4712 u56 56),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1591 91),(R (R Z5613 u36 36) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2589,(R (R Z7200 u10 10) u74 74),Z2589,Z2589⟩,Z3376⟩,⟨⟨(R Z905 u22 22),Z4931,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5866,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7640,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4108 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1187 85),(R Z5155 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2239 44),Z6982,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z4516 u36 36),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1472 u21 21) u25 25),Z5354,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R u44 (R u40 Z2440 40) 44),(R (R Z7119 u7 7) u71 71),(R u44 (R u40 Z2440 40) 44),(R u44 (R u40 Z2440 40) 44)⟩,Z3265⟩,⟨⟨Z751,(R Z4788 u8 8),Z751,Z751⟩,⟨Z1635,Z5684,Z1635,Z1635⟩,⟨Z2639,(R (R Z7242 u10 10) u74 74),Z2639,Z2639⟩,Z3509⟩,⟨⟨(R u91 Z964 91),Z4986,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1896 101),(R (R Z6744 u7 7) u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2841,Z7766,Z2841,Z2841⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4184,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1242 86),(R Z5188 u56 56),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2329,Z7031,Z2329,Z2329⟩,Z3172⟩,⟨⟨(R u44 Z574 44),(R (R Z4575 u36 36) u56 56),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1519,Z5398,Z1519,Z1519⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7144 u7 7) u71 71),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3295⟩,⟨⟨Z789,(R (R Z4861 u8 8) u36 36),Z789,Z789⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5747 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2679,(R (R Z7263 u10 10) u74 74),Z2679,Z2679⟩,Z3575⟩,⟨⟨Z1021,Z5023,Z1021,Z1021⟩,⟨(R u37 Z1969 37),Z6830,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2908 u104 104),Z3860⟩⟩,⟨⟨⟨Z179,(R Z4297 u56 56),Z179,Z179⟩,⟨(R u91 Z1379 91),Z5245,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2371,(R (R Z7058 u7 7) u71 71),Z2371,Z2371⟩,Z3195⟩,⟨⟨(R Z665 u69 69),Z4640,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1549,Z5529,Z1549,Z1549⟩,⟨Z2563,(R (R Z7173 u10 10) u74 74),Z2563,Z2563⟩,Z3312⟩,⟨⟨Z821,Z4904,Z821,Z821⟩,⟨Z1763,Z5789,Z1763,Z1763⟩,⟨Z2699,Z7349,Z2699,Z2699⟩,Z3620⟩,⟨⟨(R u86 (R u85 Z1069 85) 86),Z5066,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨Z2112,(R (R Z6898 u7 7) u71 71),Z2112,Z2112⟩,(R u57 Z2948 57),Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4044 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1138 86),Z5122,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6935,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u86 Z287 86),Z4460,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u91 Z1423 91),Z5301,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2424,(R (R Z7091 u7 7) u71 71),Z2424,Z2424⟩,Z3240⟩,⟨⟨Z701,Z4728,Z701,Z701⟩,⟨(R u91 Z1598 91),(R Z5639 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2593,(R (R Z7206 u10 10) u74 74),Z2593,Z2593⟩,Z3433⟩,⟨⟨(R u86 Z914 86),Z4939,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6713 u7 7) u71 71),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2790,Z7674,Z2790,Z2790⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4124,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1206,Z5167,Z1206,Z1206⟩,⟨(R u37 Z2278 37),Z6995,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z531 27),Z4532,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1493 85),Z5360,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 (R u40 Z2446 40) 44),(R (R Z7128 u7 7) u71 71),(R u44 (R u40 Z2446 40) 44),(R u44 (R u40 Z2446 40) 44)⟩,Z3271⟩,⟨⟨Z760,(R Z4796 u8 8),Z760,Z760⟩,⟨Z1646,Z5690,Z1646,Z1646⟩,⟨(R Z2646 u123 123),(R (R Z7246 u10 10) u74 74),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3543⟩,⟨⟨(R u91 Z980 91),Z4993,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6755 u10 10) u74 74),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2855,Z7837,Z2855,Z2855⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4216 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1247,Z5201,Z1247,Z1247⟩,⟨Z2345,(R (R (R (R Z7041 u7 7) u10 10) u71 71) u74 74),Z2345,Z2345⟩,Z3179⟩,⟨⟨Z596,(R Z4588 u36 36),Z596,Z596⟩,⟨(R u86 Z1528 86),Z5406,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u57 Z2490 57),(R (R Z7161 u7 7) u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3300⟩,⟨⟨Z809,(R (R Z4865 u8 8) u36 36),Z809,Z809⟩,⟨Z1712,(R Z5761 u36 36),Z1712,Z1712⟩,⟨Z2684,(R (R Z7280 u10 10) u74 74),Z2684,Z2684⟩,Z3589⟩,⟨⟨Z1028,Z5033,Z1028,Z1028⟩,⟨(R u101 Z1998 101),Z6854,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2915 57),Z3866⟩⟩,⟨⟨⟨Z185,Z4308,Z185,Z185⟩,⟨(R u91 Z1388 91),Z5253,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2378,(R (R Z7065 u7 7) u71 71),Z2378,Z2378⟩,Z3200⟩,⟨⟨(R Z670 u69 69),Z4656,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1560 27),Z5578,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2571,(R (R Z7179 u10 10) u74 74),Z2571,Z2571⟩,Z3316⟩,⟨⟨Z826,Z4909,Z826,Z826⟩,⟨Z1799,Z5799,Z1799,Z1799⟩,⟨(R u101 Z2729 101),Z7431,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3639⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5075,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u44 Z2129 44),(R (R Z6902 u10 10) u74 74),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 Z2952 57),(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1147 86),Z5127,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u44 Z2224 44),Z6950,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3091⟩,⟨⟨Z391,(R Z4476 u36 36),Z391,Z391⟩,⟨(R u91 Z1427 91),Z5327,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2429,(R (R Z7107 u7 7) u71 71),Z2429,Z2429⟩,Z3251⟩,⟨⟨Z713,(R Z4744 u8 8),Z713,Z713⟩,⟨Z1621,(R Z5659 u56 56),Z1621,Z1621⟩,⟨(R Z2615 u59 59),(R (R Z7212 u10 10) u74 74),(R Z2615 u59 59),(R Z2615 u59 59)⟩,Z3460⟩,⟨⟨Z925,(R Z4948 u56 56),Z925,Z925⟩,⟨(R u37 Z1885 37),Z6727,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u86 Z2797 86),Z7699,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1229 86),(R Z5174 u56 56),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u37 Z2291 37),Z6999,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z548 91),Z4548,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1503,(R Z5377 u36 36),Z1503,Z1503⟩,⟨(R u44 (R u40 Z2452 40) 44),(R (R Z7134 u7 7) u71 71),(R u44 (R u40 Z2452 40) 44),(R u44 (R u40 Z2452 40) 44)⟩,Z3280⟩,⟨⟨(R Z774 u71 71),(R (R Z4834 u8 8) u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1653,Z5696,Z1653,Z1653⟩,⟨Z2656,(R (R Z7252 u10 10) u74 74),Z2656,Z2656⟩,Z3551⟩,⟨⟨Z1001,Z4997,Z1001,Z1001⟩,⟨(R u101 Z1939 101),(R (R Z6761 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2886,Z7848,Z2886,Z2886⟩,Z3823⟩⟩,⟨⟨⟨Z155,(R Z4240 u56 56),Z155,Z155⟩,⟨(R (R Z1330 u10 10) u25 25),Z5228,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2353 u38 38),(R (R (R (R Z7047 u7 7) u10 10) u71 71) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3183⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4604,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u86 Z1537 86),(R Z5413 u56 56),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2537,(R (R Z7165 u7 7) u71 71),Z2537,Z2537⟩,Z3304⟩,⟨⟨Z813,(R Z4874 u8 8),Z813,Z813⟩,⟨(R Z1737 u38 38),(R Z5771 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2688,(R (R Z7287 u10 10) u74 74),Z2688,Z2688⟩,Z3596⟩,⟨⟨Z1033,Z5039,Z1033,Z1033⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R Z6887 u7 7) u71 71),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56)⟩,(R u121 Z2932 121),Z3875⟩⟩,⟨⟨⟨Z190,Z4400,Z190,Z190⟩,⟨(R u27 Z1395 27),(R Z5270 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,(R (R Z7072 u7 7) u71 71),Z2382,Z2382⟩,Z3204⟩,⟨⟨Z675,Z4672,Z675,Z675⟩,⟨(R u27 Z1570 27),Z5591,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2579,(R (R Z7185 u10 10) u74 74),Z2579,Z2579⟩,Z3339⟩,⟨⟨Z830,Z4916,Z830,Z830⟩,⟨Z1813,Z5820,Z1813,Z1813⟩,⟨(R u101 Z2738 101),Z7478,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3661⟩,⟨⟨(R u86 (R u85 Z1125 85) 86),(R Z5084 u56 56),(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z6907 u10 10) u74 74),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2973 121),(R Z4004 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4016 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 (R u85 Z1130 85) 86),Z5108,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨Z2170,(R (R Z6914 u10 10) u74 74),Z2170,Z2170⟩,(R u121 Z2978 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4424,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1400 27),Z5290,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2404,(R (R Z7081 u7 7) u71 71),Z2404,Z2404⟩,Z3210⟩,⟨⟨Z686,(R Z4696 u56 56),Z686,Z686⟩,⟨(R u91 Z1585 91),Z5596,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,(R (R Z7196 u10 10) u74 74),Z2586,Z2586⟩,Z3372⟩,⟨⟨Z883,Z4924,Z883,Z883⟩,⟨Z1848,Z5854,Z1848,Z1848⟩,⟨Z2753,Z7526,Z2753,Z2753⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4096,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1178 85),Z5146,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2233 44),Z6972,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4504,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1450,Z5347,Z1450,Z1450⟩,⟨(R u44 Z2436 44),(R (R Z7115 u7 7) u71 71),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3262 u123 123)⟩,⟨⟨Z724,(R Z4765 u8 8),Z724,Z724⟩,⟨Z1628,Z5675,Z1628,Z1628⟩,⟨Z2627,(R (R Z7235 u10 10) u74 74),Z2627,Z2627⟩,Z3491⟩,⟨⟨(R u27 Z941 27),Z4983,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1892 101),(R (R Z6738 u7 7) u71 71),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2837,Z7756,Z2837,Z2837⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4168,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 Z1238 86),Z5181,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u101 Z2313 101),Z7024,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3160⟩,⟨⟨(R u91 Z558 91),(R Z4568 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1512,Z5387,Z1512,Z1512⟩,⟨Z2471,(R (R Z7141 u7 7) u71 71),Z2471,Z2471⟩,Z3292⟩,⟨⟨Z780,(R (R Z4855 u8 8) u56 56),Z780,Z780⟩,⟨Z1658,(R (R Z5713 u36 36) u56 56),Z1658,Z1658⟩,⟨Z2675,(R (R Z7260 u10 10) u74 74),Z2675,Z2675⟩,Z3570⟩,⟨⟨Z1013,(R Z5018 u36 36),Z1013,Z1013⟩,⟨(R u40 (R u37 Z1959 37) 40),Z6797,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,Z2894,Z3854⟩⟩,⟨⟨⟨Z172,(R Z4276 u36 36),Z172,Z172⟩,⟨(R (R Z1357 u74 74) u89 89),Z5241,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2365,(R (R (R (R Z7052 u7 7) u10 10) u71 71) u74 74),Z2365,Z2365⟩,Z3192⟩,⟨⟨Z642,Z4624,Z642,Z642⟩,⟨(R u86 Z1543 86),Z5525,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2557,(R (R Z7170 u7 7) u71 71),Z2557,Z2557⟩,Z3309⟩,⟨⟨Z818,(R (R Z4899 u8 8) u56 56),Z818,Z818⟩,⟨Z1760,(R Z5780 u36 36),Z1760,Z1760⟩,⟨Z2695,Z7334,Z2695,Z2695⟩,Z3615⟩,⟨⟨Z1038,Z5060,Z1038,Z1038⟩,⟨(R u121 Z2093 121),(R (R Z6895 u7 7) u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4032 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1135 86),Z5119,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2209,Z6921,Z2209,Z2209⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4444,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1404 27),Z5296,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2416,(R (R Z7086 u7 7) u71 71),Z2416,Z2416⟩,(R Z3233 u59 59)⟩,⟨⟨(R Z697 u10 10),(R Z4716 u56 56),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u91 Z1592 91),Z5618,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2590,(R (R Z7203 u10 10) u74 74),Z2590,Z2590⟩,Z3378⟩,⟨⟨(R Z906 u22 22),Z4932,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5869 u56 56),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7654,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4112,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1189 85),(R Z5156 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2242 44),Z6983,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z512,Z4520,Z512,Z512⟩,⟨(R u85 Z1481 85),Z5356,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u44 Z2442 44),(R (R Z7122 u7 7) u71 71),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3267⟩,⟨⟨Z753,(R (R Z4789 u8 8) u36 36),Z753,Z753⟩,⟨Z1640,Z5687,Z1640,Z1640⟩,⟨(R Z2641 u123 123),(R (R Z7243 u10 10) u74 74),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3512⟩,⟨⟨(R u91 Z967 91),Z4988,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),(R (R Z6749 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,Z7784,Z2850,Z2850⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4188,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1243 86),Z5190,(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨Z2339,(R (R (R (R Z7037 u7 7) u10 10) u71 71) u74 74),Z2339,Z2339⟩,Z3173⟩,⟨⟨(R u44 Z583 44),(R (R Z4576 u36 36) u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1521 u22 22),(R Z5399 u56 56),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2485 u104 104),(R (R Z7158 u7 7) u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3297⟩,⟨⟨Z796,(R (R Z4862 u8 8) u36 36),Z796,Z796⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5748 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2680,(R (R Z7264 u10 10) u74 74),Z2680,Z2680⟩,Z3577⟩,⟨⟨Z1022,Z5026,Z1022,Z1022⟩,⟨(R u37 Z1970 37),Z6833,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2909 u104 104),Z3861⟩⟩,⟨⟨⟨Z180,(R Z4299 u56 56),Z180,Z180⟩,⟨(R u91 Z1380 91),Z5249,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,(R (R Z7059 u7 7) u71 71),Z2374,Z2374⟩,Z3196⟩,⟨⟨(R Z666 u69 69),Z4644,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1554 27),(R Z5543 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2565,(R (R Z7176 u10 10) u74 74),Z2565,Z2565⟩,Z3313⟩,⟨⟨Z822,Z4905,Z822,Z822⟩,⟨Z1765,Z5790,Z1765,Z1765⟩,⟨Z2700,Z7400,Z2700,Z2700⟩,Z3633⟩,⟨⟨(R u86 (R u85 Z1070 85) 86),Z5067,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨Z2117,(R (R Z6899 u7 7) u71 71),Z2117,Z2117⟩,(R u57 Z2949 57),Z3892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4048 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1139 86),(R Z5123 u56 56),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6940,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u86 Z289 86),Z4464,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u91 Z1424 91),Z5304,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2425,(R (R Z7092 u7 7) u71 71),Z2425,Z2425⟩,Z3245⟩,⟨⟨Z706,Z4732,Z706,Z706⟩,⟨Z1606,Z5644,Z1606,Z1606⟩,⟨Z2594,(R (R Z7209 u10 10) u74 74),Z2594,Z2594⟩,Z3437⟩,⟨⟨(R u86 Z920 86),Z4940,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u37 Z1879 37),(R (R Z6714 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u86 Z2792 86),Z7680,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z5169,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u37 Z2281 37),Z6996,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z541 91),Z4536,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1496 u89 89),(R Z5369 u56 56),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u44 Z2448 44),(R (R Z7131 u7 7) u71 71),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3274⟩,⟨⟨(R Z771 u71 71),(R Z4797 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1648,Z5691,Z1648,Z1648⟩,⟨Z2647,(R (R Z7247 u10 10) u74 74),Z2647,Z2647⟩,Z3546⟩,⟨⟨(R u91 Z982 91),Z4994,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1936 101),(R (R Z6758 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2856,Z7840,Z2856,Z2856⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4220,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1252,(R Z5204 u56 56),Z1252,Z1252⟩,⟨Z2348,(R (R (R (R Z7042 u7 7) u10 10) u71 71) u74 74),Z2348,Z2348⟩,Z3180⟩,⟨⟨Z608,Z4592,Z608,Z608⟩,⟨Z1529,(R Z5408 u56 56),Z1529,Z1529⟩,⟨(R u121 Z2516 121),(R (R Z7162 u7 7) u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3301⟩,⟨⟨Z810,(R (R Z4866 u8 8) u36 36),Z810,Z810⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5764 u36 36) u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2685,(R (R Z7282 u10 10) u74 74),Z2685,Z2685⟩,Z3591⟩,⟨⟨Z1029,Z5034,Z1029,Z1029⟩,⟨(R (R Z2009 u71 71) u104 104),Z6855,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R u57 Z2923 57),Z3868⟩⟩,⟨⟨⟨Z186,Z4372,Z186,Z186⟩,⟨(R u91 Z1390 91),Z5255,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2379,(R (R Z7066 u7 7) u71 71),Z2379,Z2379⟩,Z3201⟩,⟨⟨Z671,(R Z4660 u56 56),Z671,Z671⟩,⟨(R u27 Z1564 27),Z5579,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2573,(R (R Z7182 u10 10) u74 74),Z2573,Z2573⟩,Z3322⟩,⟨⟨Z827,Z4912,Z827,Z827⟩,⟨Z1801,Z5800,Z1801,Z1801⟩,⟨(R u101 Z2732 101),Z7438,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3641⟩,⟨⟨(R u86 (R u85 Z1122 85) 86),Z5081,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨Z2148,(R (R Z6903 u10 10) u74 74),Z2148,Z2148⟩,(R u57 Z2953 57),(R Z3988 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z5131,Z1148,Z1148⟩,⟨(R u44 Z2226 44),Z6953,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3096⟩,⟨⟨Z393,Z4480,Z393,Z393⟩,⟨(R u91 Z1428 91),Z5328,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2430,(R (R Z7108 u7 7) u71 71),Z2430,Z2430⟩,Z3257⟩,⟨⟨Z717,(R (R Z4747 u8 8) u56 56),Z717,Z717⟩,⟨Z1622,(R Z5665 u36 36),Z1622,Z1622⟩,⟨(R Z2616 u59 59),(R (R Z7213 u10 10) u74 74),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3463⟩,⟨⟨(R u86 Z927 86),Z4949,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6729,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2800,Z7701,Z2800,Z2800⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4152 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1230 86),Z5176,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u101 Z2304 101),Z7000,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z550 91),Z4552,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1504,(R (R Z5378 u36 36) u56 56),Z1504,Z1504⟩,⟨(R u44 (R u40 Z2453 40) 44),(R (R Z7135 u7 7) u71 71),(R u44 (R u40 Z2453 40) 44),(R u44 (R u40 Z2453 40) 44)⟩,Z3283⟩,⟨⟨(R Z775 u71 71),(R (R Z4839 u8 8) u36 36),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1654,Z5699,Z1654,Z1654⟩,⟨Z2662,(R (R Z7253 u10 10) u74 74),Z2662,Z2662⟩,Z3563⟩,⟨⟨Z1002,Z4999,Z1002,Z1002⟩,⟨(R u101 Z1940 101),(R (R Z6762 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2887,Z7851,Z2887,Z2887⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4244,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1331 u10 10) u25 25),Z5232,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R Z2354 u38 38),(R (R (R (R Z7048 u7 7) u10 10) u71 71) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3184⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4608 u56 56),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1538,(R Z5414 u56 56),Z1538,Z1538⟩,⟨Z2541,(R (R Z7166 u7 7) u71 71),Z2541,Z2541⟩,Z3305⟩,⟨⟨Z814,(R (R Z4885 u8 8) u56 56),Z814,Z814⟩,⟨Z1749,(R Z5772 u36 36),Z1749,Z1749⟩,⟨Z2690,(R (R Z7291 u10 10) u74 74),Z2690,Z2690⟩,Z3602⟩,⟨⟨Z1034,Z5040,Z1034,Z1034⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R Z6889 u7 7) u71 71),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,(R u121 Z2933 121),Z3876⟩⟩,⟨⟨⟨Z191,Z4404,Z191,Z191⟩,⟨(R u27 Z1396 27),(R (R Z5273 u36 36) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2388,(R (R Z7076 u7 7) u71 71),Z2388,Z2388⟩,Z3205⟩,⟨⟨Z679,Z4676,Z679,Z679⟩,⟨(R u27 Z1571 27),Z5592,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2580,(R (R Z7186 u10 10) u74 74),Z2580,Z2580⟩,Z3341⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4918,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1814,Z5844,Z1814,Z1814⟩,⟨(R u101 Z2740 101),Z7480,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3663⟩,⟨⟨(R u86 (R u85 Z1126 85) 86),Z5085,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6908 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2974 121),(R Z4008 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4020 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z5112,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R u44 Z2175 44),(R (R Z6915 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z247,Z4428,Z247,Z247⟩,⟨(R u27 Z1401 27),Z5292,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2411,(R (R Z7083 u7 7) u71 71),Z2411,Z2411⟩,Z3211⟩,⟨⟨Z687,Z4700,Z687,Z687⟩,⟨(R u91 Z1586 91),(R Z5604 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,(R (R Z7198 u10 10) u74 74),Z2587,Z2587⟩,Z3373⟩,⟨⟨Z898,Z4925,Z898,Z898⟩,⟨Z1854,(R Z5858 u56 56),Z1854,Z1854⟩,⟨Z2758,Z7552,Z2758,Z2758⟩,Z3694⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4100,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1181,(R Z5150 u36 36),Z1181,Z1181⟩,⟨(R u44 Z2235 44),Z6973,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R Z405 u104 104),Z4508,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z5348 u56 56),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u40 Z2437 40),(R (R Z7116 u7 7) u71 71),(R u40 Z2437 40),(R u40 Z2437 40)⟩,(R Z3263 u123 123)⟩,⟨⟨Z728,(R Z4766 u8 8),Z728,Z728⟩,⟨Z1629,Z5677,Z1629,Z1629⟩,⟨Z2630,(R (R Z7237 u10 10) u74 74),Z2630,Z2630⟩,Z3495⟩,⟨⟨(R u27 Z945 27),Z4984,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1894 101),(R (R Z6742 u7 7) u71 71),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2839,Z7759,Z2839,Z2839⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4176 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1239 86),Z5184,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u101 Z2316 101),Z7025,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3167⟩,⟨⟨Z560,(R Z4572 u36 36),Z560,Z560⟩,⟨Z1513,Z5390,Z1513,Z1513⟩,⟨Z2477,(R (R Z7142 u7 7) u71 71),Z2477,Z2477⟩,Z3293⟩,⟨⟨Z783,(R (R Z4859 u8 8) u36 36),Z783,Z783⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5716 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2677,(R (R Z7261 u10 10) u74 74),Z2677,Z2677⟩,Z3572⟩,⟨⟨Z1014,Z5021,Z1014,Z1014⟩,⟨(R u40 (R u37 Z1960 37) 40),Z6803,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,Z2896,Z3858⟩⟩,⟨⟨⟨Z175,Z4280,Z175,Z175⟩,⟨(R (R Z1358 u74 74) u89 89),Z5242,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2367,(R (R Z7054 u7 7) u71 71),Z2367,Z2367⟩,Z3193⟩,⟨⟨Z647,Z4628,Z647,Z647⟩,⟨(R u86 Z1544 86),Z5526,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2559,(R (R Z7171 u7 7) u71 71),Z2559,Z2559⟩,Z3310⟩,⟨⟨Z819,(R (R Z4900 u8 8) u56 56),Z819,Z819⟩,⟨Z1761,(R (R Z5783 u36 36) u56 56),Z1761,Z1761⟩,⟨Z2696,Z7343,Z2696,Z2696⟩,Z3616⟩,⟨⟨Z1040,Z5061,Z1040,Z1040⟩,⟨(R u121 Z2100 121),(R (R Z6896 u7 7) u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2946,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4036 u8 8) u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 Z1136 86),Z5120,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2214,Z6922,Z2214,Z2214⟩,Z2998⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4448,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u91 Z1421 91),(R Z5299 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2418,(R (R Z7089 u7 7) u71 71),Z2418,Z2418⟩,(R Z3234 u59 59)⟩,⟨⟨Z699,(R Z4720 u56 56),Z699,Z699⟩,⟨(R u91 Z1596 91),(R Z5634 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2591,(R (R Z7204 u10 10) u74 74),Z2591,Z2591⟩,Z3380⟩,⟨⟨(R Z909 u22 22),Z4934,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1867 u104 104),(R Z5870 u56 56),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7656,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1199 u71 71),Z5162,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6986,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u27 Z518 27),Z4524,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1482 85),Z5358,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u40 Z2443 40),(R (R Z7124 u7 7) u71 71),(R u40 Z2443 40),(R u40 Z2443 40)⟩,Z3268⟩,⟨⟨Z754,(R Z4792 u8 8),Z754,Z754⟩,⟨Z1642,Z5688,Z1642,Z1642⟩,⟨(R Z2642 u123 123),(R (R Z7244 u10 10) u74 74),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3515⟩,⟨⟨(R u91 Z971 91),Z4989,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1899 101),(R (R Z6750 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2853,Z7789,Z2853,Z2853⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4204,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1245,Z5196,Z1245,Z1245⟩,⟨Z2341,(R (R (R (R Z7038 u7 7) u10 10) u71 71) u74 74),Z2341,Z2341⟩,Z3174⟩,⟨⟨(R u44 Z585 44),(R Z4580 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1526 u22 22),Z5400,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7159 u7 7) u71 71),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3298⟩,⟨⟨(R Z801 u8 8),(R (R Z4863 u8 8) u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5749 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2681,(R (R Z7278 u10 10) u74 74),Z2681,Z2681⟩,Z3578⟩,⟨⟨Z1025,Z5029,Z1025,Z1025⟩,⟨(R u101 Z1995 101),Z6835,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2910 u104 104),Z3862⟩⟩,⟨⟨⟨Z181,(R Z4300 u56 56),Z181,Z181⟩,⟨(R u91 Z1381 91),Z5251,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2376,(R (R Z7062 u7 7) u71 71),Z2376,Z2376⟩,Z3197⟩,⟨⟨(R Z668 u69 69),Z4648,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1558 27),Z5567,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2568,(R (R Z7177 u10 10) u74 74),Z2568,Z2568⟩,Z3314⟩,⟨⟨Z823,Z4907,Z823,Z823⟩,⟨(R Z1787 u36 36),Z5793,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2703 37),Z7428,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3635⟩,⟨⟨(R u86 (R u85 Z1073 85) 86),Z5070,(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨(R u44 Z2118 44),(R (R Z6900 u7 7) u71 71),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u57 Z2950 57),(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1140 86),Z5124,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R (R Z2221 u108 108) u123 123),Z6941,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R Z3074 u59 59)⟩,⟨⟨(R Z295 u69 69),Z4468,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1425 91),Z5305,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,(R (R Z7093 u7 7) u71 71),Z2427,Z2427⟩,Z3246⟩,⟨⟨Z711,(R Z4735 u8 8),Z711,Z711⟩,⟨Z1615,(R Z5648 u56 56),Z1615,Z1615⟩,⟨Z2600,(R (R Z7210 u10 10) u74 74),Z2600,Z2600⟩,Z3441⟩,⟨⟨(R u86 Z921 86),Z4945,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u37 Z1880 37),Z6717,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u86 Z2794 86),Z7691,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4140,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z5170,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u37 Z2284 37),Z6997,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z544 91),(R Z4540 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1500,(R Z5374 u36 36),Z1500,Z1500⟩,⟨(R u40 Z2449 40),(R (R Z7132 u7 7) u71 71),(R u40 Z2449 40),(R u40 Z2449 40)⟩,Z3276⟩,⟨⟨(R Z772 u71 71),(R Z4798 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1651,(R Z5694 u56 56),Z1651,Z1651⟩,⟨Z2649,(R (R Z7248 u10 10) u74 74),Z2649,Z2649⟩,Z3548⟩,⟨⟨Z985,Z4995,Z985,Z985⟩,⟨(R u101 Z1937 101),(R (R Z6759 u10 10) u74 74),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2857,Z7845,Z2857,Z2857⟩,Z3816⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4228,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1307,Z5205,Z1307,Z1307⟩,⟨(R Z2350 u38 38),(R (R (R (R Z7043 u7 7) u10 10) u71 71) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3181⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4596,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u86 Z1534 86),Z5409,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u121 Z2523 121),(R (R Z7163 u7 7) u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3302⟩,⟨⟨Z811,(R Z4869 u8 8),Z811,Z811⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5765 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2686,(R (R Z7283 u10 10) u74 74),Z2686,Z2686⟩,Z3593⟩,⟨⟨Z1031,Z5037,Z1031,Z1031⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R (R (R Z6884 u7 7) u10 10) u71 71) u74 74),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3873⟩⟩,⟨⟨⟨Z188,Z4380,Z188,Z188⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5261,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2380,(R (R Z7068 u7 7) u71 71),Z2380,Z2380⟩,Z3202⟩,⟨⟨Z673,Z4664,Z673,Z673⟩,⟨(R u27 Z1565 27),(R Z5588 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2577,(R (R Z7183 u10 10) u74 74),Z2577,Z2577⟩,Z3326⟩,⟨⟨Z828,Z4913,Z828,Z828⟩,⟨Z1811,(R Z5803 u56 56),Z1811,Z1811⟩,⟨(R u101 Z2734 101),Z7441,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3642⟩,⟨⟨(R u86 (R u85 Z1123 85) 86),Z5082,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨Z2160,(R (R Z6905 u10 10) u74 74),Z2160,Z2160⟩,(R u57 Z2955 57),(R Z3996 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4084 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1155,Z5132,Z1155,Z1155⟩,⟨(R u44 Z2227 44),Z6954,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z396,Z4484,Z396,Z396⟩,⟨(R u91 Z1429 91),Z5333,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2432,(R (R Z7109 u7 7) u71 71),Z2432,Z2432⟩,(R Z3258 u123 123)⟩,⟨⟨Z721,(R (R Z4758 u8 8) u36 36),Z721,Z721⟩,⟨Z1624,(R (R Z5668 u36 36) u56 56),Z1624,Z1624⟩,⟨(R Z2618 u59 59),(R (R Z7227 u10 10) u74 74),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3465⟩,⟨⟨(R u86 Z928 86),Z4967,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u101 Z1889 101),(R (R (R (R Z6731 u7 7) u10 10) u71 71) u74 74),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2806,Z7719,Z2806,Z2806⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1231 86),Z5178,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u101 Z2307 101),Z7003,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z554 91),(R Z4556 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1506,(R Z5379 u36 36),Z1506,Z1506⟩,⟨(R u40 Z2455 40),(R (R Z7136 u7 7) u71 71),(R u40 Z2455 40),(R u40 Z2455 40)⟩,(R Z3286 u56 56)⟩,⟨⟨(R Z776 u71 71),(R Z4840 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1655,(R Z5703 u56 56),Z1655,Z1655⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7254 u10 10) u74 74),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3564⟩,⟨⟨Z1005,Z5000,Z1005,Z1005⟩,⟨(R u101 Z1941 101),(R (R Z6763 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2889,Z3833⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4252,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5235,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2355 u38 38),(R (R (R (R Z7049 u7 7) u10 10) u71 71) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3186⟩,⟨⟨Z618,Z4612,Z618,Z618⟩,⟨Z1539,Z5509,Z1539,Z1539⟩,⟨Z2548,(R (R Z7167 u7 7) u71 71),Z2548,Z2548⟩,Z3306⟩,⟨⟨Z815,(R Z4887 u8 8),Z815,Z815⟩,⟨Z1752,(R Z5774 u36 36),Z1752,Z1752⟩,⟨Z2691,Z7296,Z2691,Z2691⟩,Z3603⟩,⟨⟨Z1035,Z5042,Z1035,Z1035⟩,⟨(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R (R Z6890 u7 7) u71 71),(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56)⟩,(R u121 Z2939 121),Z3879⟩⟩,⟨⟨⟨Z192,(R Z4408 u56 56),Z192,Z192⟩,⟨(R u27 Z1397 27),(R Z5274 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2389,(R (R Z7077 u7 7) u71 71),Z2389,Z2389⟩,Z3206⟩,⟨⟨Z680,(R Z4680 u56 56),Z680,Z680⟩,⟨(R u27 Z1572 27),Z5593,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2581,(R (R Z7187 u10 10) u74 74),Z2581,Z2581⟩,Z3352⟩,⟨⟨(R u65 Z866 65),Z4919,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1815,(R Z5847 u56 56),Z1815,Z1815⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7482,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3689⟩,⟨⟨(R u86 (R u85 Z1127 85) 86),Z5086,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z6911 u10 10) u74 74),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z2975 121),(R (R Z4009 u8 8) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4024 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1132 86),Z5115,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u44 Z2179 44),(R (R Z6916 u10 10) u74 74),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4432 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1402 27),Z5293,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2414,(R (R Z7084 u7 7) u71 71),Z2414,Z2414⟩,Z3219⟩,⟨⟨Z691,Z4704,Z691,Z691⟩,⟨(R u91 Z1590 91),(R Z5609 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2588,(R (R Z7199 u10 10) u74 74),Z2588,Z2588⟩,Z3375⟩,⟨⟨(R Z904 u22 22),Z4930,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1860,(R Z5863 u56 56),Z1860,Z1860⟩,⟨(R (R Z2774 u38 38) u56 56),Z7566,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3696⟩⟩,⟨⟨⟨Z35,Z4104,Z35,Z35⟩,⟨Z1183,(R (R Z5153 u36 36) u56 56),Z1183,Z1183⟩,⟨(R u44 Z2236 44),Z6978,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3105⟩,⟨⟨Z406,Z4512,Z406,Z406⟩,⟨(R Z1470 u25 25),Z5349,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2438,(R (R Z7118 u7 7) u71 71),Z2438,Z2438⟩,Z3264⟩,⟨⟨Z747,(R Z4781 u8 8),Z747,Z747⟩,⟨Z1631,Z5680,Z1631,Z1631⟩,⟨Z2632,(R (R Z7239 u10 10) u74 74),Z2632,Z2632⟩,Z3508⟩,⟨⟨(R u27 Z954 27),Z4985,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1895 101),(R (R Z6743 u7 7) u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2840,Z7761,Z2840,Z2840⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4180,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1241 86),Z5185,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u101 Z2317 101),Z7027,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3170⟩,⟨⟨Z565,(R (R Z4573 u36 36) u56 56),Z565,Z565⟩,⟨Z1516,Z5394,Z1516,Z1516⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7143 u7 7) u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3294⟩,⟨⟨Z787,(R (R Z4860 u8 8) u36 36),Z787,Z787⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5734 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2678,(R (R Z7262 u10 10) u74 74),Z2678,Z2678⟩,Z3574⟩,⟨⟨Z1018,Z5022,Z1018,Z1018⟩,⟨(R u40 (R u37 Z1961 37) 40),Z6804,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,Z2903,Z3859⟩⟩,⟨⟨⟨Z176,Z4288,Z176,Z176⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5244,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2368,(R (R Z7057 u7 7) u71 71),Z2368,Z2368⟩,Z3194⟩,⟨⟨Z663,(R Z4636 u56 56),Z663,Z663⟩,⟨(R u86 Z1546 86),Z5527,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2560,(R (R Z7172 u7 7) u71 71),Z2560,Z2560⟩,Z3311⟩,⟨⟨Z820,(R Z4901 u8 8),Z820,Z820⟩,⟨Z1762,(R (R Z5784 u36 36) u56 56),Z1762,Z1762⟩,⟨Z2698,Z7347,Z2698,Z2698⟩,Z3619⟩,⟨⟨Z1041,Z5065,Z1041,Z1041⟩,⟨(R u121 Z2106 121),(R (R Z6897 u7 7) u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2947 57),Z3890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4040 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 Z1137 86),Z5121,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R (R Z2217 u108 108) u123 123),Z6926,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3052⟩,⟨⟨(R u86 Z285 86),(R Z4456 u56 56),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u91 Z1422 91),Z5300,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2420,(R (R Z7090 u7 7) u71 71),Z2420,Z2420⟩,Z3235⟩,⟨⟨Z700,Z4724,Z700,Z700⟩,⟨(R u91 Z1597 91),Z5636,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,(R (R Z7205 u10 10) u74 74),Z2592,Z2592⟩,Z3432⟩,⟨⟨Z913,Z4935,Z913,Z913⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5871 u56 56),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u86 Z2783 86),Z7673,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4120,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,Z5165,Z1201,Z1201⟩,⟨Z2276,Z6990,Z2276,Z2276⟩,(R u121 Z3136 121)⟩,⟨⟨(R u27 Z522 27),Z4528,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1487 85),(R Z5359 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u40 Z2444 40),(R (R Z7126 u7 7) u71 71),(R u40 Z2444 40),(R u40 Z2444 40)⟩,Z3270⟩,⟨⟨Z757,(R (R Z4795 u8 8) u56 56),Z757,Z757⟩,⟨Z1644,(R Z5689 u56 56),Z1644,Z1644⟩,⟨(R Z2644 u123 123),(R (R Z7245 u10 10) u74 74),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3539⟩,⟨⟨(R u91 Z977 91),(R Z4992 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),(R (R Z6753 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2854,Z7836,Z2854,Z2854⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4212,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1246,Z5199,Z1246,Z1246⟩,⟨Z2342,(R (R (R (R Z7039 u7 7) u10 10) u71 71) u74 74),Z2342,Z2342⟩,Z3178⟩,⟨⟨(R Z586 u10 10),(R Z4584 u36 36),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1527,(R Z5404 u56 56),Z1527,Z1527⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7160 u7 7) u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3299⟩,⟨⟨Z806,(R (R (R Z4864 u8 8) u36 36) u56 56),Z806,Z806⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5754 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2682,(R (R Z7279 u10 10) u74 74),Z2682,Z2682⟩,Z3579⟩,⟨⟨Z1027,Z5030,Z1027,Z1027⟩,⟨(R u101 Z1996 101),Z6852,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2911 u104 104),Z3864⟩⟩,⟨⟨⟨Z182,Z4304,Z182,Z182⟩,⟨(R u91 Z1387 91),Z5252,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2377,(R (R Z7064 u7 7) u71 71),Z2377,Z2377⟩,Z3198⟩,⟨⟨(R Z669 u69 69),Z4652,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1559 27),Z5572,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2570,(R (R Z7178 u10 10) u74 74),Z2570,Z2570⟩,Z3315⟩,⟨⟨Z825,Z4908,Z825,Z825⟩,⟨(R Z1788 u36 36),(R Z5798 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2708 37),Z7429,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3637⟩,⟨⟨(R u86 (R u85 Z1077 85) 86),Z5071,(R u86 (R u85 Z1077 85) 86),(R u86 (R u85 Z1077 85) 86)⟩,⟨(R u44 Z2128 44),(R (R Z6901 u10 10) u74 74),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2951 57),(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1141 86),Z5125,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R Z2222 u123 123),Z6947,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3089⟩,⟨⟨Z390,Z4472,Z390,Z390⟩,⟨(R u91 Z1426 91),Z5310,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2428,(R (R Z7094 u7 7) u71 71),Z2428,Z2428⟩,Z3247⟩,⟨⟨Z712,(R (R Z4741 u8 8) u36 36),Z712,Z712⟩,⟨Z1620,Z5650,Z1620,Z1620⟩,⟨Z2604,(R (R Z7211 u10 10) u74 74),Z2604,Z2604⟩,Z3456⟩,⟨⟨(R u86 Z922 86),Z4947,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u37 Z1881 37),Z6719,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u86 Z2795 86),Z7696,(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4144,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z5173,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u37 Z2285 37),Z6998,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z546 91),Z4544,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1501,(R Z5376 u36 36),Z1501,Z1501⟩,⟨(R u40 Z2450 40),(R (R Z7133 u7 7) u71 71),(R u40 Z2450 40),(R u40 Z2450 40)⟩,Z3277⟩,⟨⟨Z773,(R (R Z4828 u8 8) u36 36),Z773,Z773⟩,⟨Z1652,Z5695,Z1652,Z1652⟩,⟨Z2651,(R (R Z7251 u10 10) u74 74),Z2651,Z2651⟩,Z3550⟩,⟨⟨Z989,Z4996,Z989,Z989⟩,⟨(R u101 Z1938 101),(R (R Z6760 u10 10) u74 74),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2858,Z7846,Z2858,Z2858⟩,Z3817⟩⟩,⟨⟨⟨Z141,Z4232,Z141,Z141⟩,⟨(R Z1329 u25 25),Z5227,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2351 u38 38),(R (R (R (R Z7044 u7 7) u10 10) u71 71) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3182⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4600,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u86 Z1535 86),(R Z5412 u56 56),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u121 Z2529 121),(R (R Z7164 u7 7) u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3303⟩,⟨⟨Z812,(R (R Z4872 u8 8) u56 56),Z812,Z812⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5770 u36 36) u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2687,(R (R Z7285 u10 10) u74 74),Z2687,Z2687⟩,Z3595⟩,⟨⟨Z1032,(R Z5038 u56 56),Z1032,Z1032⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R (R Z6886 u7 7) u71 71),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,(R u121 Z2931 121),Z3874⟩⟩,⟨⟨⟨Z189,(R Z4384 u36 36),Z189,Z189⟩,⟨Z1394,(R Z5269 u36 36),Z1394,Z1394⟩,⟨Z2381,(R (R Z7071 u7 7) u71 71),Z2381,Z2381⟩,Z3203⟩,⟨⟨Z674,Z4668,Z674,Z674⟩,⟨(R u27 Z1566 27),Z5589,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2578,(R (R Z7184 u10 10) u74 74),Z2578,Z2578⟩,Z3337⟩,⟨⟨Z829,Z4914,Z829,Z829⟩,⟨Z1812,(R Z5819 u56 56),Z1812,Z1812⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7474,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3645⟩,⟨⟨(R u86 (R u85 Z1124 85) 86),Z5083,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R Z2164 u108 108),(R (R Z6906 u10 10) u74 74),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2956 57),(R Z4000 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1157,Z5135,Z1157,Z1157⟩,⟨(R u44 Z2229 44),Z6955,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R Z3100 u123 123)⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4488,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1430 91),Z5337,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2434,(R (R Z7112 u7 7) u71 71),Z2434,Z2434⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z722 u74 74),(R Z4759 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1626,(R Z5669 u36 36),Z1626,Z1626⟩,⟨Z2621,(R (R Z7228 u10 10) u74 74),Z2621,Z2621⟩,Z3475⟩,⟨⟨Z933,Z4977,Z933,Z933⟩,⟨(R u101 Z1890 101),(R (R Z6734 u7 7) u71 71),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2824,Z7736,Z2824,Z2824⟩,Z3784⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4160,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1233,(R Z5179 u56 56),Z1233,Z1233⟩,⟨(R u101 Z2310 101),Z7005,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3155⟩,⟨⟨(R u91 Z555 91),(R Z4560 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1507,Z5382,Z1507,Z1507⟩,⟨Z2464,(R (R Z7139 u7 7) u71 71),Z2464,Z2464⟩,(R Z3288 u56 56)⟩,⟨⟨Z777,(R Z4842 u8 8),Z777,Z777⟩,⟨Z1656,Z5705,Z1656,Z1656⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7255 u10 10) u74 74),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3568⟩,⟨⟨Z1008,(R Z5013 u36 36),Z1008,Z1008⟩,⟨(R Z1957 u104 104),Z6767,(R Z1957 u104 104),(R Z1957 u104 104)⟩,Z2890,Z3835⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4264,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1355 u89 89),Z5239,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2361,(R (R (R (R Z7050 u7 7) u10 10) u71 71) u74 74),Z2361,Z2361⟩,Z3187⟩,⟨⟨Z621,Z4616,Z621,Z621⟩,⟨(R u86 Z1540 86),Z5516,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2553,(R (R Z7168 u7 7) u71 71),Z2553,Z2553⟩,Z3307⟩,⟨⟨Z816,(R (R Z4890 u8 8) u56 56),Z816,Z816⟩,⟨Z1758,(R (R Z5775 u36 36) u56 56),Z1758,Z1758⟩,⟨Z2692,Z7301,Z2692,Z2692⟩,Z3613⟩,⟨⟨Z1036,Z5048,Z1036,Z1036⟩,⟨(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R Z6891 u7 7) u71 71),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56)⟩,(R u121 Z2940 121),Z3880⟩⟩,⟨⟨⟨Z193,Z4412,Z193,Z193⟩,⟨(R u27 Z1398 27),Z5282,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2392,(R (R Z7078 u7 7) u71 71),Z2392,Z2392⟩,Z3208⟩,⟨⟨Z681,Z4684,Z681,Z681⟩,⟨(R u91 Z1580 91),(R Z5594 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2583,(R (R Z7188 u10 10) u74 74),Z2583,Z2583⟩,Z3353⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4921,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1817,(R Z5848 u56 56),Z1817,Z1817⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7516,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3690⟩,⟨⟨(R u86 (R u85 Z1128 85) 86),Z5102,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R Z2168 u74 74),(R (R Z6912 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2976 121),(R (R Z4011 u8 8) u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23733 ok23733)
