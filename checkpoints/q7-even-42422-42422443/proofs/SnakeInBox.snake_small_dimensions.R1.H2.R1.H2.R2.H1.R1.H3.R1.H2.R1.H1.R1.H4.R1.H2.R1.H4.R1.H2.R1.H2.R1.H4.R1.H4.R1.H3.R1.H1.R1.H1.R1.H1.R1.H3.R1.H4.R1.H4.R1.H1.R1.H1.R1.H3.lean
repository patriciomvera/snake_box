import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s10977 : Store4 := (node (node (node (node (node (lf 57349) (lf 12839492374438441811996) (lf 9127378952) (lf 57349)) (node (lf 2080579607) (lf 2056437) (lf 11006754852) (lf 2080579607)) (node (lf 6641602578041397330052) (lf 3293455) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564823) (lf 136350717116456) (lf 1564823) (lf 1564823))) (node (node (lf 2483134469) (lf 59930430971973) (lf 129751768203276) (lf 2483134469)) (node (lf 10404369013426366930962) (lf 16443416757) (lf 15570108486) (lf 10404369013426366930962)) (node (lf 7181033517) (lf 3359031) (lf 7181033517) (lf 7181033517)) (node (lf 9298023808193998979228) (lf 136354877866086) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 4765048839) (lf 1108013067185963174) (lf 770062) (lf 4765048839)) (node (lf 10537361549) (lf 68726792364093) (lf 10537361549) (lf 10537361549)) (node (lf 103915460010125) (lf 3195211) (lf 103915460010125) (lf 103915460010125)) (node (lf 1459212463387459588) (lf 16577200160) (lf 1459212463387459588) (lf 1459212463387459588))) (node (node (lf 94568470126724) (lf 13429734148749317144620) (lf 103364830920736) (lf 94568470126724)) (node (lf 52229017165839) (lf 3318163) (lf 52229017165839) (lf 52229017165839)) (node (lf 1482931) (lf 3195245) (lf 1482931) (lf 1482931)) (node (lf 14295916741) (lf 2023518) (lf 14295916741) (lf 14295916741)))) (node (node (node (lf 286727) (lf 16913244316) (lf 129751499767816) (lf 286727)) (node (lf 10671546515) (lf 2023635) (lf 12617236540) (lf 10671546515)) (node (lf 8412526040113757855876) (lf 3277083) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16711622837) (lf 8412499018511429255212) (lf 16711622837) (lf 16711622837))) (node (node (lf 11074084997) (lf 128108474425541) (lf 84667093172238) (lf 11074084997)) (node (lf 18143888236557) (lf 2089207) (lf 14764720220) (lf 18143888236557)) (node (lf 1342130966965370914) (lf 3178821) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 17114341567) (lf 16577003528) (lf 17114341567) (lf 17114341567))) (node (node (lf 1122313) (lf 66528037642343) (lf 17180917774) (lf 1122313)) (node (lf 121506572230797) (lf 141304224522429) (lf 121506572230797) (lf 121506572230797)) (node (lf 129754989961380) (lf 3342667) (lf 129754989961380) (lf 129754989961380)) (node (lf 15302434948) (lf 16577232932) (lf 15302434948) (lf 15302434948))) (node (node (lf 1215997190170861574) (lf 16913375460) (lf 10738188320) (lf 1215997190170861574)) (node (lf 104464343359642) (lf 3260681) (lf 104464343359642) (lf 104464343359642)) (node (lf 12416622757) (lf 3309935) (lf 12416622757) (lf 12416622757)) (node (lf 6376054855) (lf 15839158380) (lf 6376054855) (lf 6376054855)))) (node (node (node (lf 9518817198302440767492) (lf 53332690051105) (lf 87970325725196) (lf 9518817198302440767492)) (node (lf 1253401) (lf 1859795) (lf 120959433146436) (lf 1253401)) (node (lf 57727112224777) (lf 3277089) (lf 57727112224777) (lf 57727112224777)) (node (lf 138001528627387) (lf 1035923579323858990) (lf 138001528627387) (lf 138001528627387))) (node (node (lf 13221601413) (lf 134705812644037) (lf 11006148622) (lf 13221601413)) (node (lf 51129237069837) (lf 9445854497302812360888) (lf 140752253354076) (lf 51129237069837)) (node (lf 7315234853) (lf 3342661) (lf 7315234853) (lf 7315234853)) (node (lf 141300197728417) (lf 90163376324622) (lf 141300197728417) (lf 141300197728417))) (node (node (lf 1188972293469052932) (lf 62129454227497) (lf 90170288537626) (lf 1188972293469052932)) (node (lf 121508719763613) (lf 70927023726687) (lf 121508719763613) (lf 121508719763613)) (node (lf 12752117926) (lf 3195229) (lf 12752117926) (lf 12752117926)) (node (lf 1468229558381068294) (lf 16577495108) (lf 1468229558381068294) (lf 1468229558381068294))) (node (node (lf 10738565256) (lf 138554371768492) (lf 140748226822176) (lf 10738565256)) (node (lf 1335331) (lf 3244301) (lf 1335331) (lf 1335331)) (node (lf 1515699) (lf 3219847) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 2023534) (lf 6376104027) (lf 6376104027)))) (node (node (node (lf 89070240841860) (lf 6510321697) (lf 9395814412) (lf 89070240841860)) (node (lf 12416393353) (lf 8389599349) (lf 13154238532) (lf 12416393353)) (node (lf 1044936279962468516) (lf 3162411) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1126004372998078618) (lf 917600) (lf 1126004372998078618) (lf 1126004372998078618))) (node (node (lf 1006706695) (lf 9003056068993060733092) (lf 12616957966) (lf 1006706695)) (node (lf 51131384602653) (lf 17114833147) (lf 17180917854) (lf 51131384602653)) (node (lf 33538124849165) (lf 3260743) (lf 33538124849165) (lf 33538124849165)) (node (lf 581699) (lf 10335182874) (lf 581699) (lf 581699))) (node (node (lf 147337511141389) (lf 893035) (lf 129752707727386) (lf 147337511141389)) (node (lf 121508719730829) (lf 70927023841401) (lf 121508719730829) (lf 121508719730829)) (node (lf 434227) (lf 3162463) (lf 434227) (lf 434227)) (node (lf 14430150867) (lf 14764703795) (lf 14430150867) (lf 14430150867))) (node (node (lf 954848893111255172) (lf 70926084202605) (lf 120957285662756) (lf 954848893111255172)) (node (lf 1351717) (lf 3162383) (lf 1351717) (lf 1351717)) (node (lf 1564851) (lf 11275075624) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861204) (lf 87970057289736) (lf 12839492374438441861204) (lf 12839492374438441861204))))) (node (node (node (node (lf 155653) (lf 139103053717661) (lf 120955406614536) (lf 155653)) (node (lf 5838675991) (lf 2007267) (lf 140748495257636) (lf 5838675991)) (node (lf 8412526040113757855906) (lf 3326223) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9076653869361316282518) (lf 954855486422417448) (lf 9076653869361316282518) (lf 9076653869361316282518))) (node (node (lf 4630618117) (lf 59930430971941) (lf 9396142092) (lf 4630618117)) (node (lf 86871888846994) (lf 974951) (lf 15838576710) (lf 86871888846994)) (node (lf 1342130966160048162) (lf 3522871) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 4228243487) (lf 16643981424) (lf 4228243487) (lf 4228243487))) (node (node (lf 10134560903) (lf 135255501365414) (lf 15570108430) (lf 10134560903)) (node (lf 12684861595) (lf 139105067180221) (lf 12684861595) (lf 12684861595)) (node (lf 130304812884133) (lf 3244363) (lf 130304812884133) (lf 130304812884133)) (node (lf 1459221259480481796) (lf 11006271524) (lf 1459221259480481796) (lf 1459221259480481796))) (node (node (lf 148436083138566) (lf 13429788193594314407980) (lf 107762877497376) (lf 148436083138566)) (node (lf 52228882915343) (lf 3178761) (lf 52228882915343) (lf 52228882915343)) (node (lf 1532083) (lf 3244397) (lf 1532083) (lf 1532083)) (node (lf 14832804037) (lf 15570108467) (lf 14832804037) (lf 14832804037)))) (node (node (node (lf 548871) (lf 12913288357932669026390) (lf 9127706632) (lf 548871)) (node (lf 14429642899) (lf 2023603) (lf 129754989428796) (lf 14429642899)) (node (lf 3154452519) (lf 3293467) (lf 3154452519) (lf 3154452519)) (node (lf 16711622809) (lf 1116988373153349678) (lf 16711622809) (lf 16711622809))) (node (node (lf 13221568645) (lf 125909316706469) (lf 84668703784974) (lf 13221568645)) (node (lf 33537319477275) (lf 2023655) (lf 127558113624156) (lf 33537319477275)) (node (lf 1417261) (lf 3195205) (lf 1417261) (lf 1417261)) (node (lf 12819325087) (lf 12013633548) (lf 12819325087) (lf 12819325087))) (node (node (lf 1188963496369373188) (lf 62129454243881) (lf 6308806670) (lf 1188963496369373188)) (node (lf 121508719730843) (lf 139104664527037) (lf 121508719730843) (lf 121508719730843)) (node (lf 129754989961356) (lf 3162451) (lf 129754989961356) (lf 129754989961356)) (node (lf 125358554259588) (lf 12616958003) (lf 125358554259588) (lf 125358554259588))) (node (node (lf 1155209) (lf 15906668716) (lf 127554087092256) (lf 1155209)) (node (lf 104464343359638) (lf 3326217) (lf 104464343359638) (lf 104464343359638)) (node (lf 12685058213) (lf 3539315) (lf 12685058213) (lf 12685058213)) (node (lf 135254360342678) (lf 16577822828) (lf 135254360342678) (lf 135254360342678)))) (node (node (node (lf 1204357) (lf 8657838175) (lf 90169349013516) (lf 1204357)) (node (lf 2214797321) (lf 1859763) (lf 13154107460) (lf 2214797321)) (node (lf 10920940896786378440740) (lf 3195173) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 138001394393243) (lf 12885688384) (lf 138001394393243) (lf 138001394393243))) (node (node (lf 1351813) (lf 128108474179749) (lf 90164651393038) (lf 1351813)) (node (lf 51131384569883) (lf 1121531563521933496) (lf 15570108510) (lf 51131384569883)) (node (lf 4094009357) (lf 3162439) (lf 4094009357) (lf 4094009357)) (node (lf 1153027620231151776) (lf 90167939727374) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 1155085) (lf 66527500738601) (lf 103364428267546) (lf 1155085)) (node (lf 12684861581) (lf 140754603163894) (lf 12684861581) (lf 12684861581)) (node (lf 1433766) (lf 3277149) (lf 1433766) (lf 1433766)) (node (lf 876635) (lf 573491) (lf 876635) (lf 876635))) (node (node (lf 1237139) (lf 69826438324271) (lf 8560172043696106668064) (lf 1237139)) (node (lf 303139) (lf 3260685) (lf 303139) (lf 303139)) (node (lf 1564857) (lf 3383707) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 76974940848136) (lf 6241869851) (lf 6241869851)))) (node (node (node (lf 872488965) (lf 7181492323) (lf 120955675049996) (lf 872488965)) (node (lf 10404224882845128286226) (lf 16712114389) (lf 140750642741316) (lf 10404224882845128286226)) (node (lf 1044928033423917192) (lf 3195179) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 103916399665325) (lf 15301738596) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 4764803079) (lf 9003074083391570215076) (lf 13153894414) (lf 4764803079)) (node (lf 51131384569869) (lf 16980598971) (lf 129757942218856) (lf 51131384569869)) (node (lf 59927477723173) (lf 3293511) (lf 59927477723173) (lf 59927477723173)) (node (lf 680003) (lf 12013748250) (lf 680003) (lf 680003))) (node (node (lf 1206988891270258692) (lf 909419) (lf 10335666202) (lf 1206988891270258692)) (node (lf 1302559) (lf 70927023841377) (lf 1302559) (lf 1302559)) (node (lf 483379) (lf 3277151) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 14765416540) (lf 14430134419) (lf 14430134419))) (node (node (lf 954862087519273106) (lf 70926084202601) (lf 11006623780) (lf 954862087519273106)) (node (lf 88255274378863047984037892) (lf 3211535) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1466535) (lf 125355600674856) (lf 1466535) (lf 1466535)) (node (lf 12839366271999406669852) (lf 90169080578056) (lf 12839366271999406669852) (lf 12839366271999406669852))))) (node (node (node (node (lf 286725) (lf 16913244372) (lf 9127575560) (lf 286725)) (node (lf 10671562903) (lf 2007219) (lf 12617039932) (lf 10671562903)) (node (lf 8412526037914533249156) (lf 3162395) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 3825541145) (lf 1026913080728879144) (lf 3825541145) (lf 3825541145))) (node (node (lf 4630814725) (lf 57731139018789) (lf 140746884644876) (lf 4630814725)) (node (lf 102265051635858) (lf 974935) (lf 901190) (lf 102265051635858)) (node (lf 1342130966965370924) (lf 3350935) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8523341855) (lf 1466487) (lf 8523341855) (lf 8523341855))) (node (node (lf 11208302727) (lf 1908841) (lf 15838576654) (lf 11208302727)) (node (lf 14832345243) (lf 141304224653533) (lf 14832345243) (lf 14832345243)) (node (lf 130303739076749) (lf 3260747) (lf 130303739076749) (lf 130303739076749)) (node (lf 11953940565910645915652) (lf 12013830180) (lf 11953940565910645915652) (lf 11953940565910645915652))) (node (node (lf 148437156880390) (lf 13429788191944845590572) (lf 10737991712) (lf 148437156880390)) (node (lf 105014166282395) (lf 3211529) (lf 105014166282395) (lf 105014166282395)) (node (lf 1466531) (lf 3309933) (lf 1466531) (lf 1466531)) (node (lf 16443416773) (lf 15570722920) (lf 16443416773) (lf 16443416773)))) (node (node (node (lf 286739) (lf 12913153249393756520478) (lf 9395355660) (lf 286739)) (node (lf 10671546503) (lf 2056403) (lf 140750105870396) (lf 10671546503)) (node (lf 15503532199) (lf 3326235) (lf 15503532199) (lf 15503532199)) (node (lf 1531963) (lf 1135002771931267118) (lf 1531963) (lf 1531963))) (node (node (lf 1155205) (lf 130307766132933) (lf 10737680398) (lf 1155205)) (node (lf 51129505521691) (lf 2023639) (lf 129757136912476) (lf 51129505521691)) (node (lf 4094009381) (lf 3227973) (lf 4094009381) (lf 4094009381)) (node (lf 17114325179) (lf 84665818103822) (lf 17114325179) (lf 17114325179))) (node (node (lf 1188972292462395396) (lf 66527500754985) (lf 7382745102) (lf 1188972292462395396)) (node (lf 12684894365) (lf 139104127525053) (lf 12684894365) (lf 12684894365)) (node (lf 7449468943) (lf 3277145) (lf 7449468943) (lf 7449468943)) (node (lf 1468229559387742274) (lf 12617932860) (lf 1468229559387742274) (lf 1468229559387742274))) (node (node (lf 1319053) (lf 16913375404) (lf 129753110380576) (lf 1319053)) (node (lf 1318945) (lf 3178765) (lf 1318945) (lf 1318945)) (node (lf 9002857885867424759972) (lf 3252619) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549304248956272724) (lf 901171) (lf 1549304248956272724) (lf 1549304248956272724)))) (node (node (node (lf 1335429) (lf 6510338081) (lf 103363488743436) (lf 1335429)) (node (lf 10268893321) (lf 1728691) (lf 127556503011396) (lf 10268893321)) (node (lf 92919941079177) (lf 3227941) (lf 92919941079177) (lf 92919941079177)) (node (lf 855787295844221082) (lf 1144019866924875840) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 1613957) (lf 130307497435301) (lf 90166262005774) (lf 1613957)) (node (lf 33537319477261) (lf 1153058410315186360) (lf 15838576734) (lf 33537319477261)) (node (lf 7315365933) (lf 3211591) (lf 7315365933) (lf 7315365933)) (node (lf 1153027620096901280) (lf 417806) (lf 1153027620096901280) (lf 1153027620096901280))) (node (node (lf 147336437276676) (lf 66528037642281) (lf 107762474844186) (lf 147336437276676)) (node (lf 14832345229) (lf 1153061709118619838) (lf 14832345229) (lf 14832345229)) (node (lf 1556655) (lf 3293533) (lf 1556655) (lf 1556655)) (node (lf 181426532859970) (lf 1466438) (lf 181426532859970) (lf 181426532859970))) (node (node (lf 1269907) (lf 13503521126143666995246) (lf 107763145932836) (lf 1269907)) (node (lf 11208532131) (lf 3293453) (lf 11208532131) (lf 11208532131)) (node (lf 1515687) (lf 1144000075715575836) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 9126920200) (lf 6376087579) (lf 6376087579)))) (node (node (node (lf 2483101701) (lf 15504023779) (lf 9396011020) (lf 2483101701)) (node (lf 10404368998033204142098) (lf 16712114357) (lf 14764703814) (lf 10404368998033204142098)) (node (lf 1044936279962468488) (lf 3309867) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9298023808194401632412) (lf 136354743648356) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 4764852231) (lf 61029942616135) (lf 573454) (lf 4764852231)) (node (lf 10805813403) (lf 17114816699) (lf 15570157672) (lf 10805813403)) (node (lf 59926403915789) (lf 3342663) (lf 59926403915789) (lf 59926403915789)) (node (lf 1613893) (lf 10737836064) (lf 1613893) (lf 1613893))) (node (node (lf 10537246853) (lf 1941613) (lf 140747824168986) (lf 10537246853)) (node (lf 18144022454287) (lf 141304291885248) (lf 18144022454287) (lf 18144022454287)) (node (lf 417827) (lf 3318163) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 16577691740) (lf 1744981) (lf 1744981))) (node (node (lf 954862087519223940) (lf 111830139851395718072385586) (lf 127554355527716) (lf 954862087519223940)) (node (lf 88255274414894044026257412) (lf 3244303) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466519) (lf 126455112319016) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861148) (lf 103363220307976) (lf 12839492374438441861148) (lf 12839492374438441861148))))) (node (node (node (node (lf 155655) (lf 14832795804) (lf 127552476479496) (lf 155655)) (node (lf 14429659287) (lf 2056439) (lf 120958896275516) (lf 14429659287)) (node (lf 8412526040113556504708) (lf 3195163) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8120639513) (lf 95669054717996) (lf 8120639513) (lf 8120639513))) (node (node (lf 1122437) (lf 59930162274341) (lf 10334978062) (lf 1122437)) (node (lf 1286173) (lf 2040055) (lf 17180917830) (lf 1286173)) (node (lf 1342130966965354530) (lf 3547567) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 12953575611) (lf 12013600776) (lf 12953575611) (lf 12953575611))) (node (node (lf 91269532549255) (lf 57731273498665) (lf 901134) (lf 91269532549255)) (node (lf 103914386186381) (lf 141304224653501) (lf 103914386186381) (lf 103914386186381)) (node (lf 130304812884109) (lf 3293515) (lf 130304812884109) (lf 130304812884109)) (node (lf 14228693124) (lf 11006828580) (lf 14228693124) (lf 14228693124))) (node (node (lf 148437157003279) (lf 139104127590573) (lf 120957017227296) (lf 148437157003279)) (node (lf 87971601793174) (lf 3227913) (lf 87971601793174) (lf 87971601793174)) (node (lf 1466515) (lf 3285391) (lf 1466515) (lf 1466515)) (node (lf 1098999269653364932) (lf 15570231400) (lf 1098999269653364932) (lf 1098999269653364932)))) (node (node (node (lf 548883) (lf 6510338141) (lf 84671790792716) (lf 548883)) (node (lf 7895918115861830975622) (lf 2056371) (lf 13153910852) (lf 7895918115861830975622)) (node (lf 1384489) (lf 3178785) (lf 1384489) (lf 1384489)) (node (lf 4094124059) (lf 1144009971320225838) (lf 4094124059) (lf 4094124059))) (node (node (lf 11074117765) (lf 130307766132901) (lf 87968312459278) (lf 11074117765)) (node (lf 33537051025421) (lf 1153058410315284712) (lf 14764851292) (lf 33537051025421)) (node (lf 3020201997) (lf 3260741) (lf 3020201997) (lf 3020201997)) (node (lf 70922862567457) (lf 84670381506574) (lf 70922862567457) (lf 70922862567457))) (node (node (lf 1188972293469052934) (lf 66528037642341) (lf 87971265249306) (lf 1188972293469052934)) (node (lf 14832378013) (lf 2089087) (lf 14832378013) (lf 14832378013)) (node (lf 61026049777679) (lf 3178845) (lf 61026049777679) (lf 61026049777679)) (node (lf 1468220762288046086) (lf 13154803780) (lf 1468220762288046086) (lf 1468220762288046086))) (node (node (lf 1319049) (lf 138554371768492) (lf 10738319392) (lf 1319049)) (node (lf 10625756950164884652056) (lf 3195149) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 93696104730989123072213014) (lf 3187075) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1549291054145634328) (lf 1466478) (lf 1549291054145634328) (lf 1549291054145634328)))) (node (node (node (lf 1335443) (lf 70925010329633) (lf 107761535320076) (lf 1335443)) (node (lf 10805780617) (lf 9224480056518695862450) (lf 129755526299716) (lf 10805780617)) (node (lf 101716168319113) (lf 3375401) (lf 101716168319113) (lf 101716168319113)) (node (lf 1126004373065261234) (lf 15435874400) (lf 1126004373065261234) (lf 1126004373065261234))) (node (node (lf 13221798021) (lf 9003074085041039229124) (lf 90167335747598) (lf 13221798021)) (node (lf 51129505521677) (lf 8523849851) (lf 901214) (lf 51129505521677)) (node (lf 7315234829) (lf 3227975) (lf 7315234829) (lf 7315234829)) (node (lf 565315) (lf 1466382) (lf 565315) (lf 565315))) (node (node (lf 147337511018500) (lf 7449976939) (lf 120956614574106) (lf 147337511018500)) (node (lf 14832607389) (lf 140754603131070) (lf 14832607389) (lf 14832607389)) (node (lf 1466419) (lf 3342685) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 2023494) (lf 102157552558725185994768402) (lf 102157552558725185994768402))) (node (node (lf 810733705035399300) (lf 62129856946281) (lf 11006427172) (lf 810733705035399300)) (node (lf 15235063971) (lf 3326221) (lf 15235063971) (lf 15235063971)) (node (lf 1515671) (lf 1134992876326748188) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 84671522357256) (lf 1810525) (lf 1810525)))) (node (node (node (lf 4630585349) (lf 1876069) (lf 127552744914956) (lf 4630585349)) (node (lf 10404369013426501156891) (lf 16443547861) (lf 770118) (lf 10404369013426501156891)) (node (lf 1044936279962452104) (lf 3326251) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 9298010295745849426076) (lf 15435956326) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 4764917767) (lf 135255501365474) (lf 14764703758) (lf 4764917767)) (node (lf 121506840682651) (lf 2072701) (lf 15838593132) (lf 121506840682651)) (node (lf 59927477723149) (lf 3162443) (lf 59927477723149) (lf 59927477723149)) (node (lf 1459221260487139394) (lf 12013797408) (lf 1459221260487139394) (lf 1459221260487139394))) (node (node (lf 11611119757) (lf 59930565189677) (lf 90170691190816) (lf 11611119757)) (node (lf 52229017165851) (lf 3162371) (lf 52229017165851) (lf 52229017165851)) (node (lf 417811) (lf 3178861) (lf 417811) (lf 417811)) (node (lf 6241820741) (lf 1466462) (lf 6241820741) (lf 6241820741))) (node (node (lf 954862087519273092) (lf 2023669) (lf 129753378816036) (lf 954862087519273092)) (node (lf 99517413499043) (lf 3260687) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564839) (lf 11275206696) (lf 1564839) (lf 1564839)) (node (lf 12839492372788973043740) (lf 107761266884616) (lf 12839492372788973043740) (lf 12839492372788973043740))))))
set_option maxRecDepth 524288 in
private def p10977 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x92e0718366827304e402d424984960e04124837c868b00e41b080648543131c264834484a30a8412882fb0006143a12ac0230a3d092e12a824b07410ad601182b4862f00f401c8400809b00e40264253806601da128c2a1098a0c5a127c24f04a20e6c12983a284a3094412a839c849f0dfc1c0824f06f5156626b81fa8aaf008c2a6455589aa08020ffc31903fd042e00d80390696018c184804b0346020408581128aa70964093455180460152260c021044613022a7c021027a015a2a4c1b90a9106ae0d5836489cf00b406a806083cb0794273454d816e015229bc4f703e214da2a5c0dd00c515261b782570a7903ee07980fa8a8f006c260c2610982015a274c01f09d11516181832c8a87007406f420d83d20832028c01f03be014418c81c08a83009411381c48a7f00f4031453d866e0b5a29dc3030a5d0bfe04982fe8247096409142bb814a0aec05144cd829a13320d5c1ab014914e626882b28a6f13540ea45358a0e14bc181835685ff00e417f405183be0142299c1f5054d141e108850689eb0314081c0750149037e081803b03d213d204ec0df03ea027227cc25b02450c160f980dd013a0c1407744d983e6037427c809c856306e415844c38986019a17fc0e1042a14bc07784d905fd14c617184c90a5f0384031452d807a037405484cb80c6132c02a452b829a019a15dc1ab057514a6049836c8a3f147c02a4527805a0182292c145005e0182291c0a3014a082407282ba8a4308b40ed42b183be0ac2150c0e300cd01e603b82a100f1147e14e81c28a3b0c6c15941cf83d2073a276c12f0567096c07984ec83a308f40e8807f866a096c159407b846a0d4a009c07f002601ea28dc12f00ad1466095805686bb006c08884ff06ba0c2228bc12f06a9145607180628a2704bc1aa82ed0a2313241ac41e3846a078a287c4e500b514361628268864b0bd417682e109920c92285c037046a072a267c4cf02450d3e1b8834e8a1307cc050450783e207ea27bc1f109ed141617b80548a07073c280c1c106660ca227fc225038513f6272805489f70ccc17140898112023400c44f9851a0bfc031406980d2130c09144f7841e07ea27ac2e30666073a279c123063e0cb2278c251009913be05e836489db053409144eb804613a60ef81c089cf078414b41fd83a607f21a3c0bd068d0dc626381f3013a003c153436f847a074219dc23106750db601c804a83c700d40f181ca86d7008c0e0434183d20d021b3c03900c50d6601c834d829a01921a5c03900c90d1e03a8078868b038c18b800700c50d0e00b8076868300f40e7432580ca002409141138036044a0e0c1b7038107160db81c4837f06dc0df41c3836e070a0e6c1b9039907460dc81d0839f06e40e742bb82c60aea18fc325063d0c36192830c86070c9418142b386e20aca189c37106250cfe1b3834c866f0db419b41d786de075a153c36f054d00461b7801085bf0dbc1ac427d86d609f20ebc34b03ad07561a281d485af0d0c0ea42b386820752155c34703a90a9e19f81d480230b7c00841db80560722045c1db0115062e153818a821b0aac086419982c60662157c2a705650aa615382ae85170aa416b423f855608fa043c2ad010d0906145824086d30774103435b86ce0d6a1aec2d305c90c9e0f481d5039e0d041b8833484630d741b44229845208c414b42ef86e20bba041c03d03720b9417d8335009601340318065039e020c0d1810b02250bbe1778184808b010c0224185826e015a022c0450305044e184804b030a044a191c24304c10bae19282ea86230b040fe410980760c22081c03b09c500560848015020507ae0f5826486170b84185416f82de0c9c191430786e20c1a174c2e9062113961b882ee86a700dc0e4431986a60d9c197430f861e0c62271c093009513860b4810089bf137c05041258636049226fc00d024d0ba61b382e880a308640fd404f80a2000402744db83be0ae2187c36f0651065e0b18196860b0c141b7830e85770aec0cb434986920c6217bc32505ed13661b3831086a30dc41a8436580ea028a1aac01b00ad09060bd829304810c2600d804c851b0d9c184426384c607ae0ca8354835b059c0b28018833700d40f181c6832b0d741b2408b811607aa0b6c2a9035a0a3207fc163033605b40ca803301fe01d400c436380c60d8602582f985f20d261b782e2865b0d240ea42e786da0b9a195c37106c10c860a684bc862f07d4071809c85ab0a7402b42d386e20caa15ec4c705d90ae60db82b180460ac402a42b5836e015c158c1c1053b0bdc1928330851f0cdc1b682fc8303132c0334113822605bc190831681d30aa415c82d281cf039c0c080e883130a9c14e818905610a3615e82d4836b0a3c0c1417f825e04c4210415588fe04dc209415382a605fc0aa41b3836a05cc0d9428189b2136c121c36302eb0db4196411f85020a340f3410d821a090a08dc11b02ea047a0c5c18b056913761b7831889b706dc110801f03851366110826089af0bcc26ac36706a5134e0db8227004a070a18ec01d02220132170c2e106390c6e1b8831a89a30194261c4c306350dce01d804c86670dbc199432186e60c82267c31906de0bb2266c03d00c9132e17684c986de0be2263c36f0609131618384c386e20bea260c36506ba0bd218ac2f106da0c52043c08703d5) (ReplayFast.packedGroup 6 0x70a125c26106be13741594221843e05ec0b883e5044608841e283cf03b604741254247848e013216dc3ef047a0f5216cc3ef029a0eda16ac2d905b60e2a14bc3b7079e0c8c1d54105843e0412125c0370779071601182d503890616030807080c7018c0c241d987e6107c088841281ef03dc14b41a384ae068a022c13f05820112090c24b0872121424483fd00720ba420a801b03b2121c2828271066a0cf427283030242015a174c485087201b4230839b091107661258439090a0764244424b80de118421c84890736121206dc0db06cd07661fe8505067a0c0c29f824b01b60d942294197829a065a014c351065600a20ebc02503b1031e06980c681df02b40eb80dd000603bc174852884d7051411a826a8543082405382b882ff12e40bf84a6836302a415082ed06c105fe224817f084a0e6c036847082ff05fc0f483470936066c258820f06720cfc19a835109ca06740ee84f703de02c405d809108ba12340d8837309050d1e1a384b102fe0d5e0e08334868f13ac194833302fd01661b78058867704c4159417f868211220aac17f02a90bd6099848a835700dc1a3407380ea06aa021c04300e505d6173817509e2070a170c21906f90a9e03a81ab00310a5626482a7001614ba144c1b907b109fe05880dd06e20bb42a6800100060ab2132c14509cd07f6018822c83cf0bd417084ec834704dc0d141cb8742131209cc0bb0271065e262833b04ee08f412b8274832b0314103418386d602dc29a835700020bdc2a6411f858a082207ac21f0395031e0a38526812b031c0a0405981ba14fa022c05905ea0bcc0ca84d5005307f4132401980ea023c13f81e70052011408f8095030603d400c411f80ea047c0d8819684ff09fc14441e7852a0a140f3437f846a076a1b4c0330985048e09182fa863f04dc191431580720374156800301010c36186831f09bd01760bd8171062a0174117811c820f0a1414a816102ce079c03e405d82ca05840a2852500ba041a082c16502c200cc082431582ca05840178145020103460a180d0817f02fc18a434782f605c408e816502c208d408240d182c6058416680d1033d0d0e09783c4855700dc0a182aa861f00c40d6430b82660c8a155c16502c208d408341938a3e0f3a0b4c075032605a2124c0b904910a7e1538346851b0d0c146429186720d6c1054287803a04441554271837207c4126c53d0a0901fe0dc850503e201fa124c2c1040104e6010813881370c2c04d423980460b4c13881c282bb0c3c0ae40cb859a032a0dac2870369074e12483a3073e09341bf409f853e079c1488238801b026c04f800d03a6049a138c21f04e10c8e12d832286c7024c0a6834485130a240f3432581c214fa191c0230345056612b822104ee0562121c32304850c3e18783b483b3089c0ec408180720d8a031c03905da0bc426482e700c60194040804a8503095c13b828085bb0cd41a041a3829a053e192805682270bf419b8340810302040d1814f0225070627282d306d1032e0658208836305ac0e0409d83620b7202ac0a900aa02a404e41ff83be07fc2744243865213a20ecc1c304860992043c1d9010e01da1ecc257054d0f4e056805183e601421e5c555065d040e09584e681430304081409983ea0282047c099011d048e18d8122877b05840b28104853b05840b28285052608dc0824129831a04a2131c365081d05a606180a4811f05a41294073812a01cc04741178052045c27041fb83e602b40fd421184220b0413141c180ea030c129405b80b60a740e043b581e613e21b5c0b70a0d0c8e0f8825b054d0c560b381630149004600883b4856b077c15a430580ea030c019816b00f90ab605684d883af02b4182416d81d205b20ddc14d062904f609e84c082bf007c271415d804a13fa0adc1bb03ad0456014811482b30c8c0e140fd8062071a045c2ad011500461b5801102b2050c1f183c3044a03f20acc36b02b60b341364011804606dc0af815d02b204ac02b82ed002200f41e9415982b20dac0ad83b9859a09c20acc21f045e0f0c07ec02302ba056409780fc86d70f4c1e58023036e057c0ae803d00220bb4099805682b70f642758329098e056c1dc84eb06620bdc2ab832909920fb41de84ef01b614aa0adc0b102b50d1e19484ea812f009c04b834682b7057c0ad850882430484032428d80660a321b4c36b06d215421b2c0c506c914c605382b082170ca419884c905d6042a28fc0b709b50d4e01c853109c50a6e14d82a8846708cc1a9450f837206a2282c03b039d08b611681c883a300ec0dc81d0851700f42a441a983e20a9a0cec035038d05b6145816d03520672261c16b020d122e09b848a862b130c15940fd80ae0c5407e44fb82ea0b5a1b7c03d051e0dba106c1f10419135e05b805881b303640a0c02f02820182262c03d06dd0e8619e830309990e7601e836f067a0c0c032421d843a08fa1c3c14d070d0dce010851a869b0b8c264834c855700ec1b984fb06dd0a360b58100822b045407a810083ab135c02c40a184b204d40c781d505560a3417080a1001a154a1cdc341007a14ec19e4211817208440f8831086bb00e41ae4369814e0da218cc1c1063207e21c0c22f04e10af62828356837f05d40df4055857a01521bec55900b10dee15082ec839700c40e54197832e02921b0c0a90aa1)) (q (ReplayFast.packedGroup 6 0x69e23e847f051611da0afc47b02be12ca0cbc197017e064c20e806f07e6108412b82710831065e0c9806f0236076420e820f06f1062623c806f0225057e05784b482b301bc1f941138a26100a07dc22504b603ea088c4c503d20a42072c0390341036e0dc853d0989020e27d854080d3006c0d1402f805e01a406d8083006e117a041c19b08c501a60cd824501b601a4072851308ea00441e384770382020a072c0db00d2066c2898475063e11fa034c06f07f6066c037803707fd00be06d8069033600bc23e803708e500be0cd845f005e118a040c28708c901a606d819b00d2144c23e80f508e901a60cd806900de101c01783fe80d301bc1fd401383120a6c009402582fa064c076819b00f201ac0128069003a024c0af819908a901a6035802509ce04ac08983f6804b0fec049847508a2007c0af4009804a00242218009033601ac1fa843b00d209942224069803e040c0ac4009833601ac072806b033603b403c826501b2139c09580f3024200241fb828108b1002607680dd00121024034801f010103ce090849708aa002612b800880b30fdc02c8400809f10040cb8408804b03cc2218431033601ac1fa843b01260444273812b009e0b94189802481cb101c24a832101c903ce03580f308fa101c2508543096503ce0d381cb080203cc24f41a788ee0e6c23d415f81ba0202072c03901ca057a0ccc039033106860a684d1067505ce076817283330d340af4009815600220c9c17d081a063e20e839b083105f606d846700da106c06dc0db082210b403c844f08ca033423440db80da103403783f3083a106428280cd067a098c18180da826304c4232413f863a1474172413188d611b40cb842c824f077c0f740c981920822006c4d7001a053a04dc12f02f9003600284ce8013063c06e800d05f6152c00480070136049a091c51308e9044e06e81ba80cb048c03240f3803a0d4a034c09308d9002e12b814d026203cc279800b00d1023609f808c818707c414a40218042079c28d408b818605ac089408984b60592039c30b024100ce1b28033018a01cc044408783be14041a0407d8116021c03e408d81760754046418d842a0e620bec1f102f1038e15580e282f704840998418823b0e3416a838e80b7008c02d411380ea00cc153807c81cb0be40324061805a030403040bd823a0d5204bc0390639006604b80bd09de039400c40cd807a044a02bc26900ae081200bc22f0286033400b83688227044c28a4179816e0b820bbc01b05dd03360b580cd04a505d605d812082d305a40f2830481c708d407140eb859a035c0a1816b033e06840d381988113022407540478166011a094c143077103c60788128801b0c1c18d800c82e706cc1c9813b82fe06bc090402982760b0405c802882e3096409a811882cf07840b4822882330b0401880fd0392077410f81eb049103fe0dc81f10a8a0c9207bc2a3054a0732071c14301ee09ba051c18d031e13d422740a1825a0aca023c25b03e6063c1868046811b02ec188408581c602c4265407981aa139c03bc075005a0284051807301d60464042808d00f203fc03b4003807a0ab4001852c82cb06e40f8832682c70bb42a7416182660482023c1b9008d057601181c28107006c04141578932053421d4151851e0d2a09ec01b0689045e019816b02860334146408f822e005c04740fb837e0b5a012c02501f500ae01581c6820f077c18c40f785860b2c285823503c203dc083405783ba015a08ec12b047104660bb817301d5042628c826c820f050c1b4410581a60502080c12f037503ee11280fa815f095c05740f586b20c0411882fd003600e412d814d048e05d413a40d1858213a40ef83ca817f00d411640af84ee04f2054c4e90a220ca2052c1b7048501760ee80f480af087c0e2404784b60cb201bc12f064500be0a6812f02b9005601783a7006e0efc1ea8015079e058c0b3806b07560edc011852d007a0eec08c80a505f6029c27e4037805e01bc1d3402f87aa012401b83c5005e0fa402e83ab002a011c1ed83cf006e0f140198531020d011e00a83cf008e0efc0248037078a00bc1f4805d0756007c05f80d1076e0eec1e68133015e0f7c1bd8056808f012401b83c5005e0fa402e83ab002a0f3c0b1804707b613d41dd80a906c20bc417383d5021209540878104808f012401b83c5005e0fa402e83ab002a064a017c037078a00cc00a83cf07aa00dc1e2804904ba011c122802f0756007c1d28157076e020c0e083db079e136c0538106808f05ec0b8811d053900be01b83c5005e01240bd817d008e06b200ac037078a05ec0b8817d04660f940a883a7035604741f48015044204ac0b08101075505861f7825704ee151a0a8c037078a0dfc1f4823302f605e40a883e507de090416c827705b60e4201bc03705f60f541f784cd076d00de1db831b07de00dc09582b2823314bc1ef403782e203e40bd8037023209041f2828502e20abc0e9403781f200dc0b08343025a0eac063812082c3059401b81610a420a5c1f7416580d605861d383ef076e0b6401c8538806f0fa407c8293050a00dc1d58161047604c41e7822702f605e40a882d907110586035817b02fa0406023830e806f0fa41db802104b204c416c814e802b0a4c142816502c2040400a8037046d091e00f835905f60bf416982e7048e) (q (ReplayFast.packedGroup 6 0x95c20e80298052064a010c0030116003628f8002801709940124003800a000c005800d00d600b411680208017000c002800b001a00140cd801580d6100a005c003000a002c006c06b07fd002e035800b04660014204840704ee0164082812108120b0405c800c801701ac002840907f600541fb80dd03e6002a00ac257000a0ea410c802d002603040c2812b002a02242034015805a00540e480fd02320232006c105018201d415d83768007004c001800d032600bc248803502ae096c0198495073a123a019c22f0252124c09080e1016a04cc033825105f6115418d8032806b00340c9802f08ea00f4249402f833612a41cd849c8043001406d8406801b063c0fb8003000a008401783ff07a2055c12d800d04fe04cc22a807f024100be1bf83a901c6058412d814d00190086017802108e900be017802b03ba060c018c02108f500be002802107f5000e0018193009600040cd84ac8007000c2108257083a00a607f8418800700a400084590006128a014c02900960054002800108120fac0ed822b02d2054c0a582f5070d00a6014802f006a071c0aa81dd02f207cc0008458805f125c22a825704fd00a605b8219005e00d40e481c703ba060c014402f892e11d412b854f05da030c2494029843e005423d84b507c202bc022808d0965001601480050142014c054817c80530664002c013000a118c0508005002600a4017826b08bd00be018822d010211aa014c013000a11b4072845f046604c2002c0a100520014009802f0922009406a852501b2139c095807901e500be0508029012600e418a802f08aa0184024814508e90126030812b02ae14e2017c029092e00bc049821901de115404a812101720bfc249402f805200e40d08474805300a403d8029009207f4002809d005e12ac23c8287093900be0fe8039018e048405c82ff08f600bc2594049805200141b1801d00f6104a014c0a100520124119819b021612aa024c219020a048405c82ff096a04140b8812080530284002809d00ca00a401c8086805300c401c8049002600a409080d3030a04ac034847f027e12ea034c0e508fa072c23b402981720bfc23d80290969019601c808701260c5401881c703920054024801300ca11441e4806880cb024c18a8031038e0724009806481430124038c01300e102760fb8024810f12b40d0847880cb005401c804900ca01a40d0845880d300c4060816702920612032c1a107d50016009800508c6014c042807b00260176000846c8097000424b4033806603c427a400581260272000c14d034604dc002800100c900f60708100805f02841a4831c80530b0405c8219003a14a41728351005201741004017815a03741a781fa802703b40348013002e014c017803d0046077c043803909d20ae419880bb05d60484184804b021e024408b4087802600f400b8023014a021c0378400814b01bc202403d81da005c029803d02ae02941a582fd066e124c282848e814b01bc07680f9002d013e15e84f6802f004c076801700da00f402780a5082d013e036841c802f01b40ac401380d203b40be8053005e02f4009804f029a03d4185813d095604840488016809f004c0378402802701a4076817d017a004c1ac830b05f60484166804e802702f4076817d00a600bc0348013045e04a4039401381da05f405e806f00d2033c2028153023e0534185832302fe004c090812b04260b340b6811c817b03b40be806f017a03b4029803d02ae03ec1a582fd066e1414076803d091d03ee07680f980a600f41ff40bd81da05f4029803d092501a603680f900d202f403784b5014a102207cc06901da02f40be84b5095a070416e84a2817b01a418f806900de02f412b81b7083a06a419484e907e502f603480ed063e05f2034c06d01da00f424b80ed007a01bc20b806907fd022e18f84ac8113088c13b824a80ff038c045407783720932031c0c100ed004e0c58012809f139405e403d810a00f4119804f06fe078c03180890956128403f84b28113006c0e583d701c6053412d817b029d018e18b8401080a0224201404f846603e4037804f003603ec25d83e707c6018a07dc01b039603ea085c1cb093903ee0d184a281b7072c200404f809e101a04fc0e9040902760a6813c807b021403d81930832108412b803d02ca1072041c1b704ae020a046c16702410216042802f0042117a042c411005f00bc042808d048a02740c4806f013e00dc28983fe813f11d41fd83c70786042c274409d8326107420b806f014a0fca046c06f013e02740468111022607c406d81df036e03ea089c4b306ba1012088c47d01ea0fea046c08d08f1027e08d8193083a076420f8413082e077c1078225070a027c1c1409d82460ffa046c49109560d742014085813a00bc0cb801500de02140468113017e07c4289840108120a240b1408d8a261012042c47908f60fec1e481f1041e00e400d808508a200d40e481c7045a059c23f808d024102760178197031201bc04e40db8a26101a04ec15f034e07c410780db013a144c200409d841e07a404e84c50a0a101a04ec1f1066a0ce4272835b0272082c09082cf05a205fc163809c81b711f41fd847701b60444262827302a1069e202849f08f60a1c259415f862e057c0f881a70356128c05784a083570d040b2833d04ae0bac25d80970811) (ReplayFast.packedGroup 5 0xeca01ec001085900e6000840c806f000422640358002111a019c001085d00c6000843a805f0004225402d80021102014c0010879009e0008436804300042194017800210d200ac0010761004e0fb800280170b1400a40038002003c0098003033610ea001c00100de10b4000801701da1104103820500d610340018445058a0b340bf809f036604ec00540038002029c2a882ed0046110412b8003018a109a00bc00103ba01ac20680170542000416282c9088a048409b80b500b5005e000844102fe09e41688217088a0054166820301d2048405a8374802b09b4095805680270004220806f031a10b2007c001087d0036004817c80170b4410b8394800b07d403b400380aa003c29940018016000400a8005000602fc25e8481012e0b8c19980288017001400180150016006c000800d0a1607741f884b701c605d4027400d800a000c0f1800c8007004c0008003000a002c00a801709b602ec00d84e906620bac1b68091009a043c01082f70a2e1202010c1170241005e00084af0006001401380cf00ea032c291400b800600040368422800b00b4002800b002e008200ac0170029008600a8021005100b60368002805300042528341096d009e00084b700021294066845a804b07cc05981fe804305dc19a401780de000e001800108dd0056000840a8027000424c400d800212ba005c0010845001600084be80070004252839b096d00060098003029a1194000839d08d500060098003000205f40298085000a119c0a6846504b608bc094846902420d0409980a3024a0cd2002c0130006000402e817c8003000c002801307f201ac0098003000a0fe4042841104b6002c22781f3000211b41bf8463036e0a7a005c01300061044042800507f20f040fb800b06fe01fc03984628017004c001805d0821000e0108005001a000c00a80530015000e0068005004a086400181df00d6005c1fb4025801a004c0318060801b0084001801300e2009c0068193005200b401782cd01ae039c012814302d603ac047811500fa067c0c880430369009601281b1006100be22b814d01ba06041b0402d81960f7403f803708f100a6006819300e6000a00bc25b002d009601b8450801b003420e825b005100860028021004a01ac20440258042014c0028013005a00bc0fb802500f2041409080ab00d60fda017c0a7000600140358405080607c40ef80b9010604840a083fa805b000c02981b7000a004c01681f7004a01e4082812100d6101404c83f6805b000c002802d03be0052016c00304ae06dc002806b080a14dc2014021804212d41cd84a2804300840fb8193063e000a010c0210842)))) (q (q (ReplayFast.packedGroup 4 0x2601a800900b1007e28f803c800f001c275401d841e00b2006c035003a0114006826b00610036006800f003a0114036803d0a4a029c00f806b00ae01840288054801b003400f802509ce003a012c01d008a007c1c082bf03fa00c40358057018e0184090802500a900760638121025a00a400f806109ce007200fc06d003d00360fb80530019007e014803f007a007c023800e803f051c00f8120808f051c286817f005a085c0b9403f828e048402f82670052007c104800e803f04ac023806300a90076007804700a90026016800900d6015c00e801f01be00a2004c06500d6015c01f801f001200c41e9805480cb01ac02b803f003e002402280950062048405c821901a100fe01f8105008900fe02281210466012413b801f0012095c09a82110059007e036803c801301ac02b805302fa003c004803f008a08cc0188029003e037c016403f807e003c020c19b006100fe00781b704ae134c194810303ae0afc06480550a6600b2003c1e903be083c0f88329065e0ccc16f833f09aa073c0e6820d041607b409381f9000e00fc02081a5056e0a640c3850f02b605bc10d827c80bb00f4283802c800300041d6405b80020eba02cc0010889015e00083f480ab0004213404d800210a2025c001085501260008442808b000421840438002) (ReplayFast.packedGroup 3 0x8740ed8004801302fc01840058036003a001c017001e066c00180090071000e00b80030062008402c8029005a015c011803b0a0a07a4281833503ba1394169819502ba0154002825f06a900860078017804a00e4035801a802b008400b8043002a001a012c01b004a00bc28f803109ae0bcc26a80b701da06740ee805c805f04dc02c4003800600d2000c02303be000402782b1005d0006058804b0002016c003804c804b01bc01e401b805a00d40f8801b04ae015c03b80288037015c01a802d003601240f881d10051006e02c80bf00ae009401c8059005a07c400d820f006213a40838331057e0bdc0844025801a)) (q (ReplayFast.packedGroup 2 0x1400e8001056a002c0de8019025e005200ec00b001d005e00580050006003401c801f001d002e00280290006003401c800b009200d40bf823d04f60e7c086823f043a0a0c154824e800b01040248003001a00e40188017000a00ac1bf800f03ba00740378021004e00dc04d8032804300a411e8396802f) (q (ReplayFast.packedGroup 1 0xccc07b400580260012000c00300120002002c0570006000405f801b0062003c0148003001a00e401d802d06ae073a000c01d0036000c0068039002e) (ReplayFast.packedGroup 0 0x6a00140078029005a000c00680390002004427580070652)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10977 : (runProg 5 (evenMask 217) (s10977,get4 s10977 0) p10977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h72 h74 h85 h88 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2044 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2046 72) 103) 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s10977 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2355 u38 38),(R (R (R Z6820 u24 24) u88 88) u99 99),(R u1 Z3 1)⟩,⟨(R u27 Z518 27),(R u121 Z2931 121),(R (R (R Z7510 u24 24) u88 88) u119 119),(R u27 Z518 27)⟩,⟨Z930,Z3388,Z930,Z930⟩,⟨(R u91 Z1388 91),(R (R Z5379 u36 36) u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩⟩,⟨⟨(R u1 Z41 1),Z2553,(R (R Z6979 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z643 u5 5),(R u121 Z2982 121),(R (R (R Z7656 u24 24) u88 88) u99 99),(R Z643 u5 5)⟩,⟨(R u21 Z1046 21),Z3572,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1552,(R (R Z5780 u36 36) u100 100),Z1552,Z1552⟩⟩,⟨⟨(R u1 Z104 1),(R Z2642 u119 119),(R (R (R (R Z7113 u24 24) u71 71) u88 88) u111 111),(R u1 Z104 1)⟩,⟨(R u74 Z702 74),Z3178,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1138,Z3663,Z1138,Z1138⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6304 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z2776 u38 38),(R (R Z7423 u24 24) u88 88),(R (R Z298 u69 69) u102 102)⟩,⟨Z733,Z3326,Z733,Z733⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3811,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2152 74),(R (R (R Z6476 u24 24) u88 88) u111 111),(R u74 Z2152 74),(R u74 Z2152 74)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R (R (R Z2379 u102 102) u109 109) u112 112),(R (R Z6826 u24 24) u88 88),(R u1 Z10 1)⟩,⟨(R u91 Z550 91),(R u121 Z2937 121),(R (R (R Z7638 u24 24) u88 88) u111 111),(R u91 Z550 91)⟩,⟨Z935,Z3446,Z935,Z935⟩,⟨(R u91 Z1424 91),Z5425,(R u91 Z1424 91),(R u91 Z1424 91)⟩⟩,⟨⟨(R u65 Z64 65),Z2570,(R (R Z7059 u71 71) u99 99),(R u65 Z64 65)⟩,⟨Z673,(R u121 (R u91 Z3038 91) 121),(R (R (R Z7673 u24 24) u88 88) u111 111),Z673⟩,⟨(R u21 (R Z1068 u5 5) 21),Z3632,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u91 Z1586 91),(R (R Z5984 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨Z141,Z2652,(R (R (R Z7117 u24 24) u71 71) u88 88),Z141⟩,⟨Z706,Z3200,Z706,Z706⟩,⟨(R (R Z1143 u85 85) u88 88),Z3670,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R Z6356 u24 24) u88 88),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z7429 u24 24) u88 88) u111 111),(R (R Z326 u5 5) u39 39)⟩,⟨(R (R Z774 u71 71) u111 111),Z3355,(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨(R u74 Z1347 74),Z3824,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2175 44),(R (R Z6482 u24 24) u88 88),(R u44 Z2175 44),(R u44 Z2175 44)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2439,(R (R Z6934 u24 24) u88 88),(R (R u1 Z18 1) u5 5)⟩,⟨Z565,(R u121 Z2942 121),(R (R Z7646 u24 24) u88 88),Z565⟩,⟨Z1005,Z3472,Z1005,Z1005⟩,⟨Z1477,(R Z5577 u120 120),Z1477,Z1477⟩⟩,⟨⟨(R u65 Z68 65),Z2581,(R (R (R Z7083 u24 24) u71 71) u88 88),(R u65 Z68 65)⟩,⟨Z680,Z3100,(R (R Z7677 u24 24) u88 88),Z680⟩,⟨(R u21 Z1102 21),Z3641,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1648,(R Z6113 u71 71),Z1648,Z1648⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z2660,(R (R Z7308 u24 24) u88 88),(R (R Z167 u8 8) u36 36)⟩,⟨Z713,Z3219,Z713,Z713⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z3743,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z6456 u24 24) u88 88),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩⟩,⟨⟨(R (R u72 (R Z400 u71 71) 72) u88 88),(R (R Z2805 u102 102) u120 120),(R (R Z7433 u24 24) u88 88),(R (R u72 (R Z400 u71 71) 72) u88 88)⟩,⟨Z830,Z3375,Z830,Z830⟩,⟨(R u91 Z1378 91),Z3868,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),(R (R (R Z6488 u24 24) u88 88) u119 119),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u44 Z2448 44),(R (R (R Z6973 u24 24) u88 88) u99 99),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u74 Z605 74),(R u57 Z2947 57),(R (R (R Z7650 u24 24) u88 88) u119 119),(R u74 Z605 74)⟩,⟨(R Z1037 u88 88),Z3517,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1499 u85 85),(R (R (R (R Z5770 u36 36) u100 100) u112 112) u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩⟩,⟨⟨(R u1 Z89 1),Z2591,(R (R (R Z7107 u24 24) u71 71) u88 88),(R u1 Z89 1)⟩,⟨Z687,(R u121 Z3132 121),(R (R (R Z7681 u24 24) u88 88) u111 111),Z687⟩,⟨Z1112,Z3647,Z1112,Z1112⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6245 u24 24) u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R u37 (R u21 Z2710 21) 37),(R (R Z7340 u24 24) u88 88),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z717,Z3265,Z717,Z717⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3750,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2093 121),(R (R Z6469 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R u74 Z507 74),Z2861,(R (R Z7506 u24 24) u88 88),(R u74 Z507 74)⟩,⟨Z883,Z3382,Z883,Z883⟩,⟨(R u91 Z1383 91),(R (R (R Z5375 u36 36) u100 100) u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2350 u38 38),(R (R Z6781 u24 24) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2374,(R (R Z6823 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u27 Z522 27),(R u121 Z2932 121),(R (R Z7511 u24 24) u88 88),(R u27 Z522 27)⟩,⟨Z931,Z3390,Z931,Z931⟩,⟨(R u91 Z1393 91),(R Z5383 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩⟩,⟨⟨(R u1 Z42 1),Z2554,(R (R (R Z6980 u24 24) u88 88) u119 119),(R u1 Z42 1)⟩,⟨(R (R Z666 u69 69) u109 109),(R u57 (R u27 Z3014 27) 57),(R (R (R Z7657 u24 24) u88 88) u99 99),(R (R Z666 u69 69) u109 109)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z3579,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u27 Z1570 27),(R (R (R Z5783 u36 36) u100 100) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z2645 u99 99) u119 119),(R (R (R Z7114 u24 24) u71 71) u88 88),(R u65 Z116 65)⟩,⟨(R u74 Z703 74),Z3193,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1139,Z3665,Z1139,Z1139⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6353 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z2777 u38 38),(R (R Z7424 u24 24) u88 88),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z739,Z3351,Z739,Z739⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3813,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2161 74),(R (R Z6477 u24 24) u88 88),(R u74 Z2161 74),(R u74 Z2161 74)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R Z2403 u39 39),(R (R (R Z6827 u24 24) u88 88) u119 119),(R u1 Z11 1)⟩,⟨(R u91 Z554 91),(R u121 Z2938 121),(R (R Z7640 u24 24) u88 88),(R u91 Z554 91)⟩,⟨(R u27 Z941 27),Z3447,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1430 91),(R Z5569 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩⟩,⟨⟨(R u65 Z65 65),Z2577,(R (R Z7063 u71 71) u111 111),(R u65 Z65 65)⟩,⟨Z674,(R u121 (R u91 Z3040 91) 121),(R (R Z7674 u24 24) u88 88),Z674⟩,⟨Z1095,Z3633,Z1095,Z1095⟩,⟨(R u91 Z1591 91),(R (R Z6054 u24 24) u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z2654,(R (R (R Z7140 u71 71) u99 99) u111 111),(R (R Z163 u8 8) u36 36)⟩,⟨Z707,Z3202,Z707,Z707⟩,⟨(R (R Z1145 u85 85) u88 88),Z3697,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6449 u24 24) u88 88),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z7430 u24 24) u88 88),(R u104 (R u72 Z392 72) 104)⟩,⟨(R (R Z775 u71 71) u111 111),Z3359,(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨(R u74 Z1350 74),Z3841,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2219 u108 108) u111 111),(R (R Z6484 u24 24) u88 88),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u44 Z2441 44),(R (R Z6947 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u44 Z583 44),(R u121 Z2943 121),(R (R (R Z7647 u24 24) u88 88) u111 111),(R u44 Z583 44)⟩,⟨(R Z1011 u24 24),Z3489,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1483,(R (R (R Z5710 u36 36) u100 100) u112 112),Z1483,Z1483⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z2583,(R (R Z7086 u71 71) u99 99),(R u74 (R u65 Z69 65) 74)⟩,⟨Z681,(R Z3102 u108 108),(R (R (R Z7678 u24 24) u88 88) u111 111),Z681⟩,⟨(R u21 Z1103 21),Z3642,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1656 u88 88),(R Z6115 u71 71),(R Z1656 u88 88),(R Z1656 u88 88)⟩⟩,⟨⟨Z247,Z2662,(R (R Z7332 u24 24) u88 88),Z247⟩,⟨(R u74 Z714 74),(R (R Z3258 u111 111) u119 119),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R (R (R Z1197 u71 71) u85 85) u88 88) u119 119),Z3746,(R (R (R (R Z1197 u71 71) u85 85) u88 88) u119 119),(R (R (R (R Z1197 u71 71) u85 85) u88 88) u119 119)⟩,⟨(R u37 Z1885 37),(R (R (R Z6457 u24 24) u88 88) u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z2821,Z7449,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3376,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1379 91),Z3881,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),(R (R Z6719 u24 24) u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z2499 57),(R (R Z6976 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R Z639 u5 5),(R u121 Z2975 121),(R (R Z7651 u24 24) u88 88),(R Z639 u5 5)⟩,⟨(R Z1038 u88 88),Z3519,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1531,(R (R (R Z5775 u36 36) u100 100) u120 120),Z1531,Z1531⟩⟩,⟨⟨(R u1 Z92 1),Z2592,(R (R (R Z7108 u24 24) u71 71) u88 88),(R u1 Z92 1)⟩,⟨Z691,(R u121 Z3138 121),(R (R Z7682 u24 24) u88 88),Z691⟩,⟨Z1113,Z3649,Z1113,Z1113⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6246 u24 24) u88 88),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R u37 (R u21 Z2716 21) 37),(R (R (R Z7341 u24 24) u88 88) u119 119),(R (R Z272 u5 5) u38 38)⟩,⟨Z724,Z3267,Z724,Z724⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3754,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),(R (R Z6470 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R u74 Z508 74),Z2864,(R (R (R Z7507 u24 24) u88 88) u111 111),(R u74 Z508 74)⟩,⟨Z906,Z3384,Z906,Z906⟩,⟨(R u91 Z1384 91),(R (R Z5376 u36 36) u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2351 u38 38),(R (R Z6794 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z2376 u102 102) u109 109) u112 112),(R (R (R Z6824 u24 24) u88 88) u111 111),(R u1 Z6 1)⟩,⟨(R u91 Z544 91),(R u121 Z2934 121),(R (R (R Z7634 u24 24) u88 88) u99 99),(R u91 Z544 91)⟩,⟨Z933,Z3441,Z933,Z933⟩,⟨(R u27 Z1402 27),(R Z5397 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩⟩,⟨⟨(R u1 Z45 1),Z2557,(R (R Z6981 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R (R Z669 u69 69) u109 109),(R u57 (R u27 Z3015 27) 57),(R (R (R (R Z7658 u24 24) u88 88) u99 99) u119 119),(R (R Z669 u69 69) u109 109)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z3613,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u27 Z1572 27),(R (R Z5907 u24 24) u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩⟩,⟨⟨(R u65 Z117 65),Z2647,(R (R (R Z7115 u24 24) u71 71) u88 88),(R u65 Z117 65)⟩,⟨(R u74 Z704 74),Z3198,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1140,Z3666,Z1140,Z1140⟩,⟨(R Z1737 u38 38),(R (R Z6354 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z2778 u38 38),(R (R (R Z7425 u24 24) u88 88) u99 99),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z753,Z3352,Z753,Z753⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3816,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u74 Z2163 74),(R (R Z6478 u24 24) u88 88),(R u74 Z2163 74),(R u74 Z2163 74)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R Z2404 u39 39),(R (R (R Z6889 u24 24) u71 71) u88 88),(R u1 Z15 1)⟩,⟨(R u91 Z555 91),(R u121 Z2940 121),(R (R Z7642 u24 24) u88 88),(R u91 Z555 91)⟩,⟨(R u91 Z971 91),Z3449,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1447,(R Z5570 u112 112),Z1447,Z1447⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),Z2579,(R (R (R Z7070 u24 24) u71 71) u88 88),(R u74 (R u65 Z66 65) 74)⟩,⟨Z675,(R u121 (R u91 Z3041 91) 121),(R (R Z7675 u24 24) u88 88),Z675⟩,⟨(R u21 Z1100 21),Z3635,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u91 Z1592 91),(R Z6105 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z2656,(R (R (R Z7165 u71 71) u111 111) u119 119),(R (R Z164 u8 8) u36 36)⟩,⟨(R u74 Z709 74),Z3204,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u21 Z1164 21),Z3729,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z6450 u24 24) u88 88),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z7431 u24 24) u88 88),(R u104 (R u72 Z394 72) 104)⟩,⟨Z777,Z3372,Z777,Z777⟩,⟨Z1355,Z3854,Z1355,Z1355⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R (R Z6485 u24 24) u88 88) u119 119),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u44 Z2442 44),(R (R Z6971 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u74 Z593 74),(R u121 Z2944 121),(R (R Z7648 u24 24) u88 88),(R u74 Z593 74)⟩,⟨Z1018,Z3491,Z1018,Z1018⟩,⟨(R Z1494 u85 85),(R Z5737 u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z2586,(R (R Z7090 u71 71) u111 111),(R u74 (R u65 Z70 65) 74)⟩,⟨Z685,(R Z3103 u108 108),(R (R (R Z7679 u24 24) u88 88) u111 111),Z685⟩,⟨(R u21 Z1104 21),Z3644,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1658 u88 88),(R (R (R Z6121 u24 24) u71 71) u88 88),(R Z1658 u88 88),(R Z1658 u88 88)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z2665,(R (R Z7333 u24 24) u88 88),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u74 Z715 74),(R Z3260 u111 111),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R (R (R Z1198 u71 71) u85 85) u88 88) u119 119),Z3747,(R (R (R (R Z1198 u71 71) u85 85) u88 88) u119 119),(R (R (R (R Z1198 u71 71) u85 85) u88 88) u119 119)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R Z6458 u24 24) u88 88) u99 99),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z2829 u39 39),(R (R Z7502 u24 24) u88 88),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u65 Z859 65),Z3378,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1380 91),(R Z5177 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),(R (R (R Z6736 u24 24) u71 71) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z2516 121),(R (R (R Z6977 u24 24) u88 88) u111 111),(R u1 Z38 1)⟩,⟨(R Z640 u5 5),(R u121 Z2976 121),(R (R (R Z7654 u24 24) u88 88) u99 99),(R Z640 u5 5)⟩,⟨(R Z1040 u88 88),Z3524,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1550,(R (R Z5776 u36 36) u100 100),Z1550,Z1550⟩⟩,⟨⟨(R u1 Z101 1),Z2600,(R (R (R (R Z7109 u24 24) u71 71) u88 88) u99 99),(R u1 Z101 1)⟩,⟨(R u74 Z698 74),(R u121 Z3144 121),(R (R (R Z7683 u24 24) u88 88) u119 119),(R u74 Z698 74)⟩,⟨Z1114,Z3651,Z1114,Z1114⟩,⟨Z1712,(R (R Z6301 u24 24) u88 88),Z1712,Z1712⟩⟩,⟨⟨(R u72 Z284 72),Z2753,(R (R Z7342 u24 24) u88 88),(R u72 Z284 72)⟩,⟨Z726,(R (R Z3314 u112 112) u120 120),Z726,Z726⟩,⟨(R u57 (R u27 Z1269 27) 57),Z3756,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2117,(R (R Z6472 u24 24) u88 88),Z2117,Z2117⟩⟩,⟨⟨(R u74 Z510 74),(R u57 Z2929 57),(R (R Z7508 u24 24) u88 88),(R u74 Z510 74)⟩,⟨Z908,Z3385,Z908,Z908⟩,⟨(R u91 Z1385 91),(R (R Z5377 u36 36) u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2353 u38 38),(R (R Z6818 u24 24) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z2377 u102 102) u109 109) u112 112),(R (R Z6825 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u91 Z548 91),(R u121 Z2935 121),(R (R Z7637 u24 24) u88 88),(R u91 Z548 91)⟩,⟨Z934,Z3443,Z934,Z934⟩,⟨(R u27 Z1404 27),(R (R Z5421 u36 36) u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z2560,(R (R (R Z7056 u24 24) u71 71) u88 88),(R u74 (R u65 Z63 65) 74)⟩,⟨Z671,(R u121 (R u91 Z3029 91) 121),(R (R (R Z7659 u24 24) u88 88) u99 99),Z671⟩,⟨(R u21 (R Z1067 u5 5) 21),Z3620,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u91 Z1580 91),(R (R Z5982 u24 24) u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨(R (R Z139 u71 71) u99 99),Z2651,(R (R (R (R Z7116 u24 24) u71 71) u88 88) u119 119),(R (R Z139 u71 71) u99 99)⟩,⟨Z705,Z3199,Z705,Z705⟩,⟨Z1141,Z3668,Z1141,Z1141⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R Z6355 u24 24) u88 88),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z2797,(R (R Z7428 u24 24) u88 88),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R Z772 u71 71) u111 111),Z3353,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3823,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2164 u108 108),(R (R Z6479 u24 24) u88 88),(R Z2164 u108 108),(R Z2164 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u44 Z2436 44),(R (R Z6920 u24 24) u88 88),(R u1 Z16 1)⟩,⟨Z560,(R u121 Z2941 121),(R (R (R Z7643 u24 24) u88 88) u99 99),Z560⟩,⟨Z989,Z3469,Z989,Z989⟩,⟨(R u21 Z1455 21),(R Z5571 u112 112),(R u21 Z1455 21),(R u21 Z1455 21)⟩⟩,⟨⟨(R u65 Z67 65),Z2580,(R (R Z7080 u71 71) u119 119),(R u65 Z67 65)⟩,⟨Z679,(R Z3099 u108 108),(R (R (R Z7676 u24 24) u88 88) u119 119),Z679⟩,⟨(R u21 Z1101 21),Z3637,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1622,(R Z6107 u71 71),Z1622,Z1622⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z2658,(R (R Z7295 u24 24) u88 88),(R (R Z166 u8 8) u36 36)⟩,⟨(R u74 Z710 74),Z3211,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1167,Z3742,Z1167,Z1167⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z6454 u24 24) u88 88),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R (R Z2804 u102 102) u117 117),(R (R (R Z7432 u24 24) u88 88) u119 119),(R u104 (R u72 Z397 72) 104)⟩,⟨(R Z799 u8 8),Z3373,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1377 27),Z3866,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R Z6486 u24 24) u88 88) u119 119),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2445,(R (R Z6972 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u74 Z602 74),(R u121 Z2945 121),(R (R Z7649 u24 24) u88 88),(R u74 Z602 74)⟩,⟨Z1029,Z3508,Z1029,Z1029⟩,⟨(R Z1495 u85 85),(R (R (R Z5769 u36 36) u100 100) u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩⟩,⟨⟨(R u65 Z71 65),Z2588,(R (R Z7093 u71 71) u119 119),(R u65 Z71 65)⟩,⟨Z686,(R u57 Z3106 57),(R (R (R (R Z7680 u24 24) u88 88) u111 111) u119 119),Z686⟩,⟨(R u21 Z1105 21),Z3645,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6122 u24 24) u71 71) u88 88),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R u37 Z2703 37),(R (R Z7337 u24 24) u88 88),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u74 Z716 74),(R (R Z3262 u111 111) u119 119),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1254,Z3749,Z1254,Z1254⟩,⟨Z2086,(R (R (R Z6460 u24 24) u88 88) u99 99),Z2086,Z2086⟩⟩,⟨⟨(R u74 Z506 74),Z2860,(R (R (R Z7503 u24 24) u88 88) u99 99),(R u74 Z506 74)⟩,⟨(R u65 Z866 65),Z3380,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1381 91),(R Z5188 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,(R (R Z6767 u24 24) u88 88),Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2541,(R (R Z6978 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R Z642 u5 5),(R u121 Z2980 121),(R (R (R (R Z7655 u24 24) u88 88) u99 99) u111 111),(R Z642 u5 5)⟩,⟨(R Z1041 u88 88),Z3525,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1551,(R (R (R Z5779 u36 36) u100 100) u120 120),Z1551,Z1551⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z2641 u99 99) u119 119),(R (R (R Z7112 u24 24) u71 71) u88 88),(R u1 Z103 1)⟩,⟨Z701,Z3158,(R (R (R Z7685 u24 24) u88 88) u119 119),Z701⟩,⟨Z1115,Z3661,Z1115,Z1115⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6302 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩⟩,⟨⟨(R u72 Z287 72),Z2760,(R (R Z7399 u24 24) u88 88),(R u72 Z287 72)⟩,⟨Z728,Z3317,Z728,Z728⟩,⟨(R u57 (R u27 Z1270 27) 57),Z3810,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2128 44),(R (R (R Z6474 u24 24) u88 88) u111 111),(R u44 Z2128 44),(R u44 Z2128 44)⟩⟩,⟨⟨(R u74 Z511 74),(R u121 Z2930 121),(R (R Z7509 u24 24) u88 88),(R u74 Z511 74)⟩,⟨Z914,Z3386,Z914,Z914⟩,⟨(R u91 Z1387 91),(R (R (R Z5378 u36 36) u100 100) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2354 u38 38),(R (R Z6819 u24 24) u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10977 ok10977)
