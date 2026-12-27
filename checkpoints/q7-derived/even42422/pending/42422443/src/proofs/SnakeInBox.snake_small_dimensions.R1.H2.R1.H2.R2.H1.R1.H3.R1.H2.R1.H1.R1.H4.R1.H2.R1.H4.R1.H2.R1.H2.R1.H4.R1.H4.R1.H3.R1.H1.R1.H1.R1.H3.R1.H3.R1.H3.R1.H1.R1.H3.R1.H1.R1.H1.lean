import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s33647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 57349) (lf 57349)) (node (lf 10773348927599370633220) (lf 131951865495580) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 96718788228421268019740704) (lf 126458871218278) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943843) (lf 1062927584633536526) (lf 16040943843) (lf 16040943843))) (node (node (lf 110511187435657) (lf 3391851) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702695) (lf 7084252369413516525592) (lf 11879702695) (lf 11879702695)) (node (lf 12175328519692063621130) (lf 11812134960) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2007267) (lf 1153051255569743952) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 878304192388087836) (lf 14429659287) (lf 14429659287)) (node (lf 16443220149) (lf 1117015863360159772) (lf 16443220149) (lf 16443220149)) (node (lf 6376054855) (lf 135804450832476) (lf 6376054855) (lf 6376054855)) (lf 9372081034554964132026)) (node (node (lf 52231030431759) (lf 1026926274868174912) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738221912093) (lf 9297969755648862617644) (lf 35738221912093) (lf 35738221912093)) (node (lf 140752589652128) (lf 120958090969136) (lf 140752589652128) (lf 140752589652128)) (lf 141304224686305))) (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 864783497096069160) (lf 7046766631) (lf 7046766631)) (node (lf 7121298999747529801888) (lf 1117015867118256212) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104396091621) (lf 87967239110688) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87420906365063) (lf 3408249) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 7822203197156533583896) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 14764703795) (lf 1695823) (lf 1695823)) (lf 8121131061)) (node (node (lf 88520954929289) (lf 1116999920575774750) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023591) (lf 131956429013022) (lf 2023591) (lf 2023591)) (node (lf 189124053729304) (lf 140746616209416) (lf 189124053729304) (lf 189124053729304)) (lf 139105067049149)) (node (node (lf 35736342749213) (lf 138551887888451) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138605) (lf 1080981569856520236) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930430971973) (lf 13153992772) (lf 59930430971973) (lf 59930430971973)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3211601) (lf 1006706695) (lf 1006706695)) (node (lf 101166882300040) (lf 131953878761530) (lf 101166882300040) (lf 101166882300040)) (node (lf 1459212463387459588) (lf 138554573062268) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 69826438324271) (lf 990888681353740336) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 792721505079378056) (lf 3178881) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 132503030849705) (lf 1080981568514342936) (lf 132503030849705) (lf 132503030849705)) (node (lf 22549241934) (lf 15973376110) (lf 22549241934) (lf 22549241934)) (lf 1040503)) (node (node (lf 120409073901723) (lf 123158389948460) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 9150449844055423057960) (lf 16711622837) (lf 16711622837)) (node (lf 1567303803656110108) (lf 9530228750) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 2089087)) (node (node (lf 123708011454623) (lf 16107962435) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592315) (lf 9297996781644673400884) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 852048) (lf 61029942616135) (lf 61029942616135)) (lf 3162395))) (node (node (node (lf 13356032135) (lf 3162463) (lf 13356032135) (lf 13356032135)) (node (lf 1351139265865973805) (lf 1035945571703898198) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 127008023044231) (lf 16577003528) (lf 127008023044231) (lf 127008023044231)) (node (lf 8855513644349823500462) (lf 1071964470836445252) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295441541) (lf 126456924602470) (lf 14295441541) (lf 14295441541)) (node (lf 8855234388183685070992) (lf 6862963500321660567580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5704933445) (lf 135801498042416) (lf 5704933445) (lf 5704933445)) (lf 140754200477880)) (node (node (lf 14832345243) (lf 1026927929504596020) (lf 14832345243) (lf 14832345243)) (node (lf 16845856923) (lf 1026943871617892392) (lf 16845856923) (lf 16845856923)) (node (lf 139103053717661) (lf 140747824168986) (lf 139103053717661) (lf 139103053717661)) (lf 70926889590849)) (node (node (lf 8265006124671490523280) (lf 138554572824700) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325179) (lf 7896161332227578953792) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 130857722298476) (lf 66527500738601) (lf 66527500738601)) (lf 3440943)))) (node (node (node (node (lf 548869) (lf 3473723) (lf 548869) (lf 548869)) (node (lf 6912598055) (lf 109961767157790) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744817) (lf 1035953272043389028) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056427) (lf 891797393983979546) (lf 2056427) (lf 2056427))) (node (node (lf 7379382255801213173892) (lf 3244397) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318524477583) (lf 7895918115857467949080) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925325) (lf 13153894451) (lf 1925325) (lf 1925325)) (lf 2023651)) (node (node (lf 14429708439) (lf 963877533110681628) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 9372062967922403770396) (lf 1515699) (lf 1515699)) (node (lf 118211661586583) (lf 84671522357256) (lf 118211661586583) (lf 118211661586583)) (lf 70926889492573)) (node (node (lf 105014166282395) (lf 1116999922857476160) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 7896071249239915102252) (lf 68723570810925) (lf 68723570810925)) (node (lf 7181475939) (lf 130853695766576) (lf 7181475939) (lf 7181475939)) (lf 141303956119745))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 131952670801960) (lf 7046832169) (lf 7046832169)) (node (lf 9445602264933327044768) (lf 1035951073959657558) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507057627309) (lf 990879885260718112) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 783713206245908614) (lf 3219847) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416605737) (lf 1008911879848329240) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465167) (lf 770099) (lf 5436465167) (lf 5436465167)) (lf 16980582645)) (node (node (lf 101715631349897) (lf 123156577148968) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 1144046257351671838) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 8117450172732132589576) (lf 6241869851) (lf 6241869851)) (lf 141304224653501)) (node (node (lf 10625612834976808796184) (lf 1035944475614822484) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472861) (lf 1117015864433901612) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 129755526299716) (lf 7852630117) (lf 7852630117)) (lf 3227913))) (node (node (node (lf 1543626759) (lf 3342673) (lf 1543626759) (lf 1543626759)) (node (lf 15772115117) (lf 1026926277821235264) (lf 15772115117) (lf 15772115117)) (node (lf 125907840344261) (lf 1144052858850623612) (lf 125907840344261) (lf 125907840344261)) (node (lf 13503584176538449985582) (lf 1062946276331290672) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1237139) (lf 107212585435160) (lf 1237139) (lf 1237139)) (node (lf 106114751766697) (lf 1117015863091724312) (lf 106114751766697) (lf 106114751766697)) (node (lf 2752593) (lf 17181892736) (lf 2752593) (lf 2752593)) (lf 2089207)) (node (node (lf 981886983818403986) (lf 1116999921515298860) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416524441) (lf 1035937876733116456) (lf 12416524441) (lf 12416524441)) (node (lf 1567320846287667228) (lf 140747018862606) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 141304358985967)) (node (node (lf 106113677893777) (lf 139653010710654) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228341807) (lf 123158725558324) (lf 4228341807) (lf 4228341807)) (node (lf 108203214755541699262988326) (lf 14764720220) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440927))) (node (node (node (lf 1188972292462395396) (lf 3318163) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812916909) (lf 125359359131748) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466154191170060422) (lf 98415418261512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141303419363565) (lf 1071965570347958342) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 810733705035399300) (lf 139651064135806) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 434227) (lf 7084360458003596869660) (lf 434227) (lf 434227)) (node (lf 7852433477) (lf 135802840137796) (lf 7852433477) (lf 7852433477)) (lf 8389615675)) (node (node (lf 121508719763613) (lf 878307492936286266) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026797) (lf 1135030262674980904) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811278492) (lf 108862389141536) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1729453183732744256)) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 9150548936441364922432) (lf 1581121) (lf 1581121)) (node (lf 1621361843598295080) (lf 693632413309550606) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3211569)))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 131951999713310) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728441) (lf 1117019164847833190) (lf 141300197728441) (lf 141300197728441)) (node (lf 1639378441399517284) (lf 84669375430682) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7379454317793767399556) (lf 3309935) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745419407) (lf 7895963151853741735960) (lf 11745419407) (lf 11745419407)) (node (lf 1794243) (lf 13288128563) (lf 1794243) (lf 1794243)) (lf 2056371)) (node (node (lf 2214797335) (lf 131954482839580) (lf 2214797335) (lf 2214797335)) (node (lf 2023609) (lf 7896071241543333707806) (lf 2023609) (lf 2023609)) (node (lf 135254360244374) (lf 107761266884616) (lf 135254360244374) (lf 135254360244374)) (lf 68727329366077)) (node (node (lf 105014032031887) (lf 117661167542358) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187757) (lf 1035937877001551916) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789603) (lf 12617121852) (lf 15369789603) (lf 15369789603)) (lf 9482770506747171569856))) (node (node (node (lf 873787397950718084) (lf 3260743) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128457) (lf 123156846215212) (lf 57727649128457) (lf 57727649128457)) (node (lf 680003) (lf 1080990368768245846) (lf 680003) (lf 680003)) (node (lf 9298240007368016167084) (lf 8117450194722365145136) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 927837191354310790) (lf 3441021) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1369129474381430828) (lf 131954818351128) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449862223) (lf 852019) (lf 7449862223) (lf 7449862223)) (lf 16980549861)) (node (node (lf 85231410240267290920763402) (lf 131952670171176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543129) (lf 1080958479843557416) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 84671925010446) (lf 16846135515) (lf 16846135515)) (lf 139104664395965)) (node (node (lf 88521357631641) (lf 1035945575126450262) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905906333) (lf 9372062976718496792620) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099008066820260036) (lf 120959567364166) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3227993) (lf 9597689991) (lf 9597689991)) (node (lf 128655344124076) (lf 117661167124566) (lf 128655344124076) (lf 128655344124076)) (node (lf 8412634141899923931268) (lf 9372063007504822370404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203907735783) (lf 8781532987974186729532) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161240211) (lf 94567664214060) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 9372062965723380514840) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 98415820914702) (lf 14698586323) (lf 14698586323)) (lf 8121131113)) (node (node (lf 51129505521691) (lf 123156979802158) (lf 51129505521691) (lf 51129505521691)) (node (lf 11584834534455804051482) (lf 1144024267790204968) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103053766869) (lf 107762474844186) (lf 139103053766869) (lf 139103053766869)) (lf 9445881521099734106302)) (node (node (lf 123705863905425) (lf 1135032463510175844) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341871) (lf 1144046258828066868) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365720846534) (lf 140752253354076) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277089))) (node (node (node (lf 84122371432583) (lf 3359079) (lf 84122371432583) (lf 84122371432583)) (node (lf 34637904994319) (lf 138553498665084) (lf 34637904994319) (lf 34637904994319)) (node (lf 110514207752328) (lf 16577052686) (lf 110514207752328) (lf 110514207752328)) (node (lf 140753663541484) (lf 1062970465587003472) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 954862087519223940) (lf 123155503054859) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1482931) (lf 1080969474154692636) (lf 1482931) (lf 1482931)) (node (lf 134705007206597) (lf 108863664291910) (lf 134705007206597) (lf 134705007206597)) (lf 17114833147)) (node (node (lf 18144022454287) (lf 1116999922454822970) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504349) (lf 1117024660258488360) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 10738270240) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002305)) (node (node (lf 6778363945) (lf 123155504037912) (lf 6778363945) (lf 6778363945)) (node (lf 70922862567473) (lf 1144037463540351040) (lf 70922862567473) (lf 70922862567473)) (node (lf 8255283307) (lf 7231970431693979353102) (lf 8255283307) (lf 8255283307)) (lf 3375413)))) (node (node (node (node (lf 548899) (lf 3473729) (lf 548899) (lf 548899)) (node (lf 15503515783) (lf 774711504548495400) (lf 15503515783) (lf 15503515783)) (node (lf 106115288670369) (lf 1135043458961997944) (lf 106115288670369) (lf 106115288670369)) (node (lf 1639378441399468076) (lf 8117450185926272122912) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9961593097067773902854) (lf 3424627) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040452239) (lf 7822194189957278826520) (lf 16040452239) (lf 16040452239)) (node (lf 14832738501) (lf 655411) (lf 14832738501) (lf 14832738501)) (lf 9224480056518695862450)) (node (node (lf 3825410057) (lf 878307491057238046) (lf 3825410057) (lf 3825410057)) (node (lf 1564839) (lf 9150539910550412492830) (lf 1564839) (lf 1564839)) (node (lf 8120868889) (lf 9127575560) (lf 8120868889) (lf 8120868889)) (lf 114852675792889672658288700)) (node (node (lf 855771900802154638) (lf 126457260564582) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103916399665309) (lf 1080980470344876076) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 129754989428796) (lf 1876069) (lf 1876069)) (lf 3162371))) (node (node (node (lf 1122437) (lf 3195211) (lf 1122437) (lf 1122437)) (node (lf 101166882300070) (lf 131953073455150) (lf 101166882300070) (lf 101166882300070)) (node (lf 1728707) (lf 131956697989220) (lf 1728707) (lf 1728707)) (node (lf 9298240007367613317292) (lf 990888681219424304) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 97317584773257) (lf 3408255) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524526737) (lf 1080980469002698776) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893165199) (lf 15838576691) (lf 13893165199) (lf 13893165199)) (lf 16443547829)) (node (node (lf 85232590957989897410068490) (lf 1144021519011135528) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639513) (lf 7822284270745919422504) (lf 8120639513) (lf 8120639513)) (node (lf 1126020867820241050) (lf 107761669537806) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 9445872513900345000124)) (node (node (lf 106113677910169) (lf 1117010368419266646) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401632412) (lf 1080989266572247086) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008066820260036) (lf 130855172161606) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293455))) (node (node (node (lf 10134610055) (lf 3244381) (lf 10134610055) (lf 10134610055)) (node (lf 4094042157) (lf 136352864796792) (lf 4094042157) (lf 4094042157)) (node (lf 12027736550504854511682) (lf 1144052859924365436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407411994799) (lf 990899677141106756) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295670931) (lf 13423370384) (lf 14295670931) (lf 14295670931)) (node (lf 132503030800529) (lf 900812294920142876) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698569875) (lf 87968916832288) (lf 14698569875) (lf 14698569875)) (lf 140754200477940)) (node (node (lf 10805813403) (lf 1135014320159031342) (lf 10805813403) (lf 10805813403)) (node (lf 105016045559963) (lf 1008923975550156840) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218709) (lf 10335535130) (lf 139103322218709) (lf 139103322218709)) (lf 2105473)) (node (node (lf 8264866511433774596240) (lf 1135033563021803622) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575583) (lf 131956429242426) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 17180917854) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309861))) (node (node (node (lf 92918464454789) (lf 3178857) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142112670088899641358) (lf 136355549151352) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 745551) (lf 12013797408) (lf 745551) (lf 745551)) (node (lf 140753663525040) (lf 130849266450512) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5838675991) (lf 131954482806808) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 123158725361692) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 1153057307581481030) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114816747)) (node (node (lf 52229017165839) (lf 954870336271843392) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860061) (lf 6862999537914772619308) (lf 68723570860061) (lf 68723570860061)) (node (lf 12913288357382309134366) (lf 103365904662576) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 141304358904001)) (node (node (lf 10773348927599370633250) (lf 837755302262030364) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 96716463925156082222497824) (lf 1144046259633373248) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040960235) (lf 8707754993589701623822) (lf 16040960235) (lf 16040960235)) (lf 3359031))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 756691608480841758) (lf 1368103) (lf 1368103)) (node (lf 96718788228420168508112928) (lf 16107962568) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16846282987) (lf 792718202181648410) (lf 16846282987) (lf 16846282987))) (node (node (lf 110512261177481) (lf 3441003) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819243183) (lf 7822122132363240767512) (lf 12819243183) (lf 12819243183)) (node (lf 1695949) (lf 16577331248) (lf 1695949) (lf 1695949)) (node (lf 2007251) (lf 1153052355081388112) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 878307490923020316) (lf 10671546515) (lf 10671546515)) (node (lf 1098981675520925874) (lf 1144037461124431900) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376054807) (lf 135805524607080) (lf 6376054807) (lf 6376054807)) (lf 2072701)) (node (node (lf 86441664369572614550798358) (lf 1026927930309902400) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311917) (lf 7084387488397454164012) (lf 68723839311917) (lf 68723839311917)) (node (lf 17181712544) (lf 11811930160) (lf 17181712544) (lf 17181712544)) (lf 141304224686273))) (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 109962438246440) (lf 57727649128487) (lf 57727649128487)) (node (lf 9445602264933595545776) (lf 1117024663211278420) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507057823917) (lf 87967910199328) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189365801) (lf 7895990173451506008088) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465223) (lf 14765416540) (lf 5436465223) (lf 5436465223)) (lf 8389566549)) (node (node (lf 10805780617) (lf 878296496611885096) (lf 10805780617) (lf 10805780617)) (node (lf 2023575) (lf 1117015863494377502) (lf 2023575) (lf 2023575)) (node (lf 1794139) (lf 639585920185647112) (lf 1794139) (lf 1794139)) (lf 141304224719085)) (node (node (lf 35736342749209) (lf 138551888470140) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472885) (lf 9150548925446248644652) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315726437) (lf 120959433146436) (lf 7315726437) (lf 7315726437)) (lf 3383707))) (node (node (node (lf 1543577607) (lf 3244369) (lf 1543577607) (lf 1543577607)) (node (lf 11745468579) (lf 954868683783176256) (lf 11745468579) (lf 11745468579)) (node (lf 1459221259480481796) (lf 139654084690046) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 69826438291503) (lf 990888682024828976) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96767761850504) (lf 3211649) (lf 96767761850504) (lf 96767761850504)) (node (lf 106114751783057) (lf 9298122867041077215256) (lf 106114751783057) (lf 106114751783057)) (node (lf 22549241934) (lf 15972884590) (lf 22549241934) (lf 22549241934)) (lf 974951)) (node (node (lf 837756402579759250) (lf 1026927928967725100) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526441) (lf 963880282695057448) (lf 12953526441) (lf 12953526441)) (node (lf 12839492372788973043740) (lf 9530310670) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023726687)) (node (node (lf 88521223381137) (lf 16107962563) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362592303) (lf 1008911881727377460) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616103) (lf 15838576720) (lf 61029942616103) (lf 61029942616103)) (lf 3195163))) (node (node (node (lf 7305658333200028598407) (lf 3211615) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12685025453) (lf 131955757809750) (lf 12685025453) (lf 12685025453)) (node (lf 8486466157489772093634) (lf 806222407751811080) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9372026984762365821102) (lf 990900775847329862) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295670937) (lf 16107724944) (lf 14295670937) (lf 14295670937)) (node (lf 8855301943827497320592) (lf 7084324429206577840156) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 51132995625029) (lf 1112497972765573188) (lf 51132995625029) (lf 51132995625029)) (lf 2056315)) (node (node (lf 121508719730843) (lf 131954483036212) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 1035951070872649768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811344076) (lf 96767761055776) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 1729453183866994808)) (node (node (lf 1335331) (lf 139654084452478) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 1008922877649125440) (lf 12819226783) (lf 12819226783)) (node (lf 1621361843598311524) (lf 140753327095916) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3457327)))) (node (node (node (node (lf 90119) (lf 3506491) (lf 90119) (lf 90119)) (node (lf 11342766243) (lf 954849992085504030) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744801) (lf 131956697792612) (lf 141300197744801) (lf 141300197744801)) (node (lf 1941613) (lf 84668704227354) (lf 1941613) (lf 1941613))) (node (node (lf 7379454313395251101828) (lf 3260781) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015240155279) (lf 1080950782188306456) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695939) (lf 13154803780) (lf 1695939) (lf 1695939)) (lf 2023603)) (node (node (lf 14429642887) (lf 123155771523083) (lf 14429642887) (lf 14429642887)) (node (lf 1564857) (lf 8412471989217083588638) (lf 1564857) (lf 1564857)) (node (lf 135254360342726) (lf 87970057289736) (lf 135254360342726) (lf 135254360342726)) (lf 70926889492541)) (node (node (lf 88521357582479) (lf 1135014321366990912) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570745373) (lf 1008911881190506540) (lf 68723570745373) (lf 68723570745373)) (node (lf 106993846205060452603936802) (lf 140749300564016) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141303419248833))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 3825541129) (lf 1116985076229275688) (lf 3825541129) (lf 3825541129)) (node (lf 9445602263833815416992) (lf 131956429471830) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127590573) (lf 990879885931806752) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927828394321764486) (lf 3375485) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11215908654132681343016) (lf 1080969473886257176) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6375989319) (lf 1466462) (lf 6375989319) (lf 6375989319)) (lf 16712114405)) (node (node (lf 828750302635278472) (lf 123158389915688) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639449) (lf 7084324435803647606824) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 74773770665992) (lf 8255168603) (lf 8255168603)) (lf 141304224522429)) (node (node (lf 1297071879269629980) (lf 1117009268907638868) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 103915996946589) (lf 1135030262943416364) (lf 103915996946589) (lf 103915996946589)) (node (lf 7315693637) (lf 130855037943876) (lf 7315693637) (lf 7315693637)) (lf 3260681))) (node (node (node (lf 4764852231) (lf 3162451) (lf 4764852231) (lf 4764852231)) (node (lf 12550791331) (lf 131954281414720) (lf 12550791331) (lf 12550791331)) (node (lf 125908377215173) (lf 1080990369707769956) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503584176538181550126) (lf 7305793462074738245692) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269907) (lf 107212853870620) (lf 1269907) (lf 1269907)) (node (lf 97318390276241) (lf 1080989265095852056) (lf 97318390276241) (lf 97318390276241)) (node (lf 5839167571) (lf 882803942785318926) (lf 5839167571) (lf 5839167571)) (lf 2023655)) (node (node (lf 981886983952621714) (lf 1135014320024813612) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622825) (lf 131954818482216) (lf 16711622825) (lf 16711622825)) (node (lf 123709890978005) (lf 87971265249306) (lf 123709890978005) (lf 123709890978005)) (lf 141304358985919)) (node (node (lf 123705863938193) (lf 1035953271707844708) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228341791) (lf 9298113875234985246772) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563297027211302) (lf 14764802140) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178785))) (node (node (node (lf 9740061028098481635332) (lf 3342687) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129754989985965) (lf 126458870759526) (lf 129754989985965) (lf 129754989985965)) (node (lf 8486466157489704943750) (lf 9529876494) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192107185) (lf 1153030364848586822) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954848893111255172) (lf 878287699444989976) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 483379) (lf 7084387479601361141788) (lf 483379) (lf 483379)) (node (lf 121510330785989) (lf 135802840219716) (lf 121510330785989) (lf 121510330785989)) (lf 8523833451)) (node (node (lf 14832607389) (lf 109964250529850) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026781) (lf 1144037461929738280) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298154428528259072156) (lf 10738073632) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304359002361)) (node (node (lf 1859747) (lf 711652313672171544) (lf 1859747) (lf 1859747)) (node (lf 35738356162593) (lf 131956429291584) (lf 35738356162593) (lf 35738356162593)) (node (lf 1925227) (lf 7231844330904412749838) (lf 1925227) (lf 1925227)) (lf 3244337)))) (node (node (node (node (lf 286731) (lf 3375425) (lf 286731) (lf 286731)) (node (lf 11745419427) (lf 1116979578671136798) (lf 11745419427) (lf 11745419427)) (node (lf 106115557105825) (lf 136355549610104) (lf 106115557105825) (lf 106115557105825)) (node (lf 1639370194860933164) (lf 7231916398394055458848) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 122891) (lf 3482023) (lf 122891) (lf 122891)) (node (lf 16040452263) (lf 1008898685708599320) (lf 16040452263) (lf 16040452263)) (node (lf 1925315) (lf 13289021510) (lf 1925315) (lf 1925315)) (lf 1859795)) (node (node (lf 1677910025) (lf 1116999920441557020) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 1080969474288910366) (lf 1564851) (lf 1564851)) (node (lf 8120885333) (lf 108860778528776) (lf 8120885333) (lf 8120885333)) (lf 68726792364093)) (node (node (lf 720663361889681550) (lf 15034024003) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 106115557187741) (lf 1117002670294368300) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772475619) (lf 120958896275516) (lf 15772475619) (lf 15772475619)) (lf 9482770506746634698944))) (node (node (node (lf 73733) (lf 3293511) (lf 73733) (lf 73733)) (node (lf 97318121824393) (lf 131952939237420) (lf 97318121824393) (lf 97318121824393)) (node (lf 811075) (lf 9150621006130030886998) (lf 811075) (lf 811075)) (node (lf 8855504637150434525356) (lf 8707746005082144538672) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520417992841) (lf 3539325) (lf 88520417992841) (lf 88520417992841)) (node (lf 1369129474381430824) (lf 7896161310237346398232) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6375989263) (lf 1466472) (lf 6375989263) (lf 6375989263)) (lf 16980549845)) (node (node (lf 85232590831888008332066826) (lf 131954482937896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 9150359772062875484200) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 87970459942926) (lf 14832853147) (lf 14832853147)) (lf 139104127525053)) (node (node (lf 88521357631633) (lf 131955757334539) (lf 88521357631633) (lf 88521357631633)) (node (lf 7084401006900703232156) (lf 9150422825756193669166) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134156258156770) (lf 13288325190) (lf 134156258156770) (lf 134156258156770)) (lf 3211535))) (node (node (node (lf 10134560903) (lf 3277145) (lf 10134560903) (lf 10134560903)) (node (lf 128655344107682) (lf 15034024080) (lf 128655344107682) (lf 128655344107682)) (node (lf 8412670170696942895236) (lf 1117024664419237990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507192058031) (lf 9445615774628938547260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537345171) (lf 107214061830190) (lf 10537345171) (lf 10537345171)) (node (lf 132503030833297) (lf 1008893188418813980) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 98416626106394) (lf 14295916691) (lf 14295916691)) (lf 8658034793)) (node (node (lf 51131384569883) (lf 123158389964846) (lf 51131384569883) (lf 51131384569883)) (node (lf 11585104751533025091634) (lf 7896161319033439420456) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 121510733455517) (lf 108861986488346) (lf 121510733455517) (lf 121510733455517)) (lf 1153061709118619838)) (node (node (lf 123708011454617) (lf 1144039662764933220) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 1008911882130030650) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846502) (lf 852062) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326241))) (node (node (node (lf 110510650499207) (lf 3408231) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026184060943) (lf 139653010292862) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514207752328) (lf 12013748250) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507124990128) (lf 1071977664975962192) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 954862087519273092) (lf 123155503407128) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1532083) (lf 9150449837458353291292) (lf 1532083) (lf 1532083)) (node (lf 14832804037) (lf 135802974240838) (lf 14832804037) (lf 14832804037)) (lf 16980599019)) (node (node (lf 34636831121435) (lf 1135014320964337722) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860085) (lf 1144046258022760488) (lf 68723570860085) (lf 68723570860085)) (node (lf 12913288357382577635406) (lf 129753110380576) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 141304358969585)) (node (node (lf 6778429481) (lf 1035911486843437080) (lf 6778429481) (lf 6778429481)) (node (lf 70922862567457) (lf 1080990367291850816) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449960547) (lf 882783598598979598) (lf 7449960547) (lf 7449960547)) (lf 3391797)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 783718703803252776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695665) (lf 1008923978502946900) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507057873125) (lf 882793494203629600) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 9961593105863866925062) (lf 3539315) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 7895981166252251250712) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480325) (lf 1466448) (lf 15906480325) (lf 15906480325)) (lf 2007157)) (node (node (lf 10330428900450345598984) (lf 109964250300446) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564823) (lf 1080981568916996126) (lf 1564823) (lf 1564823)) (node (lf 189124053745748) (lf 9127657480) (lf 189124053745748) (lf 189124053745748)) (lf 141304224768237)) (node (node (lf 855771350710796430) (lf 16107765827) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021045) (lf 9150539918246993887276) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047258211) (lf 130854501072956) (lf 7047258211) (lf 7047258211)) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 96768366002312) (lf 864790094165835828) (lf 96768366002312) (lf 96768366002312)) (node (lf 1859779) (lf 1117018066946818148) (lf 1859779) (lf 1859779)) (node (lf 1957999) (lf 96763332132912) (lf 1957999) (lf 1957999))) (node (node (lf 87970662170760) (lf 3441023) (lf 87970662170760) (lf 87970662170760)) (node (lf 132503030849709) (lf 9298113859841822457880) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714383) (lf 15839158380) (lf 16040714383) (lf 16040714383)) (lf 16443416757)) (node (node (lf 102815008792731) (lf 878300894926897196) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 7896071247040891846696) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 108861181181966) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212)) (node (node (lf 123705863954585) (lf 125359359549540) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298010295745849426076) (lf 9372062977818008420398) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134156258156740) (lf 140750776959046) (lf 134156258156740) (lf 134156258156740)) (lf 3326223))) (node (node (node (lf 11208351879) (lf 3277149) (lf 11208351879) (lf 11208351879)) (node (lf 7315267629) (lf 139651399680126) (lf 7315267629) (lf 7315267629)) (node (lf 12027664488512300269574) (lf 9127223304) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140203773452463) (lf 8707854102468317904964) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537345157) (lf 15033565251) (lf 10537345157) (lf 10537345157)) (node (lf 132504104607889) (lf 1008898685977034780) (lf 132504104607889) (lf 132504104607889)) (node (lf 8043744303020015894674) (lf 135800424103968) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153058410315284664)) (node (node (lf 103914654638235) (lf 878307492533633076) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107355) (lf 8486466136592473571368) (lf 12685107355) (lf 12685107355)) (node (lf 123709890928797) (lf 10335617050) (lf 123709890928797) (lf 123709890928797)) (lf 70927023841401)) (node (node (lf 8265006124671624773784) (lf 1144040762276560998) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 1135030263882940474) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 15838576744) (lf 66527500755045) (lf 66527500755045)) (lf 3375405))) (node (node (node (lf 110510650499205) (lf 3211625) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567662002214) (lf 138554572406908) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 876623) (lf 16577200160) (lf 876623) (lf 876623)) (node (lf 111830139851395718072385586) (lf 140746079060048) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838725143) (lf 1116999920173121560) (lf 5838725143) (lf 5838725143)) (node (lf 7852204085) (lf 8486466129995403804700) (lf 7852204085) (lf 7852204085)) (node (lf 1761367) (lf 12013256784) (lf 1761367) (lf 1761367)) (lf 17114816731)) (node (node (lf 52228882915343) (lf 963877535526600768) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977645) (lf 7084360466799689891884) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345474209) (lf 107763951239216) (lf 141302345474209) (lf 141302345474209)) (lf 141304358772929)) (node (node (lf 10773348923201055637508) (lf 864776900026302492) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 96718788228421268288241712) (lf 123159665246294) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906726115) (lf 8781541969884674048014) (lf 15906726115) (lf 15906726115)) (lf 3408183))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 3154452519) (lf 774706006990356510) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421857) (lf 136354475868280) (lf 106115691421857) (lf 106115691421857)) (node (lf 1958123) (lf 7231970438291049119770) (lf 1958123) (lf 1958123))) (node (node (lf 110512261243017) (lf 3178861) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702671) (lf 1008892088638734360) (lf 11879702671) (lf 11879702671)) (node (lf 1679555) (lf 12617932860) (lf 1679555) (lf 1679555)) (node (lf 2007219) (lf 129749620686942) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 109964250284060) (lf 14429642899) (lf 14429642899)) (node (lf 516153) (lf 1080989265364287516) (lf 516153) (lf 516153)) (node (lf 5839052823) (lf 135805658841192) (lf 5839052823) (lf 5839052823)) (lf 68727732019293)) (node (node (lf 88521357615255) (lf 1035935129564659776) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311901) (lf 9297996777246626889772) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589652128) (lf 11812012080) (lf 140752589652128) (lf 140752589652128)) (lf 141303956250849))) (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 963862688898400296) (lf 3825606697) (lf 3825606697)) (node (lf 9445602264933595545760) (lf 9372062998708729348180) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104396091597) (lf 1071944679627030560) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113810124972175) (lf 3539321) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416622125) (lf 9150368770466037219352) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005711) (lf 14764925020) (lf 6376005711) (lf 6376005711)) (lf 8389566517)) (node (node (lf 12416458905) (lf 878307491728326696) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361316282518) (lf 1144037461258649630) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376104027) (lf 693629115714191368) (lf 6376104027) (lf 6376104027)) (lf 141304224719069)) (node (node (lf 35736342732825) (lf 139651400097918) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557073053) (lf 1035951071141085228) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852597349) (lf 13154107460) (lf 7852597349) (lf 7852597349)) (lf 3178761))) (node (node (node (lf 2617319431) (lf 3260753) (lf 2617319431) (lf 2617319431)) (node (lf 12550791341) (lf 963875883037933632) (lf 12550791341) (lf 12550791341)) (node (lf 11953940565910645915652) (lf 1135043460572610680) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503584176538450182222) (lf 8781641067768174051376) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1204243) (lf 3277185) (lf 1204243) (lf 1204243)) (node (lf 132504104607919) (lf 9371909843336049639448) (lf 132504104607919) (lf 132504104607919)) (node (lf 22549241934) (lf 16577839214) (lf 22549241934) (lf 22549241934)) (lf 974935)) (node (node (lf 981871590655615122) (lf 1035935128222482476) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526425) (lf 123158725460008) (lf 12953526425) (lf 12953526425)) (node (lf 1567320846287716380) (lf 129751902421006) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 115457138711704186634747966)) (node (node (lf 106113677893785) (lf 136354475827320) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592287) (lf 1080969475765305396) (lf 4362592287) (lf 4362592287)) (node (lf 57731273252903) (lf 15972810832) (lf 57731273252903) (lf 57731273252903)) (lf 3244315))) (node (node (node (lf 1122313) (lf 3244383) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 1117010364996714582) (lf 15906250925) (lf 15906250925)) (node (lf 7896134315035445444742) (lf 806229004821676040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9372026984762097385646) (lf 108857960038470) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14295670941) (lf 136352529252472) (lf 14295670941) (lf 14295670941)) (node (lf 8855301943827497287824) (lf 1008901984511967260) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6241820741) (lf 107764152664132) (lf 6241820741) (lf 6241820741)) (lf 8523849851)) (node (node (lf 12684894365) (lf 1116999922052169780) (lf 12684894365) (lf 12684894365)) (node (lf 1548349) (lf 131956429094952) (lf 1548349) (lf 1548349)) (node (lf 8265136760400524181660) (lf 103364830920736) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1729453183866994752)) (node (node (lf 319523) (lf 1135043458626453624) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 1008923977160769600) (lf 17114325167) (lf 17114325167)) (node (lf 1621353597059760168) (lf 140753461313646) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3522863)))) (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 123155906691102) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 1117018065336205412) (lf 106115557171377) (lf 106115557171377)) (node (lf 68726792478821) (lf 84669375315994) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7379454317793297612932) (lf 3309933) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458762415) (lf 9150296712871999160344) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794255) (lf 13154312260) (lf 1794255) (lf 1794255)) (lf 2056419)) (node (node (lf 7895918115861830975622) (lf 123155771842588) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515687) (lf 1080956280149180446) (lf 1515687) (lf 1515687)) (node (lf 135254360342678) (lf 96766150443016) (lf 135254360342678) (lf 135254360342678)) (lf 70926889361469)) (node (node (lf 105014166282383) (lf 1144021520621748288) (lf 105014166282383) (lf 105014166282383)) (node (lf 95507501207548606221221916) (lf 9298023798844391161900) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15504023779) (lf 107764756545596) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171700960))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 1134999474738790440) (lf 7046897705) (lf 7046897705)) (node (lf 565315) (lf 1117015867252473942) (lf 565315) (lf 565315)) (node (lf 139104127393965) (lf 1071944679627227168) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 927837190414786694) (lf 3391869) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11215908654132681343016) (lf 123158725328920) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449731143) (lf 974942) (lf 7449731143) (lf 7449731143)) (lf 16712114389)) (node (node (lf 1269787) (lf 1026927928699289640) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 900814494748737576) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 1062924286098653192) (lf 6376087579) (lf 6376087579)) (lf 139104664527069)) (node (node (lf 1297071879269629976) (lf 123159664312331) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 139100905971885) (lf 1080989266438029356) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681093) (lf 140750642741316) (lf 130307497681093) (lf 130307497681093)) (lf 3293449))) (node (node (node (lf 4764917767) (lf 3424599) (lf 4764917767) (lf 4764917767)) (node (lf 102266259734690) (lf 1116998270368809024) (lf 102266259734690) (lf 102266259734690)) (node (lf 8412670172896167502018) (lf 1117024664285020260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140203907735787) (lf 8117450201319434911804) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1728659) (lf 107212988088350) (lf 1728659) (lf 1728659)) (node (lf 132503030833321) (lf 1117024659184746520) (lf 132503030833321) (lf 132503030833321)) (node (lf 102157552558725185994768402) (lf 98415820800014) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2023639)) (node (node (lf 1286173) (lf 878307492130979886) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 1117002670025932840) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218715) (lf 96767358402586) (lf 139103322218715) (lf 139103322218715)) (lf 141304358887615)) (node (node (lf 123708011454621) (lf 131956697751652) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341883) (lf 131956429193268) (lf 8523341883) (lf 8523341883)) (node (lf 131407143526599) (lf 129757136912476) (lf 131407143526599) (lf 131407143526599)) (lf 3211553))) (node (node (node (lf 1188972293469052934) (lf 3514795) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1433647) (lf 16107962512) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 12013649934) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303419363505) (lf 1071965570348073030) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 954862087519273106) (lf 878307490654584856) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 417827) (lf 7896071240443822080028) (lf 417827) (lf 417827)) (node (lf 14832804051) (lf 1071964475467087940) (lf 14832804051) (lf 14832804051)) (lf 8523833435)) (node (node (lf 990895282853224602) (lf 123158390063162) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311931) (lf 1080989266169593896) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976408625308) (lf 120957017227296) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304359002353)) (node (node (lf 6778331171) (lf 756688309945958424) (lf 6778331171) (lf 6778331171)) (node (lf 35738222010417) (lf 1117015865776078912) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449976939) (lf 720654011073822734) (lf 7449976939) (lf 7449976939)) (lf 3260721)))) (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 1134993977180651550) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728433) (lf 138554572865660) (lf 141300197728433) (lf 141300197728433)) (node (lf 1639378441399517228) (lf 792721500716531744) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 12819226767) (lf 1080956279746527256) (lf 12819226767) (lf 12819226767)) (node (lf 1925339) (lf 13288529990) (lf 1925339) (lf 1925339)) (lf 1859763)) (node (node (lf 2214797321) (lf 1135014318951071772) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 123158725378078) (lf 1466535) (lf 1466535)) (node (lf 5839167513) (lf 9127460872) (lf 5839167513) (lf 5839167513)) (lf 114852675792889672658419804)) (node (node (lf 855771900802187414) (lf 15034024131) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139101174472891) (lf 1144024268058640428) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007331) (lf 12617236540) (lf 15504007331) (lf 15504007331)) (lf 9482770504547611443392))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222793) (lf 1116987275252531244) (lf 101716705222793) (lf 101716705222793)) (node (lf 1614019) (lf 1117024663345496150) (lf 1614019) (lf 1614019)) (node (lf 9298240007368015970476) (lf 891809488611885104) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 97316511015049) (lf 3359103) (lf 97316511015049) (lf 97316511015049)) (node (lf 1369129474381414440) (lf 1008922874964770840) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7449731087) (lf 974952) (lf 7449731087) (lf 7449731087)) (lf 16980549813)) (node (node (lf 85232590957989897477251082) (lf 1116999921246863400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825541145) (lf 1008901985317273640) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 96766553096206) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131228)) (node (node (lf 123705863954589) (lf 131955757334595) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697964) (lf 1008911881324724270) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 129757741859012) (lf 13288407110) (lf 129757741859012) (lf 129757741859012)) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3178845) (lf 11208302727) (lf 11208302727)) (node (lf 128655344124066) (lf 126457260146790) (lf 128655344124066) (lf 128655344124066)) (node (lf 8412670172895966150788) (lf 1135043461646352504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203907735759) (lf 891820485338775620) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295441555) (lf 107214867136570) (lf 14295441555) (lf 14295441555)) (node (lf 106114751733905) (lf 9371657643955939688476) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698602707) (lf 135800021450778) (lf 14698602707) (lf 14698602707)) (lf 8121032761)) (node (node (lf 51131384602653) (lf 131954482987054) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 1008922876038512680) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 10335420442) (lf 139103053766813) (lf 139103053766813)) (lf 1153061708850118846)) (node (node (lf 123708011454609) (lf 131956831969382) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575611) (lf 1080969476167958586) (lf 12953575611) (lf 12953575611)) (node (lf 1108012517094375590) (lf 15838576734) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3195173))) (node (node (node (lf 110511187370119) (lf 3457383) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 131956697333860) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490503816) (lf 16577151002) (lf 13490503816) (lf 13490503816)) (node (lf 1153054011731837104) (lf 1153042459476590672) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1237015) (lf 123158389784600) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 954873082634993692) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 135802974355526) (lf 16443482325) (lf 16443482325)) (lf 16980599003)) (node (node (lf 52229017165851) (lf 109964048228416) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064438813) (lf 900815594528817196) (lf 33539064438813) (lf 33539064438813)) (node (lf 12913148743045081579550) (lf 130852622024736) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 141304358969537)) (node (node (lf 6778429485) (lf 131951597060120) (lf 6778429485) (lf 6778429485)) (node (lf 70922862534705) (lf 1117024661869101120) (lf 70922862534705) (lf 70922862534705)) (node (lf 8255299691) (lf 891790796914212878) (lf 8255299691) (lf 8255299691)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 810740301567524904) (lf 1384489) (lf 1384489)) (node (lf 141300197695649) (lf 1080981572540874836) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104396091627) (lf 8707745996286051516448) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961593105864873598986) (lf 3252619) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131404458745999) (lf 1080958478769815576) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906611405) (lf 974928) (lf 15906611405) (lf 15906611405)) (lf 8389599349)) (node (node (lf 10805780631) (lf 123158389833758) (lf 10805780631) (lf 10805780631)) (node (lf 2023615) (lf 9150548917749667250206) (lf 2023615) (lf 2023615)) (node (lf 189121772027928) (lf 129751499767816) (lf 189121772027928) (lf 189121772027928)) (lf 139105067180253)) (node (node (lf 1318945) (lf 16107765955) (lf 1318945) (lf 1318945)) (node (lf 103916399599773) (lf 1008923975818592300) (lf 103916399599773) (lf 103916399599773)) (node (lf 6778806341) (lf 140750105870396) (lf 6778806341) (lf 6778806341)) (lf 3318163))) (node (node (node (lf 1613957) (lf 3293515) (lf 1613957) (lf 1613957)) (node (lf 101166412513416) (lf 864793392700719162) (lf 101166412513416) (lf 101166412513416)) (node (lf 1613893) (lf 131956832206950) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 96764003221552) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 96766755192968) (lf 3473791) (lf 96766755192968) (lf 96766755192968)) (node (lf 106114751783081) (lf 9371900836136794882072) (lf 106114751783081) (lf 106114751783081)) (node (lf 130855776862350) (lf 15838666860) (lf 130855776862350) (lf 130855776862350)) (lf 9298276040562678857908)) (node (node (lf 120407194837147) (lf 878307491996762156) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622761) (lf 1008911880922071080) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556701) (lf 9530114062) (lf 68725718556701) (lf 68725718556701)) (lf 9335178535360133824700)) (node (node (lf 106113677910161) (lf 126458871177318) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808193998979228) (lf 7084387492795500675124) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892455) (lf 14764703824) (lf 1892455) (lf 1892455)) (lf 3391763))) (node (node (node (lf 13355835527) (lf 3293533) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 131955623592020) (lf 59927477755949) (lf 59927477755949)) (node (lf 12027736546106338197510) (lf 12013600776) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9372026984762366017742) (lf 107759119614020) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12147990681) (lf 15033983120) (lf 12147990681) (lf 12147990681)) (node (lf 7084346957107568115856) (lf 1080956280014962716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1744981) (lf 98418102501424) (lf 1744981) (lf 1744981)) (lf 1153058410315284664)) (node (node (lf 121506840682651) (lf 109964250480692) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845873339) (lf 1080981569588084776) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218701) (lf 129752707727386) (lf 139103322218701) (lf 139103322218701)) (lf 70927023841345)) (node (node (lf 8265006124671624773776) (lf 136355548954691) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 123158725656640) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 15972810856) (lf 57731273498665) (lf 57731273498665)) (lf 3440941))) (node (node (node (lf 110512261111941) (lf 3228009) (lf 110512261111941) (lf 110512261111941)) (node (lf 91277957943850287122137102) (lf 139654084034686) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 876611) (lf 11811577904) (lf 876611) (lf 876611)) (node (lf 2023669) (lf 130849266532432) (lf 2023669) (lf 2023669))) (node (node (lf 10671562903) (lf 878288799225069596) (lf 10671562903) (lf 10671562903)) (node (lf 11363716799950966136882) (lf 1035951070067343388) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376054867) (lf 16576741456) (lf 6376054867) (lf 6376054867)) (lf 17114816699)) (node (node (lf 52231030431771) (lf 123158187761728) (lf 52231030431771) (lf 52231030431771)) (node (lf 35738221977629) (lf 7896017206044386557996) (lf 35738221977629) (lf 35738221977629)) (node (lf 17181712604) (lf 108863462883376) (lf 17181712604) (lf 17181712604)) (lf 141304224751841)) (node (node (lf 10773348927599102148612) (lf 954848892573876252) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 96718788228421268288241696) (lf 131955758268502) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 78072305549326) (lf 16846266603) (lf 16846266603)) (lf 3424567))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 286725) (lf 286725)) (node (lf 6912548903) (lf 864777999537930270) (lf 6912548903) (lf 6912548903)) (node (lf 106115691323553) (lf 139653010751614) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925347) (lf 882790195668746266) (lf 1925347) (lf 1925347))) (node (node (lf 6198790635083801870468) (lf 3195245) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040468655) (lf 7822131139562495524888) (lf 16040468655) (lf 16040468655)) (node (lf 1794253) (lf 16577429564) (lf 1794253) (lf 1794253)) (lf 2056439)) (node (node (lf 10671546503) (lf 954870333855924252) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123072213014) (lf 1135039057962696732) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 103367511432038389123694614) (lf 78074452492296) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 68727731888189)) (node (node (lf 88521357615247) (lf 131954483134528) (lf 88521357615247) (lf 88521357615247)) (node (lf 33538661785629) (lf 900825490133614636) (lf 33538661785629) (lf 33538661785629)) (node (lf 6913040483) (lf 129754184122416) (lf 6913040483) (lf 6913040483)) (lf 141303956250817))) (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 3288670217) (lf 123156577779752) (lf 3288670217) (lf 3288670217)) (node (lf 9445602264933595480224) (lf 1026943874704900182) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104396091565) (lf 1153009474127659040) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113811198713999) (lf 3187075) (lf 113811198713999) (lf 113811198713999)) (node (lf 35737416622121) (lf 7896071238244798824472) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449747535) (lf 16577691740) (lf 7449747535) (lf 7449747535)) (lf 7852564533)) (node (node (lf 12416393353) (lf 109964250382376) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 1080989265498505246) (lf 1515577) (lf 1515577)) (node (lf 6241869907) (lf 792708306576998408) (lf 6241869907) (lf 6241869907)) (lf 141304224653533)) (node (node (lf 1297054836638056472) (lf 123159530987604) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 139101174472877) (lf 131956429127724) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047258181) (lf 13154189380) (lf 7047258181) (lf 7047258181)) (lf 3211529))) (node (node (node (lf 4764803079) (lf 3293521) (lf 4764803079) (lf 4764803079)) (node (lf 12550774947) (lf 123158188392512) (lf 12550774947) (lf 12550774947)) (node (lf 117111747322053) (lf 1144050659827368056) (lf 117111747322053) (lf 117111747322053)) (node (lf 13503516619794991923246) (lf 1071953475720167472) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10109185075051814371347) (lf 3309953) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 132503030849681) (lf 131956428963864) (lf 132503030849681) (lf 132503030849681)) (node (lf 22549241934) (lf 17181335680) (lf 22549241934) (lf 22549241934)) (lf 2040055)) (node (node (lf 981886983952629915) (lf 131954482970668) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711688377) (lf 1026930677478359080) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 130851414065166) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 115457138711704186634616894)) (node (node (lf 123705863938201) (lf 138553499082876) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523358271) (lf 9298023803242437673012) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118798886) (lf 17180917840) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490077))) (node (node (node (lf 1188963496369373188) (lf 3277151) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15906349229) (lf 1144031962760986710) (lf 15906349229) (lf 15906349229)) (node (lf 8486430125394151096454) (lf 98415418146824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9372022478413690945710) (lf 108858631127110) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14295670917) (lf 138551552508028) (lf 14295670917) (lf 14295670917)) (node (lf 8855301943827363070096) (lf 6862999529118679597084) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 7852499029) (lf 135802840023108) (lf 7852499029) (lf 7852499029)) (lf 8389615723)) (node (node (lf 14832378013) (lf 1135014320561684532) (lf 14832378013) (lf 14832378013)) (node (lf 35738222026805) (lf 1117015864165466152) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344028) (lf 107762877497376) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1729453183866961984)) (node (node (lf 811043) (lf 1144050657881211000) (lf 811043) (lf 811043)) (node (lf 17114325151) (lf 1080981571198697536) (lf 17114325151) (lf 17114325151)) (node (lf 1621361843598311464) (lf 7231817309306648477710) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3178801)))) (node (node (node (node (lf 286727) (lf 3195197) (lf 286727) (lf 286727)) (node (lf 11342766215) (lf 1026907586123563038) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171361) (lf 131956832010342) (lf 106115557171361) (lf 106115557171361)) (node (lf 68726792429613) (lf 1153006175592775706) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7379454317793767399558) (lf 3285391) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403519221903) (lf 7822176175558769311768) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925327) (lf 16577495108) (lf 1925327) (lf 1925327)) (lf 2056403)) (node (node (lf 1253401) (lf 123158389817372) (lf 1253401) (lf 1253401)) (node (lf 1515671) (lf 9150359766565317345310) (lf 1515671) (lf 1515671)) (node (lf 1108003719927611542) (lf 103363220307976) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 68727329366109)) (node (node (lf 87421577519247) (lf 116561655914580) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187765) (lf 1026930677746794540) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772459235) (lf 108864268189756) (lf 15772459235) (lf 15772459235)) (lf 9482770506747171700928))) (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 7046766601) (lf 1144006673993547816) (lf 7046766601) (lf 7046766601)) (node (lf 581699) (lf 1080989269256601686) (lf 581699) (lf 581699)) (node (lf 9298240007368016167116) (lf 7231970450385677025328) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 927837191354318991) (lf 3416479) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1369121227842879528) (lf 1026930676404617240) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5302181903) (lf 2023518) (lf 5302181903) (lf 5302181903)) (lf 16712114357)) (node (node (lf 32437673631771) (lf 1035935127954047016) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543145) (lf 1008900885805629480) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 1062924286098735112) (lf 14832853203) (lf 14832853203)) (lf 139104664527037)) (node (node (lf 1297071879269613592) (lf 123159665205334) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 139100905971869) (lf 1117024660526923820) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081079493) (lf 13288210502) (lf 134706081079493) (lf 134706081079493)) (lf 3326217))) (node (node (node (lf 4765048839) (lf 3211609) (lf 4765048839) (lf 4765048839)) (node (lf 128654538801314) (lf 1135012668878323776) (lf 128654538801314) (lf 128654538801314)) (node (lf 7822338331541218279556) (lf 1144046262049292388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507192090799) (lf 882808888037507132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403111059) (lf 107213659177000) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 9298275989428408090648) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 1112510063769780238) (lf 14430150867) (lf 14430150867)) (lf 2039929)) (node (node (lf 33537319477275) (lf 109964250431534) (lf 33537319477275) (lf 33537319477275)) (node (lf 1531963) (lf 1135017068535447592) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 103364428267546) (lf 123709890977949) (lf 123709890977949)) (lf 1153061709118619886)) (node (node (lf 106113677861009) (lf 1117018065000661092) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228243487) (lf 1135030263480287284) (lf 4228243487) (lf 4228243487)) (node (lf 131407143297191) (lf 130856648556636) (lf 131407143297191) (lf 131407143297191)) (lf 3244321))) (node (node (node (lf 1188972293469052932) (lf 3195235) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 26941189316623) (lf 136354475409528) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490503876) (lf 9530433550) (lf 13490503876) (lf 13490503876)) (node (lf 141303419347121) (lf 120953259130960) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 954862087250788484) (lf 109964250251288) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 417811) (lf 1008911880116764700) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 1112519962998456388) (lf 14295916741) (lf 14295916741)) (lf 8523833403)) (node (node (lf 1302559) (lf 131954483085370) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 1080990365681238056) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451415) (lf 10738188320) (lf 69825364451415) (lf 69825364451415)) (lf 141304359002337)) (node (node (lf 3557138473) (lf 109961364504600) (lf 3557138473) (lf 3557138473)) (node (lf 35738221944865) (lf 1135030264285593664) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315742819) (lf 720654012684435470) (lf 7315742819) (lf 7315742819)) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3440961) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 1144001176435408926) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728417) (lf 139654084493438) (lf 141300197728417) (lf 141300197728417)) (node (lf 13429788191944845590572) (lf 7231970441589584003104) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171471) (lf 3391859) (lf 1171471) (lf 1171471)) (node (lf 16040583343) (lf 9150341748868272947224) (lf 16040583343) (lf 16040583343)) (node (lf 1053962173398220994) (lf 16577511494) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1728691)) (node (node (lf 3825475609) (lf 1144021518205829148) (lf 3825475609) (lf 3825475609)) (node (lf 1466519) (lf 7896161313535881281566) (lf 1466519) (lf 1466519)) (node (lf 8120885273) (lf 120955406614536) (lf 8120885273) (lf 8120885273)) (lf 114852675792889672658419772)) (node (node (lf 855771900802187406) (lf 125357748936804) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 103916399665325) (lf 7896161321232462676012) (lf 103916399665325) (lf 103916399665325)) (node (lf 8634112179769926238370) (lf 12617318460) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9482761497348356702400))) (node (node (node (lf 565253) (lf 3162443) (lf 565253) (lf 565253)) (node (lf 828759099802173576) (lf 123156980432942) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1630403) (lf 9372062999808240975958) (lf 1630403) (lf 1630403)) (node (lf 9298226494919463764140) (lf 8117459201921619902512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 97317584773263) (lf 3383707) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751783085) (lf 8486457120597125791768) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 2023528) (lf 16040714439) (lf 16040714439)) (lf 16443547861)) (node (node (lf 85232590957988797898440714) (lf 1135014319756378152) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639529) (lf 900825489865179176) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 103363622961166) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131196)) (node (node (lf 88521357598865) (lf 131955758227542) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808194401697948) (lf 123158725509166) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134155788370116) (lf 129755660517446) (lf 134155788370116) (lf 134155788370116)) (lf 3260687))) (node (node (node (lf 13355786375) (lf 3195229) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 16107765904) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1144050660901109880) (lf 1630279) (lf 1630279)) (node (lf 140203907735727) (lf 1062957271447371844) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295474323) (lf 107215269789760) (lf 14295474323) (lf 14295474323)) (node (lf 132504104607913) (lf 7084306414808068325404) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134419) (lf 87966299349024) (lf 14430134419) (lf 14430134419)) (lf 113643749955258445950943288)) (node (node (lf 10478164998020239958042) (lf 1116999921649516590) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819341499) (lf 9150539916047970631720) (lf 12819341499) (lf 12819341499)) (node (lf 123709890928845) (lf 120956614574106) (lf 123709890928845) (lf 123709890928845)) (lf 1148555360443678910)) (node (node (lf 7084274890716363292816) (lf 1117019164512288870) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575599) (lf 9298023806540972556346) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720617126) (lf 15972810846) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227941))) (node (node (node (lf 110512261111943) (lf 3539303) (lf 110512261111943) (lf 110512261111943)) (node (lf 61027123585039) (lf 1117018061578109028) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490487432) (lf 10737836064) (lf 13490487432) (lf 13490487432)) (node (lf 140753663541424) (lf 6980091984) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 2080579607) (lf 1035935126880305176) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 963880281889751068) (lf 1466515) (lf 1466515)) (node (lf 16443416773) (lf 135802974437446) (lf 16443416773) (lf 16443416773)) (lf 16980598971)) (node (node (lf 18144022421519) (lf 109964250579008) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 1008901985585709100) (lf 68723570860077) (lf 68723570860077)) (node (lf 12913288357382577569822) (lf 140748226822176) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 141304358904033)) (node (node (lf 10773132750418941853700) (lf 810733704497758236) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 70922862469153) (lf 1135039060378615872) (lf 70922862469153) (lf 70922862469153)) (node (lf 13355992209000642732130) (lf 891790797853736974) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3473717)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 837761899331797032) (lf 2751782921) (lf 2751782921)) (node (lf 141300197630113) (lf 1035951073825439828) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104127639781) (lf 891800692518862880) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 81605370723245044522893318) (lf 3375481) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8781505959783715618958) (lf 9150359763266782461976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 129757137707204) (lf 2023504) (lf 129757137707204) (lf 129757137707204)) (lf 8121131109)) (node (node (lf 10268893321) (lf 131954482855966) (lf 10268893321) (lf 10268893321)) (node (lf 1368215) (lf 1026943870946803742) (lf 1368215) (lf 1368215)) (node (lf 189124053745688) (lf 130851011411976) (lf 189124053745688) (lf 189124053745688)) (lf 139105067180221)) (node (node (lf 18144022470681) (lf 136352865214584) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021021) (lf 8486466138791496826924) (lf 139100906021021) (lf 139100906021021)) (node (lf 64328745951333) (lf 108864805060676) (lf 64328745951333) (lf 64328745951333)) (lf 3416479))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 828759099802173576) (lf 123157785739322) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1459221260487139394) (lf 136355549806712) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 61030076833839) (lf 1071953475720052784) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 96767761850510) (lf 3539327) (lf 96767761850510) (lf 96767761850510)) (node (lf 97318524493969) (lf 1008923974476415000) (lf 97318524493969) (lf 97318524493969)) (node (lf 22549241934) (lf 15972810803) (lf 22549241934) (lf 22549241934)) (lf 991351)) (node (node (lf 102815008776339) (lf 109964250415148) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 1080969474959999016) (lf 12416622745) (lf 12416622745)) (node (lf 1567320846287716436) (lf 120955809267726) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 9445872510601273245884)) (node (node (lf 123705863954577) (lf 16107962379) (lf 123705863954577) (lf 123705863954577)) (node (lf 1564735) (lf 1008908583192444980) (lf 1564735) (lf 1564735)) (node (lf 57731273482311) (lf 770128) (lf 57731273482311) (lf 57731273482311)) (lf 3424537))) (node (node (node (lf 13355901063) (lf 3342685) (lf 13355901063) (lf 13355901063)) (node (lf 7315365933) (lf 123159664787542) (lf 7315365933) (lf 7315365933)) (node (lf 127008023060679) (lf 9127780360) (lf 127008023060679) (lf 127008023060679)) (node (lf 9372026984762366017710) (lf 1062957271447486532) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14295474329) (lf 125357412974692) (lf 14295474329) (lf 14295474329)) (node (lf 8855301943827497320616) (lf 6641602571436743295004) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241820755) (lf 135801497845808) (lf 6241820755) (lf 6241820755)) (lf 136905708437688)) (node (node (lf 12684861595) (lf 123158390014004) (lf 12684861595) (lf 12684861595)) (node (lf 138001394393243) (lf 9150548923247225389096) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 130852219371546) (lf 139103322218653) (lf 139103322218653)) (lf 70927023808577)) (node (node (lf 8265006124671624741008) (lf 136355549569144) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325087) (lf 131954818678848) (lf 12819325087) (lf 12819325087)) (node (lf 66527500754985) (lf 17180917864) (lf 66527500754985) (lf 66527500754985)) (lf 3408175))) (node (node (node (lf 92919001391241) (lf 3309929) (lf 92919001391241) (lf 92919001391241)) (node (lf 11142328850567594819598) (lf 1144050654458658936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876635) (lf 12013928496) (lf 876635) (lf 876635)) (node (lf 2056437) (lf 140746079141968) (lf 2056437) (lf 2056437))) (node (node (lf 10268893319) (lf 878300893853155356) (lf 10268893319) (lf 10268893319)) (node (lf 12685090997) (lf 131956428996636) (lf 12685090997) (lf 12685090997)) (node (lf 5839151175) (lf 129754385449040) (lf 5839151175) (lf 5839151175)) (lf 16846119099)) (node (node (lf 52228882882575) (lf 123158390112320) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311925) (lf 1008905284120641580) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101296800) (lf 11811815472) (lf 15101296800) (lf 15101296800)) (lf 141304224751809)) (node (node (lf 10773348927599370584068) (lf 123155772473372) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 96718788228421268288176160) (lf 125359359590500) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1941739) (lf 1152999578523009038) (lf 1941739) (lf 1941739)) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p33647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63c1924fbf8a5e1a62732ce65095612b473c48019f7e35aa3e8c307103a20023e1c8a90f851eae03687ab0fa13e663038f989fe30c9402d829101613fbe6b28d4f02a2364a7f6c23100d9394e21c84969c9b39343848e529d2b0bcc74a485b90b6223c4124feb9b92054c6ac4fe9830e3dca7f3c6fb0ea53f9638986149fc70a541924fe180a23f7e01c80869fbb1d3414e866286c70bcc1ef83629fb33f640a781551aad3f6e14c8e929fb335b40a98d4a9efb11ec23c87131ef93f5e34686030baa199a7eac2f306c5143e366850e9fa71a64300843b092d3f4617c80ee9f9f0fbc1584fcd822a019a7e5c6090d313d461368f509f9318141284fc7899e1a627e2c5990bd13df67be86149f8708c475a4897912e19ea7cdc2990c0a3e6a734ce690956128c6df4fc18a2e2bb27dfc14f1aa91eae44787aa9f7b04540364fbb82ea3ee608a81a69f6f15047d7c8571081221e44388a9108101be24c8fae80db01bc000806c9e470c6c21047a98f5222743f54ed19da216847914faf886a3ebc2b14fb589e63ec621a8fb09f670f9c3a9438d85f20d3c1c64fb1807a11527d7c4f109d63e82426c8a310993eb621d8607092d3eae3048fa69f5307ac0184fa78c0e1a627d2c2991f053e8e42487d390221f4a7d0c601092d3e7e14c86668c03180c30086989f3b0fbc0d54f9b84aa009c0584e699b5e12946d94e659cda39a42588e649cdb129c2528e6c9d533aa44434f9983d6095277ac4991de93e5e21d86989f2b00ac0744f93822a06ba407c8a9101d0d161a284209f230d0c2114f8f824e0c927c6c12301113e2e01380ac9f13223c3e84f878c0a09ac12848579152215a7c2c22700d13e0e30286629f03181412a802f092d3dfe0a985449efb222c7bdcecf0a893de630284969eef02c47bac05101853dce065873e9ee3014405980aa9edf21042644f6d869e3dae30282549ed313247b3c2b51ecb1fbc4234f63862a1a542e94f61806a169c117887f90fe110a7afc0b71ebb0a3c0564f5b86b6051a7acc6631eaf19b41354f55807602327a9c05708da119a7a8c227055d3d3e30a888d10b93d36205841d06493d2e17b82f500613d263cb86570f213d1e14c80ac8fdf21a43f74f45807a1264279844e9d9312747644f43831606341924f41840e3a1a446c86911193cfe1a4812a9e7b1bec36487770e9d3cee082850c9e1b1b241f08f0c8ea71b243a947b18f62229c3d24f39861e0c2c0cd4f379042210279ac34101d13cce1d080e89e2722743d44eeb8d8e3baa370c6c70dc122d678988b49e6322a444346dd869a1b72797c3db0ef210a21aac2eb025e0d52796c2eb06a922de45b88b48db71b1c1a586da9e5714b40bd81329e530c6c2144f278392109a410c8a910413c9641588849e473bbc2214f21905e22743da4f1f90c2229c41f481b9036207445947f591461fd2401c8b710051fce10885d48f3f1e7c3f982fc9e3b1b1c36d4f1b8d8e1b7278cc6b10c421cd278bc3e50cc10bf617482fc9e2b1b24378874e9e2722dc44f41978de21cda0c9c1930636065a788c2d30cf11e863d0881a912716342d847bf91461efa43ac89310e9225636386af06821b6a3d1c7a3112a19ea787c58d0ba93c3637e87528ff31e8c3fc83069e17204c438c8b710e13c2610b86530bad3c1e40983f89e0b04341924e3385e61b2437e869886070bc41814e319c661c247184f0387923c06374835385d60d4a77fc6f10ea11cfe29981448e771cfc33f873a9dfb1b3408084cf0a193bee36386ab15913be6358873d1d4f1a342d94b418d8e3be259dc6b30e7910061e1840116730c1c7538812958b1b1c56245bb8d9608542ca85d28b6b2d0459d8513167110ae2da86810b75109e215830b084d3be61a586ad0dbd3bde1858319047931565fa8c550eba315a77ac16709e61592779c0cb02893bc635b85b0847f0d2411f441b88361024192487f904e17943cec79d10fd3bbe4448823913a208a776c31908453bae1a386e0909f2084454884e84fb09f4774c3070fc2228c3fe4467886e119a773c6c706961b82772c5a118993b7676e831b0ea93b8e44388a910f53b8633f868f09f122f645e87e391261f8a76fc10102553b76364850d0d1e1d3a120c2110bad08ee11d830d04812b261a586de956b2ad45644edb869a1b82562c34d0dbd2afe5b38b590a262d5255acabf0a262ad255ecad1158a144c55e4ed9842e16342e94ed78d561b6276ac0ab015a022c044810907c60d2474b4ed3850e1982768c5a10c253b3e447885a9d9b10b42d5803708853b2e019822f00d13b262ff84969d8f17e424b4ec5824603a2761c8270fb321a43ec4ec186b206240a14ebf80963af6139809a9d77082c11c4eb9806e3ade1138eb5808e01a236ec6a90db9026e049809a9d6700dc11485a703f53ac614280ac9d5f0d2411c4ead868a10a2755c8af112d20ae453882a9d5322a43d34ea7916e1fe2752c5250aed3a8e025809a9d430f9c06dc6f101b53a7e45387b09d3b048419247c1914e1f0274dc7c311521eca3ebc89d0fad3a662d1861281b71b243b7875281a7034c06d80309d2f1b2c10883249d2b0f8437e83629d2712ec0584e91842e1762629cc530bba2dc2747c2110ba53a36165826a9d1704042864c338d861b146194bb387820f0c5d94e8980be11aa743c5870b8d) (ReplayFast.packedGroup 6 0x1c9c31a50e388ba09b42de8660a1c31e742f450df9f7e1a642fe84969ec310b47b050dd8532095286dc4350936125a86cc6330c6e1c9c33b5091895a424286bc53706c2052286ac2650c6542fe25990bea1a7033426d50d18bf2409a867c2310476288a866c45d1e423a8a84ed09d00cd03ce17c80ed81e6007c07650cb8a6214cc7ea50c98bfe099412750c7830e02c230fc49b0b5a16bc2258fbf0ad6187c24b50c58a6a1a62861c49d0c5e394e396871d1f7e394c34c50c1830e4142825c18720964142833c03d20cd42fe0bd80988dcf1b9c2fbc8110bed29462808a50a10300ec84041b1816601440d8818d031642f64578086a177127485cc7270c5d42de05c90b58076048c84050b3808201a2858c7970f2a1bc43ab50af815a06cc05850ad87c21bf43ab50ab8b1a174a854c483091e18ca853c26d055d429605580590649428e267850ca14317e43358632a0af12d482b509f8b3218ca84ed0290881426e29481369d3b04a474e50998a4a150284bd095088142462d39090a12b20ac40f50938b4e110a848c4430b82207c415845ca11f0f747ea508d8aea422e4338830a113126c2d786370d661152843c5e703e2178a39cc6b30e71421641587a4a107184c44488230885420623680570111413e2408823006e16ac827507f8dfe0d8a83ec103020e00c283dce9f013141e679890778e12186283ac025011141ce0fd87d71112184a838c5a30bc941be04d87b90fde0aba836c44f20d71adc2d950698b32419e26e8454a0cb015c01850638e121852830cefd08c93e160198f84a0bf40a4221505d867e0c0a82dc5010f4a20ac22d5059a00e021a82bc0411d79415605c841f03ad414e20f80b903bd41460ac8ef2a09f13942224f0b9e160ff2826c3fd100a2052825c48d050a02ba824c4b900ba09b4058504789ca1102822c5290269410e2778698a083107c33682e4a07f203445f503d8c2a40ee23f8544a073056476a467b8f4219ea090c121115d40de01d805708da022a805c7c10a52402c09950358d760c0a805c0170ff53fa62e0845c9fbf22444194fdd880e402a7ebc1231fbd3ed624c8fb49f4b010404c411d823a04941924f95896e11927a0c0b7051e12ec0574f2b897201747a34edd897201740584ed5819603aa743c04b1cdb140422d4e6584e63a8a44bc17b112e231e0068098918b3e547b548af846608d419248ad8096116a454c4b900ba02aa453c4992065228e25d8f9a90ff10b443f489d80a23b52343c6871fad226e25184c2913312ec7ee4897812a3caa447c6c31e81220e3648edc91031b0c74345c98d8617222e5c6c30b95171e36185c6888310b42204445885a111221fc42d087d110e216844286a30bac1a845078d8a141a36bc6bf0dad1d1e36087468e8b1b043a24139812a04e2098c095026104de04a8136826b025409a4459885e116222ec42f08b921f62ed8c1282670254099409d8126027204fc093013d0266049809888b710bc22d486d82b23fa240ec81d1cc920e625d8fa4903b128c736480d903a20323f2c81d0fc9204645188388f7b228c3de47bb90221eea2c5c8a90b151ffe45487fe803722a400d47d591521f523e3c86d0f8d21be4578896906f22bc41b40c7915e031a434c8af11592016457880490c321a44634853911e2312428c88f10a5212e44e887c907b2274428482f913a20ba266c8a709991fee45387fa8f33229c3cc483b914e218233dc89b0cf520e644c867a8bef220c2fb4837910217da2c5c86f0b15133642584cc890320ec24047ff907212023fec83d09011fee41b8480860f1ffc18347bd8ffa0c1a3cdc7fb060d031e3de80c680371e6c00d47998f32006a751c4af01263a8a819c03b08a11b7636386dc9fef1e1c77547f38d961fca79dc4d71e753bfe3648efe9e131b2c7844f0f8d963c3a76dc6c71db53b5e3638ed695931b1c5644ed98d963b62120c6cb048111ae21b846a88c710dc2314e89886e3a223a7c6c90e9d1d5e36487568ea31b243a844db8872136a36fc6c70dbd1b6636386d8889f10d422747558d921d522eac6cb0ba93a463658e908bb31b2c2ec45d18d961742747c6cb1d1d174e36585d28baf1b2c2eb4469886e11a2232c43708c9165e21d8596889b10d42264455886a1152229c43508a5114621a84509d171b34745450b8d9a142a286c6cd0a19144636685109ec712ec7fb468b8d163d8a619c6bf186540c605b902f80ba12e47584867911e219a816c02b048e0522815c6d30bd140a641087a6a04f12dc24b50258e86315a7dfc5311f7d408e3698a78a04308d41198189030a0c9280fc5910061404e05b81231fc208d41198f432026075a80ec5010902116c41c88a91059406e241848d0ac940661448324912321a44485017886a11d422846498e8619227a2c4351e89405625d828f0cc13d7625d8f5ca0273d0c05b8407057a0c9402c80a8a01f15ec20f900ea023168c30c500f817240360b3812303c1400e0919002a017106480350098dee094a803c053200d3d1623a8f44a00f01541925003a00603aa802c5c10bc51f8618387fd11461f8413d5003804a021a800c4351e891ebe40887ae9fff1b4c602409182ba1cfa047c08f003a02427fec605050e093a7fdc7130a893fe60238fcc9d570c1c33d8eab0ff53fde02d829b01593fd626885389fe7)) (q (ReplayFast.packedGroup 6 0x1294263525f9e6e130a92ecf37087d496e24a84870cd218ba67ec77f03b614cc29884172412107c205841d03b233f4334925918360a4c92d51758d4245d292dc66924b2121c24a862f0ace13cc05e8303091a08e492d80570b6e1a542c6832508ce11ac03d810501d1496e2db846f00721a549295259892a1234734c6cb0d92197267ec1db0a6614c420b9209083e10740ec849524b200e492d4ce199fa39a4670525b84d648b48745259883e02f292bc0332165321e24a825704a607ac7df825f190d495625484c2a49b105c20f826a9cd30ac473491b58fde46d23c3c495091a1dd43c3865c984314045fd4c1b9ed63e6417a8fbe8cb7196c329878c8eff076c24a848d0aa21c943bf87710f0619749268ab5956a306c61685151841306e28c85171835494e803808ca4a32d2c60585e11825493e2808d82a49b1b2c297850d062e3efc2e6850aa3d714c429984870922123414c91eb1f3641fc7c34f9b83b648247cd524b8bda129c3fd523182b648c2924c16f09f615e28e3d1c70989491e42284c4a48b231c09952438a4a12943ff456d809611722b3c567090e15b2920c7430aed0d261a4823ca47f00ec236889ca17b3a7485e454786e6151a91ec5ff04a548ee25d8f70a473049420c81e0a46f048c01c8407082610648749007019242f291ac12724670bfc07450bd817242f2918c489090e0d6c917c149245b00ac129522b89ca14fa914c04708b5489e272922589823cdc22052238112022c07e88aea443032c90fc35b029148767d784c4a4371d543a7830b0c7319fc78e46318c62122431c5219842e174a109c0311e96084c19246f38de61bd424b521787a21d1290ac5db1101484e14e818d015d484621a8499092d483e77d8b4108a548363ca87930d522b22905c6f10ede1cd2904c3d51fa9481e351853d0e31481602e84b90159387637287449c3338643848e1c9dff1db41f286571dfd480e3ae83c707f9480633f86830a1a0c6c3a94c118ca21d52606c3c507f930266048b4d1692176c5a34c09981a17842ef8c08981b30442ee8c0ca3ff129425f8f1f0ae547f623d8843098547ee25484c32392026a8fcc5f90c6947de3788752a3eb14942a251f38cd612ec33051f1894e130a8e0c42f238147be44d91c91d4547b62e091e6a3d70a1430284bb1ebe3d0424b8027030e47a28f1d1e31fd147a683f8f6aa3cf17948f2c79d1065478e8dc889aa3c30f9c3ab51df8bd61c0c31a5169a2d23bca8eec4950c65476e1368ea2a3b312542b251d7a3921302821c4f7208547567898ff8a3a7031c260507ba0f61e928e8c7270af615a424a862ea39f17f42fd84f109d61a628e6c41f05cd472e83d883ea38b12a48e284c0a3931eec42451c78ff620fa8e2c83f1d3e3e928e1c171013147067f485ed230946fe01991131136031e3d788488037006c063879a9fa31f5400d81fd018a3f428dec53509b546ee25f91b9905e210a8dbd0d30c0146d642384c2a36714a43ff51b1a2021a628d7c2af013a46b674f87e6a35708a42f251a9886e16442c680311e7611a28bdc43722f53b462168ed0a34f00940465047806a411a8d2c7b3104211028d1c5f90cc5468624680a51de5467e35c8302a33b181486e519b8886209c41487d90f5e07ec8ccc00f00d1465e37b8fd4a32b043c077517789ca45da8b8c03722e1464e76181faa32300d48c7c4e510b7456442d8440a31b1ebc034518b911a1ff28c4c0370b5611128c3c04b095e02628c2c82f0901460e01b8440a30305e4259804b0a0215d4435917f8f76446288fc115223d45f62ba84fb08c945ee25b8fa0a2f309cc04e5177a2ee110244ec4b900ae119c44e84649d7b12d475e517790b642628bac32d0dad45ce0b78132a2e3424c7618eb2a2df174c235516d8ad2159435986f30d3145ae37e83e10ea145a61ef8148a2cf21a438b5165a2be0d84380516380c2174c23151618a6e14d48afc5ad0b5e1a628aec7bb10bd456e0b88fa4a23f010488f515989ca15028abc5ab222d45562369000a28f014405a9019115e451a8a9c03909e63ed407580f10d72049c18151518a0215d28a7c2f903ed45363e0912ca29702a40c8c18f032222bc8a4c325228f049c7f051458212144289ac0512269213e220884f0a39450e3378634a2831ac42d9513f831e143289ec4b10ff540660559019015944ee27690ec9fc70a447f151398a2a069a80cc3e32031135e26b850ea26f0a9c5975135816a3ac2899c16101960522898cff9008e416e255905aa21f03c40c7910ea25f0c2c0ca512d82ea14b4099512b8b7611aa894c05900b60c927f4c4ad1fd13fce0c88ff2a24f12e421b8ec8a24b1614538512383d20c92868c43721a144860b78098a23f05e488c81a7223b3e243db4ed582c23b5288dc0610649446625981790131445e2f686128e5b127439684f50ad544568698698a22708bc75a511188da00f427980eb01e203f4887c33f025544363d88068a21707ac2cb51098a0243ba883c34304714416140824ea20712cc0bd809ca20303a435d80eaa1ff1bdc1b150fd816612ec7b18f431ee143ee059805121f312ec7a350f788d616f42f250f58af615a2879c33d060543c60f480309ebf12ec7af50ef895a170422c50ed8bfa17ec34c50d9893a4362875c0cb21d303a481a80eaa1cf07ac2db50e58cde) (ReplayFast.packedGroup 6 0x4545c64f49904610fa761c7290c613aee01580cf24ea066202fc05f2235340e3578341060533ee16a8f9099c301143fc4cdd805600840774cd39f12491a668c2c3049d33361ec8195061e1092665c437204d321e2c38eaa98c7017425c846498370404287412b86360c2c0954b8d80da2e16789884309912e0e02084a923a6019a5c0c49908a92dee8dd845c96f30b3c2134ae389322b8601d8454915b12bc4564adf82f63e9252ac16b01d920661f387548f630b6c05f40e18d7e0ce407b87bc81ab038406a8030870f021423a43818a1a2ad21bac381070e0dd45de4297852e1dfc56f836715c51dfe14b836b06e22dea3b6c04120f601a214bcae116f20df45c141c5a49e35f2073c169077102860508b8d17020d9c5c240a181422e0c1b98b7a81430db41bf8b7880f3071439587250142155439385310a66125413580e7052e1e1c1918311063a066c03c40a18a66125424682870cda028474a866280f30714393876d08561c94395855523d201e42988533092a09ac07387b103ba0a5c0f4878704721dfc65b909d010202f214bc297049d1ec6392872b0a6214cc24a8783241249643c382528cb71f8c40c423f81fa066a0e2c1c50eda1ec48f48495047e105c3cb87910cd21b2432884f51f7e10ac885423f838a47a475d87b100f214c42998ec318c6102c11f866923d6496435b8ccb183508fe8f485330a623b0c75d8f870cb601e463181cf08160fa40e2876d0f62048c7c38293047e11dc52a848d1dfa11dc2318f87052609b427a811d19c2321c681476d89e61db23f2c27f0fca21da3b6c76d0389332e149811c8edb1c94393927b0a6214cc24a8487091a1db466584548edb1c9439385310a66125424680210eda1b2c14b8c1b049e3a547ac4297850e0a5c1358fd504a5332e2d981eb0b1a1db63b6865d0cc23a547cd476d8cda1db4135866704a60a5c7ea41c5a4f647a403c85310a66159c75d8ec3038a318e3cb8f490cd23e1a3d8c2f705e21ec4585c16709e600f407847b18d0a0bcc585859901420a641368079021e14cc6318ccb19ca333467d8cd3006a01043d84ccb999612a4020809b0f6a3c4c6328cdc9997332c6689283806a31a62528c67a4be110a632c03500cd318e34282f301420a6413680790a66048c6348c6318ce3194940c4a502f649fe8eb809c96171a1417980a1050e01e458583150612048c11b524d8952026a84ecc090ca64942585c07905ea125417982530d0a028414391eb02461244585803f1e9609ac179816924992c2e03c82f5092a0bcc129868501420a1c8f5829904da14cc18b83130336427458547b180ce1ec4881509d821e337493f909d09ba49ec13551e980f20d348f486dea13b00cc84e527fa3f6318a66ed1fb19952c2e67f8c6719ca333467d8cd319ba089c0bd85ab161549f61498297064949ee0b4926d8e56159a932c22916d947ae393925aa3d31c94356907d82ce159a7d4c5a124dd3e6e129828704d501e60b380789eaf16ac2d18da6912f1f0474f84b3112d3b0e74a92090f213aee20f866d0f2d30862d0844297bb19a48fc4bc988863b0c1004a598dbe2ad252aca551446177c52c4b438a1a11aa3c3c2f503d63efa050c77f183501e62988533091a01e414c877f014247ac7cd872724b641fc93b8c1a814301e4073819d082e1cac0f081db0ace02cc050818b09ea098c14c877f0a5e12343ac8c1b05e60e5c7df850d1d1208ec23a878718422f246d78dbf0a0208bc5a14bc99d762ab45fd86df176e2d145e48bdd0d8a140c19382e924d53aee8df8db2984334646108d129d131734235478788ea374c6108db48eff125424686cb0d92199a073c2990a5e14cc24a848d049e094401382f503d602b474981bd20fe1cac1de85670d763efc71986c70f2101e6299877f00f21e1c83f84170e560ef40738fa88f0f01e4299877f1e721254129802b00423ea487440799d1214cc3bf8f3900f21e1c93687250ace499435681e11e920b2c75d8f6a80f33ce4248907f07be0e4412382630336078418f8107020608dc03c80309d131dfc299849123d23a247ab83df048e41f40cd5279820600c27abce8923d21dfc93687251eae159a936c533092249b40cd8323020e040c60d824300613d5e3bf91e91d12154493286bb24ee1ab41db925b1eae1e5a932c5330922105c205841f03360c8c08381030062090c1358c1b24ee496a744d1e90efe14cc24a848d1f5241fc1298251004e0bd40f5829703360c8c0848fbf0e4a159c27886ad0cb63a247a481bd010e11c45564fa98a66124420b872b077a0ee42b382f10d760f7c0cd8323020e040c7d48fbea3d314cc3bf849500421e1c129907f082e1cac07383bc8f0f00843bf85330f0e098c14391e88f0f1e1c20b926503c149be2d58dda8f0f1e1c243926f23a209aa926c4170e560edc073c0e70acd1e1e3bf8533004249d40cd8323062e49dc7df858d091a0424931852f0a62125493c8661050e49348af926503c21e1c556803908e549e6334866d249b10ac926803b0179493692681e0a4ef1c9435b8566a4eb0f8c1ef8f6aa4e71b9470e92718e3221a445c526f8cda19a41354aad97f62ab428b8c04a4db0c741f18c1aa4d70a9c1028400a4d312a404e52678b462d1a932c0390179498e2e68e8899fb1754604477f8efe159c27a8cfca4c3))) (q (q (ReplayFast.packedGroup 6 0x4ea629485251c154e9e296817502694e962ff828504a14e8e2ff828524b14e8617882f307754e7e17b82f302914e760c38f7121831234860539b82de1d042bb53998b32319a9cbc5c125554e562999220a72714dc862539180a24e3e0598f20a11f094c847824ea71b1294913538b88824e2679b84c8842717fc10953878056050a966c165030e4b329c2c487092a18da9c1c84124c147ce33f868d0b6d42967a190a485c30a3c25d85f923e63d7433182e105c602bc08383e706863a5a9c0c84324c14dfe366810906494df639491f6a6f7059408e81d6a6f30b84171834304794dde2ff90e704a519262588648a4f30144457807d24f14dd635885b6a6e7047c7f053718e8629f252dc46f14b54c8e991883ea5633cdc930418588f606120c4c0b90311015605c8054a32700dc8c951c1895a470240dc75d10354a160ac92b0a4d70cbc93551a98d1246a2888d1112001402e04a900aa4073c5490151e9895647a28bfc4af22fd3aee25992848eff3aec0c9437586ea1dfa8e8c49d23a1424601b9090a6df00d47e64e87895e3a1a91ac039246901e62bd8078a3e70a3c8f9536d806e424a9b5c0332125162e219858a899b10c4266534584ce4d12946c03925194be61e392f88adb12bc2b645c98bba1722744c4b71d11498e25b9262a4f715ec93d52138976484a447c5dd111d442e303910a9e771b3479d53698d561b6a9b3c48f0c694d9679b92549d373a6c09c52ed893a4bb29b1c0fd03314d86299815d0ad14d7e3998ec0a6bb3cdc8f8535b893a1ccc9acc5ff0c694d5e292857484270d6c9168142830b149432092611e3e15da047c0cb011e104c0ac922106b6098c24a930f04a60ecc1288185004e008417f82129fbb1ae42d8418980723c84091815900aa3f740c45355850e49629a9c4a9244d4d4601c812320713c5e78b865ca69f163474752cd81964b329a6c26d24b13dce0b08f72a69711b4819477d8efa1b729a4c53122bd31960238c64a2af096c8ab4ec18a66058c2b54121894e497c849408f82b63b0202ac05501120484045405580aa014c74e88af011d4d1e1318357050609329a2c5ff06ae09427c6c501095615d2790c0391f193afe02584af1e423afa1a6c34d1e394d0e2e0887ea683129499fc4c1267b210499dc8211d994ce62729098a66f12742b2454d8a9a125a99ac4fb0a3d4cce02091189f2f10e47cb53318d6a4172997c23b14514cb6019932b844e031a994c9f50a2e298a4f8c9f10a2e297a993c6ad0db14c9600781fa9f4310d4275854b1f414c8e217852509561fea80bc03d202d4c8624d8fb0a63f011c736531d8a824c6e252921ca63317fc127511b8966446a98bc03b08da113a963c22f258d41fe0a0907ea327464c221531584ae093a989c4b3013146368c68828a383024c02591c0a623133c285513d8a4a44f281fc051016a3d72343c5991f6919963438fd4879b0f343778353207e1d1232fc665091e197a987c0cb028539b62558e6ca61b16dc24d85b2a4071d5478683db0771206e372881b24053fbe37487189fb33f647f7530b8d3e1784984c3370dad4c1e084819aa60b200c78053038d4a0bf240dc81b0e2d4c0635a8302a5ff1aa436c52fd8fea0bf2796c6e91e594bee1f28754a5f31d743728746a5ef1aac56252f59d3e004404c46af8e5615a21a0c6af06814bce1ec842486830d0436f50e3895e438a978c66f25df1ca431a52ed8e6618d2975c8230901306e21b84391835237646e8030a5d31b4c53752e78d5a2b12790cf211fd14b9676d8ee7011d4b8e1d28426a35b02748d682b0a5c33d9415852df87e21c343b252dd8a4a45427e7c2591f9d4b6e74f883f11354b6682b92d79d3e4b5641f91f0a43f14cc90f52d38e621a62968c4b3259f05ec3b6510da21a415a7adc53302c63d6a966c35b028548860af922099c3010c67052cb80ba00c2964c25923d52b7e2598adea58f00cc94c52c58926199a961c3ef1f254b064218f131f793fe60198ff8818f011c06352bf82de13ec2ba40c7818e226a3c1c78303c11e7e11392988d4f1a9c3cf52bd899e03ba95dc6050ccd192e02e88470c96224423f8644a573012c7f451258e1a449295bc70d1f5f12fc7d78544a56b0a3c9024b498b822d22959c04902ee026283dd07b00cd4ac606590510a6a1cfc88084f901d54abe117806ca55b009c2dd8466a22700cc88952ab895a4272954c743188d4a9e02b8466a54b16342e852a3a10a01aa950c24d0056052294fcf0d0ccd4a7692c835b019612540a4529b806601aa94cc4a90082130c063c0c700d14a5e1e1827ca52b052c015824c9d6b011c75a90851fd14a4e0b281e0831306240eb529182aa3e72947c165082e0ef2946c0c9023e03ba325c4b9108e20fc448883b0aee15cc0b784fb016211ac13685bd0c954a2e0e581b511514a2605881bf0159398625384a51cc1477624391dca50f00ec22945c9840e161c2e4528582f21db292cc35b04a1493e08a8b82a48f17e424e8fe7092d308692f8c20a1c7012c74f882b21c6026a8f5c3ef056945fe743804b22fe20d28f4c0470a02423422d51d38a5205440994ffb82aa14947fd517d806a110288dc52510763a7c88c8179007e45f230ec49d092a18742b5509d808e1172813c5ad0b5e3efc2b14f9b821214327c8c14d21313d6606884da971b) (ReplayFast.packedGroup 6 0x47868f081daa947098c17154a1851a1d3432f5465a8ca207aa4fcccb0cc614c47d9549d80ba1192a4dc7090a89526636086c30c89525e29981630ad14f360b093cc9f9709547cc8fcaa92b4d749b652bd9e764af42865493821a52462858683099e503c946816506055236241848d203652342b5548f82d6159aa46c72b0b0549b60b5926ca917030c79554478192511aa44c15d0a66051aa43c4ab275552161fb81ae8a5717d429587faa907085c2eb54818d6216e2a27c4a7289d51fe0b48566a8fb059c076547786760c928c9c5a72325516617982f51ed53d1e17f80ec82fb12c49d540c782fa35fc6e1945902fa35fc6e180c71d9a207c415829928ee3d1c9028daf1cda36faa3bc0b32333466468a5469819a13e2a27c5ed0c8d508627d816f26ad460e8c18840a8071294a0a538fa4c246e4736533d910e12fa8c1c821230531962158a7495970974a34486d89ba159a0bec17d10da12946c1486d82fa130499e8d868b13489c6c044e98b8217920bec17d094a47f46ea417da3fa2b2c01a80c7087a10b465e8cb9244e37346ea84c1108220fc4218c65104220ec7898db722fa110c27484e110da35749d5852d0b124e3c6f085f510de089c034806d0086011408c85150f3605f42ba538f8a5a12e402e8cb9197a019431d944f09f6500c2b94f7f8e263dfa92ec03526552b2e56591fd1a393ea60c380909597031c02880b327da1a449c7812328fa51dc063843d08563ea42379205115208347a1834b21f219cca108c4d1596498428c925ca8fb0c441908238a8f70ef412283b6a8f31cac3cb5477a68232aaa3ad0fb0ce551ce1068238a8e3221c30c546f87ae108aa10d4211bad51b69308dd4a8d74984420882126da376aa34c7130c313bbe2218eef0c2d519e0648030a8cb20ac98f546387e2389aa30c16f1ee5517e3e1912ca8bb0d7434c545b8bda12b43ff5199806a3b342d5825b044e20a48c987af2331455e2808990818f031c6e18d7f22ae5166a108dc4a8af0f6c3aa5157818e455c68a8d6b006a030ca2b80c71d9a370aa2bc8290f5e3f347a3c4bb007e3d1aa2ac5bd1ec1514e0ba94518a5a15daa27c47708c951362e7846aa89713949c54c658946210441f8843104220ac7898c6522f9512623b8466a88f032c0ca54459042411aa21c4bb053220e49cd80b0a8833f8c1274edf9e7603c4075833f1dbd3ef626488431e26089c7de543f801644f2a1ec46b09f64f2aa1dc21d1f79213e08a884ea84b0254a12543987ee1d0c3b2543784ba50d638994338bda1852a18c25d0e2640f60aa903ca85f145422c52c182a204da063d1570186031c9608ecd1046210ca1791f11b1150be76688231086226c7958d7ca58347f40634c65a4521454632488f90de21cc44740c7a2ae030c6b98d1d1b0e089c0638de1258247c2063cd1d006a361c11380c71e5636daa14c03523ab226c8ea8842a32b03148ca53d989761b2436582992575455e9f38d7f27ce50a47668827111a455c6e2805105323a4c0b78d6b27b23702a16c7410ccd3db601580c51ed94f667668827111a455c6e287ef04b608a48b893d9056a078c6aa83ef1ed60d6c6c853d99d9a207c3e0825b006e3b448b8847f27b150ae00287c123a550a69f38dc2a84f1394294815110b55096294924a935b26b492154239596313428b8c2ea84317b4a0c541f904e223430c484f89ca213aa0ec5ab27c9506e9308501107e20ec9e55329a65229e2a0cc0370b56096c841541785ee0bc40775415806e489aa09c4c328233d94157540f8072047c06480eaa81b01447ed540b824e0bfc52a540991363cde79b936ca80f0c640ca5405a4c220fc41d8f8ca8071bac2fb5401853236229ffd2611b054ff60af8148a7f714049e553f985520a9459a53f781fa0c929fac03718414fce766925f8946497a086c11f019204329f8d2a5181d04fe056848b091e00c412a80a90207040c09f53ef82ea4f729f3d3e727db376c9f5c0370b4e4fa69c48442a7cf4cf426451fd9d9a00dc2d5825b104647f484153e58bda420a9f1c4dd087d4f8626e851aa09305bc82453df94c6020456053dd829e3e7293cc4b924f13f9612e8fe4a7b73cec01853d9802a078c7b6cf6d02714f5e29493d6a7934f2430c53d782a215029eac0fd019e1cfa9e9c3f703554f460108f6aa79f492c41f53cd8a6615aa9e5c1750a5a15d2009c7d7002607ea9e4d3c905693d3e7fd87131e9d4f2679887e8a75702549d553c786b60ee29e2c5ab04b6184a8b6d16d092d4f0e1ad8194827f0f7c09f8194a783474c6aa53bf87ee0ad2899c53322654ef61f981aaa7770f6417153b988260ef29dbc487092a18d29dac05b203149e636586cd00ba11aa0a3c187028d187624e86310c3a18da8a3c4cf09f1435605b828b031a02a2692c5290a4a3492348c1231fc10b8605b828f242617e425d866b0cc60b841718691083e1d4a74bc5ff21a901f603e80b5240a0a2c14488a9097210dc028803926e63f847a58127228e4dfc44ec6cb08d501f605a9205051622a425c903f00a208d444e807d08ce119434581091d2d227611a80b5240a0a2c14488a9097210dc81f80511e9622749bf846b0d9616ec93c53b380a200e49d8c46f01154ebe13492eca1bf127486f457982de15e29d6c49d0c5e12542b1536789064d9a9d5c52d0ff5)) (q (ReplayFast.packedGroup 6 0x29f440c8a10956f1c24a5f486584c649622a4c5c1045e168c8f392aa8517011c11792a31fd106467f48f250c2504fe3898548826314cc0b18fa6816b1b4c2f1407d80fa02d481f8cc48243168c88b40b580fa02d46579279192e4fb465b40b5993e01f60908051207e01f405a808919d902d603e80b5207e04c40c8923f1b7104c603e903f1bae40fc03e81311b8a115c40e813f1aea506c81f8d5e8353219ca68419180fa048481f8daa80fb01f402880391e96122c89a4089886a00ec7a5407d8262022403e8db30262022403e8121016a12c46b494510322354c0ba81a91b6205449308841107e1f0c80593a70bda0d3c6db81b184ca4e920d4c0b5024204c4044945124c201f409880890322354c2968d6902ea025405a81211b3e5144420883f0f8644d4142848f2296363c0a793a702660d3c00b8251249609946db4191824204c4044807d21e2367a09fc03900a2032c0c88435051504c601c807d00a202d486a8691202622bc11a81b12925022605a8051229210bc01c903f10ca374c2e08dbf1ade356404a80890afe3724294815123e22104423883f10ae516c3ce882b0a8237548778513050a04fc13290870b762e92044c865011236fc6b79149016a01446e98d59007201f481f84f31f6a16649529135050a04fc8a580a9005636540b7915323e2053c2e08841108e20fc42487c30f3a20ac3e985e321de3fa42898517001a307c55b81a90262157c06e836706da2f2a80cc51321dd21962568089229221949f68d551ad605d49d948659ae2356c280817526ee4f2c6cb886310ca1f0c4178e6d001a474c6e584f32816014405a84f302d6452ca079018a29713cca465149811243c602884350072032c145c03100a202d414281e9229502260c881211aa2368402880b5011202a40b78da50a5a50120c8c0b500a2032c01c8089015a02a424590f1016a0642044c03900fa014405a828905164524457846f011153464229260a5531d5436992a8a8a3368491f8daea83b19bc74b53b38a5a4eca9f6c94322114ece2808f8d211643ba872c48f090643924a1c82f270124ee49d81f3128504060808510a687160c6215223a6ea1792090d03f244604846f08dd726823712911d223016a01f40288f21087a11ba911c12100fa10f49d9821d2446370c6e085ab1b5e00dc9a15223a4464fb29bac84b1085488e9698257087a00e403e8051016a4dd489a8285027e123c05482f504a20f7c2379222a7db04849f653778a0205d49e5852d029e218c43287c3105e4ddc099535da6ba3b329bad495196d4b4e01b941c8d131a242db4b75850a4322250c43b090a124c31a93750c65048689a843d276608cc11a821d00a2122c01c8f4b097212845ba8257016a40fc969866f058202a401b81211b8a37046d793bb8b4e4d0a090c16f097e210441f882110764db465b8ddd1ba6377c7f9874328a20482969d3b3046608d4028848b00723d2c05a92d305164eec0544b75887a02d481f8285205e43242dd846f16e952ce958936ca8cf129c2528dd6824300dc6ad8d5f024235529b9cd97029e35c22fdc6350c6217ec2db4b43850a52ca345c6970d162d0a980c41f0af607828a4d37322914b4e24590a926ce1ac42db86890b22519c1924d05a33e4c04318411f84d2047a5cac10908d52e464488644971f09a433794d085cf03f40ca411f8cde0b9a044c11f01112dd605a8051015a123c81f8265274a2b249698b75172242b433e86890d8e2e542db8b930c862e3c2ed8d04a92f1ccca4b52d380a202d40548265274a4c641ef802124451c8639092d2aa23098c127550f89da0334075550d8d6e13e434985b6aa170eac07748c782e2231c8e95509a6ca4db2a83c2f903f9445691891150c654dde0068e6ca5431c9c2bd93ac9f4f0d6c95047318a6605a41ad80e702921c84398802b01a23e9c12951158bfe4dda804d009211d070e015802119ba070c078471d893a1cb42b5871d222954161328634aa07059420981e0aa031c348fa4de982ea37a2761c2691d8553fe24a856aa00700e405c9002a9fb07a412a54fb8e1a1522a7cc02b004203a2a7bc4b320f54dde1ad86350e5e4ddaa7ac0cb29e7056407454f18b323a5a8d8c1eb01fa46c2998c0f1266203aaa77c39b01e153b61419344a0b3047c82c54eb8b324fa2a74c7af1f99539e24e8e96a9cb1ccc24e8636a48312d4296817b24811876399861ca9c7116c027879aa9935324a70c88723e152360b5948ca9bf057c77942e7882a0b9a9d9c0b500fa4eca769c6051da5487e0b1921ea9bb098ca6a54db9e363c74356856aa8ef0bc4a3b54d9850e3daa7c1c2871f05535e7fe80271d255356910849524b1534e1428edca99f533c7fe54d1882a0b8aa67c28f1ed620e413186fd06c52b2617982f504a91d5e858920d159219fc3ab54cd8a72125aa65c21d05b953263859432a98f211c8f85465a8ca411a777c5ab1ddd53160fd81e32987098c7fe54c180ae11a2a0fd41f088552fe2f68610a0f7010483d54bd8d92197aa5dc5250a7d023e9108491011d52e6309847b097d4f3e9e791f0a96f00ac01080f0a96b11fc29f54b384c60b72801c167200552c62d5941f1d9952be26e9038a95b21047989432a7cb16849f254aba9560782a51c287294552ae07e81dca95320ac74354a7a726052aa52c4dd2449) (q (ReplayFast.packedGroup 6 0x18b61369458862721d43fb423795160a84189862d018e0c541848c8b13ee27e40618c5d046e089c3398a2893ef18b4478c2f505e64672316ca8b05ea0bcc316826d18da09cc7b58cc08c5b31e463684a9237a49fa189d2d70625155625d85551d2518ae7d181aa8aab3dd405743719eca1322189cc850626128c5458c7907de0bd42ff82f304aa09b49d992e109850c4e6498a8b18f20fbc91e85ff05420c4c18484210c560dc447880c286e312e421b82f305e2293c51d8a3d115218b41b8849713ee155409e816c8c5748f4189830908420c5417880bf149e18ac52488f1046e31ca9d9c257247911e623c885aa5af099c91ec2f505e648f2527c2f305e228ec51e8373149d328e13991fa98e728840f98a3a951731fc5458c7918da4b5c1798c73237a44cc25491d7194612a404c8fa5007e000462e808926a6322a9a4d349274320fc92a52d782e212a49cf8cc125ae456c8c38c5d11e2324a9cfc2f505e65362805c16b20154d2674f87c1118d46f663681791955452e189831705e60bdc89fc1990285443e01a9352a1ab0bd4179826524792a2e5458c78a0cb00f401850498c621c0c2a2500b8e664e82545ca8b18fd3d3e24e90d095170bd41798f4f1976000c5454f4f85ea2dd276ac5bd15570a3c25d85f90cd61982545ccc1051e3daa4fdc2f505ee10dc83248f1886e015c47849f980a2022203dc057011101ce039807b1e9527de17982f113f227dc1b389fa94b314cc9cf48f180723d2a28ec0eb067e03c20cfd07f1db905f6253914a800705f4478882f00fa344c6d99261107e210c789935d1b3e067c0018db0833f49844218f13107e210479884a70bda13cc7da84990b32184438193cd1e9e354a0bec8f1094e17b431d807d1516296425f8d19108220fc42b817d0afe345c7fd8d0f033e443c684419f8a4a00f402e84b9086e01f4065851d02be00c408785bb01d611ac26e819f213105f668c863b007a13cc86a8ed51a1e34240a7817c94b318ec4788a8b007a3f3402e84b9086e129c03e91f11082211c41f884310ae224441d8f13237a15fc89f900b14b213742778447155611ac2de85bb289e00c413680c91dba065418c85d30b261a34a664aab89f6067c9e590991aad296601e91f110863c4c805913f15562962805d3351ba529668f888471122017425c84370c7601f423585bd0b76513c018826d01923b740ca8319061604ac2e9868114b12aae89f91f110921f4c421883d107e20ec01e84a700fa13ec0cf8edf15564f2c06e8d5b022a41227e6c05d097210dc7e64aaba27e47c4421883d1e2620fc41d803d00ba12e425384fb1e76067c9e580ef1ab6043c0368aab2015492e18c8f990ba544fe03e91bd0c7600f402e84b9086e032c01885bb08d6067c925815f1dbe2bfc277913f2025492e8f888431e2621047988857094e492c6e4914b1b29492e9258d97266b0454957524b9ff6097c0908dcaa37b18ec8f888431e262104798883f007a13cc7da90d51daa166488b91bd24964b0612f8d94a497129c2f68f4f8a5a3d3c9d551bd84be353a545c07d151634449a08d189517129c03e91f11082211c410879d1515443e0a8817c9517017425c847708ce16f45458da71eae08bc2f24a8b8c1600d4610926f0885067e0a6803d00fa3b7c2778efd0a1a04248098a8b033e2c827e6d49d255a4f6a7a7c8f300123f32001c52511e63f340018009249523ce0058011249523c64178daf00fa34548878f4f022a00f402e84b90bda18ec03e8dbf096243546de857f0a4a14746aa815102ea05f43e581a68a3b10dc065815f006216ec23584fb1dbe137477e851d11e623c441e8480a1ab00f402e84b9086e13cc7da816b1dbe11ac2dd90d49e9f443c6c891bd1b7a36fc2f6825f1e9d46f66c8807d007a13cc76a88011aaa370408a8dbf02ea08bc3d5c7ab1f7105f63e0817d002e44b21afc0cb06be4ff2887c05d097201f46d08dc108ee5154233413f82aa04fa809d013115143568558ed900620c64a238edca093017425c900b034e2aac0b788a91dba43541638a94a0270b1c76e4aab8b7a177c99a846a951722a476e82c705862a2c0d08aaaa01747c442388490fa622440d39049289d164e2c985d29fd3098c098482f851601f4685828b1ae24e5c4178843113635aa76ac0cb1ee605848878ed48517404c145900b08ae01f46308c5d1a364d2468b91f1108220fc3e1882b1fd243bc005800d09f64ecc68e849b03622dd480b834f005646f46848529258146f61b091bd09de457a8dec361237a457a9d9c42f0bda490c68c500b8516402a9d3c82126d94e962cc93e2a0270a2c03e90131a224e8ea4a8d1aa3ab0a14a6e514b84be452a7fcc03323a90a2e14591f110863c4c7fc4b91972220ca145cdc100660a2a9c1c16f20894d2622b807d1e894aae24d843502d61ccc80084f31f6a187c951c48d0ad521163b488531089479e9219382a30b538488b514b8e2652b425f5149882a51e289ac49d292d43c629793489287250c98f50d581620afc05550878bfe436a7c5c00b248509361ad9259049a123c7c5503f895a140498f87431062219c2b950139b42402c02390132122388a809c0371b820a2e08a828aa01701f468a4c1f8066307a7d3c26927453ad606593fc99db14a40a8949a983f08bc75a4bcb885e14948c2931e974b) (ReplayFast.packedGroup 6 0xc2962c48b2589554602880a8aa9f00ac12a487d90fa302a951c483254555366bc81531a99552e5aa853d16d155267f58d94aa8f0f640ca544d80c212dca26554580fa350aaa1cd5b1b2e054c6e555419aea20bc6b454ff891253fa9d8c8011b214dcea608465096e16ea726d3731ab51e3636386c90f19303e6078e4d1b31303e386870b1cb521f643e8c0e98a7314c4ef4eef805e0952629c5e1126511862308c5318990a260aa825f0e263bba02dc05b051202a2904c6f72411086e10d85cf2761083e6d4825d1b19082e107820aa8370834051941a8fbf20143ef553f913646e4456528582464a12a9ec1790a4a2b9aa9dc1152a7354d42645537822a130ca9ac8431e264abaa99c5310a5e54c68af8fb4aa5f00cc11792ceaa5b05ec8e2552b8e4e160aa94d447222153de0bc94f6a19b012c25790ccaa4f1b6476b86a90c5d54960bc9178aa473c3432f5521850e3f22105c20b0061052e8a28f3b0a1613540a546f98df21d3a8ecc16b0c3911e62728479244d45d6280851a853f083414f4ee99dd209e2763c4bb1d8d459e24491d8914319041e642018d4245d48b388a083f317fc12840078402001c0fc545f8b56168c72c50959d0e4254766537789564dda845c52d02ea12ac9fd908b10c60034a2f4ea78cfe3a9a906cbcf06ce2fba7bdc6930d1a14e263cc8571e6231e2777cecd1796209423f8f7a979700dc7774acf89562f2a561c6930d0213e255dcacf1576144c5614e11a41a0b92625c17902e23842230c46116da176c5b744618bc2177c625410b9e7600c4230810b0a214d262549348a5b74b6c8c34fbb82a23eeaa8fc49b262d54760c38f7081bf037c57c54178002308262cc12b05cd29c639d8a70977b0a747494bb1a1661e9c201c82126d50ffe178833d06490c16201830507fd1c061c483771779123e246848f0e012c3e5878bb10ae22e8a5e0c36907060dec5e04c55a82e315462c8bf8aa37096c6bc54d780ae11b401d908101163bf49a794c0a62700ec9895487a232472493047ab822a1eaa75bc0331d6d023601d846d00ae0232a0bc741282d4ff63af93fca2a712648a950f5893a43d22c3c3310b0d0a2e0ce828a894310d425053558532535a91fc42f290d084e1338212a2d3032c8b44a3b807228ea761c9f9247d04363378ec280a7014c086469181661a42851c60526a9135e08490a2820b041426b4cff80e633fa7d0c5571f41187e21a861e8c9712c432547b183aa1ec2a8cc6f9092d50ae3ce87aca2b305c4272852922b2216ca158854aa2f061c05b88a8a9c3538426051d78946475c73255158a6600f42798f731dea06ec81c5513806e4d4a866c6630cba09b42de90cca4ff12a493f54f38966024c74f87fb00224462a77d21d0a8141869a59287090641829bac2291136168c9ba84e8a11b2104846883ea9d312a499f4f379e6e130a9dbc66f0e4e4edc87a479f806a1e7aa70c8431e26495e1139256a49f00cc92754938976524aa6cc231171953362f6918b222d531e34985b2a95b096c0fd4f178cba3c5c7f35445a0ae51143d9549d87ee3672a4dc48f0c5d525e76b93271f61524e87c86050532009c0148497015e41fc7b55179896a45e2890d1211ee552463109140a6ab098c9aa5075803e41d2a46c2f1067a3d0aa3cc89501d151ce3698c129fbf4ae47ef86478b8217b42568646a8df14a4a2dc17b15cd51660b79050a8ab183421f5451874a0e4c129544f82ca09aaa18c65707ca1d4211fc3e3047d505e62a8c59282d506e1f1829e98b31d7c62c54178eb62fda62cc76118b14ff63ad8bee857b0af41a1946ea4df169c93753db9b52096c6bd53b3858251ca942c03925094c763a18a0d103229ca2b2c53302c2159232cc659042e164a1afc53706bd4c4e9a5846d00ae46a476252e19f7e1c72845ce6d21163e32965c0cb2221454e01d80cb02c213cc8a98aeb95d63b0293fc4c123723a1a87ac72721e947ce8cf862ea37b149498e4c7389e21a622fec5fd091e015c98b8c73099e11928ced1f30c5d42363e18e9f118d181e30385b2a07710dc21a846f11b1400e8238035008253a44144f758982210442b8f3128613d963948bdc9d8b4d2c83593168b2b08542ca85d4997705c48c34c79a076185a575c16b019653bc8994ae989e6400a573c4b30a024234456488fa92214422c3c1a318190dd63618587111d0a5e14b837515d62b9c1b48ae895d70dec1b78aea81ff03f407f80aa98e7457c9a54b0b815a0f8c0554ac9893a1c9c5ee4a8b80824c4a52cc6ad1e39292602e84b908cd1a5e01c82f105ee048ca7940738d2e01cc64547f780723b1234bccbb21aa1a5c65d8037247a1fdc12b826d18ba31fc524822711e20abc6608a4f8fde531a524cc7f0f3e31b217ac2f505ee10dc965469780721a5a51ec15d14b128ee09194168d2f01cc11b86850d2e0bc417b812301d2505c0b384f8944b01f406349ed85e20bdc5854073997628ec0398c5d008212a43fb826d01361ed478980411d9632ca03ac229055d01ce659803d147a435418a8309047210d463f822900e611b434b83170a1e1a1418486df086a0bd417b8a25145600c403a851713d928f686a849b20660c54184823918fe08a45a58623247928ee4fb8c6d007a27e421a82f505ee00c402e8c5d19264cb463f49f7a1aa32ea3fbc5ff1591))))) (q (q (q (ReplayFast.packedGroup 6 0x72c4e34d7793c61d744f04cc9805e008c014802d11b9331e6638dd12b5a139421b91831b75331e6bb816b1aee10ec21c8cc9198e1c8424284910ad6137421b8dbb2b5a460e6e391831135497e2ef88e49aef10dc6dd95b51b8e35dcad98d8b005e128cad684c31a9220fc92f8e9f1d4609b48648ecd1bc535de9958d76ab6b4cac6e38435086e36b46bb8dbb2b6a01f4a148d20ab6b4cac6bb8d9d1b16109c1f7858312fd56ce6ce932b05420fbc21380bf11ad0e7e1cf825286ef07c4493436986ee0da41b6894a86ef24f41bb898aab6305bc7ed532bab5a40ec21b95b31a9202cc69080352b62371c6dd932b1b1556ce6ef95ad2a12371aad8d5ad207602e405b8d211a92377cad7c035176156b621a8dac8c6b124c24282690c69497e21b925f1b7556ae21b843508dd56a64c88c1b11dd569e481896906f2262a5d8c22f17615176178901f28ba467a794c30f1e51568e12f8d96aa9f14cc7a74665850e1992a7cc16f23bd48be0ad8187042544761ad8267245d3e7688e8f9ca8d303b4a3480e8a95f0554a8053d1a95e356a903d5a31e1e197280fc43b203d42f6077950b1a05418eaa781489e933cc442b8709296a418a16bc34305ae3cba4acc75b0dca481a184c30b061a0c24188830f2179255e4ac876112ad12067a48480a60b134427c512981fa0f9c0ca8f0d226616027c0c46d0ba93cb607b83c50ff1322e09d83df19150b261a182c908413c9e19d83a108412de69b48630918b3cb40ab87c710151de6982877880bf017c23548b1a25202c23bcc32b260519365bc83db0ef20b6cad2864d07220e9438c865727a2231238cc1cf1d59195638c88b10fea4c0a326c2db0ef2193478694570df6195c32a95a71f012de63bc94568ea300dc912464d85b61de41ed8f2716f2073ca1887511e1a19341ed87792b4a53e412a55a78c523e1a982d3050fe1569619d83a10845568e32e82170cc5568624d844ea8bf16542ea843b00613f4e27684f51fa5396ea2f8e5aab3f0c7c11c559da67a41daacdc2872a2119963028f6b2a223a54332541f8b42507aa7fc73325da55b4a7f55998a6215aaacbcc3f18821d845f546af8af61aba812c74f204946a674485b293f7126498b84eb09e24d2c02b846d00761234298846313f646a434c55959dae4c9c5c055939d3e17b43fd80111d794eee11493baab231b4c8ba4b918b822e449cb53858bfe4e0613392eca2db3efc8b644638d9a1b2c23150f1a1e24e12624cf132701311e6238c490ec22fc2ac7c66b23f15636187830b0331562e1148a28ab131ccca7f550baa1603aa575c03d093213cc57555878e52099c5ee5585886a10aa31ac72f0c69560e01a8c66ab030e64129472f8e3e1cbc7cb519b806a466aabfc1e905224c62886c2270066443284fc257213d22061048643110155f61ec819885630fc412c82b0a3bf056c10947ff90ae1ffc8ef8544a39712a49a984c10002472aabdc1610a663dcc8b48198aaf315dc13687410cc5439613290e51d9142ee8e790ba9d8702cc76155778eea1d42abac6e906a93a6e0bd8adf0a5a3a6aab9c231253155c601b9298aadf3b6498c50c586b6094c0f590c4aadb1254396913aa9a32c2c0ca5449806a417c85953f784762d2a030c0610b9e119a037c4bb00dd4e7e2929099070a14fa8a8c4a322a14d7652782aea21b0104886513d937e44f2969d29923f6130c5c1821f045620fc74f8099079e03dc3f0406f8ab6154c2b0806ea47b17e433593ae832317b40c84fa189e23e82915c6d321c3438441351f79ed6544474a51978a52216a86ac47718c53aee0208eca99ff13bc075455d80da145c2f3454d8aba15323b5c76b23ed33061a38f1c80e301c40614cab87c64fda649c6ad0699322e1cf9196990b1be478a863498ff11fc915447b8a0211fc23d94d110ce15cc31e926123721162636c4a9094e351a4fbc07708c2322a34ac55b09f11a2e2ac84f888c311844fb8c7e8d0b08bc75d4461993631fc9ae868a85e73a7c56f407b8b462db203bcc7f00c7326c0318237192640c40318c9300f631b2031c03d00c601f462e89431955018e22b80730c1601d434a8685062a0c2418b846100c617542d98cb30b46302c03b82f28d174e7c6604461886a3d2a179c6df08c101d603a82f318fd01d603a8257247a01d412d8cfe85e7435403a8cff0d16326c11b82f304ae0bc4209816507651a2e12f8c848c5b017425c944880eb18b44fb8cb300ea4b4c345862d00fa55b462e854919251a2e18b805d09721a2a969cc9b25a631b662e8c6d258e32ca969c0732ada4b4c03d8c6d192632cc2d18f25a5723c9488b52d3aada01cc9698c8aaadb01d46604ce5967a2da43ae8761188d23c613984b520dd1fde17882f70fed18b603a8c9b00e6182c339407591e2339464d8cb318da12a431684c3108e1fbc03a4ce5a73e31fa347ca2513f2339230dc3e702121d4c347850e8c0f186c30345fb8bf610aaab5c319047153fea7f92ecaad30f5c1618428aacf0f5c1628428aacb0f241a9530d8b6e4c34227556387b61dd421455618f1619e2aafc3d907ae5542aaec25b1b99431675a835f2189552eaa58adaaab712440184071817e01c405853b5858a4322190c321276955666e58d5b02a235c2aabcd0d045e3612aaac49b08a90d561e583549fdf0de47f75553920a) (ReplayFast.packedGroup 6 0xec624988eb06ce0e7e10d873b076200bc1cf48eb91d60d9c66389e50ebe27a4107932b092600bc4738915849e124c01794310dfa094a488c029091602ac056865710312426249802f1211239e663820f2656086c249802f2306239c484c2d304d602fc33a839d21b924064e3932b0756240448481cb11cd24061fb83f3120235e2484c4351c2e24d4480c2d311cd23ae4758edb086a10e448089078d5a13e2480c023005a42f247fc43b086a23fa475c367043610ec21a88fd11d623fe35585b891fb124c01795811a0523ae47589d1129607d44b348eb86ce086c249802f0e761aa439a86f70762094a242c4351b510d9e24288ff06ce22544894485804600b417c80e906ce3b6c489436786ce083c481821b198e1d843af8915121e245c90586b3120e14644758585121e07444654367841e240c6638491087610d421c8029091600b42ee848512261d7c4878917122215643648eff1d421bc403a89070162051447e87211f2e3a5435a890111fe0d9c7028df10a3205c447588cb03a2385a242c90f041e240c2ee877d11d615644838491090a10e421b94db061e143c28a89088bbb331c2488485004600b448a856b0ec2244c64994788ba3008c01680e903a6270a149c02f1ff9083e1078293074f0b44249802f058a093a167c43b086e1742149c21b0cf2083e471843b086e0e9c10782cf1362175410d843513ae2754249802f1b4e177415e829319f517762ee8ceb139a1aac66049d7859e19e2107c21b041e0b6c33c420f892600bc66883a7043610d44a3820f1af50e9e249802f28a2570410d8023005a0e9c16d82d52b0a275c44a8cc10d5a03c24ebcc5313990e9e1d389d72b82124c01789d913b6277cab4824e93bf10ec21b830d0686175467749db843619e24ecc895068e3c6c1dd83d508510e9e10d82cf005a0e9c1d080231e2227840748cc71db61c644ef83db0eb6278a4ebc023005a07240e78f330046124c017802d071e03a210dc21b2b81274e1338252939f27144e4875b138d0e3e1c78252927710ec21b86531d2107c649d81ef03e225824e5c9c70eba27224d4c8f7138d1a2e359868a930b279c3ae89e492e7331c3b0875d1032279a4a2ccc7131626243ad8819131924e649a8e2f07ee385a49ac3f107e6384a497c1cb11c923de3b089c48e5f23ec3b088ec86d302b40de80b085270f5412a421b852625cc47b821b0c4e18841b4843b086e275c4e789490fe607c449a436992e6086c313807505260da421d84371352178449786c90e5e24e42e8c6510ba124e621a8635128924be03a8cc712721d7c4c289cb125e274c962867693a70d0c9d949cb887610dc36585d50e5e26c61868eec927310ec21b89db0fe624e24c2c43b086e26143f989249353188403a8cc7087610dc4e586cb0ba21754328872f061a0c644e984230ebe260a10dc8f712e60a4c1b48cc7087610d421b89a9043a26c42e885d50ca619444ec894d08e6086c2f089d10eb6274a10dc319061a331c21a802f004600a44f289e70eba26244e2842903aa086a4ecc493005e10dc21d829312e626c42e886530c46093a4d8c435086e570a4d4c8f712e60a4c1b48cc71352275cad989d9125e1d6c1a189db137a3cbc0ea88e0935310ec21b85d1087610dc3f98651126a24dc3ad893891ef10ec21b88f70baa0c3437048f7852610e421b8edb264e23dc4d485150a1626c24b9c293087610dc4ea85d5061a33a44b94ceb99d6277a149c29309261214a938e4e8bbb17744994e4f852625ce4ef86d3198d237e36486f11f2d233e133863685270da4467823b052625cc671808311be176c4724e4b8926122c16b83432ace199a671d511132d25ce77388cf852610d421b95b885270a4cae288cf0526571421d8435004600b421b85b70d721adc4b9895708e602040774973998e1b4c49a49578bbe267a31acd8d04b235ea149c3690c6a10d421d85b70d6e1ae43118493005e008c016824f05263abc077494d933e268c3ad89a48c6b0da433b44a192ae25321b4c02f094256fcae384a12b7a188431184370876338c2e88635198e10d4ae28e51276a392c727836924be25cc49e8761129525ce21d84392b7625cc4c5837b0ebe259cada89e8ab7710ec21c838907061d6c4ad8969131a56d635c8e32a4bf497c4a44e4bab76392c2ef925ea76b56d449b525f93ca0e0c4c448cfa4be233a728c02f2769392e21a84371c96170472855c7894256f431084370876338c2e8802f2b8e4322ae2c43b086a5712ae3ccc7087610d416295b32b8b1aac2db55bd886e10ec67185d1086a5704ade95c388de2662ae0c4351b4d56fe16090c8ab7b124c24295bd04ca18daadec4a1092610d401784370c4e093c16095b9ab7211bc4cb55b9886a10dc2ee846f124d54462ed899e894309942504cef93be2754675c5df126533a624984851e363c74355862e99c719ac21a843708de267231accc7092610d4245863519d6338c677866b1cd1338e21a843719c61b2436585c113b61d0c6744635892600bc31a95b905825442ad9d5b313b156e61348493090a18d403a872f0c6e10d421d85b70d7210dc23795b8ab7725244a285df124556e649f89272b6f07bc4ae55b5924a1d8449a55b393ae1d844c252d792ee267c3b089a28c6b4b5c31a55ad83e6258a995c9e113be1d844c3518391ce)) (q (ReplayFast.packedGroup 6 0x9eeae2827b139907be107807103de0b9c19f8ee706ea56ac4d2437591d63c3440c8fb30dc656acae2863b133a249c4c78997132225ac32886a309960bac1ba899883df083c03881ef05cf3b9c10dc21b2b8a26ea10dc92b112a23da0f7c20f00e23b9c107807105ce086cae295ab06ee24b40f7889512c10cfe21a84390d5a0b342ee84f885cf01c4663843b087235dc4aa891f11d60f0c4db86c504f627349b486ab12660d34719832f040a0a9c47c896f03460bac1b68f2d1e0d09ee7738933112a56b210dc20f2b562414ad58029091602c410d893f04f62362166c4350872156c483421bab56072c46c4177887610dc4cc87f3124d01c6663876107d200a42458913265626a410d82cd00e225c437e9431016205dc4a4892f11ca09ee16980be82ef124c017931480e30b3466383e90ec21ba41b682e70e5e01c419480dd12c901c6663827b07d2086c19f92fb04f626a40e382eb12420f141f4932b0876122c21b84a111ca01c44a482a52aca201c40488050fc620541fc8177040608242ec95b282ef1ef40bb827884f726a40e38921078a086c1f4932b091618ec32886572b66128410488e500e2252415295650fbe09ea038c2d300e10b9e17583e9198e1d8410d833f059a24841e2932b066203dc17387bd06cf0d9c32886572b66082425043678406331c21d84370bb256cc10492fb09410cfe663932b087610dc36195b30ca2176418c875485cf331c3b082cd12420db41e288071e010b36663821b13520fa499583e712e6304432b95b309420f9c66387611e1a25c44b98657176610dc30d8c11186626e40da9129198e1d84104836d05d623ec19880f906cd083e663876107d2008c016814d070a0e6c995821b053e0b9c07488fb220203ac16681a512e20f0419f892107ce3044107433f886a10e409788c50a7613e2173c14d198e0e6c4d4821b053e1d841738921073a038c19f8f0d12e10e760d08385029a008c01680f113560b3429e8971078204bc462439b829a008c016839b19262254078439b829a008c0169478841f56cc10786c3029a331c4d4821b053e0fa499583850ec210ec21c853b09ea38cc4b882eb07820cfc07188fb06620694462812f124225cc26b86571372128407c820906cf1ef44038f02867f0e140a68023005a2594074832926061fc4401957512420b9e1f381bb05cd083e3618cc704360fa49958761086a10e427c8ee10d764804a18896513721284174832926060f0c10487f10ff203ec7d9892083eb14544c84197841e07d40cb814d004600b40788c9301d1083e44a81f583ea331c1078435086e11bc96b42cd887610e474a83011c650a7e248802d1e1a052210dc9850ec21d7c4f441f58736086c1b38197041e331c0fa829f0e7507d635a802d029a124c0178023059a25fc2ac80eb03ea4172178c1d111ad0b3617886b511be00b40a680230d521564075833f05990e6e0cb814d041e331c011802d01e21acc1cd855912fe1aa44e186c90de201d47cb439b832e0534011802d01e21acc21a843909f10d9e35a86f707361cda166c303053f124c01781f5875a094a0f8c43b086a3f720cbc1f106ce07d40cb816b1a05065e0fa839d03e20d9c107821b198e124c017829f0ec21d7c0cb932b120224544f44197998e157c1d78196853f07d41ce81f106ce086c66382cd053e157c0cbc6b5032e1aa2166c493005e0eaa14fccc7043610d4107932b073a26a41b38493005e23940e583b112720b1c12741f5873a07c41b3820f0436331c21d843508720e7c2cc83e50ac24cac4d48da90ab61af40fa89e512ca26143078e3312920ec448881f3276a124c017829e83eb0f941cf85990ac20d9c0f88cc7073a26a42ad86bd041e4cac10d843b08721d843af896713d238cc0fa88e707690a7e166829f04a907d60f981f5126e23fc4a5456187ca0d9c0f8855f0ac223f247fc2cd04d523f64d389c50a32144c47a8c1b135d1aa64e4875f13890f960f8836707ca157c35488fd0db624aa47ec3e506ce07c42af88f7073d0f961f28485ab56268a1f2c39f07ca56b424288f783e6257a242c21b086a36a41cf860f06ce56ac49f83b111b10f9677395ab124d0e7e1cf95ab132d0ec60e58908873f10d410d842a873b086c21a842b03e20d9c1078983073a262c2af897e873b086c21a83b11b5207c41b3820f198e183c49e839f13121d6c4c6897f0ab625e41ce892503e6256c06e851911d90e760f883670436124c01782cd090a05a41ce890904aa244414fc3e50cae0a7a242c20f04363a3446b439f841e07c41b3839f1dce24921cfc16b1a0607cc4ad41f186ce07c4249820f090a0e7c4c54485841e086c66384350856260c72d87091b510eae1d595808763083c4c341f186ce10d4663821b0762303c0f883ab073a12140f88435198e086c3b08703041e4cac47b8e3105a6239247bccc7043610d43b088f707ee24bc70c4485843623fc24289cd12c607cc773893291d710e421b850a890b086c47f8cc7086a36a438484851cb624b410d8435004600a47888e591db608bc0438d28890b124c166834b04724ecca7e41f18436124c01788eb03e20d2c24293b3049d121647f8947139a183c24241f1843623fc21a8da9122e23f430781f11259245e10d88ff124622540f848eb998e1d84381820f092600bc99589151309) (ReplayFast.packedGroup 6 0x5de12a8397049d0396873824e80e3105c3cb402d84be546a011d5ab133a008c0cb828b133a10ec21b80710fe6080419f837700e2267410e8201087610dc3f9833f133e0b244d281770046065c3ac89a30dca26543c5802d12ed01c61998201133a008c0cb8759086e249c4cf89570bc226644cb893b059e4a944a789a50c7619a41e8807113461b940728e1c86672674011819705171e144ca4201804610d421c84370a160a2c4ce8023032e26543c087850eee1e2c01181970eb20802164c99d0046065c3bb8994840326944d1899f12ee1a74100428ba2ae395210dc4a316f5080619986d7116a4be20fac3db068e1dd42124023886a10dc237802283e30c3c79141efaa8237141458dae80e310ec21a9480805f36c42b68d3e80530d0cab582c8804726544ce8023124e05dc0f7899f00521d643c587810eee25dc4d189a50dca00bc016c0e5067600b44a740298046249c0f7899f00ea331c03889a3005225dc3af89a511be1acc1cd41ef8f0a3b9a072c0710eb21a7421d8435087222e4434821b131e1adc27c8ef10a76182c38a402d878e1b940388759207610e421b92f9005a1d12017c3c70dca0ccc03887590d9e40ec21c8437132e338c1c8889f10e222dc44092f90e8a253c016c63b0a1607bc4c88571123500a63c0843b086e1fcc81d82d903aa109c2c28e4b0e6619d2011d03b03ea267c01182a1005200b44d18781198e00bc4bb81d5084e161439980c70f6100be3af82a7134a3bfc4a7402d83ea267c4cb8439086e01c43ac878b0eee4c2c4bb89a5113e0a9c43888b7129e4be449d89990a16455c2e4402986ee268c038869d0eb21e2c3bb8977134a0a9c15486e5078e253c49f893b0c4626640f885df12ba4c241bf8201113e506445b85ed0e89008e0fa899f066e00bc0118029005a03941bb89a300e21e2c3bb8977134a0e4caa9839b086a10e435b869487270f1c37280710eb21a7421d8435070a0fec40a886912b21c5c4c7860b1de10dde358839281cb07d44cf8997073a03941bb89a281cb0cdc0178023005200b403887590f161ddc9858977134a22940f983c70f4225741fd80e5070a554a1cec1f5133e0e6e4c7821b8a261464ad441f5887210dc3c2821b00e2268c3be8f1b11de0c3c28781f4872710ec21a86210b710e4634f85db0dad0e3e188831d08410dde21a84390d150dd671e8e350b8238fa1b3c1d31d590ce61e0904d06710d566cc82591b0d0d4e36386c90f1d0d360638e56867f338c4cc433b8c86485a19cc6e907820db41a9430781fa55f2178cd8d0e26368a175cd6d0e263592173c7f7246d0b5e2ff911c856f05a4357429f84d24bc2149c05726e509ee1c18700841f12ac9fd42078f1609ea0f7c2bf2835073626a8f9a80c312dc03040718e0601c20e4c4b7293d071e24485fc837728f43984189893a4eda0abc15122b1000e0ce8002825f12c429540f58d2e0622038d5ab00e1014e029832480e3267407a820700e2331c09782d7129904be1038071025e249c46c82db0c9a3cbc49f833b2b6d04be07a894d198d03d61038071041e0d1c07a95ab134a3cbc16d88d881eb081c1a38071041e03d421283db13c503d6103834700e2083c249802f1e3a19fc4f183db2ac6566cabb40e182f6352a038c07101ea25fc07a807101c207bc475897b05e225e428a88ec81eb038407a81cd03de00b401181d301d503d610780f507b6272207ac0f51fee038207ac0f501c20d1c2118493005e04bc1298393092600bc1c785d0825f03d4070834708460e94ad285d081eb083c1d389e3080e03841a380f50c7255da07ac49305260adc777820f074e3c344f140e182ae038407a82e7041e0d3466440f585b607544e140e182ae331c17386bf041e01c421d843500524cac4c6897f01c223b419c81bb12d20bac0978945036a0f9c7d981bf0c76195c328866b1eba0a7c0cd867f094256cc2d880f5079208244c1830710ea4852097c07105ce25fc09781bb841e01c4786898c81c30b9c038897f041e26340ab819d092600bc0dd81c7053e038474a959b22d5055e1078071039226347868071039225fc0ab81bf11ad055e03881c905ce25fc097c19d01c2072c46b40e180e224644b486e91206569c1aa812f100e202c3fa87c702ae14f44bc80e111da038c4ad832d260503861e582eb041e01c44c68cc726560d9c07041c9998e0b9c1078491005e008c014802d039205341a689cf138623741ed864d037a1c644a0891d028a23d41c5833f12da0bac1e59575100e0384a2b8c110cae26f41048952869b07240a68491005a07040ea81d3028a238c46688e911920d3419f88d4869b0f6c47182eb0dd20de41e58355100e0384a2b8c110cae238410488d2839307240e681d5119507260178023005200b448781c911b90cfe19f8e9485cf01c44c482e713890cfe249802f0dfa0e44a18824e85cf075447242cd86aa4bf4403420f841e331c3a095ab129909ee18c830d05b60754214421b932a07bc4c7420f9dd6081e03895ab12ed01c666380710eba1212038c071090907be011802d192629641668f3480e3331c107807103de081c4e589c3286219fc36d821a840f07bc1078071067e571413d95ab1276269447594310cfe1b8c37e834d0db6249c4c7899711de26444b58999065e081c35180f90d8a132c17583c1190d))) (q (q (ReplayFast.packedGroup 6 0x1fd629987f48fc712743fb408b8a3e045c0458d45097a3504930883f1076083c69880a58a661aa2045c51f022e00dc25187e3093a226c420883f104220ec22084dd101220bc04581c51b064f2c3fb8d4c811710f428f94291a36014444d88470fde17742cc8117100a365c6e9846f26ee4b2401c8d5b043a14cc7b9808b014a1aa2404c49d1bae083c3fb8d5e900f1664402c5ff04ce53923fbd3cd2a5615923fac16305ad1f8e3f18de08fe717e485c47e3905e031a3bec77d1b160fcc6bc463f970a3e1208bc51f0c7e045a3e3c25f0e26055463c47798a464882306c26306b64a5208bc117094610bc28f87c71b96350c7fc8d1b00fa01446c28f75098a365c420883f109220ec3e987e30976181414c8fdb02de18341ad8dd31ed614942ca942d0aed18363ea87c310ae096caac8d5b034e06ac294872f23a641141f585450c1a0054002877903fd1f8e251807d098a20fc2178ddd0ce617b46e9857f22791f867fd90a31a1d1f7e0a890448f8f045c6ed4111899221243e9883f1056211c3f78841094604423d1c25f0e26130442088571e6240f23d0d21d1ff51c5e443817384be50d208bc51f022e05cc03e8700803f007c8d3417382e6147a2fac0370885045e28f87a1022e05cc6d385f50e03350c31fd17f1ba517d624d84a3098220fc41d80510dca17ce2918dd32b623e321c6c16f281905ce7fc8d1a822f182c251851f046e372c3e38173007637746c28cb5196e32c48eb84c91a862104423883f1092215c40787ef10561f4c0888d5b0bfe045c1c68d9704ce1c021c6c1552132374a08bccb700761374aaa85ad0b5e032c08b8d9702aa0fbc9488259035e05bc08794a7071a03ba0b9c51f0f42372c3e3860b094608dc6d58d7b191a32248eb84c91a722104423883f1092215c3f7882b0fa604446a881730bea17cc6c645f582aa42646d245f3991e10bc11b81171b4a15fc988850108f626b20b9c4a30c16323464484c91082211c3f7883f105621243e981111aa2475c69c8c8f085e137408b8d8d02aa0fbc31f81af0a2a116c7c58da4822f00e402880cb006207a42ff82670d62057c093411190ae10bc0a8852927ae1cbc2a284df09ce17cc2fa863f0f4621bc455871707ee52140d58111022e14540b994e28f8f36143d8d32d1a3518fe1f78fcf035e18fca1747a1894600dc3ccd2271b95049ea078325024e3d1a3bec3ef29391cde14c824e8e630fdc26088490fa656c40d546e790ae0544294872f0dce1512397c09523651c666c08eb91a2d1c0684490c48a3f147c6b4465b8cd61c02295c44b2175147e32d852b00fa147a38ac26515911c06134871f23f11bce1ae82528a5714ac68546f18d7614e2011c02322d91536011854c8417008c10546e580463b1a085c02302151b8e01190de81ab008c06a46d78046491a364c0231ef11b1e0118f4a8d77008c37946a980463b2224bc023092d034e01180d28063008c018465b8a3e1aec35480970c76358c12d8d710b4608a444d868b0726210442385c51e621f543f7879d000e10e415782b50bd20cb41e1876104ff0ff432d827e8d7735d46b186a926ea35c2358c357052a0942354cd730d621aa424d86bb0a3e1afe13395870bf212ec14c9345263216541cd86668d7b2e4c0418a348d7714ac68586a90d62126c359851f8a3e34ca359c0230bf2014425d8ec705323f6c83f8f6b0b2a1984333866907ce0e6a358cd711aea47c441f882b221235ba357c29924b11aa66b384a30d3f3cdc6b8469780560324a2046958cda3b4a0c8c5a303211a2e44d85a328e119d674b803727311936296945a8c731c2c310d33d0c31186e8da82b088fb006423e90728c2b2ce4606460f869e3f222fecfb724a9178644b883e8bbb128c01b8c668bb309cc12c822926b910e62d18229087117468af90168b93149498d85448ac317041148b6e8ab700dc9dd453d8e5218da295cd69237e35c228fd27f1add13e636594bc89af14046b744cb955616545ba44a1a6ca110a249c25909230fc415a448ba6da40a4889433f8046126c850958f051e12ec5558ec70de63c3c8af831f061a0c6429a833e890b1c4c30a8f7d267910ee02084a900664b4a21cc619000e0dfc15a443789920fc47b344358b32405a0a3c15b06b6051a212c49902ba15aa211c023019641921fdc159261d0fe642987ec87cb17fc12a42ef81665542176c2ed05de1e621edc02321c90f2e8369032879304e400690be878f1adc7e343c18afe29b21dac4dd250d0ec68148ecc875f156c2ac83bc875705e498e43a7875a29521d2d1c92a490e7e2999336873b0cf48cf42199eee02fa10ac023042a0864018439b80463f9ca8c87528727168c911889a86ef10bc292901c867f0654458433b82de2b9a167c4a3043a4984280883f108620ac41e8e6d08b200fc2ef8087021e147a110c33b059e099c13182571b0e555c6c48d7f045a08842d1833f1afa128c1bb83931a6a3f6c0b784c3108220fc798883b0c2611fc7c68d82872735f46bf8c81072331f40cb4377990231f40288d35032f4b6ca9f91ef01f6065a19fcd871afe015c25b944d1d1211942358f811af63b344138823111a210ca5c433b859e099c13182571b0e35fc19bc5a323090cce1e88ee8859f098c6c242c988da318a145c35b02b64e1c12a4201844e555a0cbc3cf0fc1) (ReplayFast.packedGroup 6 0x12341ad82b7101e147a167c07d1a8200ec04584570bd20b3c05c851f22a6203a3e4c08b113620fc41582a11a3e32fc661807d1a8e15b4376c5c5032d08b611686d50bd115be44d88470f3a22444208f31107e168c25185c127da17b48f19117297e191c802864511e6097c36986d10dda0f4493887468653226c41f882b108e224425185c10bda478c87786450ade23ca138c08b065209c46868d871b0231f46408d7b1136126441f883b066636246c1927f119634d2199c5a3113620fc41588470f3a224425185c1257217b48f184e90c8e1914027804d045a0cca194c08b065237340459409065236a468e87c9093237549c784c9009620fc6a2883b119712eca0686c902de148c7c648b589464e3c28084c9001e0004420883f10861f54415883d03f611642cc85db27c22b8a3e4c08b0f9237849f68dd48f93022c194c2291136168c12d868b1082211c79887d50fde1e7421c8613000e0ad42f485f10d420ca43698654864f19ac143826526322b242ca86fc8307032c01c816f0a3e060c091815923be1f2487483270f7921de26e8ae08fa3061c91d47b18da63f12203c457080d1e66399849b0cde105414f958906a6473a3a9c5af0b5a4b82203c0b9080d1bf614395232a41177605b85dc880f19ac14382651ffa54841718595080e107c32f86fd0ea51c661f38bbc8d8743c42b5461d8b762dd2045c08b1ba517767a08f5f24263d8c25d8187004e1992045c9430115171e2be8a6c87db09941f645a99d3a3c12045c08b0b5201f468d45a98b52350a2cec67114d90fb605b81b116ea0a1401382e3015a02a42099367030e43fa176c4f324f5022e0458d8484e34fcc6c34129a44e3722045c12924ba022c68d42258e82468a045c129094600dc045879881f7489c6e7408b825217742cc889b107e18748fe808b04ae096407d82250bf253946cb4225900a366a07dc2571d3e0d5438d804b1d4609b40988d5d217e3752045c129113620fc4158e9f108e1fbc2518037244a13742ee859d0b3218748fe8457011610bc38c809300963a8c8c3856d115a0bb413782710d86171c07d88770fa2089415a83f507da1ec445a92a124f619a46cd48b5900a36723d8cd9924f6378a38cc61d08ae022c6ee90fb1a85187609491fd006e128c8eb84c30bba4cb441f88430b323c4c38d87b104ae096430e8d0f100a1c6230ec4570116128c91288cb09ba22d40b4861c9107201469b47b191061ec238cd2270e31220e09484570116220c25184c3107e00dc465c4a3244a13742728dc926a211ec91f8d56910704a48fe91d70e36128c01b922509ba17742cc84570116350c4028d971196220c6ef48cb8e4e15ec83e48b59b2a11ec9a8923f1a9d220e25184c3108e1fbc1f882b5043a1a4238dc0c71a8904a60948d84884b1c6c3c7433986da0ce2094cda7116a115c0458129093237742128ddb1196346c2d48d430166374c28088cd1bbe19dc3a18a63110629f2466c57b0e4e297c988850b0a5e158a465c047271e374a212c4570c16096c99691f1108220fc7988e9f222e50cc73285990e06109457186731a864c440598dd31193140453144259a0e34646308c5d23e220fc41585ed094614049c7923f08b223cc68485bd0a463ea4a448425221603441b08c72916b04a46e58ddd1ba60a5623d84a3098220fc217943f271d070614a818d05dd04a62d484a308ae022c0948d39097622d468884c32a3a3dc441f8d511b4a05bc41d852d22a104a66c284570116350c6e984bb1196372c24c8cb3196e115c28088c91a3600ec0288f71016643f40c691450252297c043857b03823b9c6ef839b148a29943af8a669197128c260883f108620ec7898eb71a363dc46e9816f25b923262518eb7210a48a2462c16f1eb6354245bce6d1ba916a693f8dd2876b16641da42fb84b621bc3e882fb0b52089400348b5a65a35ea1b8c37123d522ae82d8eb6914b193c24b41739e6205ca44fc079056d22069d387b285fb128c261883f1056211c3ce87ef10821f5412d82fc90eb078c39b47f9869e07e22f0cd79005a17823f8c16f22a11786389868a88b71784930432da3da4e5a17ec5a3094608a48f585e5000e17a415a82af0d86171417486a1065a0bf41e187f10ff20134282845a90e308bc3b648698856499a2f9c5a10be5214e9919260902b14a47bf473f9e6241dc8348f488e031c4ca5a8fe485470a8c5da45f389ca10fa08bc1552585022e251851f022e022c39f84c1107e20ec6d38ff91a361c0424c84bb00a217cc364480f843645fc65d8d588fef12ec36447e3aa661b9239fc89b10822084766889b1082208441f883b1bb600dc22084dd0fc6374c1078d5a843735041078d308117045c251842f0a3e022c9f984c1107e37742f68da71ff2346c6e993ab0fed022e08b851f0116086c9278d1b1b4e132441f8e9f19761fda10dc08b0096045c28f843d24aa4b6c10d883f02de05c474f8ea304da17742cc857923ae190c404873f10173dcc6ae473f893a17fc8648265005618dc0fc846f1ab61cfc2af8c07283a3c32404cf731a9915e67b98d5e8117045c28f808b1bb637742bc8d85105e350a2bcc4c9107e210c41d8f131d6e346c2bc8dd3041e1fde8a98d5a8af3132441f883b1056211c3f784a31b4a140410784591aa214cc3fa8d8d1f9e190c0b085791de5)) (q (ReplayFast.packedGroup 6 0x211c3f7853b005e182c6eb8ca9195a360c2bf85c1022208a496482211ab23654a4184e98bfe0e42177c2951a82113414a808b0946130441f882b108e1e7422b80b31bae360c2e090ef0452179c28b81230d2209044f94295889a022c03784a3098220fc41d882b108e1fbc017860b08ae1494280829524fe4e3c8a884590ae632fc6618d891a8e00fc005804f009a05bc2df83d30452214c1fa826d05de02c428f848d259205d46cd94df1abd0fd637582b3106e22e43cd83f50e89113603784a3098220fc415802f09d2113468f8d190946140493f84591daa341a274c02f011601bc22b84750a76343411d8229168a2d2c274853d8cd215f2274cd1f089b0a5468c43fd804e1cda1e8c24f0056009c0f485a902ca48d21c9c02f00de022c25184570a4a4984a048847107e34e43f7883b00fa01446bd8229288619a46d6807d1af601442fc90fb0532147c39892c902a236346a8839184ce4962110cc0114d6020c5b1406f80de346493f806f08ae022c23a802f1a2e1274630860b00e6341c11086e50a6214bc68c850b0a022fec2a594091a22457c226422180de022c68f93ed1a3101be017806f04420bf6025938f1b9109c60418b668443022ca04845704420c9c138427982de15e2138c04b271e012c04591e31bad08860258457271e08846d282790a3e360c04584c9108e1fbc025938f04524b241388ac904ce365213cc04b271e360c025938f01160944138c2291bb21b4c26488470fde1e742f48599092609fa128c57b00f23bd2110c04b271e022c6eb8ebf1b0501be017806f00fa34fc0178457064e065e03e808b032e0ca2037c08b08ae5024037851f099220fc41d822104a217e425d827121b609e46c085331b06083c6a6427988ae147c128808b2812132441f883b04e2211c3f7860b00e608a4964827905fa364c199c49b0d7d0bf66ca82cf995e4aaa13cc08b08ae147c12885f909765024264883f107609c486d8523071a5012138cda3093a1b946d28533041e3542128c08b04e2022c26488470f3a1fbc11492c904a2126c13c82cf1b9e364c2e084e90bce166436985ff04ce14f46e842cf9bae08a4274859904ff20146ca42798116132442387ef04524b2441f883b27da083c6e78d9b0fea357a128c08b28120942110c08b08ae5024037851f0992211c3ce87ef1a6a34fc69c8229259208846a3827904fd088611488470f3a13a42cc888280df088403782cf1a6901be2fc860b00e6115c02884bb01663dc45858f6302de451417e803b21b6148ca028dc9195e14c429790fd1d3a457c0438ae3068601bc7d081e085fb115c2378a511b490b3e0458229044234fc69c82cf04f20ba63ce884709910b3e045827f916a350213cc22904ae096456488830f623522110c08b2812088404582719b124fb46c142218116226c423879d045208840598271007609e46eb8dc90d0e13a213cc49b0116115c28093ed1b9e23346f286772b2a408a138c08b04a336ac9f68da48443022c6a38197a7da3502017c02f032e3474167889b107e20ac1108d45009622da110c08b1b0e226c41f883b108e1e7411484a304a2378413885e50b7a18141104271811616942cd8d871136211c3f7822908ae128c41f883b04a2378425d82710a3e4b246cc882b108232f465c842f0c0a0a6411085bd0b2a11647b584ff06b61b9c6ae42719ee205bc96e8dd484a30a546ea42218976503414c816f0cce37543a08ea4832f00bc045889b0b46211c41f879d105608b411082a104f2065c04585a311362104423879d045a0a8413c87c90f86115c1388d07050e18142ee851f0f8e343c13190a304a24d54684834f04fb05bc3ef42718116168c44d8841107e20ec74f845700fa09c428f87c71a6e428c40742718116168c44d807d050e0a8413c88470f3a08b443080b904e2352438486d30d161da42f4825707d2532a138cc6f18d60a84336841f14723504525938f0786013c026827c8443022c44d88470f3a168c116802f107e20ac13882212a7e15b436285c50722226c41f882b0ada16fca9f84ff0d8a012c8fd92db079e211c3ce85a3045a1fbc42087d51e62128c114825b05fa567421c85e90d160ad400386d10e0a0ff4174867a844309c4045889b108e1e742d1822d005e09fc686808b04e209fc69a85e1066612ec110427f8b46226c4208f31108e1fbc3ea84a30452096c17e959d08720e4c15782b50b8a0f0c13f433384e2022c2d1889b108e1e743f784a308ae19cc6c48d470452096c17e959d0bd21a2c15a851f1bca1b3c38183e9067202cc3c790ad14810ca668f807d1a8d09e644d883f1056211c44888411e62128c2e092b90bda478c19494bf156e191c322804f0e0a0f443a388bd04f10886a06829902de360c302889b107e20ec25184570a4a4d5c2bb84fb0e82199c2de859507260884127427181164dd463e8c81066500be138802f1a3a0b3e03e8d4500964e3c6ea402f8542022c22b889b0b46211c41f879d105615bc11682cf1a2e3284652807d1a7e1bb401742cf8116168c44d88470f3a08b43e4883f10560a841678197a4fe54fc2b686c50b8a32a40cb42cfa7e6115c1678f451a210b3e04585a3113620fc41d882b1d3e211c3ce93f30946115c03e8d3909320a1c3028d410a0211642de82cf0bbe1b4c45a8d4904ae097c34a82511a6e) (q (ReplayFast.packedGroup 6 0xcfc01990b30eda1e940b78e3b1d3e4ccc0bd8e151c064584828422184fa00bc110827d005e15b464f8dbf0a4a45fc5738d6b02de02e4091815905ce075a32ec0330d0916a601785a91b81191e0bd8dbe8b5315b4335827d009617e40178da10b5235ac9b6881f1d3e438c8c3848d02de36fc82890bf1aa916a601785a91b41191640f936c8adb182c2b6418384fa0a840c145fd87ee2faa13ec60b04f917de2cc93208bc31b4c6098a7901062dc22efc47527ed174644c84bb0cc202c4a23811085df126c177456d830609f21fcc0cd019614e21a6cf7b092d060e04b802f08ae35fc6e08183017a3454118823b00dd060e0c1802f1b7a37046bf85f9095e0d34114856d1b220fe46e386691b7e45fc2928e870a0251bc5738d6b106235540b7886720a215cc246874121990fe61f8870d0da612441fc87688adb126c6e0958704ce371ca4b86d30d7a2cca1a6c03b1936327c2fc8257211209646c890c504433554a378dbe830700bc6e08d7f012e115c0c180bd1a2a11cc8674183805e36846e08d7f0bf208841a68d910b5235ac114936d22e2209c40f81e30fde3a7c41584911d46461c2b68dc704da05bc2de866907ca198432f848d030516a6017804b26da207c74f91191b7d0d360178d7f1b8236849b69171103e078c74f826723b64c62110c02f1afe0d340178dc11b42326c64f85a926da207c74f882b1d46461c456826d02de13ec11045a9805e37046de8da104ae12bc6b5936d103e3a7c3e08ea3118e09b4a6a8d5484fb09f42d444cb8b4e08bc8cd4333a2c2125a13ec27d005e370a13ec27d08ae132c19945bf8ba2364219fc33f0b7e34aa2edcb37169e0e1456c458b8a022d62245d44700610cce2fc84bb005e115c64f8d7f1936370411485db0b16368424d90db0916345480b80471f0a00cc2cc862322c2481c3d387d5066607ec74a81e305320f922c5c02f1b8208a46de85a70b16464c9b68d15002a078c40f803900a200c43e090fb281a032c6b5816f2781176e0178dc1045217e422b85db1b42126c2ef8d15202e011c7c280330b321e9c3ea887503f5177e2fc84bb21b6126c0178c9b193e115c2ef866917ba18cc9038dbf0d761dbc280915f09aa2e722efc02f1b8e370401c90890db2177c36986bd0d21177e6e08dc70b0a1b643698ba88bb737041148875232517463be94631c2916fe19f82291a4d167e1b98a1e8917126c22b82670d650b86133873684fb09f42d48257005e115c170807d005e36846e0848b1a2909f6017827d1a7a00bc6e1802f08ae167c6bf427d84fa16a21a6c2591b2109f6017827d06990cfe113822f1c7909f62fc8257005e35fc6d08dc11b7a096401b85a71b22110c2c582991f92207c68a9259069e1f0487d940d1aaa09f46b542e180c6370c55582e10d960cfa2d4c02f1a79167e12c83331b21166e01a918d0885162e01a905f1f8515be136929c8a0b0d7c82144ff88de4e4222cce9f21c6461c2469458889b05bc40441978bc6162c0cb4407819600c21fac49d26bd0f4627a913a879f13cc7df91b724210e4e3ac8582870f11d40618a56852b1c3c2cf861084371b0436291fe838b127433487f28307414474a414b8dca14c429785d082230854a2f410589aa142a045ca9501062ac2037c475144500be04591bf094600bc03784c1107e3a7c415844d0222060c2fc866b020a461c751856d21c609b424185bd0cd6197c04585f90a76115c203851f0afe0f04601808301022d9456385df034630fc5f587752a4d041601781110306113403e808b00de502469c803b00fa19ac0e28d4108ae147c25184c1107e20ec415853b0a4a14049c7857f043611642b98c2b007e052c2de8741020a197c1258030838b01f422b80b91a8214049c78a63007e0c2444741838116128c260883f1056060c95c927f1bad065e36a86d11d55060e22681970223022c03784a3098220fc415853b005e115c0888183038a025c93f88ad017e13ec2bf8a5314da19a414a8a270452360a14ac3871dce27c453741c583060444045806f281200bc14a8d351af612ec2fc84570a3e436c291849b1906022c25184c1107e20ec415853b0c1601cc6c1857f038a083c22c85731a9a16f43a085350a6e1974285915f0cd2309ca4b85db18590a56088844d0116502414a839285df0ccc35942958116128c26088470fde115c0c1851f04524b24088802f052a35041998d94852b022c03784a30982211c3f784570306147c11492c9005e0444226883f107614948a8816f281a086c69b815f0425060e08882950c76022c03784a3098220fc415856d0b8a16fc45684ff0a0a1b1427d8e9f1d4609b48c383cf02de49fc226884110ae14ec017860b00e610bc22b8ca9195e060c09685290e5e0884aa482ef1b29060e654819d0306356214ac111089a128c260883f107600bc1e8849b052a34d425d86e51ee2148c3f88d8287a31134045940907270e4c6d24295805e126c04582290c76113403784a30982210c41e883f107620ac423879d0fde182c87d8c6b18de35042928501271e501422c85730016013c02685bd0b7e1d041e9885307ea09b432f86691a921b4c2f491750b3221da088c08b0946130441f882b052a044495c8dd685df17f42a284e70e0e17da110c5ff04ce4d141e8411185de115c28f8295089a022c03784a30982) (ReplayFast.packedGroup 6 0x544c6b646d9819a036c30580731ace151e25b80570bf2126c01d9317269611b486d8f9508c613448b08f3b1d1614340b6830f21d1128601b84919ade0a346b84445ab1a4bca204c0370941036e3a980771b6a033428f80db00ee17e405f83e104ce102424d803b21123d9436c8dbb0b064ba21f0c3e11afa09646c743e19afa08a41b88d8e81b719ac14382652a424324010859503d63b4c32f936721520f84786872301b61dc43b5876f05be01fc041930d26222ab221fd13926ad09c63f78490819b0334383805704e210fc24e954f0a8e1ccc91e88111b4205a402b8c9b1a7a327c6e08d7f1b8e35546df80370b4e08a436984b30a5a05ec2f4887b10f2208441d84450aea137427d856b1d123efc091830114a9151e383843f019a12dc1388d910fe621c46d08dc11afe371c01b85a704b208a436985e910f61f544108007088a0be426e812328f910fe0668d3d0a8e03343ef87370f6237046bf8dbd1b8e169c11484e50da6438421f47b18f62151a39bc7b10e52105c6e08d7f1b7a36fc01b822909ca14949b6885b103e05343e082670e6e0ee44078d55069e00540bd81388fbf03341388da08a8f03346c8870700ae09c43ef8547096e1fc23efc0cd1b221c1c02b82710fbe151e6e08d7f1b7a368401b85a70452096427284431792464c40f8825007200540f187c11d9e101c6aa81530a52151c84d48779a8634e4367d4b31a810a362d38c68819b1b3c0668707096e09c46a18d390b4e4db4413879d051a21c469a8d4910eb08a481546cf8e0e033413886cf0952553c3078037100e319a408c73302d2553c0e286690af6105c93b87930f2e16dc562874d1d124c1c0ed460f9b4a3544296817b0992210441f87c31d3e440c85f826d001a099c30781388d9f1c1c25b80cd051a21c4aa782710d9e12a440895091b0a356c6ef8037098e4e2c420884709ba1f0c3f780390246059c07582b11ba609b4296817b1ed921c603c86a88d9f18d46d38d8d1af608a426488470fde1aa424880791b590a3638380cd2a9e12dc3f8866b038a15ec393841f051a1e5c18786ab0dbd0a3605c866b038a15ec393841f051a1e5c0cd86ab158a414a35fc2ff0471146e13687f8872309b41c840cd8d9e1fcc1388707096e17e443888750c1601cc02b8d7b1b4e323c6d684c904521b4c42388430f3a20f401c812302ca179c2f485bd0b3211ac88584fb0a36137407680eb060200ac06686bf0d3121d641b8d431a6a35242d3936d045248aa438c6cf04e217e4334887110ea00dc41b8d41271a34fa43ac7291a7235446d28267250218c4947826d0d720392438c7370d9d203e9b688270fb2169c01b919303fa095c17c83bc8e6f099c91895868d9f1fcc13887370d9e203c25294031e6e372a367cd391b4636346a8815308b61b3a41bc0372a124d4c6e547378e6e20dc9f58dd2906f4d4426e80372562110239bcd7b1b4e368c31a8d8d1b4a49841148841108e215c3f7873690233cdc6cb47f38fe61c1a407d5490d9d1fce25b87df0fe319ac13295211e1a3e0a3efc0b90ee91f262de85e68f6302e4209876e8eeb107c3b7c66b050e09941714769a73218ba3a9c0771b5d1c1e03b8daf00ee09c4204cd3b1b3e54246da427184e21024257c9fb1e9d10261388077081233c467984ae8813182c0398c97095d09c6204870704e11d1e77e86f28e0f126c98b846d00ae3e54267806102461bce0468239061e1432138c0771b5e01dc6d8807708121c1c6be80771b6a08a401d849b0bf21bcc1339587211215f436c8dbb0da609c460246f39b6636d493088470fde210442b82291b1e1bcc12c8737a6a20ad426e939e8e0f1c1c03b803b093617e41339587211236ec6da857d0db24ba2383c077081200ec6da8db31afa363c114825924c2211c3f78491024636ec37986692b1609f419e94f48dfb11b4840903700c23aba204c0b9216e1022379cd3b1b1e36cc6a9815308b51bb625284a91bed1bae43788b9242d1026335849b050e09947fe958f05c6165437e87710cbd0a36146874d08123842373c84110ae52ea36bc62f0e0652ea36ac2291a351a2682180ec8cfb19f434446cf9b4a37246ac84e5006e465a362c1231f6a13cc0b38ae9073a03b2273c235073a40d4aaa44df89ce137c40846c18e061c3492d8dc68d7f099c379420b841608e232ec49d0a661b92193c03920b101de03b865d08ae0c9a35ec1531aa90ff62fc90f904ce0ff232ec077005e19746bf4685808e22aa32ec65d0d0a00bc69e8d15006637046df8fc309561e94415909d0d6716f4345c4bb0bf20a6433386610cd23c3436b83e711451a1632e802f08ae34f425d849d0bf21acc14c82672b0e20149a2957f0dae3c3c333465d805e35fc32e802f1b7e1a14017917f1ad51a16017815d0a6643d46e3804b0fea364412c8dc104521244736882b0fcd19760178d550c9a36fa070c17901c116a62cc81c48adb37f43698dfe895f00ec09181672a1e13cc7da850b0ea50b5e0c383fa84fb032c0ac90e8844b20ec0c1422182b60b5a0c1c4bb02de028c112857680ef01dc0178dbc80ef09f4017822100ee060c6e084af005e355468a952f1b7d11660198870830700bc6e0866b0bf200bc0c18d15222611643d241839ad6345432e8dbe80ef115c2d482210936405c0c1807704fa12bc0178cdf1a4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49844218f13093600cc335860b00e617e411790b3087e0a7c0f68d48887f126c2fc866b1cd23e0c13295211d2e0ccc74a43c785f253d2112c023044a3462177c52902a64ada112c0231a0e0894a898d10844b14940118d070cd602b425b85f9044a342c0bc93a1045712a474f883b2af249a2112c023015a346c24d866b0c1601cc2fc9255045620fc112849b096e17e43358e69053e343c1708d090666332c850862f0dea14d415c87230d32173433042e182a6225a115c0231a36126c33585f90eea089669081ed8da6549c2be8c3e81b712ec331939b0aa902b606d802300ee36c468981ed1b6601dc25280ad078e367a056c077093636d429284a5004601dc6898d7d044e12ec2fc8029099208ec01f8847107e1e7441d94430cd236ec14c80ad0186087e25d80ad1d264a240b7818d037a15dc1cd8b3d0cce1d7c3e441ed80ee36c46d98db503031494252828f0cd600a401f92611eba3a4c112883e82ff12a4a7040db804601dc0448d12803710b40198041012649848e28841108605fc0c088211e2645f422190b309c608ac10f81ed0035022669d92c71b6900a66248eca8047022406d80291e9e27ec32e82ef033a008c03e85f91b8235fc6d08d55087e05349d8873305c2095c56494e50b060a642b780e485c317e48b881e305c110fe6df8dc1033a10fc12b82591592364432d858302d61ccc58093270acd10fe9b69171103e00548a6408981120bbc0118dbd006e10fca138d54887f008c0448dc1005201f46bf822900a217e436c81e32326095c12c86af1b210226177819d0052036c01184bb193602246d042ef804600a487d8d6a81b7008c3a940cda9a202aa044c5f921b627ec2484023804600dc21f8029011201f406680db1b0a356c6e58dd302ea12940ce8c690d9e13042cc8d97108207140b587331042160c436844081b703342d3936d104e1e7406d82290ede1acc2f240db9046210c17740cd806e067429d93eb2ab211e2011c43f019a022401480db0a8e3d3c4fd8da7087e00a404480cd01b6151c7a789fb1aa217e425d807d09a201441148da5094a3d3c2978523093a067493c860b00e612ec2648847107e1fbc41d92c928864f2c6c6866909f61ccc0b585831d12008c2b7c4f50acd151e0ce860b00e612446d144d19af613446c040db81b614ec0ce860b00e612440288d511b4a14a40a884a524c21cc441f940d21f236b441d866903051246383854681b701f425d85f901b635ea21fc0cd005210fc01b90fb092113464fd90da887f01f425d85f921f6359c06dc49b262e11b486d82c900c213443a340cd819a01dc06d43c79e6e36d2066c0cd0051022604480290cba4fac6e58037271a374a177c07d27fd036e6da80370b4e31a46d94089811200a4028807d097617e406685a91b4e19746bd82291b463694252852524c2211c41f87ef10764b24a218d8d0cd236b439883f7277e053415982570add033603b82ef1b3d022601487d1097617e428f85a90fa212846b340298fbe036c044843f019a0f1c32280288cb737043698dc68c8b553c9d8923d017e064caa78dc11a7a35546bf85a702e208a45078a031e9e3bec5098a0d1412152c0428a0b0a3227aa014c43f1a7a036c044954f0fbe10fc6e08029247a12746aa8dbf1afe05c429684b30e6e4f4cac38dc68053033406d843f01121f7caa781930c8a02fc6c88d551afe05c4114825907de280c5028029140d191606d808909cf12dc257c7150fe10f1e21f8da101b612bc044c43f011236f21c8c529231d02261c880890fbe10fc6aa8037284d0e4621f8dbd087e370421f8d3d01121f7c21f83c702aa36fc6c881790c8a12cc2fc8e9f072202721e3c089006e10fc8bb8dbe811310fc3f98da101b6015c1e380890cb50f1e06d849b262e015c2368f95019a05b477e843f1b22036c25b846d08c6015c7ca849b269616b498b803b019a420404680bf09ce0b2c16a80632b1e0a5c37b83c68fe717e406d84b70b5210fc6d045a980ae126c04485a921b51f7e066843f1ad51ec601b944a8e6f1f343e587c31d3e4912367ccd327b9183e25481790ae916a69a5846d08c6458221fc43f0b521b3a21fc5a9087e036c2578d388b53183c06d843f2a9e03340c9869f0e6e374c62580370f6248f405f8a0d0b0616a463447b1aa9e356c726845a8e6f5424307469f89521a7a307c0db087e1cdc3d880db087e553c30580730cb6183a3d8d54f0f6212bc6a8814f1b191ec6aa784af1aa236946c68171112e1f2c9ee93bd1af61c546d6473781b610fc06684af1acd10fe21f87370d9f1b3c6a14737887e34e4305807301b6033432d8736887f20dc21f4771aa12372a3b7cdcb2966372236cc039080d10fe36c843f0c1601cc32d8da30bf2369492a8179269220fc6a88e9f072249a221fc43f01b6033430580730a8e368a39bc60b00e6151a21fc6d901b60334254860b00e64954420883f1092215c41d87d30a8e36346d2815502f210fc84c411f823e3bec3c7465b81b612dc02b80cd09364c5c9a5846d0b5a3e540308463078e196c05f90811d5e40da36cc0cd0db21cdc71594b31c511cdea8986d9819a036c39b86d88e0f12dc02b849b262e4d2c23685ad1f2a018423187068e6f182c03980571ace31ec24d9317269611b42d68f9500c21c1e26783c70cb61d1a36cc0cd0db2) (ReplayFast.packedGroup 6 0x4b446df440d8bf212dc86d849b193e326c19986c11452189c51641c5815a364424d8dbd00ba07146aa81531fb6524c0568d911afe008c06181bd03662b5c56e83f10cd2371a152c00f1f0909fe25b8edd234606341cd41c5804612dc14c818380ba481486380c2830303940568da1004634546e08dbf030234f4259822f0066060c9678d548307126c25b85f90cd639a415089f708f1060624d84b70bf219ac15089f700ba0a3c74991a307ce060a0a5c05d1ebd039625b80ad0046052c257823b096e34546e0954f1aaa12bc6bf822f006e10f40c0825704b22b246c88dc71b7e03949688d3c81cb17e497688050e660174345829907fa3f6c32880e5018606f40df84928303132c68a414b806e02b40118d151b7a37042d3936b045e207c41487c10f5e052c8598d3d00ba0a6487c8e93018605bc0c3919b0b364ea46aa8257001a1fe409c414b815a008c68a8dc126d62094767881f0f82209c3ec822f0b4e36f401b814b176234f20a5c66b193e326c01b84b700ba2aac1478f5f1d26173c8d18d6b02de0f9c8cd859b04ae003c00681fd23a60be46aa8ff31b7e052c6c8840d02be06020a5c155071247d2056c02300ee052c6898023029602b468d81c504fe3444630860b00e64aaa0e2c023029602b468d85971a1a08a413f8d110476553c6848d0f1a32071468380bd02f628a450186691e72348437082a4838b0964630849d0c1601cc37285310a5e457c0e284371a4109fea598d18843f3cdc68d4201818603320a5c201006601dc6da822f029634ec8598f13043d052e1008077015a36d413f8d9f192e127430580730046052a13fd36b1046087e42192611b65080613f84a5015a553c019849d004610fc10f85970402154486885310a5e189463892cf18e9189630580732a61165e27380ac8acf07142d785ad1f7e3d3a2a8cd39259e354210fc43f015a182c03980230ace080410f80ad093a1b9429785310046182c039856724f2017425b85f904ae18948af90f11ca615442e68b810042165a312c2571592008c11d85f90c6a36b434583fd05323f6c39994e526b61944061928901ca06f4249c6ab19c9087e05692790c1601cc24e86e50a6214bca988023015a09fc21f92790c1601cc2b3849d0dca14c42978201092608ec291805d094a35ec3128dad24c2211c41f87ef0f3a20ec9df82af2886359c136821e8c4b19a423b8b4a8927182c03995311b4d10fe13f84a5015a008c27382011e6e00cc2fc8d85087e095c12c8d9729d6539221fc4a50066466c2cc81c51bbe4984912863f1082211c42184dd001e1f543f78f1303ee0ad403682f907e2043c52a8d9684ff1894056849d0c1601cc011865d087e080486885310a5e32bc6c18d411b4a457c92b81c50f5a09fc6ec87ef092510fe25b860b00e648f421f8da48cbb18946e9822f0b4e51246a04625815a1274305807324f21b94298852f1ba61894a988da48c4b1acc7b0456f8e6643c22b3c4b70bf219ac734954f093a0174555828f0dca3d7c2e68edd234614bc37190c307ce16bc0ca84d18212435223cc3331d2d0a963698a2a83db4ac49b54181a6fa0ef2056c0230302345c05681a99a7e4b1c6e540ad8302372c01181811a2e08bc05684b70bf206a411d93eb0992368c423884321b61e74789856f0a7906a625b860b00e617e4335828f1dba468c1f3876f1b46126c0c1c479073506062688525094a06040d480ad03da008c930883f1076060ca45926110863c4c41f883b10821f543e18857094a00cc25b8d85040208ec7c2806d001e002c0068011021e490c14c852500ba481476e90af218e4a2459a82a502de06f456d8d5b09ba15dc59e8153027214fc3ae88a0854b01749028edd215e4a2459a81bd01da2cf417c82a503ed060e02e866b051e3d740c18edc89a3374c0c0c1a903da02b4011822f03021344930884710861e747898625004608ec2fc84b721b614f414c85668c8b13ec2b94567896e159a312c1a909a2498441f883b108e1e74019828d0a4a129401180ad03da060411d822f00ba510c3348dad0c8a0a6410fc66900ba12dc2fc92051dba4a2410f816f037a18942bb8b3d0eba2da2322c0c30b02289a268c1ed0bf202b425b8023035208bc0c0823b09a2369486d853d0b5308bc25b84c9108e210c3ce8f130adf0a642b3c05d1dba4a240e6846b16b216f42ae454780ba12dc5248b4b168a194c944453d818608962bf8a26830308bc019805d096e17e4335828f1ebe060476e8663044a11dc63184fb1ade213c6d2422587ce05bc24d90db1fce35bc14f8d9502aa1eaa0d4c0231a36008c68c80ad03da017401184a50352343411d82291e6e344424d82250cd234842be86d316ce3b5c993906716a90896930883f10761494252944283531494252805d0cd60a3c7ae8edd0352060a0f6c02303da02f4112853d1a8614f40bf8d848a7b08bc11d92c7145219a46a493eb1a72126c36984e3a92e28aa112c0231a36008c0f68d0d017a08a411d8a290a7a289a0f6c22503da1244268910f1a8513469c4936a892334e49638da683db08940f68dd3258e350223cc29f087d110e6a193331ae107b629284a5015a126c1128033096e17e43358e690c1601cc9308841107e215c74f883b03da350c0208b8315be026c6ad826d0666198c31787410e0615cc28a94ba83db)) (q (ReplayFast.packedGroup 6 0x138c32280fb0a9a3622324c4270efa2faa07dc7590a9a03ea322c7590a9a36aa271c75909c615363a1861a89c736246ba84a5098a20fc74f884110ae27044df8dcf1a8e138c9a491e702f249a41348d5f0bd64d32271cdcf295e366a07dc0970652129401a80fa87e313141bcc4b900ba1d0c252883f0c8a192c41d826d0b7a3b74924846a857b09a42ee42b1990a4d0a094c1791749006e2718dbf0c92138c00d8023270a04a46eb8da5056236cc2ad8dd28563008c3ac8d9507e20ac436d80b30bfe12e490288a90d5241fc0b38691057a3b9c2a6837885630ac468c412989c604a46c1464989c636fc27180231b92519ca0a8da489c7138c39b86490eb2008c38a8d910ea636441f887430e622fe21b9cf15061647cc1b94715a70a1cdc32487151b220fc427187430eb2008c2be86748e2b138c00d87590e861c523a9c755215a515c3a78f15061619fc18183728e6f19240948d7e8e2b008c2ff82670d621d5438a464980361d6401186490eaa515c78a92fb0db6063476e921b08e2304c60a876117bd192627187430036310c32487370ea5192602e84b9251209b42648645897201742588743108e20fc3258891107616f4324846b08fe19123a9c471182d1b6e05986da8e6f02cc53e46db8eaa4bec0c695508c3719d462183e91e2a486cacb44e380463714011836f9b5607ce01b828d1bb904a61f6801b825236fc0948d3d0252138c00d81f3096209cc9c28d9107e209648d6816f02f63dcc6aa41f38036138c09481f31b2234f43a18dbd0a4a1c3496f88c31182215c74f95010a7e415c1b784dd26a234520f9c12903e634f22c4c75525f64d120f9c01b09c604a42c481f31aa916260bd924110d61eec8bc401b803604a46bf44e382520b960118dc4856309641138a4f056904a600d802302520b946eb8d831a8209cc9c28d95149e0ac2172c12900461294172874309c6162430d8d388ceb310ca2b8bea8c3700dc24e84c5108e21842ff93851a6e0fc43b287030ed1162625282730b12542430d84c5108e224432485eb2702365a2c4c273094a186c2628d8d107e3a7c8bc91031189138e011801b02520b9424e8d350e8612943ac84c5107e20ec9208d4d09c6202440c81bf14f9138e6218f1526c10b966a38dab2a123772094c02305ca138c6eb8037094e04a2271c4a505ca138ca0a8d3e89c70b9401b84e3094a1624139861b098a20fc74f9103271a364c0f98d568b130b9401b801b094a1622271c0231a8e00dc01193531b9d0b966d280231cc2006c6d584c5108e21843a182e51b46363496f8d7a85cb008c3ac8dab0e86099c0b292030e2907ce13385ff2229006e3ac8023003612740f98dc51b7e36843a1865b1b82138c2d38c4f1dae315a0f9c02300361274a33867505ca36946d58743093a1d646d384e30da6315c6818ee71dae2f445b981f3189d138e37c874f1e2a4672172c7590e664ebc0b4826908264ee437c889518a9006e00d84e3004636fc6e2874301720b9453e44e38036008ca3382e509c6369401b812889c702e49b88dab1a8e544c6e742e581721d64a2b874f1e2a4bec33f84e30db60b92398cc4303aa29f2391d4f91a111c562be8c4280371c54011801b0e0d1c566e08da11a2a56bc69e401b806e519c26288411042424c00d8d1a8e0f21dc6d392c71a21006e43b8dd31b9632d4658801a8deb02f4376c23b067e28a22a6c54d04e11b9e2be82708dcb120ca4d439b891a0e6a367c48d1e2d1b06150802c8cd712b45c845dda01619aa190d0310bb90c5618a8320894719b4a50430789461bb20dcc1b9060d1af61ca92088d671ae4a2e46af8126564a345c037179119ae0b594fe8cd3008c86c4321863e0c820e3c46d038d19766c781531aa50a8e9fc82a31679194605f8a6c8c7f147c70f44d989b214e21bccbf715e20de45ea437387e20dca312c3d9043117e60708de91bd9167e2cf8df31c3605c4703459f81c237ac0ba8de68aa330fc2a88c408b3729e453e875b14f5165e6218c410eba2faa2b8c57f0f2d159e36f878e8aa31d6c62144e7949629e43af8a7c89c729ec53c87611495136e50e859f1459132e01584da86e72f545e2837317ed12be5408fc115e5124e53f8a130ae2299223ccc4727fa31143ae8bec887f1b3444e414981964e4c0a4427b819609ea206ca9d175e145c5d043fd87fa48345ed43fd87fa0dfc1b98bd287fb2efc1b68bc2871336441b7c6bd1b7909ee9c9814484e3310c61f875f17d5028613880a104f62f1c1b78bd686f70ff41c48bcf06f62fba1c4c38907062f0a1fecb7f17560dfc5c5427f99ba4a347c7427187d22f0405041c588962d2a056c6e724c101de0209486803754b400d4023815a01dc0118dae8303411c8148f8481cb1d642be4023815a03940c08c9b193e368401187331e9e099c8784023830212dc0568d91004609642578d7e804702b40118d15038a3704117818101ca36840568d3d1b22553c6aa8c9f0046345464d84e71afe36fc56f85670f7209c46e341c5815a06040728da1193e326c24e87e283030394056802303020cfc11d8da10936071413f80bd2b0e196c271427f8046060411d80ad067e03946d081c507fa126c13f8669292e196c2be8b6684ff030c24d82992b0e09fa0e2c0ad1afe364412c80231a2a00cc6de81c51a7a02f450c840d1aaa) (ReplayFast.packedGroup 6 0x8e42c8858f02ed1036206944f01d917e673385f58a022b0461a8519183917467ea80a086e70dcc02c45a9847205de10681768abf08ec19f8b64870f168c932405980b2030c376405980b2455402c82e988da0ba202cc38700b213cc02c803b0abe02fc5c08a5d0b52298c28a851313ea4bdc53c45a98a16165e34194c68abf016403d8dc71b5e14046b58dc100a2126401d8b810b32454c2af82291aaa125429784ab02ea142c6e28b1b14c6028c2e8455f845212ac3fb8dc4895747b488440598afe194403d8dbd0a4a15fc12d8dc11b8e36bc21784ab0b4608a45d3855f16ca300c1358dc5010601622c4c5250e2614fa0a4c3610291157e4df94cc802712c4113803308fa004a2a8c0c30781138e77e80e8888b09b40b7828a8027445ca6680131111016630290f90532226401380590aaa4f0c7b54395821250321b9c07b1b5e14045fe832b8a220c3c44742e98afe300a124c4a927e901ee6c18dbf05d2092403d8e851cbe1114696407b84920ba46df8395045201ea124cdd505d236fc1958dd3049202f41668dd3045208ec5a584b91a32168c5b6844906e616a436442e99baa36fc174832b0856374c2d18a7501663504a848da485d336fc6ea8dd3059a4c4c2418f530b7a0ba2222c0c7006a55cc700407b885608ec03d4395a3fa3972124c23b2b15067e1248245033e125a195cdd506560e546df43f18b5631921cacdd31b4a54241ca432b9b7e0cac6b78dd329b23462195c32b1b7d0dce12d8dd3066e375a195c3f1059a11b416480bf065612641b988a6859311b401d82c90972042c52443f1859a12dc02b846d08ce16f46e982e98452168c17485e48753000465143959b4a031c6a04373a9ae4c5a1b7c25b14650cae2bf8650859b00bc6d9410ba55a042a15ec4b7056301e4364421984d62eb20f7c49b204e4eb20e7c49b2696535ca8f41a586ca30fc13883a907460e540de81cf15fe2f345ec8b21158e0cac35082cc81f703ec6df81a501f6006c3ac82b1005e07bc15e85330432109c3be8a4b1b66449c05f42bd81f6069415881ef005e006c3ac82191b2a109c3be8649149602fc6ac8db3029e12e4578854f0d5108669c281ef803606943ac8581056203ec0f786510c9229b4061815f0196468491a8d830bfa10a4ab4862483df006c3ac858105620694324801b034a1d642c082b1004603ec6eb86511382129c6c18dc91ab20fdc2fe91f102a200bc53686751e52210457f8db32a8e1cbc1d492e30972086431e86311db230f20d2c0fb1b7e069407d801b0eb2008c0f782b106e636946eb82bd029a032ca738f7302de16642538d9507e6132442487d3035a043cac18d1900fa00e4ac690e8857b03ec15881a503de1d6400d83731b2a0fcc26488490fa651840d541ef81f6006c0118d6f03de36546eb82bd029e356215ec4a71b2a0fcc6ac82c31a8201f415e8d18858705c431584c8857b130442487d31f2507be9c281a581f636fc15880fb034a36546e48da502aa1324420885709ca53ea0d2c02300361d642c081ef056209a415e815f15fe1d043ac858114da069416194d4834b1d645f5859704e2069436e8ac68563006c07d8d6e83df006c3ac858101f607bcaa4816d15fd07be011801b01f635bc1348dbf1bae129c6d28dc91ab2054429493491a8201f468c80350982319c420859910ae412207dc0fb00360ac41b781ef05ca4e143ac877d0e86008c2c1867483df0dbc00d80fb05620fc422285330046449c0f7444584ca4e140118d911b8a20bc3a183f3093a1d641c98023190a2fc46668b2502ea534c70443f1804603ec158836f00364e146c88dc50e860fcc3ac867507e2099424e8023190a518422243f180464e146e287430eb24ec42fc819304ca12746428ad50abe4d621b9c58322690dbe158801b0eb216041b78649056203ec1b78d91003636f417284b10e86008c29281552a02215441d857702de05e469e94d303dd0dbe07d801b0eb2160401182e50e86162462142bd8eb219d462183e91e2a4becacb8b7905bd0ac607d801b0eb2008c7128743057a12741588e15270a364421385bf17f21d5485686f906e50ac600d80fb0eb2008c7128743057a099424e82b0857b1d642c080231c4a1d0c33a8c430eaa42b478a92fb17b231041b693451b2103ee07d801b00460dbc24e82bd07e2498442088471042218427194390e0617fc31785990be9138e15083f70eb2008c2c187590cea19245f587410e6644d42a88d5f068e05d421483d916410fc600d80fb0542008c271802f07e236aa2a6d56d092d138e3ac85830ca10af628f82bd05421d6405f8d751a661d0c1398a7d25f628e21b7c01b0eb2008c2c0861b0e860dba15ecd7502530de426440fb803603ec3ac80231b121d0c09484a5005e13141bc8d7c8253358c69a80bf025103ee00d80fb0a9a0af4271875900461d0c2c1861a857b03ec00d82bc8c371d6430d42b180460ac215ec2650eb2008c15e8743093a0ac215ec4a51aea351c262948702f2212402087d31a3e0af46cd83f3277a06b40a6814f021e15e46af80392b1a43aa2a6cd7b0046006c6d5854d105e0fc625283f11b3d1536011801b01f636ac3a187591a72359c0bc93851b1a0fcc222945710322c4a222cb29088a2fe2271c097093a008c19494f125050af666282bc81f7006c3ac80230b02))) (q (q (ReplayFast.packedGroup 6 0x34d4454920502de28cc7dc81ad048a0dac52043f193ee00bc6bd8d7d05db126498b82ed2696535c16480be87a7086c6bc825f0b210efe3658468843735e410d8d7f094a358c3d08d80843735fc2528d791b0235ec6c285250e2613142e488411086553442b8f130a7e00f426e93512072343408792ae843312941e9411b802635fa068c0131af2097c21e8d850b420862026c02f1af9004e009804d1b52034402680130236086c6b38fbd1a21086e068804d0436004c6d6857b08ee300a1b7c9c1279d04b60b4857b0e56105c0ee94ab0f260f9c0cd40d181a2046c026821b002601ec02884a5005e04b41b78d6724c2211c41f879d1076367c6a884b9279613ec23585bd1b4e3d5c8d5436fa72a12942628841108e3cc43ea87ef1b1a036c6d3412d81660dbc1f88dac81a3046c026821b0a76004c12d85b3046e02fc1b78a3306ca167c096853302c640b47ad835b243e280452080d1019e066418e83bf07c60d447cc8fcb101a1c8434d88b31fde29ea2cfc1930b3e28422d9c5b30ba236b40b4857b24f6105c03886ad0bbe3ce436f45df958a076a2e8d3950b671b047ab821887e315ec20b900c82370fc4026c11b00f60134a3545a9805e34ea2c8c26b0b210dbe135836e8b2315ec5d3411b8236370a193c323064d118e7799169281e066208dc11b2331086621582188237004c08d421b8026086c6d4821b08c637322a8c3a50991118e03d940308c5137e1148b6114d2020c5ff44d389ca425c74344638436370a21cc3cd02710f4ea0b9486843710e410d801307a6110e0178d9e87a70f4c21cc21b00f60fc40638daf1a7a012c25980931b7a10e440f885509ca0ddca2a8c7e887334f4a548dae87e3004c6d0421b8436013602683d3a68201ea10dc21b009a01ec25280131b4614949308841108e20fc79887d50fde096c1e98d390d5e36ac25b86050856369c7ab822b0452036c53a8007187218640bd8d8d017e0be40ea81cb0e0635441ad83b687a7096c6d19261107e20ec4208f310a4a015c25294431b563d5c88b421b809a01ec9a0804d002601ec38384b900ba344412d822724c2211c3f782af04da4814061928904350d4e2218d1a809b004c0268da1023710ac2d58dc107e20e1c0418c0a809b004c8cc8da08027046c026801305f700bc6db41218a3217a208dc11b22aa0482176c499262e13ac23690330d6e27ec25b846322f50486176804d01860482176c04d023634746ed8de3046215ec10dc23b16c907463ca90b107ce076a08dc215009a046c68e8ddb046208ec13583551661046e026811b017a048611d81211451046e2a8805d09720d94009804d00f6129426288431e26211c3f7819d047604845b28a2903a206fc0ea9289152a2c3459f826d01ee0f141988587055e205c409955d0f7e149408d821b1972376c6708eca8243089c1148d2e81b7097421c404d802601ec252804d05da147c930802f107e3a7c41d825b01b602fc69d8a3302f254941358a111b720d940c9877f06b6487c5208db1079a3a9206dc02f24c22104798812104b6498441f883b10823cc401784a51b6a3a6414c847f0bd6036a176c21505d9013e24c9312809b0bb4009807b042a01340178dbb1b62157c24c825b174e09ac15b852300f2134a026c07b00260bb41a985250b2210bc93f850124c2086c63591ff108220fc3ea882b107639b48a8800b001a013c02688f307a6479c2f885ef0e8a22e445d88bf09be133417d459180f6004c176821506a614940ce84a51a7649844208847107e3cc43ea87ef0f3a1abc271c25b1b6a08a42d18e99087208b47b482af0bca11262f783c304de3c2c2e54353842a014405984e321f249844208f310242140422493ed1bbe372c2bd83528893373c224835386a630aa2afcdbb0af636c2271c0b300a2149487c84d3a4c2210441f8f310faa20ac0908e6d001e00044798ddd0452168ca5641219b6a36e412d8120899f048c380881509ba40e46a944499bca15ec6e7440d9a9215ec69f439783d6410a176c397018608ec1768a2887f34b2c7b943ad8b464c94765439780260e5c03d43a198c6508476e439784760bb451480bd169611d425c805d094a130c42387ef16ca4a24136825b055d0bb611386d4838b015c26984cf052600c20bbc1931405004e0098dc280b33cec27180f080270e5c0bb833f0476016403d825b166209ac00982ed1b8e49ec0e2838685db0bb473f40138dea017425c825b1b8236f42928d150b46157c0099289053237121cbc177067e177a1a9d3110a16165c571417782ee0856236805700764c4c24184651ea63cec10a8353099e0dce2cb928686a73a2c379417786e6016403d817706560d4c1cb83871ccd01c62bd872b00e10d4e042808306a62d044648e670b46508a1cbcdc10b461404617435384b600ec22a848906a62e6454e851517410d4e135950b02ca00ac076833d0b5105de1b9803b00b2112c22481230b2e142c12d807b02ee0d4c1cb8e7f1cce49ec280826b17410e5e2c8826b24f639ac280822916b90d4e2cb850b02ee3a9c1a983410d561b7c1a3830b26a203b40b28d9104d63be42e843538b2e142c753825b00f617e42c8826b2a161a4451d840d01920fe46e386b905fe0eb41d083970b660d4c7cc8fad24fa12f22c8c229166105de12d8efb081a1ae419e839d0b66) (ReplayFast.packedGroup 6 0x7bc12d82591b86008c6e285c304e60acc75e917900920f1430a41ef9b824db440f8e9f045234f48c9800f03de3af46e241ef9b8208a42d3868b05f24db4413881f0f8222346de8d3d1b8e008c6e193c5296207bc23f87031b22105c01c812329ea05946aa947b01d2191c7b641ef8b562b2a045c52b011607bc205c0230751074e2e0803b108e210c3ce883d200a179c2cc821d2aaa021c26e810f0a41022e0458d7d005e35fc045c1d30816022c29580b300761d642cf95950909102e20585a903a5102e0f78023011614ac0e9849b08d20b9413991f104521b4c42387ef0f3a0abc2f485ff213d0b960178db483a707bc29585b30076022c3ac959505ca008c2c8840b0166014436d8a6d0b36139c39989b103a6441c043440b807656546fa8dfd0ada17041148a7916e2020c20545b385ca022c3ac8d3d0b3f02cc2e345919cfa08a42f042e583de0864172452b83de006c04543879cca13948d241ef870e361c04581ef0b220e1c295408d88da0232295c46d1bb608a4a39852b169516462c8838705f516461c38dc2890b00bc53c86d31b69023676d852b01190ed62428f7d08fe3eba1c3c08b076a0e1c0f7859f1d8634d425484c5108e1e742368d8526261b4c2d184830b22178a2cfc3b5070e01321dacd7f070f07bc1da9155070e022c01784c9108e1e742cf8db48b2316f495343b5870e022c0f785911d86096c1da8d3f09521314423879d1b96167e11486d30b4617a21dac46d076a3dba2c8c3870116096c0178db11b6a13242d1907910810ed679883b51e9115ce25484a51a810e1e09181ef0b3e00ec045857308da0e1c27987592b2a2e042cb850b0b221b4c5668c230a2a30d22c8c5f91ced0e1e3ac8e6f0da60e1c77385908b3f15cc0f790011b7915ce045825b0eb2370432d82290b4617a47719076870f08a41c38ed716e114ae01d920e876b0ed483b41ef8a56361c2958d7b0ae614ac51281ee8b23020c53c452b8a5615cc9f38da88b1349bc9f4452b811616243ac8da708563d5c295458d8da621142644589a3fa15ce6bf8dc3011636843ac865b1b8210ac7728ee7070d14ae36983871dce3132240c5331eb605bc1ad809d04da418a23dd4951b09102e9f888a683df53a469a41d982464a4a045c0710046022c1d480710816022c0ec853b0c1601cc0178dbb192e157c39381ef0a56300a0ecc40b00e2008c0ec83f19b0a36246c193ed1af9076620582cd00e2022c19581230046102ca33860b00e60764234802f192e36c429291f11082211c41f88570f3a11ec1f893911fc24e7410e82411aa60254240857309ee13bc87685308ae74c842cc85e90a26145c55c45318936137422586d6890326d461891ff0c7a1fea1f8c1231a76328c4fa8a63007e145428b83f11fad11ee74f8c97016634ec1398ca322f24a0401f816f1aa64d440ac86d909ee07ac13d4469805e36e20eccddd1b6a07646e5440b811601c4011840b0753048c1d4440b9b7e008c6e28d7f1b8236bc2e0850104520cac618824116b90fc653c8b4114b90f4e043830f2b3d0ea624d846d262e4d2c046805709de16b474784690a1a0c7c3a341d98a0211ec4d98852811701c4011808b1afe35ec6c281bda92a3622045c0710046022c0de8dad1b56369420581d19a721324139883f1d3e440c93483d31aa106f60458071004606f40e883a903b237621d4c1d905db52cc6ef41d1a8ce0fc4a0a8dd0837b022c038802328ce0bb40de84c110822084393857b02ce41f49d291d0837b022c038802328ce06f46eb8dc903a235020dec07105da022c01181bc85db0bb46ef41bda8ce06f4930884110424db46e58d4303a30ea491341bd9a8e373c8e581bd02f6357a045c071004637046e3808b03a20fc2045cdc1004636fc04581d18af6008c6e28c9f1b7e326c01c816721ea474493b848d1f7e16642c68229095636bc02b846b1e76407a045cdc51a7a048c6de8da109ca37042d3808b14ea543452e408b8a4a024c258842d0b4e08a49b68037090221fc0458827103e18f43ce883b0bd2145c2b941bd824600e4942815926a2032ca7a91010682451c99481bd037e0742205c3f103b315ec393878d00a202cc01c812327223f840b3900d0d8e11bc87a91d103b2102c20e84b9039a4d3c02f43f180a202cc01c812327223f84363846f24f212e490288a9161608340c583ff1e9a1d5c94580ed00b22b0c747846a87a705bc942436b845205ec8d742ed9b8e54246a442e99b8a08666d78ebf1b8101c600980711b0d046e0b0846281a3112c5b0407b89ba1622038c01300f6034408d84a500e2358c10c80c31a1a00bc6be82e91af6130441f8e9f26660dac69a42e9818e01dc69a421993ee00bc6be82191af60bb417442199ac6031c69a82191b090dae90288a907c60f0410dc16b2a5101c608d807b01a2004c6c5836b04360f4c0638d7b00e2360429283f0876f1bfc1db43f180ba12e49668d4d012a555c11d893116ca4f3ca00928887a7343420b84a5017a34d4260883f10863a7c7898a8b02ca05bc0eb810f2aae01b2038c72b082e15ec3c9807124f605a424c82b725ce14c444f91e086d701ec08d8013043608549a08d7a8437004c026811a81a3004c6c5807b1af2034410d8d7f07a60fc40618d631a1a097c0178d7d094a35e408a84c1107e212474f87d32666)) (q (ReplayFast.packedGroup 6 0x43c1e9d04301d50f1e264884110863c4c01e87d51d9608bc2d192af001e043c1e381fc876b08bc838433b86760ea4020924f076a49544218f131d9638b21dac0231ae50ea66a380231a890cee19d924f073b4b1c6b8437f996232d421d4375a146365a19dcd47067602ec69983751a6e0dfc6a180330992168c11788410faa53121bfc257050e530c0f484c926f22104336885719da352219dcd471a620cec1bac7131a6605541b5c25f07690cee8518d3686571c341f9858c862737ec0118df885d354d48f842498a4a53ca120cd1104820924248428b8c1a125414542ad82b6098c94e4251a72e46e48f84249805e367c8188d67000636a431d861d0c5909066888dab092200bc6cf80231b52344410acda71eae18b4264822f0b7a488a106c26503f10796789933483a721243e988410f86215c0a893d723a6069c26e919483a30d6c065815f261e48d47f941b583de160453640b382aa02ca080c2290b464f22059c1791f3a5492045c0490116102c10a408b820206d401183f1016606d404581ef041a040405981b50046022c0f7872902ca105c0178d3b1b6636e4139928103a2354a0dac101009a022c33990fb011619cc31d810103de1d640ce8573005e36dc69d84c31082211c79887d50fde1e742714101811601240808daf04a2012408081e51b5d040604581ef009202cc6bf8dc1020219cc6e2849b0e5209046df4101a1f60124059808b03de074c6df80b3020206d2106c7290419090611484ab0b3217fc467420d84ce55fc34886bf251d074e24c889e83a3099c9e341b59b7a34f4a378d54820336f469e835b0a4a0cec1fd40b3809204040e880b3011607bc2bd812302ce12140f3410183a20124761808b049219cc40e81b502023b0c0e98e451c6e390c9f68e4083a74e7434881230076360c2ff954d24c2149442094ef0f861374aaa8623073a33740778253018a0d3c84d8d4c8203012476180b300a2022c080881d1c7238f41ba8e351c7e38ec2928501221220c4433857502de55447848a60820300ec288810107a506d6106804903a23b0c124881d011619cc0f781b51b2a366c6c793ed1b2d06d676181b5037b00bc6d841b59d864e740da865d02a63facaa193ed1abd06d6761939d06561a440918051016600ec0de8259036906f66eb8db31ba635648f881d30a5220fca77882b203106d62ff821d24c21494420884729de215c3f784dd23ea555438186231df60e74abf80ed19ba441c98c8253037a09b485681b5055a2c3c1bf851316f908366c881d104924e741c480491d86022c3488241043a19cc195803b1b8a37046d78dbf0b8212ac2808259173e166457d8c292aaa06d4348812300a202ccaa8820d0486441c01880d703ad092687d81d180920744045824904a30ea43394249809207940e8c1d11afe01340e8c04903a209241d484cc849301240e881e5804608520e8c1e503a216a40178d8f005e36d42ec8db883cf13cc83e41e59a7a0ba40e8c08b03de01241288049004607442d4803b005e36c46c78db724aa210442b8f31099d074604581ef009209440118dc31a7a36f46e08daf1b22168c565888510563a1c6df41bd8f2242b4050404983a2008c024808b037a07bc05992050d220c4c106857b220e40320e8c04928ea022a0dec4ff009301246bd81e503a201246c28023037907960e880491a6a36141248d8683a301246bf41c1845212aa024c1d1038202cc024808b00ea079493c920509720a440f790a50af6107480641e589fe0746045804903a2079c270844303de19cc2bd8727093a4d8473081e50c6a34e46d58d511b4e3694139836a83cb015c0f244e1809207440f384cd011607bc393857b18da14ac83e44cd8ce6022a224c15d06c2086691690d683cf0744024808b03de19cc69e8dc504e612d46e082290e4e15ec24e93611aaa086402b81e51b7e36440bd8259235d079624e87270af605a44028267056e49ec20b867d24ee0ef43c380d9007200c20e8c1d103ca00bc011808b27b636a431d819d03de1d6469c8f571b4e12a411484c31082211c79887d50fde1e7474c80db056a0abc2f2822d089107966d081d1804607442908dc283a347f42ad85ab004612dc02b84570c76074464e8c991b8200dc114941f26da45c4768868b10fe207c00a81e503ce11fc2f886a50b7a172c235887309f621bc27084cc8ab7008c2ad82fb1b85156e8fe8d3d1b5e42546df41d184b6370a024c0490166022c0e892051152156c01183128ab712e4028849f0ce6194c327846b039a332a189c0b31152062c02884b92a3a481493c803902461a44106948d06264af423543138bfe16ec2e986810d1a3deca34849702ca18a484741d189fe01262ad8da30092156c1898dab03a236922b6c4a924c21494357883e862701242ad8d39004600bc31d92551082211c79887d50fde1e746d38da927b63d5c56586130c3208a411685ef055e001c2f2930304de0c4c2e5455b8ab601243b88d3e8ab71ec4024452b89ba1d42290cddb2a123512273d101260a03aa242c7810f05012604580490eb207be33c80230ced01266d08049018e02cc02880231b7a37046df8dc50962149401b82290b4e4db42ad887f103e36bc2de883b097222a495f846a8093370464c8c9d1a7a067401b85a704524db443f8827103e1fbc3ce8e9f045a) (q (ReplayFast.packedGroup 6 0x342c85f924d1a1209b415641499a36126c31d853b1a3253b42ff829f1a42525c2be92a88113022405d84a71a1e342c0a487a31a390526685853b1a360cac690866f078102260448d0f06ea346209dc5ff2a0902260448d071a1e34240a9845b1a3102260448d1c81f30614934408982b200f424d808908a216b4065812509de13dc630814922bd02260ac80cb024a13bc27b84dd089631846878d1901f243b405690db0e061c3404486e4824b00f4990851d233e03c207cc495091a126c6308d071a1e346492a83331082419c9908857015a14c438680898cde3482033c8a9097201741a6403f84820b3401f808913ee019c09d40a39e3e0dfa033c089007e40c409280030bda14ec2bf84a70c760cf48f88847107e210c448883b1e265264a69816f01460bac6a580950a5250941b788f30012254463b8d6f05b60b641bc837f12fa24a403380f924d504964fb8089007e40c4253863b0a760d44a69803d09720174092846b0b764d1c245412582de00f425c805d1e76049401843518972017424d835129a60b8617094ed03290d46134927902be0bac779901322c247721a6c2e101990cf625c805d161622a401e944700620bac066810922550bae0af833c827704ec001863b0a76534c81882eb029a3f6419ec18f03f312e402e842303f244aa175c53b05d617246b7428b8972017431d857f13fe028c57282e1032a0c641f38b030c860a2c57e42e1863e0424235828b8ba6164c1a6427b836241fc843424d836205060a0908683f300f476f84ef0a1904eea6982850a7640c409d8fd902da18ec01e84b900ba07e40188f3b288e040c925846a8277129c31d813a83f314ec2bf803d097201742dd846b1dbe016426e80e3237a2a1408a8d6e82770174211927929a607a40f58ff301aa04ec0d894d302de12e402e81258b7611ac26084fb107e20ec9ab8dd481ab032c01e90d720861472054c6370c6619bc39c409b910e184201fc03f0152098406a80bb0082129c92a883f1d3e026c136863b0a7615fc1268265219207e42dd90ad14d6190c539403f8152049401f417d83d6093a092c0d502fa34da06ac17d051500fe05489f704f635146a191f11082210c42b8f13045e00cc2ff8265093634dc638803d21123504170814d02a634c406590d7067a043c092806b060600fc078839701a90cf629294f5207209f487984dd083214fc9cf838b16550b862ff826523ea540438191431a9109ee12685ff04ca0a2c02084a70a7600cc9638cb724aa00f45c18841107e422408788571d3e026404d816f04da43240f5827b1ba6426417093d084f7053413d954285174b1c6cb424da58e376a054c0a901760934130860b094e18ec29d8041073a130441f88431d3e3c4c04d826d04c60a2c20a943b05b90a2e2c2859c849b02a405d8089049a09866a1833d1a6509361b28457094e18ec29d80930082093413491f1107e3a7c04d826d04ee2e3c2c2839d290e4d249598a3111b6294c13087dd0fb621344018351147e45ac53986430c8229ac8e3845f0a4e141c52f424d808235cca438dd48153104c054824d1a86098c8f888410faa3cc42f684a70066168c1178ab7297e352438182511a621cbc94780192a0d09460ad93c6849b4b1c253804123e220fc74f809902de47ec1368173217e374a0b9c28b1ab502a64fb80a91a8a350c24d826923e217fc423829f0f3a21841178d490da617a42cc86370e061d8c3a18d408153129c02091f1107e3a7c04d826d258e376c65b826929da43240fc803d02ca00ac0f481eb06ba0f1a044c9f7011202a412683b502e615246e94173a4c2094442081731b2d0ed66c78db306eb1c5c930424d811227dc05480030a3e02dc2f68375050a098c12683b504a2374a1dac42f23ce094404a8d5a86eb27dc04480a90006147c2098365016e17b4253863b1b6a324464a847523e22104798829506ea1cbc1f88d5286eb182c21984311336264c4ba86710f021d644d08305860a1c1433d40a981520dd423a882f0c7614ec1428b7507da06c42dd866f215a15f46038bb70c8630021bac2511bb502a66db8db50152147c19ec11505d102a66da849b016e11d419e8d8f050a2dd41f681b1004e008433780a908a236ec76b818721fe1b4c3868c18867b02dc64b841304d22dd40d88b432afe07ac1ae8349047a0cf40b28688867702545674089805e0222166c33b08760b346ba8115170a4abc6ee42cd867610ec24282cd099e0dd4a9d8dd286eb133c1478edd02de017425d853b094a1304423883f10921e7441d87d326ae13ec23585bd06ea0ed4aac8fb886eb05bc25284c1107e20ec9ab884110ae3fec4218f13108e1e742de84cd06e9133e6b7805d1ae20a3c76e816f09764984423883f10861e7441d8f1306fe13ec23585bd099b08bc2ae42cd8676121421d82cd0a3e1334252802f1aa613047d18fba899b129428f802f0982210442b8ffb2146363a255c7411f051216011843b03cb35cc6ed8dd524c20794421444380460bea21dc3212062375c4a18db8883b4304057440b816e0fc6142826304990f4e1428b75004e02a21bfc4a526ad0cee1bf833a878f04741e943a99bb22b7c6b0437fa58e0dfa19dc24106760ea46a389f71a8600cc264884110ae210c789803d18e20f1c69888151a6e0594a618263005607aca9092af06ba) (ReplayFast.packedGroup 6 0xcac2b984c3108e1e74369822f0bd105ce24c82b082d3350c6ad952d1ba5002601f800902e605a20f2c4b900ba534c5ba8fa729da16ec5ca819483b712e4a6981b120fe1aa20b9cda31b5605cc6b3882f0006367c6d4849d1b4a13241bc8dad03771c9c337813a82e702dc8178d9f128636920b4c0090921002e20981ba801300fc004800a8133147c01781152a7236d2005cf45001501a64a18cae801736c46e78dcb0016126c6d88dcb045e10d4196400b8a923732004c009007e02640058068825f0c7ca03406993ee01a4089d27909721aa413d82650add02a624c82690e6605a43614069a0620792005d03128ce002c6ba95371bb9002e00191f11ade35c44208847107e210c1bc8033045e0ba42d18f310faa1e7478985e900d2046488b94bf0da2003c005801104be07f40978654813302646e6849b09720174a69903104f6093417040999b9e000c8188d6c801300fc4fb80a9035200240898d4704c235046a385ed0c1631b404c9261107e19c46a48d430da6126457594971a6227749d54113835200246368113258e374a089c173022506ee13181ba82e7130c41f8e9f151605bc56f804123f609b49638172801300246a38d411a6e076c6a480991a661a1c93088490fa617b48c2809b07160e0c7c941db84be532204cc5ed0af63ed40f385990e06026a004c1db001202646ca8dd71bb21c2c2f68687013502660208c6d040a498441f8e9f01322b7c13c42058bda31b4261883f1d3e2b7c7da95150b32353c6b0870b0135076e6368113249e35ba089c041098a20fc74f912106a100263ac8c6d0af6107c02084c3107e3a7c04c816f02264b0402084c3107e3a7c04c816f01262b7c0b381db021e2e0c0048579279e148c77a4113808247ec0ce8033258e4a645c18cb51962081419a810f022610040ef8beb05a62e2a19ec6cd077d0bfea8a82fe86570ea46a442f3a15a480c39483b8815302a419582f306790dd62c18a6c86a713cca4742f383521324955883f18e231d41798cae86570cac5758dcc86571fd40d440a981520cac1a9428b8bfe126c279828a86a7132441f88431d3e3c4c1a98dd31d7635021a9c35306a20dbe99a8d3286a30384545432b81520cac19ecd5d1a8a54b46ea432b84ca06a417fc5ff093613cc0b3828b824a00ac84790092b3102a6054828a85231264279856485170a2c6b98d4500ee3752145c1a90a660f6c2c184f302c20e7a054c0a90936032c0ac951521ae0494277805922be34049638cce815354546e640598bfe0994054403f807e016468641a581f24b5202cc03f009a016401f8d7a80b300fc02c828a8137026c2644059834a522c02c41a580b206946318299031712e402e92051dba42bc0c581b706a1069602c829900b2008c25c805d24f227dc0c192051dba42bc1b4818b036e0d44a268e891e86069410bc2ff01da111c27784f7208645ec35d83b683f336241bc8d82834b3dbc6bc88571a9a20546c3414589720174121405980b214ec2bf814501860634aa6816d13fd051602c853b018605140a3418d81860cf20a3c67300e21d640da414580b2030c4548143831e12e40fc813d210d016614881430c1619cc29d89f700e21d6438481450eb212e402e9279007a05940a392fb0afa186c62092ff0dce101420786bd07462f6402c86ef08d6069410b90a4828f1d6425c805d1dba0da4944818d18821d5497f86e6828b14ecaa6873b18824a2c58341438522182c339853b00e21d64384832b0e76056c25c805d218e061c1ad8147028614dc0678735028a1a0490c432b8eb215f462042918656361c148853b13ee0d321a8c03d1e7633fc286434d807a3f340b2849b0972017493c85ff04ce421cabf86b11ef604742e9846b1e761354075853908961c7c31b42918a7612e402e81c304873b74843907f039a44ac1f241c3868200f47e6849b097201742ff908705223dec2e9846b1e761354aad85390a1a090c33f86bb061e0c0c31b844b03850d0645492050972017484382911ef607348b7432b8972017416b90c6828b12e402e846b1e76143429a814485af0b5c175c24b08450a2e01f8088848301c40728a6c811334d49638d84807f00fc04481d28443061c1e940f99d3e03e210cd1bb2571074e0178d128113090401f82210516022402e828f1d2605bc0a5803d004614ec6848d1d1a1614a40a884c9108221240e988570fa60d0467685450356348438183e904310a2e044814b0046346468e8d0b094a131442088570fc10886120803f044227dc0448d1f051640c429d8351057109ee25c827b29a50a2e8188d1f1a4a14ec7ec816d05160ae61758d1c8517129c29d849b0afe019c486890b051613048098edd10820ae43ff4221848200fc044822123aa0222110cd1f20620884175c0031a15088625c94d304f6347210cc66d0ae1022604482eb0432347c6838d0b26920882175c9f70112086468f8c612986098ca90802b004207a40f5835d06ae05941e342cd84c6428ca908d09069e0ab60bd83c88443428c68442198432341c68784a9098a21047988d1d1a361c4c12f90108433008c68f40f982f203e4124414982b6104c131835b04a20ecc35a8148830b0d6c2ff822123be094c24681cd004e44aa0a4c7350c120862044c9f70112341c0a48d1d0bda346404991e724c2004441f94871d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x76e00c8009054208ec11380230a7a070e02e82d7038505ce00c80090046519c02e84b9282609b4121406784ce04dc06181b500ce1ca41998636826f008c917834c80ef008c00c8d390972017403b80ab02de05cc0ed80190012369c11882a11b1a04dc31a83711acd05ce00c8da51b46028c27d90d480ef006401180090542030c03b81db026f00640048da704620a846c6823b0c6a10dc6d6857b08ee2d1203bc01900120a840618da51b4e08c40118dab094e017425c8da323e22104423884306f2215c3e187d50fde3c4c03b826702e6006400482a1018648bc6a88dad082e369c118806d1b4a08ec0198ecb001e003409b81e5a5120a8a09bc4170e52099c1b2819d00320024011826d05660cc409b814d05e651ec17c81fd08ee16945a8881b169d04de29291f5067204da0b9c01900120a84a09826d251208ec5974077804600646d584a700ed02d600c8da8815b0de400940778032363400482a10c6a00cc11381731ed246f41c280ac803302d48fe801900ee34720b4c4771f2901de03b879f00ee47f400c807705421c6a051c0a324c1006600c802302d2347a0edc62d0353099c402957f215505a600c93a281e7498441f8e9f04e645e49408722803305a40d480f30032008c6eb8807250506ce35b85b6835303cc0118d9b00ee089c12c919b0b4e3772079c0f300ee4b640cbd4951a8503ce03b84a72b06166400c82a101e6095c2ff866882e7137403b82a1044e3e14a09806d001e09b408781f7240a3b7417c80c3036603b200cc0230031047e061920481e701dc8f888470fde03cc15080c31ea24812079c03500ee129c91291f110821f544218f1309ba017425c82271f0a01b4a09800f021e09b40fb90af01e5043613482f30e5219bc08f810c829f12a42528d22825349d43324113a4de1022066c14f07e60b0a05ac00900ee3464252821e81231c2c12f94b080ef01dc00480911b0e031c69a84a9032d024603b8129016a008c04884c3107e3a7c6c18d3515be11347d240b580ee00bc6be8077001202d406180cd004610f46c5867701f50336454805d097249e40948009087a27dc393811309a20332089c49d0a6605842a693cc816b01dc0118d8900ee008c0488129001200d405a81131b1502d62bd8727294a41f2048c4a7094a391a03bc0770252002404880b502d300bc01180891b7102d601180b4812305cc0044077801201dc6a081ed1a8501de00480912b5e01da048c129001206a40208573087a11dc0e495712b06130c10e8599107e3a7c7d2924d02de09b424e802304ca17fc8648637005616ec97f8091181205a20e4c49d037506a600481290ae600d40d48c2102d251848e241a99baa47140b7817b1015069e08a8ac6832f16acac14129825200240118173806a1622099d4951ba504a60048019803200d4a339226811352546da40199b9e52546e540098012343400c80091af500fe09480708033002401f801901120134095c49900f30174302829921f21fdc7ed80c300f207bc0e44089803200fc004804d047649e425c805d025627dc01e900109e63ed404485af0b5a187c7df86e302c2059c8698509040104ae0178d7d0c1619cc0388d89022707e48f840898ce6392403886d3045e1d64aca8b70807f00240444019801200fc6c040098012006468840b5a06207940ed40198012074c004803f1a2e006405a814b256a0a3c76e927900ba12dc6858499099220fc41d86c9034e148c299802103d61e1c68c8d0909e21294a29944317021d043368ed729220b6c690858308f102d668b80b51a0e12a468584b70932026c684925502e2210441f87c31d3e470c364800d0a4604cc68c814f059a343a05acd071a2e346c0118d1d0b4612a425b84990d92148c2998d19098e3424423883f02f61e7441d85770e8212dc1438605057a199c69085bd016900664fb8009007e006468b40bb82f614b4254809324c24f3c97a883e8033006405d8d1d0226341a05dc0190176182c68382b91a3d02ee00c90311a0d0066095809b012e02ec00c8fb518c234746858d090b5e16b40b88fbf07b6064c2c18a0c8257006409540a984ca02a417f412b82ce3ed42798c611a3a02a42d785ad024a3efc79d871c80333ed42cc84f30932006204dc16107f1006668f85ed01361c0c9e684a90126317c62d8d1b1a12347c68c817b0a5a17b493093cf1082211c41f80190022005c2188f310f861e7474f883b013e04e4a5f85770aea09dc13a86e90c86140c0cb409984be4612034c25f1d31007624c87f68013002401f801d00d200bc6cf8023042a36a2034c03f0012124400ec173035204ac4fb80991ebe007405b8f63093211d4227845109e213ac78781e70c0201a464b41e7816e484c24c828f0976484480a86670cda0e6a0d3c28f0fee530c7b59275219504ae4fb828f029612ec02e92791dba04ac7da8599093254ec02e84bb1ade49843fb822f108e07343ce90f6825713cc01e816f1ba635c408a926110921f4c0d3814d22223b7ca2380cb1d120f3c0958e4d060203b20d4cdcb064254ec6b6417382e606a418385a9005e36cc92a883f1d3e3e9456f816f1ee6354a0b9c1a902e615cc03b84c3107e210c74f8f1306de3e940b78f7301c235648ad8d6e80ef350c6e980771ae105ce0d48573096e3ed4a8a859902d2130c41f8e9f02e6) (ReplayFast.packedGroup 6 0x14a447990bf1b65038e004808b0826047c0a4815b06b648c4381929d07661844136859924d22b840b780e320a904ae8f888410a3e3cc4a1987130e0617b4253802f001202e46c78263023e23443978d52823f104c131825080f301e408cc02908d101e6014803f805e47c441f85a901f236ca014c00908da00ec01f8fcd0012047c0e78029017d00fe08c8de10052046403c8673007e375203cc11f00f200a60148009023e046411b8dcd01cb11b424d90330b5e16b40e7951f00ae0cf40e3803b04ca0714072869929823bf47aa82bf05b2083437b813a8053002403e8c6d023e046411b846d00ae0cf403280291bae0ca46ba8de12a3e126c26e90330b5a410c930908d237a357c0aa835f1b3500a6004811f00fa31b408c823708da015c19e812b1ae635bc0e3951f039e126c26e9033098a210442b94bb0e0604ec13282d901ca00a2095c009023e01f408c823708da015c19e812b2a3e073c24d84dd206616b40a18d41237a05440aa8d310a0a34da0a1c00908da547c02b857f09de47c49a4883f01f2356436c8c0305260b647458f548257002403e8dd5034a351208fc00908da015c04580b91e41046630580db0011042e23681eb255a120c76240e58b76441485540db80ae11b401d931309063d4c0858464816b015c236906080f302fc0a340778eb201c2014cf551dfa530200cc67300e10026004801900ee3442004c00900ee074a004c07900ee02d468b80e51a3612dc31d84990032002415080bd1a32341c0a78029098a2104423883f1e621f543f7883b0d9208ec291853304b6036c2d182291a12186400382b5055e28a40bd86a5078607bc2bb875924e502d603c8077003200246838d190a4a00a42b68d1f24c2181468d88470f3a1fbc4208f31096e316c62f845704b602d42d18229055e18642f785f104da09bc387863b0bca16f42e5866710e61d0443784fd23fd039603b8d1f005217b403c80771a0e12a426288411e6202d468d407980ee039403c811f1a2d01e603c80e500ee346425280290032002415092611082211c41f8f310fde20ec79580c309720174150823b04b6168c1148619055e1c0c1369289074242bc5b0844b2a95039603b8d190032002415080290c1619cc01f8d1e816b00640048177005101e668d807780ee00646d38009005207546d2407780ee072c172407780ee0064004802900f215cc0e14079816a126400c8009054201e403b802900320024a3381c2816b0064004807704620a8411d8119016a00a430580e500ea096c03b8019001208c426488431e2601b408788470fde00a4150823b033e49e425c805d0c163da41f482af04da3b7485792890286062c135944d1d12085c7a1411980320024150823b046200a4305867301c902b615080ad025501de08c80771a8504666588cb5097201740ed801900120a8411d8227006600a400c800904b61324420884710863da43ea87ef1e260abc7c2806d04da0f0c0078043008a0464857928903f607dc3cd8adb06fa1a9a0edc01900120a8406180290c1604ac3398f2b0066089c94c8b8d1bdd075625281c38386130a0e5c019001200a426481c390863c4c42087d50462096c01983ac82ef096c74c414382862dda0b9c2a503f500a60178028826f188c5b74029826e00a46894137826e00bc0148db6826f00a40b98137005e01cc0bb818d992e4aaa0bbc02902e6006400482a10476089c29d802f1b1e09641b884370a3e157c23a8b4482e7008c01780291b7200a400c8009005e0a84113823b1b6a0ba400c8009005e00a46da8475016a2d145a58a2329b204642be87810eee07543c281cb169e2d4459b85db169a1b4440d414583d64e4a09bc019005e00a46cf40f38cb2125a014c0f300523472079c0290046347c0398029026e03cc00c80091a0e008c150823b028a4e1413387f50cee1ccc00c800903b60a8405e849d1a32318468d8d0921e208a40bd82b702ed051600c8009054208ec6838019001209cc15080bd1a36343c1148259055e28645148a1b11e21fa43138245001e00043ea914f09b503ce0118137005203cc68f8d17099220fc6838d0b01f23462079c029026e008c68f80190012341c68d8d1904e603cc1148d0f04b205ca09bc02900e604dc68e4143a26e2e2a09bc1db097249e4843953303b6008c00c80090542050c09b818c8287008c0ed81450386008c02e84b90032002415080c30156050c1a041db803234420cfc2310a8d039603880e516c905fe11d8b3082e7504426440b580320024150853c815b19cc15e81ee80cf12e40cf402980ce376c01492c71a8900a600c800900ce02d4014811f015a51b2014c0671b9a017425c80190012376c11882a10476375425292610a4a00a4420883f001a1f0c41d80ad0c7643e414c8fdb2886030c0c190af251205bc0f78d5d15b615dc3ac8153087102b66ea82a10ce602b46f0412b8542089c997411f80320024150812a816b02d4033c06700ef00640bf800880cf008c00c800900e60a8403b8067017a351c6a18227047628a433b8759171a34cc08f840d144d047e51484c905d22104513811910ae1e2c3c087850eee35045108a2d145628bc3688519273e206a033c5ff24f212e486d9533097249e400c80090046126c2ff82a100ce0064004805d0972089c0b982a10476076c08f836903c9)) (q (ReplayFast.packedGroup 6 0x17ac6a882c710c901361b280011b4a368c292926110823cc40048d7b00fa34e40498c89191a067405c8413009a29d45348dab0cda15f2026c5ed156e4f3ca5f8295086610c41828980807f0bc40268d8c805300046bd807700023694930883f1d3e002403e8d3908563d5c0428d6702f249a4136802904c604c40c98d51163e2c9c05d80790b0500a6000800900fa34e46b381791b4e49844208f31107e363401f802900d236ac23f85eb096e19b4115408580023d5c930883f1d3e21043e18f31001201f469c8c8f010a002c0468d51069e14b4156408d84c6104c07395210e0652fc6d5408580023d5c004807d1b1a00a412f857b222e30e403cc66d1b5501de00080091af6367c6d2807d24fe34e2031c0011acd01860008d7a80ab2bd40408a82809b097c30c403f80023d5c04c8d8c8053000469c8f571b1a36b412f84a90c71000601f80090052008c026800100a201542368f9509f637541c680a280ab00a4011803f05f500060178000809b00bc01f8029004600246db804f1b99000601f8001005218ec02a8312807f00240148023007e0134029c05300ae11b47ca83950a19014e236803b0b2e0714943404d80aa00fe0048053011600fc28f802f000200a412d863b1b6a13242d182291082211c7b48f310fde1e741f58e99055e17942f782090fca172a01fc053009900060318001088600a2000c063007e0d9403b802f0952025c0048053011600a431d803b017e35f4262825b108220fc3e187d5107636cca438179001e000403c81bd0afe0184292835b0aee3ad451f84870e7e0f3203cce9f095205e404e826d005218140178009007601e47da8d530b32225c29681ff029a3db417c84f301e100fe03b802f012e00fa03bc00900a6022c28f8063812e0156014800900a6022c05f86fc80a7002406a805500fa00a4851807700a635c46a193491ab5014e03b80d50052428c004806308da014c02a807d0afe064c6018b150cda02340428fff1a91021625484bf01c235bc8468d5880ef00a406a90a30012018c02b846d1f2a13ec029805500fa34fc6b68d57099212a441f883b27963722031c05300aa147c0de80d50052098ca90835706ba530c0f581e921460024031807d00c231c48218127073209fa030d349005e354a02ac00901720354031802900aa11b402b806121020cf408c8e9c80ab015400480d5082602e4014802300a601f401d860504c60a1c85194c32946548416e859503d619b4773834f060e3c342be84bf0cce210424187c3079602140ef81e102de322c0a68479208a358202ac00901aa014c03180290076329c03b846d00aa046613183572a4101de004807d00ee36c206ac0290046014c08c800900fa03546e68d731a8a4954017883f1b6e11b425b911b1ba9035601480530232002403e812b08da015c25b8f9509f6050c06a8d371aca495441f911b1b290356014805302320024011812b08da015c7ca84fb028612dc7a985cd2626121c19e806100c6051c06a814d029103568b480d526fe3bca0a4c71306d5051e7ec816d0afe2be20a1c00900fa372c69f8d931ada4954420883f1e6220ec034847f0c1e3722095c00900fa147c0de812b005e34ec25487a2825700bc6c74119801202e485a80530052008c0178db11b6e363c3898db5001201f469d84a904be168c310407785fa34fa029c02900460024027800900ee00bc08c807d0052008c64b806304c6428ca618fb52a4207a40f5859720d6064c1ab850b2816014a08cc0090052008c6db80b9082636d46d985a324c2211c3ce8263050e528c16e866d043a40ac6dd4077801201f403b851f005e00fe01480230c7632446db8d8f192a36d469d825f0b4612a42628841107e3cc474f883b1d32186423f85ef0be21c443858db302f2183c934857709fa1baa014c03f005e002401491551b7101de3628008807f00bc004802900ee00fc095808b0a3e04643058073031904ae03b803f0c1601cc004802900fa3ed48a985ad0b5e04ac362851f04ca0a2c264814d10921f4c64b8d8f1a76354c7df817107b64ef46dd412b80523ed42d7800922a613cc03e803f0c1601cc24c873304d205aca0583530ad61e64ac4940f0dbe14bc8788f3d19f2143c2c18cf5063a33dc36980b90336124a03bc12b007e00a43398db70012022c2f68fb50b3246148f888411e621844381802d06a601dc2c1412b807e36dc01f8029001201f40048d3b22a6354c05d8db280f3058c240403f80124554014c02f005236c4017803f005236e201fc02f00f200a4004803f00fa047e004808b0a3e04661f08db480f300bc03c8009094e00a401f807d0116147c4fc803b099217fc1338841107e2124844885710761f4c6d98c97218a354c071c15127ae4f2c0ba913880f300a4004803f00fa35f46db8db504b60cda01fc029037a046401485a9007e01e4071802924aa00bc4208857094e047a07ac123007609f418880f4823f002404582650bfe126c64b8d8f01ea19746a9852905de15146dd8703228503d624d935101ea032c0ac844b21ae0162071c03f00f2002404584130172126c2ff829f0afa076201fc029007e147a03cc029005e36e401780291b6e00bc0148d3b005201e428f8009011647c4420883f1d3e04ac08f82571e6217b40178d5301c6568c0348d8e823f47c441f8e9f005e) (q (ReplayFast.packedGroup 6 0x21480291e52571079602484b5033a06140198115183e41ec0428171013605b20efc0610336013c2d1825f1e4a0212000c0010711076e000833e83b300042df41d580024ea20e9c0010cb5072e00093b0838f000434741c5800220020e1c00119a906f60008d908367000464d41a9800232620d2c0011b89067e0008c9c833700046e14197800238920c6c00119ad06260008cd8830b000468a4177800235aa0b6c0011aa9056e0008dc6829f000466d414980023a020a3c0011b79050e0008e70826700047374131800239d2096c0011b7d04ae0008e7a823f000471041198002395a089c00119cd03e60008e7881cf000473940e380023a0a070c0011c7503560008e0c819b000471340bb8002382a054c0011c1d028e0008e08813b00047014099800239da046c0011c4502260008e7e810f00047334085800236ba03cc0011cc501de0008e3480e70004735406980023682031c0011afd01860008dc0809b000464f4049800234f201fc42b14ed00be0008dbd001700046b580011a7a002c6bf808b221a3452005c0011a7a12d46e0800b1a2a0104019822f1d961db43d2816f1d3e3dcc6aa8adf1b7d002e0008d3d193e059c31d812301720b9c9808dbf007e075c6e3800b10321d0c52d400b800237046d084b50126059c2d3800b04ca062432d802f1a2a08bc2f4840310f500be0008dc1012612d46d0800b02ce09940c4865b1b8e327c31d80390246015c18482e7010e543c0eb8dbf01f61b841608f9b10321d0c61b8bbb15a21454017400b800200dc2168c9f1b8617b49f28ecd04be207c6c887fb001635542968dbe807f00042798c9b193e02a40008dbf1f6a126431d8ea7007e0124338804c80930004a8a8fb509e6059c20f857b24da49dc0ee92391b220d8c1818296807f00047da8ea71b7e126464f863b007e0124026cdc70cb6525c8124049aa2a3ed42798167083e15ec096930124ee077477a916706c61e1c11f8254807f3ed4753951509e6059c33882d1057615ec936927703ba3bd48b383630f0e0952017c0011b42015c24e8dc10c7609b40dd90c9041a371c32d8dbf004207ac85687430612169c3708c5103663092014c6d3045e168c035942b0bd1006e0008dc11b863f7c69e40078002022c70a4001800e008c0008ddd27d60124000c001009a00fc8f84009a4f2325a000c01b009a002425380070c1601cc00085ff097e2104410802902d6099c40286b12afe166433e93e3024d00a6253804d0036001c01482a100c212fc42487d3026600bca4a811f1b2e12e49f786a90a66356a00dc04d0036065a030c04d001200a4150808b0941013601482a100c2013400484a70036001c30580730002368c69c8c8f1b4e13241148841108e20fc42488570fde20ec3e992c91b1a099cabf8da501c607446a8406180520a84026802f0012129c00d80070046000469c8da70992367c1148051108e20fc25c87ef10761aa49648da50a6636346a881a928790136004808b00c500a6026802908f5013603080298052002400d94952a8900a6004807d0036000469c401b803600a4a84800700463772014c0490037006c02694950052374c2a88d84809b00a400d80011af613241d28da48053001c026802300ee00a2026c029106e006c0148007093a06eca4a8037033a4e2c20484dd0b3220146cb8ddf019a160c2b28d5a805300a4024c001000e008c6d54029803600042648029107e01246d14029800e00040148dad1b4e067401184c90da6211c41f8861107603ec2c18da507561d0c92082c705a61d9c6a8813107e63632014c001095200a46d184c1107e012607c8da480530724003401b8002006c34f8d66803712a400d804d005100fe4208821006e00fa014c0010012001c02480231b56006c6d18da723e220fc41d884710c236940348265005236b43a186d324821d8c6a8870d030a3632014c0070002002402482651b4a368c64780b90c1601cc011866f083e4734171823504660a0c4578e9d0052059408640298002001c0118dab23e2210442b80091a0a00e406480ef01d213747c8401b800e000401180790012001c0008049010a127405c8097037600dc09982ed00360a349308029107e08d4160883b219200e40918167248200ac87484e91ab502160008da71b4a498441f883b108e21840008009000e01246d2849d004617fc13281bb1b5a1d0c36992410ec61d9c6a887030fea057422486371b1a1d3c76b8385161101a60008007004601a403ccdab00ef07cc6eb406980d201dc0448037085a00242548093009642446e98dcb23ce14949308841107e2084415883b0882117426e863d26a215dc0bd8d5a80ef00042548d9f0432369a034c00108de001c24e8023012e12f4004804901721aa40dd852f25ca142c01c812302ce41d4556854b01d5013601b84bf1082208401fd36d088213946e54007801200fc51280071a8a044c01fc007000236a2014c0091a8649fc6da80571fad001e0038009144a15cc99f4007801200a4150808b000e15fc00480011b4e10ac7ab84de800f00a429d80011b4e0024150808b1ace1324423879d0fde21043ea8f3104b63d5c43a822902ee08b496486190bd2001c2f886d10ca900a600080291b4636946d3926110823cc441f80091af601f469c842b1eae00fc0268d670afe09249a48a691872) (ReplayFast.packedGroup 6 0x4e0598093002606140208115044e4a6c3d28e9f266604b203ac229010d004e04980c100260a8404b80bf028e1bf406d4013802603040a381910309004e0608147002601a40ab816c8027030404982a1012e02fc00982a10369004e060849f01260a8404b80bf0afe1d64009812d00ea11bc529407580ea15fc04b8179141a563402b86d9096e10fc065803905421b240f4813d0416139c51381b919560442060c53b01d2041c09080930542025c06080ce8243126401e84f302c2032c57593312799041e04982a1012e03a4060853b019e024c150809701d203040b08f732af64f54083810902d211c44f781150309044651b82a7148d03a604982a1012e02fc29d80cf1ee644ccabd958d07be0c7c11c81e6819f025c0c981bb0126002c50685830eb2004c3ac80970376064c50687850f021e2c3bb8a13142a281c50b869d07de0fac939405580aa27f2049c0630166024c0cd80cf02be0612067c0930242033c0cd843d012e0444042806101d21684336858303a604fc0c98b1f1dae2c8a09fc53302c23dcc231916903be066427a8c3b0212498c2d84111a12a04b2074c19b012601842d080e90b06074c61f8ed7187103a60308039009a024c230843d0242025c09f853302c2032c7b98463022245a4ac6855709ea4d8c36f80e922920c0a09fc093025a12cc09080cf02da14b45738085096e04fc43184ab28a504fe99d819a822300e4299816101963dcc899846322d2563427a84ed26c6401c36f917b01d2044423786b310f9046e5468a870a262a22049c121012e024c03484f322aa021409691810a4614b408d816c8127024c0c2412180c6051c00581a5024213940cd815702da01842f988251d9e04fc017415f8082058a090c063028e048400581a500d215fc09681792a7a021423680571f2a057c277837282bf11b42868109162904ce2d18ecb0f8e1e9a090c12d030a010499987b51e26048476581328243447c04b8155037a07dc0a840b380160692017d0a30379002e0f68097005e02cc0fc800b09ca05c429d81fb087a048402681b302da00e4065815f246a00dc1c3808500ae1b640af80cb244213a410981e9039d02ce0fc81bd016604b20e7ccab09cd023e1a28f2701d1006e33980130eb20dd2005c1fb03f201a400d8097001602fc047863b030a073c0308ebf010905c60b893d722ba45e20fdc09703f600ba0a8c15102d906ee0b881ba83f7025c31d801b001602fc29d8673048107e600d806283ef098c1ad922102be12548a582530042098c065922129ba0d7c0af835b092a14d4141913f261e094c19191b083e753941e891d8832301a480181768037006c047c097011e024e019811529ee04b2027d2210379006e00d8185012e023c017843d009e018401b84e50882207c41592b9010a015c01c815702da101c065804d054211840f480930336099407281bd2442057ca6a923509ce32ac10940e5806e139422088251d9e055484c812c81270a2404987790379006e0f9818500d2006c15089f70c76039404b808f01b70214a9e812c803718ec00d80db0109006e0cd8061012e012c0c8801b2382095c12f826d0a5206f4a6a816c83e7025c017400b833a025c00541ed812e023a080c25b0201079e18b832683bf3b6c0ef40138542004a0f2c4950d9d026ea8a809a82770c3418a41358a6a3d62092c2f70d2d048603494450309043678a874f0df6158a049c42d096a024c2f681ec81eb16bc27b9320811f05dc005c00b01160794031405980d256bc030400b805e002c02c80f5096a0134047816d025a05ec0c2845900c101ae2a4806080b303d40c281bd021a016403484e5208e20947678265025a149499c939f0a7e0e2c386815b083e11dc5c34059821a03d424d81b3009a01ac0ac80cb024a435c277915f00b101ae0de849b02760614030822f04ca00cc02084b5000205b4294812d02f6048442a854309ba17dc03541219d3e1f0404f851b026901ae02087a510f20484035413b8e061c3409d866f02b5043607a8185033606f412f8713025a149403085ed006612d404985a3045e185c23e918a81eb12d4049863b024602e407a841302ca540c096857d0a4a04340cd81e70bda01a4216904e83db4bac8c440f583da03d403484e5006e048c01c80610882207c41592b9010a015c184827d000205b4294806909ca00dc42d40f58172048c840808501ea05b4a37812c83db06f40cd85ed0e26097c0f38bcb00d1079e05c819b03ce42d404241e78bda12d4049804b06ee04b20efc895264e03b20ddc179017500be017814682c70ec49b74029806600a2017c04f005d033e0b781711ee605b2027c0610092013c03480cf00c604b44409524819f013c034803700c2169c2168049096a01340b1819b0bda3b348418827103e095c12f888d037a184438180cf02da4eac0964163809e01a40b181bd093a01240ce81bb0fea20140e9816d1dae160c0c981711645058e030849d0376056c0e9812d07e61d0c3b393a71185033e1ad81631eb63fa490f83bb07720f6414080cf28ed013e0308049033a18ec0ef80bf00c63afc042804f03cb44340c2404f839e013a0efc061009207940ef81e70366013495541e780c2079402484b5009e021495c804b003620d41368fe90f76470c0b641df837a077c24c81bb00c2074c7da91550b32)))) (q (q (ReplayFast.packedGroup 6 0x195c31d92731579033e06780d50a2a144c54b82a9153d035606a851717360aa45ab40d5951e0aa454c40cf819e035428c8b5305522e5a06acb5f05522e8a067ca9105522a6a060c04900fa022c2c1872b00a202ac0b592a2817b290c5268513148902e603183f702b501260058048816b051c005800f004607540a8854110aa216442f883b10461f4c024819b02da04b41078fbb231202140c2805300d102ce29d805e813f14ec02f819a812f002c007405f8016008c007405b8bda19aa02bc5ff04ce4bba01bcfab02fa1a62019d15f0e96109200dd16308c9003e0248001828e003c000801b000705dc0cd80030349006e000801f003600040bb8fa7037a055403e8185025a14948c88069004312e40d8814129a5007e0d2882f0109006e00082a113ee06944178085002349e425c81b116ea534c1ef8195061e04242dd805e8003000405b904b0041000600d80b704420044000849b007a02dc03e83ed20620f4c3378475228a525c2be95a101be2ab2008c0b7054227dc0088413003e00840c383fb06b2016c026937a804301f40c29031033606942f68096803f004400dc269082602dc03e8b752afe2d0c01580210692015c11e401180fa061405b82850022061c20e4011800207548c88068801f051c031800f034a006c008809f02ee00dc0e38051003e1b640f4804d03a1007e0cd815102da096c2948095003e021421784ad0066533200fc051097211b47a9867300c2042c2d18229003e2c149a78adc803f00e401880d301ae007c9a784528037030c01b801a813f027c01bc01102ee02cc01b804d01ea00e402886c70bfe099c16490c5010a05b40a8908b025900de034804d0072014436382672afe074401b816d02a20e42059c0c303b608ec11240118022018a03dc09901aa4ddc0434011837a05dc0aa801100f601a40d2806107de0b2404285c104b208a415a87e70fd61fb4415884b1f1243bc2f38517035d01ee0bb80e5037900460bb81bd030a045c08a87cf1e263fb4030400f828e01ec00780b30022018a059c08b030900460d292cd0021025e0b68085067604b2049c03d00d100460b68529012a066c2f6812d0962024c3d687fd00223e12049c25b111a445c019c5a300c1003e03d800f02ca022c0c28063044e01340d981a50bfe48bc133957f0d62018411d811d0066021423a85d7169100ce133957f0bfe00f424d805d0972421c7bd8fcd0ba611ac79d84d501d6024c2258636801f0694045818500d2411c41387d904ce0594031822700660604007809702b604b43a1857d240608ec5b540978e524a3c17c81fd0b4e018203dc07b037a022c04f819b034a051c0c28063286e22144158097010a4c7c0964097828e06f4031943711163b3c04b881502d9027e063806880f706940a3807b037a022c0c28063010a0964113809f00d2126c0428061047611d480b85c1165a4a9409b409fa8ca04b203dc147011606140de809f012e00040b684b9210e148c24d8063037a0964059822710ba215442c87ef0f823c4c157807b1f0902ce11382590a82151426e8fb10b3202b43f587c5055e0ad4136836d27063b72056c22700663c4c3eb8172813f018c113825909720174034904709ca209c41287ef1d9e027c0b690c704da04b49cf82aa813f411c4128ecf02a64ce4096409789720174045818703060bac1fd407b84da00348b98edc80b303d47da90010b5a11d47df84b9210d012e0b38fb5200211d425c861e808318141278f6b04d60d741ad8ff4807f097415a402987de1c4c0804025850e1a5494f400b8166008c00540138e161c4c098400b833604b401280130116061403180970052051c05e800b00c208c412081ef0eb2010401f816c808314942598adf02f61ecc3db876d10ae219c00288150aee0f3474d403f825a010430282310966004c12d8033018241bc3b68445037900a601f8499004a025c009808b017a061403180ad1e890096012812d0a4a00fc0098029030a00f4025808508ea4c7c32691e9105a05b40b7885720a2428c24381bd00f6113a025c12d00c200a40c284b301d200fc01280610052061429d801302b2168c117804b02b615f40e981df0e12016461d8c451d4e3c62025c013054227dc02680cb02b212dc01e866d1da63e0c86b85cf0b9a1d34821811d207100a6012812d0966013429d803f002602e405a808500963a1c326883502da1eec009812301720a844fb815905ce07840eb857d02de408406d809e804b051c08381850082033c01f801300c206140ad90011f6a13cc01e816708ea00a408780ed01d61ae40128f3b2351041e09680cf02b600fc00980b9016a01840e980851d0e20cc418879d10a2564426e8ae30b3217a410e8ae8819f04b40678185002615ec259803f00c20a44074d52f02d9036e1369040819f403c009405996ca3b9c61f405782ca48ca01fc059030a00fc030819b093e051c0098069006e015c04284d30259015e30281230072022c05c805719963f5c10e80cf0056078c273919302ca097c0de40cf850e00e47b586d900621bfc26c403f830a004c04580b9033601a409181672602056c030808b0172168436981df007d03062d18f851d522b2a05ac4b700ae11b48408465016a165c74540bf8a66125a009c01302ed024e3788496802702cc0118012811f14cc0659169011d) (ReplayFast.packedGroup 6 0x22c7f18325268a06f48cf93311a064a8c2b58b0b0162073403f8081003633f403d808c802f0014034400d8016012402880390d8e503c00286d901961474007853322d2003451281132245003629994b707ea1cb4181400782d6003a002c00b000a003c006803b009201f4045802302ee001c2278487002e05440298032802f008c0cd804900fa018c045817700c200a40274007809201f403180610452022c02890f9000e00142368083010a15fc288858b025900360028146800f002c002804900fa022c2bf803b001e008c0298395000e2ad425d831f061e1b7c37086810d561d642ea845500e212243b98f9e800f12ec07f800700fe0c8c18d830f13f200ec92980fd2819001e04080fe800b12645719317000a001c187804900fa022c18d8429007656540f7831f1e1e1664006804900fa07bc04587550b0609c403980891b1604ac0e080e2801b012424c81e50fed001e24c93170076113c5718005063e3c3c0248051000e12ec87c82990fee181404081050cce19843bb87731569001e3ac800506461264571804913f201f400c87270b5a16bc7df856b061e2b8c0b5919f2519001624c931715c601244fc807d000a0c742888007001a1d6400b80190e4e409a00bc499262e2b8c18c8f0f063a27e402884bb053a1c6433384950b1e158c39283ce801b126498b8ae3000a0c64787804900a201f40f7800d053a1c6432f400d807612642279595009201f40f78007262e014400285110116043455a80812abe2c2c14882712036033403980a9025605348454007809201f4045858300921264003931715c6001418c8f0f13f201f43ac800d07c60f9c00b801909764aea019c177010a04b4845816c802f0c74955400d800e00143ac8049063a27e403e8051177a4aac00c4007800a0c2c18c803b0932113c98b8ae3009201f402881bd013a003428880a1177a00642d782390dbe005c1f4803300aa188c1ee95510102033c003809900ed00ce18e89f915c616b42d78fbf06161b7c8698032802f0c2c24c8ae3001a0274024807d00a202845de80190b5e1b7c18e89f90b5a3efc18c82390e4e4c5c787801700ea0f5c1ea877b0162123c8af84cb07c901d604a80750b69005e24c809d001a02841858ae3009201f40288bbd003216bc36f831904724c5c3c585b5002e01d603a80768143003404e81bd15c60c2c024807d07b20f8c1f383df014201547c3801880ab1e048cf8054814301c439385af0acd003604e815a800b012403e808b000a00343ac81ef0b06012403e808b0eb2109c0ec8bea813b012403e808b07250036024807d011600348a9819480ab188c3c580a0801b003424c93170109003624c93170a22056c0028ae30b32012403e808b001a015404cc1bd009201f41f780e126ee454c04e400d95c61664024807d0116003402ac007011a047c02a940d0031015601181c1032d00360de803b0932113c98b8ae3009227e403e808b001a015401187270b5a16bc9528017012a0e3c1a2878908421dec1a18fbf0132028c28080e10ac203e2051cc310b8217d407c40998b5e01ec09a90ed22c9025604a850117cd025604c80f90b822fca00bcae30b5e1c9c01d8499089e012403e86230f161e1430380172aa2020c04085b5012a14040708229013102565f48aa70a322f8200bc1bd00761264227804900a2005c04080ab25460374050824b01a5005e0248017014e02f200bc499009201f404580bf002e484202ac499009201f40458051003201c425d8e932ac21e1432780ab017e484404080178396153c257400d809201f4045800d068a10841a38ab4801b2f8c5f285130a2a2fb497b8aa8800b1264024807d01160014006801703de01541fa807080ab0014024807d0116065200bc72b1d820652006c49900764c5c3ac9595009201f43ac81ef0116074c0bb80b9187e2fd4611914506ce30d428a8acc800b00ec24c844f262e01240288511000a003455a8081015605ac80d400da4da5652002c499262e14440608049093201f404585830e561d6401d844f262e2b8c4fc805100ae0154002814f01b600340a692a301ae02c2006c04900fa022c0a780de800b126498b803b089e012403e808b0b061cac760805700aa02043ac8ae30b3227e406a80a3000a006403884bb0aaa55843c2864f095e153c9084005812a0b3c0ba81ab0f9a1f2c3e1883b225a083c00a8005001a005c03a8fd08147070c05d80a30a02037e024807d0116160c3ac89f902d64aac576878b00e10356024849900fa022c2c1872b1d821d6401d844f15c627e4028814d254602c406a81c301af187c00c829b024d0356024807d0116160c395814d2546126498b803b089e015c02a875915c627e40268085025a187c2808175024e01c41038b1080af012403e806280ab00ec24c844f009201f404585830e561d641b2931715c601543c2805700e10156041853b009201f4045805501aa035c58e8519162d035e19883c50346161c07b818d031218fc04688170f7a080c11185c51e1e2d6a06ac0830102033c55d811b15222acc35183c5054e2a8c06a93de80ab020c04080cf0a76012403e808b01ae036c06f811b151e0684153805515422ae42a780a70c46229433940df8a2e068c58c40db89ae18fa06bc0cf0a2a144c55d811b152e1a8c1e282a7154a2b3406ac6230ce6)) (q (ReplayFast.packedGroup 6 0x40ed403f85ea012201dcb0b009100e66318048806f012400080c6806b43e402440339dba0122017d205009100b69448048805722a402440298002030a012c00103dd008614c8048803f0004135401d800208ea00bc00100c5004e25c804880230174024400b95262d5428a8b58800f0004014400388ee012425c8c631492481445481cd01e500060308049000e000400181a5033601f40c2854920620212000c0010092002c00884bb05a618147fe95210b2a0092000c0490002005a008c04900fa06140058061045e001c0cd85a30cda052c0bb806103a604542f4942b00d9002e02480110026007c25d800a80270124008808500fa0614003819b000202dc00b806b0349002e024828f00023b4c7c18595001500460248007006602dc001828f1dba05dc000807d030a04540088c590b062b1a008c049000e00cc05b8003051e00fc25c804d054227dc008857f0026155c2a58fd2802701240008033016e001c001828f1dba0074008857f002600aca67401d861e44ba009c04900fa001c001828f1dba000462c812f02ee061408a805d03360a844fb801300d205a4084850d26fe1a0c251889308be01842d08aae80273ed401e911102d6467c0774011809201f401980b7000e000c1478edd000231640bb81a70309001e024800102da04b42968023034a01f40c28011010a001c337903f02b5001e02483ed000d00460249031000f012401182a1003e00044fb801080030124000801302b600b40178023003e0084024802d005e008c00f84b9034a00740de800102b605dc1f98013025a03ec40c80070e862fc40528580805f004c034800102b600740de80910335008680980fa802701240108012805b0124010c1871e82545c05b800100fa06140ad81a5025a1d0c1e9802c8027004c04d8049002614cc24c87f7003d004e02480130046008401b40138002056c000801d037a00bc01c817700261cec1f9858517de0b6c620402f803a000439d81bd005e05248928142805f00042c08001003a06f40098a70803b428c024801d1f4e000a00fc01f009100762058048800f012416282db240900060248007012e0a3c336803f006a06f400082a113ee13e425d8041004615fc03e802f1e7e3bdc00e82cb05aa00ec1088ed28077010401d83ff06960dec59d873d0d060e0200ec0490002001c00e8096805f01240038097006a008c00082a113ee19b414784f90976010402386051da6010c03e803f0afe0614022802f29fa3e6420d80610f2e450459d925108be08bc55f4047809219b414784f9054227dc16f841b03d23ff2021c049000e025c147866d006a000402382df03ea010a023c049006a340c0008007012e06f433684bb0afe3e0c3a681f50ed60ff4022c049006a001c04b8023048e00bc02e80670846127a017c049000e025c0118001005d010e0248839012d00fe02484bb0e92180c3314035800e428c04b401da56a00fa003c001000e07240018048800f0124299801d0092000403e818500d200d40bb812d000e44c40424007809201f415089f70cda0a3c27c84bb008200040348177030a0454011819b033e06a431d805d1dba05a40b7850d0d061a4c2dc85ab1d9a20944148f890f5e06b49b7806d065e011402180071771000602480b7030e107c7a0800102ba15ec0ee404180920c3c18d818f116100fe0248023005f01f40c2819b028e05dc0428061008e04cc017403b80923fcc4584039813e050a01bc0b30092039c4178078806740bc024403184623fb43d4803e805b0694042819b00b60182014c02d06a9009e0f781db02fd006e3ac81ef16610056045807d0091003695684672ade2d1a002c19d001a06f40c28015009201440118a2500d2013400284f709e600e436384dd016a488402482990046001426e807d016a051402040158092014401c800500fa025c2798069009a28941338023012e13d436381f30bba00542c1878b075e16dc06c901e802b127427a86c70bba07cc399816b0ad212347df901f03de036406483bb077a0f5408184111fe1003600681850092025c0118a2500d2071c00284dd00fa0d9427b84ef04d64f6414c8fc9006e0d8405a400d830a0124028807d000a0d940ce801509e600e427a84ed00d21b1c512849d00ae0fbc02690ed025a00340a681c50a66101c05f8f73097245140428501003615642c18027205a2e22013c49d011e1e2c2fd863680372e740478be4801b01240ce800509e601a4512807d093a13b427a805100721b1c02690ed025a0d9400684b9092e02fc2a9854b02da2bbc0ba81f12a8e2b4a006c00509e611bc0429311025a14049bb800d15ed005e25d8285027640bc75880af004e04a200ac25900c5003e0028edd240a030c0df947e801718148fb4005809200140118a25002d001e0059296800b002c007804900fa022c0bb8005000e00360b0816c800f015c00381bd04b200343e593ef025900363e08017000e001402b81bd029a04b4896801527de1f343ea8eb300c1001e0058007000b0014034800b001e012403e808b02ee0124512807d0116003400d80c500560134096816d00521f043e58031037a4fbc02b40318bfe099ca058124805305d429685ff225a04e40e5834f13a5006e026800b0092005c512803901d6003c028803103d207ac24e807d01e2147400686c7281e) (q (ReplayFast.packedGroup 4 0x440098003006e01a40cd8007004200cc0168045036e00e400e85a301a2002a003c00f008e0212002c00f010a00440008177000a01940148035012d000e02f8001802e0004002806500063d140008005001e000c0438231033a01940148473003a288a001c001033a00140328029000e1274001800f001200f401f804c800f00040ce800500ca00a40098011007600ac01b806900c2086c0de83ef0062066a000c0070002003400a82290119003600380410001001e00780848003003c004800102ee005400689ed093213cc0258007003a49ec012949703a62dc2006c00102ee005412b8011002611dc0308069006e008c2d3801d0019000600c8185003a000401e8477165a018401e804f0126169c5a386231695006600a81768003019400085991f6a11dc7ab801900910006032801d007e02b43f5800108ee2d1c21580198046010a000c01d001e002424c80011432006c014804b004e0af400c4001801e002402684f3003e429c0178033000200a40db83a680630454018400f802e003c0bb800500ca00a422b8227003a01ba027c869009300dc08c400f802e04b400a868503090026004804880030124000800e8037000400d40278002009a00cc0010031012e0258048809b016402440479e560122022c18b0091010e7e680488083) (ReplayFast.packedGroup 0 0x50002025c00b8061002a0614118800f010a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33647 : (runProg 6 (evenMask 217) (s33647,get4 s33647 0) p33647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h6 h8 h18 h36 h38 h44 h48 h56 h70 h74 h82 h85 h104 h108 h111 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z909 18),(R (R Z4764 u8 8) u56 56),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1631,(R (R Z5769 u36 36) u48 48),Z1631,Z1631⟩,⟨(R u101 Z2738 101),(R Z7164 u111 111),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z185,Z3803,Z185,Z185⟩,⟨(R u85 Z1175 85),Z4910,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6055 u6 6) u70 70),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2932 121),(R Z7816 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4144,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u74 Z1352 74),(R Z5175 u48 48),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2175 44),(R Z6660 u116 116),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3155⟩,⟨⟨Z744,Z4531,Z744,Z744⟩,⟨Z1514,Z5441,Z1514,Z1514⟩,⟨(R (R Z2485 u104 104) u111 111),(R (R Z6976 u6 6) u70 70),(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z993 18),(R Z4788 u8 8),(R u18 Z993 18),(R u18 Z993 18)⟩,⟨Z1653,(R Z5799 u48 48),Z1653,Z1653⟩,⟨Z2790,(R (R Z7463 u104 104) u111 111),Z2790,Z2790⟩⟩,⟨⟨Z331,Z3859,Z331,Z331⟩,⟨Z1201,Z4970,Z1201,Z1201⟩,⟨Z1958,(R (R Z6077 u6 6) u70 70),Z1958,Z1958⟩,(R u57 Z2950 57)⟩,⟨⟨Z596,Z4244,Z596,Z596⟩,⟨(R u91 Z1391 91),(R (R Z5294 u48 48) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R Z6730 u6 6) u70 70),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,Z3194⟩,⟨⟨Z780,(R Z4583 u36 36),Z780,Z780⟩,⟨Z1537,(R Z5484 u56 56),Z1537,Z1537⟩,⟨Z2553,(R (R (R Z6993 u6 6) u70 70) u104 104),Z2553,Z2553⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4845 u8 8) u56 56),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5848 u48 48) u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2821,(R Z7673 u111 111),Z2821,Z2821⟩⟩,⟨⟨(R Z404 u104 104),Z3887,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1234,(R Z5032 u56 56),Z1234,Z1234⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R Z6094 u6 6) u70 70),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z660,(R Z4344 u48 48),Z660,Z660⟩,⟨(R u91 Z1424 91),Z5370,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R (R Z6896 u6 6) u70 70) u111 111),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3211⟩,⟨⟨Z813,(R (R Z4659 u48 48) u56 56),Z813,Z813⟩,⟨(R u27 Z1554 27),Z5596,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2600,(R (R (R (R Z7012 u6 6) u70 70) u104 104) u116 116),Z2600,Z2600⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3750,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1119 u6 6) u21 21),(R Z4878 u8 8),(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨Z1811,(R (R Z5956 u6 6) u70 70),Z1811,Z1811⟩,⟨Z2855,(R Z7761 u111 111),Z2855,Z2855⟩⟩,⟨⟨(R u74 Z500 74),(R Z4032 u8 8),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1250,Z5090,Z1250,Z1250⟩,⟨(R u44 Z2119 44),(R Z6480 u116 116),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u74 Z704 74),Z4448,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1493 85),(R Z5397 u48 48),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2374,(R (R Z6931 u6 6) u70 70),Z2374,Z2374⟩,Z3277⟩,⟨⟨Z829,(R Z4716 u56 56),Z829,Z829⟩,⟨(R u91 Z1592 91),Z5717,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,(R (R Z7034 u6 6) u70 70),Z2662,Z2662⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3594,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z954 27),(R (R Z4774 u8 8) u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1641,(R Z5774 u36 36),Z1641,Z1641⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7362 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z189,Z3813,Z189,Z189⟩,⟨Z1180,Z4929,Z1180,Z1180⟩,⟨(R u101 Z1892 101),(R (R Z6061 u6 6) u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z557 91),Z4160,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),Z5191,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2211,(R (R Z6715 u6 6) u70 70),Z2211,Z2211⟩,Z3172⟩,⟨⟨Z753,Z4544,Z753,Z753⟩,⟨Z1518,Z5456,Z1518,Z1518⟩,⟨(R u57 Z2493 57),(R (R Z6980 u6 6) u70 70),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z1002 18),(R (R Z4795 u8 8) u56 56),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1657,(R Z5818 u48 48),Z1657,Z1657⟩,⟨Z2795,(R Z7474 u111 111),Z2795,Z2795⟩⟩,⟨⟨(R Z347 u69 69),Z3868,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1212,(R Z5005 u48 48),Z1212,Z1212⟩,⟨(R u37 Z1962 37),(R (R (R Z6081 u6 6) u70 70) u111 111),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z608,(R Z4287 u48 48),Z608,Z608⟩,⟨(R u27 Z1395 27),(R Z5309 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),Z6842,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3199⟩,⟨⟨(R Z800 u48 48),Z4604,(R Z800 u48 48),(R Z800 u48 48)⟩,⟨Z1542,(R Z5491 u48 48),Z1542,Z1542⟩,⟨(R u18 Z2559 18),(R (R Z6998 u6 6) u70 70),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3696,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1077 85),(R Z4853 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1750,(R Z5852 u48 48),Z1750,Z1750⟩,⟨(R Z2830 u56 56),(R Z7682 u116 116),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3976 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1238,(R Z5039 u48 48),Z1238,Z1238⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R Z6100 u6 6) u70 70),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z669 u69 69),Z4360,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1428 91),(R Z5377 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z6900 u6 6) u70 70),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3239⟩,⟨⟨Z817,(R Z4672 u48 48),Z817,Z817⟩,⟨(R u27 Z1564 27),(R (R Z5610 u36 36) u48 48),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2618,(R (R (R Z7022 u6 6) u70 70) u111 111),Z2618,Z2618⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3756,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1136,(R (R Z4883 u8 8) u48 48),Z1136,Z1136⟩,⟨Z1815,(R Z6010 u111 111),Z1815,Z1815⟩,⟨Z2887,(R Z7774 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u74 Z506 74),(R Z4048 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5116,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2131 44),(R Z6552 u111 111),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z713,Z4472,Z713,Z713⟩,⟨Z1502,(R Z5401 u48 48),Z1502,Z1502⟩,⟨Z2379,(R (R Z6937 u6 6) u70 70),Z2379,Z2379⟩,(R (R Z3290 u48 48) u56 56)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4732,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1606,Z5729,Z1606,Z1606⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7060 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),(R (R Z4780 u8 8) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1645,(R Z5780 u36 36),Z1645,Z1645⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7388 u111 111) u116 116),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z193,Z3824,Z193,Z193⟩,⟨(R u85 Z1186 85),Z4944,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1898 101),(R (R Z6065 u6 6) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u44 Z572 44),(R Z4176 u56 56),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1382 91),Z5260,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2221 u108 108) u111 111),(R (R Z6721 u6 6) u70 70),(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,Z3176⟩,⟨⟨Z764,(R Z4560 u36 36),Z764,Z764⟩,⟨Z1528,(R Z5468 u36 36),Z1528,Z1528⟩,⟨(R u121 Z2523 121),(R (R (R Z6984 u6 6) u70 70) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3313⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3647,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1008,(R (R Z4806 u8 8) u48 48),Z1008,Z1008⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5828 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2801,Z7646,Z2801,Z2801⟩⟩,⟨⟨(R Z352 u69 69),Z3876,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5017 u36 36) u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1972 37),(R (R (R Z6085 u6 6) u70 70) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z639,(R Z4299 u56 56),Z639,Z639⟩,⟨(R u27 Z1400 27),(R Z5323 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),(R (R Z6885 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3203⟩,⟨⟨Z804,Z4632,Z804,Z804⟩,⟨Z1546,Z5507,Z1546,Z1546⟩,⟨(R Z2588 u116 116),(R (R Z7003 u6 6) u70 70),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3727,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4860 u8 8) u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1761,Z5861,Z1761,Z1761⟩,⟨Z2837,Z7695,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z450 65),(R Z3991 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1242,Z5055,Z1242,Z1242⟩,⟨(R u121 Z2096 121),(R Z6150 u111 111),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u44 Z3066 44)⟩,⟨⟨Z675,(R Z4395 u48 48),Z675,Z675⟩,⟨(R Z1468 u21 21),(R Z5381 u36 36),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2361,(R (R Z6922 u6 6) u70 70),Z2361,Z2361⟩,Z3259⟩,⟨⟨Z821,Z4688,Z821,Z821⟩,⟨(R u27 Z1571 27),(R Z5649 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2641 u116 116),(R (R Z7026 u6 6) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3472⟩⟩,⟨⟨⟨Z172,Z3784,Z172,Z172⟩,⟨Z1156,(R (R Z4887 u8 8) u48 48),Z1156,Z1156⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6032 u6 6) u70 70),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7805 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4093 u48 48),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5144 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2160,(R Z6570 u104 104),Z2160,Z2160⟩,(R u121 Z3132 121)⟩,⟨⟨Z726,Z4504,Z726,Z726⟩,⟨Z1506,(R Z5412 u56 56),Z1506,Z1506⟩,⟨Z2401,(R (R (R Z6942 u6 6) u70 70) u116 116),Z2401,Z2401⟩,Z3294⟩,⟨⟨(R u18 Z896 18),(R (R Z4744 u8 8) u48 48),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1621,(R Z5737 u48 48),Z1621,Z1621⟩,⟨(R u37 Z2708 37),Z7118,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3617,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z982 91),(R Z4784 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1649,(R Z5786 u36 36),Z1649,Z1649⟩,⟨(R (R Z2779 u38 38) u56 56),Z7447,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3837,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1190 85),Z4957,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1936 101),(R (R (R Z6069 u6 6) u70 70) u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u44 Z585 44),Z4212,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1387 91),Z5282,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2239 44),(R (R (R Z6726 u6 6) u70 70) u111 111),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3181⟩,⟨⟨(R Z775 u111 111),(R Z4572 u36 36),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1532,(R Z5477 u56 56),Z1532,Z1532⟩,⟨Z2541,(R (R Z6989 u6 6) u70 70),Z2541,Z2541⟩,Z3317⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3663,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4822 u8 8) u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5839 u48 48) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2805,(R Z7661 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z396,Z3882,Z396,Z396⟩,⟨Z1230,(R Z5025 u56 56),Z1230,Z1230⟩,⟨(R u101 Z1997 101),(R (R Z6089 u6 6) u70 70),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z644,Z4312,Z644,Z644⟩,⟨(R u27 Z1404 27),Z5364,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2325 u111 111),(R (R Z6891 u6 6) u70 70),(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3207⟩,⟨⟨Z809,Z4640,Z809,Z809⟩,⟨Z1550,(R Z5573 u56 56),Z1550,Z1550⟩,⟨(R Z2592 u82 82),(R (R Z7007 u6 6) u70 70),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3745,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 Z1106 18),(R (R Z4865 u8 8) u36 36),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R Z1786 u36 36),(R Z5871 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2845,(R Z7755 u116 116),Z2845,Z2845⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z4012 u8 8) u36 36),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1246,(R Z5078 u36 36),Z1246,Z1246⟩,⟨(R u121 Z2109 121),(R Z6319 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u74 Z698 74),Z4416,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1476,(R Z5390 u48 48),Z1476,Z1476⟩,⟨Z2367,(R (R (R Z6927 u6 6) u70 70) u111 111),Z2367,Z2367⟩,Z3264⟩,⟨⟨Z825,Z4704,Z825,Z825⟩,⟨(R u91 Z1585 91),(R (R Z5689 u48 48) u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2646,(R (R (R Z7030 u6 6) u70 70) u111 111),Z2646,Z2646⟩,Z3495⟩⟩,⟨⟨⟨Z179,Z3793,Z179,Z179⟩,⟨(R Z1169 u21 21),(R (R Z4898 u8 8) u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1879 37),(R (R Z6042 u6 6) u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7810 u104 104) u111 111),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4108 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,(R (R Z5150 u36 36) u48 48),Z1307,Z1307⟩,⟨(R Z2164 u108 108),Z6600,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z733,Z4520,Z733,Z733⟩,⟨Z1510,Z5431,Z1510,Z1510⟩,⟨(R Z2407 u48 48),(R (R Z6971 u6 6) u70 70),(R Z2407 u48 48),(R Z2407 u48 48)⟩,Z3299⟩,⟨⟨(R u18 Z905 18),(R Z4756 u8 8),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1627,(R Z5749 u56 56),Z1627,Z1627⟩,⟨(R u101 Z2729 101),Z7142,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z936,(R Z4768 u8 8),Z936,Z936⟩,⟨Z1632,(R (R (R Z5770 u36 36) u48 48) u56 56),Z1632,Z1632⟩,⟨(R u101 Z2740 101),(R Z7335 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z186,Z3805,Z186,Z186⟩,⟨(R u85 Z1176 85),Z4912,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1889 101),(R (R Z6056 u6 6) u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2933 121),(R Z7817 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4148,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1355 u82 82),(R Z5177 u48 48),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 Z2177 44),(R Z6692 u116 116),(R u44 Z2177 44),(R u44 Z2177 44)⟩,Z3158⟩,⟨⟨Z747,Z4532,Z747,Z747⟩,⟨Z1515,Z5443,Z1515,Z1515⟩,⟨(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z6977 u6 6) u70 70) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,(R (R Z4789 u8 8) u36 36),Z996,Z996⟩,⟨Z1654,(R Z5811 u56 56),Z1654,Z1654⟩,⟨Z2792,(R (R Z7464 u104 104) u116 116),Z2792,Z2792⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨Z1202,Z4971,Z1202,Z1202⟩,⟨(R u37 Z1959 37),(R (R Z6078 u6 6) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z602 74),Z4256,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1392 91),(R Z5295 u48 48),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2276,(R Z6743 u111 111),Z2276,Z2276⟩,Z3195⟩,⟨⟨Z783,(R Z4584 u36 36),Z783,Z783⟩,⟨Z1539,Z5485,Z1539,Z1539⟩,⟨(R u18 Z2554 18),(R (R Z6995 u6 6) u70 70),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1069 85),(R Z4850 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5849 u48 48) u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2824,(R Z7674 u116 116),Z2824,Z2824⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3888,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1235,Z5034,Z1235,Z1235⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6095 u6 6) u70 70),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z665 u69 69),Z4348,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1425 91),(R Z5374 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2352 u48 48),(R (R (R Z6897 u6 6) u70 70) u116 116),(R Z2352 u48 48),(R Z2352 u48 48)⟩,Z3219⟩,⟨⟨Z814,(R (R Z4660 u48 48) u56 56),Z814,Z814⟩,⟨(R u27 Z1558 27),(R Z5601 u48 48),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2601,(R (R (R Z7013 u6 6) u70 70) u104 104),Z2601,Z2601⟩,Z3443⟩⟩,⟨⟨⟨Z139,Z3752,Z139,Z139⟩,⟨(R u85 Z1123 85),(R (R Z4879 u8 8) u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1812,Z5958,Z1812,Z1812⟩,⟨Z2856,(R Z7770 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4036 u8 8) u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1251,Z5091,Z1251,Z1251⟩,⟨Z2122,Z6536,Z2122,Z2122⟩,Z3105⟩,⟨⟨Z707,(R Z4456 u56 56),Z707,Z707⟩,⟨Z1496,(R Z5398 u48 48),Z1496,Z1496⟩,⟨Z2376,(R (R Z6934 u6 6) u70 70),Z2376,Z2376⟩,(R (R Z3285 u48 48) u56 56)⟩,⟨⟨Z830,(R Z4720 u56 56),Z830,Z830⟩,⟨(R u91 Z1596 91),(R Z5718 u48 48),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7035 u6 6) u70 70),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z964 91),(R Z4775 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1642,(R (R Z5775 u36 36) u56 56),Z1642,Z1642⟩,⟨Z2753,(R (R Z7372 u104 104) u111 111),Z2753,Z2753⟩⟩,⟨⟨Z190,Z3814,Z190,Z190⟩,⟨Z1182,(R Z4933 u56 56),Z1182,Z1182⟩,⟨(R u101 Z1894 101),(R (R Z6062 u6 6) u70 70),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z558 91),(R Z4161 u48 48),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1379 91),Z5202,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2217 u108 108) u111 111),(R (R Z6716 u6 6) u70 70),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,Z3173⟩,⟨⟨Z755,Z4548,Z755,Z755⟩,⟨Z1520,(R Z5457 u48 48),Z1520,Z1520⟩,⟨Z2511,(R (R Z6981 u6 6) u70 70),Z2511,Z2511⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z1003 18),(R Z4796 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1658,(R (R Z5819 u48 48) u56 56),Z1658,Z1658⟩,⟨Z2797,(R Z7475 u116 116),Z2797,Z2797⟩⟩,⟨⟨(R Z348 u69 69),Z3873,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1222 u8 8),(R Z5008 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1969 37),(R (R (R Z6082 u6 6) u70 70) u111 111),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z616 u108 108),(R Z4288 u48 48),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1397 27),Z5316,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),(R (R Z6859 u104 104) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3200⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4612,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1543,(R Z5492 u48 48),Z1543,Z1543⟩,⟨(R u18 Z2560 18),(R (R Z6999 u6 6) u70 70),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3697,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1079 85),(R (R Z4855 u8 8) u56 56),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1752,(R Z5853 u56 56),Z1752,Z1752⟩,⟨(R Z2831 u56 56),Z7688,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z3980 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1239,(R Z5043 u56 56),Z1239,Z1239⟩,⟨(R u57 Z2067 57),Z6130,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z670 u69 69),Z4364,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1429 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2356,(R (R Z6917 u6 6) u70 70),Z2356,Z2356⟩,Z3241⟩,⟨⟨Z818,Z4676,Z818,Z818⟩,⟨(R u27 Z1565 27),Z5623,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2620,(R (R (R Z7023 u6 6) u70 70) u116 116),Z2620,Z2620⟩,Z3469⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3757,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1147 u70 70) u82 82),(R (R Z4884 u8 8) u48 48),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1817,(R (R Z6029 u6 6) u70 70),Z1817,Z1817⟩,⟨Z2889,(R Z7775 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u74 Z507 74),Z4052,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5127,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2148,(R Z6556 u116 116),Z2148,Z2148⟩,(R u57 Z3116 57)⟩,⟨⟨(R u74 Z716 74),(R Z4476 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1503,(R Z5402 u48 48),Z1503,Z1503⟩,⟨Z2380,(R (R (R Z6938 u6 6) u70 70) u104 104),Z2380,Z2380⟩,Z3291⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4734 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1614,(R (R Z5734 u48 48) u56 56),Z1614,Z1614⟩,⟨Z2700,Z7072,Z2700,Z2700⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z973 91),(R Z4781 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1646,(R (R Z5783 u36 36) u56 56),Z1646,Z1646⟩,⟨(R (R Z2776 u38 38) u56 56),Z7424,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3830,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1187 85),(R Z4945 u48 48),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1899 101),(R (R Z6066 u6 6) u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u44 Z574 44),Z4180,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1383 91),(R Z5264 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2226 44),(R (R Z6722 u6 6) u70 70),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3178⟩,⟨⟨(R Z772 u111 111),(R (R Z4563 u36 36) u48 48),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1529,(R Z5470 u36 36),Z1529,Z1529⟩,⟨(R u121 Z2525 121),(R (R Z6986 u6 6) u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3314⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3649,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1021,(R (R Z4809 u8 8) u56 56),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5829,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2802,Z7649,Z2802,Z2802⟩⟩,⟨⟨Z384,Z3879,Z384,Z384⟩,⟨(R (R Z1226 u8 8) u56 56),Z5021,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z1973 37),(R (R (R Z6086 u6 6) u70 70) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z640,(R Z4300 u56 56),Z640,Z640⟩,⟨(R u27 Z1401 27),Z5324,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),(R (R Z6886 u6 6) u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3204⟩,⟨⟨Z805,(R Z4633 u56 56),Z805,Z805⟩,⟨Z1547,Z5529,Z1547,Z1547⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R (R Z7004 u6 6) u70 70) u111 111),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R (R Z4861 u8 8) u36 36) u48 48),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1762,(R Z5863 u56 56),Z1762,Z1762⟩,⟨Z2839,Z7696,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z486 74),(R Z3996 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1243,(R Z5066 u48 48),Z1243,Z1243⟩,⟨(R u121 Z2100 121),(R Z6262 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u44 Z3069 44)⟩,⟨⟨Z681,(R Z4396 u48 48),Z681,Z681⟩,⟨(R Z1469 u21 21),Z5382,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2362,(R (R Z6923 u6 6) u70 70),Z2362,Z2362⟩,(R Z3260 u111 111)⟩,⟨⟨Z822,Z4692,Z822,Z822⟩,⟨(R u27 Z1572 27),(R Z5656 u48 48),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2642 u116 116),(R (R (R (R Z7027 u6 6) u70 70) u111 111) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3475⟩⟩,⟨⟨⟨Z174,Z3786,Z174,Z174⟩,⟨Z1158,(R (R Z4888 u8 8) u48 48),Z1158,Z1158⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6038 u6 6) u70 70),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7806 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4095 u48 48),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5145,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2161 74),(R Z6572 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z3136 121)⟩,⟨⟨Z727,Z4508,Z727,Z727⟩,⟨Z1507,(R Z5414 u56 56),Z1507,Z1507⟩,⟨(R Z2403 u48 48),(R (R Z6943 u6 6) u70 70),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3295⟩,⟨⟨(R u18 Z898 18),(R Z4746 u8 8),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1622,(R Z5743 u56 56),Z1622,Z1622⟩,⟨(R u37 Z2712 37),(R Z7132 u111 111),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,(R Z4785 u8 8),Z985,Z985⟩,⟨Z1650,(R Z5789 u48 48),Z1650,Z1650⟩,⟨Z2780,(R Z7448 u111 111),Z2780,Z2780⟩⟩,⟨⟨(R Z323 u8 8),Z3841,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1193,Z4958,Z1193,Z1193⟩,⟨(R u101 Z1937 101),(R (R (R Z6070 u6 6) u70 70) u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2946⟩,⟨⟨(R Z586 u10 10),(R Z4216 u36 36),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1388 91),(R Z5288 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R (R Z6727 u6 6) u70 70) u116 116),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,Z3186⟩,⟨⟨(R Z776 u111 111),(R (R Z4575 u36 36) u56 56),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1533,Z5478,Z1533,Z1533⟩,⟨(R u18 Z2545 18),(R (R Z6990 u6 6) u70 70),(R u18 Z2545 18),(R u18 Z2545 18)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z4827 u8 8),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5840 u48 48),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2806,(R (R Z7662 u104 104) u111 111),Z2806,Z2806⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3883,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1231,Z5027,Z1231,Z1231⟩,⟨(R u101 Z2000 101),(R (R Z6090 u6 6) u70 70),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z647,Z4320,Z647,Z647⟩,⟨(R u91 Z1421 91),Z5365,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,(R (R Z6892 u6 6) u70 70),Z2329,Z2329⟩,Z3208⟩,⟨⟨Z810,(R Z4652 u48 48),Z810,Z810⟩,⟨Z1551,Z5585,Z1551,Z1551⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7008 u6 6) u70 70),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z1108 18),(R (R Z4867 u8 8) u36 36),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R Z1787 u36 36),(R (R Z5953 u6 6) u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2850,Z7756,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4023 u8 8) u48 48),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1247,(R Z5081 u48 48),Z1247,Z1247⟩,⟨Z2112,(R Z6320 u104 104),Z2112,Z2112⟩,(R Z3100 u116 116)⟩,⟨⟨Z700,Z4428,Z700,Z700⟩,⟨(R u85 Z1481 85),Z5392,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2368,(R (R (R Z6928 u6 6) u70 70) u116 116),Z2368,Z2368⟩,Z3265⟩,⟨⟨Z826,Z4708,Z826,Z826⟩,⟨(R u91 Z1586 91),(R Z5691 u48 48),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,(R (R (R Z7031 u6 6) u70 70) u116 116),Z2649,Z2649⟩,Z3527⟩⟩,⟨⟨⟨Z180,Z3794,Z180,Z180⟩,⟨(R Z1170 u21 21),(R (R Z4899 u8 8) u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1880 37),(R (R Z6044 u6 6) u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2929 57),(R (R Z7811 u104 104) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4112,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u18 Z1322 18),Z5167,(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨Z2170,(R (R Z6610 u104 104) u111 111),Z2170,Z2170⟩,(R u121 Z3143 121)⟩,⟨⟨Z739,Z4524,Z739,Z739⟩,⟨Z1511,Z5432,Z1511,Z1511⟩,⟨Z2477,(R (R Z6972 u6 6) u70 70),Z2477,Z2477⟩,Z3300⟩,⟨⟨(R u18 Z906 18),(R Z4757 u8 8),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1628,(R (R Z5761 u36 36) u48 48),Z1628,Z1628⟩,⟨(R u101 Z2732 101),Z7143,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z941 27),(R Z4769 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1635,(R (R Z5771 u36 36) u48 48),Z1635,Z1635⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7343,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z187,Z3810,Z187,Z187⟩,⟨(R u85 Z1177 85),(R Z4914 u48 48),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1890 101),(R (R Z6058 u6 6) u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2934 121),(R (R Z7843 u111 111) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4152 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1363 27),(R Z5179 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2179 44),(R Z6696 u116 116),(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3166⟩,⟨⟨Z751,Z4536,Z751,Z751⟩,⟨Z1516,Z5452,Z1516,Z1516⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R (R Z6978 u6 6) u70 70) u116 116),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1000 18),(R Z4791 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1655,Z5815,Z1655,Z1655⟩,⟨Z2793,(R Z7466 u104 104),Z2793,Z2793⟩⟩,⟨⟨Z335,Z3864,Z335,Z335⟩,⟨Z1203,Z4976,Z1203,Z1203⟩,⟨(R u37 Z1960 37),(R (R Z6079 u6 6) u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z603 74),Z4272,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1393 91),(R Z5297 u48 48),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2278 37),(R Z6774 u111 111),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3196⟩,⟨⟨Z789,(R Z4588 u36 36),Z789,Z789⟩,⟨Z1540,(R Z5489 u48 48),Z1540,Z1540⟩,⟨(R u18 Z2556 18),(R (R (R Z6996 u6 6) u70 70) u111 111),(R u18 Z2556 18),(R u18 Z2556 18)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3692,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1070 85),(R Z4851 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1737 u38 38),(R Z5850 u48 48),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2827 u56 56),Z7676,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z406,Z3890,Z406,Z406⟩,⟨Z1236,Z5035,Z1236,Z1236⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R Z6096 u6 6) u70 70),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z666 u69 69),Z4352,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1426 91),(R (R Z5375 u36 36) u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z6898 u6 6) u70 70),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3233⟩,⟨⟨Z815,(R Z4664 u48 48),Z815,Z815⟩,⟨(R u27 Z1559 27),(R Z5604 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2604,(R (R (R Z7014 u6 6) u70 70) u104 104),Z2604,Z2604⟩,Z3445⟩⟩,⟨⟨⟨Z141,Z3753,Z141,Z141⟩,⟨(R u85 Z1125 85),(R Z4880 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1813,Z5966,Z1813,Z1813⟩,⟨Z2857,(R (R Z7771 u104 104) u111 111),Z2857,Z2857⟩⟩,⟨⟨(R u74 Z504 74),(R Z4040 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1252,(R Z5108 u48 48),Z1252,Z1252⟩,⟨(R u44 Z2128 44),(R Z6538 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z709 74),Z4460,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1500,(R (R Z5399 u48 48) u56 56),Z1500,Z1500⟩,⟨Z2377,(R (R Z6935 u6 6) u70 70),Z2377,Z2377⟩,(R (R Z3288 u48 48) u56 56)⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4724,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u91 Z1597 91),(R Z5725 u48 48),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7036 u6 6) u70 70),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),(R (R Z4777 u8 8) u48 48),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,(R Z5776 u36 36),Z1643,Z1643⟩,⟨Z2758,(R (R Z7373 u104 104) u116 116),Z2758,Z2758⟩⟩,⟨⟨Z191,Z3816,Z191,Z191⟩,⟨Z1183,Z4934,Z1183,Z1183⟩,⟨(R u101 Z1895 101),(R (R Z6063 u6 6) u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z560,(R Z4163 u48 48),Z560,Z560⟩,⟨(R u91 Z1380 91),(R Z5204 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2219 u108 108) u111 111),(R (R Z6719 u6 6) u70 70),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,Z3174⟩,⟨⟨Z758,Z4552,Z758,Z758⟩,⟨Z1521,Z5462,Z1521,Z1521⟩,⟨(R u121 Z2516 121),(R (R Z6982 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z1004 18),(R Z4797 u8 8),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5820 u48 48),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2799,(R Z7484 u116 116),Z2799,Z2799⟩⟩,⟨⟨(R Z349 u69 69),Z3874,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1223 u56 56),(R (R Z5014 u36 36) u48 48),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z1970 37),(R (R (R Z6083 u6 6) u70 70) u111 111),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2975 121)⟩,⟨⟨Z618,Z4292,Z618,Z618⟩,⟨(R u27 Z1398 27),(R Z5317 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),(R Z6875 u111 111),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3201⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z4621 u48 48),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1544,(R Z5495 u56 56),Z1544,Z1544⟩,⟨Z2573,(R (R Z7000 u6 6) u70 70),Z2573,Z2573⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4856 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1759,(R Z5857 u56 56),Z1759,Z1759⟩,⟨Z2834,Z7691,Z2834,Z2834⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3984 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1240,(R Z5051 u56 56),Z1240,Z1240⟩,⟨Z2086,(R Z6138 u104 104),Z2086,Z2086⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z671,Z4380,Z671,Z671⟩,⟨(R u91 Z1430 91),(R Z5379 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2358,(R (R Z6920 u6 6) u70 70),Z2358,Z2358⟩,Z3246⟩,⟨⟨Z819,(R Z4680 u56 56),Z819,Z819⟩,⟨(R u27 Z1566 27),(R (R Z5634 u48 48) u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2632,(R (R Z7024 u6 6) u70 70),Z2632,Z2632⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3763,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1148,(R (R (R Z4885 u8 8) u48 48) u56 56),Z1148,Z1148⟩,⟨Z1848,(R (R Z6030 u6 6) u70 70),Z1848,Z1848⟩,⟨Z2894,(R Z7789 u111 111),Z2894,Z2894⟩⟩,⟨⟨(R u74 Z508 74),Z4080,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5140,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u74 Z2150 74),Z6562,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z721 u70 70),(R Z4488 u48 48),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1504,(R Z5404 u56 56),Z1504,Z1504⟩,⟨Z2381,(R (R Z6940 u6 6) u70 70),Z2381,Z2381⟩,Z3292⟩,⟨⟨(R u18 Z887 18),(R Z4735 u8 8),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1617,(R Z5735 u48 48),Z1617,Z1617⟩,⟨(R u37 Z2703 37),(R Z7074 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),(R Z4782 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1647,(R (R Z5784 u36 36) u56 56),Z1647,Z1647⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7426 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3833,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1188 85),(R Z4948 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1901 101),(R (R Z6067 u6 6) u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u44 Z583 44),Z4184,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1384 91),(R (R Z5270 u36 36) u48 48),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2227 44),(R (R (R Z6723 u6 6) u70 70) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3179⟩,⟨⟨(R Z773 u111 111),(R (R Z4564 u36 36) u48 48),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1530,(R Z5472 u36 36),Z1530,Z1530⟩,⟨(R u121 Z2529 121),(R (R (R Z6987 u6 6) u70 70) u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R Z4810 u8 8),Z1032,Z1032⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5832 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2803,(R Z7652 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z385,Z3880,Z385,Z385⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5022 u48 48),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1974 37),(R (R (R Z6087 u6 6) u70 70) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z642,Z4304,Z642,Z642⟩,⟨(R u27 Z1402 27),(R Z5333 u48 48),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),(R (R Z6889 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3205⟩,⟨⟨Z807,(R Z4635 u56 56),Z807,Z807⟩,⟨Z1548,(R Z5535 u48 48),Z1548,Z1548⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R (R Z7005 u6 6) u70 70) u116 116),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4863 u8 8) u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1763,(R Z5869 u56 56),Z1763,Z1763⟩,⟨Z2840,(R Z7737 u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z489 74),(R Z4004 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1244,Z5072,Z1244,Z1244⟩,⟨(R u121 Z2102 121),(R Z6264 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u44 Z3072 44)⟩,⟨⟨Z687,(R Z4408 u56 56),Z687,Z687⟩,⟨Z1470,(R Z5383 u48 48),Z1470,Z1470⟩,⟨Z2365,(R (R (R Z6924 u6 6) u70 70) u104 104),Z2365,Z2365⟩,(R Z3262 u111 111)⟩,⟨⟨Z823,(R Z4696 u56 56),Z823,Z823⟩,⟨(R u91 Z1580 91),(R Z5659 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2644 u116 116),(R (R (R Z7028 u6 6) u70 70) u111 111),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3489⟩⟩,⟨⟨⟨Z176,Z3789,Z176,Z176⟩,⟨Z1167,(R (R Z4890 u8 8) u56 56),Z1167,Z1167⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z6040 u6 6) u70 70),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R Z2909 u104 104),(R Z7807 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z512,(R Z4096 u48 48),Z512,Z512⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5148 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u74 Z2162 74),(R Z6584 u111 111),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z3137 121)⟩,⟨⟨Z728,(R Z4515 u36 36),Z728,Z728⟩,⟨Z1508,(R Z5421 u36 36),Z1508,Z1508⟩,⟨(R Z2404 u48 48),(R (R Z6944 u6 6) u70 70),(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3297⟩,⟨⟨(R u18 Z901 18),(R (R Z4747 u8 8) u56 56),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1624,(R Z5747 u56 56),Z1624,Z1624⟩,⟨(R u37 Z2714 37),(R Z7137 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R Z4786 u8 8),Z989,Z989⟩,⟨Z1651,(R Z5792 u56 56),Z1651,Z1651⟩,⟨Z2781,Z7450,Z2781,Z2781⟩⟩,⟨⟨(R Z324 u8 8),Z3854,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1194,(R Z4962 u56 56),Z1194,Z1194⟩,⟨(R u101 Z1939 101),(R (R (R Z6071 u6 6) u70 70) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z592 74),(R Z4228 u48 48),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1389 91),Z5289,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R Z6728 u6 6) u70 70),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,Z3192⟩,⟨⟨Z777,(R (R Z4576 u36 36) u56 56),Z777,Z777⟩,⟨Z1534,(R Z5481 u48 48),Z1534,Z1534⟩,⟨(R u18 Z2551 18),(R (R Z6991 u6 6) u70 70),(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3326⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3668,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z4838 u8 8),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1712,(R (R Z5843 u48 48) u56 56),Z1712,Z1712⟩,⟨Z2817,(R (R Z7663 u104 104) u116 116),Z2817,Z2817⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3884,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1232,Z5028,Z1232,Z1232⟩,⟨(R (R Z2009 u104 104) u111 111),(R (R Z6091 u6 6) u70 70),(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,Z2998⟩,⟨⟨Z648,Z4328,Z648,Z648⟩,⟨(R u91 Z1422 91),(R Z5366 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2348,(R (R (R Z6893 u6 6) u70 70) u104 104),Z2348,Z2348⟩,Z3209⟩,⟨⟨Z811,(R Z4656 u48 48),Z811,Z811⟩,⟨Z1552,Z5587,Z1552,Z1552⟩,⟨Z2594,(R (R (R Z7010 u6 6) u70 70) u104 104),Z2594,Z2594⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1110,(R (R Z4872 u8 8) u56 56),Z1110,Z1110⟩,⟨(R Z1788 u36 36),(R (R Z5954 u6 6) u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2853,(R (R Z7759 u111 111) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4024 u8 8) u48 48),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1248,(R Z5084 u56 56),Z1248,Z1248⟩,⟨Z2117,(R Z6462 u104 104),Z2117,Z2117⟩,(R Z3101 u108 108)⟩,⟨⟨Z701,(R Z4432 u36 36),Z701,Z701⟩,⟨(R u85 Z1482 85),(R Z5393 u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2369,(R (R Z6929 u6 6) u70 70),Z2369,Z2369⟩,Z3268⟩,⟨⟨Z827,(R Z4711 u56 56),Z827,Z827⟩,⟨(R u91 Z1590 91),(R (R Z5710 u36 36) u48 48),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,(R (R (R Z7032 u6 6) u70 70) u116 116),Z2651,Z2651⟩,Z3530⟩⟩,⟨⟨⟨Z183,Z3795,Z183,Z183⟩,⟨Z1173,(R (R Z4900 u8 8) u56 56),Z1173,Z1173⟩,⟨(R u37 Z1883 37),(R (R Z6053 u6 6) u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2930 121),(R (R Z7813 u104 104) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4124,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1330 u10 10),(R Z5173 u48 48),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2171 44),(R (R Z6616 u104 104) u116 116),(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z740,(R Z4527 u48 48),Z740,Z740⟩,⟨Z1512,Z5435,Z1512,Z1512⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R Z6973 u6 6) u70 70),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,Z3302⟩,⟨⟨(R u18 Z907 18),(R Z4759 u8 8),(R u18 Z907 18),(R u18 Z907 18)⟩,⟨Z1629,(R (R Z5764 u36 36) u56 56),Z1629,Z1629⟩,⟨(R u101 Z2734 101),(R (R Z7148 u104 104) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z945 27),(R Z4773 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1640,(R (R Z5773 u36 36) u48 48),Z1640,Z1640⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7357 u111 111),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z188,Z3811,Z188,Z188⟩,⟨(R u85 Z1178 85),Z4928,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1891 101),(R (R Z6060 u6 6) u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z555 91),Z4156,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1377 27),(R Z5188 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2196,(R (R Z6713 u6 6) u70 70),Z2196,Z2196⟩,Z3168⟩,⟨⟨Z752,(R Z4540 u56 56),Z752,Z752⟩,⟨Z1517,(R Z5454 u36 36),Z1517,Z1517⟩,⟨(R u57 Z2490 57),(R (R Z6979 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z1001 18),(R (R Z4792 u8 8) u48 48),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1656,(R Z5817 u48 48),Z1656,Z1656⟩,⟨Z2794,(R Z7467 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z336,Z3866,Z336,Z336⟩,⟨Z1206,Z5004,Z1206,Z1206⟩,⟨(R u37 Z1961 37),(R (R Z6080 u6 6) u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z605 74),(R Z4276 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1394,(R Z5299 u56 56),Z1394,Z1394⟩,⟨(R u37 Z2281 37),(R Z6821 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3198⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z4596 u48 48),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1541,(R (R Z5490 u48 48) u56 56),Z1541,Z1541⟩,⟨(R u18 Z2557 18),(R (R (R Z6997 u6 6) u70 70) u116 116),(R u18 Z2557 18),(R u18 Z2557 18)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1073 85),(R (R Z4852 u8 8) u48 48),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1749,(R Z5851 u48 48),Z1749,Z1749⟩,⟨(R Z2829 u56 56),(R Z7680 u111 111),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z429 u10 10),Z3891,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1237,(R (R Z5038 u48 48) u56 56),Z1237,Z1237⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R Z6098 u6 6) u70 70),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z668 u69 69),(R Z4356 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1427 91),(R Z5376 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R (R Z6899 u6 6) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3234⟩,⟨⟨Z816,(R Z4668 u48 48),Z816,Z816⟩,⟨(R u27 Z1560 27),Z5606,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2616,(R (R (R Z7015 u6 6) u70 70) u104 104),Z2616,Z2616⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3754,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1130 85),(R Z4882 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1814,(R Z5998 u104 104),Z1814,Z1814⟩,⟨Z2858,(R (R Z7772 u104 104) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u74 Z505 74),(R Z4044 u8 8),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1253,Z5115,Z1253,Z1253⟩,⟨(R u44 Z2129 44),(R Z6540 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u74 Z710 74),Z4464,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1501,(R Z5400 u48 48),Z1501,Z1501⟩,⟨Z2378,(R (R Z6936 u6 6) u70 70),Z2378,Z2378⟩,(R (R Z3289 u48 48) u56 56)⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4728,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u91 Z1598 91),(R Z5728 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7058,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3599,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z970 91),(R Z4778 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1644,(R (R Z5779 u36 36) u56 56),Z1644,Z1644⟩,⟨Z2771,(R Z7376 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z192,Z3823,Z192,Z192⟩,⟨Z1184,Z4943,Z1184,Z1184⟩,⟨(R u101 Z1896 101),(R (R Z6064 u6 6) u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z565,(R Z4164 u48 48),Z565,Z565⟩,⟨(R u91 Z1381 91),Z5219,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2220 u108 108),(R (R Z6720 u6 6) u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3175⟩,⟨⟨Z761,(R Z4556 u36 36),Z761,Z761⟩,⟨Z1527,(R Z5467 u36 36),Z1527,Z1527⟩,⟨(R u121 Z2519 121),(R (R Z6983 u6 6) u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z1005 18),(R Z4798 u8 8),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5824 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2800,Z7633,Z2800,Z2800⟩⟩,⟨⟨(R Z350 u69 69),Z3875,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5015 u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1971 37),(R (R (R Z6084 u6 6) u70 70) u111 111),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z621,Z4296,Z621,Z621⟩,⟨(R u27 Z1399 27),(R Z5320 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),(R Z6878 u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3202⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z4624 u48 48),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1545,(R Z5503 u56 56),Z1545,Z1545⟩,⟨Z2584,(R (R (R Z7001 u6 6) u70 70) u104 104),Z2584,Z2584⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4857 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1760,(R Z5859 u56 56),Z1760,Z1760⟩,⟨Z2836,(R Z7693 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z443 65),(R Z3988 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1241,Z5054,Z1241,Z1241⟩,⟨(R u121 Z2093 121),Z6148,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3052⟩,⟨⟨Z674,(R Z4384 u36 36),Z674,Z674⟩,⟨Z1447,(R Z5380 u36 36),Z1447,Z1447⟩,⟨Z2359,(R (R Z6921 u6 6) u70 70),Z2359,Z2359⟩,(R Z3258 u111 111)⟩,⟨⟨Z820,Z4684,Z820,Z820⟩,⟨(R u27 Z1570 27),(R Z5636 u48 48),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2639,(R (R Z7025 u6 6) u70 70),Z2639,Z2639⟩,Z3471⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3767,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1154,(R (R Z4886 u8 8) u48 48),Z1154,Z1154⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z6031 u6 6) u70 70),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2900,(R (R Z7804 u104 104) u116 116),Z2900,Z2900⟩⟩,⟨⟨(R u74 Z509 74),(R Z4084 u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5141 u48 48),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u74 Z2152 74),Z6564,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z3118 57)⟩,⟨⟨Z724,(R Z4500 u56 56),Z724,Z724⟩,⟨Z1505,(R Z5408 u56 56),Z1505,Z1505⟩,⟨Z2394,(R (R (R Z6941 u6 6) u70 70) u111 111),Z2394,Z2394⟩,Z3293⟩,⟨⟨(R u18 Z894 18),(R (R Z4741 u8 8) u36 36),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1620,(R Z5736 u48 48),Z1620,Z1620⟩,⟨(R u37 Z2706 37),(R Z7078 u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),(R Z4783 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1648,(R (R Z5785 u36 36) u56 56),Z1648,Z1648⟩,⟨(R Z2778 u38 38),Z7434,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z300,Z3835,Z300,Z300⟩,⟨(R u85 Z1189 85),Z4949,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6068 u6 6) u70 70),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u44 Z584 44),Z4188,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1385 91),Z5277,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2233 44),(R (R Z6725 u6 6) u70 70),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3180⟩,⟨⟨(R Z774 u111 111),(R Z4568 u36 36),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1531,Z5473,Z1531,Z1531⟩,⟨Z2537,(R (R (R Z6988 u6 6) u70 70) u116 116),Z2537,Z2537⟩,Z3316⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3661,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1036 u82 82),(R (R Z4819 u8 8) u48 48),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5836,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2804,Z7654,Z2804,Z2804⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨Z1229,Z5024,Z1229,Z1229⟩,⟨(R u101 Z1996 101),(R (R (R Z6088 u6 6) u70 70) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z643,Z4308,Z643,Z643⟩,⟨(R u27 Z1403 27),(R Z5363 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),(R (R Z6890 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3206⟩,⟨⟨Z808,(R Z4636 u56 56),Z808,Z808⟩,⟨Z1549,(R (R Z5544 u36 36) u48 48),Z1549,Z1549⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z7006 u6 6) u70 70),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3743,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1095,Z1095⟩,⟨Z1765,(R Z5870 u56 56),Z1765,Z1765⟩,⟨Z2841,(R Z7745 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z492 74),(R Z4008 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1245,Z5077,Z1245,Z1245⟩,⟨(R u121 Z2106 121),(R Z6317 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3074⟩,⟨⟨(R Z694 u10 10),Z4412,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1475 85),Z5387,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2366,(R (R Z6926 u6 6) u70 70),Z2366,Z2366⟩,(R Z3263 u111 111)⟩,⟨⟨Z824,Z4700,Z824,Z824⟩,⟨(R u91 Z1584 91),Z5661,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2645 u116 116),(R (R (R Z7029 u6 6) u70 70) u111 111),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3491⟩⟩,⟨⟨⟨Z177,Z3792,Z177,Z177⟩,⟨Z1168,(R Z4891 u8 8),Z1168,Z1168⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z6041 u6 6) u70 70),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R (R Z7808 u104 104) u111 111) u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z4104,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5149 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u74 Z2163 74),(R Z6588 u116 116),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z3138 121)⟩,⟨⟨Z729,(R Z4516 u36 36),Z729,Z729⟩,⟨Z1509,(R Z5424 u48 48),Z1509,Z1509⟩,⟨(R Z2406 u48 48),(R (R Z6945 u6 6) u70 70),(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3298⟩,⟨⟨(R u18 Z904 18),(R Z4755 u8 8),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1626,(R Z5748 u56 56),Z1626,Z1626⟩,⟨(R Z2722 u21 21),(R Z7140 u111 111),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z992 18),(R Z4787 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1652,(R Z5797 u48 48),Z1652,Z1652⟩,⟨Z2784,(R Z7453 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z326,Z3858,Z326,Z326⟩,⟨Z1199,Z4963,Z1199,Z1199⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R (R Z6072 u6 6) u70 70) u104 104),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u74 Z593 74),(R Z4240 u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1390 91),(R Z5292 u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R Z6729 u6 6) u70 70),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,Z3193⟩,⟨⟨Z778,(R Z4580 u36 36),Z778,Z778⟩,⟨Z1536,Z5483,Z1536,Z1536⟩,⟨Z2552,(R (R Z6992 u6 6) u70 70),Z2552,Z2552⟩,Z3331⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨(R Z1040 u116 116),(R (R Z4842 u8 8) u48 48),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5847 u48 48) u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2819,(R Z7665 u104 104),Z2819,Z2819⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z3886,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1233,(R Z5029 u48 48),Z1233,Z1233⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R Z6093 u6 6) u70 70),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z656,(R Z4332 u36 36),Z656,Z656⟩,⟨(R u91 Z1423 91),(R Z5369 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z6895 u6 6) u70 70),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3210⟩,⟨⟨Z812,(R (R Z4657 u48 48) u56 56),Z812,Z812⟩,⟨Z1553,(R Z5591 u48 48),Z1553,Z1553⟩,⟨Z2597,(R (R (R (R Z7011 u6 6) u70 70) u104 104) u111 111),Z2597,Z2597⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3749,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1113 18),(R (R Z4876 u8 8) u48 48),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z1799,(R (R Z5955 u6 6) u70 70),Z1799,Z1799⟩,⟨Z2854,(R Z7760 u111 111),Z2854,Z2854⟩⟩,⟨⟨(R u74 Z498 74),(R Z4028 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1249,Z5089,Z1249,Z1249⟩,⟨(R u44 Z2118 44),(R Z6464 u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u74 Z703 74),(R Z4444 u48 48),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1483,Z5394,Z1483,Z1483⟩,⟨Z2371,(R (R Z6930 u6 6) u70 70),Z2371,Z2371⟩,Z3271⟩,⟨⟨Z828,(R Z4712 u56 56),Z828,Z828⟩,⟨(R u91 Z1591 91),(R (R Z5713 u36 36) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2656,(R (R (R Z7033 u6 6) u70 70) u116 116),Z2656,Z2656⟩,Z3538⟩⟩,⟨⟨⟨Z184,Z3799,Z184,Z184⟩,⟨(R Z1174 u21 21),(R Z4902 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1885 37),(R (R Z6054 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2931 121),(R (R Z7814 u104 104) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4140,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u74 Z1345 74),(R (R Z5174 u48 48) u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2172 44),(R Z6618 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z742,(R Z4528 u48 48),Z742,Z742⟩,⟨Z1513,(R Z5436 u48 48),Z1513,Z1513⟩,⟨(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z6974 u6 6) u70 70) u104 104),(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,Z3303⟩,⟨⟨(R u18 Z908 18),(R (R Z4761 u8 8) u48 48),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1630,(R (R Z5768 u36 36) u48 48),Z1630,Z1630⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7151 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33647 ok33647)
