import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s27982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265096195010743402526) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 8191345237617185357836) (lf 26940786663433) (lf 26940786663433)) (lf 122609976631495) (lf 70927023808609)) (node (node (lf 112161730035853) (lf 9127780360) (lf 112161730035853) (lf 112161730035853)) (node (lf 1450159) (lf 114359544709146) (lf 1450159) (lf 1450159)) (lf 140202833862815) (lf 3227941)) (node (node (lf 981886983952629915) (lf 1153035865829670992) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825541145) (lf 129753378816036) (lf 3825541145) (lf 3825541145)) (lf 1099008066820260004) (lf 3309933)) (node (node (lf 53328528793629) (lf 9445795890026731372552) (lf 53328528793629) (lf 53328528793629)) (node (lf 1153027619828400288) (lf 140753327095916) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 16980582645) (lf 123159530176596))) (node (node (node (lf 73733) (lf 9298275998224501112872) (lf 73733) (lf 73733)) (node (lf 101716168319113) (lf 738668408241160206) (lf 101716168319113) (lf 101716168319113)) (lf 8120868889) (lf 141303956119745)) (node (node (lf 10403111059) (lf 9529876494) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681343016) (lf 8191345245313766752282) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 6510338081) (lf 3522871)) (node (node (lf 6241394717) (lf 6051171642093026263048) (lf 6241394717) (lf 6241394717)) (node (lf 35738222026805) (lf 122057602613296) (lf 35738222026805) (lf 35738222026805)) (lf 136904835916005) (lf 85772107743256)) (node (node (lf 106113677893785) (lf 7305604284502109274124) (lf 106113677893785) (lf 106113677893785)) (node (lf 15570960582) (lf 8560289163674697580624) (lf 15570960582) (lf 15570960582)) (lf 141303956283625) (lf 5829873772398985314328))) (node (node (node (lf 4764852231) (lf 9150539925943575281722) (lf 4764852231) (lf 4764852231)) (node (lf 12483674284) (lf 122055320911886) (lf 12483674284) (lf 12483674284)) (lf 14967070875) (lf 3178765)) (node (node (lf 10671562903) (lf 2023484) (lf 10671562903) (lf 10671562903)) (node (lf 417811) (lf 114359947362336) (lf 417811) (lf 417811)) (lf 123710025212065) (lf 3342663)) (node (node (lf 120956816408716) (lf 90169080578056) (lf 120956816408716) (lf 120956816408716)) (node (lf 4228243487) (lf 14764703804) (lf 4228243487) (lf 4228243487)) (lf 13429788191944845590572) (lf 1277980)) (node (node (lf 1351717) (lf 8191093036038052151308) (lf 1351717) (lf 1351717)) (lf 15906480269) (lf 16846119099) (lf 8265096191712208519192))) (node (node (node (lf 1188972293469052932) (lf 138552693194836) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15906250925) (lf 9445777878926756741134) (lf 15906250925) (lf 15906250925)) (lf 139103322218701) (lf 3326229)) (node (node (lf 87971199107208) (lf 990900781685899334) (lf 87971199107208) (lf 87971199107208)) (node (lf 1515687) (lf 8191345248612301635616) (lf 1515687) (lf 1515687)) (lf 15369789603) (lf 3293533)) (node (node (lf 122606352326799) (lf 129751499767816) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221944865) (lf 129755660517446) (lf 35738221944865) (lf 35738221944865)) (lf 17047535790) (lf 125355869110316)) (node (node (lf 8412526040113757855906) (lf 120955675049996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15034097868) (lf 1153060609606910172) (lf 7084360458003596869660)))) (node (node (node (node (lf 286727) (lf 7896161319033439420456) (lf 286727) (lf 286727)) (node (lf 57727112224777) (lf 8707908114877520871436) (lf 57727112224777) (lf 57727112224777)) (lf 1108007568553951382) (lf 70926889394241)) (node (node (lf 1215997190170861574) (lf 806232303625043980) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12819243183) (lf 129752707727386) (lf 12819243183) (lf 12819243183)) (lf 1144037465621479638) (lf 3375401)) (node (node (lf 2214830107) (lf 6051162634893771505672) (lf 2214830107) (lf 2214830107)) (node (lf 16711622837) (lf 8191246171619522560036) (lf 16711622837) (lf 16711622837)) (lf 15638257891) (lf 3539315)) (node (node (lf 35736342732825) (lf 639588116927201292) (lf 35736342732825) (lf 35736342732825)) (node (lf 1468229558850871302) (lf 8707800060372300988486) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16980549861) (lf 123159664394326))) (node (node (node (lf 303109) (lf 105564659515436) (lf 303109) (lf 303109)) (node (lf 128105521225897) (lf 8191093037137563779086) (lf 128105521225897) (lf 128105521225897)) (lf 1549304248956272664) (lf 1157564758855778496)) (node (node (lf 5704491033) (lf 12013748250) (lf 5704491033) (lf 5704491033)) (node (lf 97318524526761) (lf 90170691190816) (lf 97318524526761) (lf 97318524526761)) (lf 6510321745) (lf 3195197)) (node (node (lf 4093878285) (lf 7674485120582419595272) (lf 4093878285) (lf 4093878285)) (node (lf 35738221977629) (lf 7674737344151785357360) (lf 35738221977629) (lf 35738221977629)) (lf 16712016101) (lf 105563317338136)) (node (node (lf 864779649745649816) (lf 8559982881516640485388) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15570960520) (lf 9445795929609149972560) (lf 15570960520) (lf 15570960520)) (lf 9445854497302812360888) (lf 8264843990133075312664))) (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350181) (lf 7674737325460087685134) (lf 33538393350181) (lf 33538393350181)) (lf 1810525) (lf 3293453)) (node (node (lf 14429642899) (lf 13960110160) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 129753110380576) (lf 1466515) (lf 1466515)) (lf 141302345474257) (lf 3211601)) (node (node (lf 52229017165851) (lf 96766150443016) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114341567) (lf 17180917820) (lf 17114341567) (lf 17114341567)) (lf 130307497500845) (lf 123155906297886)) (node (node (lf 88255274414894044227608610) (lf 7305703363693911605260) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 5436465167) (lf 70926889492541) (lf 9150548914451132366872))) (node (node (node (lf 10268778629) (lf 136354475212896) (lf 10268778629) (lf 10268778629)) (node (lf 97318390243469) (lf 7674566195271317061658) (lf 97318390243469) (lf 97318390243469)) (lf 8265136760400524181660) (lf 3277083)) (node (node (lf 101165808427144) (lf 1112518863621029958) (lf 101165808427144) (lf 101165808427144)) (node (lf 1466535) (lf 7305703376888051138596) (lf 1466535) (lf 1466535)) (lf 59930162520101) (lf 3277151)) (node (node (lf 122606218076303) (lf 8191246156226359771144) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862469153) (lf 127557308317776) (lf 70922862469153) (lf 70922862469153)) (lf 2007267) (lf 105565196386356)) (node (node (lf 8412526040113757855876) (lf 140746884644876) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14698569875) (lf 14093889002893577470014) (lf 7896161312436369653788)))) (node (node (node (node (lf 1204357) (lf 9150548923247225389096) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 693632411967373326) (lf 97318121824421) (lf 97318121824421)) (lf 6510272597) (lf 14167680481138641207360)) (node (node (lf 9961593105864873598982) (lf 936825696293617676) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564847) (lf 8191246166121964421146) (lf 1564847) (lf 1564847)) (lf 1144036915530088606) (lf 3244337)) (node (node (lf 1946378253) (lf 7305541231908302716936) (lf 1946378253) (lf 1946378253)) (node (lf 12416524441) (lf 8191291207615796346916) (lf 12416524441) (lf 12416524441)) (lf 15504007367) (lf 3219847)) (node (node (lf 87046201075363972919820312) (lf 8117206980551277395980) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 14430036103) (lf 9445723866517553774662) (lf 14430036103) (lf 14430036103)) (lf 16443547829) (lf 138553498501216))) (node (node (node (lf 90169349832837) (lf 8412553066105004310580) (lf 90169349832837) (lf 90169349832837)) (node (lf 8560081976655523119240) (lf 8191147080333092323342) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6241869851) (lf 3318163)) (node (node (lf 10182981046451145162756) (lf 806234503990509600) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 864788446912544936) (lf 96767761055776) (lf 864788446912544936) (lf 864788446912544936)) (lf 53332555735073) (lf 3350935)) (node (node (lf 88521223397517) (lf 84671522357256) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714830349899919622172) (lf 8117504237917893689392) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 7315742819) (lf 138548666662936)) (node (node (lf 1008911880453079192) (lf 7674566187574735667212) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 181426532859982) (lf 9445777921807710224476) (lf 181426532859982) (lf 181426532859982)) (lf 8389615723) (lf 8264852997332330070040))) (node (node (node (lf 13355901063) (lf 8412724220483030745172) (lf 13355901063) (lf 13355901063)) (node (lf 59927477755949) (lf 9445624756539425865742) (lf 59927477755949) (lf 59927477755949)) (lf 12839492372788973043740) (lf 3244303)) (node (node (lf 7895918115861830975622) (lf 14764925020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702591025317) (lf 8191246169420499304480) (lf 134702591025317) (lf 134702591025317)) (lf 1153045214564942032) (lf 3342673)) (node (node (lf 86441664369572614550798358) (lf 9127297032) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 1044943972181000252) (lf 12819226783) (lf 12819226783)) (lf 130307430383788) (lf 105564391079976)) (node (node (lf 95119098552483) (lf 9395732492) (lf 95119098552483) (lf 95119098552483)) (lf 1712209) (lf 141304224768237) (lf 7084261378811794538524))) (node (node (node (lf 1155085) (lf 138555109113976) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 8191093043734633545754) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1826911) (lf 3178785)) (node (node (lf 10404369013426366930962) (lf 990906275217506384) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 2023615) (lf 11006345252) (lf 2023615) (lf 2023615)) (lf 130307497681061) (lf 3506535)) (node (node (lf 8191075032088930599054) (lf 8191291192222633558024) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197744801) (lf 127558113624156) (lf 141300197744801) (lf 141300197744801)) (lf 2023635) (lf 116561118134336)) (node (node (lf 15503532199) (lf 8560181039900245147660) (lf 15503532199) (lf 15503532199)) (lf 7852499029) (lf 17114816735) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 87970459942926) (lf 128104984289447) (lf 128104984289447)) (lf 6510272537) (lf 141304358969537)) (node (node (lf 95668115988614) (lf 1062947927746248716) (lf 95668115988614) (lf 95668115988614)) (node (lf 1450033) (lf 8191291202118238208026) (lf 1450033) (lf 1450033)) (lf 70925010329693) (lf 3375413)) (node (node (lf 51129237069837) (lf 8559919828922833928200) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104751533025091634) (lf 1062946276330930224) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 66527500738601) (lf 3539327)) (node (node (lf 88521357631641) (lf 6051225687487578062860) (lf 88521357631641) (lf 88521357631641)) (node (lf 15638077639) (lf 8191345275000580702288) (lf 15638077639) (lf 15638077639)) (lf 2089207) (lf 2064508))) (node (node (node (lf 2617319431) (lf 9150539922645040398388) (lf 2617319431) (lf 2617319431)) (node (lf 11745468579) (lf 1044913185855340558) (lf 11745468579) (lf 11745468579)) (lf 16846135515) (lf 3227913)) (node (node (lf 2080579607) (lf 12013928496) (lf 2080579607) (lf 2080579607)) (node (lf 105564995944616) (lf 10737909792) (lf 105564995944616) (lf 105564995944616)) (lf 8657838113) (lf 3211591)) (node (node (lf 87971467575436) (lf 7305631303900850290696) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362592287) (lf 8560280138883256778800) (lf 4362592287) (lf 4362592287)) (lf 68726792478765) (lf 105563585773596)) (node (node (lf 1351843) (lf 90169349013516) (lf 1351843) (lf 1351843)) (lf 15906513101) (lf 16980599003) (lf 7822257240352062128152))) (node (node (node (lf 9740061028098481635332) (lf 9371954912317672259668) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403915789) (lf 8707800029585975410702) (lf 59926403915789) (lf 59926403915789)) (lf 123709890977949) (lf 3195157)) (node (node (lf 204809) (lf 15839158380) (lf 204809) (lf 204809)) (node (lf 134152566751396) (lf 8117504229121800667168) (lf 134152566751396) (lf 134152566751396)) (lf 1153045214430625952) (lf 3178845)) (node (node (lf 122606352326811) (lf 114358336749576) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738356260913) (lf 114362497499206) (lf 35738356260913) (lf 35738356260913)) (lf 17047535790) (lf 98967589650476)) (node (node (lf 125905692598437) (lf 1044912086343712780) (lf 125905692598437) (lf 125905692598437)) (lf 184724396580942) (lf 141304224653533) (lf 86871887822876))) (node (node (node (lf 1206988891270258692) (lf 806234502379896840) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1360121175480778766) (lf 10335256602) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 105785658228184424664121374) (lf 3293473)) (node (node (lf 120409073885339) (lf 1062963873282097232) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361316282518) (lf 114360215797796) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 134706081079461) (lf 3178861)) (node (node (lf 8191210140077751713934) (lf 8560280116893024223240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197630113) (lf 129757271130206) (lf 141300197630113) (lf 141300197630113)) (lf 1859763) (lf 1572928)) (node (node (lf 15503515783) (lf 8191291194421656813580) (lf 15503515783) (lf 15503515783)) (lf 16376307922) (lf 2105473) (lf 136349911810076))))) (node (node (node (node (node (lf 155653) (lf 9298113863140357341214) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 8560280119092047478796) (lf 26940786647049) (lf 26940786647049)) (lf 118211661586583) (lf 70927023808577)) (node (node (lf 918828892453707908) (lf 16577003528) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318524477583) (lf 120956614574106) (lf 97318524477583) (lf 97318524477583)) (lf 140202699612375) (lf 3260709)) (node (node (lf 981886983818403986) (lf 1153035862407045200) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526453) (lf 140748495257636) (lf 12953526453) (lf 12953526453)) (lf 1099008067021611172) (lf 3342701)) (node (node (lf 35736342749209) (lf 5682236762817187397644) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 8117504250012521594950) (lf 1630279) (lf 1630279)) (lf 16712114405) (lf 125358553464916))) (node (node (node (lf 2483101701) (lf 9372080988917983051816) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 90169483231246) (lf 128105521160357) (lf 128105521160357)) (lf 8120967193) (lf 1157564759124410592)) (node (node (lf 14161240211) (lf 12013649934) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227842879528) (lf 8560280126788628873242) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 70925010329681) (lf 3359035)) (node (node (lf 33537319477261) (lf 639585917903945736) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026781) (lf 127555160834096) (lf 35738222026781) (lf 35738222026781)) (lf 15638257893) (lf 86871619387416)) (node (node (lf 123705863938201) (lf 7674539165976971395084) (lf 123705863938201) (lf 123705863938201)) (node (lf 13960265864) (lf 8707863116264642429008) (lf 13960265864) (lf 13960265864)) (lf 141303956283577) (lf 6641530511643681980440))) (node (node (node (lf 9597689991) (lf 9298113881832055013440) (lf 9597689991) (lf 9597689991)) (node (lf 12483657890) (lf 127552879132686) (lf 12483657890) (lf 12483657890)) (lf 14698569883) (lf 3195149)) (node (node (lf 10268893319) (lf 13289021510) (lf 10268893319) (lf 10268893319)) (node (lf 1482931) (lf 120957017227296) (lf 1482931) (lf 1482931)) (lf 141302345490641) (lf 3162443)) (node (node (lf 120957017759884) (lf 7674584199774221926408) (lf 120957017759884) (lf 120957017759884)) (node (lf 12953575611) (lf 14898937916) (lf 12953575611) (lf 12953575611)) (lf 1639378441399468076) (lf 136349911810076)) (node (node (lf 55528357437477) (lf 8707601870102859120652) (lf 55528357437477) (lf 55528357437477)) (lf 1062970472298815628) (lf 1144052860663316666) (lf 9150539907251877609496))) (node (node (node (lf 92919001325703) (lf 9298276022413756923988) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611185293) (lf 720660606801412122) (lf 11611185293) (lf 11611185293)) (lf 139103322218653) (lf 3162395)) (node (node (lf 101165808427158) (lf 1112510067527876678) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515671) (lf 9445732852826087604256) (lf 1515671) (lf 1515671)) (lf 15504007331) (lf 3342685)) (node (node (lf 122608365609119) (lf 140746616209416) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862567473) (lf 140750776959046) (lf 70922862567473) (lf 70922862567473)) (lf 111830139851395718072385586) (lf 1409068)) (node (node (lf 8412490009117514285188) (lf 122055186694156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14430150867) (lf 1139548161054703836) (lf 7822284264148849655836)))) (node (node (node (node (lf 286739) (lf 8265096200508301541416) (lf 286739) (lf 286739)) (node (lf 57727649128457) (lf 9445777877827245113356) (lf 57727649128457) (lf 57727649128457)) (lf 1108003719927611542) (lf 14167680482238421467232)) (node (node (lf 1216014782356905990) (lf 12013633548) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11879702671) (lf 140747824168986) (lf 11879702671) (lf 11879702671)) (lf 1008928926708973726) (lf 3440943)) (node (node (lf 18143888236557) (lf 6493884492663606050824) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526441) (lf 8707755005684329529380) (lf 12953526441) (lf 12953526441)) (lf 128108608643271) (lf 3252619)) (node (node (lf 53330676293657) (lf 78074720927756) (lf 53330676293657) (lf 53330676293657)) (node (lf 1468229559387742214) (lf 9445669823322025230406) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16980549845) (lf 125359358771296))) (node (node (node (lf 9463472261) (lf 116559775957036) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289417) (lf 792711603769704462) (lf 128104984289417) (lf 128104984289417)) (lf 1549304248956256280) (lf 1157563659344150720)) (node (node (lf 5704687641) (lf 891811142845382682) (lf 5704687641) (lf 5704687641)) (node (lf 106114751783085) (lf 7305649331493499338784) (lf 106114751783085) (lf 106114751783085)) (lf 8657838173) (lf 3277117)) (node (node (lf 6241361933) (lf 8190993954647226564616) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311925) (lf 8117459201921619902512) (lf 68723839311925) (lf 68723839311925)) (lf 136904835899561) (lf 116558433779736)) (node (node (lf 1008894837821505688) (lf 720652910220017676) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 745551) (lf 8560289170271767347292) (lf 745551) (lf 745551)) (lf 1153058410315284664) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 138551351017536) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 8117459183229922230286) (lf 26941055082509) (lf 26941055082509)) (lf 12839492374438441861204) (lf 3326221)) (node (node (lf 10671546503) (lf 13959618640) (lf 10671546503) (lf 10671546503)) (node (lf 1482805) (lf 140748226822176) (lf 1482805) (lf 1482805)) (lf 123709890896033) (lf 3244369)) (node (node (lf 18144022421519) (lf 7674638242969750470664) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325103) (lf 936857579513495612) (lf 12819325103) (lf 12819325103)) (lf 139104127393965) (lf 1294366)) (node (node (lf 88255274378863047984037892) (lf 7674638245168773726220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6375989319) (lf 70926889361469) (lf 123155503644696))) (node (node (node (lf 11342520453) (lf 138553498501216) (lf 11342520453) (lf 11342520453)) (node (lf 130304007577765) (lf 8117288053041151606810) (lf 130304007577765) (lf 130304007577765)) (lf 9298167940976811344028) (lf 3326235)) (node (node (lf 1269787) (lf 1153030368271532102) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 8117360116132747804708) (lf 1466519) (lf 1466519)) (lf 59930430971941) (lf 3318163)) (node (node (lf 122606218043535) (lf 8707754990291166740488) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788228421268288241696) (lf 129756331606096) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2007251) (lf 1474612)) (node (node (lf 3154452519) (lf 7674737324360576057356) (lf 3154452519) (lf 3154452519)) (lf 1744981) (lf 17249067259) (lf 8265096193911231774748)))) (node (node (node (node (lf 1335429) (lf 123156577386536) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 84671925010446) (lf 92919941079177) (lf 92919941079177)) (lf 8120885333) (lf 141304359002361)) (node (node (lf 10604372102) (lf 1112503466565697548) (lf 10604372102) (lf 10604372102)) (node (lf 1433743) (lf 8707755000186771390490) (lf 1433743) (lf 1433743)) (lf 1843297) (lf 3260721)) (node (node (lf 4093878299) (lf 7674476113383164837896) (lf 4093878299) (lf 4093878299)) (node (lf 16711622825) (lf 8707800041680603316260) (lf 16711622825) (lf 16711622825)) (lf 15503777959) (lf 3375485)) (node (node (lf 10625756967207516225564) (lf 8190993956846249820172) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15503777927) (lf 8707863110767084290118) (lf 15503777927) (lf 15503777927)) (lf 1040503) (lf 139653010145376))) (node (node (node (lf 1105927) (lf 7822284277342989189172) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 8707655914397899292686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6376087579) (lf 3383707)) (node (node (lf 10182981059645553180690) (lf 12013797408) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 97318457409704) (lf 7674638256163890004000) (lf 97318457409704) (lf 97318457409704)) (lf 70925010313249) (lf 3375425)) (node (node (lf 121506840682651) (lf 7305604282303086018568) (lf 121506840682651) (lf 121506840682651)) (node (lf 95509714816837451367415836) (lf 8191291214212866113584) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8255283307) (lf 139648178307096)) (node (node (lf 1008911880453062808) (lf 8117288045344570212364) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1794253) (lf 8389615675) (lf 9297870665461944008728))) (node (node (node (lf 13356032135) (lf 123159530176596) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 8117504219226196017166) (lf 59926672416781) (lf 59926672416781)) (lf 12839492374438441811996) (lf 3260687)) (node (node (lf 1253401) (lf 16577691740) (lf 1253401) (lf 1253401)) (node (lf 101167217918116) (lf 8560181050895361425440) (lf 101167217918116) (lf 101167217918116)) (lf 1013431976714698912) (lf 3211609)) (node (node (lf 86441664369572614550765582) (lf 990866690986704904) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 1062958370958917692) (lf 17114325167) (lf 17114325167)) (lf 138554371571884) (lf 123156577386536)) (node (node (lf 125905424130211) (lf 891789696731414540) (lf 125905424130211) (lf 125905424130211)) (lf 184724396580942) (lf 141304224768221) (lf 7822131141761518780444))) (node (node (node (lf 147336437276676) (lf 139654620758136) (lf 147336437276676) (lf 147336437276676)) (node (lf 1433647) (lf 96767358402586) (lf 1433647) (lf 1433647)) (lf 69825364353055) (lf 3211553)) (node (node (lf 102815008792731) (lf 999913478498795600) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 891802890870947876) (lf 1368215) (lf 1368215)) (lf 134706081112293) (lf 3539303)) (node (node (lf 8191210140627843104918) (lf 8560226073697495678984) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288670369) (lf 129757136912476) (lf 106115288670369) (lf 106115288670369)) (lf 2056419) (lf 117660629778496)) (node (node (lf 11745419427) (lf 8707754992490189996044) (lf 11745419427) (lf 11745419427)) (lf 761941) (lf 17114816703) (lf 123155772080156)))) (node (node (node (node (lf 89070240841860) (lf 9298185926231953539112) (lf 89070240841860) (lf 89070240841860)) (node (lf 101716705222821) (lf 7305631307199385174030) (lf 101716705222821) (lf 101716705222821)) (lf 8120885273) (lf 141304224751841)) (node (node (lf 1204243) (lf 1112518859728715788) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 8560226083593100328986) (lf 26941189365801) (lf 26941189365801)) (lf 53332690051105) (lf 3359031)) (node (node (lf 51131384569883) (lf 9445363544462503018504) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819325083) (lf 108863462883376) (lf 12819325083) (lf 12819325083)) (lf 1621361843598311524) (lf 3211649)) (node (node (lf 106113677910173) (lf 6493947545257412608012) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027382921) (lf 8560280156475442823248) (lf 14027382921) (lf 14027382921)) (lf 2023655) (lf 2080894))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (node (lf 12550791341) (lf 108861181181966) (lf 12550791341) (lf 12550791341)) (lf 14832853147) (lf 3260681)) (node (node (lf 2080563219) (lf 16577331248) (lf 2080563219) (lf 2080563219)) (node (lf 434227) (lf 891800691847692320) (lf 434227) (lf 434227)) (lf 70925010214945) (lf 3227975)) (node (node (lf 990879889489084556) (lf 8191075019440519381000) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341807) (lf 8707854091473201627184) (lf 4228341807) (lf 4228341807)) (lf 1639378441399517284) (lf 116558702215196)) (node (node (lf 15235063971) (lf 7305649320498383061004) (lf 15235063971) (lf 15235063971)) (lf 14027432077) (lf 16980598971) (lf 7822284261949826400280))) (node (node (node (lf 1188963496369373188) (lf 125358553464916) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59927477723149) (lf 9445669792535699652622) (lf 59927477723149) (lf 59927477723149)) (lf 139103053766869) (lf 3227925)) (node (node (lf 2214797321) (lf 16577822828) (lf 2214797321) (lf 2214797321)) (node (lf 93696104730989123072213014) (lf 8191291205416773091360) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6913040483) (lf 3195229)) (node (node (lf 88521357582479) (lf 120955406614536) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356162593) (lf 120959567364166) (lf 35738356162593) (lf 35738356162593)) (lf 1884334) (lf 105564659515436)) (node (node (lf 125905424130181) (lf 1062926485121630220) (lf 125905424130181) (lf 125905424130181)) (lf 184724396580942) (lf 139104664527069) (lf 9150296715071022415900))) (node (node (node (lf 94568470126724) (lf 98415417982984) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879702695) (lf 891797393312808986) (lf 11879702695) (lf 11879702695)) (lf 105785658228184424395685918) (lf 3326241)) (node (node (lf 102815008776339) (lf 1062963869255565392) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543157) (lf 120957285662756) (lf 4362543157) (lf 4362543157)) (lf 1099008067021611234) (lf 3195245)) (node (node (lf 1318945) (lf 8560289124092278980616) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 140752387571806) (lf 869299194036617376) (lf 869299194036617376)) (lf 9224480056518695862450) (lf 136352327729216)) (node (node (lf 8486285992611741450374) (lf 8560226075896518934540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16376365269) (lf 70927023841401) (lf 8264916051025648255006))))) (node (node (node (node (node (lf 286725) (lf 125354929586206) (lf 286725) (lf 286725)) (node (lf 57727649128485) (lf 9445723834631716569100) (lf 57727649128485) (lf 57727649128485)) (lf 122609976533143) (lf 70927023611969)) (node (node (lf 1171471) (lf 806222408020246540) (lf 1171471) (lf 1171471)) (node (lf 11879702695) (lf 122056126218266) (lf 11879702695) (lf 11879702695)) (lf 140202699612319) (lf 3309861)) (node (node (lf 981886983952621714) (lf 5239505895649074839560) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622761) (lf 7674737337554715590692) (lf 12416622761) (lf 12416622761)) (lf 1892455) (lf 3285391)) (node (node (lf 53328528793625) (lf 6051171644292049518604) (lf 53328528793625) (lf 53328528793625)) (node (lf 1468229559387799623) (lf 8191291226307494019142) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16712114389) (lf 1736788))) (node (node (node (lf 106501) (lf 8412526040109193527340) (lf 106501) (lf 106501)) (node (lf 128104447385737) (lf 7305649321597894688782) (lf 128104447385737) (lf 128104447385737)) (lf 1549304248956272724) (lf 9482770506747171569856)) (node (node (lf 945853788618670227) (lf 9530433550) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1369129474381430828) (lf 8560289133987883630618) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 53332689952801) (lf 3522875)) (node (node (lf 51129505521677) (lf 78074452492296) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311931) (lf 129754184122416) (lf 68723839311931) (lf 68723839311931)) (lf 16712016103) (lf 94568200896536)) (node (node (lf 123708011454621) (lf 8117261023746805940236) (lf 123708011454621) (lf 123708011454621)) (node (lf 127557309087880) (lf 9445732879214366670928) (lf 127557309087880) (lf 127557309087880)) (lf 141303956185273) (lf 7084252369413516525592))) (node (node (node (lf 10134560903) (lf 8265105220901695832128) (lf 10134560903) (lf 10134560903)) (node (lf 12483674274) (lf 129751902421006) (lf 12483674274) (lf 12483674274)) (lf 16846119067) (lf 3244301)) (node (node (lf 14429659287) (lf 16577511494) (lf 14429659287) (lf 14429659287)) (node (lf 1532083) (lf 122056528871456) (lf 1532083) (lf 1532083)) (lf 123710025113761) (lf 3195211)) (node (node (lf 1302559) (lf 8117306057544056471560) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 15570108476) (lf 12953575599) (lf 12953575599)) (lf 139104127590605) (lf 94568603549726)) (node (node (lf 55528894308389) (lf 792710504258076684) (lf 55528894308389) (lf 55528894308389)) (lf 5436465223) (lf 2072701) (lf 8265105198911463276568))) (node (node (node (lf 10268778631) (lf 9150593984532266614870) (lf 10268778631) (lf 10268778631)) (node (lf 15906218149) (lf 87971265249306) (lf 15906218149) (lf 15906218149)) (lf 139103053717709) (lf 3195163)) (node (node (lf 101165338640520) (lf 999907980940656710) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023609) (lf 792723698397610020) (lf 2023609) (lf 2023609)) (lf 126459139874978) (lf 3162463)) (node (node (lf 87421577519247) (lf 7674737322161552801800) (lf 87421577519247) (lf 87421577519247)) (node (lf 70922862567457) (lf 120960238452816) (lf 70922862567457) (lf 70922862567457)) (lf 2023669) (lf 138550008840236)) (node (node (lf 8412526037914533249156) (lf 127552744914956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14698602707) (lf 1153060609204256988) (lf 8265006121918684200988)))) (node (node (node (node (lf 1161947396767268868) (lf 9150539916047970631720) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 89464347826477860678582308) (lf 6051225688587089690638) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1108007568553853078) (lf 14167680482238421270592)) (node (node (lf 1216014783430647814) (lf 16577036300) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11745419407) (lf 7674737332057157451802) (lf 11745419407) (lf 11745419407)) (lf 1144037465621479582) (lf 3178801)) (node (node (lf 33537319477275) (lf 630578718649188360) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526425) (lf 9445624768634053771300) (lf 12953526425) (lf 12953526425)) (lf 15638257863) (lf 3449251)) (node (node (lf 10625612834976808796184) (lf 7305550241306580729868) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12027736550504854511622) (lf 8191345269503022563398) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16980549813) (lf 1835104))) (node (node (node (lf 11074084997) (lf 123156845821996) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 96766553096206) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1794139) (lf 3162371)) (node (node (lf 5704687645) (lf 1112497969947000858) (lf 5704687645) (lf 5704687645)) (node (lf 106114751783081) (lf 7674584212968361459744) (lf 106114751783081) (lf 106114751783081)) (lf 6510321697) (lf 3309885)) (node (node (lf 6241624093) (lf 8707502788712033533960) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311901) (lf 8191246178216592326704) (lf 68723839311901) (lf 68723839311901)) (lf 16712016041) (lf 117657945423896)) (node (node (lf 8265006124671624773784) (lf 87970325725196) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 876623) (lf 9445732885811436437596) (lf 876623) (lf 876623)) (lf 1121531563521933496) (lf 6641539518842936737816))) (node (node (node (lf 11208351879) (lf 8265105231896812109908) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 8191246159524894654478) (lf 59926672416805) (lf 59926672416805)) (lf 12839366271999406669852) (lf 3162383)) (node (node (lf 14429708439) (lf 16577593424) (lf 14429708439) (lf 14429708439)) (node (lf 4094074917) (lf 7674737335355692335136) (lf 4094074917) (lf 4094074917)) (lf 141302345474209) (lf 3260753)) (node (node (lf 52229017165839) (lf 8117360100739585015816) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325087) (lf 990900775847247932) (lf 12819325087) (lf 12819325087)) (lf 138554371768524) (lf 98967321215016)) (node (node (lf 88255274414894044026257412) (lf 8117360102938608271372) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5302181903) (lf 68726792364093) (lf 9150593950447406153752))) (node (node (node (lf 11342651529) (lf 136354743648356) (lf 11342651529) (lf 11342651529)) (node (lf 130304007577741) (lf 90170288537626) (lf 130304007577741) (lf 130304007577741)) (lf 9298167940976811278492) (lf 3440927)) (node (node (lf 10404368998033204142098) (lf 990906273405468723) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564839) (lf 8191147092427720228900) (lf 1564839) (lf 1564839)) (lf 130307766132963) (lf 3342687)) (node (node (lf 122608365592719) (lf 9445624753240890982408) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115691323553) (lf 140751448047696) (lf 106115691323553) (lf 106115691323553)) (lf 2007219) (lf 105565599039546)) (node (node (lf 6912598055) (lf 8117459182130410602508) (lf 6912598055) (lf 6912598055)) (lf 6241820755) (lf 17249067231) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 9150593959243499175976) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 7305604285601620901902) (lf 128104447402149) (lf 128104447402149)) (lf 5839167513) (lf 141304359002337)) (node (node (lf 11678113926) (lf 999897532962947084) (lf 11678113926) (lf 11678113926)) (node (lf 11745419407) (lf 9445624763136495632410) (lf 11745419407) (lf 11745419407)) (lf 6510338141) (lf 3309873)) (node (node (lf 6241361947) (lf 8117197971152999383048) (lf 6241361947) (lf 6241361947)) (node (lf 16711622809) (lf 9445669804630327558180) (lf 16711622809) (lf 16711622809)) (lf 9076843046387410583718) (lf 3416479)) (node (node (lf 10625756967207516225560) (lf 8559928838321111941132) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 127008023044231) (lf 9445732873716808532038) (lf 127008023044231) (lf 127008023044231)) (lf 974951) (lf 1867876))) (node (node (node (lf 1006706695) (lf 8412580087702768582708) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034123400) (lf 9529950222) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14967087323) (lf 3178761)) (node (node (lf 10182981059645553131524) (lf 16577200160) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 105564995961004) (lf 8117360113933724549152) (lf 105564995961004) (lf 105564995961004)) (lf 8657838161) (lf 3547567)) (node (node (lf 121506572230797) (lf 8191047997842755108872) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899516968988) (lf 8707800048277673082928) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1941613) (lf 94568469331996)) (node (node (lf 1335331) (lf 6493992581253686394892) (lf 1335331) (lf 1335331)) (lf 1786060) (lf 8523833403) (lf 6346436649659320827928))) (node (node (node (lf 7305658333200028598407) (lf 9150593983432754987092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124849165) (lf 8191291195521168441358) (lf 33538124849165) (lf 33538124849165)) (lf 123709890978005) (lf 3293455)) (node (node (lf 2214797321) (lf 14899634270) (lf 2214797321) (lf 2214797321)) (node (lf 134152768102578) (lf 8707755003485306273824) (lf 134152768102578) (lf 134152768102578)) (lf 1153045214564941984) (lf 3227993)) (node (node (lf 88521357615255) (lf 1044909887320457224) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325151) (lf 1153030364848504892) (lf 17114325151) (lf 17114325151)) (lf 17114652847) (lf 125355600674856)) (node (node (lf 125905692565667) (lf 990868890009960460) (lf 125905692565667) (lf 125905692565667)) (lf 184724396580942) (lf 141304224719085) (lf 7895918118056491204636))) (node (node (node (lf 147337511018500) (lf 1112466082901360648) (lf 147337511018500) (lf 147337511018500)) (node (lf 26941189316623) (lf 7305703371390492999706) (lf 26941189316623) (lf 26941189316623)) (lf 105785658228184424664186958) (lf 3244321)) (node (node (lf 102814874558611) (lf 1112511167710609488) (lf 102814874558611) (lf 102814874558611)) (node (lf 2023591) (lf 1062939679261163556) (lf 2023591) (lf 2023591)) (lf 130307766132901) (lf 3211625)) (node (node (lf 8191210140627843104910) (lf 8707800026287440527368) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197695665) (lf 140752253354076) (lf 141300197695665) (lf 141300197695665)) (lf 2056403) (lf 123158187999296)) (node (node (lf 15503515811) (lf 9445624755439914237964) (lf 15503515811) (lf 15503515811)) (lf 134155184283858) (lf 17114587327) (lf 9298167905236374257692)))) (node (node (node (node (lf 1089541) (lf 136350717116456) (lf 1089541) (lf 1089541)) (node (lf 97318121808009) (lf 7674566188674247294990) (lf 97318121808009) (lf 97318121808009)) (lf 8120967253) (lf 141304224751809)) (node (node (lf 221203) (lf 806232303759261710) (lf 221203) (lf 221203)) (node (lf 35737416622125) (lf 8707800036183045177370) (lf 35737416622125) (lf 35737416622125)) (lf 6510338129) (lf 3408183)) (node (node (lf 2214830093) (lf 5682236760618164142088) (lf 2214830093) (lf 2214830093)) (node (lf 16845856923) (lf 114361021104176) (lf 16845856923) (lf 16845856923)) (lf 1621353597059760168) (lf 3277185)) (node (node (lf 123705863954589) (lf 693631312455745548) (lf 123705863954589) (lf 123705863954589)) (node (lf 15637995657) (lf 8707854109065387671632) (lf 15637995657) (lf 15637995657)) (lf 2023639) (lf 139654620758136))) (node (node (node (lf 1543626759) (lf 9298185932829023305780) (lf 1543626759) (lf 1543626759)) (node (lf 12550774947) (lf 114358739402766) (lf 12550774947) (lf 12550774947)) (lf 14967070931) (lf 3293449)) (node (node (lf 5838725143) (lf 1466428) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 990879885126238240) (lf 483379) (lf 483379)) (lf 123710025212113) (lf 3260743)) (node (node (lf 120957017759898) (lf 8707583853505326350344) (lf 120957017759898) (lf 120957017759898)) (node (lf 4228341791) (lf 13288128572) (lf 4228341791) (lf 4228341791)) (lf 1639370194860933164) (lf 117658213859356)) (node (node (lf 1368227) (lf 7674584201973245181964) (lf 1368227) (lf 1368227)) (lf 15906611405) (lf 17114816731) (lf 8265006119719660945432))) (node (node (node (lf 1188972292462395396) (lf 9298185950421209350228) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11879686309) (lf 9445732842930482954254) (lf 11879686309) (lf 11879686309)) (lf 121510733455517) (lf 3277077)) (node (node (lf 88520954929289) (lf 936857586157355078) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515699) (lf 8707800039481580060704) (lf 1515699) (lf 1515699)) (lf 7181492323) (lf 3244381)) (node (node (lf 122606352326807) (lf 122054918258696) (lf 122606352326807) (lf 122606352326807)) (node (lf 70922862583857) (lf 122059079008326) (lf 70922862583857) (lf 70922862583857)) (lf 2080942) (lf 116559775957036)) (node (node (lf 125905692565637) (lf 108861046964236) (lf 125905692565637) (lf 125905692565637)) (lf 22549364817) (lf 1153060609606975724) (lf 92369446043676))) (node (node (node (lf 112160656171140) (lf 9127223304) (lf 112160656171140) (lf 112160656171140)) (node (lf 12819243183) (lf 990876586591354906) (lf 12819243183) (lf 12819243183)) (lf 123710025195735) (lf 3178789)) (node (node (lf 120409073901723) (lf 1112518864292118608) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639465) (lf 122056797306916) (lf 3825639465) (lf 3825639465)) (lf 1062977070778040484) (lf 3244397)) (node (node (lf 18144022470681) (lf 8707863076682223829000) (lf 18144022470681) (lf 18144022470681)) (node (lf 1153027620231119024) (lf 129757942218856) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8389566549) (lf 138551351017536)) (node (node (lf 1384489) (lf 8707800028486463782924) (lf 1384489) (lf 1384489)) (lf 1761367) (lf 70927023841377) (lf 94568603549726))))) (node (node (node (node (node (lf 155655) (lf 94569274638376) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 8560289126291302236172) (lf 31338833158153) (lf 31338833158153)) (lf 1108007568553951430) (lf 70926889590849)) (node (node (lf 43433863667727) (lf 806229005090111500) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155279) (lf 127553684439066) (lf 105015240155279) (lf 105015240155279)) (lf 140202699579551) (lf 3326245)) (node (node (lf 1286173) (lf 5682227753418909384712) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 8117459195324550135844) (lf 12416622745) (lf 12416622745)) (lf 13208400238713586335782) (lf 3391859)) (node (node (lf 53330676293663) (lf 6493893502061884063756) (lf 53330676293663) (lf 53330676293663)) (node (lf 1468220762757849094) (lf 8560226107782356140102) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16712114357) (lf 138552693194836))) (node (node (node (lf 2483134469) (lf 8265006130714777223212) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222793) (lf 7674584203072756809742) (lf 101716705222793) (lf 101716705222793)) (lf 1549291054145634328) (lf 1157564759124213952)) (node (node (lf 3557007385) (lf 16577052686) (lf 3557007385) (lf 3557007385)) (node (lf 1369129474381414440) (lf 9445777885523826507802) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 70925010329633) (lf 3178813)) (node (node (lf 51131384602653) (lf 7305550239107557474312) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860085) (lf 140749300564016) (lf 68723570860085) (lf 68723570860085)) (lf 15638257833) (lf 98966247473176)) (node (node (lf 123708011454617) (lf 8191048000041778364428) (lf 123708011454617) (lf 123708011454617)) (node (lf 15570878600) (lf 8707908152260916215888) (lf 15570878600) (lf 15570878600)) (lf 1153058410315284712) (lf 7822122132363240767512))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 140747018862606) (lf 1417261) (lf 1417261)) (lf 9224371956933029675162) (lf 3260685)) (node (node (lf 10671546515) (lf 13959299123) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 127554087092256) (lf 1466531) (lf 1466531)) (lf 141302345490593) (lf 3178833)) (node (node (lf 18144022454287) (lf 8191093033839028895752) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575583) (lf 15838576700) (lf 12953575583) (lf 12953575583)) (lf 139104127590573) (lf 117658348077086)) (node (node (lf 88253503491431971867082756) (lf 96766418878476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6376005711) (lf 70926889492573) (lf 117657945423896))) (node (node (node (lf 11342520455) (lf 125359358771296) (lf 11342520455) (lf 11342520455)) (node (lf 15906218125) (lf 7305631313796454940698) (lf 15906218125) (lf 15906218125)) (lf 9298167940976811344076) (lf 3244315)) (node (node (lf 828750302635278472) (lf 1062958375723958342) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564851) (lf 96768029491236) (lf 1564851) (lf 1564851)) (lf 1876069) (lf 3211615)) (node (node (lf 105014032031887) (lf 8117459179931387346952) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862534705) (lf 122059750096976) (lf 70922862534705) (lf 70922862534705)) (lf 2056437) (lf 1425454)) (node (node (lf 8412526040113556504708) (lf 129751768203276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14430134419) (lf 2089087) (lf 105563585773596)))) (node (node (node (node (lf 1106053) (lf 8265105207707556298792) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678582280) (lf 6493947546356924235790) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9076798001593970114710) (lf 14167680482238152835136)) (node (node (lf 1216014783430770703) (lf 936847138179645452) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1433767) (lf 8117459189826991996954) (lf 1433767) (lf 1433767)) (lf 1144037465621446814) (lf 3211569)) (node (node (lf 51129505521691) (lf 76974940848136) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 8117504231320823922724) (lf 16711688377) (lf 16711688377)) (lf 15638257831) (lf 3187075)) (node (node (lf 10625756950164884652056) (lf 7674485122781442850828) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15503909063) (lf 8707854103567829532742) (lf 15503909063) (lf 15503909063)) (lf 16443547861) (lf 136354475212896))) (node (node (node (lf 11074117765) (lf 138550008840236) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123428) (lf 7674638246268285353998) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6376104027) (lf 3227907)) (node (node (lf 10182836931263069306884) (lf 936847139119169562) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 106114751766697) (lf 8191093047033168429088) (lf 106114751766697) (lf 106114751766697)) (lf 70925010313297) (lf 3326269)) (node (node (lf 51131384569869) (lf 6493947543058389352456) (lf 51131384569869) (lf 51131384569869)) (node (lf 95509714830349899919687708) (lf 8560181059691454447664) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1117020816129425576) (lf 1245208)) (node (node (lf 1008911880453079196) (lf 7305631306099873546252) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 876635) (lf 8707908158857985982556) (lf 876635) (lf 876635)) (lf 1153058410315186360) (lf 7084261376612771282968))) (node (node (node (lf 13355835527) (lf 9150548947436481200212) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350157) (lf 8707754993589701623822) (lf 33538393350157) (lf 33538393350157)) (lf 12839492374438441861148) (lf 3211535)) (node (node (lf 14429642887) (lf 14764703795) (lf 14429642887) (lf 14429642887)) (node (lf 93091568025198314593337380) (lf 8117459193125526880288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 141302345375905) (lf 3293521)) (node (node (lf 52228882915343) (lf 8191147077034557440008) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 999907975236206652) (lf 17114325179) (lf 17114325179)) (lf 138554371768492) (lf 102265856147496)) (node (node (lf 88255274414894044227608580) (lf 8191147079233580695564) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 6375989263) (lf 114852675792889672658288700) (lf 6641539521041959993372))) (node (node (node (lf 756688309476966532) (lf 138553766936676) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739076749) (lf 7674584209669826576410) (lf 130303739076749) (lf 130303739076749)) (lf 9298167940976408625308) (lf 3490079)) (node (node (lf 10404369013426501156891) (lf 990906279244038224) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564823) (lf 8707655926492527198244) (lf 1564823) (lf 1564823)) (lf 128108474425509) (lf 3514795)) (node (node (lf 7010483411371519295630) (lf 8117504215927661133832) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197744817) (lf 122060555403356) (lf 141300197744817) (lf 141300197744817)) (lf 2056439) (lf 1523770)) (node (node (lf 11745435815) (lf 8191246158425383026700) (lf 11745435815) (lf 11745435815)) (lf 6241820755) (lf 17249067199) (lf 9298113862040845713436)))) (node (node (node (node (lf 1335431) (lf 9298167911833444024360) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 7674539167076483022862) (lf 97318121824393) (lf 97318121824393)) (lf 8120967255) (lf 141304359002305)) (node (node (lf 11678236815) (lf 1044912086343639052) (lf 11678236815) (lf 11678236815)) (node (lf 12819226767) (lf 8117504225823265783834) (lf 12819226767) (lf 12819226767)) (lf 53332690051153) (lf 3326257)) (node (node (lf 33537051025421) (lf 8190984947447971807240) (lf 33537051025421) (lf 33537051025421)) (node (lf 1531963) (lf 11811651632) (lf 1531963) (lf 1531963)) (lf 1908841) (lf 3383707)) (node (node (lf 10625756967207516209176) (lf 5903651734897633214476) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 126458200121478) (lf 9445795924111591833670) (lf 126458200121478) (lf 126458200121478)) (lf 2040055) (lf 2031736))) (node (node (node (lf 1543577607) (lf 116560312827956) (lf 1543577607) (lf 1543577607)) (node (lf 8560118009301034107016) (lf 891790796243042318) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14832853203) (lf 3211529)) (node (node (lf 10182981059645553180676) (lf 12013830180) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 105564995961000) (lf 8191147090228696973344) (lf 105564995961000) (lf 105564995961000)) (lf 6510223393) (lf 3162439)) (node (node (lf 121506840682637) (lf 87970057289736) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592303) (lf 8191345257408394657840) (lf 4362592303) (lf 4362592303)) (lf 68726792478821) (lf 98966515908636)) (node (node (lf 11208532131) (lf 738667308729532428) (lf 11208532131) (lf 11208532131)) (lf 14832771277) (lf 17114833147) (lf 7084360455804573614104))) (node (node (node (lf 1122313) (lf 9298167936022699835476) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 8560226076996030562318) (lf 59927477723173) (lf 59927477723173)) (lf 139103322218715) (lf 3326223)) (node (node (lf 270361) (lf 16577708126) (lf 270361) (lf 270361)) (node (lf 1098979476296319140) (lf 9445624766435030515744) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1153045214564843680) (lf 3277145)) (node (node (lf 88521357615247) (lf 108860778528776) (lf 88521357615247) (lf 88521357615247)) (node (lf 1581121) (lf 1044956066809086012) (lf 1581121) (lf 1581121)) (lf 2080998) (lf 1376296)) (node (node (lf 95119098552453) (lf 999876089398919180) (lf 95119098552453) (lf 95119098552453)) (lf 22549241934) (lf 141304224719069) (lf 8264852999531353325596))) (node (node (node (lf 147337511141389) (lf 806232303356608520) (lf 147337511141389) (lf 147337511141389)) (node (lf 1360121175547961382) (lf 7674638252865355120666) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 105784551419033653416149022) (lf 3277089)) (node (node (lf 120407060603027) (lf 1062963868517138483) (lf 120407060603027) (lf 120407060603027)) (node (lf 2023575) (lf 108862657576996) (lf 2023575) (lf 2023575)) (lf 134705812644005) (lf 3309929)) (node (node (lf 8191210140627843072142) (lf 9445669789237164769288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197695649) (lf 127558247841886) (lf 141300197695649) (lf 141300197695649)) (lf 1859795) (lf 125357211287616)) (node (node (lf 15503581351) (lf 8117504218126684389388) (lf 15503581351) (lf 15503581351)) (lf 14765695186) (lf 9445881521099733975230) (lf 125354795368476)))) (node (node (node (node (lf 872488965) (lf 138549740404776) (lf 872488965) (lf 872488965)) (node (lf 128104984289445) (lf 6493992582353198022670) (lf 128104984289445) (lf 128104984289445)) (lf 6510256153) (lf 141304224555201)) (node (node (lf 1812127763) (lf 806241099852414990) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 9445669799132769419290) (lf 35737416622121) (lf 35737416622121)) (lf 8657838175) (lf 3424567)) (node (node (lf 4093911069) (lf 5903597689503081414664) (lf 4093911069) (lf 4093911069)) (node (lf 1126004372998078618) (lf 120958090969136) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1621361843598295080) (lf 3309953)) (node (node (lf 123708011454623) (lf 84671790792716) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638077577) (lf 9445723872015111913552) (lf 15638077577) (lf 15638077577)) (lf 8658034793) (lf 139654889193596))) (node (node (node (lf 2617368583) (lf 8265096210403906191418) (lf 2617368583) (lf 2617368583)) (node (lf 11678351522) (lf 120955809267726) (lf 11678351522) (lf 11678351522)) (lf 16846151899) (lf 3326217)) (node (node (lf 10268893331) (lf 974908) (lf 10268893331) (lf 10268893331)) (node (lf 417827) (lf 108862389141536) (lf 417827) (lf 417827)) (lf 141302345490653) (lf 3293511)) (node (node (lf 990879889489084556) (lf 738665109706276872) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341883) (lf 13959299132) (lf 8523341883) (lf 8523341883)) (lf 1639378441399517228) (lf 125354795368476)) (node (node (lf 1859747) (lf 8117306059743079727116) (lf 1859747) (lf 1859747)) (lf 14832738445) (lf 17114816699) (lf 7896161310237346398232))) (node (node (node (lf 9740061028098481635332) (lf 136353669906516) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879686285) (lf 8707908115977032499214) (lf 11879686285) (lf 11879686285)) (lf 139103053766813) (lf 3293461)) (node (node (lf 101715631349897) (lf 1112503470458011718) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564857) (lf 9445669802431304302624) (lf 1564857) (lf 1564857)) (lf 15504023779) (lf 3277149)) (node (node (lf 105014166282383) (lf 127552476479496) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222010417) (lf 127556637229126) (lf 35738222010417) (lf 35738222010417)) (lf 17047535790) (lf 123156845821996)) (node (node (lf 6641602578041397330052) (lf 114358605185036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15101206733) (lf 1153060609606975708) (lf 6641602571436743295004))) (node (node (node (lf 112161729912964) (lf 12013600776) (lf 112161729912964) (lf 112161729912964)) (node (lf 11879702671) (lf 108861986488346) (lf 11879702671) (lf 11879702671)) (lf 140202833862875) (lf 3195173)) (node (node (lf 981871590655615122) (lf 1153035862406725683) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543145) (lf 127554355527716) (lf 4362543145) (lf 4362543145)) (lf 1099005867797004452) (lf 3260781)) (node (node (lf 35736342749213) (lf 9445732839631948070920) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620231053472) (lf 140753058660456) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 8389566517) (lf 139650862661696)) (node (node (lf 22542605918217) (lf 9445669791436188024844) (lf 22542605918217) (lf 22542605918217)) (lf 6376054855) (lf 70927023841345) (lf 8265006123018195828766))))))
set_option maxRecDepth 524288 in
private def p27982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x123264fcc9f149e094451b4c9f848e327c5a9824d193a2bca64fc247049209445858c9d852620222f8c4c10be131c637d871118e1326e25d83dc8be30efc09b8435091a11a423685f10b17162c2ee4c99824e113a638c4bb18e131de1d68c770a7e325e37d8711192b1b246474c87803e314a63bc3c9149e2d4c1b18c9518ee024c0078c81171e12bc6434c7796a60d8c63b85f905320dfc56a84bb108d32565a989f3191a1c4434782a504e6026400a8017008625ac00f80750c921bac3568c93020e04bc08b8b8f0bca2a4a649c33119230c5c1224c8f896a0f72646cc7b190b010c0494c7796a60f1c5c985f90532124c6438b8f098232141bf8ad50e0231dc37589f30c92322e0918076990f2d4c0968c869913110407f4c878756113c36f87050d9a0f72642c493075a14fc5a985f9078e31f414c84c118fe0dfc63b89f3024601dc3258c838d621b441ee4c7786c60eb42318c83005600bc63b446388c61df2641c3bf00f931f61d68b9318fa2d3a640c3bf026e01f263fc3ad15aa2aec63ec2510a7d31ee32186fb075a14fc4b589f318f3007c03a4c7786d212ec63887110df614fc4b58b0b040631d61ee82a718e730ec3674c718d920f72629c3ad18a531be249815308d931b62ce8599091131ae0dc801a98d301cc32086430e1e1c44331863718cf03b4003805c82a712d46338153078e0f245238b7b18d212dc5654c69809e05846214c6782a60f1425a8b629883007c02e4c3782c205a45334c35821630d20a9c15318820f141e48493076628ec2f6848d02c212dc55f4c359852027460646698e0a19a2607c2930ab91f360dc827082a7310424983b31866310461a8c3707920eb41d584930766054c5228a350bda315c25b825b091a290c50c814502b2284c08b8c0f00ee14fc29e86490c8213ac375870f14461a5433180ef062e0c940dc8243048a097413982a51459054e62084930766319c62d40bb81de03c405d87cd02a5319e61a8c3718820eb41d58145090e05840b484b71592299455c8c57022e096c5638c0f00ee14f432084eb0e1e2aa433180ef062e31961498c638372091261acc410792124c1d98c35077e262c2f6848d02c2318625b89ac986b30d46204c5f8952317625b8ac298b717b42464c59840a2fca62bc50d0aad31560dc81e2981f1be4380870f0dd6198c3248c0e98a7311c03a4c518b9a096c0978c4f8a7e31365e0807698970dc41bb82f898930b24163801a988f2f0429f4c45895212dc5704bf1803e082c5f84c4385260262620c3c7078a2d741e48a41009e02541e383c90526290261ec293012930de61b8c3c987f12a451f4c3d877a12a461cc4b516e930de1de83c7187230da61dc6eb0d2930e61de8c35878a0f2424983b3186a17b42468557071e28ec5ad816109622afa61bc4a916dd30d624983b3186717b42444c3182c2122a617c6d10dc60f541d5844c975b30bc618849d09522eb2618cc2f173e12545d24c2f893e12d42558b98985b00441e0808298570ef41da4c29804a04740394c2782b6057c17c4c2589620f72611c6eb0e011a6e0648408869f16641a7869a8bef16642fb4313862608d2183c2c3060e0b52326c64d0e1e18d2610c2e305be05e260fc4c108d9307603a8c1b87aa306632586b10da1305e38586388b5f165c2d74c158e221bea5ebc59717ad05be17182df02dd304e219814f01d9304604e80ec981f01cc00180ec981b03b4605cbc50c810f8e06683e30815302635d870b0ca11c5e372870f0d8d1a8e38b86a2980f07c428a4c0589da15ea601c5750bbd2f461a9855a841b083416d8bd10d111f3616d87cd0cd9300609689a497ff04545324bfd8b12177a16cc2c305b105d6161830305a905c60b882ef02e92fee38886728b53165c2c18bf705c216a25fcc5970b0e0c242d44bf789be145234dc5bf0bed18ce319869b05b50b5e16182d68b6716cc18cc2bd063120260dc823e83f706dc0fd465d8e0a19722f2c43b01fd0b4e16182d28bc317942b385e08a07167406283e3081113f62cb85830f890e062cb880881d313f42b4850281c303a417180e086ff0e0416f837e90e70b7c17682329093212443885ff10e520560178bbe8def0dd41b782f88c6318c437b481184de0f04017807e901f1a2c3e6c70d0d3d0fee2cb83130b5d0c46185831103610fde1fb856b07f51f26134807e846f17b42ae423184620b8411b47c5862616b23e1c7c50f861f2420887cc90170c542d74809862a16b220bc41710222054208880c882f105c40784131015105e20b841d10111f163df87c508261f023dfc417083a1efa5fac5830b4d2fce013824b17e301d41518bef8c861c443474bed8502156a5f5c64717d31c1436f4be78046082402e4be584ce1542342c6eb0d092f8e21e857a97c3099c2a94bdf88820ed25dec027177a01d25eec01317a92f6e1018bd9807601725ebc5810b552f5612f8bbe97a709fc04a46b78e1e1ada34cc2db0d322f4638b869a979f03540c74bcd80820232240c3550b6e12025e5c64117931c3c3264bc781ba0be25e2c70f0cc52f0e33287110c9d2f0638086eb0c912efe1dd807e977b072c5ddc6450d031c2c3404bb989d614f2240c599090218542fb4bb7869e16fc18f41db83a6076c00d4bb5861a068407142198452086417c4bb380a20e5a26dc4db0a0d) (q (ReplayFast.packedGroup 6 0xf8267ec3ad07562e245468abb8a7e2aec37c4cfb87e611425a7c02100b526864d08b5313a6094c533c02518a526862398a37191a299c5a78cbd02ae33ec09489a099f7046c08b89ed19c30edc66dc4cb07c132e64f7811715212d3e4f58b4f022e32140ab8a8c994f09cc63bc35705492d3e5c489eb190e2592533cc8d08e60a641d683ab197a05140ab8a670a7e27cc54980770c822aee3878663194d299e3808cdb0dd62684324807692db32e44b64933972627bc64389688e37058465e4473810a28dc1d6893318ee299c5a78b5315762d2c1dd8c9f0a7e1bec37f87110e0a19cc38d86df08e62d560838ce088e733ec5aa8369094e1834239819299f70eac1f084930992113c5a64a6798ee28dc5338107023e2b3467cc3bb19c301f4669c00f1879299e51b8c7719d624cc1d683ab14ce0d8465e814519c20eec6698cf70e221bec35486db0a7e0cc4549831719de113c5c78135087601f4008810299ef0eec3398cef0325334e63b8a371266299c65e814519c20eec1b083ab19a633be24983e099c30d8467583ad170a2e2429f86fb0e2219cc250819294cf28dc63b8299159a31fc1dd86f90dfe1c3c38286630dbe32f40a28ce114ce339c1bf8ad706c61ce43be81350bc1339e1d583e1092613242278ace99c30eac653c29301de025418b8017048930de1d68b89189e27aa499ca3718ee24cc0838c3715762d2c1dd807d001e0424049816914f530de4998ca70226047c61b4ccb959a04345464ca79266047c670493398ee28dc4998b531696329c123824d102a2bca653cc77146e24cc5a58ca714f605a46734ca7875a24cc5a9853f0df61c4434786f90e1e198c63b8a3716962aec1d58c6716aa0da41528273012e05146084c678776331a499cc77146e0eb46758ca7028a05a4677836118ce24cc549853f0df61c443398cca98cf0d8451b8ceb075a0eac676853f171233d45858c6712d6010c0158095177e09cc11c82a50d1e1c4433280ed0136006a633c3ab0046080c153868f0d221c4438586650c72319a67ac263102933b61d58cec99e72c14678c02f037232a2677cca7028a0eac63f8c3719db1be438786631821329e51b8c7719d633841b08ca699d7091c124825119d32c2c40a8b88994f28dc6534ce78882024c04b8015001e041411d8bbe99cb11040824ca7875a329c29f8b890126025c0078273177e0a9434787110d520cd41318ce3859a2c2a653cca70df5338663b8a37159a2b5463f83bb04a21bec04b871104e61a3c152836315ae331e26183e098ef31dc4d78abb023a274a4d7c129023e26ba63bc3ad18ee2d4c4e98253189d31de1d68c8d189a0d8463b8145198e27cc29f86fb0e2219cc347818d054a09cc06d8cad1221331e6468c4d06c20eb403b86490c861bac38887010d2a19cc29f82a5031a09cc06d8cad12d531de6468c7699831c143554c8d84a2093c4f94c77875a3234388868f189a0d8415282730132010c63b8911189e25aa63bc9dd190e2d82626cc7f189a26ba586c6b10c9528de1d683c9193e31dc5868a4f146e14fc37c870f0cc60f241e38a4d1982286c0ac8a1502260f241e38a4d02b228540a28c969983047c1b086fb0e2219cc0a28cc0961b31dc0a283c7161a05840ab8b4f18fa2a4437c870f0cc60eac661811301dd330e18b8293048a32c600b8094961b31dc0a283c9193e0f1c5868b4f16a62aec0b48a7b075a14fc37c870f0cc6042464bc3ab18212c361e48c9f078e2c345688c7d06c21bec388868f054a09cc64b8969195b010c04a4c97961a0f1c5688c7d0dfe1c1436f8cad171a0d841e48c9f0df61c4434782a70ce62e4c63b8145190e080c4f78b09077e00bc665810718e3098c0414b0d98ee05141e48c9f075a05a46618cc71962325c586810d15262a54638853e961b0d841d68b0d15262a5429f84bb0dfe064c66fc7050ced2c361b083ad0756337c29f86f90df61c3c38886630ce61a3c0778193054a0a9c18b84bb04e6080c58682630481337e1b083ab172e12ec669c193199e19ca64bccc319622b5c64b8c7e99870f2464f8c77028a05a46698361126604346614933875a2a4c499853f00861bec04a871104e6337634782a499870eb4661853f19a225aa661c3611985336e1d586f919b31c3c33180ef0526335e18b87cd848a1f341204cd3927233460218c3c996317b46688cd306c20f2464f83ad196214fc5c78caf195a1a3c66ac7110db5334e63b8145075631fc61b8acf0df21bec08d870f0e22198c31b80ef01da0a4c18b8003000e0174122820303722aaa668cc7702d233346634ccf8e2219946084ccd877e3322665c0d50319332621a83b4998f015c1e48c9f18f61c443478cc715aa27cc1b08123054a01dc1398649012a1bac00b86ad1925331e1d6853f190e1bfc4d789a10e0a0d8408686ab05260254662c0171925330e37d87110ce6330625b819298ef0f2464f83c7075a0eac63b8cbd149e29345288a37194217b429f8a4b0dfe1c1436f8cad1436131c2468441142a046c254844e995b0eac6564cbf8bc21e6265ec293012d32ee2f68c0e99732e5c64389f4996f320465ac00f012532ce25b83dc99630d8437d87110d1e32be15282730ab932b62588c9899571bfc5f4844e9953098c0ef4ca78e221a3c1528ca584e6025a651c96912da328621a85ed097e) (ReplayFast.packedGroup 6 0x2e4a4b3c087079225a44f78a15193e259c0a28169149a2b545c78b9706c212c409385ed11d619e43758695195d29362e68acf151e043425b8c6e92cf021c1e4896913de2854642896719762e5a4b3c5cd17222b3c4b385ed06c229345478441091a047c6294a4d959e0d842f68299021a314c246848f087a2b3c471840b096e036c17182ef018a0dec3de4969878e0f2424480870b8a0efc4b48137135e293450dccd3190126be21a8c1e92d312241df83c9193e0f1c04385c5135e2b445c98a93028a25a45488135087611b42498a1b18e3047c475496986c20f241e38a4d021a25a2637c8eb1437320c33d4969992e198c387868d0ce20a9c0c681fd01a6035450d896895270f1c56883bf15262a4462dc43b07692a4e1e383c915262932629c49301b60f740cb86d116131ac433d4a93821a32144b48361075a0eac04e80d500422a4c385865b015e0b2c19382cd01e22c24331802f0e1e1be4346853d054a0a9c273827303fa28dc0f24a938d22199c5494a958526158250dc043005601ba4d7cccd091124ce1df83b48913021c24489af13e60f241e389ef142a24cc65d83ad1435293e0b08910942b17242e58b8e93e72e242e68b8293df293c2e68a4a935f27cc2e689ec91d70d840c94489810e26bc24488eb16b232341e483c7149a27bc5c985c9172a133450a843b19722a4403b86490c821bac38786950cc62a4e1d5809d192e03c40a28317064a0a941398a51848a28de00b8098942b17141d5846d08ce041c09983eb00ee28dc54848eb991a17141d58435098211b4233810702660fac47589eb152a2a32475c435191a0f244758a4f131a28542e4807714a21904488870f028a340a475cc8d075623ac2e489f315262a5603b8a37804a027432086450e1e1c2c331865b146d23ae0b08c85086a11c41d588eb194601dc00f86410c8a1c3c38586630cb6328454a809d146f03c419380b48913122451b4c4d98960be42d2862a891326bc5ac83c909121c6c5274489879228ec04385c9076605844758129091123ae48889f48913323403b864b0d621b4426083b302c2123404385c90b8a0a4c04c8017194223ac1ee8c6f02662edc12243e387c612224d7c9af07922d624d7c9af146f2d641e38b5c935f26bc3a08a3b146e32f256bc27315a7051404c4a3782d204e24b6c1591911021e0438b3c88e710fc1da4087946e11cc04346a98956215a239c247049209446748c8c810f11cc1d586a912da28ec1e78ad3010e31f456b8b8c810f021c4b686a9186f0eec585c4c507c10c46188822e95af04b467c4ad3879e0eec1da843516b925b651b8b58924f06fc1224911898e316a354c087146e1aa4488892712da336c1db896d92da32fa533c5f5091925b63bc87990c2e0e7c2ae8557051e166c28a85e38ad215cc2f14927810e28dc23986a91222249c1e7836319c20eb449987630f320e7c4b6823713de286e5c98c51171925b6147823b0ede0c843b5858d0bc615bc2b985eb0a2a155a499c3ad13ea2e5c6288b90924f293c533898c922328dc23980870d5231ec4938711079e1a3c49984c512220a94139823707c20edc65f4911946e11cc04386a9124e24441e78933098a31ec388864f06ae0d8c4b68a1b028a0224555c273046d244600080351221286e2f68ca10c4e123431485b912d716042f149119222314c4b54927949e263464389268d5327ac0948c36810f28dc6268087020e1aa4124825117122c2c1dd89388d53021c08f86a8927300bc63846a9810e041c6268473146e2b3450d8c7f07761bec388868f0d5224e4512c02b00f91aa656982a5054e09cc1018d071555021e043825116c1021e6268473146e0eb456b836119ce09cc512808719e633d467b87110df61aa429f8ce3066933de6268ad7146e11cc673827306c228940438cf719e70d841d68b890a7e1bec37f87110e0a19cc34786ab031a0a9c198833501a607f418b82cb19e609141018017002601bc4b24a25875a29245278cf50a7e289437f87050d560b3419a4ce786c20eb4152868f0e221bec354853f066a2e2467a8ce295af31342398a3705322b3450d8c7f07760f3c37f8ad10e0a1b7c673837f15ae0d8c3be8cc90bc133b6676853e9a0f098c4044d058942036c0cb4cd78372077a569c3cf15a20d5c1b18ad70bda130c314855d0aae09cc29282a304162b4a626c9af191a0a641d68c4d06c23414388868f054a09cc683853f0dfe1c143558cd69a0f27cc64586490dd61ab466bccd7066134161d686fb0c8614fc03b89f29a07198c64b4cfd823e2b32675c13119fa01f25aac68f16a71c443544b4d861a0dea5a5c499089d26861d586f90e021c3c37586630c9203b4001807888e728dc4d08ceb16960eec5aa8ceb08e6268451b8b4b16a602141d68b4d028a055c53d8c97193e19ac29f86b10e052d361d683ab196e024c5a6800f177e091c680c53f19f31bfc38286df19f533ae23989a1146e33ac0838cf91a02055c0898a8c9a03041c65b809317060054007811b00fa2a3467ec3b301fd33ae51b89a119d611cc1d68cbd028a055c67e83bb1a0214fc5498c970cc61c3c3468d0319fe2e5a680c473134228dc6758cbd028a055c67e83bb0df61c443478d011a070eec2fc8363054a09cc04a800f190201f42f0819b0ef9340637c870f0cc6325c54a8cff899e))) (q (q (ReplayFast.packedGroup 6 0x2e742e58cbb175105b61e283cd14b222445ce83c5079a29643378add06c2049c1d5829302da0cc435786b10dc6113c2598237175105b61e285cb17520f142f683cd181e2962030c16d013e021c1e683c5075a0eac128846306c201840a2838b14a61734093853f0df61bfc38887050ce61aac36f83350c4211421c5c061078a05a41c5810d024e2a5a1c5c061028a0d8412883c5075a0eac1c5853f0df61bfc38887050ce61a3c35586df066212442288361066a1886055818c89230c5c1b08293048232b4131896f161e080c153438b8b92173465d8b9e80c30d8412883cd078a0eb41d5811f00c2294c2e6853f0df61bfc38887050d1e1b7c22784b314b617b4657406186c209441d686ef0882018429f86fb0dfe1c44382868f0d560cc418b8105002a2a3c04c4061878a3214377844106c209441d685c90b9a19dc5cf896f092617b401d849101b601841fe819703fa082c339867b17361c4435886fb0d821de429e838b0c42139c282852e8ddf04f43a04677878a17342e48b9f0b8a2a4a231c251013e021c1e283ad15b2173429f86ff0e0a1b7c04383c5013e2b6409684628cdf0c5c2e9c29314a1118e04383c5013e2b641d58cfa82db027c04383cb078a0eb40b68279973227e46288ba282db027c04383cd078a0eb40b6898f14a6314452c416d810e0f141e6809f02da0d8413c8087078a027c1e6816d075a094465e814502d2118c2e6853f0df21c0438786eb0cc6192460f446391e223b44fb880f152d0bf6377866e82db0eb456e8ad918a226c204fc09f05fa135c043809f199a05b217ec087013e05b41e583c5097e2b6c08f83c5079612fc56d836111ea124c14c82fd08c624cc22c87e688c712fc310834706f60b8c1868173081a04d43f887ab08361fe217ec36107960f141e68a55190a25c401d80db032e19dc382863b169d05b624983cd078a0a6417e84bf06fe05b44c78a59143a296c09183610e721724231416d89260bf425f83c515be0d842e989fd049e048c0b68c8a8ba70f1424982fd097e2b7c1e683ad04a232f40a2816911fe172429f86fb0e021c4437586730c92322c475810d13450bf61e683cb078a27e45d18a5515b6094c09183610ba605b632486430dd61c4434a8673054a064c1398145012d027e04383cd07960f140b6809f05fa333452a42fd813e0f2c1e283ad05fa2e945d18adb0b920d8c128853f0df21bec37f870f0e221c14331868f0d5624040a2811f07960f14499843b192e2a62480c2a504e6026400a8901020e04342f28a9892030cd41658a689123091c1248c9d162520a619880ef0d4f2f14353433b878a17245b642fd999a027e1e683c5075a0bf404f898f14b2287452d82530b92311c64542fd87960f141d689f9174a2e8c12985c9188e174a04fc3cd078a2b7c1b0809f04f323dc47d89fd049e322c32486eb0d2a0a941398097028a05a44078a9c813f0d841e683c5075a0944414814502d223fc2e4853f0df21bec37f87010e1e1c4438286eb0cc61a3c355864919160a9c1528891134604340f583cd07560cc419a82bd05fa0cec076809f04f123fe4ff890311fe203c54f482984a20d8414c83c5075a025c13988290b9214fc37d871119b920a61bf890110512b7e1d68add15be26c412885c90a7e1c043758649172f04a403b416d810e0f341e583c502da23dc5d188fb14b22b7421a8ca1028a05a454e880f126627f2407c10d06c20eac1278c8b0c92190432186eb0e1e1c4434a86630ce60a9415380ed01de06340f5833b013e0c0413cc2db101e09e20b6c087079a0f2c1e28b9702da0efc6298cc914a9314e1d682510a7e1bfc38286ab0df61c44347867307960f146668adb023e0d8419a82cb14d20514152818d04e632b406d897094d30d846428971054a0a9c13981fd04060264588800f002e32a20b6c3ad04a22e5c29f87010dd6192404383cd078a174c0b6898f191628722e9c3cb078a27e46458ada82db021c12883ad172e14fc38086eb0c921bec388868f078a0a645498ca10ba605140b6816914d20d8464582a5111e09cc18f87cc983f322c4d1810d192d29a64d88a69022e26825cbc087079a0f1451e85c507960f145b38a93853217b45494b938e0a18ea5c7c3f308992e3625c81929713036c2444ad5829212845e74ad199aa1b22567c6fb0e221b22549c6270c460c3c1bd82970ab92a463138ca70ab92a3e13982a4905320a413882930372091404b855d02d22eda043c0871679259605886918c6e1966388865880c30d8406d8060810f021c5b043e380660172043c08707c617345ad463985de0dea1f1c3e3010e25945b085c909922d8a030c02100c20a9c31c870b0d2125964b283e2951b12844134a4d8c8e337c0cb4a1581ae02c24f9c70b0cb527be04e80f092d312f44b2c3b707c1239e10588e181b21226010806087c7021c2e2848911c22e244f985c907c62e141e78a4914362e144738965026a33f43a04965828a2b341b083cf1492332c5468293195a259406a8c9712cf0634474c6630e1e19c2473cb85079e32f452443e397160efc21a84bf08ce12fc21a88df194217b41f148e1810e0f241e3896913de29344b38a150b8a058404b8093009a012c47085cd11d2239c5478b9691c3058447088e317222a3e6258297098e17b431281b1062a0be2526cb8d0b9a) (ReplayFast.packedGroup 6 0x18be34e82da801b18bc006462d8c5a00325d2c3cd17992e8e2cd8c068d370f9c34d45a98a4216a25cec59b17ed202e2cb880a9737165c5fa47c58b2e1f122d6c5970b59169e2cb85a6814b0b2405245ab8b2e16aa16ac2c305a914562cd8514880f1674203440f8b3a103a204c59d081110362ce840c8a57099440444fd8a5613f25ccc04f17a51ba638286e89727044404e8c0d00f12d3e00c823d02052c3e1408adf84ba202256ec25d03c52b660ef859102e91a5603a86438c861c4434a49038872240a55ec02d18d52aee0ab8c8485070a0c17c4a9f886a13046184a9d8516156a549c5bb04852a3e31b864f00b6022c06981450355011e022804694d30db414482b694c70efc345c1370603097c0404047808e0be2106cc4100b60c04106427785b61a7c386868b04ed296e21a84c1091526ce01089b294b30efc09b8a2494a7007c528463f8d6218fa528c0730c97192c35886d107ad293e09985e493fb190c38886371367036402d49ab850208fa4d2c3b709920f824d0c5cd089d265e01d8c4092ef036c256819692df00ec04341e984460be20f0c1e90026078214ac04d052a02524b5c16505f1240e21b857a92032edc60748ff894223aa47ec75d083e1c92350c2db0d6a1a8247dc62712d618a2332c7110cc923e61318c9c8db72fec36d46df97261b7a47bc15719791c1e22081690e0d23d647a89ab133a043c4ea48f591ea042c0928a7c91eb2af408c8a62901f094c40748f18c6e23be388864291db0764118489180fe004c1ac485780422f62414c03b104700840434821803e0e2a40bcb410b8e2d22407c247049a32744db47f186d22d223f3c2c5176d1eae20f84508e0f19ec07f45bd8b7a17da380c5cd0a7d1bee5f782a68ddf007c63446019042205c30088228d5712ac1f988568d2f0b7c07246958c6e016a347c59d0096103213cc34704f205da18fc2c5069a0c7a331c6630246043409389a48cf7005462146638cc604bc08d89968cc726cc08b8a6a88c70eb41d585cd08c5196e2b985150ac11246259844e88170b1418f4359852608fa13cc2e306f508062ce840a81df0d8415240bb8c861c4431b808781b6016a030c0870922018404383cd07960f1405d8a5514b208040ac8a1702260f141e683cb14aa056450b814504a20eb40778a530b9a33b2077c3c5079a0f2c52a80ef02b2285c0a28251075a0efc09b89af0b8a33b2077c159142e051412883ad131e268429f85c914b617b41d580770c921904375870f0d2a198c0778325195d080604383cd078a02ec1e58a5500c20804094898f06b204b45294201810e0f341e280bb14b209441e58a5500c20eb41d58201131e0d6413c8a528c430d8c19845f184c60d7e0dc824286b332842f8420184a20eb41008c5114a508061d68ca10402296a05dc061010e0f2c1e280bb06b232f40b081571532286c08d8b9886b3018405d808707960f141d683ab197a05140b0815717462a6450d865b1732173455d42798b9a340205dc061010e0f2c1e280bb028a05840ab8a990cb627e408b8299075601dc66c86408177021c03083cb078a321405d833b04f204a4489433b825204b44fb427984f20cec09489f886770d7c21a8ca106b20cea1afc12913f90d6632d83ad0b9214fc643870306b21ac434b4359820e196c15282730132005407f811313450cee09489fe84f332141b18279122625c44bb812f194225ba13cc32d06c6196c19d827906b2321c0978b9c86b327dc4ff811b149e11044d1433b93f2321c5d14279994227fc6438ba88177321404383c50cb60f2c1d680bb122625c44ba827918a225ba13ccc85075a32844bb82018b92313a05dc0bb010e0f14030865b079609e41008b9913f22e8c2e68c868403021c03080bb04f20f1432d820111f223f45ce89fd00ee192437586950d5a0a941398099002e01340258c930b962ea4625867a8403021c03080bb04f20f1432d83ad04020f142e485cd0cf623bc5cf8371149e110421f831f0ba509e61e2865b079609e44fc88f311ea2e8c64380770b8a17243248ba50dd6133434a82a5054e09cc1058099174201340258c4b0c4e17bc6264279878a32845b583c50cb60eb419d82018a7e1bec37f87110e0a1a3c35582a504e6331404c40bb80c2321404383c50cb60eb431080bb122625bc62889748177021c03083c50cb6321431083cb075a09e40438061078a196c642862106b20d7c1b1835702f60f341e583ab0cf61bbc47b88fb13fa2ea400f8a4f00ee11043208643153a1c3c388866f0cc618dc05d820117b11bbe04383c5190e277a33dc3c50b8a19ec2e68677175119ee1e28b9f0cef131c2f686268c430d8c1e583c50c4225c465089768cb70944448462186c60d5c1e583c50c4227e45d18ba5190e007c26680770b8a0c9432086450e1e1c2c331865b0cee2a64099843b08d617940d683eb0136034c0584677875627ba310c363078a32845b64491878a2cfa231ccab0a7d0e2e1058bd880c3021c1e28061167d05b66328270813f1c1c2b14061810e0f341e583c5075a0eac04f806117322e8c52a8adb0b9a049c12883610a7e1bec37f87110e0a19cc35586df066a0cc4228866f028a1882030c09f010e0f341e28061173a296456e812706c222440b6814502d22a741c58cc3075620a21c5c087078a01841e68a59013e)) (q (ReplayFast.packedGroup 6 0x1c141da801702ae386a70ec5ed0abd386e66d82449c3309740dc843b08722024121827d081537ce0928df30e05385e2e285528f9300bc3e44e15826610ec2344e1380961bda708c4bf1865383e5868c2e9c1b007c705c12500e538266fb83d49c0f10ec0814cd399a618d2702c0250222027403986410c8a1adc4f98e049c0704cc7014e05870e36fc20c80b09c0705640d74e0191de380436483d49c0300ec32086450d6e305c1c3841900b537fe1bc82b89bfb334c3634dfb8cae1b42381c4b107a91a1e34387029bf3008c5ec86b51bef18fc3684d2d803e34b26fac6bb0d95357e14582951abe15426f9cc1900e537c656884529bdf1b3c1eb4bc18a7a2f0403a4ded803e1ad460c80749bd710c41d84de982c21c126f3cbc90d1937965e48ddc9b5b008c6d64d238782348a6f1c1fd0565378612f8de082d705ac0494de184fe025400b823e9bbf137c2bd4ddd80820f340454ddb894205341e7804107fe11dc3768dd98cae365a6dec0db1b79375e6428351195936ee0158dba9bab0efc09a807c9ba7099c11f4dd18b8e12cc2294dcd9b9a02c26e7c43b12653736003805a9b9702746d54dc982d232126e3c26d00fd371636286bc9b43053424d8da09b8733f46cb8dc18cae1b8a6cdc021006a021c31b86350cca2f246cd4d1f8cca347a6dfc411070d36f601a8da29b77097c03f46678d76199a6dcc3bd0aa136de066840c9b6b10d4615428381260a0c04a4db38cc21b8a6a9c1b91aa536c620a818e85070d4414143e787ce080267ec49b19f936be13980949b2b36544b74dad92de00ec649c3cb1925365631b88ef18611a9600f8d9512dd158e35285629b57052421980ec9a5b0474696808692d7059c4b54da98862051c0768da791d2063a05dc0350175333e2188147199e03b2344c01703c9083e3198689041d3696478896e942b0fcc50a4da3829a12846d0cd971b3f063c6ceccdf0ca5014e02982f89b2f0f3c6cb4d9b828e325c0454d99813a02c26cbc14d01152f2e02083cd028e042c0458bcb00e52b760dc8adc97b308245ec4d958c6e364e4778c28893312642254d8f8782363a6c8c3c104de00bc0414d8f84ce020a6c6c3c104da02026c5c65d0c8d36264f986669b0f092c03a4d85837e13922d5c5870b55360e0a786ea9b030f3c0a7808e9aff05846424d7d852a309c6424d7b8a0a14726bcc4cd08d935de2c882d89aeb02740888c129ae716244d58d71837e13fa6b7c5d90aa535b61c48d6b84e635a6282855a9acf0e246b2c50517d9358e35d86dc9aab13d46aa4d61852609126afcb9d0ab5357613085509a4f0f3c69345ab861216aa694c24b040634a44cb4d5b979233dc5d24d598712355e6048ba49a8b092c1018d449aab2fbc69a4d5384ca078a6a8c24b1a9f080c6a6cc791a9723c462049fd93fa31e26a4c261047d351e0048bbc9a8b31e46a1c645182e23826a0c903185534fe01a86429a7b110c2bd4d3b91e201d269cc70505160a540af815b184e08641b982b69a6f0a4c2954d35877a15342ed8d3392060ed2410cd29104134c60888c109a5f00ec321c01f0256036432180729a5b23c40394d2b84d61542694c8f118f1349e0a7808a9a4b0f040158d2384ce01fa690c1451909347e37384769a3b098411582b29a3723bc03c4d19844e01ba68bc5d50af534561de8d138bb21532688c203132d30162798c049a1f184c2ef4d0d84e60a8a685c09300960be2684c40b0b76154a681c30505a9340621880f099fb10bc2264bc781be2f1a068c40501a132be2178cae99f32c340394cf784e614aa679c34b081533b623b8ce98dd21af2673c6b70c69315e2f68c5699c700bc134807a99bb027408a80ec99b7170418f4cd9818e032c00d4cd39792022a667c6690ca6022a665c5c70a85331612f8cc5002601ea662c25f1355330e1018023197300d406c8058995f12542264cab8092006a654c5c70a7d329e11f8241036a0c5c006866701e132460da8c909947008c101805c993f333c3274c9387fe18d435b83868d871b0c36e4c8b805e322a646c04700dd322e131807a97df06ec5f74c878bda320e140855c98ff0de40d845758aea080263ec22b056d0e362b0848f0a0a0ff41c64c7b809e09cc04c4c6f86f20ada38cc6a50e3131ae28884e498d314fc632c3af089d07ee28981fa922311044884c53825601da627c43113dd3136016821d00dd30c600f8072983f17b42ab4c0d84320ada603c4330dd52fee01a808a97ef094c63c4bf584a61c7a5f7c4ef0a1213925e6c50d0ab52ede01a805a975300d40464a53809e30f2407c04f01311efe477871f804a01d238ec0410e2b0ffc1c34711829e304c387c0070115089e10b822705f11c3602083868e17013c049470980922af2382c28b012d083600f820c8cb715bc32d46eb804a2e4a372c3c514a51ad61e283d68d63094440745e984a6321a211c4230f7d136e2ca84da8a0f165428345938b2617a2167c2bb059d1a9635a86a485b71c3416d46af8d621aba343c6b10d0d19ae358866a8cc31ac433046578d62195a1d8c711076119fe388867e813f1c5404f46d78dd61c7a356c6eb0d591b56382871c8d8b1c1436b400d8e160032361c70b0da91aee38586ba8d3b1c3c34e462d8e1e18b234fc70f0dc9158e384856287631b141d8469d8d860ec216dc69f05b5) (ReplayFast.packedGroup 6 0x6c41898bef1206312420780550a1a39941c8440f97de240c1758437086a24bc207852908310c4e21d81ad026e06cc48089db0486249c1408271003a077406581b103b20a44147837709f615e426f8c4b191a0e94028839703af032400d401d9202249c14081ad026e276c1218271048e117c18483b3087606cc22e87c503ae0794007801d06262fbc6c2851119fe0e92189c273026e117c083843b086a240c189862b08360d5c29680790c92190461d8bc9178a22ac152889e915710d421d852d05d610dc4558409072d0c4e16e8437087610d42d682eb081214941cb83130a5b221c44a8a5711090c4e03c864117922f1445588a283af0a0414781d70626240c16e8055189208d4296839187221062189c281051e2fbc6c2831308351f164808927050206b409b89db048609c422f8309125e1f144e149db858e06fc48149c3837200b40f2430982ea0b54184862a925f00b421b843b00921c2462480a501923a0448147c5844a10ec0d681b3005a24040dc824301961174493845f125e36143e2841a925f10dc21a890317460bac20781b11cca1062493c23d0845240621d8439035a117c3f383430c4d06ce1498095002e09141628900835b10e421d81b3052608f464081ad0bb21c4c66d8e850845215601d89b28e4b19a43238078847b166c2cc8560836710ec0d58cdb036610d421d81ab18420ecc12182411cde0b1c0dc81bf04e60a04148817905ee0b4c48185d70aa608f439a8725014e1d6211ec23d06e239dc30cc25b04b22b921b8c371163209545774371849e092c57a423d90aa39dc4ed8249138506ce21d81ab19b606cc06585d706e211aa0d9c435087606ac0d98cdb18420ecc00981d71cfe09140bc828f05020bac17b822f045a289413885d90e2613b47428902836706ac21d843503661864493834d047a33640bc49278c3206cc0d580cb0bae249c23540cb887610d470f817905ee032c06384230472006a493c1ab0366186422d837186e216143154371887610d41d9837106f201f40bc82f70196031c00d81b9047209c42118e850e2518660d981ab087610d41d98cdb0486090400b82c7037e0a440bc82f7019a240c2eb846b0b0a106c5d98cff00de0e8a0d9c43b0356004c0d98cdb048506ce00981ab087606cc1408e1a836706cc4978927035610d421d80131cfe05e406682f705d60ecc66d82451a2615541388bb31b0a00b448185d708d6161429783a6836724bc49381ab086a10ec0098e7f02f203341d98a5919fe06cc66d86170c32091420d8bb30a5e0e92497c247035610d421d80131cfe05e406682f705d60ecc0ee8e8512063a0426f8e6309da156c139828104e2296467f81b306ae24ba731c4350876091c7318e6704ce10b473a4e858bae163c2354927835610d421d80131cfe05e406682f705d6249c22d81b30c3a1062493c557086a10ec610846b0c46161449389029cff0d441a682449cc710d421d81ab076639fc23585d719b6398c70f817905d60bdc4818e810a2e33fc1d04e1f85e2387a741c3c9011d39fe73f83f8812301041e680909d0314445d94e7f88b606ac21d84350766163c2c2871319b618ac1b8837919fe05e473f87cd0836033428b8bb3074139fe28b8a59075139f65b3814f147939e673c8e7b893a0f6e1e383da9cf339a452049c594e602744e24e6b94e602747354e7784a6093412889b68e270ecc2a646a38d461c4a42ac99b130e027442a4e75950e290c4f28d8316ed39ce2cd85990aad39c61eb83ad078e14f42758a289cdf0ecc0418013048539b608b80769cd30f241eb4def806a38aa1fcc43707f1283e7378a88938b04447354855939e21544e2405585d60154624492f941e02744974a0f9cd224be5408def14ea24bc507803b1c5539a67348def1cd939be5a38b7910aa2912736ce6b02262c5a735cb21109a28b2734cb3f02262d9c4268a3c9bdf0a940308c3b1bdd399e0ee80e89ccb18642ab4a57813a2132493c5090b59219659f8a571742027442ac1131099213e5e48ba4909b36043e1cbc31825108e1228927058e240a20dc5550c4510663e1841b0846106420a88548847213c20f886488371084211841b109923962918b9c91572e944728d751155398e2ce843b086a03340bc8cdb1c3f0b9c1a889271205320621c843b07660a4c70f81ad19b61f341228013190106b60d683430ba539861f98e589cbf05142454e5d8e1e03b272dc119086203b272cc12b1c6e395e5f5844c9cab306c6144e53885e0f1c1d8446f80820e22235c46b076611ba728c3bb00f9393e25483d49b3704246cd4e4d81fa091271dc8ef179238ec0394e4b87fe12544264e4999be063a723c02b1b8d3916008807c988f311c03c4e43888205642454d19978e346266ec43119b9390613382429c7f0fcc65746af8d5e1b8a335c66b0dc538f60ab8092841b007c01a8ba90116310402d834101720a6c0f5820c9c7700040454e3991de38de012812b00e538d601d83869b8f0f046e341f3803631240f982f89c6716e41da4297852e057c04b4469877e04dc2344e318c52189c2c087c49783009c2758bc086870d0c2054e2f809e02521b5c33906d538b6079831e9c570f241eb8dfb011938a62db85f6969710bc5a54e2794c62742712c02704b201d25dec4eb1779388e35a8e219bf62e9270fc27f17a6)))) (q (q (q (ReplayFast.packedGroup 6 0x84c0db81de957b2fac03b4a9b843a0ae253bc4f909e215ea52bc19d0e150f6e24b83da82a70f5c0a983dc94570ecc2a8470d879a1c32507c4b701b61cda1afc26506bd275e1de8cc9138b16f41da49c189ea0f041378550933701045e486b71ada02324ccc013047e090c13e8d0893130d8415349878e3a01046ec86c0925f0eec3e449278862043c07648fd824e126c21789a091e7048c03c48af896a0f52386c6b717920104386808b11570ff472f484d80760e2241ec25300e902b61b480ac906b007c0928d94906713d42a74831889e33e43714743896e036c3a183dc8fc7302c03947e19cae01da3efc3bb14491f1673f817680a7014402947bb804a01cc3dbcc190d691e8e16682490fbd161e08b8710815b12e40cb40a98d9a0f52053c587015a02a405388328ed700d44d940ad815a1e923a4c0d5059a1e8a056c7b7015a1eea3a1cdf70911070e0e181c506691cf63a1873b08261cf239bc03507921c96704805a8d13003c3444343806a0d0a389c3c50d2f12dc1ea46958d1201ba312c0d70e55175e1e6870c81571c8439b80ab0e75161e3d287e101561f8a2c2c3c907a9140e0a78bfa88bf098c03f445d8252108e12a80788813288c52284eb14850c962048418862b1dac3bc83210edd06b61358552817f00d4669805c80ab0274012872501e1007618a80550bae0c9400e8bef0b0d00761d98cff00aa175c18a801d017e185c73985570aba240c28881ad074902fe00e80550bae02fc22f81ae8687007c34a40bf887610d466d8e1f124e0a4c05f432580aa175c21183250bb210e421d8271068639cc4ed442388760a04493841b8fce15721a1c585047d0c9652c801d087210ec192840b05de1a5a192c3b300aa29642eb831519fe0c942cd89030a1214441d24325886a10ec00e80550bae249c1498291017e117c2ab8617035d07c60898a72817f03040bc4055876602fc192845d003a01f400784350a06015421d84390686004c122841b072e296467f83a2817f18941928055062a007421c843b07660d0c389855304ca07c4739858f0846276c0d680cb006202fa389c3b3003a0154426843b08720d0c3158cff086a0c9428183150f9a0a3c20d8e73035a312c5d983a28c4b015400e830d0c5516863f38560817f030c05f801a8b0f39cc481458585020a44138840b04850dc66798242864b015400e846b034218aa18ac3b319fe15b41628927052610ec21a88c905d60b9c0bc88a3115223540a7849d0e910c261e4808c81970a3c14882f880c7081440c405580aa007418a85ad0b2e018c09b8a5901ca0bac06089030a1239940d74063862a16b42cb852905aa276c065890305920b14175892704860394140806304e207c62ec8712819714246c24055803a0c5421b843b086a0ecc2eb85850b42161c2c1846b0e26041c09b8cff0366032c21688ab075203740528063064a01541298370835b0a3c1488bc680c72af403189c2819700742eb858508d606842d0856d062a165c1408e1918de189c2ad81f10bde2f1c1194055915e01dc47786c91cf100761d98cff087610e40d681370f8a0c2414c80cb035a041c312830900aa094c03b86491876007422f8273106220d463b862a906b094c03b8649187616842c38583054607f44e183a8906306b4312830900aa094c14c87c5026e117413888fd0ebd015621d81b30f8a20c4139843500a920c618482990f8a10ec21c81ad026e032e06587cc8c4b10ec0d681370366041c21a83248b471b1c1eb432593be0c9424e89e2864b262c1e483d90d8e267c38889e286131f1400e843b035a04dc0d9845f020e10d421683090c4a16842d1858711560de41408e190c4e1f9c120824711e6279c70c813708be389c4dc8901059a20c441a83251079240627589e491e7041c21d843511e601dc3208a4516f21c4454448f3820e10ec21a80770c9223bc61186c9115e39a47388a42915f28f403b864115022d9c388cbc517920f3c38848ab91562cfc4e58a2f166629dc59a8025029e096c5c948ab91560f2445789cf1336027460983d70cd319a436648af915e091c479861906e123ce0dc880903ce0784147802d046922be1e4840e9157261c5158a311466096c012889f878e219632580748c4b1f1421d8439035a04dc0d9845f020e10d442683430f9a09cc7354309835a00742c1845d06110d0e3f383430c4921361bc862a8f8b00740d6845f08ba1c4c2c183088a5b2c840a78a2c8627081416681ce86131cbc3c284210f2d07761bb8c8c819738b41a181b0803b10ec0d681b308ba240449382810196276c00e824304ca091c22f845d026e041c1d98cff01960c2413981dd0a5a262418989848a5b10ec296899d06262662296c43514ae275c4e08313859a1daa0eec27303ba10ec21a89c483bb1c4c13981dd062613b445189028627290c03b864918760a8c1028a2283bb1c4c273843b03ba0c4c59f8a6f115e009c48182cd00f213b43248a9b0d0a08140e7431383ba0c4c1e7840f8c9601da1c8c4ed12050c4e21d843515090776012871304e60774273843500f2192447786850d9239a459f8b1111e60b3448181cf09da081443241dd9b02213432780031a35032e2ce8597083100761d98cff00390156507809d1511007621d81ad026e06cc48089db0486249c1408271003a0774065828f08ba) (ReplayFast.packedGroup 6 0x361631f8bb6946f28dc4d54a9786f231f218fc28b048a303c2df831e8b2304bc08b8a968a170f3c34e43078b220c1a277c4ef0a16361256ec21d15b93d3e0298405072d3d360948b569e9704a459f4f4982522d22669c03519a53d1e217844a9e8b0ebc2254f438b921e627a0c28105653cfe1c784188b33165c2cc86289e7b31245e34f3b879221920fdc28503f53ce632886bb0e393cde5e38c8c9e6b14345f64f33824a1242798c2931ad112462e384909dcb0d5c0cb45d38fce174a0afc04301be00b46bf8edd1dca057a794c4a11dd536c62088db09afb3b7402780df1dca35f23f1c10b0fc63ca2797c271047d3cb61b481968fef14643fb4f29821636aa325c64b0e3d3c6616282c7048933ae7948cea8cf7055c33d8f188163036408a80b094cf130421a8a6682c3058404c45558aaa14ba795c66b19b919be66e866f189d3ca60078e3c9e4f23e45834f259cf63c8e6fa8714959f2b3c1e94f2184a217342a14f1f82c232822d0c2930372168278ec5cd0236113a78dc7e70f993c660ab8a4e984f12743c641f38086037c6be415f9c5e1c2c0af8c2703e607dc34d839681bf00b406f8ed09e2f2b3c2a146db8b9a1b6a474c8e91df53c563328daa92cf05244b38dca9e2714242ab466f828a19ba788c0d71dd916862d082449e1f0ff471a4ed384e61562704ce0912dd31ee1498c0f1da602620cacc7b03292b4e0198ad29e1b14341cb4f0b9c4e03ba62ac02f04c63152784c2510b9a31a60938c68952b16642cd8a949e0f10bc7564f058bce1582781c5ed097e18a2780c0a100352cde2588b3688bf00ac22f4eff87ae31cc151445f877e117a0f2c2c3058e15b42bc84fb03c93bf6110821305f13bae1ff8eea81df094407740fb818e03ea77dc1491ded3be62528c4498f7051463d4ef7821a23aa380c2510e0130460848c109ddf10c47774ef584e638ba36dc1970db6114a779c00b01693bc61df813512713bbe087844c81070efc041421586d2129c0c941e9842a07a265ec16919793bb608f81969dd705242198476869b0d1c1bd40fb869a03ec0b94ee9824e126c47e86db11d53b9e1b281929dcb010c0168c489dc7010c02783a69dc30a1c04b8347056929ae088811d025629aa0b5c04b02d53b7e2188119089d0a0e02682829dbb166c2ce804f072d3b6e1b9822905713b662cd83969daf049467e4ed5877a1532081c2c9058a040a769c1450bce11e2768c22100dd34f62228d3c9d9f04440394ecd8d920f6a215c59f08553b2e2b3857309fd342e6138d0a9d93167406682f89d8f143454e423385660ad4185823281c70304071431380520c4a667c10f199d36a60878da8930f0f344c34ec5878a1c0a6c1c4331b0501560888054978309645e04e6d877633fa38ec3cd0e3923ce00f88f28c33096c73640d184a6186200ec4cd0039014602880d0844b099411241b7805a06da237c3cd08dd3b0e1dd8080922305644884c4f822a313a34dc59d0d351e763ce877f04fb181c3cf427b84f609f45e34ec1877a316a75fc4c51d453af621d813308d93aee1b482a49d731b2475bc4b70b093ad621784769a03091c4d542bd85820af46804bd197a2155a759c01f13f93ac61e2884c9d5f001c339865901613ab625083ff079611da112c02d044a06e427a81e29d570f247274ea9896e364a334c6ed0cd2372a753c26716693a96015825f00f53a8e1dc83e0951f00d45474ea188ae0ed2376c3c70dd93a7e01a8d969b9704246e54e9d985e18fc3308dcc9b3304246cc453d99aa305422683af0a793a6e7138ba49d33266c31a4e9780b200240e54de384e6378a74ac6c10c7e26ca749cc170d96393a748c43509821c32747c03b0e293a3670d86449c3300ec32086b70e2902a622683c717d202a2707cdf711c134b62548e3702560fcc7074cdb8412386265ac0351a5903f607e8cda8e330eec18046ed894a0f5232dc14d079e126c21786ec8b6b0f24381437186e208fa2c9c65b08150cfe19f85b506321c642c948f5996a394238ac3cb0e29198e33188f49d1703340bc42d78606163416b461d8c3a0c3c5eb4e898b02169a743c5250aad2eee5dd81cc9d030d4c714499b879a266a660ccc10c8d33ae0ab867b19d539e613982409ceb0fcc3c146ed8dda11da738cc73054939be09280769cd70a8c17f82a49ccf2d1c12789e6810704d40414e65825e01da6c3c0271b0d398e1238c9c98430f2401a820b1841397e101824b054d239e3228c1711cd395e027801a9c7304a403c4e2d84922622713c2731a0d387e67c82449c37305c4d94503879e140a70cc0231901379e6f382a29bb30d844bb4d9581aa0d840cb429d853a064a58cc3631631310601d8c410d6932de0b08cb69b27035c0c74d8187fa0e5a568cad1089d1cd612f87348f130ffc3c44d6d9a120f720a5c03d0296022a669ccd300b5346e0218bd29a2700d44114d099b261b225ecc02317b12b760168adc97ab00ac5ea46ed8dda195c045405f80be1a440574cf9869e1582679c14501a6124c0d84c81879200d41eb8c419bee0172610c3d71bee31025f7c6b51bee265a5d9c6b517271b2c60b8822966b00ac5df4b198b960cc2375c4310dd52bd671c864e95df0efc076c135144902260a381930ce619c43328bc9011e02241d5800701d90556050815501fd2b9609388ea836f)) (q (ReplayFast.packedGroup 6 0x3dfc3208a85178a22f2023cd1b00860ecc03380df008d06660cc873a84f70edc13d85ae8bf7167c42f45af947e165e1fb831187e61e1213dc273109e079404883b70c8209ec147c0251682096c71c427b8c820794048827b18a6094c1408b1684f7096c73241e5876e0ee45b9839b16c202440f28a451afe2aec6428b791512051424a83cb07fe347a0f2cb7304e62bd45d240cb8e1a1902048c3b7077602444f040c3840215dc28a4091873e0e6c1dc83b7077627740488d7f190a278c6db84950f1102464f289e7076609cc4c580c30502079436086570122051406585cd13a1032e016888b111a0a4414780cb178e0b8c0d88c4b07ee1e742f0886083cb0ecc38e846f0bae278c28283fd0142155c61986550bce27a436b85c70b3e12ac30540c39116279444689e704e603a44dc831101220514061827b03c90c46275864f0ca2305435d871d0bae278c1fe82811866271c4f4824d199507964f281b1018631fc1b989e90b5e167c2558868818727944dc84eb138e081440c81ef062102861d980911156175a023c0c3008d019e0168c4900ce0792023c5fb005a323402381ef01423bf2065c291051e2f1c0658047014232322b8c14f10f5030e17b85710b2e030c6368324818f1adc2eb40a185c608bc0dc801b018e02840a081aa92030fcc58f452d8a5a29ca425c901137121261298c068f3b0fcc4f045fb868a0d440d8427d8f3a21242fd860304f917ee2fd884a9b432774020898a9b27379c0464d798782265a6b7c4a11b2534860908da099db053c66e8bc31bb933a671b812b1ef9339601d8e951d1d2c3676b81251b861b8c0008b0d1c1531960838e3e98173c8c1ea4bf3804a34c46058ece97831c546748eac97531b2c512cc170ed5275624e83d51bea1c724cec5d91af1265e0988a2491b300446c748c387e63a72387c66517921c3a45ec09d1cb522de0b4848c887f10f421f85ed0aa615442ab85d51bbd22c625887030d92335460a8f089153094c73786490c8e308c5f48ca9075e3cca44ec30d01c9222600f8da51079221e00f807889c7010c04c41f583ea138c28a4885828e37722a0cc650a8121ee1e783ff19da175a2b2c565049e092c5784565962e095457340c38aca3d6a060c0c10186024a43cc9d5022a267243bc29317991f9604a835101251efe23f83b48f7b0ef46b74777823201ca3b4c3bb07c112ce2598f2c8eb702d420f80ae8a03009c12c8bc1075a2192163c8d9058e390444542c78a02236401282c71e76228a163c2c5116e1c7c3228c1700e21da443f8031058e230c4cb82030eb51da60e280431afe38f446a88a91a42301a3adcf9b11711d3e1e48ba88e9b080c5f942c7858e0b2472b41038266040a34bc08d17921b1c72742c5858a0d7a2b6c7bf0d9107167d28f191f2e091c0e2856d113a15e671580011e7515b625b83dd1a1207160e28889110a0f242b6808f17921b1c34b456d910a051c4434501848e3e5a0e2ce41038a3e747d088b311b2230c1e2850111463394020808b117a195461d8f1901dd14060158043189107167d087a5038a0a6417382dd06f60ba411688bd0a02080c45883610ef1140616282c30e9a1d3c1908750838b0a6417382dd06f60ba411685790ada0b0c43b887910f609241b0875b038a1da43bb85470a011e9616285f08edb04247544185804206061058c4082fb06040c2817d0fc906063de81810f491da616282c30ed21db4193877c9f4b0b141638d60838b1d440e287689e3309cc78c4e41858e0b147204fa3875e11427d0cf51117138ee3648e3b0d8d073601481cc9f3f0efc6dd4895912a1b1c2da4f9d805632aa7a8c2c7058a3d4244acbc9178a1c3a443c145058a0b244428887029a041422088949bcb37943204ce5858a0b240a28147029a22a467288d48f0f17343c34f9b858e0b1413082429adb12dc6b64f9981aa1c8a655c2c7059232aa5c9c3c500762e4c3814e1b9c361b2a7cbc2c7058a090a081c43b02053e562798d409f27042c53c4f918ce2063a7c2c1271f0913de09089e085a30b4427b81e09f1f009c6f94f5f82463d7c03b439189e60e427c6c10b15051b3630886d50d993b367298ecc976700ec5d94f8b82d2025a7c4c5d90a9d382625b8e089a77008c69d4f87825a3e162e684529f07163416c4d3b92de096469d4f8191de1b2473d4d1f8866347c6984e498c8e12dc7244713985223bc36487129eff04ac6298f7d97d638fa7bdc8ef0d921bb27bcc1171eef009c2114f758d9a0f6a7b9cf5f00e93dc6014811f059a02ba062c0c508191c5e38b847a9edf096c12c8af0839b0b340e64f6d804a00a44dc4e55896e39525ddc129059a2eec03c4f3d84fe3522601c14301fd2e3632e868294fb044453e458f8ad6300a034c0691e790fd62c783f50aee13fa56cc3651719249e10e802d03722b6456e46a98b961aa210dc4ab0855084610d821105f11c3e0a3870f124d3dae21884509ed306d43164f67878a0f52549ca9306e13d9613085529ec7052450b4e0187723572197c3c51c01077e1af81b9062e154c0ef85c505960cba7b0c5cb08a53d7e47786c90d2d3ae64778eb89ebb09cc1594f5b8ae20fd27acc4e715b93d560a68ddc882310442eb437586921572142c2851ea90ac61ba82b09eaf0b0c16381de9eab0a2417c4f5384320aca7a8c2810489) (ReplayFast.packedGroup 6 0x3ed42a38f97001e15141da85b90b353ed627a802d074d166e1cb859b0b753d165bd8ce916e93c060fb8b9d0aad240e7cb89028a2b0bb428a8bd08b7316742dc8fb483f301240fc85149b0b3a3c6c286c09953305466a84af0b8e3d146544d19825226b2172c2df05c20b7417282e31a3101160228f00916f110445b42ad855a3eea157c30b055e0df27eec43508d9014e029839688bb082c05f434d822226b419bc109133d0c0e181837c85ff05bc1a641f78aae07dc2ae420f804e11720f5c33703d60bfc1074bc196e62f0457d45d18ba215327edc4af159e332a2c9c2450fce164a699c3bd1ce634ca7ecc4a91faf0f2460e4c1b9836361a64ac8ef19293f4e1e384a31fa53f5612988649fa7306c41e439187223452088c111025229e27e8c83d14e53f3e2cf84249f9b2c3c5364fbd85c60b7c0bb4d0384c606e46818c548a770ebc29d4499885e171c24c424184ce0a4c11f8241002e026407e8fbc8b1738cc2c54fcb85da0b7c11a4347868e05da7e4c3b90b4d3f1e1e4808b1bf616d270bccd51c2e113a6fec0011bf91c6609a87189abf008c6af40a9892e10bc0544f7597d23dd27e2c22b04be3d02601c44118053f0e23c82730bce15727e0c24d162d33ce67981c89f7f2a4c2a94fbd87820ed27ddc30b03de08b27dcc20b1901327e281814f0866327a058c8e10d2202c27dbc401072d3ed61f28a769f67093c55c4fb18b1a0b52681cd0303cd3a6e3f28172995f0ee42a8444b8d8e2f2474d432d885e32bc196844a88ef0f141ff849d08ed3ebe7d680749dc312a460e420d9c4a0832750c25918f13a6601a8be689030ee4751828b1c5e120234cc03b1d32017215dc4d3046e1362108c09500960acc770821083af0aec19c869903ad11862308ea08c270d4c2db8e290bbe36d42ee42cf8c2638a20ebc57f06560b3a067c0cf03ad2b660a28ad89b5302746d44fad933619027d5c5ed11f53ea632289f31d6b027405846a389363ad22e7c36305490c6618c86a30b9d192e1e2864a9f4f2f2418442f581b20bd27cec3c9156b007c43245bd890616f2559cab715662ad27c6cf8d13c13e6e1a485f689ef362c27b89ac97ff04845ff4d8b8256047456148bd804a362a17ac3c911790a0e17a82829f1b3e345614d8b825638dc6c580b681cf015c0734ab38936125c5594f9587821532622c49d18893e467ca8f91158604345414f95968229e40878ab89f23049c08d8a649efb04b459f4f6982522c5a7b3c3b30919300668d8a4294fb048c08b8a6490f3300443c812b14f921e6600887893b327640958b56902f3d9c40b8b469ecf172c2e48b72980304a40898c009eb704b43f74f53825604a45a04201871e0802733ce6704a2094c4e840b180420fcc0584f3382561b92796c43317e53c8e0848f19828e1c447c84f158792395277ccbc50ce235ba6e1c01f1b853bae0a6849b085e21ea76fc02718391eae21887ab1dbd3abe6fd83089b4705346d18eaf1add3b3e09a8d8e9a3f0f3468f45bb84ca0d7c0dc85510aa613e42788a930b7615ec22183b489030a541458a9d11ca025c2ae84810a9931b602083cd18d9169e2d38b9b0b021532526ce0d024a29326f8c02b00fd2bae7b4824492f30a04120442587fe127c2124955859a0012347c4b11be21c0a0e7c70b0d1e024a0e4c02300b100160e78005039117062e08370929b25345758955128925364a68b39040625e24a6c205041225325e0c4eb16e11b9e250843302920f2c7758bc10dce001c78a4e9d8d362b1a2bbc5770ae6111a2a0ccd5182a150274ace31056d2a960a6814715491a6e564840d89d62aa21cac69b00360e54067840c9ccb0bb416f822c912b0f2444a4e5b9bba37ec7b34e5791de39063648e3989520f72709c55d0aae07dc28a4e098ca21aec7474bc39aea2f0c2814df59ac638fa6d3c09d086200846d34dcd9c1a19144f98c1701aa04741f98dcc84f7048413d45af807616ba2d9c14d1add0416122801902090c161a7824485870b0c18282f8867b0cf42d94de79b2e37ec3764bdb80462f6a49fc93f1893080c4aac20b15fd24fe4aa8205127d299e0a48c48933b0ef44ce4a37852628da234c17b1df10f9e2608468837713c40dd42d184460b420b1c16314cd032606483e680bf008402f4dcd804237326efc0d51a41370e05d8e0c9b4f0fcc5c78db301612e3e2548b8e8e6f008425480d90e6d369631a89b29abf0f147044469886a11a2208c6b70821356671383089a3f01042f68c6d8aba155c13985051ab131ae1398bcc93ab0f244ea4c0b879600ec24e8c0a98970a5414b8d0a9893372c252810901aa369a60ccc191d5531060128f3a97bb092c4324bb78002001c50ac12114292cd67138e228e1f1b2438786c695eb13b47ca41bb837631aa507c3bf026e24e2461c2030e8522f61eb8df7176d22ae7138e2a913b2f4c025828b1dc23d4a424cbd3009e357a392c0f9048519560118a0e8c872f4c14a8e128c17080c62045af878a1c9213dc0210952036446141e58aae2f442de41af84c62cd20d5c25f17ba26aa0ccc0410c85024661e8293002e0ed404b80fd0489019e0d5889d035d011e1ef839b008e0edc2cb8b5a808f0794048839f07720edc1dd827b1afe2aec6428d1b028a011c58f8b6f10922a0a023c3f7028a346c6bf83f30256066402380d118a6))) (q (q (ReplayFast.packedGroup 6 0x30bc11b895d1eaa370447e4c2f8bc220ba330cb47024e0b3425883f301ae30bc3308002937f02f44c88b931ad226fa64cc5cd193135a66b489249b3b2a744a44d69817a37844a48c03878a2a764588950937f02f44c88b9312c1264605e8991017a357c4ad49919766251248acde11259158e2b189151322346c723898b1b4202f44c38eab112a3f1c4f186c7133e05145e48ba504e6352400c8c029323158c48a8991017a243c6af89b8932302f44df899115fd26fe1e0826d0aa2154c2c481c509ba02f42768849172625744c389249323357c4af49158ac6245472389e0922b158c05e8d69137e2454011896f0c6a1adc7588505153a266c4c84d69817a2dc41e0826d0aa615442c481c509da212457d895b1b5a2dba424ce3317c513761e0826d09ba212268cc4e717c9158e05e85631b3a35a41e287030d8e1a7c35b84b11c3634644f14e1b885e0ffc23a83850bce3fd268cc3c50e061b1c4cd898b008634646e4899e9a330f1438186c71336262c4e3810f1c3632ec4f449b7921a2c5c68c89b69ad335a44e34d9d817a36741e287030d8e3bcc4cd8f2f99a228b2779c3c50e061b4458486c7096239e4668899b1469367605e83c50e061b1c4cd8d9d15ce357c4a44d9d878a1c0c3658c171ab62f6c12089248ac7278405e8563096e0f0458f8b4119a228fc6ce89871f222f7c5b745638ac602f2749c2cd07e6035c0014e7986c23c425f2c3c117c9183e0cb81930842051430785e71ecd1fc61b087f09ca737dc1ee4e1b89620da438186d116123f8c0c94be39ce62f8c1da4d9d9f6a2dbc5ef8a83110a051c6ce4d69921e34644dc4d5b972625022b1c95b163e2bec5ed863d0c6a30ec35b8eb10a0a2d04101836104920a84139855a867b158c19e4d199d8a37dc5ed4c1184920b342e58334981309cc75d40bd817a2afa4edcbe9095d1a8624e8c1c8be73f84755438d828a09cc1c645c38be6170a07ec043076a0a4c62180fd200902f635080bd13b62c3c5548af58f6e38924edc0bd15623ecc32540bd817a26b2350c0bd0d422b2455c8b0f135a276c5584a7d80ee356c32049db9f660f144ed8ac3077a0ed421d8a7d081d276e7d9812f0f8701dc47786c9078a393a350c0bd18221a844d6893715522ae468c8d1b1eee3eb450c46d584e635a423746a1817a2ac44d68aa90d371edc6c344e5877a0ed436a8af50ad214244ed84e48c8711bc3f385050ac102f655f869b017917063e18d26817b2afc321802b017a371c5618ab91592173412f8b0f1552095c3788ac704563d0205ecabf156230243508ac31572170453280bd1591170655c811b0b81302669286428de31ad42758f168ae310cc2b8469b877e1a8466489d51589136e1e2815182a20f5a17ec3171cf105463648cd5171d02f62e68ff300820f241eb80bd1c561b241398c150a86341c34d40eb88963aaa05ec3c907ae1b1c5e48ddd0d6e175c05e846f174a09d41a086c9182a3fcc0758ac90b9a150c26d86f105fa27540a846a18d42286244ecbc90d8e3aaa379c7110d8d170655c8ac90b9a10c4208c6b50d921b1c66a84510822113a121c5c1048519ae27582050cd51a866688643982224da2dfc42f092e3dd4227431f87d229da10cc28b012e2f4c00b8e7f048a012c10c8c83063e0adc2df81690c863e6a336c6dd13e6000a1d8c6c70d6e0ec2045c03b086a328425f808b1865141e011803b0d8e061c0f6c6c703da1adc2ca8eb0811705141fe808b181238d226ece7311390ec66b28eb085b72a7473985090da907b6011803b078a1b2436386cb17921adc60b8ba51bba3ac471a805d03da0d0405e820705b61a8433686f30a0e13741d88e53086205421a4c3490c2e38a2708c4351c2134d61b182a6986b3a3c5624c1193422afa2d7c021095203642d74acf9d262f6a4d0c03b1c361ad23d4c12f13411b5657a8d348d27173429f8463159d19ae2a1800506560a9a316c2931886005c79742c18daa1a4a15fcce51225061e15f82c10c59060e2ec83bd1ec905fe4f98ef282fb05f40c3818302fe1ea205bc431186902ce3358c1081530fcc0544003816e000c0594ccf80820f3466780031795401e6da834e8a331e5428c8796921334b44845005848a400e0fa855aa0030edc1da4aed841608245764d71847e20246b84fff930e2bf27fecd1b16353fee1318af89ff33f04573825115e13f0612b8fc09fef048c12d80768b470f1438685a28c730b8c31c4a9382622a4a7fac5050aad343e2db85811a1d3fce1288ac89fe3015c1d34f4f93a217344f04bbb80522eea175c2eb1e9d369e08a8da69e530f2c7944d238bf23fc20efc0131a4501a613281de80cb0194034443f876610fa5ddc25517753d3e1718f4e9fe30f445d6492784ba249a4b3c10912cd0c4e124831286eb053c5324345868a0dd27f7cab1021229ca7f6c10b14e53fae58b895104062bc27f4cfe9162e0da455c4fe986c60d9455845658aca27444e3824913713f9e7148a690a4e2f4256bcad711d53f9676286cb1a27305c6894fe3828a310a7f0c99b0d8d3f7e0fe80d300dd3eee67b8e229aeb162427d46679aea199c38e4dc5930e27b2213cdc5084d3d86477820e971f10c408a8b8e8b270a042c944af895e3d827dac3cb008205340458d9d9b3a23aa0d6c3b9035916e61dc8cfe85930b240518a768b37) (ReplayFast.packedGroup 6 0x366c2e08bc90d8e326c6da87bd12fd0d6e0788b251a4a0c640788b2501e20cf44a48db513090c6619e8383017a04dc1df830101e2104459240f181e20d6c53c40f1867a13ec29883c507ae1b3c61d86c7179203c418c86d116120e0c05e83bf021222141ad8a351be2091c25b8ef286b70f1429883d7070613ec05e86cf18763c2c0784319870602f4785844a81e313ec1c1807101da0f1429883d70d9e30ec364867f182a14d405e833d1abe0f141eb86cf0c6230ec364867f0cca3054224809d021219a42b3824d09d608145dc86f11c5a001428f82a7075e14cc2bf860706b60c640784567999a2bf2298c5310ace204401d84fb070602f4411863b19be24122b3c53109f6015c1e8838300e203b428b83a48a6314c44988d25151114c619e84fb070602f43348531199a2de2298cd251b6a257227dc33d026e29641df84fb12722b3a27dc9a1067a296427d8a1b124913ee1e283d70d8e1adc5e480411bba175c693814507fa296c4ae44db8a2e0f441c183a488230cf409b83ef877e363c13380131f7d0dc62398faa867b02a419e8d69137d0cf605489a112b50af66e3801304da3efa054c41101520e0c1b880bd17fe0af4316813d1d490af61e287030d92199466a84b1086222546f58eef057a113c2d8857d1bc229144528cdd189e0fbc64c853106790dc620880a909b62a2412f821f14da1d6453c421f84d200bc0dc83710ace15cc68184fb043e33c476d82d48eb3095c2e682cd0eb23e0c3b249998502329a208c0a904da0f044cc8dc6815302a426d88f9166a284a054c0a90821141e58b8fc118e502a605486b50d921b3c60a867f1876141c26d8d5e9acf13ac29ec3f30a79357e5448a6d049a19ac53c4507815234940c284db126102a60548411878a054453940a980e20e0c075841109b62b3c054812d14f102a65098d7f01522a12208c4db0a0e0f1454483d70d9229e460a812d0b9a1c041d78410959f24c43058a6c8a0f3494038838301d605ec567895f0a0e2bfa639c5cd0de11bce37983da985f0f043e44baf83723efa2e0c0410b812b3e1208ace9757099c0ef8fbe959f2eac567496d826225b2567c3c5124a28b45678a229757099c39b8baa8a0f0f1428383d6975714d416383c10aa2154c27684f31092257424b842f07b61b244a8812d1c2d2a8e5788bd9124528266bf8b6e9353205c5ba490d98e632ca482c9a9168d20a64b08a8914ce2de2225cbb312a103ae29d80bd0896026407589e510522c3c4824829844a279a29dc53b017a112c7f08ec48a7702f422583c50e06026458780bd013203ac225853b078a20a448588b1121920a63658c17105202f2482c3c5138e22c44e8453b8d96305c04c80eb017a14ec04c80eb13ce34dc04c444b81322784075c90501d62c3c48280bd0896282447c8a2c94130f1445888f91469241659a8904935312dc73c490591f228fa225c0bd120a26a41e2844b0e0526a64d48baf078201046f38bab17be347c5518bb1028e12ec72d49a993822dca482c8f914862704522447b9eb211ea316cbb3126114ee4148904897f049c6ec447b8b9a14ec64c438587822dca04cc0ed013202f425b83c507aa1b1c4cd898a813302f404c80ed135212fc25b83c507aa1b1c34f86b70a6a26e44f18d5f07fe243c1c28d1b0a0a0a4c3168561028a179c23d44bf817a12dc1e283d50da22c243678c3b1372357c4878d1b138e093425f8c2f13d112fe25f878c9353359c50483bd076a36d421d8a070cd226a26b3c1c509ca279a617c3691d7609cc271814502d20d340c944e59ce613923b6ce7913a103b604c80bd199a03b47ff89871d6e1b243638659179222146ee8a85028a04d42f2809b01ae3dc45a140ed999a02f461783bf078a12dc1ea86c70da21a7c5848d670eda3ca46fd80ed142537ee1df80908edb29045778c85150a05143b64d67896e0f141ea86c70d3e357c1df895d1e52316c4984c2f999a02f41e28afd096e0f5436386b70d3e3a3c794894115de29b24dbcf75128126d66e08960930b29cc5338b209237372c49849179482299c50946618cc23ada483c36112cd182e011860a8cc337ec44245638fe22c9c1b28b168a8318dc32c80028923394c6514099813217cc7aa43b184ae17340938540820b37745d2814504e6041204cc5630cc2262c1e885630cc20f0c04c80bd1eaa12c41e2804307b21b243638cd50d3e0ed4621842d028a3ab44f18dc9171e267a04cc0bd0ac6198404c89051abe261204cc0bd1eaa12c461785630cc20f144db89b505160ec438186c90d8e1adc34f8491120e026448b842f0e2a00cc63d4099851605a404c80331acd124666a810f08623ca42488917046e246a4dbc3c5053222c44db43b187623b124dac90b1abe26d27aac5630cc22782617c5630cc2279a4c8cbdf168519863308c2f078a02f44c88aff1f6a2d124c8c661017a30bc4c88d691ea93ed612b8c698b9a12c438186c919aa30546344f559eaa33447e28a2c9eeb288c68d8ae69eab0f144588cd114693d065a18dc914693bce0158043195a3214139814505463f7c0c74eb1878a22c45784661985e02f43308b009b83291468d8b24985f35a46174be388e62f8a6b4cfe10d6930be4df89909807002c0e649bf99a228fa4c8c0bd132226fc7f2894112c202f4601894904be0a044a882570b9a)) (q (ReplayFast.packedGroup 6 0x34e20c3c0b9004e087c1e28187096e0e241ea82550d9223bc7058b40830f0e0c05e818703fe34b451f4187830e182c2e94187804e0a641e289b5030e096468d8c3f183907fe79e827f1961061e14c8fa1124a220c69c40b981720e0c28340b98172009c10f818704aa2d120c3cfaf07a20e0c60083a48173170410f82db0532061c05c8255077a27546648b42830f009c1e28faf048e09544a8822b0c5a0acc5a482731c4222ba05cc041004e01d41a18d4d0c82081c0ff8bc90d6e061c5d28ddd08de0d0405c859504ed0b6e10f82991f42170416d84768c5b0de42ec84cd1f1237fc27e862a88ef009c51a825508ee36d4520460b9bda302c12c8de916f1174e52282591bd9170601383c510ca096412a8b468acf1334613453d813a170229dc5d3181d0e261e28f72869729146bf8b78843f01a41e2821f06962b9c5918389163e16c457a8b2487132b9c01384a90a790d2e10f83c507060d2c1c480271a52092c2b3853b08ee3f5460e84b7017a35fc5bb85b116f114ee1e2895f0b623f5429d4567843e0e241258d29004e0d2c1e2856708ee30742548a0918bd159e1e28ee112b50e2610f834b078a2bfc1c485b101da2c021c4c3c507062bec25483d50d921b1c47786b70d3e159c70d8afd1afe02f470580011e620e222b3cafb095201a41e2856712810d2e10f834b078a288c2f9c02717b911de1e286a0843f0d2c03483c5070602644c5821f121e0f5c55d8d7f190a1b1c4cf89e3028a1a7c21984768b6314d416384e48b473c3c54f458b8d9215fe1f98ca88afb1a7c63d4567803e14f62b28c1c8a772c04694896089b70f1400f8fd486970d2c03484db0a7614f457380270aca3eba29ec38313aa14f405e85671d6e1b2436388ef1792361c4428b0114da0ef45ef4567878a2bf4013824b1ee514f629e84350982168a29ec9d50d362bf229dc4db01a2192a298ce550179141e38980bc89f7094c32544db86960e0c04c847b80d20f144ea83d713c63a4436344119b6a278a1c6cdb515f90d2e1c6834b163e2bec1f3c02704963eba1c6cd2d069501562188055013a0c5c57540f1888a03c21a5c0690be6278219ec04117921adc046838d1bb90c7600f83c517de1ad443286c70536213a18cc253081d087e03489b90c16271a076c0251fa9001e0038f7080d301a46e780ec830b24344c440a999262f6a034c319161e0cf4034831900e20e0c05480eb09f62c7c51f8185063a256a054c33d0262322c18c406986320f141c1821f00d209a46718e47043a02a41a58131017a1c0c3638bc9053237040208f5d01190d2e10f80690632338c1c180a9026202f41e287030d92305466a84b11a362cd423d8a3480d302a41f3821f06320b1c1c18411017a0f1438186c916a62cd401781b9063a011451a8a45145a229c08f8361078214ac1af834b1dfa01a2208cceb1af217cc52243e7843e0c641c183e7017a02a41e28b35063a28d44588a2c863b06e40178043191617c407a801a843f0c641c1831d043e104405e8b93185e2582208c31919c604c419e421f863a0c6459a8383043e02f45c98de11249087e29a8ce30262087a18ec31900e20e0c20884db0a7613ec47c831c89f72cd418c44db89b6104418c80a919d604c46c88a4489b70c6405484110262364402083c51a0e09cc046865117921aec36385d707aa0f6c1fe84931c862de2208c3c507060f9c05e8b931b390f9e18c80a90262322a18ec81106390c6618c8d69147e334426d8d6901da01c41c180eb19d628fc18ccd69078a0e0c18c83e709f6145c20880bd09621c0c36486cb182e2f646f089251c8e102452283b1876228d2208c3e7063235a420844fb87ce0c646b4807107061044075444b87e61cea208c0ed026236346758a4501da33ac0988a3504ae04b439a43e7863235a4076838307ce02f45118d1b1ab50f9e6758a22863335a407683c507060f9c20884db089602f4381831909f6349459244fb8d9e30ec1028e2d1a4a2d1a18cc3190a0d112e28b8ceb026235e407484090e7e04b451a44118822112c6928b008897104402b80ed0706288c67580bd1d6226da208c0ed0706288c6758d5b01790f9e6b480ed00e20e0c075813119d628d41adc12d0e810c76519818512590c6627584b10d6a1b2412681210a7907360988cc481e30c7408240ed867a0efc07687c901e103b60768319039a37e453641cd839a03c218cc0f101da0cf41df8dbb1261073619e83bf00e20e0c345809881e303b40788a7281db03b45d9835a81db10441f3835b06320cf458783bf1b7605ec1c1807101da1ad43658c170d9219fc60a8de104be2a8c490809d021200a412b84eb177207341d7800913311046078835b0cd20f9c19e83bf1992253c6688a3087cf19841adc33d077e0e0c05e813706020d6c19e8383017a03c41f38b21196e28b21f3c33d070602f452c80f119ca25221adc3e7013a0e0c05e83190a6a03c419e83c5162e0d6c08985c116410f9e19e8383017a2964078894886b704dc1df83e70116162c4d74319867a0efc1ad8dbb067a0c64208844b06b60f1448a803b104618d460b86b70d9638d464d83fd17023844414444b821202744428d9b0b8219445e4897d0d761b1c2eb8c9b07fa38444c0441186b609b47238319058e0cf42088e47067a13746da891712491046084809d110a) (ReplayFast.packedGroup 6 0xaf61e08d8d02620af20f6c9591582377c5b340fb81f6061e0348b1c81f701a45b2806916d203ec03481ed063a061c1f38af8830f01a40c341ed81f6010403483c110222be41028b3f04920b045b68d1f16ce33b44c3871d15022b0436089970c7e2f9c4ac4187967e093c0978a7c81f701a45b48069147a14d40c3838301f607b403484f081f70e0c29a818700d234dc0f68b6500d22be41028d870c92191c61d8cdf09f62b0425680fb167d13ee55d8c851502051437544f190422562270cecb0aee111c2b584fe89bb1854714447b8bce31b2160c3630b9612ac2cf8d3505821842207c205025a34d41b18b551821061e23d8a45030e13747238383074d061e23d8a4308f628b426e826708f613742078ea709c2061c23d82311446081440344e184de205226ec47b1315136e6c48cdc890324fc58b43e99c66177a052c3e9014911ee1c18cd1074d0cbe1fb879d0e750c7603489de84230b7417482351ead061e123818704220c74522824707060cbc1e085510aa6162427f84df081e3c04751855b0c2a184a207c06914790cbe1238069131e0ee46578d730aa50c76034831d13ce2f4c0078bbf16d508461088069131624bc51e421180d20c74108892f16d5084614588991136084218ec29900d212047d084dd13bd0bd667289ce830f061c17a8a2d1446092451a42f5848e0cbc17a831d13cd0cbe03489df04822daa18ec3bb11210bd612383b9195e154c2c484ff09c20d620c3c24700d2398c51e8815131506061768b9d17a103ae12d871e8117096c1298b1680d303ac045818700d2136c3db8c7904b62c3c58b406981d6061c00f832f05ea061c0758c31058e3da40c380eb18f2007c18e808b00d20604733824f168a23046aa418785ea061c4a48951030e103c4b080eb078a04a418c440f881e03ac0458cf70af2061c27d80ea881f022c5878187081e258423d8948881f061c18e80eb01160f141de888310fe0ed421c8437087629dc4988d2b129225442788117081d13c61278d3712450c760458b0f09e214c42af80eb063a2c7a2afc0eb1e6614c60c3895b09e2061c0458531161e2522298c0eb030e04ac1e2853106322582298c18701d6022c2958273174a193c477807709f7093c4a844f185ea061c075808b09e228fc27d8d3716e513c6075812b09e2061c075894912b6254412787c289f72c7c26d895a89e31b94075418785ea061a1f8cc1900e5061e1f880eb1ed2061c23dc4fb01d50fc623d83f089c71724310447b81d600947d6807287e3022c0c380eb078a0e0c18c88b9145a22ec0f98530830f0bd40c3434182563d320c3c0eb01160d0435a86c911de061c71182731012091c38f418791b62c9416380eb01160f141c18a4503e602f40c38b468683022c7dd80eb01161eec0948d371469061e1278f5e81f72b941b08145194a0a82075c0eb030e01a407d80411bce278a07dc06901d60d040c3898b02f6022c5d980fa81d735a40458b0f078a11ec03489c707ae1b4458486cf1876262c075818702f601a435889d11766047c48783f1028a3184475447b868201a44f340fb81f6243a1f8cca109c630244f4434186820104075818700d2379c20843a589f213c4699434180d2022c0c380eb1b6a0f141eb86c90cca0d047608dcb1a6e260a1a0cd37132503ae0c3838302f603ac0b6c51704ed03ee68d8043005a06e46428c9d003603ec0b6428582c60de42cc8e1119423c0c0ae85a5050a3b242878e1c85eb2c3c045418785ea061c1c1847b01790bd61a08187070602f435a86c70d6e0bd474783a486830e0c05e808b00d20d0213bc3d10741061e045806907a2061c02083f10a6a0f0c4ea827714021ad471586c704e6318c5ef86b70c8509de0c383f11d561b1c35b846f0a0a2f245d2827307a201a429a83c3010a022c13b855f08e617d46318bdf08150fc603489e1030e3aac3638bc9174a09cc04580690a56279a0c3c06913c201a41e881870a6a0f140458383017a0d0401d8f250786393c36382f513c61adc426850517be16821a0c3f11315061e03489e7030e0d042d789e08683022c11283408a0f125c7a3447789ce3c821f8c88b111a07cc48743ed88623c721d2c069078a1b1c35b85a313c5027e1f883ed013d0e361f2840687132f444e28556868301a448742f580d2262a0dfc01f05e902e61de828104c2357411f85530f7a16240fa81bf01710b6e364821f91de2fd20f6c2470526400c1ac408b8116145c0c3c3d107060e8205cc28112f2212467c409984c226ac0fa8bec811701a41e28383043e02e404c817b030e0b6c57f88970682022c5018e4f03da37a44ca408b86820b6c0c383830172026410f8069078a10d42608de9132a1c3404586c7115e282a1a0c0b900d20b6c1a08a06852f1c145e98297052a055c00b859285b70b6c0c3803b1336369216dc21f070602e404c806905b6262a1a0cc0b030d0b6e14c8fa1111a34e213bc069131627544f1422b850234720c3c21f05320e0c05c80991f4201a40c38d1b10ea34e448c4187870602e404c821f00d2262c23d89e11d561b1c35b8d6508dd02e605c818703ff34b457d4187843e02e40c381ff16020e3405c821f13aa061a0ffcf6f004a3eba0c3c299144626dc6f68f6f03fe2c0205cc0b9030e34b45b841878172061c69680271f5e09545a04207952a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e06381bd1d8210442538a23146a284c5238c951ef110464c580c786ea06f4063839d0821129e00e8c2a882310446da85650792129c7b6889e894f2c842f98afc882315944dc89e513a2271c1028411093a0f743678c3b185634d400e89e882f336d4760839d0716345426685d906f205e431582e3074b160c2d641799a2a13342ec8379051218ac0bc8583070231fa0ffc273028a3a0a0dec1bd03fe15941d283f1947e288c51a8e57041d0e961e483a515f617cc58f43a5983201d403b8027025e2bc20ffc2b503fe28fc5118a35148e04bc1f8820e83ff00941d281fe87e30fcc4ed8646874b0f241d28b4104aa21921d2c12b07e106f60638375073a06f4196898b1372271c4f289e10aca27444cf83c9040a046c3798e4f13c61b3c11b8c3b1a1906f60de8911065b26e44e389e513c215944e8840f13d106f64dc89c713ca27842b289d113c639ec10284970d921b3c66a8c3b054e1e7419640c786ea031c7398535058e0a0413089ab12f2320c15982bf056a00640de834f044e2f1c0ac8050871709844bc834f19050ad61bc828104c20ad21c1c36d15d2093c579437580262d64115c0130456277451d8af706de2c6a115c22b01310db612a836c86df0f242f9436d84962c5a18ec2551dc108be02187e505c603041178c8c85130a242f7836f1d290afe144836d05690af63648cd50a0d0ac621f83b484df3b2c0c085f71e0108a609683e682ff0b341078bbb02fe191210ac029059a0c4c5c680b483e7046c60941038782099c07e8131010103f61e08baa81f704b41b185cb16961abc608401380262c3c00982991f420e0c07e80b901f503f607e83c1002609b42a985510b120a647d084ed1092391c034810301fa0af400940fd80262c3c07e410395822be44ac8dad16cd03f618e810300d207cc07d80fd00260a647d08a3d042a05a41308a36842b0a041308d49047a25e400b81bd181e310c1a7896b04520ac20f9c10300d22cfc0f9812f16c907ce0348af900d22cfc7d68f76820b129c77341039d8203f6063801280ab190402a40c784c202c64bc87e71905015603c802715f1004e0098055138203ec017826f01060f045d740558c26031c03480b1077a015462d89a280ab01a406380b100aa26c44fc888f1396004c0a48dcb02122f1433883a506e90156063806900aa27e2078c11b134502fe2f5862280ab031c03482bf018e01a4009888f112607cc295898e8027015400980c700d202fc4e58241145d02fe1de80c7002602fc0788cc900d209042d740f1877a01a44c789bd1226223c01184e5199227ec4fc838b079618d435b8f31109902fe00980c71a4a01a41c1898f111e13941de80fc80270ef406380690026272c6648b33017e1654672894a817f01a400980c71396028e1de8baa80270f341de80c700d2004c5ef80a301e225c458889f90046080c09a80bf028a23642f240f180d203c409a8267185a17940a28f391bb903c64de89130046080c7478ce71971028e1de8bdf00d21884051859500d2261c4d840a3877a01a44cb89bd077a265c0348133087626744ff8041167e092405189fb040a34d438a86b70d19028e03483bd132e224c099843b133a040c38e86c10cae37745d280f1020a05141399007149e156405185090af630142ed854c80270ef406380690c5a190c6648013042a25c454c8d9b15b508560348b3f077a33240428171030e377413386530f7a1d1466f821480270ef4063862d0c8633240348137002625c45888023040632e431a8bc90ba5004e06383bd0c8604dc02083cd1b1e004c6e982731e720232321c069134613ec66489f88c5b031c6928069134613ec6da89f88c4327e42cac02b1d9d08561248a6f155a2c54086821486eb08544ff4187829a0dd2063c59500d228f40c3861300d2031c1278b3e818f01a459f8621018e0ffc5b346218c822e5a27dc04109f516566688594874b0e9468a46139b6a01522cac0690b2a2c72308c1190f551656034859512b117d666083348b2b00ec6a880690bea165403485f500aa250c1de8929199225c4295c52b0e3a09cc6ab460b97ae0b7c71445f580aa0ef40348ce519922d9a2cacd37128515ae5608d9716cd0b66292841880ab01a45b28069163a01a416c80b11c6e19045e48ba5025609cc32486ad004a0104038852b15f2092c02a8a81167e10f42988069088224440828b6d062e2c6221ec1430e810b6616c843d016114c66748b66887b38dc3228c1700d221544ac42d9816238dc3208bc500d228f416c866f15010b660348abb1582010c71b86410d3e37245b383cb085e126c63d40b180d22d9405880690a620c7458e806905b210f45b38ced150110f61e080fb00d211cc73983b5087a165216cc0fb07822704020806917be15ac0f6813104ce2f942798b3f05b204b43d145d3974a09cc6e985a38026363a298cd25063902c60348b6500d214c42d185d30bea09045178a27125202c450b45f58ba6168c2988069139626f448989a30163080c04e80b08ba701a42e0ccd1147915e623983b5087a15e22d1c5a3063916be4948ce514a9168e1e080fb00d20ed47398443088a16564648579980a2f922b5c06912863394588455f8afa1b62298c0fb00d227044ef44fb9e72349a278c0271795003604e8c4f192200321f3cdf50e3903ee07d83830131) (ReplayFast.packedGroup 6 0x36d4158820918f20aec11988ef0792139c3648d15191e2972160cdb516ed0aee0118864856b092c59142b389ce08cc1018b228563092c590426183060ef404840559b6a0152119cd471a99060e00c8183046624244a2423383062bec0c189b90466060c0098af68467060c1308a5304662bfc5738c21144509860c18b99003e12a451183c91d56307436386cb048e2f2460b874f1bc632e2119cbcd04e6288c44e874e83070064158895b05620984013818305760f1c1598517041217cc15a80351972353431a824717921d3c139855b0a262c7c00c8232856b098415d83c70be60ac458f82b1056a060a159c2bb04c20ac40c182b3093a0b02159c2bb04c20ac40c18a3f056621dc1e380271672092c35042bb84c20ac40c182bb19b62dbc01a8d51163e0b0417e850d0aae17b461c42fd896a321c5d842c18792009c2c28c1d0d8e09545e4874f04e62f345ab42bb83060ac45298a3e856b2e6451f42b3947e3b1c5b842b19a5a0982150c11908621bba130c9e104c2294c0c14261830609844c583c9006a336c4f28bcd04e61a5a130c019121d05e61e48bc90d3e05e2117c11b0e21064e1e48e4f1bee330a0c1c01316b6004c69689dc820b010c68d8295045e3a6c049401999a20062044c57d0d8d0066692801880ab060c1c54019811200646da8054803300640448ec1020a2a0408589de80ab041457c8105147a02247608105167e2a044ef8b6704aa1c4402a4099890e1582044c019020a02641ce82b10782391c1da8b1d16d22be451e8b65085a08140c98a81167e043c1ce8b69040a09241b0826116ce12b4160808915562db2130c10f028e0f3c24d82611df5064e7238b1d07822f7c59f8b67024e09241b0814d079e126c0c986790ce230ec34f8fc305410ac60828af9020a2d9400c89df167e0b341f980d7117905fe01383f302fd01463238be919be190434f8125029a0f3c0288ed68033041400c8ac084c319cc338866517923972115c147029a29c2082cd25020905e67e18e82820b05e46da822b020a006450c8a23148228d401383c7094a06f2115c98b020b05e46da8179020a0984115429d84963f5a130cec104c20f2457e8a6d029a1bb40858e3a84c33b0475c8027041e3e4c039410582f236d40bc822b1d820cdc760899f13c627440a384a50e2219c477b8105138e060c4f4422b82f236d400c81791d8208ac1308a65155e061c7964261845605e4760801914ca04441e485f3004e01cc32088ef0e221b2455b8c8f03062b8a115c019135905e6115817907e108ae4c5817984c20f241158b4113c22bec12a8178845708ac130829d0566049425883c91d560ac46f988950d921b3c3688273004e29b466a86d7161208dc5788bdf16060d9430784ae8567006415d827305630f247558df30d8e00047d3429d8132098411583c9073a274475581270d8e1b443878bc91612267c220829d05621014200820117be0acc7b385ed17da0cb2159c145090e3b4c74142b19866122c56c89e8853b098475586c717921b2432c8019057609cc5db830884570a7413083c908d227845a0822b15f50a76158826107920a740928afd1d56053471d42b184c20f247c7829d84c20f2475586c90d8e1b4466a869f161227444f18127029a014467e4261879200645618019155226b4013831d157108ae01381bd84aa307204cc099030b004c5ac4099802628ec00c822b078214d416380990026099c5f2855309e613b45f18af70b8a00ac05e8e4700262c6c6c7810704ce2d7425b814d167a09241b088eb0ce619c45a98bc906620bf474140c78026277204cc0190026031c5828013170e02641e08e4704ce004c5948205159a2cfc1248361030a36d43de8b8509ae0dfc546418580262b345948b3f06c2237c46e8a49170612b41608b8b05622e1426982608133004c5668b87149227ac0138099165208141258b3f00260d8409180790c92191c61d8cdf1a6a0a845c58273046e2e140a688fe818f026400c80bd0026031c57484b707ba1b445848e7915e5031e0098a3b0132006405e8013018e2cbc0c289f10782099c0098b2f16a209240de4261904e053413c87fa830b12dc1e48c1a818f006405e8099002606140158d8f018e041c13383c1017a004c0de8249096e0f7436386d117922c241308a7b028e0a747414261878216cc4c841bd817a06f46da87bd06fe12dc2b184d7104d06f605e8535058e004c0de8bdf04c20ac41bf84b70ac61364413426191c6225445641bd89a611a441640c7820e031c6da8135165a19a453a40c7896e0f0406383dd17be1b445968b090b65061600c80bd0132004c0c28383139209244e94185879206f410285f3030a274a0dec3c9139205e625b8ede818f2cac44a8a7480a336c435140199a4a0dd400c8ec1018e0e7402884a7167e2be44ef8b6915022db458e8565004e045c1b182050df601e2028c37502f200660638a3d018e0dd41ce81bd00322cfc57c8b69163a2d942b2840f16d9006614c8fa11ce60a04130897919062fb41c58d4905660afc3f3851302b200641138bc700a106f61ba839d018e2cfc15a89df1ce62be45b48b1d16ca23242b28d87040a04bc32486410c8e30ec5f481bd15021c445b384c7046e17b4139855703ee0a842888357052219dc7188bc70b8a175442487ab0a961ed20dec9110a61)) (q (ReplayFast.packedGroup 6 0x3b425744db846203a45b4806315f112be06089df19d22d92253c959147a3a7c56044699f0231e221ec0d901ae24f2210c2510cd5104610284eb001200040e540ed81da0302207cdb7039d102e1e3840585b60f62076c3c701d9100e09685be880303544b343918416350c443438b804209821c2c4db1d6904be0978abd0f51018e275806287070534774421f843e1ae21baceb51b6638fa08cc119188d0dbe70c8bf685ef047c6b740e39f7a038a060cb2116f2030417b8b6706ea2ddc1b7840100d2294c5ae437581822d9c03482f706ea2dda1b7c3830709030617b80c116f20e445a1825104c61d8a0afc38b16ed03065bc8b6706de100c0348b5d13c6094c46a80c118822902060c15f01821d8a201c2f7072303a41c88b7686df2de41b78ac4880329044ae83f19c4e37ba1c2c0e904620e2c40c436f86de2d9c17b838507e212dc5a183dd0d9e30ec78543f181d20e463ca838b89d62bf21c2c2f716ed0e0e5768205128d0dd64f1825316ba25746108bf11dea29021b7cb6713c635b4562433784a608145de42f796422de45b3833706de0dd41c18a5905ee29044ae803507150e0e09b8ceb0e822a140898b4286eb2d9c1c182f106e90e0e5b38069066e0dbc4f18b7b16ba0e744ae8bf711de1b2400f806916ba13347ea81530bd214342e28ebd1a8a168457e433787060cdc5b382f107090e2e6358e2a870b2dbc4ae8a41006a064c7158e2715f90e0e5b3833706de2dbc0348b5d073a25746758da715090dee790868700090cde19b8b7886eb278c129895d003e3cec520433796ce0cdc4f18b6f12ba395c5fb4337873a0cda1b7c33706de0e7449d80e101b21cba1b7c337073a0db607080d70e5d0d7e6018f70866f0bdc5b3431f89a631143c642fb81b603843e542f780d22d72178c069073a2d72003c00703910ba601d8eb2816b02d46d98450803b00741da42e791ce2fda16ac2cd0be90b3e4748dca8593035477642c586fe158c42342bd80d22c6a15dcb9b04f90a7e00f895885371d5c3bc829f0ecd0a5e1328552850709442714219952a086207ecb9b01f908965cc829683773f240dd406585d20192111c3bf070907ae14f81ea83af0bec0eb42138bf2205a032c2f30505004e00981bb044a01941d141e782ba06c20f0c5690ae6177a0edc3c117c5074605e8acc8183010c04987e5005a0b8c17b80c119b2074464641d996b604b459e41bb87420196009806503b20b1428685570b6e2f4473984f50376076c17585ed03d214bc2d585810d123edc2bd41db8a1a2f442ab8e7309ea2f340dd8e2909ba0b3c30b8555057a088c0f4840300a50766032801304ca20ca0eac49d1641074e6c0847480cb004c0e982651b7201920e9c01304ca004c27c80650376074c17882e71a81074e00984f900ca3b040dd81d3120630ac03241d38ade102c1af41b7830e3d8c50e41a7834e290456281471509069e0c38a190292284a0bacb7119d22dda07ecbf907f60782067cab114e619a459040bf8eae1d8c14d876681732acc2528b3680cb0194408801280cb079c00984f9075200b40ea804901fa02e40ba83450682037c1be80cf034e00b427c81d500920bf403280bf036d033e0098049005a0bf403781d903a63e5c77e8045028221e41fb80cf0e7902e60f383a901720cda0eac381009213f403740b9817201b400984f90092037c16a802d06d902e6009804901be00b417e84f9037601bc10981d903a63e5c0ea81410172011469e81db0a8a0be416480f50b85075601681a90576336477e40bf83aa15242a380bf00920bf40168cab00360c7c1da436d84ca335a1a0c02d06f62d3476840b980920bf465580b886630cc43bc433b86762cfa198c7970c061e6a196c7990f2e181c3bc41df83be2d220f3c1e7075201b400983310751079e009832d075200b402481e700dd0cde27b843c844327641a0812d1405079e1108fb103cd0cc60168d52865b004c132854e863b0d544e242fd8b3a3b62163c5190ead0b067648e8b090e07da15ec62b0bd6345a0f3c1b904ca079a078c0f1167d0aee1aa83510ab903c62c880f113ed03fe69e80fe856b17b4263862885671f743fb87f885631e843e984210fb5077e094812d140903f65878013802603f400983c103be0ed2130c035079e32e4326808c83bf004c1e0826703be1c94040424b94ce29fa0c2c2bd07b5060e1e08be080eb2d140968b7080330d5471440138032004c57c40198026061400989df04c2004c00c8f3500ea092c58e407592b22c74101802700ea2562063c5f909a102e669e83b480eb350c03a40558c8a305c65c4013802601541598af680ab006400980b912ae02e400c890f030614d416382b1030602e400c80c700aa0aec6da82b485770f1c013836d0d410ad64a7836f1255015602a8182818f060c76080b9077a00641da8b991b6a10b406383c70be62522063c94f126a25ec62c8273101e05145f940b98172031c159c1830a6a0b1c158826180320ea205cc1830b6202e2119c0d9068502e61308183002608cc1e380b90be62c6a05cc535058e02e2130c1830a6a0b1c02a826105760ac41e382b30be6336c51642b39d820ad41e3802318f20acc60e86411a2a128c5e48a610a062a9a15dc1830a6a0b1c11982b18a1a155c5e88e73077a0ed41c889d68467060c02a82610582) (ReplayFast.packedGroup 6 0x2c5c00a8b1e80a7272c0458b17166210bc24a812e802b022c2178497025d0046060805300222e0400a8b6b168e020456484a501060b3c5444083889200541118c5a81032e042248223003900565b589e7168e399c00a8ac902463dec03b40159cce2d1c4f380151512045c03b86410e2203fc522401596d604cc2668b4713ce127409487f28023040400a81770182014c04080110106022425286ed0da22c240db86cf18761b243328069053e041c0ca804f01de00bc0dc801b013636ac6ca8a7881df01a40778194853f129437686d1161206dc1df89390e86080c7f58efb14d906de4a88efb126102265328433017a013c1e3849d011239ea041c0830101065659e8361059103be3a18feb06c203bc06d819482ef03040298015010204045608959167e0d846e78401150100460088044820302040548177002a01a40298081026e0efc0808963148e2d8c49c822f071504060298101010105de029808116da04061df801c8103030400a80810202399c0db829f00d226b44e889dd0dda0d840bb8e2e853f0f1c18c876300d20a7c717827304761dbc38f864911de30ec36482a50dda0c8c55c429f817a048c59e41b7853e26b448781b713150a7e38f840b11de12943648e691431040614f80ff02010a7e080867b00a504060408053018204042b389e91516291c1618b48820304cc3a085671e9227a2040c0150182014c5b68081158225644ef825318f2191c66f8b3f06c2048c6824081810203fc33d808081ff0a4c78d8c0e810325644ef825318f219045e488ef053e28f425383cf0a0613345408133151d0056029801508be020207acedd1189005600a80c101fe03d40218e67078e12741ec86c90d9e1b444778c3b16121c7c4e889ad01de047c56b40f581fe399c00a80c1078e12741ec86d1161203d44c589d1135a053463840f5878e03d207fc01500a6030473383c7093a03d44f484cd0f1903d62b683d881033344029808114b2011404080839b9e014a022c171034e1d2a00ac5c100a60304162804502022d6407f8ac1029a0f3c04288c913be020c3208bc90e1215ac047809b000209cc3f18c6310122a0407a801482032b040a682f281ff0efc04281011271020e5608c2913bd011657c82fb062a0e740158af9049a2b040a6808516d203a42758101010603fc402843b00890c564ef8d870c822f242b58009066e0e745b442fb958205345ac82f39bba194c66f8b3f1582128473c42c58182014c59f8a5913be0b0c540813302521d02161c5870c82186213cc91f02922472117c50d071108b626b82c4810700ac52c808302e2061c3fe41b7806a379a0bbc2731ce102061388e770ec5004677883bf1baa04d400880811c0e17947de817705e608b413c81b682ef05dc1a38e65045d01165a780450f8908be1a8829a836f08ec14d4101826a06dc0b8874a802b00b40dc804508761f142f28101002a0c6c11d8341047a3bf414d40ff82e206dc40240538182014c5b98b6b092e03fc1178a450586134c56482fb12c10b0e5b58961078e393c36488ef058633ac0a88a888587279c146ce6718f108be5b58b7301fe1cdc4b040ff81fe0c7c5b540ff96d603fc5228b7315762a241e3815081ff2dcc24b83c7085e03fc564814d07b205e436340ff96e639ec36380ed13ce2d1c1178a8902620d6a076cce916e5014e06080ed00a603fc18f828d055b098c3b1825116810a360348b5b11a60f1c57d824d0706256c011820307b628fc0278e2f0e161d8c3ab87e5051a08ec156815b05860c545a043db80d22d6c01a8fb91b2631ac5b8438380d22d6c5a08e7b0d921b3c60a867f187610841ce8b7083a722c459e40ff83a6030402980ff01d9074e02981d3063d0c264618af683b3379c126841083a7030402980ed07b61b3c61d81d303b20c241c180a9124a288c126820318d60a8a1c1c069015228ea184c23101d20e0c624875683b301a40ec82d1873a334451d41d985a23b320e9c05301820f6c3658c1700d2076426d80c107b61b1c34f8bc908f210bc24b83c7179a143413985570612179c01981d289b7255c6618af688f30f6c363842f078e2f2424b823101d20e0c62480351032204c046850b04e614dc2ae838b0c2a207a1c5cb0319b62dfa1c1c94100c6257a0ecc42f07b61b1c28582d1073a01a459e85cd03b216fa168c3db0d92335407487950a6e0fcc28341ed98aa0c1c67840ff9d9a098c6458763020e14e42df405381da014c47c80530706256407680c115f2136c0548ac11b5a21dc5ac40a999d606ca029c38312b22d9451e803503da03040768383015228f44ac8b65006a10bc1c584e3092a13bc1318a3d079e23244668d070a1a09cc1488557011a179c32986e908f211d40a28e7d07fa2a041cb80530262005416880fe89c728f401a83cf16b2341c1398e0901190e2e0548a3d12b22da41058d0704e60e2a054c4db147a256457c8203004602a45e6827304c102a64ac8af9147a00d40548b58870703b40608b6509da138c5608383147a010c59f812704a2126c231849b085e157c47e438396ca2b041c18b3e89c72cfc2e6825109c513b65b284f3073a13b2279cb5919a228f459f822916c913b657c8b6909d62cfc79086fd0d020c4a271c2630372322c549882e895f01a44ee40ed895e030407684dd93c227447a7840281db))) (q (q (ReplayFast.packedGroup 6 0x2c846508f1f028a05a45588fed023506fe04382bd01de28b41e88013164a271c2808877164503be0df89c681632c840ea80ee810f021c041895b0162298c49b8ccd12ba1bb43648665077e0b1448d40b1810e02c40bbc06912ad02c6043890f1e6a257c1e8801312c214045878940810f020c04380b102ee0efc1808cc9026a04dc05e806904962d72058c083010e08cc1df825f058a02c2119cb9905f628fa078c2571771021e07882a700d2007c1e8801304662d840438b5d078e127460e8259161e2bda043c28b1bd2021a119cb9901e1021e05e811d096e007c0438c308237036c08d40f187a20e8c15383d1002608cc5228f35161e03c2119c2a704663cd41e8801316fa2c3c18accdb160108ce1198b0f1edd0c4e635874e85f73cd45878b7119b62bea153cfa1054e081c14589ad00d22774407804f07a231841d4814500d227742868559072e179c1fe848713c60f1c38b86ec854f262c587806913ba0a9c4dc427b87fe109a08dce4918610226512864480bf027408982cd00bd020e08d89490236020c17d808904f62ac217dc11b1a5a271a041c11b01050bce1398f04818f031c3c642db87a2004a13cc18704f1089613d80bc810f191460b864719be036c0438ad3031d081e1038224859f1734096825701f904be12d812e859736cc6cc42c584be25e418080f907690a76090866d1f09046e14e83d1058a004c4b082cb126210c44a885cd0236097c587897912820c5c12b82cd13de1a9c19942cb853a378416281cd07a2004c4b08925079224dc58789411f6a2542162c29d058a0b2612f80b0858b0a740e6829d1bc20b2414e8de1058a0b2c66d82cf017a3cd456342cf853a37841628655059728640348a3b1e6a12c429a81c1081230941d886c885930f44009873714890b1614e8de10e6e0ad2161c73714450ad65878a22855b045464f42a799b63cd44f2429f9d56291214ec0691a5a243c4ee8b990e6e262a138c5f90029085662883af025d045e04e811683ff1734324864718462fa47d18700838700b477e806e836f17242e58b3a832b0b3409480ae830b3a141fc417780d22d6a099c251059a0814275837a80c3004c0304123901616ac1fd8b9b0d2903f63498463075e2b441e940c18b3e13ac436406d89d6332a030c06d01820182068c06916c1030652c85f9042632fa030c061164a018406080d101fa0436034839d163503f61d080fd1afa28b207ec9c701163102068c0c100c2271c57380d1004e3cec7974061818201b4030810d00d22d841ce85f916fa167c64780fd0ada279a07ec24701f9043603080c100da279c5808027096a306c14e83c7069503f607e879681e3290c2808a2280c303040788061019301a41ce89dc80c303c41ce806d0182018406440f1818201b408689d113ca0d8c2e480f0821b030403682db191d03c625a859f0d9a323a064c4b50809030658e8b6b018201b452c85f9167e17847a140c196d6277c0368b3f0b9209441b180c1022201dc3248c2318761ab42a182a7066a139c0fe81c30596270c57c40c1967e01b42e485f902521e643a081330bc101b6036818514b20fdc1888b7480db061408180c1098e061452c80f11afe01b41fb8177147d01b6064839d030a296406083f7098e03c4036890102462c7a036c0c1030a29641fb80f1098e1e343c2810d16e62dc420e841f0f2e1cbc1c0806d055a160c0318afa819303c40c28a590182131c06483c900d229fc0a88b5a830b004c0c280f10182271c5938d7f122228b41e48025022229420c2c0f1018206144f38471069600941e48e6710c9061607880c11afe06144f482531882291a0c2c0c101e206146bf81b713c2262c1e483d70d8e2f240ca41b781e203040c28d7f036e2fd447786c902a600720eec253188106de1298c41147d06562f68ca103fe15720c2c0f1018206145c0844907e60fdc2638122830b03c40608d7f030a27a41298a47004a3f620c2c0c1098e0434078417787e6048e2548852821b12a43c640f1963a03c4081810d16d9045e2758313040a085433e867f0d6e1bd42eb84130a3d043606080f114b22d94086839d07e629641fb8b3f16d62da412887870bc635d4415885b09d63fea086c02b0742233446485ed046e155c0fb8291178e0432064c131088205640648c8881e3004c58e80f113bd0436292852703ba0ad2078c0f116d90326064848a81e32dac07880c1021a03042f68b651c220e3c2ab410d9afe28f459f825312222d645408117021903c659f824f0892030448880f100ee192461d84c7019e09cc1e18c7706e104362f684c701ff0f3407f807682030f3419e40ff867a1902067c41b0f99030600980148103379403b4015802a004459240158182004400a808101fe2c74558849d078e2c7c067894907aa1b445848dcf14e62b540868b16819f2bbc06740ff810200440608b1d078e2ac472780a98d92335447e8b16810303040088015163a02040ea80a901df25241e38a2d17520f52044cceb1b4e29ca041c737145902060608011002a2c7452c8b1f162e29642e68901030900560088b2701822c7400a8b17138e2ac47bd8ff6802b005458e89c71292022c2344015963a01a400a84cd138e2c6c04580811afa09c40ea875e8103271c0458b1d145a0754029c0251fad00560298b17002a27342e68402802b) (ReplayFast.packedGroup 6 0x12417e81630396012414c8fa1005a087406f81fb1e6d072e0088153073a0f440308a591afe064e643808282bb058c02482fd05323e840c9837317da144c1c782f902ba296a0c9c16300920bf414c8fa10982064c10b8227178e079a0c9c281056d020e4dc898b109627444f4825707921724041417782da31320a9c01107a20184587801107a2018414c8fa102a505b610e802d15ba09741838cd682c31304701415387a200440308a59098205b40a989e5050a00442608a5913a227a416685c9096a20ec7c1886a82a7004452c89b882270fcc06b82cb171d020e78b88ae80a70fcc16680d7053900fe666801c807b3d84364401d87a20044030801c806f0274089875a803b00542fc84bb0459004601b8177006e00fc11780370022020c529892507920074487803d007e094c25a8963194205141eb8dfd1e7500fe01b80110106294c492801d121e094c029401d806e00f41df8153007e25740b084a3003a258a0b0c037007e257401e83bf14a624941e483d90d8e0ed46e7842d1262053c0bc4153806e00f449b803f12ba1bb436486651b96373c498403f999a00f601b895b095200dc4ad80110106294c492803f007a243c129808d842a254201ec01101060234128801101060f241ec86c90d8e2f2401b86cf1876023436b867f182a05840bd82990a6a0f4401e89410842257c286827104f2258a046c03712a100fe01b895b0106294c492801107920f6436488ef0a6a0f4401f890f0786094c03b8bdf022100fe01b8011010600fc1288950807f00dc1e483d90d8e1b3c61d8bc90d9230540b0817b007a054c4a0403d879200dc43e88810022020c01782631a0e06e4139808d1d0639ac15182a5007a00fc0fe83390c66078c35984e71fb63c841b54153806e00441ec86cf0c6230ec364815312be143460f857f12c5058601b8011010624dc529892507922a720a9c01101060934275811b840a031e28e8d6b054500de01b8300813f031c00a4099881a1d5201cc02112ca122201bc11b013e00e40418011053214d41e8803704e2054c17980350072027c04c83c702c20f6415e86c682a702640088e7b0d9233541798a47147e0fcc24c409987e2290201bc09f007200dc0a981930106080c04c41938106080c0118c811481054e57e8a231cf61b1c5e48dcf0a0629b201bc09f0072020c14c80110a6a0f44138816102a60f1c1ec86cb182e0744661803682a7020c5208b6f03262bf204fc03900d221dc5ae83c7093a23e4041806900222bdc126820309223bfc0198dae8133383c73d40398236333401c8d0704e637bc01c8d070522020c04c87a502a614340088a3f114e0bac71c81e90d92315460a8477146900e604c8153010614340e880230406307c64080378106080c0118011049a28fc45088a5148e12a471c85c7092231d43648009006e00e41ae8367182a19fc65481cb0c5e14fc2748533013d07461618afa8133054c027850d1e1a0a4c04c8c4282a7046c66681d102a601a4112898d0e6e27b2112c1d1010601a41128a3b006a064c7158e2715ed08960418069149600d41e483d71c561b2c1398c1719860a9a0e8c71b010601a41e881d1051a08943a182031e4d0a360a9806913da0044041806902a60a34123824d193a26ea146c06902a60a3465d89f4851b00442c58e3882c3020c14c80110a6a0f44691801482a701c408dc08300d2004408d89dd003e094c0b081531e7628ea0b0c01f00d20b6a0a9c011010601a408d89dd17ee23bc3648153196602f20a9cbf711de1b240348e39191e2d6c78f8b6282370584041801114a6046c4c5803502a614d414c83d11c5609cc28682710372387a0a9c03507920f5c71586cf04e6143461d86d71012307c12389d1058227a208dca530106004408d8bf711de1b247348cb31431046e008808317ee23bc364825314a6046c7348ab5078e290208dcbf711de1b241298e69156a0f740a988a30bd2124c2e28e39191e28fc52384350236119a0b0c08300d2004473b829f13ba2bdc00f8bf704061924320864518762f2460b8e5f06ae0b6c17d80bd02c20a3451d42fb80d20c2216dc53505320f445ae82711fa62d8a0b0cbf70c8a305c3a682730406007c1f18160853f020c0088e7714a60a7c4dc8f9d14450a7e01182031a8a32044c5428d80460f2401a8bfb19e63f5a008c01100d20b6c5b0401180220b6c4b0422f893a257203fc38f1865004617d82db051a291401a88ab05f60b6c5228011062a2df2008c2db051a0044580802f04c608bc1df807e845f0b6c5b9801116020bec5228035051a341c1398eaf053d004617d82db051a020c14c83d106260efc18c80110bf208ba18cc28d01060b6c17d8ccd062729140c98b7285f70bec180c3d107510bee04282fa851b0b6c146808313ce2df46108a5314890a3604182fb05b6279c189864f11de0a3217dc3d1002621dc52242f3877e0ed40dc82631b9e090a160c4b504f10af65e48d58854f341c58342798b920d8c15282f30c19092e73f8592846704d418041bf84f224ec49a81471255046e7088ca102c6046c232801c8237244433b8377058103be1e38b208163149c15c4087878215e2041c0871292021c041806914a62c6a041c08701de020c58f8ccd016103be04389c701062c7c0778a2d037e2b9c7318c7911de1b246478e7b164e)) (q (ReplayFast.packedGroup 6 0x2b2401e8d0913cd00de00e8b2500d22d840bb801d006e2dcc01e8d2d13cd00de00e8b01006e2de45a3849d003a00f44f380270022015c4da83c9037900de00e8011164a00f44f38b01004e015c4da83c9168e095410782cd0c8a27cc60e801d096a00dc5c08a8906f2058201ec01d007a00441e8829900c22b240348b61009229143858cb3028a1b24332803f08920c7c6e48a8917fe325c0a8403f807a00741e8801105320184564803f16e5012600e83d1002200f414c8061159212dc1e483d90da22c2400e83d1002200f414c8061120a2b2201ec011003a015c4da8b25079200f4564806916c2012425b807b01361c0c6718269043a313436881070572034c5848ee481370074580801100ae26d401e8ac9079201ec38186c90cb22d1c0938e9280f700740088b25044636ea01ec01d002200f41ce80d0807b004400e8b2504ee012401e8ce304d231340d08a9a807b00740088a5904ee2c94015804905ca2c045a38b7307ee0fcc16982cd106d007600e803d00f6026c6b683d100220a64030802517ea34b47ea864111de2b0c1d583c7178a1b2456283dd191e124c56585ed194222dc0a28d3114c9026e1e88011053201846b68a18807b007401e80111a360f440308d6d156100f6008803d00f628b404d8049013e313204dc07b00d2026a01ec07b00223dd400e803d1c4a23bc3648cb2813700447fe8a3a807b01ec01e80b9013602a205cc0111562346c50c40a9803a01ec0088f7504b20f440308d1b0812290c14080a9148239ec36486cf182a18c42a180b9148e31bc5f681fd1af502e62e48a34815300441e880611a36007412c802700f601c46438a4702ba0f0c51f8bdf1fb6171c50983ad023100f600e807b00223dd41e880bd00c2346c0f1827707a200440308d1b05022a5c51a8a47007a22ba03dc01d03ba004400e807b07a2018478a8ab0813f05b4008407b961e01ec620801c80f73dbc00ec01d00f6004403482d080f7027c03d80a9003902ce58b81b7164d02a6008839d07920f440088061017a12940a6816307b201a43688b1b161231c203dc07b003a0bc4008409f813e085c00e409f81920072041c227056d007603d801107a2020c14c8061003a027c17983d100220a6403080a9013f311404f40a980d2004401583d1053201840e280a901ea2bbc08240a9815239ec364867f016602e451a8b4503b22bc205cce7b0da22c2424e8e7881671b3c61d86c90cfe305400883d1053201845638aa908422ae2054c01107a20a640308ac515fa2ddc25b824d040a31d41b08b42803b0f440088083053201844d6807b0039020e03d801107a209dc04180b3018e018405c8b21156203bc58f80a907b1031e05980110092031c06f8011189a08740f640df87a2134c0088c451a36037c074878b17823a74204815f07b21b24363865917922edc6cb40c7802202cc015804905ca05dc0088d1b018e037e1e383c91481031e063801107a61b2466a80df01e2319475240f181d22f040e840df96de08545a140c7895212745b740b38166075417980ef07b21b2433f86591646004452c8ab115ce13ac7e081cb162d020e03d89e309ba271c587807b13c603a404180111a36262c4d6814d1372279473d86c9182a1b1c24e89d101e20ebc0bc4083893a212c0088d1b0106133443340b39f3e004204dc39d002101ee0c980df00f602cc04d8cd10021026e1e8801100c2031c07e839d013503f6008839d017903260648010818f043400840b3802201a41ce8b5a813701a40f181d280f701ec0c980df013603f403480f50022010c1e88061018e12a40e283dd0da22c246eb8dc9190a05ac0a281c301a63e440c7409b81be064c03d80fd0166031c25483dd0d92335460a8f090da22c243638bc90cb201a40e08011167a28d445f83c902961c2404d812107e6035c50a80031d521a3c0cb800103ae09d471540fd818e0f44008806101fa37246428a65028a3cac5c740fd87a2004403084a9143216143648cd503f62ae2059c3d1002201840638ab101fa28b46e48c8514e6051421880b3171d03f61e8801100c22ac425485b50d9233540fd8b16818f0f4400880611586317465986d1161200441e8806115862c7c73c8b4080f7064c06f811b1ff2031c0f483d100220184254802b08e208b4089807b027a372411280fd1469044e2548247022508b657f82cf1689044e008822501fa2bc47a08029022629e207ec5cd024e03f2112c3c90b6a31a43648af10242359a0f4c3d1002201845588aa9158e04cc55c40c787a200440308afb16e22b0c58f8bc1049a081465986cf187618c4063411b87a200440c98061135a32cc3678c3b0c62046a0e5c0d706bd064e0c981cb0021064e0c981e9042f3f1400841e98326037c07481e9042e2d1457884eb07ee39d210bce41042b335425481fb87e63e1a0f4c0e917822bec12f876104ae2d020f3c12d15fe2a1c01480b5859a10c404e80b483c70f141e48a3a83a32bec5a0825705a60b3412f8824832701a400889dd073a037c587884b01d20fdc3ce878282ef0044024817681bf10d4499819301be26b463083dd0da22c243b689c68237004403489dd073a27944e389b91cee212c08d419380223e7c58780111a3612bc1ce81928397087412e89270571058e0348b3c82a7288c1668a3481bf00441e8806102a6) (ReplayFast.packedGroup 6 0x38e042814d07fe1d1c071872c82f3035c08583b702f206363ef839b15de041c6648085034e0634677815c831b2d740e98a7e82f3042c4b4810b076e0e6c0bc898713c600945e58c5b150905e64ee81eb16b9042e013810b077e332406b80c90942373c791809a8217042c06b801d023a2fd43238cdf015a031c6508145031a0d840b0410b819207ac00e403d85322d0c1b081b70ee100de1b086da804f00dc0858026806f00f40bc803712922c847f78dbc806f009c6e7803682f300dc01383bf199200f401b802703a22c5c1cd8aef02f1074608d803d806e009c7cf803d006e009c1df823303a9042e6668036807b00dc0138f9f006e009c4b489a5125e02140708719034e05c40eb8f9912a2258c4b085c906ca035c0e887b305ae1eba013c03d006e009c00e8085073e0edc4f289a512d20f841cd89e913c6124c6d089dd01ae167c1e780f187fe03c201ec027003a009c01b8151121e366c4cf4037806e00f458f40739d3e344c328403d806e046c01b803d00e6042c5908eeb07362c6a085c39f16462c941dd8cc701162c9a039c0371292036c13c403d806e009c4e34037804e00f401b80d117aa278201bc03d004e00dc0778bd513cd00de01e8027010a042c01b80730192072e0a684d3095a0fdc06b83f30f82038c400407387ee3f1458780bd07e612b401f80e909d601cc4284037804e00f40858036832b21a4744886a82bf1e3c5cd878a806f2c3c01b415d9b3e377201bc027006d022e1f9812101ae022a01bc4ad006e014c0b0410b97aa042a061c5ed0986331c7b383b303ee30cc1cd8557019a030a085c4ad09ee0e7c08589e307ce0e6c4ee410b8f3a0fdc27b810b02ba130c0a187ea82bb27944f4802d0bf5042e074884b10b500f6013803d0216256c4f083bb1b360b14541410b87ee03d6070821c816f0fdc10e408b84361b0c6e8403d81fa034406d84ad007a03841fb83f30f8201ce64384d8808b2c3c01f403d81a209ec0644027808a2c94022803d004e01cc1cd896904bd01ce0228cb512c1009e022803d00e62dcc1cd8b61161e2c040138fad1c1501ce022843d01c201c412d4045807a057403980f5008a02dc04583b7021601dc320871119922c8205bc03d02ba01cc07a8045028e02dc58f4045810a01145878147073602dc57d84f116b503d601e815d010a03d4022c969008903d603880f5150604ec1fb844a80e705740af819500e625220cacb0f007a05740af810b032a0edc03989411c4a19043888cc912b906560a38073016e256a0afca731262078c7e640bb9b8624d2039c10b003e02ec039415d807a06540ae815102bd057601e8151007a05740ca80711b160e7c0748bc102861cfa0cac44907ee049403883f3053a1cea0afcb0f163d057601e815d196a09d44ad844120010576070844907ee035c092807107e60a743d34151876e316a01ec03d01dd03c61c386bd0d8a10a201ec07b185219144f986490d0a00fc12c803d01e202f427581cb02c103c602b8517073a037c1e680f080f72c3c08d403d807a2c3c65a8048807b0094146803d02ba05440af82691d3100f606b8cb500f600f461484eb04b21924322868513e606540b0428d823603f401f828d01dd09a631b88ef04d10a76224814285233a844788e98851b34ec79a80de83c7036c0f1428592b6257413dc3f30242035c690800101ae368a13cc0e112020fdc395427786d2052a13ac95d03d70474614814d0c8e337c6b7414b81b612b452640f580e204947c640f19c4a19045e4814b0c8e337c32289f30d6e19243428259004e03c407a8041174a05840b182cd01ae02bc001800b1b7e071c0f58f1084d305840b1842284bf2d844c38b7884bb110c2228a771455096e0a184f70e4108761f9862482b3018407e4155934a256c10e8b4080cf13140ac8441026205540334123802609c2016c02d024505fe095817e844f0d8c11342199f4a0862032c2e100c907660ec855284ab32bc009422f83b20ed2116c1d917bd08ae7518012844f04b46084225811631e2111cf7f1729087606c825b0685085e58f82159a7e2522065cafb12b62d6c5b980cb1d41083e0958e3e8183171c06084eb1d1221ba102cd3f1281020e023808283f71e5c744879883e304ac1f340a18c9e1ae405041ed9d1e0fcc06c849504f507a62288dbf089d016e2e6861100b5078e12c8342832b300c013819483bb096c03c41d98772004a0ebc0d704561c8a01cc09d0071075604d8d9b01f9074e2508f1883a3035c16687ac838b371450041c3897210aa0e0c14d028e269a0dec4bd1fb906de31c8bb483272afc29e8ac4831f24e401f417782ee242a0bccb2114e607c429e8b1a82ef0bd44e4416d93ba33944f1401180220cea0b5c0111ef9058e0088f4a82c3004459f415f80222e9a0aec01112e905460088b128237004458e411980222e7a089c01113f104360088ada820b00444b840fd8022256207ac011118d03c600888ca81df00445b540df80222d62068c01116c903260088b66818f00445b640bd80222da205cc011158102a60088a3c813f0044464409b80222a0203dc01112e501a60088ba0809300444a5403f80222be201ec011128500de00889bc803b277c008c3d10026007401e89e7006e0f44008829900c235b456440378022007401b8ac900ae26d475b801d006e)))) (q (q (q (ReplayFast.packedGroup 6 0x8422e40bb800224dc01e80270fbe041c577800114ca064c1cd8936814f009c0d5803d807a10d40009001017101465328001158a13ec55f403d80a200f400080b902a20004532893717862b12040c0d91b0901460288027000229944b4839b069a064a028c151004d00f600089ac804f02e4000c02700260ee41da800100a210d409e802700260ee401e83b500a210d41fb8001010a03cc04080bb014e004c1dc8473076a10d45fe8be4814f004c07980bb0fbe029a05dc013098617b460f810b0a4a18a2040c0130fbe03846c883b9076a10d41fb80bb03760314040855717ca04062c484df09fd020623f8080818b004c3ef80f3014f36440708f951aee042c2b180a68177004c07987df098617b408583a70aae02ec31485110baa16b416e81da80a3009c0008051015b04f400983b9024e0ed2028c03d004e004c056839f01c20ee41da805107ee031426a81e5073214941c68418818b0214013803d015a004c1cf80e100a20fdc000817107720ed408080c50ba2111c1f281390f421f5420a87d28273000404281a6818b009c01e80ad00260e7c0708051018a04060008f9080a3004c1dc83b5086e01440f28399080e0404230845b05b104062918f94815b0004080813d02020fdc042800102e2009c00983b9007a0ed46c887df01e6138407082311f2a38cc223858f1f2202b430d861d02990406013801307720ed4080812788b208aa080c027007a00041f740f384da3b0a040c483083100f6000803d0cc604ec01380130772021404080f5024e03cc070810102722f5c30e858105ba05bc0a3814d82fa1e840bc87d0828f1efc7898be28273004c1dc85290a990406013803d000204ec33181010101049e0138001010203d40dd803d0cc604ec080c22b00260ee41da83f708fa1cf207ac0130772331a05dc0130aae0ee42a686270c46148c18783a4810300f40138081031102b615882b31549020605680e1010202140008171007a0fdc331813b004e08ac30d80ba815b009c05680f3873e004a040c0ad004e004c1dc854d01020384000803d0cc604ec062c085000205c41fb85290177069c1584081804e02b40ec8247007a0e74040815c815b000401e83f7004e004c1dc80ad01760ed400985770736384c30a822a8177021400081710cc604ec07080bb05621e843e9861b0c3a107c06240bb828e05340e080bb154102b601380130772153414b80f28103000408080ad010103ce000803d004e004c1dc84e10769038e78081811c5100f60138db5004e004c1dc80010272014401e839904560ed423081e50a9a143c472408f9f360aac2ae403d804e000401e813900a2038400983b9011e0dfc2b1822b074e0ed40f28455071e038a047c03d011e0e9a05bc013077206b4137854c811f009c000803d027201440dd80e1011e004c1dc83b508c2079422d8f3e811f009c039c01307723d9201ec0271b6a009c00983b9000204e40398051076a0e7c21c8013077200f42a68457045500f601e8f0080a3004c1dc8d150bb2132402840738736004a028c46d030a11aa01ec5f703ca0bb45ce4001800201cc013801307720ed421d842d045a0fdc02880f500a2009c0098e470736023c01e8b20811f049c256814d1bb62c6c475808f0ce101465b784a1029a023c33882f68003009c116801307720ed42168073016e12b4730802713c6049c6de800101e6243a000c14d095a2c34028808f1c1619c40008db10cb503ce009839b01e502de013822d00260ee41da843b016d023e1e78bc90d3e3f0c04740b789ee05745b78dbd12b501ce039818b01c2009c00983b9076a10ec05b4073804e004c1dc89910316009c00983b9076a10ec039415d96de009c009815d023a0e6c0e2415d81ae0534250815d07362d6a039c07312a5062e013822d004e004c1cd8b43130e2cf20c4c4d5045505e6069818b018900de09384ad01ae0fcc01b410b86fe18e417f85ed0986123c24683e50402155a066c3b7076617b42618c331ece23ec066857480ff17b42618cc70aae0ecc03f4081824a02046678b5c8203278c079ceeb13b9020604281a7010229fa071c7290ee610543b840c58f621ffc0c487d6815b0144737402781e612b406b8da901c6009c1dd80ad018a2f7c54440f3815a042c5b9402781c602b4062810b004e2dcc25680d71b520fcc09083f713ce2a2471b864719be12cc73c80f31701038e07780ad81c602b41dd810b07ee03140138299198e0dfc08083f30fe21dc2080cb7506d21de2056c10b07ee035c01380ad01c21cac3ce83f304a60d0c4ad40ad821613dc1fb80e3018a009c18880ac81e7110426185ed0fd6123442c80f3067e20fa056c0d713c22fd4320864719be02b45ba84c30bda0e6c0808b5a81c7042c06b802701a212b409083f3006e0582062c10b018a2dcc13d8b78818b042c01380c5050a035c0718b6f095a04840c640e384f636f408f8b40818b042c0138179007b035c1fb81b70fbe0e6c01e872b07e62d6c4c38b6e807b0fdc06280e316de0fcc01e40e381ae09ec0718b5a836f021406481cb01a105e6085802701ae13dc0bc8b6f095a06361f98037168505e613d81eb13c1042e08583b7199205e404280e101ae06340b881a70e4506360a8810b821603ba0bcc0d7036e0edc0c681b7076e33240bc8b7903d6279a0dbc17901dd) (ReplayFast.packedGroup 6 0xa941b18b4080a3315c68f8b5a804700e401680550176256c58f802316e100e601680270002015467081470002009c01284c516163384016805500720e64028806b18a609640b6406b80d6190435b88ef0daa0282028cb0b076613146708b0f019500e60008027004a00e42628ce1005a01540288d3f00f3257c041896280a303ac5b8403996160de403f80cc805b02ec02a8001004e00941cf803900f21314585839b008e014428281f5013211bc35c88ef047e091c6298b1f16e22dd46c3859f0f2e00b457d409996b603145b140798002009c012839f00aa33841cd80510a0a07d403c8b7316c211bc35c88ef1a02314a03cc02700020094262839b073e01442828ce10072015404c846f0d721afc4778631014e2c3c0958f6f1eda01e2053cb7116ea167c28d8bc1005a17844d4887081332d7c5ad8b63010712ac0aa40258002009c670814d010600040138025073e338428b814d00aa02644ae8b6f03322d7204cc3cf01321c741ff86b90d7a1b0447786e90c7e195c053895b119e23441068c7881332d6c2178495025e2cf2035c9571a7e2d6a012c14d00aa009c0128b7916c213ec544815101d90096035814d00aa009c0128597163e2d6c04c8b6e804b00041db8cff01ba2d7c5bb8151004903761db8001099603745908b5d16f60f34020859f17ea19040a883b5150a10b4702869d02be14dc0ca40dd876e000426580dd0b3e03e438e86bd0d8a10941f58e15004b1c7435c88ef004a199c7e840f99636094c6c1815114fd03765938b630133087c38e406b829a009c0008ce100d6020e5bc8b7316c20f3c217849507fe01041c386bd0dd20262035c14d00aa009c1d3800119c2053c035808316be07c45bb408387ee020c06e8b7a81070fdc04180dd8b3e03e2041c1f116c501ae14c8fa1099e33fc1bc8289008e16640418c6f01ba01ac0b7414f800233840a7416f85323e842678cff06f231fc14480470106156c0fa8cd8829f2d6c5b7871d0d7223bc147414d80aa009c05d839902ea0e6c0a3814d0736053c0aec95d19d2256a0a7c023042d05361cd814d01d6053a0aac5c70b3e06520a6c39b029a05545bb8b71092a1e320aac39b029a051c0ae815512ba12544ad415d82ba0556148815502db2c3c102415d87ee256c1f98852829b0004267814d029f257c5be8b7716e22dfc042c0350109053600084cf01d703ac0a3c961027334fc5b940eb81d6167c0fd85c7135103e62e383f310c23a2442f40eb96ea34fc4b140bb804e021e670800080ab009c0008055010e13144ee80bb13c2347c4f480c589561e3205dc02700aa25a4043c9dd13c60ffc1e6871d0d7a1ba404389e1014f1254217809988f611d2043c9e3010e0e7c044c16d121d021e1db8001099627744f2808719fe27a2043c71d0d7a1b14000849f1f9e0fac70a8571133d0156000802700aa021c1cd890f006a13144f08089136612ac31b89e90cb2244475a899e810f01544f089e7004e278c24a839b121e00d40008087011327841f983f70f01021e48789e3099e27a4042c3f313661b7c24c4055804e0edc66480270736243c4f183cf01b20084669814f02a2267a028cb0b008e156a01cc39f0185009e013801d0072046c077803d803e022441e4039804e00740778b0f007e0a4475080bd0c823cd44cd80de804f009c0ac8000804f007407e8001004e02f40778b0f007e09641408a9718fa031c1ab81610b9203ac09482d4804f00040778b0f007e13ac0b0828104b22eec0758129059a06d432482450d0a1ab418b8005066607f42e48c6f018d008e00f8bf704160152000c027007a000445a88b3158600e41dc83b5085a01441338be503b238cc0118ac7010e0e646028ac5157e110c24a818710f5008e00080a7126e009c01e8ac300720ee402880991552008c0d58ab104062f9413381d90b120ed445988b50a2e08c40808d7107ea155c1398261158a10fc24187bf0376105a028c0390002029c49b8035135a014455881391f66353c5544051804e00e41dc83b5000222cc45a8b0f1c023d945f684df0b1204042868d3d17c6014201cc001014e24dc01e8ac3004e00e45638085077606ac55880991552080c01183990d322afa04cc3b50be224e418b80f914ca313c6c48eb4810b009c0008039158e2b240538937135a02145588bf70c82266c08540858002029c49b8039158e2b245878f3515522afc7d68ea0807300f40008ac9014e24dc0138517010a26b41dd81ab1562082c01c80e90462026201cc3b5158617c449c810701f20fcc53280d90071021600080a7126e00d41488aa9161e021455840a78002009c0538ea70175029e00080a700ae0312053c001014e2ac401e8ac31592009c0a383bb0fbe0e6c1da810719ea2afc55c842d081a0f3402085cd1e421be437f86b717d207a20a3c001017700f456189ad1c6e1904013899b07362afa053c0270002029c000802717aa26b45648b0f1552096401e8ac30a2e03a405d8c871efe2b1209cc027024f0ee41da8e7304ca06e47cb825d1f7d03061dd83b5125e3a8c1368dc7074e09540ec800f02020e5c2ab8bd10c2a16f205dcac701822b2a042cbf70416352a01ec03d077e332405d8001004e02145638ac519ca042e1cc8abe818b02e449b80a7873e2b1a042c0a7004e02ec0008151010a2b140d38ab1079e)) (q (ReplayFast.packedGroup 6 0x38a45e883530a4e0ed4216829b12021f840bb403980260ee40358fe70a9900c600983b90062004c1dc839f0072019c2a640399c52006417782df01ca06a2014c02300260ee4012839f00ba0e64013844907ee15742ab8505005209542a685c50b1e00e4155834506fa09941da82e3061a10b4192849300823d4c04440398046004c0128029004e0954123805d07320cc4636803880833db441884490f3a27742298d6308dd00e611189f4805300942918556804b0174011801307720094014854d00720d3c7148bd106a6018201cc02300260ee4013844900ba0094014854d03c2384a014c013077209bc0718296804b008c02e81bb00260ee4012839b005200e42a68e2906923f2c1a982c705362c8a01cc0290046004c1cd802500ba009c01c81d91c523f2c1a980bf042a271a01cc0290046004c1dc839b004a01740dd854711da00e44e2835305360cb4593403980260ee4018c345138900a60138449004615742ab802904aa00e41328013073600c411c80408073008c01482550026155c2ae839b004a0994018823104720e54011805d037600e401340298052008c009855707720e6c0128e730a8e04042cd82110b7500a601180130aae15741dc839b004a01740dd802708920fdc0ec854d005223b40188d77047608e41ca804100a208840ef859f00b63d4c3ce405b901a20e44208863064e1202028c44907ee1cf2020c01307720e4c0314025804601740098001073601cc64185b70bee0afc1358024807311241fb82c704421cf201ac5b90025009e0138023002600e41cc8051073e2c7c01a8b5b0082266c31a89e115f6328c0ae405180720174011801307720004036854d1fce0174011801300720e641dc802700da153412a80510aba0aac02d406d804601ae00983b900cf148c1c4403980ba00d40138023037600e4033823116e225345ba859f1039019e02e8035004e008c00983b9073609bc2a681e11c260ed41a78e2906a60794030c1f5048900e6011805d037600d40138013000200e41cd8b71004a0184714855d0aae040412a82a9058d018e0a083b501ee006a030c013077207642a68ecb011e17dc13e8b74807300e405b405d8046004c1dc8cff0001016e6368331172101466878e86806b00d4011403983c2384c28a8e28806b049c009402980260ee414b40278046021c00940238052008c0008c37006a00a401183bb000233fc01380510072016c5a38b7917022c945448b01013a089c35381f280b7008c000802900a211241fb8027077633fc0988b470bc22e042e5806c80a3009c5b9800119c200a201cc0290356008a01ac05b005303bc013c0610072008c1dd800119fe00d422483f70bc2009c1cf8399186e01741f980290f0e2d0c4a880811679009e0358035089200e401183bb000233fc2f083f700c201bc013806700f1009e030806b00de000401c8023077633fc01a844907ee03a42f0805d076a009c02885cd00ee04c40364027885a0fcc2498063020e04c422680770dc22d245a28c23004d018e14c823108920fdc03180750fd901be03580010072008c1dd8cff00c200d422483f70bc21f7c015899707360ed40378079898a01442e6807900ef17341f9807680f311241fb86ab160501be22480010aee01ba03bc13303cd01be67f83e103ca068c0fc8ba300dd01ae01a8039004600040358399186e06ac58b8b1b04522c82036c3f31eb501ae01a84490072008c1dd800119fe01840d580e90bc20fdc48080b315ce2c8c275885c80bb2c0c4a0808515f900d6030803900460eec0008cff00d601b403b839f0732256c57d80350042080c02e807f0c6901de2f0829901d201dc118894d178226a440d4077877600043ef8997020e0e6c57d8b4116e22d6c08b8a8280db021c01c406b8072008c0d58087163d018601c805b99ea008a028cb490b8e1aaa01cc05b007200d4028802300020584030803f199a080c06c82cd01a2072409683f30a8101860b080610b9a00fc08d80d9025a0b341f98003039a27cc04d86dd1ed5018666680d080b701ec0288023199a03441fb816104a20fcc131875c8073000401c829902b100e6000802300720144587803902c233340e680d10b9a05ac01f809b00520fcc05a405180a2018402d80c901360ab4068405b80c2008c028805b006a000409b83bf0192046c04d85030ca2305c651818e80c3008c02d8123000204c40b0806109a22eb42f0806b0fea04b4068406b8b92173408c40619b9e008a02dc2c9039a000202ac0bd09d600fa028c05101fa000403082c900450146011800101fa04c4662806080933ea45fb403d885e04ba01cc061009100b60308104804f0934036402590e629a2011c055005a008c4b080bb0271008e02a802d0072009c0128023007a014402d82250c8a305c3b5805b9292258c12984ab0119014600084c5122217b462b8051006a007c11286450c8e305c5f48d1f14fe016c59e4051929204444ab825301fd00f60118055005a00e40138001004a13140288079007a0852028c02300aa00b401c80270002009426280510002244401a8e8d003e1ddc5fb8a7280a317b4000891112920444498825300ee10c4324864718762fa454885c519f5008e0128055005a00e401180bb12b62c7c1298bf70c92190461d805116ea01ac03fc99b16b501ae58f8bcd04e6) (ReplayFast.packedGroup 6 0x145e9801700d5019e25c849f15c1016601d805880bf0ffc3e3404b8002012c0b2809280bb3b8c000405b80020a1c0b38096809332ec000402780b60124016802700bd016e01e80d9005a01ea024c02d004e04ec331832f004e01c40168a6b02761d0201bc3f31585009e65e8000800b00040b487048003000402e807680030004016808f00f200f4000805d009200dc03a802700b6035c25680850386022c36980b711de33540028453011a1714629824703b1016e0618066809301d4033800100fe0234002805b18ce012203fc07500f200f401b80d7095a0fcc71b88bd0c8e337c5f4819708a60cac044407980ae0004016836c809301d40008471009202140458078806f019c0838125006d01d603a839f00cd01d6000802d01c20004238805d07ee0874024400180ba000403b40378fbe0232000c001025a021a000c07f00ea020c046805d07ee009c0008067077614d467f80850b8e021c2f086a90fde04c40d2819d1086200c1b181ab0a59000602e802700ce023c06b812119fa1b744f98003010602340438001125e00dc04040839efe094c12c80c5010101d603f8495085e017401380b7000a3964046406b85020c14641405d80ba019c670808e80bb01ac046805d00fe05ec06b807500f70384397407580ce2bbc3ef839b0166041c373807a80d7017403f8067023a01ac0a880b280bb25a40334055805a002a028c9c504f90126047802d00fd01060928040808f0a4c04b8157019d00b604c8ebf005a1c6c040804700a21c6c024808d04a601d462983f300a9014638d80b6809302641dd805c808f1c6c059871b016e01d438d804700a201240464051986e0262023c0990e36011c041839f00f1011e38d80750132021c08a82510266020c05083f3035e07fc629808c805b0264585871b00ea026475f8051005a0eec046803d008e0a6456f80bf017605fc0434051805a026438d839f010500b604c8ebf00ea1c6c0168b0b07320eec046801f016e01ec043812b0b9a077432086470d6e2fa404d80510165026e04c84c500ea390c1fe83f31c6a0eac228402d8132131438d802d0ed20232016c71b01323afc00f80750892021c09580b70b9a014405989110059014604c8ebf0e3602dc03a80510956321c04240998e36019a03ac71b00ea332403b40758e36019c38d83b700ed01ae0a4806a807b254407e808301320eec1dc83b7121e25844ad803d126e026c0d9403d80ea00f44ae409b91ee020a04cc091010501d604180751976258a03ac083013e03f44b4895b013625844a480a3126e22a448780750131028e38d8082813f0a4c7c580228137020c116822f0a7612146074099926224dc08780e107ee0fcc06b813d0f4d01d61dd8bde80e70a4c61e8097002e012c73f8e4d02e500b658780bb01d217844374007805a001c082403186a62712012c241000b0f041da8031088a316c009800504da3a8c0ec80250c2a187c03980b10aad0016408808100ea34940418d19000901d6081808e80630f041da801300ea332461b803080eb3494009809f02f602b45f28d9101e635dc0518099015201d4053809b01aa241a051c17b02e2028c08f82cd0f9e02d43a481be816b05ec07040a382f605c405a8b43021205243ec409f97ca028c1e0809f1c66060a04fc18300262ff4736808e80e7391c06040079a36019a002c0a10406021c0008249000e001202cc3cb01e10156043812b03fd009e1f98076804709fc0328b9917a6086404b80170495002e05c800980e6008c07e801d004203540b080550236027c013803f04060b3400381c70012002c02c86911ee1001e06a86830d0a197431e8006804f008c013801c813f046c128824901de204401f405580ce008c6f0801c808b008c00e402791f2019a011c0550192019c0118cbb018d008e022811b00e603f40138bf70c9230ec04f802302c1027e022807301fa009c02a80c904e608dc063811b17ee1924356853500e205843e6831702c60a0a02ac07300ce0114009811b01fa03bc5fb86410d6e3a3c52980de808b009c03980fd008a31e43228c170c921a14033801f013e2c3c10380b9019a015479a80ca80ab00fc05e805504123a5a066c06700e603f404f820701b602e2022c02704b20112065c96f01bd00060008152818b000415a40bf80023dd205dc001081102de0008a44816b000450840b38002284a054c0011419029e0008a1e81430004511409b8002288204cc0011241023e0008a18811b00044c54089800228e2043c001146902160008a46810700044924081800228b203fc001148101ee0008a3a80f300045214077800228fa03ac001145101ce668806680df0c3c20c406d8ee21dec209877280d73be46e54067800202a2020ce0d0c8e337c0204063802e358201ec49b0079018612b895480bf04f43ef405d826239144b6405b8002297a028c1dd17d60fb2020c4ad179d00e612788f28063099c09e85a3048500a6101805e804f004c077402584aa2ff40ec402384a2173a000c0230002040c011801307720004585802300260ee4013844900ba009401480310072182c2a6403980260e641dc85a9071100c600983b90aae14842a6858107d100a602e80290002008c0128031045606940008023004e017401280290062041c00983b9073e0e6422484930072019c12a854d048e))) (q (q (ReplayFast.packedGroup 6 0x1e74725400b80020024016805f018d00060058007002226b41dd8027000100460038073158600645638399002100660018fb3004201ca008cd2f157d00360038ac28013002412380108013001c2fc8009005a00641a283f7001a066c0d081a5010e0334037400d803200243b1801d000e00341a28003005a17e41dd80b3127202dc03e8087055e00c40a2819f00560c3c02080830406099c1098600803b001c1fb801d0f3a1cec00389e1025a274200ec007001200b400e83f700323d4c2fc834501aa008c18680aa80470304072401d800e235c4698f7f11190066006801d07be002400c802d0bf2008c01f401d801200b42fc807a8033001c00685f90032160400e83b907d1007600385e0803300242fc802d00320cc2004c01d0012001c0068027000e00341dd85f909aa00c4020803e8013001c00e85f90012135401b80d70ee901060038ea30bc100de255800700cd00260038009027e00da004c0090141008e1a78022806f001c0508663006d0066740801900f100de00383f70e721cec0618369006d00fe01f877f0efa17f43ba403f807e1e7c3048792807f17fc3028790803b17e40444017833a01da006c00d0023016c00b80bc801b000c022800d04c6002c01f8161005a03ec064400d848e01cc008801d110e19045e28645003e011400185f9017a022c011804b006601e41a78277001a0102008c0070021011600380d08047011c05e4009800e00b40a14007800e01cc06d8069000e0024039805700b9001e0048007004601cc4d6804505d22afa022c009008a01640048073000e26b4011802198f2191460b8062800f001c0048045159201cc0018051020e33d409a80d900422aa455c8a65013a080c16680af0cbe1974342863b00c2215c0858e9c80f700c4025405987322b1a028c00900e6015c0288045076e001c02c8e3300f61c9c2c689a50bb901ee3908045001201ec1948729134a022203dc07b00122ae202cc07b008a1cc402c89a5008a0edc00480310e6602340448728811b00242ff8aca80f7002402e8069934a011202ec08901be1ca2028c0d900e5011600580098012283c6708044801300241df8090801301cc0018ce1007e351400e4007800e002400389a501be05ec0448778800f02341de805100ba01ec0038ce112d22694018808905762dea003c05d00a2000c012816100d200b40034069811e014602e8093002601a42388ce10992022404683bd0b4e316c028827d06aa038a049c069002613246708aca80f7023476a4069877a0f8400940078226001c034824f00f502360468012811f36d4086408d877a0f8422b822e80f704a403d405d81821392000c0010769006e05983bb008601d40158077177e017411c801b014a0ed2042c34506ee02e203fc04d00fd020e536838515f5020606e830d01cd01d6021807480af015c070407f80ae020201ec05700fd00ae015803c8087010c01e40518bf2014203dc391000501ae0178b8880c700bc470405f802603b202cc3b70379014e0458bcc800f00b40034041805a01ac532402f8416000e07580830132000c047802f012a01041cf8969007a024c07780db01c2017a020c0850132000c04789a5018a00bc04a859f00c600f406d802f012a0264001808f134a031425c80eb010601644b48092805f02640018ce1011d000e04c8449004e010404b8093085e03dc5e2812b000602346988145013e0dd401e40038006025404980f70d6e02a4067803d009e00ba020c003012a024c07b86b7178a02cc0468cdd028a027c053803d005f3a3c0414003812603dc35b849b01e6025c05a803d1d1e020c020809b000600bc03d80530195000e04980f70d6e02d401e8e8f010602c404c80f3012e2efc0538e510476041c0a280db093605ec22480c307ee038471f87b90dba1b8c4f98b090006064419080ca81e703cc05ac0f70d3e026404f81451e0e02d207cc145014d03ce01e8e0d0c8e2fa422480f30126030c76b40f78892026407b8027012503de07b80970db2083a07bc6d901e6024c71f811502420234059809481e70264224802681e30eec04840418082009404b4041978a029c0a2804f008202540678cdd011902d61cd808280e700f4031c08b016900060398000808f018c00040058002001402340ef881e0002076c00504e103ae5298000802b001400a40e598960002071c53b0001037e002856281bb001431c40d7800a3fa206ac0050605033e71e8000819b073c00040cb800a2c5a062c005164d024604880008187001448040c19f4a000205fcedd000102f661e8000817723e400040b99a16000205bc8f5000102d66568000816733ac00040b19c5e0002056ca57000102a655d8000814f1c2c00040a3852a0002050c7070001027e6428000813700145924099800a046a04bc005138d02560028ab081270014590408f800a2c7a046c00514e5022e1498000811300141bf4087800a0df2042c0051645020e0028b1a8103001411a40438086000203fc005046101ee0028ae680f3025c00040778126000203ac095000101ae0b4800080cb055c000405d82b60002027c04f00010136000804d03de0252018c001063a00c404b405b86b20002011c00515623ecc4d6400580020014011404b981e0002002c001000a012c02d806517a60a2c11e8f510dee303402e40058002) (ReplayFast.packedGroup 5 0x26b444689dd13c6006c021849507fe00ca000c00b000a0124077801100062fdc32086b7001e028c73980230086001c2d28000801f002c61a8abe800b00346e680150009002e0018053001e02fc00885350032002c05d80a301d2312401e80170eaa010c74e400b8042003c56380f90042013c008802d019e002c4f24021801e006405f800d002200bc1738021135a00b400d89e3092a1d4c01c830b00fd00860178019002214d405d80a301d200f400b87550086103200cc01100520b9c009c0150039003e008800f0ce623bc5fb8675182e014c00980bb18922e22009c06b13c9003e0068121007e003600680eb004d00360088003003200ac018802d00260034444800e8033000c008801906de003a00cc02b017601040108dad0019005601d80908023004400a8025003200d4001803713ca01ac31d8cdf097e274201bc01d006a036c0bd80f500a6278c07789dd07fe00dc040872c806b00944d680350039010e060808480030004036401398ce004a020ce6d002500fe0008976800f001c1fb403b8776004a01cc0010ee900de0008772806700044224031800e2dba004c00916c500ae003800916e900a60048b7e804f001c5ad4021800e2bea00fc0091605007600489e88037133c0094019800e00944f040158012004c0038011002a00640018b7516b616e4561805316e201ac31b88ef00722d0200cc011002a000400c814b157e0004009814b00b20004001814b1f66008200cc013001216e45b180a7073205140328b7f151600bc1504015800e00240098011002a00b42dc8f44802b005441a80030076007c7d989fc802b001c3528ac28023001c00480010182004c00c8b7d005e00545c088db16e6052c564802d099e00443ba8753009a021200cc00900262e0400c8ac9005a133c5bc801107322d8407787888033001c000801502962dca00ac01301e2279a009c0550026005200bc001007a31243a8401580120052007c00713c1001600389e102f60fdc02b821c800301cc000800306c205ec02b800707ee08745a04001800e0024000802d001e00147a24011800e2de424a8b728017000c1298b77180e2a1a002c0010016003c03885b90009003e000800b06ae00440598019002e006c00e81b100f201dc069800f00662efc11d85f11cda00240018a8b169200a4581401d828a001c00480b3003639b45ba83851515005e0048007005a133c5bd8b7515162d8c07783f7022a07b41ff83f30086005c3f44019800e002400080b300160eec05381450032133c0568b75151601f41c2802a80331da4005401181d60024003800b000227744f484cf005a278c4f080ef07ee)) (q (ReplayFast.packedGroup 1 0x1c5fb8645182e0024688801e800f0004009400580160014000800d1a5e0022002c00101760072000c00b1fe2028c00280150016003402480ef0002) (ReplayFast.packedGroup 0 0x4580750022002c0018001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27982 : (runProg 6 (evenMask 217) (s27982,get4 s27982 0) p27982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h72 h74 h85 h94 h98 h103 h108 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have good : Claims4 f s27982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5278,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z995,Z7022,Z995,Z995⟩,Z2207,Z3270⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5991 u34 34) u98 98),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u119 (R u85 Z1178 85) 119),(R (R Z7354 u34 34) u98 98),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,Z2418,Z3491⟩,⟨⟨(R Z668 u69 69),Z6626,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1402 27),(R (R Z7528 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2592 u98 98),Z3816⟩,⟨⟨Z781,Z6882,Z781,Z781⟩,⟨(R Z1658 u94 94),(R (R Z7767 u34 34) u98 98),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u121 Z2973 121),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5415,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1029,(R Z7084 u94 94),Z1029,Z1029⟩,(R u44 Z2239 44),Z3309⟩,⟨⟨(R u65 Z443 65),(R (R Z6129 u34 34) u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1222 u8 8),Z7383,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u44 Z2442 44),Z3579⟩,⟨⟨(R u10 Z684 10),Z6734,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1501,(R (R Z7647 u34 34) u98 98),Z1501,Z1501⟩,Z2675,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z815,Z6923,Z815,Z815⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z7808,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,Z3089,Z4904⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5677,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z7132 u34 34) u98 98),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,(R u101 Z2317 101),Z3372⟩,⟨⟨(R u91 Z544 91),(R (R (R Z6496 u34 34) u94 94) u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7445 u34 34) u98 98),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2465,Z3651⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z6796 u34 34) u98 98),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u27 Z1570 27),(R (R (R Z7691 u34 34) u94 94) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2778 u38 38),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z883,Z6954,Z883,Z883⟩,(R u101 Z1941 101),(R u121 Z3150 121),Z5022⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z5812 u56 56) u120 120),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1125 85),Z7169,(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2369,Z3420⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6578,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1380 91),Z7474,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2523 121),Z3747⟩,⟨⟨Z759,(R (R Z6845 u34 34) u98 98),Z759,Z759⟩,⟨Z1620,(R (R Z7738 u34 34) u98 98),Z1620,Z1620⟩,(R u119 (R (R Z2858 u103 103) u117 117) 119),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z931,(R (R Z6995 u34 34) u98 98),Z931,Z931⟩,(R (R (R Z2061 u72 72) u103 103) u120 120),(R Z3208 u94 94),Z5116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5382,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1005,Z7031,Z1005,Z1005⟩,(R Z2219 u108 108),Z3280⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z6042,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u119 Z1183 119),(R (R Z7359 u34 34) u98 98),(R u119 Z1183 119),(R u119 Z1183 119)⟩,(R Z2429 u103 103),Z3508⟩,⟨⟨(R u10 Z672 10),Z6717,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1424 91),Z7534,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u119 Z2621 119),Z3841⟩,⟨⟨Z789,(R Z6890 u94 94),Z789,Z789⟩,⟨(R (R Z1788 u33 33) u36 36),Z7773,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u121 Z2977 121),(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z5460 u56 56) u120 120),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1033,Z7090,Z1033,Z1033⟩,(R u44 (R Z2248 u36 36) 44),(R Z3315 u120 120)⟩,⟨⟨(R u10 Z472 10),(R (R Z6254 u34 34) u98 98),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1228,(R (R Z7401 u34 34) u98 98),Z1228,Z1228⟩,(R u44 Z2446 44),Z3599⟩,⟨⟨(R u10 Z688 10),Z6740,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1512,Z7652,Z1512,Z1512⟩,(R u100 Z2687 100),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z6928,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),Z7816,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,Z3100,Z4914⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5747 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1106,Z7137,Z1106,Z1106⟩,Z2329,Z3378⟩,⟨⟨(R u91 Z554 91),(R (R Z6538 u34 34) u98 98),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7450 u34 34) u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2475,Z3690⟩,⟨⟨Z728,(R (R Z6819 u34 34) u98 98),Z728,Z728⟩,⟨(R u91 Z1586 91),(R (R (R Z7696 u34 34) u94 94) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2798,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z905,Z6973,Z905,Z905⟩,(R u37 Z1962 37),Z3173,Z5033⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5847 u56 56) u120 120),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1133,Z7299,Z1133,Z1133⟩,Z2377,Z3446⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z6592,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1384 91),Z7503,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2548,Z3754⟩,⟨⟨Z765,Z6851,Z765,Z765⟩,⟨Z1626,(R (R Z7744 u34 34) u98 98),Z1626,Z1626⟩,(R u121 Z2932 121),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z935,(R (R Z7000 u34 34) u98 98),Z935,Z935⟩,(R u121 Z2109 121),(R Z3233 u55 55),Z5157⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5394,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,(R Z7057 u94 94),Z1016,Z1016⟩,(R u44 Z2224 44),(R Z3290 u56 56)⟩,⟨⟨(R Z326 u5 5),Z6071,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z7365,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,(R Z2434 u103 103),Z3547⟩,⟨⟨(R u10 Z676 10),Z6722,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1428 91),Z7541,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u119 Z2632 119),Z3868⟩,⟨⟨Z800,Z6895,Z800,Z800⟩,⟨(R u100 Z1800 100),Z7786,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u121 Z2981 121),(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z5592,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1038,Z7113,Z1038,Z1038⟩,(R u37 Z2285 37),Z3326⟩,⟨⟨(R u10 Z481 10),Z6294,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1249 u120 120),(R (R Z7424 u34 34) u98 98),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2450,Z3613⟩,⟨⟨Z699,(R (R Z6769 u34 34) u98 98),Z699,Z699⟩,⟨Z1524,Z7661,Z1524,Z1524⟩,(R u37 Z2706 37),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),Z6938,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z7839,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u57 Z3110 57),Z4930⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5796,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1110,Z7144,Z1110,Z1110⟩,(R Z2354 u38 38),Z3385⟩,⟨⟨Z560,(R (R Z6547 u34 34) u98 98),Z560,Z560⟩,⟨Z1348,Z7456,Z1348,Z1348⟩,(R Z2482 u108 108),Z3696⟩,⟨⟨Z747,(R (R (R Z6829 u34 34) u94 94) u98 98),Z747,Z747⟩,⟨(R u91 Z1596 91),(R Z7701 u94 94),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2802 u117 117) u120 120),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z910,(R (R (R Z6982 u34 34) u94 94) u98 98),Z910,Z910⟩,Z2011,Z3186,Z5062⟩⟩,⟨⟨⟨Z247,(R (R Z5869 u56 56) u120 120),Z247,Z247⟩,⟨(R Z1147 u94 94),Z7315,(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2382,Z3469⟩,⟨⟨(R Z643 u5 5),Z6607,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1389 91),(R (R (R Z7512 u34 34) u94 94) u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2574,Z3791⟩,⟨⟨Z772,Z6858,Z772,Z772⟩,⟨Z1642,(R (R Z7755 u34 34) u98 98),Z1642,Z1642⟩,(R u121 Z2937 121),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z7005,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2129 44),(R u119 Z3251 119),(R (R Z5168 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5404 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,(R (R Z7072 u34 34) u98 98),Z1022,Z1022⟩,(R u44 Z2230 44),Z3297⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z6090,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1201,Z7372,Z1201,Z1201⟩,Z2438,Z3563⟩,⟨⟨Z680,Z6727,Z680,Z680⟩,⟨(R Z1469 u21 21),(R Z7640 u94 94),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2662,Z3886⟩,⟨⟨Z804,Z6918,Z804,Z804⟩,⟨(R u100 Z1850 100),Z7803,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u121 (R u91 Z3038 91) 121),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5622,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1069 85),(R Z7124 u94 94),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z2310 101),Z3353⟩,⟨⟨(R u27 Z518 27),(R (R Z6454 u34 34) u98 98),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R Z7434 u34 34) u94 94) u98 98),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u44 Z2454 44),Z3644⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z6784,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u27 Z1559 27),Z7674,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2762,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z6949 u34 34) u98 98),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 Z1934 101),(R u121 Z3137 121),Z4993⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5801,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1114,Z7149,Z1114,Z1114⟩,Z2359,Z3413⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z6558 u34 34) u98 98),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R (R Z1358 u74 74) u94 94),Z7462,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,(R Z2487 u108 108),Z3742⟩,⟨⟨Z754,(R (R Z6840 u34 34) u98 98),Z754,Z754⟩,⟨Z1608,(R (R Z7733 u34 34) u98 98),Z1608,Z1608⟩,(R (R u119 (R Z2854 u117 117) 119) u120 120),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z922,(R Z6988 u94 94),Z922,Z922⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3198,(R (R Z5069 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5974,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1174 u21 21) u55 55),(R (R (R Z7343 u34 34) u94 94) u98 98),(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,Z2406,Z3473⟩,⟨⟨Z654,Z6618,Z654,Z654⟩,⟨(R u91 Z1393 91),(R (R Z7523 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2585,Z3810⟩,⟨⟨Z776,Z6870,Z776,Z776⟩,⟨Z1652,(R (R Z7760 u34 34) u98 98),Z1652,Z1652⟩,(R u121 Z2943 121),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u91 Z982 91),Z7011,(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3264,(R (R Z5187 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5283,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1001,Z7023,Z1001,Z1001⟩,Z2211,Z3271⟩,⟨⟨(R Z298 u69 69),(R (R Z5992 u34 34) u98 98),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1180,(R (R Z7356 u34 34) u98 98),Z1180,Z1180⟩,Z2420,Z3493⟩,⟨⟨(R Z669 u69 69),Z6627,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1421 91),(R (R Z7530 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2593 u98 98),Z3817⟩,⟨⟨Z783,Z6885,Z783,Z783⟩,⟨Z1765,Z7770,Z1765,Z1765⟩,(R u121 Z2974 121),(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5417,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,(R (R Z7085 u34 34) u98 98),Z1030,Z1030⟩,(R u44 Z2242 44),(R Z3311 u120 120)⟩,⟨⟨(R u65 Z450 65),(R (R Z6130 u34 34) u98 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z7384,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2443,Z3589⟩,⟨⟨Z685,(R Z6737 u94 94),Z685,Z685⟩,⟨Z1503,(R (R Z7648 u34 34) u98 98),Z1503,Z1503⟩,(R u100 Z2676 100),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z816,Z6924,Z816,Z816⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z7809,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,Z3091,Z4908⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5723,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z7133 u34 34) u98 98),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R u101 Z2320 101),Z3373⟩,⟨⟨(R u91 Z546 91),(R (R Z6534 u34 34) u98 98),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7447 u34 34) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2469,Z3661⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z6798,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u91 Z1580 91),(R (R (R Z7692 u34 34) u94 94) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2779 u38 38) u56 56),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z896,Z6956,Z896,Z896⟩,(R Z1957 u98 98),(R Z3155 u117 117),Z5026⟩⟩,⟨⟨⟨Z175,Z5814,Z175,Z175⟩,⟨(R u85 Z1127 85),(R Z7296 u94 94),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2371,Z3441⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6580,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1381 91),Z7482,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2529 121),Z3749⟩,⟨⟨Z760,(R (R Z6847 u34 34) u98 98),Z760,Z760⟩,⟨Z1621,(R (R Z7740 u34 34) u98 98),Z1621,Z1621⟩,(R u57 Z2929 57),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z932,(R (R Z6996 u34 34) u98 98),Z932,Z932⟩,(R u121 Z2093 121),(R Z3209 u94 94),Z5139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5383,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1008,Z7033,Z1008,Z1008⟩,(R Z2220 u108 108),(R Z3285 u56 56)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6062 u34 34) u98 98),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u119 Z1184 119),(R (R Z7361 u34 34) u98 98),(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R Z2430 u103 103),Z3539⟩,⟨⟨Z673,Z6719,Z673,Z673⟩,⟨(R u91 Z1425 91),Z7536,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2623,Z3854⟩,⟨⟨Z796,(R (R Z6891 u34 34) u98 98),Z796,Z796⟩,⟨(R (R Z1789 u33 33) u36 36),Z7775,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u121 Z2978 121),(R (R Z4883 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5477 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1034,(R Z7107 u94 94),Z1034,Z1034⟩,(R u44 (R Z2249 u36 36) 44),(R Z3316 u120 120)⟩,⟨⟨(R u10 Z475 10),Z6258,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1229,Z7402,Z1229,Z1229⟩,(R u44 Z2447 44),Z3602⟩,⟨⟨(R u10 Z689 10),Z6743,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1513,Z7654,Z1513,Z1513⟩,Z2688,(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),(R Z6935 u94 94),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 Z1879 37),Z7833,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z3101 u108 108),(R (R Z4917 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5748 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,Z7139,Z1107,Z1107⟩,(R Z2350 u38 38),Z3380⟩,⟨⟨(R u91 Z555 91),(R (R Z6539 u34 34) u98 98),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1307,(R (R Z7452 u34 34) u98 98),Z1307,Z1307⟩,Z2476,Z3691⟩,⟨⟨Z729,Z6821,Z729,Z729⟩,⟨(R u91 Z1590 91),(R Z7697 u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2799,(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z906,Z6974,Z906,Z906⟩,(R u37 Z1969 37),Z3174,(R (R Z5038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5848 u56 56) u120 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1134,Z7301,Z1134,Z1134⟩,Z2378,Z3449⟩,⟨⟨Z618,Z6598,Z618,Z618⟩,⟨(R u91 Z1385 91),Z7506,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2554,Z3756⟩,⟨⟨Z768,Z6853,Z768,Z768⟩,⟨Z1629,(R (R Z7745 u34 34) u98 98),Z1629,Z1629⟩,(R u121 Z2933 121),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u27 Z941 27),Z7001,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2117,(R u119 Z3239 119),Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5399 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,(R (R Z7058 u34 34) u98 98),Z1018,Z1018⟩,(R u44 Z2226 44),Z3291⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z6072,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z7367,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,Z2435,Z3548⟩,⟨⟨(R u10 Z677 10),Z6723,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1429 91),Z7543,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u119 Z2639 119),Z3873⟩,⟨⟨(R Z801 u8 8),Z6896,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u100 Z1801 100),Z7788,(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5599,Z88,Z88⟩,⟨Z1039,Z7115,Z1039,Z1039⟩,(R u37 Z2291 37),Z3341⟩,⟨⟨(R u10 Z482 10),(R (R Z6310 u34 34) u98 98),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R (R Z1250 u72 72) u120 120),Z7426,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2451,Z3614⟩,⟨⟨Z701,Z6770,Z701,Z701⟩,⟨Z1525,Z7662,Z1525,Z1525⟩,(R u37 Z2708 37),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),Z6940,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u101 Z1891 101),(R u57 Z3112 57),Z4935⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5798 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,Z7146,Z1111,Z1111⟩,(R Z2355 u38 38),Z3386⟩,⟨⟨Z565,(R (R Z6548 u34 34) u98 98),Z565,Z565⟩,⟨(R (R Z1354 u74 74) u94 94),Z7457,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,(R Z2483 u108 108),Z3726⟩,⟨⟨Z749,(R Z6833 u94 94),Z749,Z749⟩,⟨(R u91 Z1597 91),(R Z7702 u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2803 u117 117) u120 120),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z913,(R Z6983 u94 94),Z913,Z913⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),Z3187,Z5064⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z5870 u56 56) u120 120),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1148,(R (R Z7333 u34 34) u98 98),Z1148,Z1148⟩,Z2402,Z3470⟩,⟨⟨Z647,Z6610,Z647,Z647⟩,⟨(R u91 Z1390 91),(R Z7513 u94 94),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2578,Z3792⟩,⟨⟨Z773,Z6859,Z773,Z773⟩,⟨Z1649,(R (R Z7756 u34 34) u98 98),Z1649,Z1649⟩,(R u121 Z2939 121),(R (R Z4851 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),Z7006,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u44 (R u10 Z2130 10) 44),(R u119 Z3252 119),(R (R Z5174 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5406,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1026,Z7073,Z1026,Z1026⟩,(R u44 Z2233 44),Z3302⟩,⟨⟨Z406,Z6092,Z406,Z406⟩,⟨Z1202,Z7373,Z1202,Z1202⟩,Z2439,Z3572⟩,⟨⟨Z681,Z6730,Z681,Z681⟩,⟨(R u85 Z1487 85),(R (R Z7643 u34 34) u98 98),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R Z2668 u36 36) u56 56),Z3888⟩,⟨⟨Z806,Z6920,Z806,Z806⟩,⟨(R u100 Z1851 100),Z7804,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 (R u91 Z3040 91) 121),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5634 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1070 85),(R (R Z7128 u34 34) u98 98),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z2311 101),Z3355⟩,⟨⟨(R u27 Z524 27),(R (R Z6456 u34 34) u98 98),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7435 u94 94),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2455,Z3645⟩,⟨⟨(R Z719 u74 74),Z6788,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1564 27),Z7675,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2774 u38 38) u56 56),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),Z6950,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1935 101),(R u121 Z3138 121),Z5003⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z5803 u56 56) u120 120),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1115,Z7151,Z1115,Z1115⟩,Z2361,Z3415⟩,⟨⟨(R u44 Z583 44),(R (R Z6560 u34 34) u98 98),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1377 27),Z7463,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u57 Z2490 57),Z3743⟩,⟨⟨Z755,(R (R Z6842 u34 34) u98 98),Z755,Z755⟩,⟨Z1614,(R (R Z7735 u34 34) u98 98),Z1614,Z1614⟩,(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z925,(R Z6989 u94 94),Z925,Z925⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),Z3201,Z5070⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5986 u94 94),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1175 85),(R Z7344 u94 94),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2407,Z3475⟩,⟨⟨Z656,Z6619,Z656,Z656⟩,⟨(R u27 Z1395 27),(R (R Z7525 u34 34) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2588 u98 98),Z3811⟩,⟨⟨Z777,Z6874,Z777,Z777⟩,⟨(R Z1653 u94 94),(R (R Z7762 u34 34) u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u121 Z2945 121),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z985,Z7012,Z985,Z985⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3265,Z5215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5299 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1002,Z7026,Z1002,Z1002⟩,Z2214,Z3274⟩,⟨⟨Z300,Z6030,Z300,Z300⟩,⟨(R u119 Z1181 119),(R (R Z7357 u34 34) u98 98),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2424,Z3495⟩,⟨⟨(R Z670 u69 69),Z6713,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1422 91),Z7531,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2594,Z3823⟩,⟨⟨Z784,Z6887,Z784,Z784⟩,⟨(R (R Z1786 u33 33) u36 36),Z7771,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u121 Z2975 121),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z5437,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1031,Z7086,Z1031,Z1031⟩,(R u44 (R Z2244 u36 36) 44),Z3313⟩,⟨⟨(R Z455 u74 74),(R (R Z6131 u34 34) u98 98),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7388,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2444,Z3596⟩,⟨⟨Z686,(R (R Z6738 u34 34) u98 98),Z686,Z686⟩,⟨Z1504,(R (R Z7649 u34 34) u98 98),Z1504,Z1504⟩,(R u100 Z2681 100),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z819,Z6926,Z819,Z819⟩,⟨(R u100 (R Z1867 u98 98) 100),Z7811,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,Z3096,Z4910⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5725,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z7134 u34 34) u98 98),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,(R u101 Z2322 101),Z3375⟩,⟨⟨(R u91 Z548 91),(R (R Z6536 u34 34) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7448 u34 34) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2470,Z3663⟩,⟨⟨Z724,Z6800,Z724,Z724⟩,⟨(R u91 Z1584 91),(R (R (R Z7693 u34 34) u94 94) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2796,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z898,(R Z6971 u94 94),Z898,Z898⟩,(R u37 Z1959 37),Z3158,Z5029⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5820,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u85 Z1128 85),(R (R Z7297 u34 34) u98 98),(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2372,Z3443⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z6582,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1382 91),(R Z7501 u94 94),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R Z2537 u97 97) u117 117),Z3750⟩,⟨⟨Z761,Z6848,Z761,Z761⟩,⟨Z1622,(R (R Z7742 u34 34) u98 98),Z1622,Z1622⟩,(R u121 Z2930 121),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z933,(R (R Z6997 u34 34) u98 98),Z933,Z933⟩,(R u121 Z2102 121),(R Z3210 u94 94),Z5141⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z5387,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1011,Z7054,Z1011,Z1011⟩,(R Z2221 u108 108),(R Z3288 u56 56)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z6064 u34 34) u98 98),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u85 Z1186 85),Z7362,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R Z2432 u103 103),Z3545⟩,⟨⟨Z674,(R Z6720 u94 94),Z674,Z674⟩,⟨(R u91 Z1426 91),Z7538,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u119 Z2626 119),Z3861⟩,⟨⟨(R Z798 u8 8),Z6892,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1791 u33 33),Z7782,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u121 Z2979 121),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5490 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,(R (R Z7108 u34 34) u98 98),Z1036,Z1036⟩,Z2276,Z3317⟩,⟨⟨(R u10 Z478 10),Z6260,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1232,Z7403,Z1232,Z1232⟩,(R u44 Z2448 44),Z3603⟩,⟨⟨(R u10 Z690 10),Z6745,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1516,Z7655,Z1516,Z1516⟩,(R u100 Z2693 100),(R (R Z4743 u8 8) u72 72)⟩,⟨⟨Z826,(R (R Z6936 u34 34) u98 98),Z826,Z826⟩,⟨(R u37 Z1880 37),Z7836,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z3102 u108 108),Z4924⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5789,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,Z7140,Z1108,Z1108⟩,(R Z2351 u38 38),Z3382⟩,⟨⟨(R u91 Z557 91),(R (R Z6540 u34 34) u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u10 Z1324 10),Z7453,(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2477,Z3692⟩,⟨⟨Z733,Z6823,Z733,Z733⟩,⟨(R u91 Z1591 91),(R Z7699 u94 94),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2800 u117 117) u120 120),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z908,Z6976,Z908,Z908⟩,(R u37 Z1971 37),Z3178,Z5039⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5857 u56 56) u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1137,(R (R Z7310 u34 34) u98 98),Z1137,Z1137⟩,Z2379,Z3463⟩,⟨⟨(R Z640 u5 5),Z6605,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1387 91),Z7507,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2568,Z3757⟩,⟨⟨Z770,Z6855,Z770,Z770⟩,⟨Z1640,(R (R Z7747 u34 34) u98 98),Z1640,Z1640⟩,(R u121 Z2934 121),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),Z7003,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u44 Z2118 44),(R u119 Z3245 119),(R (R Z5161 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5400,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,Z7059,Z1019,Z1019⟩,(R u44 Z2227 44),Z3293⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z6082,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u119 Z1193 119),Z7369,(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u44 Z2436 44),Z3550⟩,⟨⟨(R u10 Z678 10),Z6725,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1430 91),Z7545,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2644,Z3875⟩,⟨⟨(R Z802 u8 8),Z6897,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1811,Z7790,Z1811,Z1811⟩,(R u57 (R u27 Z3014 27) 57),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5602,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1040,(R (R (R Z7118 u34 34) u94 94) u98 98),Z1040,Z1040⟩,(R u101 Z2304 101),Z3351⟩,⟨⟨(R u10 Z484 10),(R (R Z6312 u34 34) u98 98),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R (R Z1251 u72 72) u120 120),Z7428,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u44 Z2452 44),Z3620⟩,⟨⟨Z706,Z6774,Z706,Z706⟩,⟨Z1526,Z7664,Z1526,Z1526⟩,Z2753,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z830,Z6947,Z830,Z830⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R u57 Z3118 57),Z4937⟩⟩,⟨⟨⟨Z139,Z5799,Z139,Z139⟩,⟨Z1112,Z7147,Z1112,Z1112⟩,Z2356,Z3388⟩,⟨⟨(R u10 Z576 10),(R (R Z6550 u34 34) u98 98),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R (R Z1356 u74 74) u94 94),Z7458,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,(R Z2484 u108 108),Z3727⟩,⟨⟨Z751,(R Z6835 u94 94),Z751,Z751⟩,⟨(R u91 Z1598 91),(R Z7704 u94 94),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u119 Z2850 119),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z916,(R Z6986 u94 94),Z916,Z916⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3195,Z5065⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5956,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1154,Z7334,Z1154,Z1154⟩,Z2403,Z3471⟩,⟨⟨Z650,Z6612,Z650,Z650⟩,⟨(R u91 Z1391 91),(R Z7519 u94 94),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2580,Z3794⟩,⟨⟨Z774,Z6860,Z774,Z774⟩,⟨Z1650,(R (R Z7758 u34 34) u98 98),Z1650,Z1650⟩,(R u121 Z2940 121),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),Z7008,(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R Z2164 u98 98) u108 108),(R u119 Z3257 119),Z5176⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5412 u56 56) u120 120),Z35,Z35⟩,⟨Z1027,Z7074,Z1027,Z1027⟩,(R u44 Z2235 44),Z3303⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z6110,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1203,Z7374,Z1203,Z1203⟩,(R u44 Z2440 44),Z3574⟩,⟨⟨(R u10 Z682 10),Z6732,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u85 Z1493 85),(R (R Z7644 u34 34) u98 98),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R (R Z2670 u36 36) u56 56),Z3890⟩,⟨⟨Z807,(R Z6921 u94 94),Z807,Z807⟩,⟨(R u100 Z1854 100),Z7805,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5641,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1073 85),(R (R Z7129 u34 34) u98 98),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z2313 101),Z3357⟩,⟨⟨(R u27 Z531 27),(R (R (R Z6494 u34 34) u94 94) u98 98),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7438 u94 94),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2463,Z3647⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z6790,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u27 Z1565 27),(R (R (R Z7688 u34 34) u94 94) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2776 u38 38) u56 56),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6951,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1939 101),(R u121 Z3143 121),Z5005⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5805,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1122 85),Z7166,(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2362,Z3417⟩,⟨⟨Z596,Z6570,Z596,Z596⟩,⟨(R u91 Z1378 91),Z7465,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u57 Z2499 57),Z3745⟩,⟨⟨Z757,(R (R Z6843 u34 34) u98 98),Z757,Z757⟩,⟨Z1615,(R (R Z7736 u34 34) u98 98),Z1615,Z1615⟩,(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨Z928,(R (R Z6992 u34 34) u98 98),Z928,Z928⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z3206 u94 94),(R (R Z5084 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5989 u34 34) u98 98),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1176 85),(R Z7347 u94 94),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2409,Z3488⟩,⟨⟨Z660,Z6620,Z660,Z660⟩,⟨(R u27 Z1396 27),(R (R Z7526 u34 34) u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2590 u98 98),Z3813⟩,⟨⟨Z778,Z6875,Z778,Z778⟩,⟨(R Z1654 u94 94),(R (R Z7763 u34 34) u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u57 Z2952 57),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z989,Z7013,Z989,Z989⟩,Z2170,Z3267,(R (R Z5218 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5323 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1003,Z7027,Z1003,Z1003⟩,(R Z2217 u108 108),Z3277⟩,⟨⟨Z320,Z6038,Z320,Z320⟩,⟨Z1182,(R (R Z7358 u34 34) u98 98),Z1182,Z1182⟩,Z2427,Z3496⟩,⟨⟨Z671,Z6715,Z671,Z671⟩,⟨(R u91 Z1423 91),Z7533,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2616 u55 55),Z3835⟩,⟨⟨Z787,Z6889,Z787,Z787⟩,⟨(R (R Z1787 u33 33) u36 36),Z7772,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u121 Z2976 121),(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5457,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z7087,Z1032,Z1032⟩,(R u44 (R Z2245 u36 36) 44),(R Z3314 u120 120)⟩,⟨⟨(R u10 Z471 10),(R (R Z6132 u34 34) u98 98),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7394,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2445,Z3598⟩,⟨⟨Z687,Z6739,Z687,Z687⟩,⟨Z1507,(R (R Z7651 u34 34) u98 98),Z1507,Z1507⟩,(R u100 Z2683 100),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z822,Z6927,Z822,Z822⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z7812,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,(R Z3099 u108 108),Z4912⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5734 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R (R Z7136 u34 34) u98 98),Z1095,Z1095⟩,Z2325,Z3376⟩,⟨⟨(R u91 Z550 91),(R (R Z6537 u34 34) u98 98),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7449 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2471,Z3689⟩,⟨⟨Z726,Z6801,Z726,Z726⟩,⟨(R u91 Z1585 91),(R (R (R Z7694 u34 34) u94 94) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2797,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z904,(R (R Z6972 u34 34) u98 98),Z904,Z904⟩,(R u37 Z1960 37),Z3172,(R (R Z5032 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5839 u56 56) u120 120),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u85 Z1131 85),Z7298,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2376,Z3445⟩,⟨⟨(R Z616 u108 108),Z6590,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1383 91),(R (R Z7502 u34 34) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2541,Z3752⟩,⟨⟨Z764,Z6850,Z764,Z764⟩,⟨Z1624,(R (R Z7743 u34 34) u98 98),Z1624,Z1624⟩,(R u121 Z2931 121),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z934,(R (R Z6998 u34 34) u98 98),Z934,Z934⟩,(R u121 Z2106 121),Z3211,(R (R Z5144 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5390,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1014,Z7056,Z1014,Z1014⟩,Z2222,(R Z3289 u56 56)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z6070,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z7364,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,(R Z2433 u103 103),Z3546⟩,⟨⟨Z675,(R (R Z6721 u34 34) u98 98),Z675,Z675⟩,⟨(R u91 Z1427 91),Z7540,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u119 Z2627 119),Z3866⟩,⟨⟨(R Z799 u8 8),Z6893,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u100 Z1799 100),Z7784,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u121 Z2980 121),(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5504 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1037,Z7110,Z1037,Z1037⟩,(R u37 Z2278 37),Z3321⟩,⟨⟨(R u10 Z480 10),Z6262,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1238,Z7406,Z1238,Z1238⟩,Z2449,Z3604⟩,⟨⟨Z691,Z6767,Z691,Z691⟩,⟨Z1523,Z7656,Z1523,Z1523⟩,(R Z2695 u120 120),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R Z827 u72 72),Z6937,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1885 37),Z7837,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3103 u108 108),Z4926⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1109,Z7142,Z1109,Z1109⟩,(R Z2353 u38 38),Z3384⟩,⟨⟨(R u91 Z558 91),(R (R Z6545 u34 34) u98 98),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1329,Z7455,Z1329,Z1329⟩,Z2481,Z3694⟩,⟨⟨Z739,Z6824,Z739,Z739⟩,⟨(R u91 Z1592 91),(R Z7700 u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2801 u117 117) u120 120),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨Z909,Z6977,Z909,Z909⟩,(R u37 Z1973 37),Z3181,Z5060⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5858 u56 56) u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1140,Z7312,Z1140,Z1140⟩,Z2381,Z3465⟩,⟨⟨(R Z642 u5 5),Z6606,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1388 91),Z7509,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2571,Z3763⟩,⟨⟨Z771,Z6857,Z771,Z771⟩,⟨Z1641,(R (R Z7754 u34 34) u98 98),Z1641,Z1641⟩,(R u121 Z2935 121),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u91 Z967 91),Z7004,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u10 Z2124 10),(R u119 Z3246 119),Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5401,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,Z7060,Z1021,Z1021⟩,(R u44 Z2229 44),Z3294⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z6085,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u119 Z1194 119),Z7371,(R u119 Z1194 119),(R u119 Z1194 119)⟩,Z2437,Z3551⟩,⟨⟨Z679,Z6726,Z679,Z679⟩,⟨Z1447,(R (R (R Z7633 u34 34) u94 94) u98 98),Z1447,Z1447⟩,Z2647,Z3881⟩,⟨⟨(R Z803 u8 8),Z6917,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7795,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 (R u91 Z3029 91) 121),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5621 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1041,(R Z7119 u94 94),Z1041,Z1041⟩,(R u101 Z2307 101),Z3352⟩,⟨⟨(R u10 Z485 10),(R (R Z6362 u34 34) u98 98),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7429,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u44 Z2453 44),Z3642⟩,⟨⟨Z712,(R (R Z6783 u34 34) u98 98),Z712,Z712⟩,⟨(R u27 Z1558 27),Z7673,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2758,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),(R Z6948 u94 94),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1933 101),(R u121 Z3132 121),Z4980⟩⟩,⟨⟨⟨Z141,Z5800,Z141,Z141⟩,⟨Z1113,Z7148,Z1113,Z1113⟩,Z2358,Z3390⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z6552 u34 34) u98 98),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1357 u74 74),Z7460,(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R Z2486 u108 108),Z3729⟩,⟨⟨Z752,(R (R Z6839 u34 34) u98 98),Z752,Z752⟩,⟨Z1606,(R Z7719 u94 94),Z1606,Z1606⟩,(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z921,(R Z6987 u94 94),Z921,Z921⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z3196,Z5066⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5970,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1170 u21 21) u55 55),Z7335,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,Z2404,Z3472⟩,⟨⟨Z651,Z6617,Z651,Z651⟩,⟨(R u91 Z1392 91),(R (R Z7522 u34 34) u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2582,Z3799⟩,⟨⟨Z775,Z6862,Z775,Z775⟩,⟨Z1651,(R (R Z7759 u34 34) u98 98),Z1651,Z1651⟩,(R u121 Z2942 121),(R (R Z4853 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z7010,(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3260,(R (R Z5179 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5413 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,Z7083,Z1028,Z1028⟩,(R u44 Z2236 44),Z3306⟩,⟨⟨(R u1 Z417 1),Z6122,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1206,Z7376,Z1206,Z1206⟩,(R u44 Z2441 44),Z3575⟩,⟨⟨(R u10 Z683 10),Z6733,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1496 u94 94),(R (R Z7646 u34 34) u98 98),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R Z2673 u36 36) u56 56),Z3891⟩,⟨⟨Z813,(R (R Z6922 u34 34) u98 98),Z813,Z813⟩,⟨(R u100 Z1863 100),Z7807,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u44 Z3069 44),(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5673,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z7131 u34 34) u98 98),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R u101 Z2316 101),Z3359⟩,⟨⟨(R u91 Z541 91),(R (R (R Z6495 u34 34) u94 94) u98 98),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7444 u34 34) u98 98),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2464,Z3649⟩,⟨⟨(R Z721 u94 94),(R Z6795 u94 94),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1566 27),(R (R (R Z7689 u34 34) u94 94) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2777 u38 38) u56 56),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6953,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z1940 101),(R u121 Z3144 121),Z5021⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5811 u56 56) u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1124 85),Z7167,(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2365,Z3418⟩,⟨⟨Z608,Z6572,Z608,Z608⟩,⟨(R u91 Z1379 91),Z7467,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2516 121),Z3746⟩,⟨⟨Z758,(R (R Z6844 u34 34) u98 98),Z758,Z758⟩,⟨Z1617,(R (R Z7737 u34 34) u98 98),Z1617,Z1617⟩,(R (R u119 (R Z2857 u103 103) 119) u120 120),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z930,(R (R Z6993 u34 34) u98 98),Z930,Z930⟩,(R u100 Z2048 100),(R Z3207 u94 94),Z5089⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5990 u34 34) u98 98),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1177 85),(R (R Z7353 u34 34) u98 98),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2411,Z3489⟩,⟨⟨(R Z666 u69 69),Z6625,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1399 27),(R (R Z7527 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2591 u98 98),Z3814⟩,⟨⟨Z780,Z6877,Z780,Z780⟩,⟨(R Z1656 u94 94),(R (R Z7765 u34 34) u98 98),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u57 Z2953 57),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z992,Z7015,Z992,Z992⟩,(R u44 Z2175 44),Z3268,Z5261⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27982 ok27982)
