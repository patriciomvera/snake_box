import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s29546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 1044936280432255140) (lf 1117018062114979940) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1695887) (lf 78074720927756) (lf 1695887) (lf 1695887)) (node (lf 62129856913457) (lf 8191345257408394657840) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1206980094170578948) (lf 954870334661230632) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 434227) (lf 1035937876062027806) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 8707854071681992327180) (lf 14698569883) (lf 14698569883)) (lf 8389615675)) (node (node (lf 120407194837147) (lf 1135014321366990912) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026781) (lf 125357748256868) (lf 35738222026781) (lf 35738222026781)) (node (lf 59930430972003) (lf 8781641049076476379150) (lf 59930430972003) (lf 59930430972003)) (lf 3252619)) (node (node (lf 15235063971) (lf 864776900563173404) (lf 15235063971) (lf 15235063971)) (node (lf 12953559217) (lf 1044933530176258074) (lf 12953559217) (lf 12953559217)) (node (lf 128108608659657) (lf 7305703376888051138596) (lf 128108608659657) (lf 128108608659657)) (lf 3260741))) (node (node (node (lf 1204359) (lf 117660831645782) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 7084306414808068325404) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 8559982881516640485388) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 8781541995173441486908) (lf 2007219) (lf 2007219))) (node (node (lf 13892837519) (lf 1008913530458210348) (lf 13892837519) (lf 13892837519)) (node (lf 417831) (lf 8265006128515753967656) (lf 417831) (lf 417831)) (node (lf 139103322218709) (lf 8707556835206096961550) (lf 139103322218709) (lf 139103322218709)) (lf 68726792364093)) (node (node (lf 51131384569869) (lf 963886881576763476) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187765) (lf 12013633548) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307497681061) (lf 108861986488346) (lf 130307497681061) (lf 130307497681061)) (lf 3326221)) (node (node (lf 125905692565667) (lf 783718704340123688) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 16577511494) (lf 125908377215173) (lf 125908377215173)) (node (lf 8255299691) (lf 8781641061171104284708) (lf 8255299691) (lf 8255299691)) (lf 3342681))) (node (node (node (lf 4630814725) (lf 109964250284060) (lf 4630814725) (lf 4630814725)) (node (lf 131404458762415) (lf 900818891990007836) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653364932) (lf 108861046964236) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131061) (lf 8781650085962545086532) (lf 8121131061) (lf 8121131061))) (node (node (lf 14295670931) (lf 1144021519413788718) (lf 14295670931) (lf 14295670931)) (node (lf 2023575) (lf 1035920280788975656) (lf 2023575) (lf 2023575)) (node (lf 123710025195735) (lf 120955809267726) (lf 123710025195735) (lf 123710025195735)) (lf 139104664527037)) (node (node (lf 2080563215) (lf 1026943873429831776) (lf 2080563215) (lf 2080563215)) (node (lf 9298023808194401697964) (lf 1062947927746248716) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9003074083391570215076) (lf 8560136011600552755226) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326241)) (node (node (lf 6912598055) (lf 864785696656195628) (lf 6912598055) (lf 6912598055)) (node (lf 8486466154191170060422) (lf 1112518862144634928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314358828) (lf 129754989428796) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359079))) (node (node (node (lf 13355901063) (lf 1008913529518686238) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605737) (lf 900812295054360606) (lf 35737416605737) (lf 35737416605737)) (node (lf 189124053827670) (lf 8560136003903971360780) (lf 189124053827670) (lf 189124053827670)) (node (lf 16443416757) (lf 8781695135152958406748) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080563219) (lf 963877535123947578) (lf 2080563219) (lf 2080563219)) (node (lf 12416524441) (lf 9298023798844391161900) (lf 12416524441) (lf 12416524441)) (node (lf 6510338141) (lf 8707709957593427836942) (lf 6510338141) (lf 6510338141)) (lf 17114833121)) (node (node (lf 999903581552459926) (lf 1144039662764933220) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325103) (lf 891790799531458574) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266164902) (lf 8560289133987883630618) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391797)) (node (node (lf 57727649128485) (lf 1008911879848591424) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794243) (lf 1112510067527876678) (lf 1794243) (lf 1794243)) (node (lf 110621361578709332567834670) (lf 127558247841886) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3539313)))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 59926672416805) (lf 6198817663272125448220) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040845519) (lf 7305550241306580729868) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792662171696) (lf 8560289146082511536176) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10537246853) (lf 1026927928699289640) (lf 10537246853) (lf 10537246853)) (node (lf 1532083) (lf 6641602578033813061672) (lf 1532083) (lf 1532083)) (node (lf 68725987057749) (lf 8781650055176219508748) (lf 68725987057749) (lf 68725987057749)) (lf 16980599003)) (node (node (lf 8043618172539944263818) (lf 123158725681248) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 136352864600176) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930430971973) (lf 8781695092272004923406) (lf 59930430971973) (lf 59930430971973)) (lf 3383707)) (node (node (lf 29140078370853) (lf 1116978479696379932) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 882803944261713956) (lf 581699) (lf 581699)) (node (lf 128108608430249) (lf 7231970443788607258660) (lf 128108608430249) (lf 128108608430249)) (lf 3211591))) (node (node (node (lf 1335435) (lf 126454038880358) (lf 1335435) (lf 1335435)) (node (lf 130304812884109) (lf 756690506821730332) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933445) (lf 6493992581253686394892) (lf 5704933445) (lf 5704933445)) (node (lf 2023603) (lf 8781641074365243818044) (lf 2023603) (lf 2023603))) (node (node (lf 1450125) (lf 107213927350316) (lf 1450125) (lf 1450125)) (node (lf 1564857) (lf 109962437984296) (lf 1564857) (lf 1564857)) (node (lf 1135030266232520916) (lf 6936714440123032567822) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16980599005)) (node (node (lf 14832345243) (lf 116561319690324) (lf 14832345243) (lf 14832345243)) (node (lf 139100906021045) (lf 1112485874379390988) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132901) (lf 129752707727386) (lf 130307766132901) (lf 130307766132901)) (lf 3260687)) (node (node (lf 125906229469349) (lf 109962438311976) (lf 125906229469349) (lf 125906229469349)) (node (lf 954873085387358340) (lf 16577708126) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040943843) (lf 103365904662576) (lf 16040943843) (lf 16040943843)) (lf 3277149))) (node (node (node (lf 1351813) (lf 1026906486276390940) (lf 1351813) (lf 1351813)) (node (lf 1071961176731410598) (lf 8264979100320919928860) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976631447) (lf 129751768203276) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 8191345269503022563398) (lf 7852564565) (lf 7852564565))) (node (node (lf 12147957893) (lf 963877534721294388) (lf 12147957893) (lf 12147957893)) (node (lf 3825639465) (lf 8264925065921484406828) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 130851414065166) (lf 140202833862815) (lf 140202833862815)) (lf 2089087)) (node (node (lf 6375858207) (lf 1117015865977405536) (lf 6375858207) (lf 6375858207)) (node (lf 4362592315) (lf 806234502782550030) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798886) (lf 8117450182627737239578) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309861)) (node (node (lf 15503532199) (lf 1008900884732313644) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 1044938479656304700) (lf 15638012103) (lf 15638012103)) (node (lf 139104127590573) (lf 122058944790596) (lf 139104127590573) (lf 139104127590573)) (lf 3309929))) (node (node (node (lf 17716789252) (lf 1035935127282958366) (lf 17716789252) (lf 17716789252)) (node (lf 11215908654132681343016) (lf 6420241643651337650206) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6241869907) (lf 8117450174931155845132) (lf 6241869907) (lf 6241869907)) (node (lf 974935) (lf 8781713156148537688168) (lf 974935) (lf 974935))) (node (node (lf 14429659287) (lf 107214866874426) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751533025091634) (lf 8265006131814288850990) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15101321437) (lf 8191237152325639897102) (lf 15101321437) (lf 15101321437)) (lf 17114603713)) (node (node (lf 6509813789) (lf 1144040762276560998) (lf 6509813789) (lf 6509813789)) (node (lf 17114325167) (lf 999877188910473230) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 8781695098869074690074) (lf 66527500755045) (lf 66527500755045)) (lf 3424567)) (node (node (lf 7046832169) (lf 138551888117884) (lf 7046832169) (lf 7046832169)) (node (lf 1925259) (lf 999920075568562268) (lf 1925259) (lf 1925259)) (node (lf 131407411994799) (lf 130857722298476) (lf 131407411994799) (lf 131407411994799)) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 13422911555) (lf 548899) (lf 548899)) (node (lf 33538124849165) (lf 7084261378811794538524) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843407) (lf 6051225687487578062860) (lf 1843407) (lf 1843407)) (node (lf 958563) (lf 8781695110963702595632) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 1135014319756378152) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 8412490009113151242280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492374438441861204) (lf 6051225688587089690638) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816699)) (node (node (lf 1946378253) (lf 126457260564582) (lf 1946378253) (lf 1946378253)) (node (lf 35738221977645) (lf 9150621013826612281444) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930162274341) (lf 7231862351899992031258) (lf 59930162274341) (lf 59930162274341)) (lf 3260681)) (node (node (lf 88253503491431971867082756) (lf 864778000074801182) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 1112510065246175268) (lf 1728707) (lf 1728707)) (node (lf 136904835670185) (lf 7305793448880598712356) (lf 136904835670185) (lf 136904835670185)) (lf 3342663))) (node (node (node (lf 1597603) (lf 138551552573564) (lf 1597603) (lf 1597603)) (node (lf 1062952877965025420) (lf 900814493943431196) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7852433477) (lf 8117306059743079727116) (lf 7852433477) (lf 7852433477)) (node (lf 1859795) (lf 8707755023276515573828) (lf 1859795) (lf 1859795))) (node (node (lf 1269907) (lf 878300895061114926) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 9150539916047970631720) (lf 1564851) (lf 1564851)) (node (lf 1135030266232471708) (lf 8191093037137563779086) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139105067049149)) (node (node (lf 12684861581) (lf 1008923977362178134) (lf 12684861581) (lf 12684861581)) (node (lf 139101174472885) (lf 891811141905858572) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081079493) (lf 8117360110635189665818) (lf 134706081079493) (lf 134706081079493)) (lf 3195163)) (node (node (lf 6641602578041397330052) (lf 1026913084218572840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664488512300269574) (lf 1112496871911751728) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930661) (lf 122057602613296) (lf 68727060930661) (lf 68727060930661)) (lf 3244383))) (node (node (node (lf 122887) (lf 1116999920441557020) (lf 122887) (lf 122887)) (node (lf 1071961176664227982) (lf 8265006121918684200988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108003719927611542) (lf 8117360102938608271372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114405) (lf 8560289158177139441734) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295670941) (lf 1035935128759353396) (lf 14295670941) (lf 14295670941)) (node (lf 8120639529) (lf 7084387488397454164012) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194702) (lf 8191147080333092323342) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 17114816751)) (node (node (lf 122606218076311) (lf 1035953271707844708) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341791) (lf 9530433550) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777095) (lf 8781532969282489057306) (lf 131407277777095) (lf 131407277777095)) (lf 3457321)) (node (node (lf 15503581351) (lf 1135001674298916908) (lf 15503581351) (lf 15503581351)) (node (lf 745539) (lf 999906881429028932) (lf 745539) (lf 745539)) (node (lf 1135037413930598572) (lf 120959567364166) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309933))) (node (node (node (lf 17717067780) (lf 1144001176099864606) (lf 17717067780) (lf 17717067780)) (node (lf 11879702701) (lf 7084333437505344225310) (lf 11879702701) (lf 11879702701)) (node (lf 6376087579) (lf 8781532961585907662860) (lf 6376087579) (lf 6376087579)) (lf 2023639)) (node (node (lf 14429708439) (lf 109964250579008) (lf 14429708439) (lf 14429708439)) (node (lf 855787295844221082) (lf 9297996781644673400884) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504023779) (lf 8117459183229922230286) (lf 15504023779) (lf 15504023779)) (lf 16711950529)) (node (node (lf 158336117096476) (lf 1135043458626453624) (lf 158336117096476) (lf 158336117096476)) (node (lf 4362592305) (lf 1044933529370951694) (lf 4362592305) (lf 4362592305)) (node (lf 66527500754985) (lf 108862657576996) (lf 66527500754985) (lf 66527500754985)) (lf 3375425)) (node (node (lf 128104984289447) (lf 1117009266021957716) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731143) (lf 1112518865097424988) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696983758) (lf 8560172052492199690288) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 107215269855296) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 711654510547943452) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430150867) (lf 7231817308207136849932) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 8560172059089269456956) (lf 2023669) (lf 2023669))) (node (node (lf 9961593105864873598986) (lf 878300894926897196) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685058213) (lf 900815594260381736) (lf 12685058213) (lf 12685058213)) (node (lf 12839492374438441811996) (lf 7231817309306648477710) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2072701)) (node (node (lf 51131384569883) (lf 136352864755832) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311917) (lf 806229005090111500) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307766132963) (lf 8707601877799440515098) (lf 130307766132963) (lf 130307766132963)) (lf 3195149)) (node (node (lf 88255274414894044227608580) (lf 1008893188150919198) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1459221260487139394) (lf 16577331248) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117020816129196200) (lf 8191246171619522560036) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342667))) (node (node (node (lf 303109) (lf 878300893853155356) (lf 303109) (lf 303109)) (node (lf 61026184060967) (lf 7084333436405832597532) (lf 61026184060967) (lf 61026184060967)) (node (lf 134705007206597) (lf 8781388846397831544844) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 8707854102468317904964) (lf 2007157) (lf 2007157))) (node (node (lf 10537345171) (lf 1026927929101942830) (lf 10537345171) (lf 10537345171)) (node (lf 1564823) (lf 9150593959243499175976) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 96766553096206) (lf 69825498701855) (lf 69825498701855)) (lf 16980484317)) (node (node (lf 990895282651873420) (lf 1117010368419266646) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100905971885) (lf 999897532962947084) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229124) (lf 8781442897289941483546) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178785)) (node (node (lf 8412526040113556504708) (lf 1144006674530418728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 990888681219186736) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314408036) (lf 107764756545596) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375461))) (node (node (node (lf 4764852231) (lf 837756401438113822) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688749) (lf 6346436652957855711262) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120885333) (lf 8781442889593360089100) (lf 8120885333) (lf 8120885333)) (node (lf 16980549845) (lf 8560289170271767347292) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087250788484) (lf 1144021519816441908) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16711622837) (lf 9297996777246626889772) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918370892693662) (lf 7305757407988951777294) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 17114587327)) (node (node (lf 122606218043535) (lf 1117018065000661092) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 882783596854009870) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 8191345245313766752282) (lf 131407143297191) (lf 131407143297191)) (lf 3244337)) (node (node (lf 2751782949) (lf 1116991673835913268) (lf 2751782949) (lf 2751782949)) (node (lf 1695939) (lf 1062957276212330564) (lf 1695939) (lf 1695939)) (node (lf 62129856897071) (lf 122060555403356) (lf 62129856897071) (lf 62129856897071)) (lf 3408241))) (node (node (node (lf 1155211) (lf 878300894658461736) (lf 1155211) (lf 1155211)) (node (lf 11879686313) (lf 900825489194090526) (lf 11879686313) (lf 11879686313)) (node (lf 14832853147) (lf 8707754992490189996044) (lf 14832853147) (lf 14832853147)) (lf 16712016057)) (node (node (lf 32437673631771) (lf 1026926277485690944) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 1135017069743407162) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 8781541969884674048014) (lf 15504007331) (lf 15504007331)) (lf 139654889996480)) (node (node (lf 2617548835) (lf 756690509506084892) (lf 2617548835) (lf 2617548835)) (node (lf 11806208975238779568176) (lf 1071955127135223822) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66528037642281) (lf 129753378816036) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 828759099802173604) (lf 123155503775840) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449731087) (lf 1062971569863491678) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712428351662) (lf 8191246178216592326704) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 126454038659174) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 6493893502061884063756) (lf 14966972615) (lf 14966972615)) (node (lf 62129722695729) (lf 8560280138883256778800) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1206988890263601156) (lf 963877533915988008) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 483379) (lf 109961766895646) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 8781641047976964751372) (lf 16846119067) (lf 16846119067)) (lf 8523833403)) (node (node (lf 120409073885339) (lf 1144021520621748288) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311931) (lf 1117018065336205412) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930162520133) (lf 8560289127390813863950) (lf 59930162520133) (lf 59930162520133)) (lf 3318163)) (node (node (lf 1017911383462019235) (lf 109961633005596) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953526449) (lf 12013830180) (lf 12953526449) (lf 12953526449)) (node (lf 128108608659625) (lf 8117360116132747804708) (lf 128108608659625) (lf 128108608659625)) (lf 3293509))) (node (node (node (lf 1335431) (lf 123158389784672) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 900812294920142876) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043744303020015894674) (lf 8707556834106585333772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056439) (lf 8191345264005464424508) (lf 2056439) (lf 2056439))) (node (node (lf 7600842271574514024582) (lf 1026915282369413164) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 516135) (lf 1008916278968844328) (lf 516135) (lf 516135)) (node (lf 123709890928797) (lf 8781343811501069385742) (lf 123709890928797) (lf 123709890928797)) (lf 14020088513050675347548)) (node (node (lf 10478164998020038606860) (lf 1008922877850550356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557187757) (lf 16577036300) (lf 106115557187757) (lf 106115557187757)) (node (lf 125909316706469) (lf 120956614574106) (lf 125909316706469) (lf 125909316706469)) (lf 3162383)) (node (node (lf 125906229436579) (lf 810740302104395816) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111478853765) (lf 16577691740) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960235) (lf 8707863092075386617892) (lf 16040960235) (lf 16040960235)) (lf 3178845))) (node (node (node (lf 1155205) (lf 954870333855924252) (lf 1155205) (lf 1155205)) (node (lf 131403384938639) (lf 810733702350274588) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 120955675049996) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 8707908145663846449220) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537345157) (lf 878304193998700596) (lf 10537345157) (lf 10537345157)) (node (lf 9076653869361316282518) (lf 9150620980841263448104) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862871) (lf 122055320911886) (lf 140202833862871) (lf 140202833862871)) (lf 139104664395965)) (node (node (lf 6375596055) (lf 1035951072684589152) (lf 6375596055) (lf 6375596055)) (node (lf 9298023808194401697948) (lf 1112518859728715788) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9003074085041038983332) (lf 8707709964190497603610) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457315)) (node (node (lf 11342766243) (lf 109962706747436) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489704943750) (lf 882808893070671932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127639781) (lf 130854501072956) (lf 139104127639781) (lf 139104127639781)) (lf 3408231))) (node (node (node (lf 13356032135) (lf 1026907585788018718) (lf 13356032135) (lf 13356032135)) (node (lf 62125695672361) (lf 8264898036627138740254) (lf 62125695672361) (lf 62125695672361)) (node (lf 189124053827668) (lf 8707709956493916209164) (lf 189124053827668) (lf 189124053827668)) (node (lf 991351) (lf 8781713149551467921500) (lf 991351) (lf 991351))) (node (node (lf 10268893331) (lf 1008913531397734458) (lf 10268893331) (lf 10268893331)) (node (lf 16711622825) (lf 109962706419756) (lf 16711622825) (lf 16711622825)) (node (lf 794719) (lf 8781496933888400261134) (lf 794719) (lf 794719)) (lf 17114833089)) (node (node (lf 999903581552459918) (lf 126456924340326) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819325087) (lf 1112497969141694478) (lf 12819325087) (lf 12819325087)) (node (lf 9076870067985174806694) (lf 8707863086577828479002) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424565)) (node (node (lf 3825541157) (lf 116561655562324) (lf 3825541157) (lf 3825541157)) (node (lf 1925315) (lf 1044943977214443590) (lf 1925315) (lf 1925315)) (node (lf 110620845065368920025317422) (lf 129757271130206) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359091)))) (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 33538393350157) (lf 6346391615862070296604) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972559) (lf 8190993956846249820172) (lf 14966972559) (lf 14966972559)) (node (lf 1657386792662138928) (lf 8707863098672456384560) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11610988677) (lf 1035935127954047016) (lf 11610988677) (lf 11610988677)) (node (lf 1466531) (lf 7084324435803647606824) (lf 1466531) (lf 1466531)) (node (lf 53332555767837) (lf 8707908114877520871436) (lf 53332555767837) (lf 53332555767837)) (lf 16980598971)) (node (node (lf 8043618171440365453450) (lf 125357748478052) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 1008923971792142422) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930430971941) (lf 8781713106670514438158) (lf 59930430971941) (lf 59930430971941)) (lf 3178761)) (node (node (lf 55528357437477) (lf 774706007527227422) (lf 55528357437477) (lf 55528357437477)) (node (lf 811075) (lf 1112496871106445348) (lf 811075) (lf 811075)) (node (lf 136904835899593) (lf 8117414159328276348964) (lf 136904835899593) (lf 136904835899593)) (lf 3227975))) (node (node (node (lf 1597579) (lf 126456924668006) (lf 1597579) (lf 1597579)) (node (lf 846773498580074636) (lf 6641602571436743295004) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132995625029) (lf 6936714439023520940044) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 8707863105269526151228) (lf 2056419) (lf 2056419))) (node (node (lf 11812323468) (lf 1116999921515298860) (lf 11812323468) (lf 11812323468)) (node (lf 1515687) (lf 1117002670025932840) (lf 1515687) (lf 1515687)) (node (lf 1008927827197329564) (lf 7231862345302922264590) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16980598973)) (node (node (lf 103914386186381) (lf 1117009268907638868) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021037) (lf 846775145632071692) (lf 139100906021037) (lf 139100906021037)) (node (lf 134705812644037) (lf 130852219371546) (lf 134705812644037) (lf 134705812644037)) (lf 3293455)) (node (node (lf 125905424130181) (lf 954855490180513832) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026930679425286276) (lf 15570722920) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846282987) (lf 107763951239216) (lf 16846282987) (lf 16846282987)) (lf 3342685))) (node (node (node (lf 1613957) (lf 1026927927893983260) (lf 1613957) (lf 1613957)) (node (lf 1071953480082833550) (lf 837755300114546716) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609976533143) (lf 130851279847436) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 8560280150977884684358) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295441541) (lf 1008913530995081268) (lf 14295441541) (lf 14295441541)) (node (lf 8120639541) (lf 6862999537914772619308) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 7231916388498450808846) (lf 140202699612375) (lf 140202699612375)) (lf 14093884496544902529118)) (node (node (lf 52228882915343) (lf 1135030264486920288) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 1112479277443743758) (lf 4362592303) (lf 4362592303)) (node (lf 108203214755541699262988326) (lf 8191237158922709663770) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326245)) (node (node (lf 11745419427) (lf 1026915283241828396) (lf 11745419427) (lf 11745419427)) (node (lf 15638012101) (lf 891820490371940420) (lf 15638012101) (lf 15638012101)) (node (lf 138554371817700) (lf 127556503011396) (lf 138554371817700) (lf 138554371817700)) (lf 3178861))) (node (node (node (lf 145138219270148) (lf 107212987826206) (lf 145138219270148) (lf 145138219270148)) (node (lf 11216124826914795126824) (lf 7084324430306089467934) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8255152219) (lf 8191237151226128269324) (lf 8255152219) (lf 8255152219)) (lf 2040055)) (node (node (lf 10671546515) (lf 1116999922454822970) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 109962840637486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 8560172033800502018062) (lf 1843423) (lf 1843423)) (lf 16980582625)) (node (node (lf 6510092319) (lf 136352529055856) (lf 6510092319) (lf 6510092319)) (node (lf 17114325151) (lf 999897533097164814) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498665) (lf 96768029491236) (lf 57731273498665) (lf 57731273498665)) (lf 3359035)) (node (node (lf 7046897705) (lf 139651399745662) (lf 7046897705) (lf 7046897705)) (node (lf 1053962173398139018) (lf 1044956071842349148) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 140203773485231) (lf 8707709976285125509168) (lf 140203773485231) (lf 140203773485231)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213927677996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 900806797361922076) (lf 59927477723173) (lf 59927477723173)) (node (lf 1843401) (lf 84671790792716) (lf 1843401) (lf 1843401)) (node (lf 1007715) (lf 8781713125362212110384) (lf 1007715) (lf 1007715))) (node (node (lf 9961448981879698046982) (lf 1144021519011135528) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11363716799950966136882) (lf 8486276985408123666472) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839366271999406669852) (lf 84671925010446) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16846250171)) (node (node (lf 4093878299) (lf 13422911600) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977629) (lf 1117018059967430756) (lf 35738221977629) (lf 35738221977629)) (node (lf 107598678076773038304280644) (lf 7305649328194964455450) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293449)) (node (node (lf 88255274414894044227608610) (lf 109961767223326) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1859779) (lf 999897534573559844) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425608) (lf 8191237164420267802660) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 711654512359882780) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763625100) (lf 8264916049926136627228) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510330785989) (lf 8191093036038052151308) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859763) (lf 8781541999571487998020) (lf 1859763) (lf 1859763))) (node (node (lf 1728659) (lf 878307492130979886) (lf 1728659) (lf 1728659)) (node (lf 1466535) (lf 8265105207707556298792) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 8560027918612425900046) (lf 1826911) (lf 1826911)) (lf 16980549869)) (node (node (lf 14832345229) (lf 1026938375871692886) (lf 14832345229) (lf 14832345229)) (node (lf 106115557073053) (lf 1112497969007476748) (lf 106115557073053) (lf 106115557073053)) (node (lf 134706081079461) (lf 8191147086930162090010) (lf 134706081079461) (lf 134706081079461)) (lf 3277083)) (node (node (lf 8412526040113757855906) (lf 1035920283473330216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736546106338197510) (lf 891809487940640816) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722662957) (lf 127555160834096) (lf 62129722662957) (lf 62129722662957)) (lf 3277151))) (node (node (node (lf 188423) (lf 1135014318951071772) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 864776897878818844) (lf 1450033) (lf 1450033)) (node (lf 1108007568553853078) (lf 8191147079233580695564) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114389) (lf 8707863110767084290118) (lf 16712114389) (lf 16712114389))) (node (node (lf 810733705035399300) (lf 107214464221236) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12953526453) (lf 7822257251347178405932) (lf 12953526453) (lf 12953526453)) (node (lf 8265145767599913156766) (lf 8560081961807954444302) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 17114816735)) (node (node (lf 105014032031887) (lf 125353654616164) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 16577052686) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777063) (lf 8191246166121964421146) (lf 131407277777063) (lf 131407277777063)) (lf 3522857)) (node (node (lf 15503515783) (lf 1144008873553674284) (lf 15503515783) (lf 15503515783)) (node (lf 876611) (lf 1112511166905303108) (lf 876611) (lf 876611)) (node (lf 138554371768492) (lf 122059079008326) (lf 138554371768492) (lf 138554371768492)) (lf 3342701))) (node (node (node (lf 106507) (lf 1144021518340046878) (lf 106507) (lf 106507)) (node (lf 106114751783081) (lf 900815593589293086) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967087323) (lf 8117459182130410602508) (lf 14967087323) (lf 14967087323)) (lf 2039929)) (node (node (lf 14429642887) (lf 954870336271843392) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065261234) (lf 9298023803242437673012) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15772459235) (lf 8191246159524894654478) (lf 15772459235) (lf 15772459235)) (lf 139654890193120)) (node (node (lf 1297089473536049180) (lf 1144050657881211000) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4362575929) (lf 1044913186862333966) (lf 4362575929) (lf 4362575929)) (node (lf 66528037642341) (lf 120957285662756) (lf 66528037642341) (lf 66528037642341)) (lf 3408193)) (node (node (lf 101716705222821) (lf 1008923974476496982) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302181903) (lf 1071977669606621276) (lf 5302181903) (lf 5302181903)) (node (lf 1144045712696983726) (lf 8707746005082144538672) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 13423018123) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 9150296715071022415900) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 7305604284502109274124) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 8781532987974186729532) (lf 2056437) (lf 2056437))) (node (node (lf 10671480967) (lf 878304193461829676) (lf 10671480967) (lf 10671480967)) (node (lf 134702859460773) (lf 8264925063722461151272) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709890978005) (lf 8117261024846317568014) (lf 123709890978005) (lf 123709890978005)) (lf 68727732019293)) (node (node (lf 4093878285) (lf 136352865214584) (lf 4093878285) (lf 4093878285)) (node (lf 33538661785629) (lf 1112473779751305228) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108474425541) (lf 96767358402586) (lf 128108474425541) (lf 128108474425541)) (lf 3244301)) (node (node (lf 95119098552483) (lf 1116979579208007710) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459212463387459588) (lf 12617932860) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1117020815994978472) (lf 8707755005684329529380) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3211609))) (node (node (node (lf 565253) (lf 878304192388087836) (lf 565253) (lf 565253)) (node (lf 61027123601455) (lf 783712104586002460) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832804037) (lf 96766418878476) (lf 14832804037) (lf 14832804037)) (node (lf 8389599349) (lf 8781641078763290329156) (lf 8389599349) (lf 8389599349))) (node (node (lf 12147957907) (lf 1035935128356700206) (lf 12147957907) (lf 12147957907)) (node (lf 2023615) (lf 8486529186987256873000) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 103363622961166) (lf 69825364418591) (lf 69825364418591)) (lf 16980484285)) (node (node (lf 1302559) (lf 1135024766928781398) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 1112511163147206668) (lf 139100905971869) (lf 139100905971869)) (node (lf 9003074085041039229092) (lf 7231970438291049119770) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211553)) (node (node (lf 8412526040113757855876) (lf 783720903363379244) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489772093634) (lf 990888683031461936) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429734148749317144620) (lf 120958896275516) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391845))) (node (node (node (lf 10134610055) (lf 109964250300446) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622121) (lf 6420223629252828135454) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967255) (lf 7231970430594467725324) (lf 8120967255) (lf 8120967255)) (node (lf 16980549813) (lf 8707863122861712195676) (lf 16980549813) (lf 16980549813))) (node (node (lf 954862087519223940) (lf 878307492936286266) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12953526441) (lf 8265006130714777223212) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 8117414147233648443406) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 140203773386943)) (node (node (lf 122608365592719) (lf 1135032459752079460) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 882803942785318926) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394310) (lf 8560280126788628873242) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309873)) (node (node (lf 3288670247) (lf 864793393237590074) (lf 3288670247) (lf 3288670247)) (node (lf 1794255) (lf 1112518863486812228) (lf 1794255) (lf 1794255)) (node (lf 69826572574767) (lf 127558113624156) (lf 69826572574767) (lf 69826572574767)) (lf 3441009))) (node (node (node (lf 1171595) (lf 878304193193394216) (lf 1171595) (lf 1171595)) (node (lf 12953460909) (lf 864777997390446622) (lf 12953460909) (lf 12953460909)) (node (lf 14967070931) (lf 8781541968785162420236) (lf 14967070931) (lf 14967070931)) (lf 1121531563521933496)) (node (node (lf 85232590831888008332066826) (lf 1035935129564659776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548349) (lf 109964048597056) (lf 1548349) (lf 1548349)) (node (lf 15772442787) (lf 8191345238716696985614) (lf 15772442787) (lf 15772442787)) (lf 139654621561024)) (node (node (lf 6644080675) (lf 774704908015599644) (lf 6644080675) (lf 6644080675)) (node (lf 12953575613) (lf 1112519959374577678) (lf 12953575613) (lf 12953575613)) (node (lf 13282160193960349040680) (lf 130852890460196) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178821)) (node (node (lf 1044931881915957412) (lf 1117015863091724384) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695943) (lf 1071978769118249054) (lf 1695943) (lf 1695943)) (node (lf 9372022478413690945710) (lf 8560181059691454447664) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 33538393350181) (lf 1117019161626607718) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714439) (lf 6936615359831718608908) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662171752) (lf 8707854091473201627184) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1206988891270258698) (lf 1008913530189774888) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 417827) (lf 8412724190796216795166) (lf 417827) (lf 417827)) (node (lf 9224371956933029675162) (lf 8560289126291302236172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114833147)) (node (node (lf 6862900449933387776138) (lf 116561655914580) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 126457259884646) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930162520101) (lf 8707863079980758712334) (lf 59930162520101) (lf 59930162520101)) (lf 3416479)) (node (node (lf 1351717) (lf 1008892088639291420) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 16577232932) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136904835915977) (lf 8191147092427720228900) (lf 136904835915977) (lf 136904835915977)) (lf 3342661))) (node (node (node (lf 1597575) (lf 125354527252580) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 8264898035527627112476) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 8781343810401557757964) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 8560280145480326545468) (lf 2023651) (lf 2023651))) (node (node (lf 1171597) (lf 1026927928967725100) (lf 1171597) (lf 1171597)) (node (lf 93696104730989123072213014) (lf 1026930677478359080) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218653) (lf 90169483231246) (lf 139103322218653) (lf 139103322218653)) (lf 14020088513050675347516)) (node (node (lf 10537361549) (lf 1026937272601968724) (lf 10537361549) (lf 10537361549)) (node (lf 106115557187741) (lf 792710503654096908) (lf 106115557187741) (lf 106115557187741)) (node (lf 134706081112293) (lf 122056126218266) (lf 134706081112293) (lf 134706081112293)) (lf 3211535)) (node (node (lf 99517413531813) (lf 837761899868667944) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907571875973) (lf 14898937907) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726115) (lf 8781650068370359042084) (lf 15906726115) (lf 15906726115)) (lf 3195229))) (node (node (node (lf 11074117765) (lf 963877533110681628) (lf 11074117765) (lf 11074117765)) (node (lf 131404458745999) (lf 7084387479601361141788) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376054855) (lf 122055186694156) (lf 6376054855) (lf 6376054855)) (node (lf 8389566549) (lf 8781695121958818873412) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147990681) (lf 878307492533633076) (lf 12147990681) (lf 12147990681)) (node (lf 1515577) (lf 1116985074618597416) (lf 1515577) (lf 1515577)) (node (lf 123710025162911) (lf 127552879132686) (lf 123710025162911) (lf 123710025162911)) (lf 139104127525053)) (node (node (lf 4228112399) (lf 123152819290179) (lf 4228112399) (lf 4228112399)) (node (lf 9298010295745849426076) (lf 1071955127001006092) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1892455) (lf 8781496940485470027802) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 11745435815) (lf 954857689203769388) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 1112496872717058108) (lf 13490512069) (lf 13490512069)) (node (lf 130307900350637) (lf 108864805060676) (lf 130307900350637) (lf 130307900350637)) (lf 3424615))) (node (node (node (lf 891803995751956615) (lf 1026927928028200990) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 62126769446957) (lf 8412471989217083588638) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794139) (lf 8781496932788888633356) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 8707908159957497610334) (lf 1040503) (lf 1040503))) (node (node (lf 10671562903) (lf 1026922978950807610) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 1008900882047959084) (lf 16711622809) (lf 16711622809)) (node (lf 794717) (lf 7305793436785970806798) (lf 794717) (lf 794717)) (lf 17114800353)) (node (node (lf 999903581552427150) (lf 1117019164512288870) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325179) (lf 990890333842407438) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 8781650062872800903194) (lf 1908841) (lf 1908841)) (lf 3359031)) (node (node (lf 7046766629) (lf 123158725328992) (lf 7046766629) (lf 7046766629)) (node (lf 1925339) (lf 1112516664597741638) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567638062) (lf 130856782774366) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3391859)))) (node (node (node (node (lf 548871) (lf 3473791) (lf 548871) (lf 548871)) (node (lf 59927477755949) (lf 6420178592157042720796) (lf 59927477755949) (lf 59927477755949)) (node (lf 16040714383) (lf 8559928838321111941132) (lf 16040714383) (lf 16040714383)) (node (lf 1657386792527921200) (lf 8781650074967428808752) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11611119757) (lf 107213658914856) (lf 11611119757) (lf 11611119757)) (node (lf 1466515) (lf 7895981175048344272936) (lf 1466515) (lf 1466515)) (node (lf 68725987057693) (lf 8781695091172493295628) (lf 68725987057693) (lf 68725987057693)) (lf 17114816747)) (node (node (lf 8043618172539877081226) (lf 125357748936804) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 1026943867859796064) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731139018789) (lf 90170288537626) (lf 57731139018789) (lf 57731139018789)) (lf 3211529)) (node (node (lf 55528894308389) (lf 810734804546256926) (lf 55528894308389) (lf 55528894308389)) (node (lf 1614019) (lf 891811143516471332) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 8707709969688055742500) (lf 136904835899561) (lf 136904835899561)) (lf 3260743))) (node (node (node (lf 1335443) (lf 13087473776) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025444) (lf 6862963500321660567580) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6241820741) (lf 7231862344203410636812) (lf 6241820741) (lf 6241820741)) (node (lf 2056403) (lf 8191246189211708604484) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 7896161319033439420456) (lf 1515671) (lf 1515671)) (node (lf 1135030266232520860) (lf 7305649321597894688782) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139105067180253)) (node (node (lf 121506572230797) (lf 1135023667417153620) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557138605) (lf 882803942651101196) (lf 106115557138605) (lf 106115557138605)) (node (lf 134705812644005) (lf 7231916395095520575514) (lf 134705812644005) (lf 134705812644005)) (lf 3326223)) (node (node (lf 125906229502117) (lf 963862689435271208) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 16577822828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1126030764565946594) (lf 108863462883376) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3162463))) (node (node (node (lf 13221798021) (lf 1035935127148740636) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176731410574) (lf 9150422815860589019164) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1108007568553951430) (lf 6936768482219049484300) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852433461) (lf 8707854103567829532742) (lf 7852433461) (lf 7852433461))) (node (node (lf 14295670937) (lf 1026919680415924276) (lf 14295670937) (lf 14295670937)) (node (lf 4362543145) (lf 7084360466799689891884) (lf 4362543145) (lf 4362543145)) (node (lf 122610245099679) (lf 7305703364793423233038) (lf 122610245099679) (lf 122610245099679)) (lf 14093884496544902529086)) (node (node (lf 86441664369572064459407374) (lf 1144037463741677664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 9529876494) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777123) (lf 8560172040397571784730) (lf 131407277777123) (lf 131407277777123)) (lf 3375401)) (node (node (lf 15503515811) (lf 94568201453612) (lf 15503515811) (lf 15503515811)) (node (lf 127556839325892) (lf 1112497972765573188) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307833233580) (lf 129755526299716) (lf 130307833233580) (lf 130307833233580)) (lf 3195245))) (node (node (node (lf 145138219270148) (lf 1116979578335592478) (lf 145138219270148) (lf 145138219270148)) (node (lf 11216124835161333678124) (lf 8264916051025648255006) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6241869851) (lf 8560172032700990390284) (lf 6241869851) (lf 6241869851)) (lf 2089207)) (node (node (lf 14429642899) (lf 1135014320964337722) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559963) (lf 7084387492795500675124) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843421) (lf 8707745986390446866446) (lf 1843421) (lf 1843421)) (lf 16980582593)) (node (node (lf 6510092317) (lf 138551552344176) (lf 6510092317) (lf 6510092317)) (node (lf 1581121) (lf 999877190588547086) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 103365099356196) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)) (node (node (lf 89464347826477860678582308) (lf 963886878691082324) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695823) (lf 1112516666074136668) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 7305793455477668479024) (lf 140203773452463) (lf 140203773452463)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 107214061895726) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 8264852999531353325596) (lf 59926403915789) (lf 59926403915789)) (node (lf 15034073288) (lf 6493947545257412608012) (lf 15034073288) (lf 15034073288)) (node (lf 1007667) (lf 7305793462074738245692) (lf 1007667) (lf 1007667))) (node (node (lf 9961593097067773902854) (lf 878297596391964716) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11363716797751741530148) (lf 774711502401011752) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12839492374438441861148) (lf 6493947546356924235790) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16846119099)) (node (node (lf 6241361947) (lf 13422690371) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311925) (lf 1117019159479058534) (lf 68723839311925) (lf 68723839311925)) (node (lf 107598678076773038304280612) (lf 8117306067439661121562) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326217)) (node (node (lf 88255274378863047984037892) (lf 954849992622374942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1062947929356861476) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425576) (lf 8707745998485074772004) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195211))) (node (node (node (lf 1089541) (lf 878294296783290396) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 8412490002516081475612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832804051) (lf 8560027917512914272268) (lf 14832804051) (lf 14832804051)) (node (lf 1728691) (lf 8191345268403510935620) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 109964250431534) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 9150548923247225389096) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 8707601871202370748430) (lf 69825498701911) (lf 69825498701911)) (lf 16980549853)) (node (node (lf 14832607389) (lf 1035945575126450262) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472877) (lf 990890333708189708) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497435301) (lf 8560081968405024210970) (lf 130307497435301) (lf 130307497435301)) (lf 3440925)) (node (node (lf 8412490009117514285188) (lf 92369178198056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 891809491229130800) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 129754184122416) (lf 68727060930605) (lf 68727060930605)) (lf 3318163))) (node (node (node (lf 319495) (lf 1144021518205829148) (lf 319495) (lf 319495)) (node (lf 26941189365801) (lf 1135017067730141212) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 8560081960708442816524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 8781650087062056714310) (lf 16712114357) (lf 16712114357))) (node (node (lf 954848893111255172) (lf 1116999922052169780) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416622761) (lf 8264979109117012951084) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194654) (lf 8707655914397899292686) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 17114718431)) (node (node (lf 122606218076303) (lf 125357412712548) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 792711607729127438) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 8707755000186771390490) (lf 128108608413863) (lf 128108608413863)) (lf 3178801)) (node (node (lf 8486285992611741450374) (lf 109962840965166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 1044942877702815812) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 127556637229126) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 122891) (lf 878296496611885096) (lf 122891) (lf 122891)) (node (lf 11879702697) (lf 8264925058224903012382) (lf 11879702697) (lf 11879702697)) (node (lf 14832853203) (lf 8191246158425383026700) (lf 14832853203) (lf 14832853203)) (lf 13872496543863466164280)) (node (node (lf 12349284502) (lf 963877535526600768) (lf 12349284502) (lf 12349284502)) (node (lf 9224227824150620029082) (lf 1135017069340753972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789603) (lf 8560181040999756775438) (lf 15369789603) (lf 15369789603)) (lf 139654890193088)) (node (node (lf 158336117375006) (lf 1144052856904466556) (lf 158336117375006) (lf 158336117375006)) (node (lf 4362575921) (lf 1112516660839645198) (lf 4362575921) (lf 4362575921)) (node (lf 62129454227497) (lf 122056797306916) (lf 62129454227497) (lf 62129454227497)) (lf 3440961)) (node (node (lf 128104984289445) (lf 1117010365533585494) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449862223) (lf 1112519964609069148) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 8781532981377116962864) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 13423370392) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 6420223628153316507676) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 8117261023746805940236) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 8117459208518689669180) (lf 2007267) (lf 2007267))) (node (node (lf 11745222791) (lf 878307491996762156) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 7084360464600666636328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218715) (lf 8191048001141289992206) (lf 139103322218715) (lf 139103322218715)) (lf 68727329366109)) (node (node (lf 6241361933) (lf 138551888470140) (lf 6241361933) (lf 6241361933)) (node (lf 68723570810925) (lf 806234502648332300) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474425509) (lf 103364428267546) (lf 128108474425509) (lf 128108474425509)) (lf 3260685)) (node (node (lf 125905424130211) (lf 1134993977717522462) (lf 125905424130211) (lf 125905424130211)) (node (lf 1459221259480481796) (lf 13154803780) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 8191345250811324891172) (lf 1925227) (lf 1925227)) (lf 3227993))) (node (node (node (lf 2483134469) (lf 878307490923020316) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060943) (lf 6862999529118679597084) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443482325) (lf 103363488743436) (lf 16443482325) (lf 16443482325)) (node (lf 8121131109) (lf 8560289157077627813956) (lf 8121131109) (lf 8121131109))) (node (node (lf 14295441555) (lf 107214061568046) (lf 14295441555) (lf 14295441555)) (node (lf 1368215) (lf 1026913081534218280) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664186958) (lf 107761669537806) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16980353213)) (node (node (lf 2080595983) (lf 1144031966183538774) (lf 2080595983) (lf 2080595983)) (node (lf 139100905906333) (lf 1044933529236733964) (lf 139100905906333) (lf 139100905906333)) (node (lf 8707908163813707907236) (lf 7305757414586021543962) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244321)) (node (node (lf 3154452519) (lf 810742501127651372) (lf 3154452519) (lf 3154452519)) (node (lf 7896134315035445444742) (lf 1112510066051481648) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314407980) (lf 122058407919676) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424613))) (node (node (node (lf 11208351879) (lf 963877533244899358) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688745) (lf 6641584558137745408030) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967253) (lf 7305757406889440149516) (lf 8120967253) (lf 8120967253)) (node (lf 16443547861) (lf 8781650099156684619868) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087519273092) (lf 109964250529850) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12953526425) (lf 864785693971841068) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 8191201123528620867598) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 855771350710796430) (lf 1135032463510175844) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 882783600276701198) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394278) (lf 8707854079378573721626) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326257)) (node (node (lf 7046766631) (lf 1008908581313708090) (lf 7046766631) (lf 7046766631)) (node (lf 1925327) (lf 1071964475467087940) (lf 1925327) (lf 1925327)) (node (lf 69826438291503) (lf 129757136912476) (lf 69826438291503) (lf 69826438291503)) (lf 3457393))) (node (node (node (lf 1269899) (lf 878307491728326696) (lf 1269899) (lf 1269899)) (node (lf 12953460905) (lf 1008916278297755678) (lf 12953460905) (lf 12953460905)) (node (lf 16846151899) (lf 8191345237617185357836) (lf 16846151899) (lf 16846151899)) (lf 2056315)) (node (node (lf 85232590957988797898440714) (lf 107215269527616) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026805) (lf 1008911877164236864) (lf 35738222026805) (lf 35738222026805)) (node (lf 8634112179769926238370) (lf 8560280120191559106574) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 138555109933248)) (node (node (lf 10699552943005363372067) (lf 810733705034629148) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953575601) (lf 882803943590625306) (lf 12953575601) (lf 12953575601)) (node (lf 13282196226605860028456) (lf 6936768495413189017636) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3195205)) (node (node (lf 1044936279962468516) (lf 1035953268822163556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1827023) (lf 1112519965414375528) (lf 1827023) (lf 1827023)) (node (lf 62129856946281) (lf 8707755012281399296048) (lf 62129856946281) (lf 62129856946281)) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 136349643374704) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893165199) (lf 7231763265011608305676) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992432) (lf 8781641067768174051376) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887652997285959254020) (lf 1026913083346157608) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1482931) (lf 1008893185466564638) (lf 1482931) (lf 1482931)) (node (lf 1810525) (lf 8707863078881247084556) (lf 1810525) (lf 1810525)) (lf 16980599019)) (node (node (lf 8043492070650799079562) (lf 117661167542358) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504349) (lf 1117019164847833190) (lf 33539064504349) (lf 33539064504349)) (node (lf 55531981545509) (lf 8707908115977032499214) (lf 55531981545509) (lf 55531981545509)) (lf 3547567)) (node (node (lf 55528088969251) (lf 85772108431388) (lf 55528088969251) (lf 55528088969251)) (node (lf 565315) (lf 846775147242684452) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 8707655926492527198244) (lf 136904835915945) (lf 136904835915945)) (lf 3162439))) (node (node (node (lf 1204363) (lf 125357413040228) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 8412471988117571960860) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820755) (lf 90169349013516) (lf 6241820755) (lf 6241820755)) (node (lf 2023635) (lf 8707854098070271393852) (lf 2023635) (lf 2023635))) (node (node (lf 1450127) (lf 1035935128222482476) (lf 1450127) (lf 1450127)) (node (lf 1515699) (lf 1035937876733116456) (lf 1515699) (lf 1515699)) (node (lf 139103053717661) (lf 6493992582353198022670) (lf 139103053717661) (lf 139103053717661)) (lf 16980599021)) (node (node (lf 12684861595) (lf 1026937276360065108) (lf 12684861595) (lf 12684861595)) (node (lf 103916399665325) (lf 792710508217499660) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132933) (lf 127553684439066) (lf 130307766132933) (lf 130307766132933)) (lf 3244303)) (node (node (lf 125905692598437) (lf 864783497632940072) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276696404162) (lf 14899142750) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16846266603) (lf 8781713118765142343716) (lf 16846266603) (lf 16846266603)) (lf 3244381))) (node (node (node (lf 13221601413) (lf 1008913529384468508) (lf 13221601413) (lf 13221601413)) (node (lf 855780697969049742) (lf 900822190524940316) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609976631495) (lf 127552744914956) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 8781713136357328388164) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295474329) (lf 109964250480692) (lf 14295474329) (lf 14295474329)) (node (lf 4362543157) (lf 7084333445201925619756) (lf 4362543157) (lf 4362543157)) (node (lf 123710025097375) (lf 129751902421006) (lf 123710025097375) (lf 123710025097375)) (lf 9335178535360133824700)) (node (node (lf 6375596047) (lf 123158389456992) (lf 6375596047) (lf 6375596047)) (node (lf 9298023808193998979228) (lf 1112519959240359948) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 61029942616135) (lf 7305793443383040573466) (lf 61029942616135) (lf 61029942616135)) (lf 3227941)) (node (node (lf 11342766215) (lf 963864888458526764) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147973) (lf 990895284127760444) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 120959433146436) (lf 139104127639725) (lf 139104127639725)) (lf 3457383))) (node (node (node (lf 145138219270148) (lf 1035914785042776094) (lf 145138219270148) (lf 145138219270148)) (node (lf 62126769446953) (lf 756691606333358110) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376104027) (lf 7305793435686459179020) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 8781713150650979549278) (lf 974951) (lf 974951))) (node (node (lf 10268893319) (lf 1035935129162006586) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 900825490267832366) (lf 1531963) (lf 1531963)) (node (lf 15101321437) (lf 8117450176030667472910) (lf 15101321437) (lf 15101321437)) (lf 17114800321)) (node (node (lf 4362330141) (lf 1135033563021803622) (lf 4362330141) (lf 4362330141)) (node (lf 12819226783) (lf 1112510063769780238) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243941) (lf 8707908122574102265882) (lf 62129454243941) (lf 62129454243941)) (lf 3408183)) (node (node (lf 3825606697) (lf 13423018096) (lf 3825606697) (lf 3825606697)) (node (lf 1794187) (lf 1112518863621029958) (lf 1794187) (lf 1794187)) (node (lf 140203773485287) (lf 129757942218856) (lf 140203773485287) (lf 140203773485287)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 6862900449926877265948) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695945) (lf 8707502790911056789516) (lf 1695945) (lf 1695945)) (node (lf 1007733) (lf 8707908134668730171440) (lf 1007733) (lf 1007733))) (node (node (lf 774704907278172292) (lf 1116999921246863400) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 8264916056523206393896) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 8781713105571002810380) (lf 68725718556701) (lf 68725718556701)) (lf 17114816731)) (node (node (lf 1286173) (lf 126457260105830) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 1035953266137808996) (lf 68723570860061) (lf 68723570860061)) (node (lf 64328745918501) (lf 6493992588950267789338) (lf 64328745918501) (lf 64328745918501)) (lf 3227913)) (node (node (lf 55528894341157) (lf 837756402310529054) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 990890335318802468) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 8781496945983028166692) (lf 128108474212521) (lf 128108474212521)) (lf 3293511))) (node (node (node (lf 1597587) (lf 136352529318008) (lf 1597587) (lf 1597587)) (node (lf 1062946280693858444) (lf 7084324429206577840156) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7852499029) (lf 7305649320498383061004) (lf 7852499029) (lf 7852499029)) (node (lf 2056371) (lf 8560181070686570725444) (lf 2056371) (lf 2056371))) (node (node (lf 1237139) (lf 1144021519279570988) (lf 1237139) (lf 1237139)) (node (lf 2023609) (lf 8265096200508301541416) (lf 2023609) (lf 2023609)) (node (lf 1135028616763703452) (lf 8117306060842591354894) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067180221)) (node (node (lf 121508719730843) (lf 1144030866671910996) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138589) (lf 1112496869495832588) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108474179749) (lf 7305703371390492999706) (lf 128108474179749) (lf 128108474179749)) (lf 3162395)) (node (node (lf 125906229436549) (lf 1008898685709058088) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 882803945067020336) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 120958090969136) (lf 1941613) (lf 1941613)) (lf 3211615))) (node (node (node (lf 1105927) (lf 107212853608476) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 900825489059872796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108007568553951382) (lf 7305703363693911605260) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980582645) (lf 8781641079862801956934) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295474309) (lf 1026927929504596020) (lf 14295474309) (lf 14295474309)) (node (lf 8120705081) (lf 9297969755648862617644) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 8117360104038119899150) (lf 140202699579551) (lf 140202699579551)) (lf 14093884496544902398014)) (node (node (lf 87421577519247) (lf 1035953267949748324) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523358271) (lf 12013649934) (lf 8523358271) (lf 8523358271)) (node (lf 128108608643271) (lf 8707745992987516633114) (lf 128108608643271) (lf 128108608643271)) (lf 3424553)) (node (node (lf 11745419399) (lf 1116987275789402156) (lf 11745419399) (lf 11745419399)) (node (lf 745551) (lf 990899682174271556) (lf 745551) (lf 745551)) (node (lf 138554371817644) (lf 130855037943876) (lf 138554371817644) (lf 138554371817644)) (lf 3244397))) (node (node (node (lf 17717067782) (lf 1135014319085289502) (lf 17717067782) (lf 17717067782)) (node (lf 11216124835161333661736) (lf 774706004842872862) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8255168603) (lf 8707745985290935238668) (lf 8255168603) (lf 8255168603)) (lf 2023655)) (node (node (lf 10671546503) (lf 1144021520219095098) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393243) (lf 900822192135553076) (lf 138001394393243) (lf 138001394393243)) (node (lf 6913040483) (lf 8781532962685419290638) (lf 6913040483) (lf 6913040483)) (lf 16980385985)) (node (node (lf 158333969612828) (lf 139651063988336) (lf 158333969612828) (lf 158333969612828)) (node (lf 4362592317) (lf 1044913185855266830) (lf 4362592317) (lf 4362592317)) (node (lf 62129454243881) (lf 107763145932836) (lf 62129454243881) (lf 62129454243881)) (lf 3350935)) (node (node (lf 128104447402149) (lf 1008922874964869204) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 1062970470351863900) (lf 6375989319) (lf 6375989319)) (node (lf 140203773255855) (lf 8191237171017337569328) (lf 140203773255855) (lf 140203773255855)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 107214464548916) (lf 1138821) (lf 1138821)) (node (lf 59927477723149) (lf 8412426952121298173980) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839167571) (lf 6936669403027247153164) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 8117450201319434911804) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9961593105863866925062) (lf 810742500255236140) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12416622757) (lf 9150359772062875484200) (lf 12416622757) (lf 12416622757)) (node (lf 12839492372788973043740) (lf 6936669404126758780942) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9372081034554964132026)) (node (node (lf 51129237069837) (lf 13423370352) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 806222408020246540) (lf 35738221912093) (lf 35738221912093)) (node (lf 107598678058756990325784612) (lf 8191093043734633545754) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3178765)) (node (node (lf 88255274414891845003001860) (lf 963857191877132318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042021381) (lf 12013928496) (lf 55531042021381) (lf 55531042021381)) (node (lf 1049465172316979368) (lf 8117459195324550135844) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3244363))) (node (node (node (lf 106501) (lf 878297595318222876) (lf 106501) (lf 106501)) (node (lf 1433647) (lf 774704905331245084) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 8707601870102859120652) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056518695862450) (lf 8560280149878373056580) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 1026916381881040942) (lf 14161207443) (lf 14161207443)) (node (lf 1564839) (lf 1008898683024703528) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 8781388847497343172622) (lf 53332690001951) (lf 53332690001951)) (lf 16980549821)) (node (node (lf 121508719730829) (lf 117660831318102) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 1112510063635562508) (lf 103915996946589) (lf 103915996946589)) (node (lf 134705543946405) (lf 8707655920994969059354) (lf 134705543946405) (lf 134705543946405)) (lf 3440927)) (node (node (lf 8412526037914533249156) (lf 1116985076766146600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007083520135) (lf 1112497971423395888) (lf 127007083520135) (lf 127007083520135)) (node (lf 68726792429613) (lf 130853695766576) (lf 68726792429613) (lf 68726792429613)) (lf 3342687))) (node (node (node (lf 581639) (lf 878294296917508126) (lf 581639) (lf 581639)) (node (lf 35737416622125) (lf 1008892085954936860) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510272597) (lf 8707655913298387664908) (lf 6510272597) (lf 6510272597)) (node (lf 16980549861) (lf 8707908146763358076998) (lf 16980549861) (lf 16980549861))) (node (node (lf 954862087519273106) (lf 1135014320561684532) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416622745) (lf 9150422824656682041388) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161129118) (lf 8781442890692871716878) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 17114718399)) (node (node (lf 122608365592731) (lf 1117018061242564708) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341855) (lf 1112492471583473678) (lf 8523341855) (lf 8523341855)) (node (lf 131407143526599) (lf 8781541976481743814682) (lf 131407143526599) (lf 131407143526599)) (lf 3211569)) (node (node (lf 1384489) (lf 1008901984243941422) (lf 1384489) (lf 1384489)) (node (lf 12175328519692063621130) (lf 1112516664463523908) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 69826572574823) (lf 129755660517446) (lf 69826572574823) (lf 69826572574823)) (lf 3309935))) (node (node (node (lf 221195) (lf 878297596123529256) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 783713204097630238) (lf 12953460911) (lf 12953460911)) (node (lf 16846135515) (lf 8560181039900245147660) (lf 16846135515) (lf 16846135515)) (lf 16712114409)) (node (node (lf 1269787) (lf 1008913531800387648) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450842) (lf 9298023806540972556346) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15772475619) (lf 8707754993589701623822) (lf 15772475619) (lf 15772475619)) (lf 1144052860462039232)) (node (node (lf 158336117375004) (lf 711654513232298012) (lf 158336117375004) (lf 158336117375004)) (node (lf 4362543153) (lf 1062947927880466446) (lf 4362543153) (lf 4362543153)) (node (lf 66527500738601) (lf 127554355527716) (lf 66527500738601) (lf 66527500738601)) (lf 3522881)) (node (node (lf 128105521225897) (lf 1035951069798908000) (lf 128105521225897) (lf 128105521225897)) (node (lf 6375989263) (lf 1044957171353976926) (lf 6375989263) (lf 6375989263)) (node (lf 1144045712696787118) (lf 8117459201921619902512) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 116561320018004) (lf 1138823) (lf 1138823)) (node (lf 130304812916909) (lf 6862945485923151052828) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698602707) (lf 8191048000041778364428) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 8560181066288524214332) (lf 2007251) (lf 2007251))) (node (node (lf 11745353871) (lf 109964250415148) (lf 11745353871) (lf 11745353871)) (node (lf 466983) (lf 900825489865179176) (lf 466983) (lf 466983)) (node (lf 139103053766869) (lf 8559982882616152113166) (lf 139103053766869) (lf 139103053766869)) (lf 68727329366077)) (node (node (lf 6241624093) (lf 139651400097918) (lf 6241624093) (lf 6241624093)) (node (lf 68723570810909) (lf 1112479277309526028) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307497681093) (lf 107762474844186) (lf 130307497681093) (lf 130307497681093)) (lf 3293453)) (node (node (lf 99517413499043) (lf 774711505085366312) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940565910645915652) (lf 16577495108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 8707854084876131860516) (lf 7449976939) (lf 7449976939)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 109961632899100) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 7084360458003596869660) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443416773) (lf 107761535320076) (lf 16443416773) (lf 16443416773)) (node (lf 8121131093) (lf 8707863109667572662340) (lf 8121131093) (lf 8121131093))) (node (node (lf 12147990675) (lf 1116999921649516590) (lf 12147990675) (lf 12147990675)) (node (lf 2023591) (lf 9150611973642008690728) (lf 2023591) (lf 2023591)) (node (lf 105784551419033653416149022) (lf 108861181181966) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139104664527069)) (node (node (lf 6375596059) (lf 1026943869671735392) (lf 6375596059) (lf 6375596059)) (node (lf 7084401006900703232156) (lf 1112516660705427468) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003056068993060733092) (lf 8117414153830718210074) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277089)) (node (node (lf 6912548903) (lf 837764098891923500) (lf 6912548903) (lf 6912548903)) (node (lf 8486430125394151096454) (lf 1112511165563125808) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590572) (lf 127555966140476) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3457381))) (node (node (node (lf 13355835527) (lf 1008893187278503966) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446959) (lf 7084306415907579953182) (lf 62126769446959) (lf 62126769446959)) (node (lf 189122443133012) (lf 8117414146134136815628) (lf 189122443133012) (lf 189122443133012)) (node (lf 16443547829) (lf 8707908158857985982556) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 954870335869190202) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 9150449846254446313516) (lf 16711688377) (lf 16711688377)) (node (lf 6510338141) (lf 8560136005003482988558) (lf 6510338141) (lf 6510338141)) (lf 17114833145)) (node (node (lf 999886538786652302) (lf 1144039659006836836) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 891790796242968590) (lf 17114341567) (lf 17114341567)) (node (lf 9076843046387410583718) (lf 8781641055673546145818) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375413)) (node (node (lf 3288670245) (lf 109964048924736) (lf 3288670245) (lf 3288670245)) (node (lf 1695883) (lf 1112519962998456388) (lf 1695883) (lf 1695883)) (node (lf 110621361578709332567834702) (lf 130856648556636) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3482023))) (node (node (node (lf 1155085) (lf 109964250382376) (lf 1155085) (lf 1155085)) (node (lf 864788446912544936) (lf 1026930676807270430) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967070875) (lf 8560280119092047478796) (lf 14967070875) (lf 14967070875)) (lf 8523849851)) (node (node (lf 85232590957989897410068490) (lf 1116999922857476160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738222026797) (lf 117661166862422) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 8707854072781503954958) (lf 1876069) (lf 1876069)) (lf 3162371)) (node (node (lf 11208532131) (lf 837755302798901276) (lf 11208532131) (lf 11208532131)) (node (lf 12953559225) (lf 999897533902471194) (lf 12953559225) (lf 12953559225)) (node (lf 136904835916005) (lf 7231916400593078714404) (lf 136904835916005) (lf 136904835916005)) (lf 3227973)) (node (node (lf 1044936280432255142) (lf 125354527031396) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1958095) (lf 5682236762817187397644) (lf 1958095) (lf 1958095)) (node (lf 62129856946225) (lf 8781541988576371720240) (lf 62129856946225) (lf 62129856946225)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p29546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ebe0a782c29f5b11d431b4fab807e1c027a3c6f91e8e1bea398c7fb0e613de6037873f9ef21cfa7d4c2db07093b4e24a81770f4b3b4c3d24fa7886a18da7d2c23103750ea61c683a89f4734fc60b811518bd34fe088811d1a7d3e861078c3c9f3f1c3438cc7fb0e313e760d381fa9f370e441f54f99841e37027cbc38d009a0eaa7cac0371f013cae03e8f2a9ce70a2473947a98f521f543c04f9388e612aa7c8c6a10b793a9601b81e901063a9413742458dae09142fb4f8f9e8a12b217ac28906c60bd27c6c11b0226047c60e4f8b85120bd27c4c6371ea60e4c1f54f879e7205ba7c2c37504d91f163f987c48ebb1dbc3ae4f7b802a3dea7c1c4190c6d3e060f48e868fcb1f9430b4f7f8086049405880da9efb03941b3815c9ef7008c0d84f798faa1c427bbc03f0a121c027bac4e509253dce2098afa9ee307a40374f6f82223db609f870f89c605c2038c7eb0e1e01be038800100dd3dae2168ee89ed339c416e8f6785720e127b2c26f1ec71c3c3f587589ebb0e347ae4f6181ca39c27afc71d1e7205da7aec04b07591146268867101e211427adc1c504913d663be873a85e70a24179472f8e5e1fe439c47418ede1d027abcf5307d53b9e3388ee69eab3acc34b4f538b5616a431b4f51809e01a27a7c37502e53d3616983849e9706dc14b82c29e931b542fb4f478c9e1b1a7a2c68b05e53d0e1c986369e83138c0bb4f3f85ba0e1279ec20d041631e2390c76f0e413cee36885f69e731f5439f4f378ff61e9279ac67108a13cce23986d51e6313a426b4f2f823e1252796c07d01623aea795c0b108fe041a794c03701053c9e338866d09b53c96338866d09a13c8e15986330ab93c862a885f48f931f241ce4ecb806e01aa399cecb01a91ade3ea87328d571aac35b86368bf7091c2fd4f1f9e32020a78ec6a1042e04842de8e7901093c6e146828b00653c6673c85bc9e2f077c0c84f1586fe0b0a753c03703d23a9a789c551078e0efa788c6990b791d6e3da875a9e1f0f3c2494027804e00640474f0d809610ec1d447d1837e39aa26cc7b50fa1135617080f485e313641ed84d4853b03b4227419f85120c9c14e82f10092067c05880329e1719fc33285db0d993bfe03e82891dfd1c8e39187f90e153c2603e807b02bd3c1e0288f0581063c0e38c87fb1e031c3403447998f320f5a77fc36305e11d8603d87609dfb1c6c77dc06b1df31fac38747cd8ff61f323afc75f05253bde1ae86f89deb138c6d84ef3879210524f8c02b0052005c00f83df01d227c2778c11d1a610bae14182ea9ddf01f403d8871855a0aa40ae485980f601e4055480786920d3c42c8ed910e1201640388049ddb06dc1174eeb88e2052c07d477d8ff61df2774c3871dc700fc77180809dcf10642284ee5870e020c771c39b10071c843b787848eef1ddc3bc88028ec71fcc3b1476b900e1daa770c07d06523ae276dc1c90abd1d861ad8eda8e0b1c143b082929dbf146431b4edd82c60a4a76dc1c504e6091a1b4c3690be93b661b28ed885270a0414947518fbe1d42264c07d00f613240af4ed980fa0a2434882f88fe31fcc3f847e380fa0a243f14ed78ea21f7c3fa416385921fba0afc15f0572058a76ac1710e323b4e3fd873a8e0f1c1c3bb4ed19ab6044463f47e386b20bc23e3c7df0f8d1c2638487e30c2d3b3e278855e8ebf1dcc164c7ff0ec10776164828103ca07743af82948ecb1c243b282a48e9f1fcc3a747c1900e1f023eec7df0fb93b3634286369d970cbc06c4ec982ba134a763c2890cda1a4431b4897912e062c0c488cc912f228c0c688969d8b0a1c14e4ec3853206da760c0791d7f35ac6da821518750ba610b8da8849b1a0414182e88497092c15b824c938b273c22e89c49d7b05fc0ea4ebb88f2041a75cc2890d160bda75bc67101d210642274eb58cd619444fa4eb385120bc2171c66b05c53ac632c86c69d070a947418770955b19ac55645438cde073427c855c8a7b14f430e854285c70b8c329867a9d5f197429c4ead85c207fa755cea30a121f263c1857b0e071c0c3e44ab99d423a8c55ac7cf0eff1fac3bf479b8efa1fec3cd4ab3808e0eaa1dfc38f077d2ac61708aaf81d203d24fdc6d509d617dc1f284d0840307242b041fb83f60aac10049f585c619ea4f8c0e501c6134c1f3803293db27b44f889f508ae27ea556c2e50cf527ce4f98ab51572115c55849f393e62acc22c8aae93e7116c22e8aac93db27b44f9845913dd27b622d845d13d93aa60e884f10ab93a9e041826b1d4b1c643fd87569d470e1c284803b07391c06041871b0e021dfc1ce4ea18a1216ea74fc71d1d3b1f543d44e9b870e1444020839c9d33195c31b4e97807207940354e958b460faa749c7830e931ed43a44e9188f618da747c5a30b993a3611e80969d1711fc1f54e77807a39dc0414e898d4216fa041c07301053a1e02b806a812f01d404b47878ff21e1a742c5ff0b751d7e152875f1d07201c3b24e818e2e39fe3fc87229cfb1fe43974e7b8e621fec3924e798fa21ed438f4e77832a1c6c3a3c7eb0e8d39d61a4828305fe0ba205cc0b9018600ca739c3650d220bd20d5c19d035600ca738c2dd01e92c5633685ed158b07442b14ac3958a2c542ba8ac2958b159c2b58ac49cdf023411a41f781d2113a0f8c1f703e20b0a736c2c705fa0de2735c4ef0a91) (ReplayFast.packedGroup 6 0x73427c8182a163144474250af88ca124a856c13b1f953a162cf8e848f370e6c3cd845ea157195c29d50a98a664122853c3f50e8542960888471027e12fc3d787b10e621e2c07d80090761428e2118636a097412c04350a1886a412284fc15902b60b0a210c4211e69427612d8a8ea13704a484cc0b10215425e7e281ba9fbf06ec02b83ef088a3f7a84ac3eb02161a4c179509388e612a27e2c70d0e323f12224c4490845424605984470845423e2978f8ea11b068c019508b85520582844c13f08e203ea843c05b00ba0b0a842c04d090612047e983ac9fa30fc47e84faf82a63eba841d04907d5420677484da8e5f11b409e80fb0e5e05c283fc0511e051ade236813d0d6e03ea83ecf531d1541ee7cf81baa0a70e3c8295079828e138c83bd06f20eb05c4839cf390e5141c63858e7f20dd3c4e0948f12a0df0fdc0a38094a0db01641f9813d02223a0604a8e81010141ae35f843d095d41a62d18e8b80fa3a2a833c4af021641961b187bea0c714d480d506183ca3a1a82fc0d501b6039416b80f4a0bb00fc284905ba0960202736c4051cd94166021808ea0af15442cb5055844e011404750538b463eb2828c2070105413e069866101a9413634582f4a097200c1ce50498b4e411e2d28636a08b034c06a86611d89410e1d982370a8a17d2820c36d04dd40fe3ad826aa07b11141d8503b8fae18dc2d383eaa0731d9c3d75037871a0faa81ac04b07553c862d184051e4140ce746872300cd405e1fb9016a06302cc211502f805a06d2816c5351f2d406680c8fb6a057081c0ef8f2901bb01c438d40d781ba006406b5029806e07947fd8fc71d95409e28f853107421f5c25790258b860faa811c4810c6d40867cf80829f371afc35687d71f3618da80fc049036a00b406a501d86c21efa80dc5a3043a173280ccf9f1e51405e0a58094a02b1acc31b50138d72172a265c41f0996113a808c6dd0df1403e02685350759403637e86fb0d0a1b721b2c3650d221b7276fc5251dbd3a9e3008ea6a01713c42ae500987ba1732803c05b0585401620c844ea00703440d94e8d87f23a32800cfc707353f9e2338fe69fff1c840404ffd8f0e1dea7fdc50d07393e2e1b08f8a9ff312fc3d9878c9fef1e1c3854ff58086036a7f9c6d509a13fc607580ef00653fbe73f80948d6f1adc39480949fdb1a642df4feb8aa20eea7f4c50b0af53f9e26f84929d1710247454fe58cba14ea7f1c42507593f8606a865f035a0b5c7624fdf8e161e1c1d84e8d80a23a327eec3e50be115360c0854c9fb7101c02f823701453f66216839a82ff05fc0194fd7886e18da7eac3d509293f4e29185370c6d003e73e846d01f6003c3a14fd18a8e0eca7e7c3b30bc7178c3da878e9f9b01440344fcb8162041a7e2c03701013e3e025843b07593dde01f839a9ed711147354f4980a202527a2c20f1e51153628e854d09f93cee02880969e67101c02f80a29e2702c406a4eeb89ae3ba6348836505e51f7e0a587df1dc7002404a45e58b3e08f42f24e6d8aa20efa3dec05f0f7939ae02c83b093f7014438b8e7f012d05f60be87688fff0a247c747c9870e1f223fec0e501e91fee0398ee28ff301cc7b547f3870e3dda3f5c0731dd11fa620489fa8e030e1c3804245881a09123f3c5ab1e751f962048f488fbf01dc77547d18cce1f4233ac6671cd5152e333854a8a93199c2a4439b870e0e6a1cfc387073d0e661c38398873b0e1c1ce46638cc619d2367c6650d9d1b2e33286ca8d9b199436640ff80ee03fa07ec07701f90ece1c483b281f701dc07d409980ea0262148c28105210a561408294812701d4049409580ea02521d8c38907611f561a48e6c810301cc040408580e60212043c073010d1efe1448f448f7b1014789477988123cca3a9c7790ea5185e3f98616854b1fcc152476f8fe61ef23a5c76f0e951cb63b7872c8ecf1fec3b347458ff61d120bec7df02f91eee3ef87be8f5b1ffc3f2479f8ffe1ff23cec7ff0f751db63ff876c8f2f1f543cf47958fd61e723c5c7eb0f151d0e3fc874280271fe400947938ff21eb230bc7e70c2d1da63f4861687af1e5c1eb47678f2a0f5a3a1c79307ad0a963b482a48dff1d9c152417d8e8605f2009c6ff00253c2e1aa8f0a9db719bc76d429d88420a72767c66f1d9d3aee03e8eba93eb19ac4fa4ea98cde3aa2100c66f0401042603e8108820b01f4082410b80fa042a086c07d02190f0e1c783c287770e3c1dd40a380f6028a17cc28905f10bde14482f68dbb19b436e410780fa041a211c3910845023e03c808e8cf719ac33d455f8cde157a562c66f1589158e33785628ab719bc2ad455d8cde15722b0c66f0ac10f061c783c0877b0e3c1de44fd872613f21d3c38d074d0eb61c683ac87570e341d541838516060a0fbc67103ed1136338844c88ab19c422a444f8ce2113a229c67108a53c8e1c68fc48c5318a47914807869a201a75ac58d1d692ace1c68ab29f93109425547b38faa1eca7e3c77d0e193f1602684390a6e0eb27d6c40507d51f5e23b8fac8f6b1ed43eb4fc38a3614ac31b4fc1809206d2380c03f042a14443804fbf8b3e17927decab50b753eee62d850918c13c361c68f0c8e2b1dbc38a4fb9842a35b27dbc0571d953ed627281768377015c03441b38376006c0d94fb38cae1b1a16ec2d305ba034a7d8c41b0909)) (q (ReplayFast.packedGroup 6 0xce425752078d76173a902c3611d65480e36285ce87af1dfc1eb5201871e0e448ce51ff821e3f2a3dbc65315591d5639687b6813302643aa826ca3fb047404251fb826e479a828c03d20a11b0e36186369e6311cc1fe8f30a3f3077c103826ea3ef0bb4124476580a61d928fac05300cd47ce02f8032a3e312b425583eb0d861ac421a8f42a3df04446a751ed9d1a08f48f6519187ee46428f6c75504d5479e02291e6a3d718dc7a983932279054e0a980b1212947a61ba811f1f69479e111808ea3cb0b840fc47058dfe192c38251e3830600ca8f0c0591fa13fbe7f780688a87008c2a183bea0c300e483051cd87e247322f1c3f10bc64732743c4f10ab50f3e02b81739d0e3fdc7e84093827a05cc39d87390e6239fc04c8093079e002407d51df853206c28eec05f1cd9476e0939104a3b314cc2908636852b0b2c14a51d787f60f328eac6a10b3e3c628e9c1bf0a9713bc2a551d1828e2b42735c3f31cd5410e29482271d1d025e02c8e7f0f0e410c04b50df9ed6016486f87909ff3015c2228ff90761473e236811501f5458e08d8086a1b7119c3c98e7f09c241bc0a3804f21b539ae3c38e7f00b239ac04a844322c540a60289028a39b015c1d951cb83be01aa8e4c20f01053f260878fc8a12f00dc08e90968f530e6c3d48490a38f03c422751c58a52174a8e1c3c50751470624a8fff9ffe1eaa8dfc4eb082945868b08086a37b1e9c3bf8398a3771aec2e951b988e613a488951b7823a46d68b08084a3670f1c7cb46cb8cfe1b2a8d8c0e509a546be02383ac8ecb01543b251ad84f208c28d5c3f1076146a6016801b01b1469e01d8fcca34b023411851a3831236527d6c38f1f5946860889154a33f017c20383bc9fd710147f5519d81d23cd28cdc2b9055203d2208c411077945a61f99168a3330144782c0371e09465e02480d9232b00b40db519387e639aa8c8c14b1e91461e0eb806e9a0f04d406b4cb39a0e32ac65985091969341e8c3850d0a22341a8c3cced0a1633aa583c0cb017a00ca516c44f13d90c6e7e98317809a0eb2185c31706360c2c5764a2b945a2aac51582fd145d2aae5168301060e2b32553cb07155615b4553516b843a44fa568c0511fde01aa565cde7042e36fa516ca2d15960c4c5684c6384160ba46da4ae195c2461c6314ae195c20ba461d4ae19b1a315a56cd16b189d2b3e8c88ae1159e0bf456c5191a3222b441848acca3230c0c18a8aca81cf07944f940e381ce038c019518f807601a28c6c03f01053fd6143828d1fe9462e35e84b0a313078455e5187841e36328c2c5110a1631b23efce7d1cfe0fdc3ef51838a321f5a82dc03f20b5460607680329afb085c10a8d7c9b1b36346f582111b0d363610582071b19318e8bf8c63040a30da61acc350a22322a30ac8050cca0d548a586150ec92be618f830715f145fe1078209041a30aa8bec3e50b95434632090d0960f15e42b78b069dcb00fc772517b87ca0f6c8bcc66f0cda17c28bbc05100d545d603083bea2e701240694c0399a6300c3f98ccaa2e30f841f382b500ca3c6a8b7c3e507b61b9c2f8516d8b0a19ea581c5811d9d02be02480d701aa0a1c0574b01a2da2c0c580857716112c0e2ba8579160545b65548aab0ae62a928b5c44518a545a61f78d04a2cf0ffc20a5165841e17fc2de51638276134a771cee301f5458674f8492a2bf11b408a8f74a2bb3ce40b8515b9d3a126278ccf19010d42961f78445214945661cd87a90925455e02b83b0a2ab00fc04051538b2227d2084c47f02114546343868907d5453e17280f4a29b027c0b2514b86aa1b328a4c015004606e28a3c6fb0df2193c4fa510d807a142c8864fab870e3eaa8a2c68305d5450e33f86cca2830c54149513f8b46173a89ec47308120faa89dc03d042a020a88ac389222944e62bd87030f1d44de1b586dca26b108c82350cba1963f2a899c6d50df544c62399110a25f0f942e6512d87ca12aa895c4e91fe544a60218133011d449e21f8fd6a24b11fc891c1251f95448601b911f823a020288ec4790215446e34c84ac9fe710247f94fef9fde1c2a88cc66b0b29411e2e985cd0d0e411a88bc2151b811d2e3a587d2a22b3f442cf90e6a2271ae425451118816134a887d0311ea544362dd8e7901051d9e23687668eab39fc3aa43c1871e13d4278803307820efc201829ca1b30e3c86c510b88fe0592884c1ad01ad3f6601d8fd8a20f1df41cd4f0180763c02882c1551e55440e1ed80a11f953f860238fe0a1bb197c86e40af815e0b0a880c39d0f061e143a4871521ff065487ec00b00d543ee179869307d543e63018ab8a1a710b486950f780723f7a87ac04121e13a4e7498194a1e700ec878c42d1eea1ea41cd50ef8e2a01aa876c47d08f642fa875c0410a220e7a874c05907e60252873c78b07ad4396271814721c70fdc02c844521c312fc3db90df8e5a41ba7f0c0b11efe3f8404750dd835a3b1286dc4bf08860ef286cc4051ead435e11e8098a1ab042c8328106a1a70e6c3d48fe6a1a30b2c33150cf857a0922866c4ad095619643438636a1970d8c08550c98f3e1a92863c2091d0943163cb878c9d073a0c1bc50c38e7e05c283bc14709c241da860c483090242fe28f85310c6d42f67f3906f0e5a1eaa85dc3f3217304f47a450b780a241e285ac52f036d3dd62168f74a167) (ReplayFast.packedGroup 6 0x481633880f105854466337911886630cc40d951df8cae14fa8eac11d20b522de02088b690930fc442451d1842e47521e0c62507811ade08a86b68e5f0454397400f80ee003a264c64309913fe61f78ff8a1bf0fcc86f4aab87ee4742185c30b1555443610a910c9fc33f848d745e58bfe179278ec0731e390a0601c82808ed70b2c3b54f6b87e63daa8b1c03722c5318e17d8c629afb083c6be42e9841e0ba27dcc2171f7145c61599170a29b0d9c8a64ffb80723fea80ec4fb2039474e1a786cea37f0d4c90a456b8ad6474a14ac641052946b61fe91bea2db194c8b6514581d2453a3e8c56b0fa13ef67de839ca22f0cc49165115808e0ea2877c0e91dcd15362d4854c853b19c414e50e18d8a087c2e750db853206ca73dc6c50ba503fe73d80fea1630e3c1f550a781ca0592838c6b90959419e3628f42a07b119c25f501d8d2616b27e4c80322a93e8e32f853886d30da42f84f9f8092477a7cacf771f9245527c6c047011d3cb60948f2c9e2f13b420a4281850a0a0478b4f7d80ae463a7abc20921613d0e23c812f095d1ffe27387fe9e13110c2694eff88060faa05dc0bb0065127624e83ea9db319cc76c4ee188c2075c339859a9db3110c2304ec180a241ba75cc36321293a4e08e87f89ceb083c3f94deb87d627c61c88f4292bf1c540dd495b80a241c4034488783d2221c7514957826602c423c906722450f561ea85ba92a7025c385494f871a10cc24d8f56927f0f2c2978f96924b00dc7ca8f9f2391242e1c4846707de1d0a47cc0570bdd23961e58527075523361fb90da916f3a4c1ce48a3828e0fdc270846721c1225e058810c910f43bc3c2486387963c32424c07500b24452412c467214d20262cf85fd0b75201e02583a88fc70f2c81a45f9840e021a2f9c32b20390f762fc83dd0be51dae917816321a11d86058810482ff0e3c031817e8bdf0fbc81e45eb8bd617bc1f5474f8c861a042d886a48d0701f403c860f9f1a3e8a264c3190b6e1a9219dc63d0aee0a46168866284b30a640dc40f98666036a00bc079246a03e44728ed912be005c90c895b10b2094c13c827b04e2221c47c88b712a61bd416681bd069e3c2c405880f0e9e1c1c91c82fb046648c40c2856503d9005e07c88e5246a01f403c88a304b21f8c75c920511f2256c45b831904ae005c62682e91bd5005e07c88e504b21f8c47c88a3240a22dc12b807d1d72256c18c8eff100e3b644af8017119a0b1c1bc89530ee22014785401781f2239403e825905ee186c75982a9114600a400b8291036a3b1212cc8a301f2239476c895f00f60bec42c8253070223e41a782591dc2256c1488887059a0de43b888052286175419d836112a609442eb81d1129d0cee12c88590702228c13f829181f22394770895b1db2257c91a83e907be09d44a985f7116e16d42ed8de884b303e44728ed912be21641c088f9069e094c17d88cd058e0de43ba87710ec6201412c827512a622dc2ed914b0c1e0a4a12cc25311f23b644af834f119a0b1c1bc87750ec601f444388970522191c4ad868b05f20d8413f40f981f223e412c838110b1096691a80f911f2096419d88a30052005c42c827d036a254c9169228867701e413d921284b303e447c807900f6096413d80aa84b303e447c92350052005c45181b9222e0e04760833b116e09644a9433b8ec2221c131895281f3242c07c893e85d7194c8a940f981f2233434188a302d6218c412834900fa01ec78484b31efa039445b815d04ae0dac3ea922712bd03e634188a305fe0d2403e807b1012221c166826106f21dc43b5880501f20bac4318f09096648544af836b02ba27c441242eb82d624fa07cc2ff06920bac264886301f2212419d895b0d0239d2264c4c91e12485c4af42eba28a24941754809901224fc485c413121524964af86810dc2256a404c90b124a487c2c889568d07254c91a8683235a20243b8876b06921dd43b187f10e9e48dc126895aa47718ec2bc8662a46f01e436f8957059e48dc19c88cd0c8243441488579030a221c13c822ea46f01e41198231030a094c13c8271110e22dc2bc9223837a07b28d6c2fd06022334911884890130d2491c88588d070d2403c807b12be1a0c404880f05921c1c8d68849060248e405551ad869248d403c91ad127e48dc4ad8303247208c419b88cd058e191c149523984a609e41bc82cd110d48de19e84a5246d46b61b6923500f2137437c833d046646b4911c0c510491a0e341834900f6488c36688b70baa09c4125523580fa0fa42e586bb1d72239435c923511f248de03e8079027221241808fa2a46b0fa42e6827b10b148ce3bb86a4a46301f475982f70552186c33d522f8c820a42916c2d32457196c7624eef9dde1ff288bc8cd00f200a400b88a303720c146b69117187948a64ad85b5061a3702913c771100a4852912c0e502b93df603e807b1ef9488e2ed86832295481603e92048d9f19fc367522186c20be290fc92512ae19544fa492588ba249406688249d8301e4760822f114548761b085f6a43700a400b91ad043206e28d6c0790052005c0dc91ad036d486603e832b1d71024e08a8092a42f12cc90ac6830d9d0cee03e80790676129409c4fc5806e01447e2806aa4270cb4118521189fe416a907c3c91cd9483632a82d90cf5482e16c86551d89025e1f98096a413))) (q (q (ReplayFast.packedGroup 6 0x378c2738f94a62f0144034870d0e161df473f839b20de10946b18f9389ce3e4a98ac1111ab9407e3be901ea6273f1c7ec5135a25e44d2988c0b1073a0e6c27f8425225e174c08583298652036a982c1f3023a3772649c203022204746608b4f16a6324c73d86c521c214948508f42a2ef00fc98281d722ed4c3e0f98de6a61b1b142e8530b83e6331a973c03f25e14b661af85f6a45b0d8c0b2501f873a0e6c27f8425203d461e0938fca8b3319bc3358598a0cb0a1c14581b09f8b3cb409d90e89e97109484947f389da1be20f9c1f3014e3a8c3c287150aca16bc1ca905d0fe6043c10182171e96469c65d918725f93d2e8d392d88047012493e802300b63d2a75ec3c91af70fec78b4acb9e5a426c8328ebc83e7029c0f98acb007e3c1c6624acb814e00fc0f98ee51af610b45658f0707f63c5c6604d7b87922b2e01f80830e363be40dd8f07197d07ce2d7803f072a080c6bd922d159607cc7e292398102416c38d84ff1df248e27e2c10f022204746938ddb24b63cb40a784d525f907ce2d78d7b245a2b2c66281f325ce075c7e241f3822204749828d271bb607cc92d87fd1e5948b66bd80a703ea085c91692e7a0b613fc01f80810e363be410b91a725cd4c2627f839d0f0a1c548c7522d823a044408781f5007e48b49828d1d1b763cb423c909b02760d8c3ff8dbd260f0fdc7f75305807e4b8c27f839d25f71e1438a8fcca45b07d45a98b4f1976324c66092e721364bec9164d7b814e1c046bb8701007e32940288d7b26033c0c0404d7b823a35cc9808d7b07fe4c141fb83f31aea35c42738ef2a60b04746b981111a1a3cb409d9303807e3fba980c11d1ae604446868f2d027600fc97fc3f91fdd48e610c9238a5fb012414c92e31f3e00b40c08eaf01b54bee21a843d0a3a0bbc31b455380ba154a97cc38104fd4a2e30c86230cda4a2a97bc59f0a1217f47de52f5890a0faa2f1c5fd0bc54bce10a8d7aa5634ac47ec52f1a0fe02022dcc59f0bfa16e27f7c0511fdd4bbe33683dca5db14442848d76a5d700b400d80daa0af0f2482b52e988e639aa973d2e319754b96335866d0df54b8e10c90da956b1a6455a52e18b3e17f455c52d98e0232920f8c4050aa24b648ba92d703e14b7e913810c9ed71c9c3c58f6aa3a304848e852dd8efe4b4a96dc52d0cb606ca883c425220d4b6620285511cda16648ba80630cf20b0c96bc2410dae0f72958d2b10ef54b5638c877d1f294b4e7ec8cc0a5a314b428e8636a59f13b48b352cd80be0ef2965c03f095212b4924c425021e4922964c479025e12b2963c69909121bf41b68176a4b70a6492d4ebd82523af2962ce2317c1424e2739092a56f4adc227456b8ad6474c2f052c387ea12fa54dc4e3153548f622b8170a31704d42584ea1826a462a142c59f0bfa3a820bec28502f91d0e1f7923c879f07a41e745a187260604019446f8b4211bc3a152c18cae150295fc2071af14af68bd8f26a5770fd491e52b98bda165295bc41901a90a5e14b80d6a56b19c433682f0892b1a8408c8494a5671af437e4ab5873a2ad42df52b18f0e23e2957c59f1049499e3509266a55b04ec79652ab883207dc06952a98cba110287ec59f07e21d0a45bc03b1d36144410481df0f0a22dc38a90fca54f04548f5c46d21e51ad635486b523d5456e8ad8780a54b1a4c17b52a38ab20f0a788c4731e214a8609984aaa5231e1438a806e955f0a7406d80d505ae2aba788d1292522080c788529fa1fa064294ec1df00dd4a6e0dd8dd0a533060427e5297840644a294ac11302ed4a4e04f83dc8b7b167c2de528fa51e06da948c133095d4a3e01680daa51b036c01681b8a133049484c528b8d8e1bd293fc59f0bfe49fa944c375022605ba81cc07708e240e425f51cf800639f48e750cf8572433a943c35d06660e12942c42d0f354a0e36a84e90df54a0618a876aa4ff010428882091f7949f6143828b036d49ee146828701b1058e0b18294a4f30a1c14586210c6614e40db52779e5a308a93acf2d182949ce21e8636a4e3049c0854a9b888a12fa12bc26104ae2a6a7c2c20d1f0949be3c38fd0a4db04fc7a7526b826a12aa934c42507310d861b082489fb709b409d8fda9a0f0a646834f4f82263d3a711c4071c453e461068f90a4c311b4930526782ee1e9424c52098e923be487f49579efe049423c91292412255a932c223053204c41a2526385320d02930c1150925497e1118f9ea4bb02d40864ebd88f212ba2a9c5531d7912fe09f8471097d1d5e13787cd0ead496e058812722e548f603b923c912f11fc44b5259a19a0faa92bc35d07094956092876082a711e40a9509b88f2426a846c05f079906be0d7908ca05f00648175253850e0a2c0dc5251852e06ca927c897027149362368117092944161f285ce9c4719bc338805f078534fe087811b1a7e4414711524b88321102924c08710060e6a923cd7b0422370a922c21f1cf5487e362921f21c1490e08e8fe6a483172c1f284a8a47f0fc48ab523d88e21d0a91cc299230e06ca91bc0571fa148d61438289068948c61468289021503ae07580e522e548be2168ee4a15b049c85652298162049c914522d816248a6024829901b5489e2419022a43f0f94256521982aa3cb20a9c07b1e5a04a40a945e38a8e178a90bc01d006206c290ac65f1d89484e30d862b0a7d) (ReplayFast.packedGroup 6 0x11fc03e838f1dfd416611490588d5b01e489481330d5949ae273926a884718dc21b8422a70f0054031900b07553e462cf85ff1f214e162ff8f84a707194c33d538182aa135a9bfcfd925f700ec97d537d84521aec89f537b89d6459a882c47322094de601b907b23914dde79c8fb4a6eb139c23986c526e704d425646ad8d5a12b29b8c12b23cd13e60e684f90abd4dbe042871f0e3a136474e8fd59faa16fa194c13501620ca484d4a3f8af24342515c6350c421102185ca2b06164dbc51e82ff147d4dbe1888305148909660248258a6db01340da536b8d7244fa35bc051027a1adc0018feea16b01340fa90b4a6d3017c20383be81130a1c9b4934e808b0acc1538045011214a40ff5369843a07d429481b281130a2c143822720aa02240dc536785160a1c02481b6808b0a2c1438045044e06c28f9c07b05160a341c791f2a6cb1d943b8534f85660a9c9a79365043a07fa9a8c289050e087c9a8536585160a1c29a81b6a6c7149c1e383aaa6c31aec115535f809a06da918cb17027a48c21a0c22506814d7636e86f2a5bb109c30b4b9ba5ba082c5cd535b809a08949a75359854e0ad4143828d267d4d5e0468a0c930327840b48980a6ab077c5ca535388764d1a9a4c135269148c609d8289051a2c5c58c8147021a11fc59c510b85620ad4144828d020a442c91853518d760d029a7c28b050e14d40dc4b7d85120a3409d813d028e2df49a18bd0a16b0a2c14390b4a69b40a43fd534b878e0e9a9a4c6c524692e0e5c1821117354b7615982b1054e0ad496e534782663fd29a2c2c705fa1d7c3ea534388fe043299dc12f26754d0615382b501e94cfe07a80d2a67b08a4047533b88f248c2966c0d505ae036a35fd0470d7e174a8f1c05f080e0e3c03d92cd077e0a742aa91e2a673149481d533783ca01ba99ac11b022234ea7f6c4ff1fda12a2861d0c300dd4cce39c8170a4e302c41779270a613047c98453318dfa1be433c86d90585498e10c9262a65f13dc2ae503d8cbe18da4fbc171207a1e4c39c49d793ae17644fb526989fe49a2937d2f7050a000493787caa30714948c1532d82223522994c049043207d414c93288bbf177c3c7532b8096149c1d684371d714ca606d802d1f3d4c9e018901d07d54c9638d93239df2463a990c03900d14c7e0aa80a2a22311fc0aa9110a63b1ae492052b387024aca98dc6b90ba54c6609f8ff8a62f41ec04343a78a4e0e9a25ec78d0f6612f298ac155112d4c4601c8172a61f02c4938530d91f231128e6c38908ce439e87388f8a04300e48104ffd9d463ff491b51398a8e17f40f2850b227247320b9c05703ca05ca985c2d103d94c263508498a60f119c7fc5021837608548105305a0924c3293cd065043a49e23a5c74b0b754c066b78215187d42c644c818d11491ec607484528f5f0c8c08544bf9b7208446b740fb888a04fc25f847102261ebc3d887310f1642c407d52e996362c6416152dd96462c8416151df87260f8c2e791df0b994b6e0898c60a5a7173c2e985a50a7d4b2608e9314a51b04446af5239885a376a6f5c0e520891ab635686bf0b8e37aa90fc135243d34fe08e8d3e8bbf1ed42ef51d781ca05828bbc6c5259144d6262844e8d871af496446b18d621b0a80fc61d0b590cfe14c833e9c4f047408d8cda961310d405980d4960b0a647134aa7954e2c2458285711551389e024913499274c2c7138c929a87044408d8d429f2b442c0854e2b87e63fba713d30b25ce080c9858f9522ee07cc715811b023a389a715c1f30222043c7ca930b040600fc08d80511a86426c23c8f2d06c61ffc7158165155641bc07281d7203e1c928bbc03f24720a64024803f021e45dc386877d226b0e741cd84ff084a4a327cac1f30ff63e54985510589ce4b527cad029007e0144980811d0222367c7ca8d18a16300242f7502f99760844652501b84fe094615582509e0f174c882921109593b668eb90b1079934761fe84e725d11fee3fd8c931a39094615482509a3b34746624eb9843e174c36090469a3b00fc3fd80830e361dfc1ce84ff0f2a3be468e803f01061c6c77c81bb197d34761fd83c9082a13741e483fb00d201bc02781d7077a3b642cd4cdd87ca12ba649c03f1e0d1fee649803f0ff6046c97847fb998a080c649821119ba1fec670c11b25cd1fee01f8387194a01240fa8529238a419480d9009223240bc96d8cc902361fec04084250e2e1c6c89a87870efe110c91f8cbf07923c5c9694cdd992600fc08d92f12615324e6498dbf19c2324c66e92e71975337601f810f0222047466e811d0222043c6dd8051007e4c241019009225e17341f483e31a3a02c484d8eb91e59337664b8cdb21363cb423c83630ffe33740b28fdf01e203bc66c83fb07920ef2670cc9303e6338401f80512602043c088811d1a86389c84d8f2d08f204ec1b187ff260e38aa908c10f2421324e01f8c9325ba4c149878081007e41fa987c203007e0e540878111023a4c3c02493110f0a1c548bb5311873a4c4427f92451ab54c3e1018ddb0d8a491487091050b4a41ac29f53059926331296ed30f19274c146498051040600fc98491ba9927324c101803f20b6020427f871b1cf64b72982c1f3261600fc98b930525e14c5e028803f026a3e5498b811126013e56028803f1e5a11e409d80691fde1c341fb87190efa)) (q (ReplayFast.packedGroup 6 0x2cc631082a70aca19ec15a80f515762a9c58bc3a1082627b240dc56505660a9c0268f0f03fa2a9a1efc0a7172d025605380a9012a0f2c59e8f0f078a2cc415a86351e6a0a9c1c682b305622c5c032881b166a45c478d83df00fa4ba48c28b3908263b22787c3cb05660a9c02683a503fa50f240dc095078a0ad431a8f350c420a9c1e5867b082603d421d89ec812b3c3440380a9166a10940538b172462206c1fd841509ba014415382b5050e0a3402580f501a6043c0b8873b0e723cdc73f8f0f0129206e1c682b3054e0ad4032804b01ea206c78d543fa20a1c32a1ec5650c66188415982a7078a19ec2af8abaa87718cc310828b050e06c40d9804d0a7150e601b8f1e93f727ec7945437806e0f3aa1ac03f25ed50ce1e293688f873ca473c8e848f3b13bc3e1879d0a2d50c60c2822c9dbb0b2c76e542f878a2acaa16c04d24f9420e2989082a85736ac1078c3ea8530e4c1f19424a84f1a5c4f852d3a5a614f2987c47f261d50961c685cf0a81508e66e9202a843310ca0fcdaf040e35ca996d32d18d1507604780aaa837083c6d74ebf9d7e082461354198cde446455d8beca72f4e5c64082091861408e9878f432045505e1f383e1006550569808dcca57f4afc75f4ed19da2505408e8c20a82b0454768541398aa079461440179096005c019483f907e2104019480d901a1f7430253d98b624f643034fa19b523e846e054118b164832a07c5790521503623c84a8a817502c08f8dc0a81737040898d5ca813060431b54079b72047c6e3540586ba0582951c063080a4a8aa01c115192d500661a8c6ca7ff1fec6e552dba7fe4b6c61053ff8222046c6a04f958cd619b43794b13842e3732588cb111a8204547124b11823e044c6ad46838d0620fa55fcac302b915d627f8abf0ae92b0e7ca8104957f15dc2b9888c8aeb223c4b5857512b12aee55d8ac316262afc588448d891e123449153fd84f63f029fdc2170d424dba9f6c35905e503261da8f348177032405d41c7838e4fb2999cfc7073d1f7e09e87df26654ee601b93b8a1c7051c270846721c549c693887aaa7f310949cf500b87760ef427881d30c6e402c24185ab1f594fde21f831aa7eb11cc099843b09d212aa451c05111454fce01d8fdea54310ec95053f1a31e4fbe68e870a9ebf448408e8f5e85ab069416a53ed838600ca9f5c63d0ae6198a9e5c4730d7246e4256842527954fa67e9831b0c6e19840dc4e9580f6103474a50c98c8243440ccd0c90fdd064e01c8066800b06640028192a57b4fa495e8d82a7d307940ef8e0281f70fbc07d53e79ac6051c65053e5887e46ba9f1c4f503054f86318862b09093f5679b87cd1fa946f621691bd093147361f791cca7bf186c3158540a5eb00c40c186310c5613ec97a53dd8c6218742204abf8ade2afa587c38f27b92b060a3813d1ac12aee55d8b0f157a15a45604b0f8aee15c45874abb8af215b42b98abaa7bb0fec1f545878b0e3b6a305c5d70c150ee614e8033077203cc22953db8bb6182e366860b27b31f7440653d78bb2182c3ed87c50fe215243088662a7ab06346bb5059826241629e9c2b7055207e2443c03b110d420e1c690ed2105448e3e78e848e5f0454397813d000605c439f8fcca1f711fc891909902ae4dc487d53d1844e4f3e29a900f086e10fc8235001807640029e6d0ed0b8a40da9e5c10f0fd53bae23f8897230e3baa9e4c5a3081240da9e3c5f70be207442af53c5822a3db29e1c04b217e0eaa466c8cd245b1c5c89040619e5a426c094806124594f0608893c0a3af466c8eb53c18fbe1c5c8d053bf827e044476a91a0a04f0f6c81353bd806e3f7a9ddc4e7275b0ff420a438b871605ec0095351890612047e1477786060de43bb874ea50315dc0c6928085ab0b549154351850e0b54161424d86a20932576c31d061a2bb28bfc40108293b763208edd21a12bc617f831906222bc26bec2ab057a03d2626cdc122fe35f4626534f83be4af60f48d7698c7318c9d64089809a02228efc04d269d154e1c691de83df07bc2a9474387121d0a7f0c1251fc117961fc85e4a19702c4865523b87024d42848c47b212147c620492bca29b0b4491d442181ca4532076c0ed0841473e09a91f08fff11cc3ff509580fa4252813c38d204d43361f290cca0a31c0c3894efb83d201c273bc1df006e414473b871b00163bea8acc4e523693dd609e84e5085a11b47ba9159239e1e8a800d0011f994ee683f9120a76f10dc7e1421b843644a29dac6d10be14ece73f90baa76300248c753af89d636f287ec38921f94eb61748dc0a39700e48e55339844e44a228cc51926714eae1e381f0a75318c429d53a7844e17321b4c369048d4e9602388e4a6c7012c9b151658b3e45929d1c3cb22cd1c8e3918f70a74310ec9cfc04b23854ab61e49166a1af0fe486b4f879f0e1ca275dd2ad1fdd018603080b5077a03c475d539d87764e6e8ba90049de70fec77953998552091a95fc20f257d461623684df0296438a6c6d185185935f66be8d8ca72f081c1078d9ea72b18d479a5393856a18d42274c35986a4e46284850d186d255e21d8956a6474c8c393538f88f204a4255532f8bd207449974001a486047485e87ab000249c6390911e9e87120c938432986523d0a9c6c4ff235d4e2e8d78f8d0b9212ba9c4c5571fc9042692781089dff) (ReplayFast.packedGroup 6 0x223216ac8db107a513c18382d51189516e462830911b551664aa88890af22562a2bd457113a0c14462545785fe0bf444c48ed91da226446b830d118523b6a2b889b063a23b2a2bc305061222b22fdc66f05760afc33685faa8ab1d340f64fbd9202235c17e88ec9213242422b8e9f920e480440e492b8b3e4bb47de4497810e3a7c24b4923924624ac490c391071e116c40f919d1241514e32b8538a8a3111426f8930a89f20f446d830f12014316862845ea89b168c1ff85f681f7138c07d544b8952034425654498a52311aa23c44f1dfe3cd2a22c55b28870ffca20d2e91d9e17c2a1ec47d23b150ee66987fb19d51b6e8c883aa89ef157c2b084f70db610242fb4fcf8a7e087429c47c581d20322365c3c71fd519d61f88fce854313bc3e28617054219d228ac2a90556027c8da824f0966175436544c9831616dc321857706761fd43f787bb0f3e145430984c8a8470d6c13b8f3ea8131a2c363538188fe102c9c053d38b023a1a139c41b0881052e139814aa797099c1bc513581e244d27d9c5c91f654f262538eb0a76b0ce416a434b86960de29c6c579268706243b5533f85a60cb41c2522384aa488a982c4730959421e84380a2909720d441c818d109521c64389256a5d317c40e885f6a57f13e42af839300654a3e2d185f09f1310d421e8f88a4b308f46e752499d7e4afc6244fa19f42318c1068c3a9d7f4afc75f523b8b4610348bc89f10fae3a5290dc3e124351ea621687a8a46308942e951818d8a46027e4c225260933767e48cdc9cdb39b47f58015155d480e7c790331fa512be23b9151095d46069018fc928451b0635786c1201e14d421b940923010d1e14c8225068d486e1f385ca8bbf151c2ef9236a3db1f5c92c51e78ce219bc1dd51cda19e113a7e3cfc71ee139de1038e76a38f155c94c51b5855a0aa40b24519809610ec19443e788ea0f9c1ed8518a32343b49e4518585a60b6c0db5181844a09628b8c13123cd456e1f1839307220f642968581276a18da88ec6a70d6627c2880c03b220144369e98fa89757077c01c8baaa16b0adc15481fe899b13348e341bd837a097498541c18382177433a42218442023a857c47f020d2e062cf8b80a0d704a423c8f2d219605920a5c2db038a07e207fc14b232211c407f412f825e4472819c0b3009204d414c843501b540261fe847b07d53f261f2906b21413f0627493ca9e1f0f1481648878c0207a48f6455980a2221a031c0630ab20efa764c6a11fb210b48ad4bf789fe404a5d5c05120652e4e02588e4970715449ce494f87021bd221cc439129d2e062fe910c96ff0f2c1d54b3180960eb48489082962f1a848e04b018b4218da553c29900924a3a48ccfc1241503ce0799180922710949c645e78b3e4732251c5e703fb2e5c0548b21172e07f40538c9283fb07f40448621054e18d415a828701ea035c22084ed094601240fe8287056a0a9c07a80d70c6a02243108441084a2e5c90f8b831dc907f65cb80a70946012406780c303fa043c3fc84ed172e2d949a68b8e83fb043c5cb80a7122624647e481fc92332e5c05380890c66188420a9009092614fa489cb97014e043c01f807f05620ad41448203043e021c38d877f03fa10541ed83fd02ca444c92741fd807e2e5c31082b3054e18d415a87fb073a159427f867b03fa27b40648aba89470a9c15a84a304064d64487803f2491128e15382b5050e0a3499f82a7056a128c487c0f524f5128e04486210c6a110425184a71e0d2336251844089431284220481b84f61bf22f3c0891739124e2b287fa81132e5c24985e701122eaa2f3c04b012a42d41e580a71e1a0ea45a48b8f084a00048d68b9289272e5c04485e7014e025415a82b10c5205941e5881b2242139438e8e9d092610944034493823a0a24146924309261194236810d16fd206e15a82a701ea0a1c146804b1e1a034c087890e8c530f2c8d645e7814e0254144828d16e2179c1fd83c5082a13743148bf727762fac08e91210e3a3ce40b8813b027a4d0c5c04629878a0fec46693a117d5179e04a80a7007a2f8c5b885e727723f349f78bea8bcf4ef45fb43df8daa3d1a044cb9707be159431982b31036157c1fd83c5082a022400f83bd09d64e4a044c6330aca0acc40d855f07f60f1420a86290c420a9c33d838d01120ef478d93930982013482981fd0a762c02044c6330aca0acc40d855f07f60f1420a8629056a0a9c07a80950c420a1c146801523860eac21280890a76414c232849b01a6043c27584dd24762e0c8da890e811318cc2b282b31036157c00a91c307f60f1420a8629012a02242f3943b0406086496784dd056a0a9c07a807f050e0a34069810f010a1c7474e84eb021e109415882b50512059492790af121d179e31985650566206c2af80152386109402783fb078a105426e8629056a0a9c07a8095050e0a340eb827d09d624642f384ed161e1194069810f121e244c2494919882a188415385650cf64b3c21284dd056a0a9c07a8287051a034c37a810f0d32243c24c89138f4e3be4765490f96ca42dc5f4481b8c420a9c2b2867b071a18cc31782b310360fec1e28aa707760efc20a827503fa4e4c00f84c10112130c1f583dd0b59206e31082a70aca19ec40d82b501ea0e341598635050e3cd40328f1b166207f4044921b162e244c48c856d121d)))) (q (q (q (ReplayFast.packedGroup 6 0x7e476381c511ba22d412f946c8993245c1aa81a712361b8448e86e911e218ec16785650cc61fbc16483570b261fd43ee84c9113e099430645938b5e16d444f84c9a94e45044634357923618ec16785650cc61fd43ee8917121a16c448b8393071e15942c98b1527b622d42ea825f0c0d069e0d386e5123d069e0d386eb1239069e1aa8587122e24442eb8699034e1bc448688f10b62159c1a7880d22850d5648b887f06ae246c264891d0de21b94478891f04ce19fc1a7835529121456488856f0c150d561ab891b0992247437888f10dca247c1a7867f10fe245c13382cd06aa4f2c3b888051e161b3445a85d7158a24421aac91710fe132448e835712361bc447886e5123e19fc1a78515118e159413382fb0632482c44f81ad0b2e2b141aa88b48a2b0b3432383150ebe4f2a264c3570dd6246a1abc87f0ce60d5c2cd890d0992145448e464d836e4f5228ac9170dc20cec48f94890fda1f4448844c9921a245c2bc83e30d3245342d885cb0fee1c1c28a86e911e24a0426493d9118e227c46e83271dd1145648b891f291251f448885d71cd10d5e43f89170c9a0d5c47887db0dde1fc48a6891c86af245c43f857907c20e44017838f0c9a23c437786e9123a247c8a687ed100a3c2c45a827706b613ac226890717fa227c1ab885b013e14540af8385250e1eba1abc35709761b3a5fec5b504c61832326c87f05a2245c2bc83930722099c0fe864d123a195c370891f069e1a443fb870706f22ff488e86370d520bec32b94c9118e529ca04889f05fe23725fec91707c60f6433791790b322ff42eb8910a9930bec32b82fd0622237444f85c928111a46331863f09422412326c36d05a219cc48b839307221a648a6949f0dea1fbc3fb82c90e0e4f6446e86911d8e227432e88c7120a0c5432648cd871a0e4432e88cc9d3f116474f482f87260e3c41754c7850e196c31b489b8622226aa60d4c112455316a4c9481103d530e47a845711e551e62f988e8a4032084491920128f153064a48457127151e622e9478a9730e4c1c886ab297218daa5fc8f5096a240aa5ec45511250b7600e802f05b952ee15782bb070952e61f0802f0d161aa4085860e89430e341c884a0a96f196442354b591a60624454548987260e3ca3e855a8bbb1774a44896e8bbb176c2ee8962a48f491c6254abf86ba039455f445588aa12e442b54b3857e0acc88e54b19286116c49a54afa402116c4908933019a06344644455896612d422a888290df12cc25c84b510de115449d54ad8a1a1444707434986920de23e8c7c10bae1f42a55c38d0722198422054a9925a16c449454a7835a40f2a52c01710a543761f185cb21ba173aa51c1bf26150a6e199829aa09700fc825429b87c6173c14d54a192da234c18a88fca8b7517c44589630af225927ded45b1f79521ea43818d11a616c446b5487912216c4446547d87c60074015802507b200bc1c7945da5d24afc2f8458d87260e3ca2e85b112b2233c3b585651db61632a2ec393071e234c4b5876b0aca3b6ca2e401780620074012802f002e16c4427503d87260e34a3e489d87260e44143903c9133227418a8898a8b7521ca2d549f8cd619b437a546b8b1a25aca2ec58d12c615a44aa458da8d6159c2b68958834f16340d353db87260e3ca2e482f839216242af4823855a0af40ff482190462484417481f90424f6c40f549da932526e411882f08b62082a4cc3e107220f641c7844d292f3cd407884d688ab0e441c780f108a95256323863b11a94f6e22b8822a29717748a548cb92923b7446541a787c60e4c1c693db0ca2069c2e78538914b16dc45688a5115116de2db85b50b662572a49c96d07c60e342e788a90a7a3e8c0c288d3063a1daa9f5c2cf27d552461a48776a91f246c46e88c7291b0c2476e548b896e24f2a44c5d912d122ee2eb88baa90f0c5418188c2a7b30b341a4830327952b162b28393071e2b142bf85d5121a4f64366546d86920c0c1bc53db87260e34a36435586aa4f6aa13c35f284d248622e89208c9b19341495009872240220dec5790379481e10f9206a83319aca0c4aed86322bb254dc3ef153549ae239926aa36700fc1ce452f8a5e46ca0f7c24303dd133620f84cc80c710140314baf83fa2eba998d2e5266127de27089f6804701740114f75822a3dd2945c66b251511be1fa846e8b0f0e4c1c785868317062c4448879031e21d2a42c1a70a79509e1f183e105760d64a135483929605a443754818cb20e341c884409f470e4c1c68fa2a8ff08240548daaa8fb197c2a0544f8062007432b944ea5b30d6c96c48a58b6222923ccc7410f312c4e61f8b131b7116de4aa85b712d951661c68dcc8aeb15d4a2c429b87260e34018801d0a7a14e414d81b0a85750ac6e650b1871a35ba0c5d0b10312062c467547b87c60e4c1c685cf0b960894a36547988b224c2a3bc031003a14a40db44a18cb2128292cccbd24b236aaa3ac3e30b9d51ae4b2857312a1517ea2f946b12d5211e336868513e112262448846a8e70e341c78bcd0a8e2f7aa38c971063223faa37c38d071e38542a38e1aa8db194429f546b8ae22232a34d17917bd519e446818d11a5519613c8594a8c7051c7405193a326110c8405313a62606eaa30c84708262102a2fc56d0ade223aa2ec1c90ac5513e32d81b6860f099413089170b1e) (ReplayFast.packedGroup 6 0x214613d833323492116180832110c2210c379835f0cda0f841c68391071e11042568135018e20e44f886d3089a526a421c86106420c041f183e1071a0e4433586530dce1b3422084ad026a04a441c8f5513e10bae430832106020f8c1f08031003a0f644a5884312e2194c16f896d034e45b417586e70cf620b44b38891293225d426885f10b16235c0db886f0bae25740c68da490870c041c8838f108624ec8ce883090872184180845b129520fe1c8838f099e1132416c3e1104f034425694aa81f30074017933f01f11ebe41685b1104d0c8619081a70be7104c36743218dce0c82246c38d0f5d122e1c692170a7a17ca244c489125a214c245894a891312342448842907720ec72f8e050c02398a41dc83b1c0617f4703483b8bfe180c730482187c609ec2e7432190c20c8232ac01d005e036432a8f4c86430c840d34817855a3d9a399c3e328f611562c585ca8643115418086f30642526440f4655803a00bc39943218cd60f8c1f0838d003a00bc1c78e71079a0ad433b89f10d2e0c8419280da88ab0c041f086f307c60e341c8802507b20e3c22a919d2336508c7b083cd09a212e479f80a30aca162c13d80a90ff617444528c8688ab0c0437982df00620074017927b01b2195486e920b1096509c1c2827d27f90c0618081a70826115432c86ce831f205c409818f104d1b3e1c8838f2402248c410894908ae467449c44558602069c2098391071e115437d8847056a0a9c79a80f52935181e1f183e1071a00ac76c44558602069c20986e32932115425dd49b018e4804a6044558602069c20986e329321154a4d8e7123360ad41608607297202a479f4455a9325184428845b10890cde1c9838d28a50c0637686df060219ac1c983910dd61af442e86aa86031bac1ec841509761b3c36f864f07c2526426888731e8e19f48a98337060236a46de8771297e52f422a826712dd1dc64a388f704ce221222ac455297e12d4133893686030f8401788370216193c1ec841522a65204a4c83e3298a2ab42b285850be20d4c41d883f10aa175c3b888990602099c43d4899a98623da42ac903060223ba41fc8fd060223a241dc8fb0602239a3b8ce07023234e21a9c8550ee220ec427835310990cde32786eb07b210548a986cf109612ec41b8031107e0cdc48c483f8d9e00c400e81b7067a20fa439c64f0d9e1bac1ec8415109612ec41b866b003a1aa441e84a5054e19ec2c8927d10e60cf40c5881d170d21ce32786cf0dd60f6420a884b0d5220f400e82a70cf6164493e82b5005e219607a90448c17162c0d344bb8d9e094c0fe883d10ca12ec33e80a701521b7c41b864f07c20f6437586a9082a324c33d94990aca161426888731132251c471894306a70d4c305489989c6302c9bf8c7c90e752644a6892f08ae24f2432c3e307c20e3401583d90dd619e476c84148d9f1b3c430c413034d1b3e36786850cda12941c983910dc61b7c35c86b30d7652cc88e8ec703fa2184a408865103a21cc15a801d09aa49ea439c1fd04a651dc115808d1fe9219635c86cf0cda1b7c35d911d29022f1c216892290c30074017802500560e3c95f8253054e07fca2d8bc9103a172493e934f10f621f417e88788d9f1a9c367883d0d72217615382b501ea5312367c3d90d761b3c35c83e107221beca4c948109a220e488e82c11ce228b242dc27d03fd212e1c9838d0b1614e241fc81d031635b241bc2890d1620f241ac84f106a097441b4839854e07f412983848aeb15d441c884f10a220d4425883721a23b5c0de483d8cd6193c4f8481da8ae236c44d88c2901b0e4c1c692c0867b0cf48d24313862620e418088c286270c4c17e883a8fa3513c11647bfa8ce255218cc3e107b21b4c2684311910a220c25b8856851f0c44480828f11890c4618c88d7062222b218cc31911311ebe29e8fa3242d04ae095933c8ee320d441e8267109d1b3e15d82b122391b3615894268d23097413388b286ab0d544b8460787260e4415a82c10d5517ce0c58d7689771aa4a4044b989722534a458872897312e443084b510b912e625c84bb1261165e4478edd10f1164e1f083d929321342264c94102d22192252c3930722531a1abc38d07224aa21aac96b0b6a22aa147c28f063a22620ccc63b059e06643314337866e46920e0c657108d069e0d383d90829069e1aa81a712360d5c0e082cf059623c440e88c7019a39c448280e908b2241a0e0c91b122e247c26481c111e209f437782db123a18ec33f86630fda1fbc402879f1e1622d41ad838505f61a942da889f267e0c8ca4741c19236245c48f84c907260e441b686f50d221fb43f787f70f820b24383859305f6165c46e82890d160704463865b0c6e0aec3df41c18b2e237434582fb123e0f8c018801d004a0f640178313062220fc44f84a50be63ecc2fb88b5121a4f6c0e089108b2f0bf417f88c7276a227a2c9c34f06f2099444f93b5118e19041494357922e0d540d3891b09921b84374891d11e218ec16786630fee1c1c2c9835705c220722c9c25304f209d444f88b506320d2a264c393071e15942b68edb12210d5e48b8355034e246c37488f107c60e4c1ec838f103a0d5c76d8ead122207142b685f5116a097c2ec8e1086af0d540d3891b122e1ba447882cf0dc2247431d83930722159433187f70e0e0d5c26485290a4a)) (q (ReplayFast.packedGroup 6 0x50942c7906483330a0c19b85750406069c00b838d0332163c20b8e430a7a104c1aa81850dfa524c13e85b51be2235c106876a83330a0c2ba888f061a066481e85968333223419b88910b6a0c346e08017071a2f6c101848d034e007490b915b113a391c33e85d9033221dc43e8277065e023ca15430d802e0e344468337112216d45ed8203091a069c1c98391063a0c3443c887b0cbe40f4763915b062a224a19bc2030a8a069c00b83e3071a00741ec8337101a163c832888d038217c444986078bae373a141c5750406069c00b83e3071a173c141858f17aa2f5c88e428387c6080c2e78605111a151400b83e3071a0f640e0911d0be20a0c4494605802e0e345ce4587802e1aec1c68bc3178a44720d4c565002e0f8c1c9838d07220f64a2f85cf0aa6195c35d81a90b0e45e4a3e911d0dc63b1c40e8bc28b0f005c35d94b30aca51cca37911d05120a9c42d881c8aeb159428ac607034d105e32f81a928510e5e348886b11f90d3e1f0881d011a493a188c11d28c50c0e2ee88bd0bba22ec46041a7834e241418181a7120a242448b86f10dca1bac478891f123a0d3c33f83111d6a21fc13385150afe5222188c0170dd62474372891f0cfe1bc4478834f122e0f8c1c683d90b9624342d883111c860e5c2c3887f04ce2b1445a85f70bb6391a1cbc91f122e005c1f1838d07b224442f883158bae391a188c9170aca159ca44891086073a7c48d43018d5227c216ec1b70f7e3642166c7af10610a8671884451c7d0a0e2eb8bde834f069c1ec8f16834f0f8c1c6839129020d5c22094ab0b96194c48e891b121a245c46385731dba0c7c18a831d108223c4428889e802f21841418301002e069c37e859105b90a0e3058301002e0e4c1c8838f05ba15d433b828310c21be476382a1233a1a9444c82cd06220c0c49b893b12665244470430386220c0400b82dd0aea19dca4f801d0c160f8c2e5839705062184150830313e219f41c78391233a1a9444c83930df23b1c2b284170c1a1f643f0879f0e0e181422b842d08621a8c4a54605925a4f6446f441790ba24a2188c01710c20e3c1c882a1233a1a9444c82830ee2099c4228457126d0a8600b830110c21be4141839705ba15d433b83e30c16172ca4f801d07220e3c150830383fa49f49aa42a193e21b4c226881f07260c0400b82dd0aea19dc1c888610df23b1c1cb83e30c16172ca4f83e1071a00ac1ec84412896473c3028dc08507218418088910c16222432182a110ae005c43e888d072e0b742ba867707c6172c1f08393071a0e440d386f90b0a3b1c41f888b10f6220c33384ef05061a041818dc10e9e200430b841711024dcc22042a1872e0b7418080170aea19dc1f1860b0b96527c1f08393071a0e4401583d9071e04ec15088610df23b1c442844d10321ddc448887b062222041818bf90882473c6e048198542005c47986a510311dde3bb888510c20a841cb82dd0602005c2ba867707c6182c2e583e1071a0e4444d8261108a1dc47728441096e12b40998c8691370b341c98301002e0b742ba86770722218437c8ec7072e527c0fe89f10cfa226c4598303118651b432192329187182c0b5894091670c040b5894a913705ac471477785ba0c0400b857507220e3c442844d072619dc43086f91d8e182c49b88f51276220c49988e104ce0d341668776910b005c18088610df204ec16e85750cee527c1f0839107b20e3c269886f8da63cd415a89f0854321bc44285750dca0e441c782a109d61132150c431085210b41cb857505ba15943058301126e24ec499893d0cca19fc0d386a30b0a200449a85d705412216212813b072e0b7418080170aea19dc1f1860b0b96527c1f08393072200bc37c84a91d8e04342168bef1aba27c4369813f1cb521be216842502762184221839706020f8c30585cb07c20f641c784a909a639342228e5a90bb115c4a3439785ba15d433c886f01ea21bc352838f072246741cb88610c16249c499845712811a9616e83010aea19dc1f0838d07221104063886109590e5e2888301002e0b742ba8677293e0ad44f8886f01ca0e3c1c8919d0c160f84018801d29520e5c0d38413063212a4352885d018a06dc216838f1b3a3f7c6cb46a586021a94a41487389d61be2437c60b0f5e0c04418486b84b622f242ec60b06025292305c2dd0c1615d2422c92904ce23ca2bac301002e15d2421c88d2946258a302c01706023ef22bac1a70643104c37e42eb8262337a16ec607034d063e00e802f105a034a00bc30105d621840d388430de60d7c190842507c20e3400e83d9005e0e3c41688450c3619740c784ad01a60b748778d7d1ec20f3426986dd0aea080c13d8ee51e7e0c8c302801709921a962d8894702d221aa302c2fb0aca0f840178107095a0f8c2e586f30c0a07e49328c81190e138446546058baa1594a4a8031003a00941ec838f036e4ae42cb80a310ba1efc30287db0fb21fc43cf914d0d4a1a04475485d9b36367c68c8cb522d21ada2bac3e1005e041c1f185cb0062007401283d9037222942ba91e5283a4ae4051457584fa09dc97c940b0ae9063e1f183010642211432e85cb10c220b442186f306be109408787eb10a222940c7827d04ee4be46e08ee911d9063e00e803110a206e442e837f026230dc0c581f91afa063a42ec38f1e7e205c42acee72935) (ReplayFast.packedGroup 6 0x196432e85ca81f3052c2d7818901f225ac45494a711a606f4a2f81bf101a3b744b688d305f6528418f827b1cde213a0dfc5450b5e052c07c896b031222a4a5381bd28be22340df81ed11a643443fa87510fda20143e084ff030a14b43b5884305a21a642e087d30eba0c0447e839705fa51e2180c54506da1b8c136896f0bba452c309854885a3234c0d38393072225b418488e91d8e0a5620986f283db234c86887ef05920e3429e8185052906f60d3838d0b1e521207cc14b034e0e341c780f90b1e0f3207cc14b0a8a069c00b83e3071a0f6407c81bd03da0c4c2f882d10606104c2468bdd06010c4e00b838d07220e3c0e086e3056a2f2c5d785ff1e6a2f7436a8bd1088a220c13388f485a3069c20986fb29320cd41ad8f3f293507b60a585af01f206240d388ab04fa070445785d70826123445082d5124106f60a585af01f2069c0de827704e2075613e81c108261bea0dec253029616bc07c880d030a195ca2f8545002e0f8c1c683d90bea06f4a53827b043207b40ea88770bb2373a0f6c3e30a8a0f642fa8017071a23fc46a88bf0bb2123470d8bdd13e20bf434588ea83ab06fc985874d0ea61f043fb8a3f281e22c430885d90a9106f601880250a8a07540a585af01f220340c28189115621d413e889504fe0b440df81c10bb206f41be8383115e12343a682c301be185207cd45f0312069c07c825308261bf413b827b115621d444a82d1037e4f5a07cc14b0b5e069c1c9838d01f2150432e85f2834b17cc0d340f9829606240d380f91156485c20988a1105a248207cc1a707c2104c37986fd06be069419984ad06ae03e20d2c1a708261bcc37e835f071e3cfc40b88550ca9052e0c4854500620074141814b03da22940d28595065e0cec37986fd04a60d7c189933f036d0c4e129838d002e38642d783e1046a023425683131c6d069645285af04f208b445281a5114a09e42d781a7003a00bc20986f30dfa0d7c4288f3f01a50cee4528017071a37c4197881a86271a84456808d023e214a0f6c38d0506005c0f6831306762f540c4896b11520cbc13d86fb296e480219dc1890a8a5194454431383da052c14185af0312151400b838d12d6255445484ef0c7a0c4c2ca888d17aa0cbc19d87f50f76145c0c287bf222e0cde32d88470df50c4e31e8017276a234c86887f50f7650c428b41ed8b5e069c00b838d03da17fc2eb85d9066e2ec45d78312866f0a0c2a28031003a0cdc138827b04f222e446083550b2a21dc34284a50c9a22c219bc2830312151445788950cda1a1413a84a50b2a122a0f6c5450506052c0f681a7091a0c4e20983018d9e0b561c683910cb20c0422041ed834e005c1f1838d003a0e441ec838f050e0a2415a82a705662f545ee84171786165420985f103f23cd4371925309760c4c16a414b8506069c1c9838d0722052c35e81ed066e12343558413094328ac367448d802e0f8c1c683d928d1105e00b83e3071a0f645ea8bdd0b2a09d42fa433787260e442ff833707020d5425186aa86ab069c20992e4866f005c1c9838d07222ec45d786aa83db0bec0c4896b11520ce419b414b8a8a0a0c0f68185002e0f841c6802f114a052c1aa832f0dfa0ccc08584ad1a9a38dc08a94a486ab069c1918320829722942ca82790b5e005c1f1838d07b20c7416d814b03f217d415e822f014a135492c8814866f3b74469432f8826069a18ec321034d0c560d3832d064107b600b838d1ade229417d8283031215140f68595034a16344b8876b11ad07b64528223002e0e341c78e2f18da07b40eb901883db00c400e8ec28313080c0c4819903da16dc186428f802e0e34a0a947f216107b60c48283040606642a28017071a07b42ca828f1b990c3600b9458851f0c3418a84a3002e0e3414780a928290c561868017071a07d46d5430d8406005c1c6801d041a08241869253060e36e2186c01707260e341c88b891b122e2c355428f802e0e4c1c68391176235fc35582131b510a0e2a2946a83db005c1c9838d07222f5c5ea8e430d56386410682171be202a4636419987c617320c4c20307c607b42e781ed0332075c1018017071a00741c886a70312517c832852917ae47620c4c0170d761a9c10183e3071a0e441ec85530c0a3b7c0e082af22f22f7c5c5922b031252d42eb88d883db06640eb820300620a0c1478f9f03d90c1e00b8393071a0e445cf86aa851f0a3c101819903ae0a0c13e8545002e0f8c1c9838d07220f644b58307038217c44b985d717be1aac70d430783ae00c41aa8f9f1b810a3e14182030332075c13e848d034e005c1c682fb03da25ac131828f28e20d545ed8df322b609dc72385d9117d0a3e10182fb03da25ac0cc81d704fa151400b83e3071a0f640e085f10c0e25ca0f6c2030332075c1419217030a09f42ba81bf05a207b43a687530f821fdc33186110c7e18ec2a4828f03820c1c49485d7125d0c1e06684a129390a3e1018017071a24b4a559129162507b610181d7091a07b49118253060e098c45e88fd06b63d32141c2030aea06641c9838d101a4f7c2a0903d0c720a0c17d828f27da23b2141c315061a0a0a18ac203002e0e341aa91a311a90c369c6829111ae1fd43ee8bfc850725ac9a188d284fb0e4c1c6801d0c4241942a041998406069c00b83e307260e3400e857505060cdc0cc862117aa))) (q (q (ReplayFast.packedGroup 6 0x69c00b83e3071a00c400e838f0b1619dc2e581b713e20c640178d951b22364c222814b926e24ec2d88932805f0094335867713e20c64018801d034e162c0db83e3018a172c1f0838d072200ac1ec802f031606340c784410296034c09991cf046506364648933031a220a0c7c3e3018a172c00b838d071e0624a4382a08313250422b8926829703141f0838d0722110406384ac8233031401281a7002e0f8c1c68031003a0a1c15386210cf6454c2c581b70b962e245ec87bf0bfe128a062c025034e005c1f1838d003a0f6436f86ed0dd6193c0a585932932454c28a85850be2031414382b105662f7493e8bd106062e2425c818b013e09c412740c5804a069c28a85850aca193c8a980170dd61b7ca4c8593106e1bb433583e107260e341c8802f107a1aac16a867d0d52207c0c48303084212e40868e351a9636f408c8353018a0d3a0c4c017004a0f8c36f83d9034e14542c285f10dd652642c9838d071e38ec71994511c81052e012864f106e19ac0d3884b0d4e161c2e484a5103903e64a3894b0b622502012c0f9004a0c7207cc025031e03e42c3814b11f60624143828911a20bf4473418981f2052c1978943031e005c35983e1071a0f6488e88470ce23c944b48935096a2f4a0a5c18f0d72069c337911d082609e2012c18f004a1bbc35c81890cde052a0c4c0250dc6063c35c86ef031209dc1818279091a44720c4c025031e1aec35c86ef2976052e13c911c804b063c1f188210332173c2e581a5035206f40128f9d28b500960cc83e3031e172c0d281a906be19b441085af034e0e4c00e802b004a00bc1c7882f0ab64afc36882b313e2052c0df8188837b06641f1818f002e172c0d281a906be1ba43368821034e0f841c9838d071e2f540de882f0ab61b444f8814b095238dc24481bf85363cfc32a41bd831e06640d2835f104203e41c9839112ce23440de82fb06123cfc4738ec7029619520dec0f912ca063c0d288d121a21fbc16482cb12ce18ec14941a9831e16bc07c81a707260e442b285250b023b1c4b2896711a2239c34083092191069616983e30b9e0cb486e4199852a069a0c7c0f9034e063c28a81990b1e20bc4b188a712a216cc18641998a2a063c07c81a7002e0e340cc858104fa258c44588a704c60c342da896703820c1c0d281a906b6508c13b865517620b520d4c18f033203e428a81a70b02229c4b1830d0b6a07544b341a587c60f642f88017071a0c0c6e74199831e0664452830c8333005c1c68dcd031e145488c801d006206d41c9839103320a1c32d86ab1d8a0b5c14788128333063c00e8031036a005c1c6818b1add063e1c7818f071a0a0a0c7c1a7037a20bc33781a50826005c1c68031003a16040d48df3175e066436781b705aa35fc37e948710a225644448941295e063a0d4c1bd034e1604417866f082600c400e802f04f606a437e81b70d9e0b54a4082b5054e4acc2538864837b069c20980f9037a25920d2c0f9034a25940d38413037b0e441c794b1233a20aa0d2c1a708260e4c1c781a5162a1bec3799499066a508ca4d41a5834e14542c083d9105e19bc0de830d04a6104c1f18393071e0c040468835037e069415b85630dae17da0dfc08d0cde069c209801707c20e4c1c683d9071e0a9c15585630fce27c40df86fd095a0dfca0341bf834e20bc337839307221aac3e841a5834e104c129830d037a19bc28a85810602029441781bf05a220d40d283130ee20e5c0b6887c86270cd41c241a5834e160400b83d9105e104c1f0838d006200741c886fd267e06dc0d2818f0f8a3d8426984c9290e32ac86f8d928603005c1c6802507b22cb405580a30d9e0b541668f610df90b460d383d904a6104c012808d0156028c943833d0df906fe07c81a7002e0e341c78c67011a06fc41782d11c5e07a4301888c85a3069c4178017071e0e345e58bcd082600c400e858103321b3c0db82d51b22077ca438888837f069c2098943109a05a40b6886910563d8447d41bd81f20c340d3841307c60e441ec838f037e06f416889650be21b5422694b085a3005c1c7838d17962f3403f8253034e104c1c9839105a21bf4355823085a301fc1298203002e0e341c7836d05a238bc16ec6031d490b460d3882f002e0e3c1c68bcd082600c400e858103323bb20dec2031e521c7c26c8253034e104c07c801707260e341c78e330bfe45944b186990ab6158c37e81bd056e4cfa0dfc20300ae3c120dec1a7002e0e34018801d071e258c417858105b906a614383370df9066614383e10d9e0b5441340f981f206641f185cf034e06640de81a921ba0b4c19041a9837a0c540ccc1bd050e151400b838d01f206a435d911d055e2f5c915852903324ed42ca41bd81f206f41978545002e0f8c1c683d90d721acc35d8279223a211c8bc8bdf25ca06fc1814279871a12820dfc277297506f60de81bf01f206a400b838d04f2372a141c3cd034d09e61f185cb034e0074017852504f2036420986fd10420ccc3668f3e84f30f8c2e588cd07c6172c294808d0dfa2084199822a83db00dc77e8084837f51d407cc017071a03e46e641bd81f206220d4c2830aca06a4a2f82791f3906260d3801707c20e3400e802f01b6034c209818917b22f6c16a84ad0dfa38e47b0810709ca353c08a946083130f841c68391029641c4220414b87c6) (ReplayFast.packedGroup 6 0x14418846e5a166505a369c46d21e11b3e39d87390e6239fc77146cd80524bd2360c27114611aa6328867a8d4b08ac2e946a39d9e0f72217c42f25b9045e236811722c11a0e158883880b30164341469f865e11dc22a85210a6648ea348c0f308a51a2e1228022871b12e41c646839ed6405a340c7150f0a2c1233fc11d22b119f690993e1090a187c29f4677812202aa333c0b301621212331c07d02721a0a330c07d016200ca1b4c3690be9062e0f4811f06ea062a321c2270c85196e03e90c105a9195e0f28d86817f4d3c6d440bb86ea13944f040af8302012403d80230b4206dc05d80bf018202ba32ad3770e2119369a789f28c931b5427584d68c8f4d3ca094645854e0acc0ff90648c8714d4747463f842e36ea31ec07d0162094c044804d04320a6430685a10a46452231dc21925f9185675792ea8c2706047cf4611992637322a9c1810aa518367a1912724510b46807843f086e412429a82d08c17082c6dd46079e5a304a302c6c5246117ce8dc85eb887a42822eed0df19090b2609a82c88bb340cc9148f4324e5174609d813d24ed146621d85191595173621d87d7221e40da2e0c43b069e480a24ac46d092916de219900e803300648ca45258b4e14921a8c5a5253106e60dc882306a1109e21784270f5916ce07c92be8b2f107c226459389fe46ca2c8c47705a90cde19b81648b1f1de4722458d823636a22c3c6a70de915d67fb923e895b168c3f24027825a11e48bb84ad0b8e009c86a45538b5213f22a4cf5305a9150681f871287bf12e41ef43e787ce34da14bc57100dd02be14b80ae84fb102413e44b9881212e2292c47d05a91456205931e8a270954574427784ee1bea277d1db262a11fc0aa90808993089486d44c7827636c48928d1a897745c46df44b988fa16ac16a44b58e8247a2257c91326110b260fa82c8894b008c2d044a1844a46ea24ec2c105760574793448da1be30ca0e9c07903a5122e36a92930ef1122620484731e4a01e418385ab02663e2489644558b46404a14ac5a3052a10348bc442188e6102c16a44178b8e33721f5d0df1889084e10986a1023e3f521f3c0b1215e382a1f1c4371e863f0a1f0c0e51f190f663508f2e87a704941dcc0b1072f432c181439389ae48142684391a35e4f947eb438f86ea4a521adc35b1cb90c961928106871b10248bc8e9105a90df608f940286b704ec09e91251abd0d5e03b876686ab087c357913e86a703340db4017802e40921a7c017095d0cf600b91ec8677005c24e4337802e3fc2079c01701e50cce00b90fa838f005c0e340e3802e038a05dc01701750cbe00b8e948643005c1dc431f802e41a20d7c017035d0c7600b903a8633005c2f54315802e2c1a189c0171e350c3600b9150860f005c89e4303802e4252180c01720f90bde00b8e8a8357005c0d542d5802e0faa05cc017017100ce00b803285a3089436085d082a708948e240a1802e054c0508f2c859b03e42af42cb8f4e1262164d2e324d24ca2008c01107a61d2c0ca42a18d2a0bda14dc1e11fd10a5600b85a31d2a0f9c809428f8cde4bba141c71520c109f636a944084f3427c843426388e644aa0ead129087604cc8848f8e83a73c3421d81331f1e409c9c541cd8d4e40520e0c1b5036606043308636837f3ba437d41bd8b4a40dc9ee41a9a06a492a0d3c1a714be29c412e8a7a834f069c52d825f14cd069e12d826714ed06964c0816b02ce26120cfc07d090643620ccc65d1f05063e099912900f211e4072418d9c5637e2072c0170162010c84c8107219605948da80e501de413c0cf80d283173de47da4189802e04a423c80b121aa432c7968043212a12b488184c7029746d46f581648233419c56540f9802e07340e98032818b15fc767403182223bc2017c3fb078a0ef49c383ba80574d3c012ce09003b07a40f28d84802f031400e8639034e009401585af109600c400b802f019a0b3200bc01d0c72069c012802b0b5e212c01888a501f219ac00b83e307c20e341ec86430c8e1a7c4aa8961119e0a1c16c89f122da1a5c2f88951064e175c70d40f9803a18e40d38025005616bc42583e1071a0e4437286df00621104a25802f0c86191c4674031803a00c44ae8649125900c600e8645006100be00e895d0c96235a015c017004a00bc37286e70056031400e86390cd6069c1f18393071a03e45e88e3f13e2172c39985cf0da2162ca088dbd1f9e390471e94a10c0237ba07cc01d0c720462017c1a7082600ba018c643124d00be01580c5003a18e401281a7002e0f8c1c686f90b260b7c71f84550cf500ae062802b07c6172c1c6838f002e38c4259801d07221134222802f127500ae0d3802507c60f841c6802b0b163b62017c643126500760d384130062031401281a7002e0f8c1c685150b1619dc2e5818b02320074017818d1c7e052c06280f908ae0b3406694a9031106361f18025034e1454062858b0b96005c1c6838f031a111471884e301f1063600b80250a2a19dc33581a70b16062c08c801d13e219f42c28565018a24dc49d8931126624d426f85b109de1a8c289876f100100760188017071a00741c78287179649f45e88b89088a063208cc18b004a19ac00b83e1071a3fcc18c89f102322f720c5c0250cd60e441c7844d10de5262018c025034e0e341c78591079900be06280250cd6)) (q (ReplayFast.packedGroup 6 0x139c07f893f03ea301c9dd803b079230241f880571efa1c34385877d0f0e0e6c1ce83b10766109427f84430a8a424c2ca86df09a103fe0018c0f0b3e30342fe80ff2742301c2dc8ab90e1a01bc0eb863b10fd03fe6078c0d0bfa139c1fe84730b3e175460485471ffa177c60386c91e6213440788f350c5a18c42d6855b206e3bbc414400381560fac1fd800307923c5a001c5d107d60fec1fc85d511c60cdc46d8003007631ac60c90b701fe043c08982e718b6086419f48e789da2a1a19bc07d08f20cdc993909a91c70fec1e28f97009a00bc8e185230832113c46ac2bd0aba45d22e8c3eb11aa0fac9d083f900a230fc01d918f1fde1c3409d813d0ba216e47968c2091bf07f459645b98a121f343be88df0b711cb69918e8c87d71cb449f88e307d6239c63a48e38e5a0144620893f1a3a1c2c8c78c3e8e5b1cb447148e790ae319a471cf0d1882311c6248ffd187d1cb639683eb188117762ee8c76902b038c07a472d879a139c6208c4723c21e44447872d102a304a470caeb1532099c57346c389da1b0a46cc14711b1237e1cc88dd8d323d2a303c60718010e9e1e583a691b7256c7f788d9827a307a303c3f9184e00e47f7813b027a181a46bc95b188912362468c2e91ab0f249dd48d3a5f63a8a468c70b2641232e4658c468fe71af43f948cf89ce4c12466d0df18d51c8e3918e8c882f01c4393433b87920fec8f38079082e105419d8b0e88670fec03c8047005e0f148e18543086603cc9dd844e8afb100c23982d480db0794285806d20a215f2465d139184d128629484a08de3388c599425784ae1bc2464d35714d1231e09d813d1e5a3442462c2031609230e69b812507cd176603e85d8917f063c69944f7848213dc96b463b826a18ea2e0c1350b81109e21386fe8c2b012c06383a88447088c92f81310532060430a81b290a3094c0fd88508de322fc56441958de206523cec20304c23e340878fb48a971e742a548c188fe0b5245fd09d15b522f606080329177146c8f148b98daa1f941ee83e5076a3fca202c551080a3fac8ba844e9163102445848b5882e404a459cfdb02dd200e4018b04877311e409483b88d6b11cc204849d09d2098c3bc86d50896111c0ae86b51ded105e0998417225122c636a85f0915f359c2868d1890ff21fc60248ad83ca4a42455c03b250922a615092a51f59229e25c88891055229609e90752171228608990b6913f3fbc09e8d22913b04f49f3489ba82a3ca244cc8f9088a43122edc9eb13aa176c4f345778aee2c3244ac215042e362a449c03912b5224621d918a911f10ec9c7482b86363f4c21f882b224d223685a8f5a87a711fc20483d29033012c7ae92cd1032036a43cc69310f12216298888490030bcc3498800837b149459881bd224d222e21b844e872f11fc1cb4889886e42421abc3570f112216824865a91070154029834d1d05220610b8dc2878f10141e391e7275521fe10b8c008d970f1c559851b222a01e4365881b0972066243ec47f07a5003e0078738867f0e0419f487b9df24cda43cc69505a921de563808d1471042623f810890eb082c7cc486f806618c40c1486b9e7a37041078c5c81ab413c13980d482ff4a8c14e817e8d5f1abc2e74869a41a1bf2432d2ed1b1921867f683ac90bb142482545f9807a17e242dc84326b90f8603c83e090af00ec4ad485580722b42429c5fd23a121469a78aa88bb302c42d085d8866f0cdc796484f89c61b3a19bc47900fa012409490cb066d2136271926c9097180c13746cf87ee11c408986cf1e9d06fe9f681be908f0fbc8734845856a0acc0328312903b0eec8ba881c90871bf41af86f2906b180c41a484187ee0c4601b8310907f142c40443e1824a489c1f0483d80ca00ca41cc29d2556036a41bc61f275120d628591889063138c22f482f88ce19fa416c2bd27c520ae7a991c6904f04f47a748218a1614246c9481f887a10d419e481d853a4ada40dc3c70aa210149cd86ca8cab015c08f83750caa472a363c6c71d6214dc1d645b784a6022410e8f230a6a16dc82348198a6a485240ac3f921710626096905503111f6610187d89027087c3ec433b8676486a406c9c5139111de1f2847708ea47642e548018e9e3acc03e82d48bb34cec2ec45df87e2177a3fbc1110fbd1f669a487d88f3f100c3cf47518cda1d42277c40b09dd0b469ad82d0833319c40cc447b85b6216a05bc47b016d0d4629083508feb01f480547ef809a4fa23f6c5af1f411f7627894448fb304d48c047d38b5e3afa27bc2b709ed0cce03e8332851f0afc15d8247051d112615b8064816f02dc2244513855e0afc0ff425784ae144c55040c1818200623e8c5a300f20e323e2c5a121451efe00c91728f7707a462745f7a5b217da3d7c7af19d204f46a547af828e04fc64c479f889646c23bbcafd15ca098455b477188f650f23b7c2470ebb0aa433d42fd94a6292c17e8a42861f1d7457c8aef061e2bd23b3c76714a628a412d8a3a8ecf1d9c12f825d14411d9e50e826714711d7652a8a47061229023a9c0b1244e042a2c3c587202a1bd22fbd2e9048e17da1b3c36b06ce17da3a8c6591d990c163a88acf15da2bcc1828af68ea30db45788ace83a74d4c0e9474f8d2a0bca3a6cee9243a0bca3a5c043024a023a399c2bd089e4a8a378c00b23951ba606e911e8623) (ReplayFast.packedGroup 6 0xf8c44a4693810a39e4404412d82363b540964663879a4eea30cc04b0756479c87686630379112610f86ae80eb02a403a80910c32000a03ac0a900ea0254224821d16464f3a224c075012a0fe4048800309ca212402585d5184e239422483fb078a00bc8e191e7075610644428c12889331049888c4680eb02a41fc809100061e8403a8b43168213949bf884918de308c03e863d1b82047c85b887f190e04ec1fe847f0892222444b82d5078a1a4c400cfd31f2d18669bf8c3e80eb0244001937f187e1e84048800307f217542728849127e01d410c857d184218642fe83fb078a00bc423854315623e7a2bec63d24b6066616082af01e901d63d0893f07f2024400184e51092025402685d500ea0fec1e291c311c600bc7cb85230332304c0588eff02ae1a4c44b40758f42179c49f80910006139404a804d00ea1864224857d0bfa211c8cd8d7d0bca060485388770e9e20047e5840f0c2921de058876125be043c85b8b3a8bcb01f42f28660889302c403e804d07f202442ea83fd08fe0b540ab8897203a200433082b90891055e23f813b02ae21fc08783028c331e8449f83f90122000c27288490c311e86048800307f213949bf88490f4221dc5a18c6f1682308c02583cb00fa02c41d583a90a364d441f191271b82047c85b887f190e04ec1fe810d0d260b5243fd0751e9121de04880030f424dfc43f8c3f07920fec8f383f90122000c2728849009602548e18415075610dc21f851b0c6e21dc1f18c1290ef012c1d584ff07f2024400184e5109221dc01c8fcd12b61c3410993ae90ef3044615807d023e1a8443b487f8122000c2cf87a126fe014403a887f185a2344633890b21fa31ac23283fd09d639aa43fc3f90122000c2728849009602541e58b7f075221fc443803912b64bfc09d888b01620f8c09390af1675222e31488da910f2c7c1f18c1090ff012c5bf851b09fe0f2c1fc809100061394424887f00723f344ad870d042618a46de487f80960ea458f8c1118561234893807d023e1a841fe8877861a295430a89e88f430fe4048800309ca21249bf85d510ee31bc61b8c8b26221e8463c487787f2024400184e510924dfc2ea8877187e1e861fd804b078a470c01783ab084a10dc2218fe508be13c427987a122ea1c54a238fcd0072304243bc8cb1881212608a88a4908f279c20989f88c3302440018c231842186460d4829843a4f3a30cc61910911ffe7ff8fe68feb0244649406d807201b2363c04d0d8d1fce1c4884681cb0494072419f8c5a067a07fc3c501fd179e31085e6831341640c447df87fe4a3a3e2c3130f891cb68f387f481cb01f407241c1a4fa0702057c625015d188e2cf8c4a833f188c0cf4279881609e230cc46d1825181e1748f288bcf186430f861b27ed179607180648ba327b407680d88b73012c5bf83e3238516de07080128b2b38248f08df8802303cc4454007800e00420b9c531087e3d7201ecd73007a376c0b98dd08afb322c64285e718ed156e7048dfb00b234d2269cd811a1e01646c24417806e3fba1f5c719227504b610b80868133000c0138863013204b423c9129031e426486584e7260a0cac3ff409987f2026401c8bab067f0cfc0548d1a813344a410180a907f2105c11e81f51d1a0fac6c488c70e5641643da8d950bfe179404c86c906da1fca20bcd7f082e343a1f5c1f50766344210dc2fb027a044c464887110ed009e01383eb198a0fac10d81d52672134c663859f2252080c87c8cbc89a7332c269933919a9134e01d929725ed0fae0ea80a907d6372c0fa8db287670dd409e811307650fae0ea91fb07d610ce0c783fd07710fae99c80a92252080c1f581f5082e4b8469b4417827a00ec97f43eb8e4636aa1d9cf8721ad07562ea80a91e4647ec09981d51e1a10ec8cd8aad08263e4c79f900c83c3138c3ef40278152009c66283b303f6329465c860103c244a4101806f0e261d6c137837507d6416465d43eb8a7a32cc55e43b3998a175421983b3262232fa1d9c5d5194e10cc9a78cad00de3fdc91b40278152009c6bb8bab1b65009e1f583b309a6105c1fc8b97004e01040f2885715a204ec09e88bf08e60ff427392b50d59009e1fc807900724c444ad8fef1bda37bc09e84e70afa009c69644d3882e35aa1d9c41709a614f40fd855b252e0ecc6da455b9be607942fe850b1579134e2698417a69e105c74644d39b0e234c6bf43eb8baa10cc1f58d7709a62eac6bb44d39bf600e487b8fcd27de38221f5c3eb17560fac099843b26223e4c4498df887d744a4099843b04063e4c44383bf9b02437c6c243b38bfa0104495433f827a3fba0fac0510e59000e0018c4281ff0fec1df939d002a470a001c607180202ac001821d03ea03fc00185d5066f087427686b92636173c29985a710b63ad433d82df20350b264668c6681ff000c10e847307fa139c9dd8f250b6e03fc1e681f58a524c6a07fc25308e63c942db88df043a0fe461f803b1fde04ec09e84d30896111c60986bf2152511a001c0ab0006303c2cf80ff18160fd40fa893f180e0b2475e8c08859300ec1c38c0b09c6111447c879b20721e242128bff0efa0b2456541f5800603fc6058c0f0b3e175460681f518120fec4718c07070e3a8c3bd92bb066e2ffa0fac0571fa23ff43c68c070f662a6c276888f17fd03fe001847307fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136e00184e321be1fdc6ab44c79aca395401b906c897f000c9dc8d5f07f304441f1c03725e108ce36a887283e33b540424145851e0f8a075c34b028a07c41fc93b907fe08cc6e381291e5a0ee431d829924b603ac26a42338aca08cc6e343f987fe15f41dc93b90c7e46621f3c5e707fe0f149cf819f23ce10dc41541f18006373c2be8003110246620a2c3e703e20fe404483eb028912ee03e841705ee12e4230c5a9224d051604880372332256c10a8d75082e10ec0a244179eba012c05882f70b5214ec32f80d91afa4f8c2f243eb80960ffc1e2939f23ce0eac21f843706024e2407f41f187ce07c49dc83eb07f3014401b8f0300fe226a1f5c04b10c602241e58b7f075210dc295803707d644ec7948b910d5d0fae02887170e3639fc77c906f037639245f0830083e30ffc04883c900c20f1c6e3807f078e4c048f384e5023a47f438e8f3902e22df40f843c781120f1a1f3c00325e646621d9c3fb0792479c2dc406187f64eec03043b187621e343cb8460874f13744304397812206263a5818920b2041c15dc3fd0575041e05881250086039406a919b214e041a19fc6331fc90aee82c887c847b02c41cb41f587f60f1401791e7272602620eac3fd066505061f192c880eb0b0415d8ac2807b0ff4460400380ea01448c7870d0efa1c6401d83f91fde04f409d885726fe07d40a0803d01220cfc00181d5031208f219fd19922aa46cc101810f023613fc6d48e7b1c023cac698414180ea01448c7870d0efa1c6401d83f91fde04f409d885726fe07d401e814103aa3cb411ed1251c01075603a81f500760fe419f41418076024400191551e52043c101858d07ce2c143e94099808e239403c942f07f60f148e1802f0a8610dc0799083089d01d61fc8099074e01d474687291e72050425d9055044e105c35b91e907d5050603a8e8d0e561d6c1d38099097612fc11e809122e2050421981d5076636e225fc4bb00ea3a343948f39074e02648f491711b7112ee03a8bab013235ba1d3c099074e30fa20bd0590e9604cc70b83b31a910fae82c874b1a75075669d93851a9d050671c93851c2d01d603a8099807a105c1f593a501321c8c5d58d77044e011425d81d517da4f3a04cc41707d64e9401e8099205a415429a900f044e07542078413021e10942e9912f0d3236bc85b83f909ca21fc24c813b0f461e9c3c3879502823c2422f4099807a2e5c20b83eb274a01e41d383f9013212fc7018d83177a4af4988803915a22aac6fb813d1c020fec0de847f1a6112fe1fc86b709ca00f482c8da9023e42dc263887e882f00f42ea83eb082e24fc0ea84bf047a1c8c746872b0eb612ec41d8e5f1f0a45c471244bb9d1a1ca479c872323d212ea25fc4bf127e075401e8dae897f0fe435b84e5127e00f48b88da9023e42dc43f813b097e230c8b885fd108e466c68d8107824a02c4083874f24a912fe69a91251c11105e1f58047074e026420b87231d1a2eac39287270e5235dc3e68ef91e722dfc03784ff1ae61e747428d78882f00f46d7803d07f21adc6b583f90072256c2638fee87d700f433b40998122121c04c43a7807a0d2e048823f80fe02aa0a0c03d0baa238c2ca40759b5600f603a803707f2050401e8fcd12b63fbc386813d047e347c8828d24847f0e9c0a04233806e02443fd8dcb1f9a256c3858dc91a3a4eec1e48dc4807b050403a803707f200f47e68fef0e1604f43c39237047e136a01ec075007a0504847803707f23aec20b414180ea00dc1fc823327723f344ad8fef0e1a376409d871908fe47fc040403d80ea00dc01e83eb12b605047e68d75287e35ba0a0c075012205041f593ff007a0d2c81484be87d700f403a803707d63f344ad870b1aea34749dd83c51ae10fae01e8075028200dc1fc83eb082e4c447f7813d09b74e8469044179a4e04f420b43eb807a0e9e03a823f806e0fe475d403d80ea02440a2934d007a08fa1a5c1f31702372a119c0372772227a01ec14100ea00dc444803d07f60f144ad841509d637620d4d3b91bb905169dc8d72828301d404885650ff605044098863028305041d383cb035201d41fc814509b608cc9d684dd2772348c08888a4828b01d40a083a707f20fac314834a82830e9c03a83f910ee051417d8629028106a604880750aca1fec0d483a71027222c25fc4bf173e204c6e644bf80ea12fc01b8db9112b41fc8b1488b80fe4c048cc43a7812201d42b287fb047f01d49dc8dc68353218c0d4823f04a602241d38889a77201d226dc25301120c441d3cba326563772119c25301122ea49958de2835308fc03a83f907d60d2c0d48b931bb906a61e593ad09ba0ff423f8075006e014403f83f9023a4484404887f0e2e1c6c1b6813b1cfe3be40848f3b00ce3ba411b81d709b609fc1198527074e166c32981a887d70c4485b811b1b750d2e5c98de2847f218c03a803700a20fe443b82fb028a050423f823f1ae604748568e80847f21dc17d83f900ea05140a0847f22761c5c73f90ad1e91051676083110e4a0fac6b9414180ea00dc028825307f237646ba8ba7174a04748908809042a3a0438d89fb028a050477c823f00ce078c1528775069521de03a85af006e014403f83f91f7208cc04189fb0e2e1c6c11b8e7f1df23b0403381d704fe0db440486291bb120262728f5e8f43397c91b8e4c8d5f) (ReplayFast.packedGroup 6 0x5746fa843b27423e4c6ff90df1c19057600188570076469c706870d220e3e4a012c02900c202540ae802485df139c792415d972e039e2738488804b00a40308095004a04cc0738863070237bc86f8dec81cf01840148091031e44a40998043004a02541ff8859172e05746d4818d1e1a10ec7c793a108262abc1a784ab225a12c47ce855b08ea45eca208fd30dbe039a0c6cdef114234b20aec09110b22e5c8fd815d02af10ec0ab8ea081cf039c269415d9bde224c6bf415787fe104c21c9114804b025403080290122055c099818f02be14ec09e80250702215c01d818c804b00948b88da90226284c2098ef5142900961ca81fb0a7a4bb45328a7f08262a14271802482af215c705406180c230ec04ac0a9012a01843194095815202540fe802900c20ffc17784e708e63c940ab815d255a01441e3813d27e2306a204c03b1c550f1e01d8fef07e631021d8c13520661ac4467415d80520ffc1778473012a07f42738f2502ae02440ae42ef812a0184177430391b20c0a1c0c3c9070239b2181c03b10ae3fbc1f98c7485df215c622416587fe11e409480b11e5a426c865830302ca0bbc16084ed0b19057620482630ef203c40ae836709ee0fa435a438187fe0f245c1409581520252184c98d133a0c244c7434b9336265422c8996852f11141d840958052018404a93a1187d06a6273815787fe01f40d4409580c2055c16483ff0052018404880951e1a3e3c43185dd0a32057c46c834b07023c8c2918d7d0f622ab45818297166631d42e684e30826217a14bd0df21d22cec39385cd1df2219c14b886c8703146446c8f0d082626642718c4482af0184014809102ae30fa147d0330d61055e273888f10c61de413180f109ee0572014c1571b5e4dfc0144157805201849bf80a9188500a60ab80291b5d055e0ab80291b56139442c8b9700060a3c70983811c16051c1fb84671ff221246fe8d370d960f9c1df43818006384c5e0804709ca21645cb84b90e5e34dc058803d024a4494179c46120bd0a3e2728b9700060bcc1478e0d028e0fdc85b846711463fe4424811f088637fc69c85b91b510a3e17984e5051e0e048b88da9023e42dc6d8438190b22e5c1c083bf87fe011ca1783c523ce470c41b865d1fca43649f084f1024a1cb40fb881c87030efc01c895b1b610a3e5cb809107961b2c88a8051084a05141478da9023e4c2485e87a31bf24ecc699428f8796445421b804716fe146c29586cb07fe0a3c1098f530d56031636885f70be24ba406286f4828b0f2c88a804716fe146c295814507c252ec94542f3800636dc1fe84e505e60ccc3978d1a85e7130c0488b9710b212e415b84e50e5e346c5cc84ba856f0a3c1094241861a1b1a0abc0290ced03fe2d585a9224e0eb2014c06102ae00a40548c80805302a40ab806118de01845a08003191e13943978c2301fe321c85b90e3023e31e40148dc081ff01f45a18b41012212e401e82130b52449c9cf8c79082e0fcc31e80fe82af02a40ab8061187d055e054815700c2310a0abc0a902ad084e02583cb16fe4edc1d4415784261394030863b012a055c26182410afa1cbc609424189ca090415b83f31092304c04884bb0b2a00e458f42b780a202445998c77185e12ec74b8c1b0e2204f408a915c8483012c27283ff07962dfc1d4865d086e31041f98849110e00e47e685950e162c6c7a9809682af084c27280610c76025431484c318820fcc4248c1301ff0ffc03e803d0162055c25c85a923e2225c8938ee905e63d7415b82410d4500a601480fe84271394030863b012a084c1a5857d00520e041fb90e31092306a1c0cc75183e08661f988488053179c10c804b07fe0f149cf91e7075610dc291882b0d560e04368894f24c63ad434a8f9f005243621a5c0ff091a00e446b421380c218ec04a82130696183c85b8c448697179c1ff83e7069636f48718c5c869702c403e84e5023e42dc63a8b3b07e621fc09d834b07ca16ac2d4810d08460bcc15c845286970b5404b84650f460f62109c04b0426014427280ff091a00e42ee895b069636f2109c93f078e2dfc24684ff042642dc87b811f18b9084e01c84e518ea36f410981ba8c7702a4319c0031895174e27280031912051c1fb90b708ce228c424811f1ff2110c6128c6518f616e61d9802e8b2b11fc1f9840903763fbc385813b0f0e461c8c988968697142c74b821384261c320d4c4b90b1901861a5809119260182075c43b24d501861fc81a901d601842ca85b9079a00dc4ad93bb1c7d16e607580371f9a1c2c2dc84e71a3a223c6aa45b9806e3f343858e7f12b6394c7e28d628b2b06a4075800307f64e845ec8bdb1c8e353c03e8479006e3eb44ad85ab1c7e139c2c6c47900fa3e249c74061835203ac03088631c6200dc9de81bb27de38fa030c0eb0352163404883c7079201846a7458d8006218c72344c3878a4dea0d4c0eb035103fe1e2939f009610dc07f83aa81d703ac26187f50b2a11cc2c6459580a2463c38692d509ce163642b8db08a77215c69944c381d600fc261853b00a2463c38683e323321df408788c50b1914ee9bf87011b05130e3fa80eb81d6130c1fc8d1e88730a3c21c44c381d6130c21d83f9006e0f8c4ad810f1f263492261c3f901d64ee469140ff8cba0ffc20a8089078e479c7f28f5309e217c407f84c30775)) (q (ReplayFast.packedGroup 6 0x5d209bcd451b7a4f0470d407580b2024409b807508c204c414982b709ca090409e811512ee057c2758984856f000c6ef429380b20094129809108c204c4125917100ea04dc001919b1afa48948f28ddf1a5604f408a8a0d1412097450c4241800634aa116c22d022a0474612422da51a320a03ac13700b202440588f43024e442c2308043011e0c8c11680d306720c9c84c930f24aa035489b80750426483437a422d88c2010c093808f1e8601f409b8059012235f4116930f007a0c9c2d6901d1efe4f74279942f0bc908b6230812723360244021808f064601648858f43026e039436e90a709024954193832b1efe1bd4a4f87b70ca6084c2204193a77239720aec4e309ca397209bc461026e041c04886c300b20094001815f00ca094c048824b00061af4276889102ba29d42718de482bb094c001809124b2055e42b8de482a304d4083c6bd119d019609e81471ac901660328059004a094c048846107a6041c0a2c3ff102e21c436a84eb26f60bc426b841f01923f72083c46100ca0164021807909d60f7c0999359091103be12980aa80cb0164012809108c205140a88157020e01940c9815d004a0164230815102ae05146de820d01de0f2c116808d0c2a270a116c461004a0164021815d04a608b4047415d8122009402c8461028a0544083806502ae24fc0ae81939ca6396c17783f30d6d0576048815f1b7a0dd4129820d02ba349409e808d13163da4535415d8122057c6de837504a63494089815d1ed204f45084065808601e442281571b7a094c0928fe1011e10dc10180e5090601940c9934f01de01bc72d8711035b3ce48f4419396fe45ec7e140ef86ea4d3c03787130e221d6c79c826f23d2180c72c40658086049404780e509060f947f08437087e02c403c884507fe17ec1f08fd30302168427e80f900ca1d340779254820f009402c846102a2055c0a28dbd00f20ffc048939f078a50bc08382410326057c45481ad011a185406889c30612083444e41ad8086023c0d6830e8327010c092935907cd055e021807907fe094c786843b1f1e4e8443181332252104c9a384b1155e0d3c7ce92a1225a11d48bd94411fa61b7c3264151804a01640a28dbd08c2094c0488151032601b6021806c82a305140ab8293004a01646de837502a20e04956810f09ba05dc39e8ef9234e3722149ce3f26fe0a4a0abc02500b205146de84610122063c0ab81928433044c5088f6912ed064e6e48193027a34920c9d1a700761c447f78f3907e64a246a9415788c204cc01281450702378c0a8cdc90ab237820a2c4610086016401282530122138c0a383f710ae3b0485b87270e52043c77c878b1e724d6447c817506ea3dc40a881570326387c70e8145109234f20c9d39f1036048c1f38b1082af4e844318e1e82a338541c08e18820f4e7ca17881b067e048a07bc3ff077101b62198125020e507202cc02504a602442308079008604c48b8935901ee016425c80e7056e01b46ee8bad09ca1cbc69483eb097501b6012846122e20244129804302624d6407b805900f212e415b934f00a207ec073808f040601b4272815103261c2c73f84c302ae13ac55b8a250c0604546934157812202c485784bb027643a45d0415189ca4d645c2872f1a1a02c485782f305ed01b69a78ddb1ae6180c03681930ce61c4c36a84eb0eb6410437d405981ee1184098804326b245c401281230262010c047917107fe0244028805902a2077c0c9870b1cfe3b046e990bb1a4a03941f2809682a335d48718d7080b3054402c8dd921ee37420a8c04302624d640ab4059808604c49ac808f22e205440ab8d9d1b2e016468a415780f2094c048815682a302444ab80e51b3a365c23290e4824701e49d086cb077d03de23080f7024613949bf81510e5e347a0a8c1310086023c04880b1261e42bc191832b064e054406980f505ca1b5427586f68247123407b84e5090e11840989171004a02449bf84af02be1ebc0918381058a125410c8e2c8247094c0fd8123269e045450444af8262010c047917104a6024405880e501aa12048cd8d7d23ca429c3b083271efe4f7422081830cba179482b934f1b9235bc0a383f710a903de230813100864d6407b80e71bba1184021813126b203dc0739171004a371c45b8d7281ef03dc246cdcd10ae378a149ce3910ae396a07bc461026245c401280f705260e04162813d091a372424ac13d00a2138c76084711ff21c9c6c88ef92395123642b803b116e3fbc1f98d98858b0b146888d4b21ee351a162c857116e345a149c09101ee057c2309171004a094c0fd853d269e048c09e8a6525da372c41a8d6e8247048c6a688571ac1048e2ac8d1e81ef11840988043011e45c403c807f05f60094129809101ee02c40b2832301ca120406a919b1afa47948538761064e3dfc9ee8441030618e432e86610bca205482b804f058a4af424681230e6a1d8c1498a5d02ce2a72246d079144e208472c4461804a094c33b42ef9ac6437c6aa41a9889a1ec4584416587fe11e499d816505de06a222ccf370d4212bc7ea432d9f0e42ea191c12501620cb419180d3157e4952228c73f02dd10e624a87a5104d105e06d92cd24550f1e5308a7304b629e20aec9771582180c4c3409589ce11cc2288f3080c30dd4933402982224172012c0030052025403080250266) (ReplayFast.packedGroup 6 0x11d49ac873306d2155c7cd881f0961035601283ff0b46025c03c82d50152010c000809109da0394095904301aa1b84353944d25d2199c12386cd057220f206ad04309da0ffc2d1807905aa02a4021913f0b9602340e5857f2166073c36884850cce106c06a92cd1029073e2fb86f4839717c42fa83690da2073c0e58667006504ae1ff85a300f20b549f082b7278e089c370913e81cb00941ff85a3012e01e416a80e50792101420f8fea81cb009404b84ed07fe168c03c82d50152010c048841300c6039474785cb011a1b84353944d0cce091c8cd80d481cb000401283ff0b46025c03c82d509da4f8426e80a9008602448bc84ff0cfa41541138645021e44fc34c86ef0dd61b84a268587048e106c20f919b012200040af834b027a051c3d791bd1ab1025e01285a30122039409580ab04a602241389207012d09c60b985a307fe45e47c7843b0a3e1f5c889412b812202ac072804b004a168c1ff917904a6022420983ab0752147c89386d10d4e09c4a2640e580020244072812b0aca02ac15d87fb059300dc1fc895b1a950aee18182c8825703941e682bb22cd0396012809101ca04ac79080ab04e309c489f40e5804a024407282bb01560b3c04bc0910002057c04b860f0272285427184e51ab20fe463e42cf87fe168c35c901326d609ec13886fd0bea19442ab8fce85770394048800102be009400184ed012e183c09c80ab07fe168c41982d5143213b42d782530c121f6c3f087f10e0e0aec33e85cb142e1bbc3758a1127d6286a15dc25307fe168c41982d522d6087415086ef0dd6282c5078a1114360b3c17f8348856f0ffc2d1807905aa4f8433e93c70dc2172a149c0031abe4dfc6a842778b464df48d684eb0daa22c40a285850df5062605483ff0b464df48d684eb0daa05141e685f103121bec2ab86b30cf60a9c3e84275879a459a110c3ff0b4612b48d686d5078a02ac2f887dd04e23a3a0d6c1a512ed064e1ff85a3095a46b427586d50be2064c2c282770155064e8d684eb0daa062435983ff0b4617c4256917901560f3413a82710aae0ed4747853f1fe6012493c877083130ffc2d185f10b961be4379858105be1aa2095c3ff0b463bcc2a886e10be1025e09e814711b24ee46ac4001804a00040c48097008e04ac4ab812520aa088415d8b9305f60864141934f0006064c03780390e2206b46c74283800638a41ba82928433000c7038e0d21c637fa04bc097031106f600182191c75064e001895b1bc9062601280010312064c179807d007a0ff42d2847f01622e4c0de93b900020bcc15b41bd8a4a05cc0018b47168a32340de8423224e31ec221900f07e6455c61c82830f21064e00180010312009417982f705f6064c86f83f70622393a0c9c00303250bee0258b9307f60f149cf91e7005e0eac21b939311090bde0018b450ba6320a179c51903110bbe0018c891d821c9c3c588f9274231ea0c4c001000606241778e3b277231c2177c00326fe377a162c00326fe320a11ec00300ea08f471d88411c8108f6001937f0433215c72e4189804a06241fe84e722ee0ee20c4cf2d02760244094910b00060004012906b00ea0b0408c83ed07f64c0c71990df1c81052e00188571ca9046623c807d05aa17ac08c4075800631c442b8c8880030094048800105f601d40a580470c8601662d1807d07fe0b54241831f016204943a68058829701d404bc397004901d603a93b9004a0c7c2d1807d07fe0b542418481029601d4000811f216e13948bc80911672196c2e58699031231d404b870b0f4606ec24c80351fc506261e282c480eb052c00080250b4601f41ff82d508f21204241846522f20c7c03a8be918fa196c01b8e8f0406225203ac025012201d4162414b8002009418f814b03124ee41774189823e42da0a5c001004a168c03e83ff05aa11e418f814b18fa338471a414b8296046c85b414b90ae31a2000c0250b4601f41ff82d509060c7c04880b1000241640c48043024a1d343218059a4aa0d9c0a54001804a168c03e83ff05aa12042419179063e024402c821900960b141e288450cb63d742e58425047a119400090e50d76317210cc025063e024410c823c85df4dfc635421980b203941fb831126fe316a072c0250122086202cc0250b4601f41ff82d508f212042418465063e024407282c5078a01d402c8e49006e254c7e642c58b460ffc8bc93c30156094c0444075878a01d402c40e5804a0c7c04880e5047b08646de40e5804a168c03e83ff05aa11e404880e5043302ac2d1920681cb215c70b4075806e256a02ccc7d21ca31ca012c003004a016403a84610432039411e82b71bd2047c2728003041a10e49bf91e9058a3542120c3750006357c1ad832d1c9d08f60018e291a8a086e272872e81cb118403a812501ca0ff411e40e588c2010c092808f004a086c1ba821900b2000c048815d0526039423282ef0482399a177c3d9096a1eaa162c4590e750a4e00182411cb9086e03a805905890866230807500b200941298003052608641628375026644a49fa8f930406109480080910496354492c821a858b000c6e142198526118403a8059004a094c001809102be019416283750266090410c8d64858b000c02c829300ca01d46a28dbd09c611c442b8ff91c364e84710429388c201d404884328483138c0a38ec120e6))) (q (q (ReplayFast.packedGroup 6 0x33c21fcc00116c10fde0008b6287e7000465343ed800232aa1f5c00119490f8e0008b4887c3000465443df80022d2a1ecc00119410f5e0008cfc87a7000460043c78002335a1dfc00119910eee0008d00876f000466c4399800233ba1cbc00119950e460008cb886d300046624367800232fa1adc00119e50d4e0008cd08697000466143498002340a19fc00119d10cee0008cfa86730004682433780023332199c00119c90cb60008cf486570004685432780023422191c00119d50c460008cb6861f00046564309800232ba181c001198d0bfe0008ce685f7000465842f780022dca179c00116cd0bbe0008b7a859f00045b242c980022d62162c00116bd0b060008b6e857700045b842b780022de2150c001169d0a4e29b8548850703b44378f3484ef0b0415e82b9055a433c13c427584be099c4d041aba2421c7479c81aa84e7008400a80d284af055477540f3a2ea2354079852f216508661078218849f111425e85ee849719e42cd424780023302120c6310c3a14847e4423d8b3e17f42ef422d8c5a11f4116949709a108b623e868d05a9075631885ad201101b69b880a903aa01b210dc77d073108660428e7922c9082e1e28189809606249e141f58da24f1a0f0cae308262b920e7ca61154605ac54f41cb8b3e085c744412182422c5a0dec073070e0f5c7ec41ab89ca05c20d3c20b22c506562ff826d23a63efa0c9d1e91eb23f620c6c1df00723be43a38194831717fc7c883750ead062621b83a882ff083442541658b4645e432d410b808601e41ff8125016211fc199803d07a6023c08585a9064e034c6be81830bc9055e8ec93a68297315c7518c5480b34164021874b044e0162008c04b078a0fec9cf802f0a8600420a3c62b0d0a4f1a09ec7b1206104de75683528257196413940f78d660ffc2d186df0cf65134974939881cb4a9415082d481ab168c1ff8079008e45e41e2942f0db6196c031409388262ada046c3ff0fce084a03ac3ff0aa20f241dd85f122ea132a032c13300864d64073405180860144276814704e9014627680e4804b01f423c82d48007059407b400180060094000808d00a2019403a9059172602a404984b301aa086c054905900062fcc5fa8e071c520264089824081ab357c6b48d45031634e2049c00301522e4c82c81f502ba0864141872f1aca438c6ab407580ca023400084bf00e902461d59049217e112430c40758006309410d8c8280cb01440128f0d1f1e10ec03281332252104c2e484b080cb0144012843b23720144000808d2742019400184db098d0196028808d05dd01460468001004a000c04880510526019482c80a900ea38ec70d8df509ca0dd492c809280eb4dfc0018e07027a000c71491a702260dd42284065800202340288293000601d404680510002000c11692e7058901460288001004a02442398065008604cc9ac83fd09ce12743564065800201440468025000601946a8807587f231c2032cfc10c6501460128001011a0144054905900ca000c0ab4065800601946a88df51c82213c70d405180a20094000808d012202ac11e807500060f94870813702360f8a028c02500020234001806500a203540bf812b0812052a0bfc003015241640328ef309ba05fc6a88df51c821b3c70d417f80064dfc42b81bd17f60cea06ac05101aa19da095c00300ca35447198e4121d21d5454d40d5800202342b28003012201d43fd80d509c6390206ac00301221fec6a887f71c8101460128001011a02440af805101520354095800302ba0194048824b037a29d49bf9258825704cc83840d589ba000404684ed05261cbc0de405181aa0144012808d012202ac001809100ea08f49229013066e1ae498e92471f2a4b2c5ee85ea80a304ac0128001011a000c032809102be05fc02883cd082a0fb453e8fef09c600ec720417f825613fc0128001011a000c0488075047a02ac90f81370236416c164412b8006023400080650122057c01280d520b202a402883cd1d0e264c5408a83233635f47568f69049e29841e3856f1c210146001804300f22c3c2e280512252023c0de810f20ee4dfc72040d5811a13b411e408d8002009404885a307fe023406a812b02e62e4c11090590152051425686d525d21dbc37d412b804a02340008091025602a413b818882570094048819301190356275808c812f104c1d5408d804a00040488097011a018e1ff85a300f20b548bc81d327c24e94054804300c621149e386d10cce449c1c89115039603e458140638b460ffc8bc81d302e64e9403c82d501520f149cf8063086e121436886a7289a091c3ae81ce811b00941ff85a3012e01e416a90590086000404880d522ce04ac1e69043028e05fc0468e8e82ff02440128097008604ac06a9167079a051c1ff85a300f20b5405480010b02162c2f8868f090a106c20f89ed1afa0da20a3c079108a0ffc2d182d522f2460c809412b804a03541ff85a3012e01e416a90590086000404880e502563a3c9d3808d8b96023434484850cce106c20b412b8122009404b80d501ca4ab48b383ff0b4601e416a80a920b2010c000815f0cfa4154113817f021e44fc1b48689076e121433381af0356106c06c919b1ed2091c09581a704ae04f40a384e51ab104ae6d4818d0a763dd40f08e0081cb0ffc2d1807905aa02a402191790266) (ReplayFast.packedGroup 6 0x2461ee8423008a121c04483e9015615941e2802f088e0ff48f3804b02e602421f4c089008a0f4c19b83f722421c6c77c806f03ca20a418743dd808a03ba1ccc0dd22410b3636a87e50fd20f741f485a901da0b321cac47307fa3c947c9841921990e460ef854a86fb15d47db43638ea21bf20dcd34f0cad016e20c807b01da3b9c15a805b160106d60dc81b48677455477d871a863f38047248e59286e31f2183c2d5201211f47e142ef81ee4d8474742b782722062150c2a1075a01ec18985a30b963a3c1978483014e011c89380b10b424d82150c5a30b963a3c0538047009a4d82127c20f0e321f340439165021e446a114c045015507f67838203231a4b2c38d83e50efe164c2e541d39392271c22d89ce82af100423f81550c91051612980a703fa123207bd17d065d03ce26f840107fa0d2a06ac04500d60ce204cce5903d2380203cc489065a20fc187406d87de093a031c40b0a49016691082f906c6028a028c13f1a75011e0528045808a018c03c85a3008e0c1c1234047808a018c1ff85a322f2016419d81d300a1011602c804520b202a46de8353008e064c19f4047808a016403180a906a641646de84cb0c860bec06a865506b50116031831f00f20114054804711ca41640a282a10b460ffc8bc91910b9603dc2759132808b018c2d1807920120ffc29280a9008a01b2047c0a9072d01b6211806307fe01e42d182d508ca01b408f90f507d501b682c8432808b0ffc2d19179008a055a031c06d077d0166036808f00b20bbc1cc82b701e602a482c93d1078e026424283110caa122202cc08f084612cc02c8062844f4d3c3bb8a8f04ca2a82047c08f01e641641ca84b30722089c1148059072a044c1be4391a252091a113c4b320b2089c114c0510871089e0548391044e04cc1234227a0b2016411384b302be02a4114837d80a212fa114c375027e28448868a0903be0faa079c4b300da0eec89490590152063c0998227090a0f1c0af847106220dd4089813f03be28448868a08811f01b40799059090a047c04740f3811e416402c837c811f119c879406d815201b407983912252136c0368043011e043c82c91290e9608a407944db8326091a114c581087108164dc89b30bae26d20c5c07900f60f4a079c42300da4e940c580f306d1062e9d28043011e01149e8900f0a6a144c80140f3872207a49d281fb07d60a841c8860100da41642ea931101e60edc26d809881e7081454a408ba1ee0d4a036c39100da0a8427b808b116a091a045c2290866064c045406d80da077c045820309fe4402045c06d011603cc9d2842281e7175403c84f70542108c1b48039079e0d9c1fd942f005e0f148e1851f279a03cc802406d844e0faa035c06d030a1504104806b0072077c0c58e850f9e3be43a390fe831713fc2888ab3084501b62a3806d031609540548397254e11822a3c06d031609542a380a926e20e5c6d4857d823e139476445478a8e01b60c582550ab615f403683ed03260f822bec55b0afa09541be857f0b0347ac240457f832609522bec4230317062c2add17107d5062e0c585408a8f02a41f9454181520e420c5c25507d6083421981e903150a6e7ec842284ab091c013825501520a6c1f9806b10c615046bd830e853724fc2118ebd07224a5c1b3803b0bfe06ec7ef870d0f9a1df42de839b11ba0d2a12ac0a9030a0a6c2b2802704aa127214dc54700fe0a6c12388630845151e054927f0721095603585ff10a101ae03582550a8e0f1418782090a160634891454780d6151c1f685599f8e3a8a2a3c06b0aca16bc29e825303f620d2035c07f00d60f241e58541066649fc18745418bfe167c02b854107da00ec8c78fdf0e1a0bec3e6877d1fb20e6c18484251e2115060ef855880d717fc6bb8547269e082401c83c5065a01ac2a081ba8ab30fac93f8559084501ae1e985d504a601ac1f5927f24b2156612a8369008e2dfc27f855900e21f3a2acd0c707d5151e191927f1aed0a6e1e9802707ad01ae1e9825500d6083649f836880d70f4c2ff8423053647ec219820d00ae00ec035429b848e45c4219818b841a062a035c3751eca01aa12ac5ff0b3e1754129854700ae3f4433a87890f1e1f34381829b0ab2095427f9259235e10ec8b882471f2210ca12ac5470b3e17fc02b86751fa21e3c38187890f9a15ec12a8e848ab3151c2ff926f0a1209542bd429b8bfe151c02b8fd10f1e1c0c14d83ea877b00ec27283bc8aaf49843d293c4852f0fbc14b455195fe104c5854549889a114c30f82ad0cf509f613e84548a870fec1decfd9085a1e143cd87150886463c02783bc801f4f1408a813f001d14fe10783908a6749c49214241844a090473d90330a660c72210c07b08410006000902e86fb00041be42eb80020baa29dc001287514be0008e268a43000460144fd80022dda27bc00116a5136e0008b5689a700045b444cb80022daa263c00119fd12fe0008c9a897b00045b644bb80022d520a6c001029912d60008cf6895f000467644ad8002335224ec001199d12560008b5c891b00045ad4489800233e2242c00119c512060008c9688f3000464c44718002328a230c001192911660008c9088a3000464f444980023272222c00119a511060008b748873000466d4433800232ea211c0011979105e0008b4c881300045a844058002)) (q (ReplayFast.packedGroup 6 0xbc1234013806e004a017c3bf001e00bc01b805380260d9a017c00f00fe00bc9dd80ab078a15941fe84e708e63c9401b86111f821ae48dc88cf021e014c17186530cf60e0c128827f0406087404383ed10f61c6a029c6b9028a1bf413d85eb0b9d00be017800f077e00dc9d0801301d63e3c1db84ff042e046c349402f801e0efc273847300a600bc0f9842280a700dc0f4824f0e1a01ba017c07f0aca14fc2904013a46e3fdc0dd400f801e001c017805309ce004c1b44053898e2e4c1eb402f801e001c1df806b005e18a41eb402f89ce004c78683d309ce00dc1e2832d03761c3438c80eb111e4b6c040401387964eb2007c53b01520f4c3fd84228013091c003c3b907a602440038009001e12ec00981f300f1004e1dc83d3006e003c88f871b0f2a19a433283bf0122014c11e8495029a0fe2007c3bf0026003c1dc83d3006e447c38d8ef9023a0244004805310a600bc16480e0805f0efc009800f07720f4c01b911f0e2e1e1c91b871b0f2a02444298565001204840178443029b13949fc845e824300dc88f871b1df2047416280e1835620240378069069a07ac07e405387ba3a8a007c3b900120f4c048800700a6047400784450c521fe41cb400f87720f4c04880070012014c00784eb03e60c8c9d683c5212e0cb2007c3b907a60024048800700a603840f9800e81c30ee41e98091127e07cc27593ad0792425c199405385f60d241a9893f03e60cfa009c3b907a602441df8b8107720244009851123aa0f4a009c00701220ee41e98037077e447c38f84d901c2004c0e5850501c200dc88f871d1d3a1c6c77c811d09ca06ac037806910120484984834d03b2078c029846b084d038626982c10c520b22009c3b907a6002404883bf10120f4c2cf8215006e447c38f84d901c21d2400982a3053e07640bc83790ebe0642009c3d3023a004c1a681aa81c31a7428785be802700dc88f871d1e721c6c77c871f0e92047410a814d00ce078c1bc87750ee60a94272817101c2004c34d846b2381004e039911f0e2e0e2c08e8215002610bc8db4013842a01cc1e88469002605ec0c387ad0d3a4dba0a6c00b01fa078c163819081fb4d941bc4009800e0efc048859f07720f4c01b8f45041e17fc78e871f0e3613643ad87491df216ec0be80091eae0a048fc8b8103be09ac11d8079253e00dc16391f50e0901e625e84950c520bda004c091077e17fc1dc83d3041e167c7a2871f09b216ec00384090012140c280800d001f0bec6bb862907d90036106842280130ee41e9880907720f4c0488f450e2e0efc2cf807908d2001c10785ff1e3a1c7c73e84170eb605f438d8ef9006e3c7c08e837106ee003412d800f23ea0a9439b8ecb001206543b6824d01fa05320cac11d0355003610785ff1e8a1c7c3ad859f09b216ec3da80371e3e1a74753800d0f72145c21587ea801b1f04402800c82fb08e40ed826a80f30efc1dc800707a60244107859f0bfe3d1438f8717082e13642dd871d1e721c6c77c87b50eb600dc78f869b0d3a1c2430b87690f5a1ee440587c7001a08ec11c817d006e01cc08e800f1d4a09bc28b81e7070e1bfc02985b702dd003e12d837723ea1bfa006c5ff0b3e0654136826b07e215aa003c091077e0ee41e9859f07f602441df80070bfe0ee41e9820f0b3e3d1438f84d90b7613fc0398717104a003438d8ef908ce43f425987e3001e238c1b3400fa69e3b2a003c3bf01220ee41e981bd0112100c233859f00e61fcc00385fd08321054039859f08ce1fcc2fe8419006e137c09083f500f2003a20ccd77065a01e610a847c800f01cc2cf84670fe6100c0038079082b0c3c10a8411905e10942a3407988ce00dc26f812107ea167c03c800f87c20ecc007845880f3167c10a913b0e3e13642dd84ff0fc5001e039859f08ce1fcc00383c5096648b441288110021001e039830f065a085428581e500f2001c95787ca8807119c259859f00e624fc47184df0fe60cb42fe8403255e48b20dec1bd0845100e4a28413122906f61fa84670b3e06f21fdc3f508ce06f4211409187720f4c048835b806e047474993bd0ffe108c9fc83668537121c101821f0a5e4582079c4dd01e61052048c30301220ee484b83d2812302441dc83d306960a6c08e87f917260cca14dc3b907a600dc24380ab06b614bc040871b0efe4d8c14d435b84a60f2420191e71de60d6c044852711ca4d2c75c8015083210421adc493084502461dc83d307f6425c1ad809106590fee1fd853b877202aa1fdc3af07720f4c2ba854b0a760fec275803706920794374453b875e094c29d457584a60ebc1dc83d31e1e14ee29d80911d260cfa2a5c2fb012235da1dcc3bf008a01ac181417f83d23dc47b1817e86530ca41dc45478796201a292c4ed1d4114568fb8104857f0abc15f81f90b3113de7588fa90df907d69f081f51f61136e30d901e84c711cc1fe84e71e4a0f240f7877904c6122c04f815b02b208c49ca858924a209e2266c1d51e6911f623e939e821305549c08ee902110fee1fd83c50829132e1868e9888ff13b423f44bf89d63bca244c3c923ba467c58784cd083e4734799448580f6100416a447f8d7207f223ec425105d11c641184d487ef4a447ec403d80f600f4997851487df306427288aa87d707940f48d8087bb1e143909120812302440228e9307a5) (ReplayFast.packedGroup 6 0x1452092c02b045d048e001824082171e8473140fb80021bc459d8b2f25622cda077cc5b1b7a317c9588c5c811712cc09f84e10115039e3a192bb18f502d6156908a8157000c36e868d0b2102a600080a905863ebc1ed80b5064a02aa06ac0370a650316000840d0fcd02e61b287610ea6186c89b40b380020ab415c814f210d02ae000814f24b902a60008faf210d029e02b82968127024450389b50ae2280a048c091136615b44db40918ade15e4502408f8ace15cc502408b98d64c1c63340898a6a149c0fd408188ae26b203ec9b708ba26ba03dc26504ce01d606e808480d713bc000403d8002017c01e936880cb318c3f68c4880c3055c0004053a3b60002022c9c9131605ac4e0402fa4320002015c0a7000100961bd8f14803f1b140a9400da8a63abc8494009800618b40ea4007814a0002001c07b000300042b28003008a0f4c03287fb005500060008003008a0f4c0038e93048d001e01780018002001c2118003008a014c1e940078002001c001800909da09c2004c43b00960ad4153890e800f000c2d1800100120ebc00384e304fa0cfa003c00907fe000c00085a3004a11e41d780070cc60cfa003c0090006011485283d28003001c21182470006011403282210002000c02283d3006e168c1ff807d003e087c0068f5d0b96109434c852f092d0036001801f043e0ffc2d18253011200248bc83af2886059436880030a3e094c0448045001a42fa00fc25301120ffc00185a322f200241d78045227e3a3c0a3851f02ca42fc35d800da24e02cc15b40018006418c02283d3040644fc35d8000800f003400f8009000601141e9800705e60b3c1dd9437093a4c444148308803f000c2d7809105fd0036001804507a60f5c84b8009801a00241b4400d86ce000c00685a300ea483c00f905280572e4c211400980c2108c015800880c30024017c003008a11fc1e9400980120efc0178423048e000c02283d3085a3ddc3c08e9d09ca0474917849904061a6489f402f801a00bc202806100cb08a4001406180063c3c1848173059e0ffc2d191790416067c1e2804507a60d5436884390a5e04e4a2682110d8100be001800d0b460ffc030807d008a0f4c01b9179009600bc1d49167084a02ac26e82530536022489f86a7031100be001804507a60f1401783e905a220241ba83b680c315940018045044100be001804507a60f141f4902b061d00361df8009801a0022007c8ad1ff500262ea8008801b000c017836680070034001851900c2003c001800d006e10ec9de81bb0e1a1c64040810f02223e4c224406180060034015d3a106cd009e10787c2801f00341e980a90316000c02593a110c63e3c786843b12ae04cc8948845011e009c209840f035244b42588f9d077e4a841a79179288211d435e86df063627cc9a7802b017e0cdc07d84608007000c006800f084606441e980a902661114256806b00760efc032838106a63f7c19b400f801e108a014c0b9062a12aa007c003001a003c03f80ee801f0f4c01d8029001e0efc013806b01aa3f7c75e84b480530f4c032813300520e041b4402980760d2c7ef8366801b00341234003801a0184211808b07a6324c24e84ad00521184001853f286a0f1a045c0610846022c2b2800d015212742568353031e118475187810f0a3ce438a8f6d00de044c0eb81e51b52088c1f9408b8aca0034045809307a602a4047849c8127324c2568da905d2046c42e408f804e01941df408b801a022c1e980a9093a0194007408b87fa0034649803f093a21642568473026a0b5428488cf02f6167455a406184a600340f48f710e1a1c6403084af01160f4c0bd918c811713f400684c704a61594013832b0006039c1ec833902be13b4271813f133211c453140619ee21c343be87190c063d1475183d305fe12340bc83bf0006039c19f87af02be138c473400d801a06942a083d2801b139400683030aca06941e980a90c0607a44238d7d1d5a024c55440439fca4e7a006c00d060501060ef83f6801b010c00681a507a601ac05484e500c2023c22283c7085a010487587850e2a1e6c2218f7d029a0cda030c043001a22dc2114043801a06941e9818b0216001c054818507960afc1ff8547087e10dc0218b7f00c22e5c3658f53060e022c19b4061a7461374054818507960afc1ff804316fe146c2a3843f086e1094030812326b2084c26586cb1ea60312091c4dd026204949d785570901018608f8060821700340d283d300d60c9c0d283d30216114408a84e5057602a4222818503f64d3c091832d0caa43dc175834909d62892091c4c30245042e22082bb030a06941e9810b285e048c9cf865d106e0c02085c32d021643dc1a4400d834a0f4c0c5836900d6010c006893f0a8e2dfc1ef831107c610dc21f851b09ca0ffc36582131ea6132c18786d1097221e434b848300fa0bec98c8458801b156c00683ed0afa0f82006c00d0afa10ca0d2c0070322425c1b384c306b60d2a0c8c423192608fa03ec46508ce11b416a807d0891061e0d681a5133205b44c8417b8a7e0c0a0bcc04500d612ba017c045005e0f4a0a6c3c91fd5051609d923c824327f42b68a0081c3193c33d407984b62aa2029cb93005e00dc00783bf00a60cb49de8348805f4e8423f8422801f003c2b28007077e00bc1e9804504aa009c263402f800e)))) (q (q (q (ReplayFast.packedGroup 6 0x35f430a80bd0ac64d647a9808d090a027437240c1800e24fc6134081800e24fc1e5808101823c3461840c18002020402e80070796008c0ef80c10a8e218c3148c7d21ee31cc3de9369233e320c2c18eb70205030604080070046149c1e58f0d1901020602e80070046149c49f84ff006e02042a38863272e367c5f78bf103be02bc0d3808702823702057c71f24121c6a040c001079624fc04091dd00ba3d1438d8ef9006e008c27f88631cee02960dd8d968103008c27f805d004e24fc4318e771b410176000802b00ba18a420083cb1e2e001c49f8547084a01ac040808f1852314c87b8c4e811f00ac06a90971bf102060158c511b0640846fb406b80020f2c49f804b0c5222ec011405d800200ac314840107963c5c00380230a4e24fc62b8e051b0e382c01b811d21ee1ffc9fc8dfc80b727cc3288aad0101008e015800300021f8c052802308023e3c0258f5d087e0eac21283c5082601ac0eb808f01ee191c060811f015e31fc0808c8d167e139411680d300b606042d09111036e017404e8ed1019a03442b089d714ad02be01581e918a2316427292370f1a1e5c23185790aed023e000802b0006008c05287e31f1e3d74212804b07560f14209806b03ae10fc21b8401006e023c0f48b97002637dc1f58bb7223e0354060871b1bf23be40698069009e1682009c02b212e004c703408f8056054c0eb934f011e392c272811d1012099c4fc80c714ad023e0018001006e425c0dd93bd28323964386822d0e32016c0e0911104063b44042406b8056012c1d583c51eba1f8c011806b0402208c17184d5011e00ac3f1804b00d607ec08f851307560f14011820108263d747c7806f0e1a1c2c38c8787015e00dc88f80bb1c0639648e480d306a2042a057c00100561f8c025882309aa0eac1e280230402104c7c780a518fe32342728847111a275a035c00100960eac20983c51eba10947c787e3014a008c0828d7d0f6e43bc0638561157602bc63f810109ca01ac7688a24815f0004015804b07560414037870d0e321f8c7ae87b7078a008c6be85611576031c9ac80a51f1e43bc8cd8413006e447c05d94191cb2392c03580d300ae3b44057941f03d90416000804b0756104c1e28f8f0fc602940118105135e26c44da89b709ca116c2b98c7f1c960df4730410580060004015804b0756104c1e28f5d1f1e1f8c0528023080248349c182ad05560aa416f8ee7020a08b403582f9049226c44da89a3134e26943258275268904164d7802b09c60574272831e820717fc4da40d38002000c200822d224d0316015934f0372383a040c9af010226aa05fc02b15c1025e0158b988047001c04b93a3029e459c1e280bf0046034c062810302423d747c78104826f26b44db845b135d04160158425020a08bc5488a970ae62a52090c0030002040c06280bf012e459c1e280072746053c02683171f1e10940608105157619bc2d980f90abe16a4345410582023c1402b8e5101aa392a081c02b004602fc04b9167078a4e8c0a781fb104642d428984d5009a0c5c0818553020a047c2d59126823f0acc0ab4105805600040fd8553080212142fa85f10836090c23d815706c5040e000802b08023b6c0af862b0b521bf4242849f03ea496c27b40c5800200ac04b9167078a4e8c2008203020607ec85a8513009a031427c81c903690316015800303f6013432283170a2642d408281b5038a071c06285f5083a16a43f741058386060423d91470da2449a081c097274602fc8b383c5000e008c08184f91576006c1d68425029e0412069c023017e025c8b383c5000e4e8c0a781d701a6040c00d84f9075a2aec21281059f1e040401b80ff1fbe425c72c41038056080c9b6924881ff00ac72b820f1bf5034e05f809722ce0f1400393a3029e034c7c7805701ee03fc7258e511eba109406a40ff8056000c02b804f03ae2aec1f584f9009a22f418b40f780561eec63b40d3800200ac0eb8023017e025c8b383c5000e4e8c0a784011e0a191c0268317285a10947c780c101ee03fc7ca884301a6040663f8c8518ee139444c40ff80060c343638335066103de015800303ae191ca168317009a1bf497286fb061a1b5c21b80010006196406084a50c6d034e55d84f9230a000c00080f9200e16ca05dcfdf1c95026601580988047001c011812080db00ac628811f1b51008e00180010056100407b830d0d32168c122832f22f63a3c10186bb08aa02fc04b9167078a001c9d1814f009a0c5c8ef8425083607d40df81cd0cce0a840c0929901f2013c04e809b004604dca26810503ae11ec364810f03da01b463e8dbd0176314a036c001065e1194271806d00e20b2c63940bf8002025c8b383c5000e4e8c90680bf01ee1acc36f89f50fbe048427c935e817f0004015814f012e459c1e293a30a924834335800708023e3c0258f5d087e0b8c3db9383054e0aac15482df01fe12140fa80b1244e120c06980af0202049c081823527920c146d48dbd017e31341138a8d096e29620afc1c908f50486000802b05dd023e0478a03140e15a44ff408f811e04820abc02b054e07fc93e414f829e025e025809682a7380c84b8dfa829f3d7481a83c527460e8c0a6c0010006100436a82cd013a027c26b82f107ca03b4a2e41479cbe322c4178e64826700ac86780b282630004015809f03a2) (ReplayFast.packedGroup 6 0x128c08e81ab27f604fc121860d03c900ae0098037000a008c015805d80ba14d483d80ae80cb13ac0a6405da12e0912015d39f0946004c01b800500ba019401580c5204206ec9de8d770e1a007438c926b05dd01769de80390c4e19b404a81be8057008c29a84a3006e01fc01c82d10486046c0149316802700dc374802301d600ac04480750096017425181bd0026056c1e291c3041608bc4d4843700c607da009c1bd0946004c9de827f038d03ae044805d01ba02be01b911f03aa0944041408980ba008c01c806f0e1a1c64044853501d5022621d8f0d000a008c08f8089015d03ae21d84a301d60b440cc8d0681d7090c11f91628177001402584a3004600e408e90970356054c09d800b078a08ec8e181fb0146109432e932f1d52035415d81c880eb001402e815c80cb008c29a8039011202ea02ec037000a008c02e80751e1a10ec032806f0e1a1c640d391c9010200ac0574081800a4e8472b8dc1277a03ac732407580ba10ec0408f9324d646e40878074817710ec28f85310fae40c410f408180ba10ec0028081023e01947868023015f104c02d408180ba10ec9d0804b00fe008c29a8081015e3c4c68380750222046c6a189251a7901d643a8074815f008c29a804b000a00e46be81f905d60abc15382d705a205e40d84081804614d429b805d08764e840258005007206740d184f903424bac8d48329026a466c556826523ae21d454b8a8b14b22a4c2b6816b03c1019602e843b2742012c011808900ca0b343d881a32351019602e802300724e8404081a909e60194025800509ce08b40a685ac8113008c01c93a1010206a427980650876001441b90ab21261132040c4730b2d019621d8f0d004600e400b841309510176011803900ba14d40328229078a08ec117804b273e08e421b824d089e20b412440658046017429a803700fe001427f80651aee081c057911f034e17e471280bb1da2014c72c40658046017429a803700ca3e041e7870d0e32447c0408da1171e2e4413f93bd1b39020601b80651f021c3438c911f079e012c02e85f9021e4d6487b80231746376413f8dde80cb0e646e8405d80ba00dc037870d0e32447c6ee405d81ba3d12002c05d0046149c49f83cb09fe02040028037223e1c5c38e87931e72425c27291e91cee01945ca8d9b1b820a0411786291b4e110c6d192c307663462032c02309fe001402e8e77127e009c0328089050218a46d24089804613fc002805d010239dc84b893f0c523662032c00500ba083c2088080805700ac044402980560192001c003005100460018010860300ac1f542ff800621e2000c001000600ac24442fb890a000217cc00309990bde0158fa480b30164000410982120002179c42100010bc600184ca84c70004015826280c7000c031800084af095c000422d800608b213bc001005609da149c00305250a0e0018282829700ac0a540e580060392177c02b0c0d0bae001881485d31bc400042e38006229a16ac02b0fd90b4600185c0859f22cc00042cd80061a42165c003103d0b2601586a4858f000c3e242c580560ba214ac29500010b0e34f8000858300ac93a42bf8916000215dc003071903e600180f884f309e4000401d80560072018c02b006102860508000856f00aca5642a5805650aa151c02b102d0a860158822853f00aca5d429b8056495a14bc02b1eb50a063de8000802f000c00b427f8006464213ec003069d09ee0018f8884eb000c19e427180564922132c02b1e7d096e843800084ab00ac3234253a8660002128c02b2835093e0159420849b000c84140e38006038a124c0030641091e0018b0e848b00ac95e4243805636a2120d17f000108fe0158c62847b4444000423ba6d2000211cd1f3000108d6015836084634c5400041ef83de0002117d19f000108ae96280008453388c00042278056433a0d7c003035d088e8468000844334fc000421f80060c7210ecf330001085e0018318842b4774000421380060c52106c02b15b1082600183128403000c18641ffa26200020fdc003078107e60158eac8147028c00041f580562c9a0f9c02b164907b60158bba83cf103400041e5805634ba0f1c02b1765076e0158bb483b300ac62b41d5805638120e6c02b1bf9072e0158db4839300ac70441c7805638020e2c02b1b5d070e0158d34838300ac59441bf80562efa0dec02b177906e60158e06836b00ac62841ad80562ee20d4c00305a906960158248833f00ac69b4197805634c20c8c02b1a1d063e0158c14831700ac1c2417b8056380a0bcc02b046105ce015822a82cb00ac11a415f805636aa0aec02b1b65056e0158df682b300ac6ff4157805637e20aac02b1b59054e0158dfa829f00ac5db4141805607fa090c02b03f1047e01581fa821700ac61441058056361a081c02b1b0500ce00180328203055400040f782b60002069c1590001026e04d8000813f027c00040cd8056314a060c02b187502760158c58811b00ac627407180563152035c40b0001017e203800080731004000400b80be0002002c0010102030402e80070046149c1e5856509fe18a403593690a8e109427281df007201bc038870d0e161c4439e87450f0e1e5c8f484631dba00140cb82090016321c2f78c7880d701740ef806b005600040118583079624fc15f852b0a36012c2a384371352)) (q (ReplayFast.packedGroup 6 0x1a64339885b10861bcc37e92a30bda0dfc054402f800e00c40158565005e1cec39e877d1df2052c0378255000e010c1148039094604640918075048500be2768007005e03342718031021e15940218229001600e4251805b0d863a8435e818f059604fc315817506da0164434834280b7001c12180a100e900be0038031021e233c35e8243005e01d2018c007006202340da802b011207642b2814b0f023ce402d80cd0f06136402184ed0102023c04e92cf1172027c3bc408f85aa0a1202dc0071eda016c3874081800e1b0c0a88080811b00ac00380310aca02240a587850e2a01bc0f5918f0f023ce40ec81f303ea13947648fb5110605c2044c0310056001c021803b007202240da90f121a60ef423680cd0826095c0c74089808608a425186b909da022423b82470bd612a2044c4ed0d7200c40158565000e00ec08582550a1a01bc38687110efa3ce41cf842523725034040c0cd1eda063a018c02b20ba072c0158e930062071203ac1130236063a036c0490bb101a697682b70209018e036811b04850176279853880b704ec160404b805609447d540438086001c015803b009606d4989808c8097012c259802b00863a4c0ad8f7d0e1a1c648d09155032e014c110404b8086012c015803b1d263f7c0e3404b808600ac0ad842d011d010e0aa802b00ae3c043be8719005600ec021804b234245548c691b3021e046c10184ff048639ec582819f0e020642025c77d000e128c0e0804b019a0bcc2f9802b00ae00ec00380690e223ce4385878709ce00e411684a303b2052c74d839b073a042c21284ff24d63e4c0878f1704c609dc04e82f9235605140ff404ba7e600aa021c02b000e00ec01780431fbe0332021c77d0e32001c0159155231a3ddc8d9811b0406109427f82431cf648a4138403188fe00ae002815e80470f2410a4001843a0f2411d81d100020f9411a810c803b00c40da8115031d004e003902b188100462799452800b001c0158011003a128c0098005004600e403881c1011a033402b820d09c617bc3c687b31536063c021809d2622042c29a81d90b3e17f42f182370166114c2a840438026007401580cd0022023402b800500e217bc3c687b31536063c3c8871509c6226421280a70382128c011803920c201bc0858579210a211c09e82928057004c00e8011000e02340028071008602740e084a3004600e4988810b09d614d4015404380460014008937b074a0192008c3c500224dec1e2822f008603c4802939e8087008c003801d0026010c0ec85350095010e1e2822f0476008c10e8005265e0bec20f81f70452007425184f100720bc40038013001603349d081b503ea01c414e844f01be0ab415089a913ce27a44c98255273e15e434e8149035e07749c189d8802300140088023078a08ec0028ea9043a13c42ae8d7d003a004c003822f098a27949d0803d89ca06d200ec043000a004c003803d269e01bc3858787003a4c32021c013000e010c620404b878a08bc14e823b0046012c12480f927c5010e1e2822f003a001401e934f023e26a475b939e803b001401e934f023e008c01c8043003a08a41e2822f088e09349a089a8803b010c0318005007a4d3c08f801d135206649a08188803b104c01183a1074a010c00e8005007a4d3c08f803900b619c4076804d21da093413f8017016e4f4c02e8e71228a1bf202ec0d9241a024a026c2b52729010e021804d007a001408f934f0826008c1d083a5106e016c076919d01b226ac906807c809b001401e934f023e008c275804b07523f9427a89a901c639c4109809b039d010e002803d00460f1411d84f1008500f600380230a6a004c624801d1ee21c2c3c387130e0607a40268013000a008c27f86030af61514129803d11f201740328c4480bb3dc4385878700ae3f440098c4a807b004c620401d800e0072015c22d00123f4a00ec005188e004e0028023007200dc009801d03d24d3c29b85230a6a00ac9d0803d03761c3438c8f45034e020201ec43b00962f8c5f28e5701fe0b443eb91c91c3e06a438f871d06ea046c2ce84d91e720e9c0bb402b8056008c0028013003a4d3c29a81e9006e01fc27f8beb1cbe2fb48e480270e361c747308ef91e7206ec72582e307ce39647688f6d1ab500ae0118005002600749a785350a4614dc0f4804b006e13fc08e911f212e20240d5871f04ce098409d84d91baa0f1411d8239273e08742128ea9265e0aec243807f028e0f5433f401d8096004c00280230072128c0158425074210dc21d805d001608a40fd8075007a09147f280d5049a007203ac02b0876001405d817a807b00ac21d80230a6a02bc38d8795074201741178443084a004c00284ff00ea0754418809926f600f40dc803104a21a4a03ac02b0876008c29a80af0e361e541d0805d045e110c21284e508bd0176015843b0046004c01b800500ba00ac21d843700460e8421284a30026001401c8153029e056c1808801011e13ac116402b802600dc002802309fe4e7c015815303b6078c0f583010a6a073403a815b015e0474272880903564fec38d834d1df203f4034407580564e7c01c802309fe012c009800502a60c042918535039a01d40ab814f09460b447c982c500ca043c349815880eb053c251803709c601d40ad82d1048604b409f813b1e5a079203ac4e3029e) (ReplayFast.packedGroup 6 0x5c7ec87850e2a3df46204017802e00740028c6b0036319c0188899084a0112016cc431fb21e1438a80bb188d006e00b801d000a31a4635801b084a00b463680890176430c388813f1e7230648f48c5b024e48a408f8a250826288a016c00518d631a40168c19011600cc01183f518e100b600d8425000a31ac634801d008a008c638802d07ea00f2022cc6b18d2319c47c90f70f1a30b479c922923d203ba01ec3c9043a08bc09d844313ed00ce002808b027e0f244fb8443045d00b604f800518d6006c2128c69003a03ec058802d0e721e1c47c800118cd00b6058809f000a31c401c91e918b6049c9148761026230b4176836503be0a5c066810501ea081200dc00518d631a400b801d00722264633800b1fce03f43d387ab18323be43a080b1017647a40b88c6d18b604ec1e48023024e028c098823a802f13942718c7c8013000c1188003001213ac0844011939a2704133899e8013000c0808ee91e61000e00480030232001409c860f036a307462f8c6906ea0e3c01d873d1df202ec0dd8c7f18e60f244c1810d149d000e00480030272183c03584dd09ca06d462f837500220d640c582db05a6043416f811a802339cc52782ff1e8e1be437d8f8b0d66454c3b34003801204e4307800312fe002409c860f00060434522801101ea034c507816b09d62922008c1390c1e0b9417082d7149a287c51e808909d63b745248375007900260018473000a139c179808f0012004406392a5002e17ac0148179137d005e2518b2b02560dd44ed401185e6139c001806b21260804016801b0b8e004405480168037000c273801a805b0bd47398f30803701ac014817901ca005e4df8ad515a603a407a845d05ca2b5a008c473002d00267c982f30006002400890ef017a032c0058033047213ec076401185e64a94001809509ce27744bf816d13b500267c9843509ce4c14239808f05e607fc04e86b9209a3fcc371802d0136433427d802902f2084c4df4003821611cc273808f0006002415682b505720af413c80f1042e089a001c10b08e6139c04782f3017e000c0089093119e034400d82e702f20c1461e401b964217aa008c47309ce1b7c04e40038216139c00180bf00361ae4008402d850e128c5958b1916822d1408985ff05f9006e27386fc802300a40bc81d28013000c085847309ce0bcc00280bf05ce006c004802d2126233ca258ee70016033c21e8209002200a40bc8ef3060a01746e08fbb139500b6085800309ce02fc01684a70d7200a40bc89c9138205b44bd402d89ce46e4014817910190026273802d008a424c35c8ef3014e3cd42c282bf0011011675e8ee6805b03849c190928037000c08584e7017e12cc00d802902f201144e084cf13a646fc04f880f13761bec4e6870705b2097c3ea89bc80370a9c085847309ce005e047800d8be60bca001c10b08e6139c04782f3017e04cc06280e901ea135415382ab05ae0b94006919d0c62000c04d87790be616b2001c4e701d23b9c7c980c321260bcc239806b00060a0c00b92830259005e00b85c70365003623984e7011e0bcc0ff809b000613ec0c185f305e6139c239800309f6006c016808f025a0bdc07c800d0a5a0b1a074c0d301d207fa099c10b09ce11cc3cf80f509aa0aac16b84e708e6002c001828b00220bcc27d801b030604b417b80230019004623984e7011e0bcc00285eb1de6424c84880110b8e1afa096c2f309f60a2c23984e7011e01ac26d80090b5a09d434380c7212502fe0858005025604cc09680bf05b6062c14d835f1e6104b6274847328960b4c371812c82670b7c373812d85363cc2095c683165902fe08582a31ce20254179800509d20a7c2f980bf011201f44d58565019e10f402e8c3f005205e417b9391152102fe08582a31ce2025417984e9053e02fc02482f709e60034053852d079203147d385d0817f13a405f8165101a129c4e789bd291a274204ac2f3000a13a423990711f264c1421a843d0dc61bb49dd8f31012a02741ae83c9076a062c02e82db05a61efc55d80bf02ca4b6ca008a34823700744c4897912fa19040ef808902c60a42085cc43003a0014307810b187d04663078139003a0014272810b18b60dd4275898514a204361518e708217064c879846d182d041615582a9034903fe24792c681fb137c2ab40f983ce09ea079c17f001d02e633680b881e301ac1c940ed89ce0e52006c005001903ae19d800e812b00e404a40dfa5da22ba06ac559001d033615a8132818b01ac11640bb9ee2003a05bc0891d5500462e180108167127c09540af800e5122054cb9b0945029e01c8f16813b01ac268409980d6135a047c06b1e4902361148be6811307a4007405f8016017c1e14081800a08a45e640418076001c01c80411fb21e1438a81bb1ee230bc6bb807587920ef200ec0070086003c038801d036900c660c8115265900be0078007005600bc7498070805f010c00ec3c901e6010c015803b0a85003e0178031003a046c121800f00b71094292400f805e00c400e811b048600ac0078111021e010c114803909463b947bb82030f0a1c5403781d709da1b0c29281910c260b2a017c031003a04740e2401d806200ac00380430452002c01d8039094600bc00e8063036a3d0c02984e5085a3f641de80cd0f361e04209846708861e5c3d483c308c6))) (q (q (ReplayFast.packedGroup 6 0x4bac06d877f009e46cc27f8018806b0f240838839045d00862a6804920660a640088039051e008401a827d1a0e4bac968804f036d00d6008843d093600d2010c01100720b2c258401f802211cc273808f0761000e0068029000a000c01f80211d7a0114042871d1e721c6c77c80bb003e35347b681511c79007e042871b1df200dc006904b009a01bc9a7801e808b003401480071462104c51984e302a23112010c03f000600340148007000a01140108a31082628cc271804702a231aa023c00700ce010c02c88b702a230ca010c007008a010c00180050072319c02f8299004200cc0234045807e000c0068029000a00dc042871b0e3a3be479c81bb008a351c7b681511c59011602d8ee4807f000c0068029007e011402e8111231a1c6c77c8043007640ac0dd804d1a2501760228043007e00ec001800700ba017c7ef8f7d0e1a1df403388b7073630cc212926a80cf00340a88c8680bf004c617405d807e001c02280031882016601d86811ef90136401918c808b001c022800f1d7a070c0888070808b00fc0068029000e00140268ebd0089013601c800b0066000c14c80478d7a0d12022c00d0a7a4d3c08f8a9101be044461a403f800a347c0038005022230fa001c003007e0034014805909da0134023810d031603dc022405982da059c27689c90ffa29b2026c00d005213b4023810d05465014022404795b605a453587fd138100fe0068029000625ec518810d0ffa104c5178a0b02d628ca001c039001a00a40038011000a0abc01f8473119e000c7c986990402109407c8ee5266a00ac6e782191b9900fe0068029016a00fc276897b008b262c0b489c8807f02d415482ad007203940068029000a135413282d705ca0c2c1218dc11b7a011401f804703be099c566876b15bd011e54b8edd1511011604480d500a2296201fc02915ba28dc0b38a6e803f01a4015400d807e0014006804709da0904026801f079230fc01d8045185e3f7c9ba8c32808b011c002803f09da090402683c9187e010c0ef8044809b00fc0238005187e13b4006803f0d8a3e54008803b009a181423b80af09fe12a405d842526650136023803f04aa0116037870d0efa00ec276800d0d8a3e540088ea1084a17ac5fb839e807f0034362803f005613b40fe403f800a003423f8b9f0fb200140068b9f002200e401f81231add00fe01b8005001a1b0c68f8111010e1c6c77c929c801b1ae4008804d000e004401c86b909da00343798843015644fc1618172801b1ae40068007000a01642768f9500220b0c23b82fb008a169c01f4059859205cc32892d2808b3e5423b93830951003600886b9001a19ac2768045014d013e07184d4809b139c17984732126023c2f540458b16172c2f59240807f0aa416f9010801b00e4008829509da1ae47ca88430de6003405540359ea60bea00ac05300110046008801508e60a9c15a803f01ea090400384a3000a01141e4804d03fe026c1048b9d006a00240249375163a22dc5a04035806a128c96a902b0e1a06ec0248b8c808b188415982a70c6a0ad40a0867b04460f34104804517aa022404980c9026d0116251804500924d3a022c2b3054e050409b89b500de0ed4048870d25aa2cf2008c015007e09041538621008a19ec2c59153000e0a9c15a80f509460ac4144909b26ce05840278029024a016409a818b0021016615882a700b2062c0c340598d7a48d2027d31b20261ae40b983e526e5011600a803f000e0a9c15a80f5094618bc1588289050e0a3401c804506da062c35e812f10b6058409a827322e648d40518203024a08dc22a84ff009e077c0c6875904d1013e00a8007000a2c7423f8b88808b00fc15382b501ea0ac431a86fd201a1bec51682a7002a0ad407a82b105120a1c0028039094e02cc84d8273042e0584051403f89da00560028a2b002a00fc15382b501ea278a01fc015054e0ad407a8007007e043c0028a2b0826013c4f74015854e0ad407a8007000a28ac251862105660a1c14680d900920484022801500b20f2433d934f00f901661208015800a001c02282a705660ad407a828d14560a1c06c8015056218d401c8413045e08ec9c991350982028c17d85e90349011615382b501ea0a34515828701b20124022842d165a425c5e5404f809e1fac2728bce809f139459a404589462cd48158b8e807f001451582a7056a0a1c07a80d6807b39d491c8ee48053001c01e803f000a0a941388029041e025c2518043001e057474983c904a208ec1178049053204d42a783b1107100fe01e8005054a00fc7498ddc807f0014152803d007e00a41388203026a2c143c287210e2a46848c781bb009e02340368d28807b31240608005054a00a41388203008a00f4621404596462c8402282f3076213cc27d8258808b04d414c80491072311401d8b050ef61e1c47c8c41045e017c1e48545188e180c28480890f9100f60148271000a0a9401d8203007a2c143c08e9d0532012421680451072311423392b109be124462085b5045e017c1e48545016e311a022c005054a00a4029915f182500f600282a50052043c09a812718861b4c609403385fe0162010c03b004200540278f7b2292075c27f80db00ce109410d870c805b2384016807915f500b612e825f153d005e62180170036310c01c80750059006e0028c3e802f) (ReplayFast.packedGroup 6 0x2c00c80291dca10948c6871b0efe46cc27f8ef900de075c14c9197017648a4016803523ae087401c80230792092c11380f48073000c6ed4035800600a4114800d007a397a019c013003e00b40078001009e000c01d8029231a1c6c77c929a803f000c00f802d8006004c01d8001000e0db47498fd9254e005c3c280150e2a2c6c0dd80bb18360034610400f8006004c0078e9300820072007c003002600ec000800f008600ac8158d97014a4ef43868d9d0e32014c8d08d148057000c00fc0071885003e00180071886000c114836d0026000400380110072003c0068023079200d411d822f04820a7426e801f205636746d093bf1a2a049c05c8131019a00b426a85da803f000c003800100260db400783c904821374114800d045e0a7411d80350046004401c81c7020606e49df8701032e075409386bb017204c406686f5229e176a007c003003e003c0bd401f80064d3c037870d0e32093c8c64013800600140098dc680330a6435d8347024e007a009c01922421c6c77c80bb002600146e5401f807200ca009d1210e363be405d871d1d3a3ce438f87b50eb6065409d9097010200dc272802b00020044002803906da007c0098d91094238c410780511c5a13ac0298d47249a045c34c869d01fe1be433c86c90daa1b6412d8e33046e17fc01f802680a304743ff813f084a48a46a3401f832a04ec84b808100020db4006821d00460f2401a823b045e155422191210e3a3ce484b808109ca00440028235044e113c30f9023003e372489087170f264b0c68f40018006001c002800900aa00ac1ba8e17212e44840ca8e150e3604ec77c80bb1c32008c1e4822f097e36f414e800100a10156001800700123a4c02d8003000e002402a84b3044203ac2758e9300863bcc0bd40558006001c0048e93070e01cc02e800f0086090c031805902f607b40d681c706de0dcc8aa87eb20b6084401184e30e2e1c6c21484310a0e07c40dc846f1df2050c3d6918f00aa1bfa02ec003000e0024749805b86ea40ac6c58003030a01641ba8dba80b3000c003800f003a090c0318e9306de0dcc8aa81ed035a1c6c77c918f00de01543b29454809f1aec1b68225068e48448dd400d879208ec2aa822f006a004422386ab001900ce0198340808b000c63480d5190100fe0be859f1f7e178413583f10721003600884eb08964cc2004c00900190086001800f005e05ea006c003000e005a001c0030086003c75e815c8007000c09a8003021e00fc00680d5009e3af40109155041e017c38e8f39008a0dd46de81291eda3502022c03f0006043c01091550e3a3ce4006820f00be013c75e80d51e823782010c003021e00fc00680d5009e3af4003800918c232141ba81291e820164610400d809e3af4003803f0006043c00680451b820dd402d80091916008405d873f1e81016e006804f1d7a00fc001810f01d6379a027c003026a013c003803f0076000c087800d00b606ec7ef870d0e3245540048c8680b7013c0068dd6809f0114003800d009e21ac02d805f007e000c08791550e3a3ce4094805d1ba5017e01f8003021e455438e8f390fd6109400384ed0076003417984732126167434c8f1900f605dc0b7845d027602640bc86df0dc62b7a02ecf6d1e820dd469e405b808a013c001810f007e001c004812918ea306c7b680598e761cf43988ef927624222027c003021e00fc003803b03763f7c386871922aa0024622403f800604d401f802b0006043c002800d008e001c0048c5b18d60dd47a080f30e7231b43c38ebd11f2319a023c0051b9900fe001810f000a003403f8037007e011458980850e363be40dd80bb1c623af47214045826a000a01fc003026a00ac7a2871d1e721c6c77c820f006e000c0878005008e01141ba81bb1e8240ac0bb816f1c5a364426e813b0ef238cc03785ff03ae00dc03f82f308e6167401f404d841e0b72023c003025200ac7a2871d1e721c6c77c871f0eb6083c087800501763af470c8d4d06ea2134167816f1c7a17fc09d858e808b06ec70a403f80923ca438f84d9001a16ec78f84ff0d32512c17b40358a9e08ea010c00d190e0354642401f9aa23dbc7204019800e006a001c0030d860282001c007001a000c09281790532012400c803f0076007c0238021006a054460d8fdf183d007e003862505d2007c7ef8b3a8043001c00c803f00760e1c0068003024a01240bc8299008e008401a8151009a0114311877b0f0a039c38a8f7d18e90136003800d00ce3f7c63c4047807e001c00c800d008e03546244047800e006462340458076012414c839b073a109427f8d0725d6013c553403f800e006c00cc00d000e000c0bc81250052001401f802b003202147a291ee803300340148007000604940bc803f006e1c6c77c80190376020200cc007001a000c0928179053200dc38d8ef9008a011c8b980ad0e2e39f4014803f000a013406e81d70112006428e84f31a9a0bcc08890891c79013601c80110099011e003800d000604940248047033201640cd804e80b3001c0068003024a01240bc8299002200e40db8181009b13b41654047800e0034001812503423d441094045801a00a40038003024a05e401f804920660a640088005007209f468392eb01b6038c02780bb01ea006415792d11b9500fe02482991dca4634212871b1a0e)) (q (ReplayFast.packedGroup 5 0x3674980008013003400380030086000400c84e5001e002403084eb26f61b5400b803500a200c402b846d00ba01b439e86991df208cc37991cb06f60dfc2c2916f006e07bc008400d801a004e0038013001d003600384eb001a006e11e80130006002c000801700a200d4018803300ee11b41c483f100ba167c3cc40178006000401d8fd9254e1e144af8c1a801b110c0028443007600042729284800b000c00580010026005401a803300d60e2491f83f10b3e0d5a001c0010032000c00580050e761c647a2873d1df21df4006800700023f6405d802c801b002c002873b0e323d140064005800a000400c800d800e08a400640058026001c000805d022a0012009c01900010016005800f002a308406a80508003001c000800b0b5e004c002802080270094000800b009a00e2000c007003e00ec0058001008601541e4822f009613fc03380830e363be403781d70b3645144f3805b0b621bb44f44001802600f400585af0052008c003801300c60034000804e801b0f2411d8555045e003c00680088003002c2cf85ff079208ec2aa822f1e8a009ca1c871f09fe1a643ad803f008e075c11b824b043a017c1b5835d00021be2009c00b075e010c009800726f2014a009c007002e0ebc005804300ae4c947a2400b8016004c003802b005e006c7ec87850e2a01bc05d81d70012010405784c8800b0014022400180023dca026c0010099007600283cc8007000c00e403180060014018404b8006012a036c0011da5004600880f080d700141f74069800a2192033c00304a1018e001822a80bf0044902405d80023ed202dc00113bd0166002853c80ab000c0da4053800600146344051800a3062027c0031bbd011e000826c807f0004137403d8006374201bc005185900d60028c6680670014638402d800a31b2010c00318fd005e0018c428027000c002800b002e00640098dc6803f000c0028dc68027000c01b801f0042004c38680bb1bb5004e00187190efa46341ce82030026182a00fc01f0006374400180251ae6000c1e4822f08863bcc26e84a10a52182c794871b1df21e54770806e804b000c0e2401f800640ac0e240198002202200bd097001600140018dc7000600dc0dd870d0efa1c649de918d22aa0e741018221002713fc8dd400d8022112c012800c801700a400580471dca10b40018ddc8017001c005800f8006005a005c003000a001c6378c81002a4a9c611400180060db40008013001e00b400f8033001608a400c8029231a3b9438d871d084a3be43bf8f39245202ec03791b303ae13fc553810f006a05ec0cb800d1eda071a01ac001003e004c1b6800f0066) (q (ReplayFast.packedGroup 1 0x4c000800d002a005a000c01309d6001c00180090002012403280050886006a000c0070006002400e80430002002c2d78059269e047c552801900d1) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29546 : (runProg 6 (evenMask 217) (s29546,get4 s29546 0) p29546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h16 h21 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u12 := (R u44 (R u16 (R u4 Z583 4) 16) 44)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s29546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u68 68),(R Z5044 u12 12),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6888 u21 21) u85 85),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2866,Z7673,Z2866,Z2866⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4280,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5272 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),Z7024,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z648,Z4548,Z648,Z648⟩,⟨Z1503,(R (R Z5775 u36 36) u120 120),Z1503,Z1503⟩,⟨Z2542,Z7161,Z2542,Z2542⟩,Z3322⟩,⟨⟨(R u65 Z866 65),(R Z4910 u12 12),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u128 Z1647 128),Z6278,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2676,Z7503,Z2676,Z2676⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4092 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1137,Z5077,Z1137,Z1137⟩,⟨(R u121 Z2106 121),Z6928,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),Z7703,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u72 Z335 72),Z4344,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1368 27),Z5366,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2367,Z7065,Z2367,Z2367⟩,Z3178⟩,⟨⟨Z691,Z4592,Z691,Z691⟩,⟨Z1527,(R (R Z6050 u21 21) u85 85),Z1527,Z1527⟩,⟨Z2574,(R (R Z7323 u21 21) u85 85),Z2574,Z2574⟩,Z3380⟩,⟨⟨Z916,(R Z4938 u12 12),Z916,Z916⟩,⟨Z1752,(R (R Z6416 u21 21) u85 85),Z1752,Z1752⟩,⟨(R u37 Z2714 37),Z7555,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4152 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1183,(R Z5117 u36 36),Z1183,Z1183⟩,⟨(R Z2164 u108 108),(R (R Z6962 u21 21) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2950 57),Z7761,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z495 74),Z4420,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1392 91),(R Z5408 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2409,(R (R Z7101 u21 21) u85 85),Z2409,Z2409⟩,Z3202⟩,⟨⟨(R u16 Z729 16),Z4652,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1548,Z6090,Z1548,Z1548⟩,⟨Z2592,Z7349,Z2592,Z2592⟩,Z3475⟩,⟨⟨(R u27 Z954 27),(R Z4955 u12 12),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1815,Z6484,Z1815,Z1815⟩,⟨(R Z2779 u38 38),(R (R Z7585 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4228,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1212,(R Z5198 u36 36),Z1212,Z1212⟩,⟨(R u44 (R (R Z2248 u12 12) u36 36) 44),Z6988,(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u44 (R (R Z2248 u12 12) u36 36) 44)⟩,⟨(R u121 Z2982 121),Z7838,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4484,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1428 91),Z5462,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u16 Z2439 16),Z7125,(R u16 Z2439 16),(R u16 Z2439 16)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z773 u80 80),Z4692,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1590 91),Z6135,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2645,Z7388,Z2645,Z2645⟩,Z3564⟩,⟨⟨Z1002,(R Z5005 u12 12),Z1002,Z1002⟩,⟨(R u101 Z1898 101),Z6580,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2828,(R (R Z7623 u21 21) u85 85),Z2828,Z2828⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1108,Z5057,Z1108,Z1108⟩,⟨(R u101 Z1998 101),Z6892,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7678,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u72 Z284 72),Z4292,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5314,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2341,Z7029,Z2341,Z2341⟩,(R u121 Z3137 121)⟩,⟨⟨Z668,(R Z4564 u36 36),Z668,Z668⟩,⟨Z1507,(R (R Z5783 u36 36) u120 120),Z1507,Z1507⟩,⟨Z2553,Z7168,Z2553,Z2553⟩,Z3341⟩,⟨⟨Z894,(R Z4918 u12 12),Z894,Z894⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6362,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2683,Z7512,Z2683,Z2683⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4102 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1141,(R Z5084 u120 120),Z1141,Z1141⟩,⟨(R u44 Z2119 44),Z6947,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2938 121),Z7721,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R Z4356 u120 120),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u91 Z1379 91),(R (R Z5378 u36 36) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2376 u102 102),Z7084,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u74 Z704 74),(R Z4608 u120 120),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1533,Z6056,Z1533,Z1533⟩,⟨Z2580,(R (R Z7329 u21 21) u85 85),Z2580,Z2580⟩,Z3386⟩,⟨⟨Z924,(R (R Z4942 u12 12) u36 36),Z924,Z924⟩,⟨(R Z1760 u102 102),(R (R Z6432 u21 21) u85 85),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u101 Z2738 101),(R (R Z7567 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3746⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4166,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1196 u85 85),Z5131,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2209,(R (R Z6968 u21 21) u85 85),Z2209,Z2209⟩,⟨(R u57 Z2954 57),Z7782,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4440,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1396 27),Z5424,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,(R (R Z7105 u21 21) u85 85),Z2418,Z2418⟩,Z3211⟩,⟨⟨(R u16 Z734 16),Z4664,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1554 27),Z6114,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2616,Z7356,Z2616,Z2616⟩,Z3495⟩,⟨⟨(R u91 Z971 91),(R Z4959 u12 12),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1850 104),Z6518,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2797,(R (R Z7592 u21 21) u85 85),Z2797,Z2797⟩,Z3799⟩⟩,⟨⟨⟨(R (R (R (R u4 Z163 4) u8 8) u12 12) u36 36),Z4236,(R (R (R (R u4 Z163 4) u8 8) u12 12) u36 36),(R (R (R (R u4 Z163 4) u8 8) u12 12) u36 36)⟩,⟨(R Z1222 u8 8),Z5208,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2281 37),Z6995,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7849,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4500 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1469 u21 21),Z5535,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u128 Z2464 128),Z7132,(R u128 Z2464 128),(R u128 Z2464 128)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u16 Z781 16),Z4708,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1597 91),Z6149,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,Z7393,Z2649,Z2649⟩,Z3575⟩,⟨⟨(R u4 Z1008 4),(R (R Z5019 u12 12) u36 36),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u101 Z1903 101),Z6654,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2845,(R (R Z7630 u21 21) u85 85),Z2845,Z2845⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3935 u36 36),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1112,Z5062,Z1112,Z1112⟩,⟨(R u104 (R u72 Z2046 72) 104),Z6918,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R u57 Z2916 57),Z7683,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z300,Z4308,Z300,Z300⟩,⟨Z1329,Z5321,Z1329,Z1329⟩,⟨(R Z2350 u38 38),Z7054,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u16 Z673 16),(R Z4572 u36 36),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1511,Z5854,Z1511,Z1511⟩,⟨Z2560,Z7310,Z2560,Z2560⟩,Z3355⟩,⟨⟨Z904,(R Z4926 u12 12),Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6380,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2693,Z7522,Z2693,Z2693⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4116 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1145 u85 85),(R Z5092 u36 36),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2131 44),Z6953,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2942 121),Z7738,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4372,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1383 91),Z5387,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2381 u102 102),Z7090,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3194⟩,⟨⟨(R u74 Z714 74),Z4624,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1539,Z6066,Z1539,Z1539⟩,⟨Z2584,Z7337,Z2584,Z2584⟩,Z3443⟩,⟨⟨Z930,(R Z4946 u12 12),Z930,Z930⟩,⟨(R Z1787 u36 36),Z6456,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2764,(R (R Z7573 u21 21) u85 85),Z2764,Z2764⟩,Z3753⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4180,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1200 u85 85),Z5141,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2220 u108 108),Z6976,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2974 121),Z7787,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4452,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1403 27),Z5443,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2429,Z7113,Z2429,Z2429⟩,(R u128 Z3239 128)⟩,⟨⟨Z763,Z4676,Z763,Z763⟩,⟨(R u27 Z1565 27),(R (R Z6119 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2626,Z7360,Z2626,Z2626⟩,Z3512⟩,⟨⟨(R u91 Z980 91),(R Z4964 u12 12),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1882 37),Z6550,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2804 u102 102),(R (R Z7599 u21 21) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3816⟩⟩,⟨⟨⟨(R (R (R (R u4 Z167 4) u8 8) u12 12) u36 36),Z4250,(R (R (R (R u4 Z167 4) u8 8) u12 12) u36 36),(R (R (R (R u4 Z167 4) u8 8) u12 12) u36 36)⟩,⟨(R u72 Z1230 72),Z5224,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u37 Z2291 37),Z6999,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z557 91),(R Z4516 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1494 u85 85),Z5596,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2516 121),Z7139,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u128 Z3309 128)⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z4724,(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u16 Z1614 16),Z6154,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2656,(R (R Z7492 u21 21) u85 85),Z2656,Z2656⟩,Z3614⟩,⟨⟨Z1022,(R Z5026 u12 12),Z1022,Z1022⟩,⟨(R u37 Z1970 37),Z6664,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2853 u120 120),Z7648,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4080 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1132,(R Z5069 u120 120),Z1132,Z1132⟩,⟨(R u121 Z2093 121),Z6922,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2930 121),Z7693,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4320,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u74 Z1350 74),(R Z5330 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2355 u38 38),Z7058,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3158⟩,⟨⟨Z681,(R Z4578 u36 36),Z681,Z681⟩,⟨Z1515,Z6038,Z1515,Z1515⟩,⟨Z2568,Z7317,Z2568,Z2568⟩,Z3373⟩,⟨⟨Z909,(R Z4930 u12 12),Z909,Z909⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6404 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2698 u120 120),Z7534,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3670⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4140,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1155,Z5104,Z1155,Z1155⟩,⟨Z2160,Z6957,Z2160,Z2160⟩,⟨Z2946,Z7756,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z486 74),Z4400,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1388 91),Z5400,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,(R (R Z7095 u21 21) u85 85),Z2392,Z2392⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z721 u80 80),Z4640,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1544,Z6082,Z1544,Z1544⟩,⟨Z2588,Z7341,Z2588,Z2588⟩,Z3469⟩,⟨⟨Z934,(R Z4951 u12 12),Z934,Z934⟩,⟨Z1811,Z6469,Z1811,Z1811⟩,⟨(R Z2774 u38 38),(R (R Z7578 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4206,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1205,Z5193,Z1205,Z1205⟩,⟨(R u44 Z2226 44),Z6980,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2978 121),Z7833,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4468,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1424 91),Z5452,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,Z7119,Z2433,Z2433⟩,(R u128 Z3247 128)⟩,⟨⟨Z768,Z4684,Z768,Z768⟩,⟨(R u91 Z1580 91),Z6129,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2639,Z7383,Z2639,Z2639⟩,Z3547⟩,⟨⟨(R u4 Z992 4),(R Z4988 u12 12),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u101 Z1894 101),Z6558,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2813,(R (R Z7618 u21 21) u85 85),Z2813,Z2813⟩,Z3827⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4264,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u72 Z1239 72),(R Z5258 u36 36),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u101 Z2311 101),Z7006,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 Z3096 128)⟩,⟨⟨Z621,Z4530,Z621,Z621⟩,⟨(R Z1499 u85 85),(R Z5670 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2529 121),Z7143,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u1 Z833 1),(R Z4905 u12 12),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1628 u64 64),Z6162,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2665,(R (R Z7498 u21 21) u85 85),Z2665,Z2665⟩,Z3620⟩,⟨⟨(R Z1036 u68 68),(R (R Z5038 u12 12) u120 120),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1974 37),Z6678,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2857 u120 120),Z7655,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R (R Z5047 u12 12) u120 120),Z1095,Z1095⟩,⟨(R u101 Z1995 101),Z6889,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2872,Z7674,Z2872,Z2872⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4284,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5273 u36 36) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),Z7025,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z654,Z4552,Z654,Z654⟩,⟨Z1504,(R Z5776 u36 36),Z1504,Z1504⟩,⟨Z2547,Z7163,Z2547,Z2547⟩,Z3326⟩,⟨⟨(R Z878 u85 85),(R (R Z4911 u12 12) u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u128 Z1650 128),(R (R Z6350 u21 21) u85 85),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2677,Z7506,Z2677,Z2677⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4096 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1138,(R Z5078 u36 36),Z1138,Z1138⟩,⟨Z2112,Z6929,Z2112,Z2112⟩,⟨(R u121 Z2935 121),Z7718,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z352,Z4346,Z352,Z352⟩,⟨(R u27 Z1371 27),(R Z5375 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2368,Z7066,Z2368,Z2368⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z696 u10 10),Z4596,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1528,(R (R Z6052 u21 21) u85 85),Z1528,Z1528⟩,⟨Z2577,(R (R Z7326 u21 21) u85 85),Z2577,Z2577⟩,Z3382⟩,⟨⟨Z918,(R Z4939 u12 12),Z918,Z918⟩,⟨Z1753,(R (R Z6428 u21 21) u85 85),Z1753,Z1753⟩,⟨(R u101 Z2729 101),Z7558,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3742⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4156,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1193,(R Z5123 u120 120),Z1193,Z1193⟩,⟨Z2170,(R (R Z6965 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u57 Z2951 57),Z7763,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z496 74),Z4424,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1393 91),Z5409,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2414,(R (R Z7102 u21 21) u85 85),Z2414,Z2414⟩,Z3203⟩,⟨⟨(R u16 Z731 16),Z4656,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1549,Z6092,Z1549,Z1549⟩,⟨Z2593,Z7350,Z2593,Z2593⟩,Z3483⟩,⟨⟨(R u91 Z964 91),(R (R Z4956 u12 12) u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1817,Z6494,Z1817,Z1817⟩,⟨Z2784,(R (R Z7586 u21 21) u85 85),Z2784,Z2784⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4230,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1214,Z5201,Z1214,Z1214⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),Z6989,(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7840,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4488,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1429 91),(R (R Z5469 u36 36) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z7126,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z774 u80 80),(R Z4696 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1591 91),Z6136,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2646,Z7389,Z2646,Z2646⟩,Z3566⟩,⟨⟨(R u4 Z1003 4),(R (R Z5012 u12 12) u36 36),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u101 Z1899 101),Z6586,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2829,(R (R Z7624 u21 21) u85 85),Z2829,Z2829⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1109,Z5058,Z1109,Z1109⟩,⟨(R u101 Z1999 101),Z6896,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2884 u40 40) u64 64),Z7679,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z4296,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5316,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2342,Z7031,Z2342,Z2342⟩,(R u121 Z3138 121)⟩,⟨⟨Z669,(R Z4566 u36 36),Z669,Z669⟩,⟨Z1508,(R Z5819 u120 120),Z1508,Z1508⟩,⟨Z2554,Z7170,Z2554,Z2554⟩,Z3351⟩,⟨⟨Z896,(R Z4922 u12 12),Z896,Z896⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6364,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2687,Z7516,Z2687,Z2687⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4104 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1142 u85 85),Z5089,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2122,Z6948,Z2122,Z2122⟩,⟨(R u121 Z2939 121),Z7724,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z4360,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R u91 Z1380 91),(R Z5379 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2377 u102 102),Z7085,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u128 Z3188 128)⟩,⟨⟨Z705,Z4612,Z705,Z705⟩,⟨Z1535,Z6058,Z1535,Z1535⟩,⟨Z2581,(R (R Z7330 u21 21) u85 85),Z2581,Z2581⟩,Z3388⟩,⟨⟨Z925,(R Z4943 u12 12),Z925,Z925⟩,⟨(R Z1761 u102 102),(R (R Z6434 u21 21) u85 85),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u101 Z2740 101),(R (R Z7568 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3749⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4168,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1197 u85 85),(R Z5134 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2214,(R (R Z6969 u21 21) u85 85),Z2214,Z2214⟩,⟨(R u57 Z2955 57),Z7783,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z500 74),Z4444,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1398 27),Z5431,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2420,Z7108,Z2420,Z2420⟩,(R Z3232 u64 64)⟩,⟨⟨Z739,Z4668,Z739,Z739⟩,⟨(R u27 Z1558 27),Z6116,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2618,Z7357,Z2618,Z2618⟩,Z3496⟩,⟨⟨(R u91 Z973 91),(R Z4960 u12 12),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1856 104),Z6534,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7593 u21 21) u85 85),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3810⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),(R Z4240 u120 120),(R (R (R u4 Z164 4) u8 8) u36 36),(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨(R Z1224 u8 8),Z5211,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z2284 37),Z6996,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z550 91),Z4504,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1470,(R (R Z5547 u36 36) u120 120),Z1470,Z1470⟩,⟨(R u128 (R u104 Z2469 104) 128),Z7133,(R u128 (R u104 Z2469 104) 128),(R u128 (R u104 Z2469 104) 128)⟩,(R u128 Z3302 128)⟩,⟨⟨(R u16 Z787 16),(R Z4712 u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1598 91),Z6150,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2651,(R (R Z7489 u21 21) u85 85),Z2651,Z2651⟩,Z3589⟩,⟨⟨(R u4 Z1009 4),(R (R Z5020 u12 12) u36 36),(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6658,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2847,Z7640,Z2847,Z2847⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4064 u12 12),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,(R Z5063 u36 36),Z1113,Z1113⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R Z6919 u21 21) u85 85),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R u57 Z2923 57),Z7685,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z321 u8 8),Z4312,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1330 u10 10),Z5322,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2351 u38 38),(R (R Z7055 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u16 Z674 16),(R (R Z4574 u36 36) u120 120),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1512,(R Z5857 u120 120),Z1512,Z1512⟩,⟨Z2562,Z7311,Z2562,Z2562⟩,Z3357⟩,⟨⟨Z905,(R (R Z4927 u12 12) u36 36),Z905,Z905⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6382,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2694 u120 120),Z7526,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4122,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1146 u85 85),Z5095,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2148,Z6954,Z2148,Z2148⟩,⟨(R u121 Z2943 121),Z7739,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4380,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1384 91),Z5390,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z7091,Z2382,Z2382⟩,(R u128 Z3195 128)⟩,⟨⟨(R u74 Z715 74),Z4628,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1540,Z6068,Z1540,Z1540⟩,⟨Z2585,Z7338,Z2585,Z2585⟩,Z3446⟩,⟨⟨Z931,(R Z4947 u12 12),Z931,Z931⟩,⟨(R Z1788 u36 36),Z6457,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2766,(R (R Z7574 u21 21) u85 85),Z2766,Z2766⟩,Z3754⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4184,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1201,(R Z5144 u120 120),Z1201,Z1201⟩,⟨(R Z2221 u108 108),Z6977,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2975 121),Z7788,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4456 u120 120),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1421 91),Z5445,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2430,Z7114,Z2430,Z2430⟩,(R u128 Z3240 128)⟩,⟨⟨Z764,(R Z4678 u120 120),Z764,Z764⟩,⟨(R u27 Z1566 27),(R (R Z6120 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2627,Z7365,Z2627,Z2627⟩,Z3515⟩,⟨⟨(R u91 Z982 91),(R Z4965 u12 12),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1883 37),Z6552,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7600 u21 21) u85 85),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3817⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4252,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1232,(R Z5225 u36 36),Z1232,Z1232⟩,⟨(R u101 Z2304 101),Z7003,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3052⟩,⟨⟨(R u91 Z558 91),Z4520,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1495 u85 85),Z5606,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2519 121),Z7140,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4728,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u16 Z1618 16),Z6155,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2658,(R (R Z7495 u21 21) u85 85),Z2658,Z2658⟩,Z3615⟩,⟨⟨Z1026,(R Z5029 u12 12),Z1026,Z1026⟩,⟨(R u37 Z1971 37),Z6666,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2854 u120 120),Z7649,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4082 u12 12) u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1133,Z5070,Z1133,Z1133⟩,⟨(R u121 Z2096 121),Z6923,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2931 121),Z7695,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u72 Z331 72),Z4324,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1351,Z5333,Z1351,Z1351⟩,⟨Z2356,Z7062,Z2356,Z2356⟩,Z3166⟩,⟨⟨(R u16 Z685 16),(R Z4580 u36 36),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1517,Z6040,Z1517,Z1517⟩,⟨Z2570,(R (R Z7320 u21 21) u85 85),Z2570,Z2570⟩,Z3375⟩,⟨⟨Z910,(R Z4934 u12 12),Z910,Z910⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6406 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2699 u120 120),Z7536,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4144,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1157,(R Z5111 u120 120),Z1157,Z1157⟩,⟨(R u74 Z2161 74),(R (R Z6959 u21 21) u85 85),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2947 57),Z7757,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4404,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1389 91),Z5403,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,(R (R Z7096 u21 21) u85 85),Z2401,Z2401⟩,(R u128 Z3199 128)⟩,⟨⟨Z724,Z4644,Z724,Z724⟩,⟨Z1545,Z6084,Z1545,Z1545⟩,⟨Z2589,Z7343,Z2589,Z2589⟩,Z3470⟩,⟨⟨Z935,(R Z4952 u12 12),Z935,Z935⟩,⟨Z1812,Z6471,Z1812,Z1812⟩,⟨(R Z2776 u38 38),(R (R Z7582 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4216 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1206,Z5194,Z1206,Z1206⟩,⟨(R u44 Z2229 44),Z6982,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2979 121),Z7834,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4472,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1425 91),Z5457,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,Z7122,Z2434,Z2434⟩,Z3257⟩,⟨⟨Z770,Z4686,Z770,Z770⟩,⟨(R u91 Z1584 91),Z6130,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2641,Z7384,Z2641,Z2641⟩,Z3550⟩,⟨⟨(R u4 Z995 4),(R Z4991 u12 12),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u101 Z1895 101),Z6560,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2815,(R (R Z7619 u21 21) u85 85),Z2815,Z2815⟩,Z3828⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4268,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u72 Z1241 72),(R Z5264 u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u101 Z2313 101),Z7007,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3102 u108 108)⟩,⟨⟨Z640,Z4536,Z640,Z640⟩,⟨Z1500,(R (R Z5713 u36 36) u120 120),Z1500,Z1500⟩,⟨(R u121 Z2532 121),Z7158,(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u128 (R Z3315 u120 120) 128)⟩,⟨⟨(R u1 Z840 1),(R Z4906 u12 12),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u128 Z1636 128),Z6164,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R Z2670 u36 36),(R (R Z7499 u21 21) u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3632⟩,⟨⟨(R Z1038 u68 68),(R Z5039 u12 12),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6682,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2858,Z7656,Z2858,Z2858⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1106,(R Z5048 u12 12),Z1106,Z1106⟩,⟨(R u101 Z1996 101),Z6890,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7675,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4288,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5292,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2325,Z7027,Z2325,Z2325⟩,(R u121 Z3132 121)⟩,⟨⟨Z665,(R Z4556 u36 36),Z665,Z665⟩,⟨Z1505,(R (R Z5779 u36 36) u120 120),Z1505,Z1505⟩,⟨Z2548,Z7164,Z2548,Z2548⟩,Z3331⟩,⟨⟨Z883,(R Z4914 u12 12),Z883,Z883⟩,⟨(R Z1653 u80 80),(R (R Z6352 u21 21) u85 85),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2681,Z7507,Z2681,Z2681⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4098 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,Z5081,Z1139,Z1139⟩,⟨Z2117,Z6930,Z2117,Z2117⟩,⟨(R u121 Z2936 121),Z7719,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4348,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u27 Z1377 27),(R Z5376 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2371,(R (R Z7082 u21 21) u85 85),Z2371,Z2371⟩,(R Z3180 u64 64)⟩,⟨⟨(R u74 Z702 74),Z4598,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1529,Z6053,Z1529,Z1529⟩,⟨Z2578,(R (R Z7327 u21 21) u85 85),Z2578,Z2578⟩,Z3384⟩,⟨⟨Z920,(R Z4940 u12 12),Z920,Z920⟩,⟨Z1754,(R (R Z6429 u21 21) u85 85),Z1754,Z1754⟩,⟨(R u101 Z2732 101),Z7559,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4160,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1194,Z5127,Z1194,Z1194⟩,⟨(R u44 Z2175 44),(R (R Z6966 u21 21) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2952 57),Z7764,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z497 74),Z4428,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1394,(R Z5412 u120 120),Z1394,Z1394⟩,⟨Z2415,(R (R Z7103 u21 21) u85 85),Z2415,Z2415⟩,Z3204⟩,⟨⟨(R u16 Z732 16),(R Z4659 u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1551,Z6094,Z1551,Z1551⟩,⟨Z2594,Z7351,Z2594,Z2594⟩,Z3489⟩,⟨⟨(R u91 Z967 91),(R Z4957 u12 12),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1845 104),Z6496,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2786,(R (R Z7588 u21 21) u85 85),Z2786,Z2786⟩,Z3787⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4232,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1216,Z5202,Z1216,Z1216⟩,⟨Z2276,Z6990,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7843,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4490,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),(R Z5490 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z7128,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,(R u128 Z3296 128)⟩,⟨⟨(R Z775 u80 80),Z4700,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1592 91),Z6146,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2647,Z7390,Z2647,Z2647⟩,Z3572⟩,⟨⟨(R u4 Z1005 4),(R (R Z5014 u12 12) u36 36),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u101 Z1901 101),Z6588,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2830,(R (R Z7625 u21 21) u85 85),Z2830,Z2830⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1110,Z5059,Z1110,Z1110⟩,⟨(R u101 Z2000 101),Z6897,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2885 u40 40) u64 64),Z7680,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4300 u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5319,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2345,Z7032,Z2345,Z2345⟩,(R u121 Z3142 121)⟩,⟨⟨Z670,(R Z4568 u36 36),Z670,Z670⟩,⟨Z1509,(R Z5839 u120 120),Z1509,Z1509⟩,⟨Z2557,(R (R Z7307 u21 21) u85 85),Z2557,Z2557⟩,Z3352⟩,⟨⟨Z898,(R Z4924 u12 12),Z898,Z898⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6366,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2688,Z7519,Z2688,Z2688⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4108 u12 12) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1143 u85 85),Z5090,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2128 44),Z6949,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2940 121),Z7736,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z406,Z4364,Z406,Z406⟩,⟨(R u91 Z1381 91),Z5382,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2379 u102 102),Z7086,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3192⟩,⟨⟨Z706,Z4616,Z706,Z706⟩,⟨Z1537,Z6062,Z1537,Z1537⟩,⟨Z2582,Z7333,Z2582,Z2582⟩,Z3390⟩,⟨⟨Z927,(R Z4944 u12 12),Z927,Z927⟩,⟨(R Z1763 u102 102),(R (R Z6440 u21 21) u85 85),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2748 u85 85),(R (R Z7569 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4172,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1198 u85 85),Z5135,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2217 u108 108),Z6971,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2956 57),Z7784,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4446,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1399 27),Z5432,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2421,Z7109,Z2421,Z2421⟩,(R Z3233 u64 64)⟩,⟨⟨Z750,Z4672,Z750,Z750⟩,⟨(R u27 Z1559 27),(R (R Z6117 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2621,Z7358,Z2621,Z2621⟩,Z3508⟩,⟨⟨(R u91 Z977 91),(R (R Z4962 u12 12) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6536,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7594 u21 21) u85 85),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3811⟩⟩,⟨⟨⟨(R (R (R u4 Z165 4) u12 12) u36 36),Z4242,(R (R (R u4 Z165 4) u12 12) u36 36),(R (R (R u4 Z165 4) u12 12) u36 36)⟩,⟨(R Z1225 u8 8),Z5215,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z2285 37),Z6997,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z554 91),Z4508,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1476,Z5587,Z1476,Z1476⟩,⟨(R u128 (R u104 Z2475 104) 128),Z7134,(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩,(R u128 Z3303 128)⟩,⟨⟨(R u16 Z793 16),(R Z4716 u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1606,Z6151,Z1606,Z1606⟩,⟨Z2652,(R (R Z7490 u21 21) u85 85),Z2652,Z2652⟩,Z3591⟩,⟨⟨Z1011,(R Z5021 u12 12),Z1011,Z1011⟩,⟨Z1958,Z6660,Z1958,Z1958⟩,⟨Z2850,Z7643,Z2850,Z2850⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4068 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z5066,Z1114,Z1114⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z6920,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R u57 Z2925 57),Z7688,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z322 u8 8),Z4316,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1331 u10 10),(R Z5323 u120 120),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2353 u38 38),Z7056,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u16 Z675 16),(R (R Z4575 u36 36) u120 120),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1513,(R Z5863 u120 120),Z1513,Z1513⟩,⟨Z2563,Z7314,Z2563,Z2563⟩,Z3359⟩,⟨⟨Z906,(R Z4928 u12 12),Z906,Z906⟩,⟨Z1712,Z6390,Z1712,Z1712⟩,⟨(R Z2695 u120 120),Z7528,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z4128,Z35,Z35⟩,⟨Z1147,Z5096,Z1147,Z1147⟩,⟨(R u74 Z2150 74),Z6955,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2944 121),Z7754,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4384 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),Z5394,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,Z7092,Z2388,Z2388⟩,(R u128 Z3196 128)⟩,⟨⟨(R u74 Z716 74),Z4632,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1541,Z6078,Z1541,Z1541⟩,⟨Z2586,Z7339,Z2586,Z2586⟩,Z3454⟩,⟨⟨Z932,(R (R Z4948 u12 12) u120 120),Z932,Z932⟩,⟨Z1799,Z6459,Z1799,Z1799⟩,⟨Z2768,(R (R Z7575 u21 21) u85 85),Z2768,Z2768⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4188,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1202,(R Z5155 u36 36),Z1202,Z1202⟩,⟨Z2222,Z6978,Z2222,Z2222⟩,⟨(R u121 Z2976 121),Z7789,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4460,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1422 91),Z5447,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2431,Z7115,Z2431,Z2431⟩,(R u128 Z3245 128)⟩,⟨⟨Z765,(R Z4680 u120 120),Z765,Z765⟩,⟨(R u27 Z1571 27),Z6123,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2630,Z7367,Z2630,Z2630⟩,Z3545⟩,⟨⟨Z985,(R (R Z4969 u12 12) u36 36),Z985,Z985⟩,⟨(R u37 Z1885 37),Z6554,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,(R (R Z7601 u21 21) u85 85),Z2806,Z2806⟩,Z3823⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4256,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u72 Z1233 72),Z5228,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z2307 101),Z7004,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4524,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1496,(R Z5615 u36 36),Z1496,Z1496⟩,⟨(R u121 Z2523 121),Z7141,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u128 (R Z3312 u120 120) 128)⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z4732,(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u16 Z1620 16),Z6156,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2660,(R (R Z7496 u21 21) u85 85),Z2660,Z2660⟩,Z3616⟩,⟨⟨Z1028,(R Z5033 u12 12),Z1028,Z1028⟩,⟨(R u37 Z1972 37),Z6668,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2855 u120 120),Z7650,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4084 u12 12) u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,Z5074,Z1134,Z1134⟩,⟨(R u121 Z2100 121),Z6926,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2932 121),Z7699,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u72 Z332 72),Z4328,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1355,Z5341,Z1355,Z1355⟩,⟨Z2358,Z7063,Z2358,Z2358⟩,Z3175⟩,⟨⟨(R u16 Z686 16),(R Z4584 u36 36),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1518,Z6046,Z1518,Z1518⟩,⟨Z2571,(R (R Z7321 u21 21) u85 85),Z2571,Z2571⟩,Z3376⟩,⟨⟨Z913,(R Z4935 u12 12),Z913,Z913⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6410 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,Z7552,Z2700,Z2700⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4148,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1158,Z5115,Z1158,Z1158⟩,⟨(R u74 Z2162 74),(R (R Z6960 u21 21) u85 85),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2948 57),Z7759,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4408 u120 120),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1390 91),(R Z5404 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2403,(R (R Z7097 u21 21) u85 85),Z2403,Z2403⟩,(R u128 Z3200 128)⟩,⟨⟨(R u16 Z726 16),Z4648,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1546,Z6086,Z1546,Z1546⟩,⟨Z2590,Z7344,Z2590,Z2590⟩,Z3471⟩,⟨⟨(R u27 Z941 27),(R Z4953 u12 12),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1813,Z6472,Z1813,Z1813⟩,⟨(R Z2777 u38 38),(R (R Z7583 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4224,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1208,Z5195,Z1208,Z1208⟩,⟨(R u44 Z2235 44),Z6983,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2980 121),Z7835,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4476 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1426 91),(R Z5460 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,Z7123,Z2435,Z2435⟩,Z3263⟩,⟨⟨(R Z771 u80 80),Z4688,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1585 91),Z6131,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2642,Z7385,Z2642,Z2642⟩,Z3551⟩,⟨⟨(R u4 Z999 4),(R Z4995 u12 12),(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u101 Z1896 101),Z6562,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2824,(R (R Z7620 u21 21) u85 85),Z2824,Z2824⟩,Z3829⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4272,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u72 Z1244 72),(R Z5270 u36 36),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u101 Z2316 101),Z7022,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3105⟩,⟨⟨Z643,(R Z4540 u120 120),Z643,Z643⟩,⟨Z1501,(R Z5734 u120 120),Z1501,Z1501⟩,⟨Z2537,Z7159,Z2537,Z2537⟩,(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨(R Z852 u21 21),(R Z4908 u12 12),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u128 Z1641 128),Z6254,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R Z2673 u36 36),Z7501,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3633⟩,⟨⟨(R Z1039 u68 68),(R Z5042 u12 12),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6696,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2860,Z7657,Z2860,Z2860⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1107,(R (R Z5051 u12 12) u120 120),Z1107,Z1107⟩,⟨(R u101 Z1997 101),Z6891,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2881 u64 64),Z7676,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z272 u38 38),Z4290,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5294 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2329,Z7028,Z2329,Z2329⟩,(R u121 Z3136 121)⟩,⟨⟨Z666,(R Z4560 u36 36),Z666,Z666⟩,⟨Z1506,(R Z5780 u36 36),Z1506,Z1506⟩,⟨Z2551,Z7167,Z2551,Z2551⟩,Z3339⟩,⟨⟨Z887,(R (R Z4917 u12 12) u120 120),Z887,Z887⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6358,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2682,Z7509,Z2682,Z2682⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4100 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,Z5082,Z1140,Z1140⟩,⟨(R u44 Z2118 44),(R (R Z6946 u21 21) u85 85),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2937 121),Z7720,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4352,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u91 Z1378 91),(R Z5377 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2374,Z7083,Z2374,Z2374⟩,(R u128 Z3186 128)⟩,⟨⟨(R u74 Z703 74),Z4600,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1531,Z6055,Z1531,Z1531⟩,⟨Z2579,(R (R Z7328 u21 21) u85 85),Z2579,Z2579⟩,Z3385⟩,⟨⟨Z922,(R Z4941 u12 12),Z922,Z922⟩,⟨(R Z1759 u102 102),(R (R Z6431 u21 21) u85 85),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u101 Z2734 101),Z7564,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4164,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1195 u85 85),(R Z5128 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2207,(R (R Z6967 u21 21) u85 85),Z2207,Z2207⟩,⟨(R u57 Z2953 57),Z7766,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4432 u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1395 27),Z5420,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2417,(R (R Z7104 u21 21) u85 85),Z2417,Z2417⟩,Z3209⟩,⟨⟨(R u16 Z733 16),(R Z4660 u120 120),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1552,Z6096,Z1552,Z1552⟩,⟨Z2600,Z7353,Z2600,Z2600⟩,Z3491⟩,⟨⟨(R u91 Z970 91),(R Z4958 u12 12),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1847,Z6510,Z1847,Z1847⟩,⟨Z2788,(R (R Z7591 u21 21) u85 85),Z2788,Z2788⟩,Z3789⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u8 8) u12 12),Z4234,(R (R (R u4 Z162 4) u8 8) u12 12),(R (R (R u4 Z162 4) u8 8) u12 12)⟩,⟨Z1219,(R Z5204 u120 120),Z1219,Z1219⟩,⟨(R u37 Z2278 37),Z6992,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7846,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4496,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1447,(R Z5532 u36 36),Z1447,Z1447⟩,⟨(R u104 Z2463 104),Z7131,(R u104 Z2463 104),(R u104 Z2463 104)⟩,(R u128 Z3297 128)⟩,⟨⟨(R u16 Z780 16),Z4704,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1596 91),Z6148,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2648,Z7392,Z2648,Z2648⟩,Z3574⟩,⟨⟨(R u4 Z1006 4),(R (R (R Z5017 u12 12) u36 36) u120 120),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u101 Z1902 101),Z6592,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2843,(R (R Z7627 u21 21) u85 85),Z2843,Z2843⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1111,Z5061,Z1111,Z1111⟩,⟨(R u104 (R u72 Z2044 72) 104),Z6898,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u57 Z2915 57),Z7682,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4304,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1307,Z5320,Z1307,Z1307⟩,⟨Z2348,Z7034,Z2348,Z2348⟩,(R u121 Z3143 121)⟩,⟨⟨Z671,(R Z4570 u36 36),Z671,Z671⟩,⟨Z1510,(R Z5853 u120 120),Z1510,Z1510⟩,⟨Z2559,Z7308,Z2559,Z2559⟩,Z3353⟩,⟨⟨Z901,(R Z4925 u12 12),Z901,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6378,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2689,Z7520,Z2689,Z2689⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4112 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1144 u85 85),Z5091,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2129 44),Z6950,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2941 121),Z7737,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4368,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1382 91),Z5383,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2380 u102 102),Z7089,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3193⟩,⟨⟨Z707,Z4620,Z707,Z707⟩,⟨Z1538,Z6064,Z1538,Z1538⟩,⟨Z2583,Z7334,Z2583,Z2583⟩,Z3441⟩,⟨⟨Z929,(R Z4945 u12 12),Z929,Z929⟩,⟨Z1765,Z6454,Z1765,Z1765⟩,⟨Z2753,(R (R Z7572 u21 21) u85 85),Z2753,Z2753⟩,Z3752⟩⟩,⟨⟨⟨Z88,(R Z4176 u120 120),Z88,Z88⟩,⟨Z1199,(R Z5138 u36 36),Z1199,Z1199⟩,⟨(R Z2219 u108 108),Z6973,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2973 121),Z7785,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z503 74),Z4448,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u27 Z1401 27),Z5441,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,Z7112,Z2427,Z2427⟩,(R Z3234 u64 64)⟩,⟨⟨Z761,Z4674,Z761,Z761⟩,⟨(R u27 Z1560 27),(R (R Z6118 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2623,Z7359,Z2623,Z2623⟩,Z3510⟩,⟨⟨(R u91 Z979 91),(R Z4963 u12 12),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),Z6546,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7595 u21 21) u85 85),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3813⟩⟩,⟨⟨⟨(R (R (R (R u4 Z166 4) u8 8) u12 12) u36 36),Z4248,(R (R (R (R u4 Z166 4) u8 8) u12 12) u36 36),(R (R (R (R u4 Z166 4) u8 8) u12 12) u36 36)⟩,⟨(R Z1227 u8 8),(R Z5218 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2290 37),Z6998,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z555 91),Z4512,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1483,(R Z5588 u36 36),Z1483,Z1483⟩,⟨(R u57 Z2490 57),Z7135,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R Z4720 u120 120),(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u16 Z1609 16),Z6153,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2654,(R (R Z7491 u21 21) u85 85),Z2654,Z2654⟩,Z3613⟩,⟨⟨Z1019,(R Z5022 u12 12),Z1019,Z1019⟩,⟨(R u37 Z1969 37),Z6662,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2852,Z7647,Z2852,Z2852⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4072 u12 12),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,Z5067,Z1115,Z1115⟩,⟨(R u57 Z2067 57),Z6921,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2929 57),Z7691,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z323 u8 8),Z4318,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u74 Z1347 74),Z5324,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2354 u38 38),Z7057,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3155⟩,⟨⟨Z680,(R (R Z4576 u36 36) u120 120),Z680,Z680⟩,⟨Z1514,Z6030,Z1514,Z1514⟩,⟨Z2565,Z7315,Z2565,Z2565⟩,Z3372⟩,⟨⟨Z907,(R Z4929 u12 12),Z907,Z907⟩,⟨Z1732,(R (R Z6402 u21 21) u85 85),Z1732,Z1732⟩,⟨(R Z2696 u120 120),Z7533,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3665⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4136,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1148,(R Z5098 u120 120),Z1148,Z1148⟩,⟨(R u74 Z2152 74),Z6956,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2945 121),Z7755,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4398,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1387 91),(R Z5399 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,Z7093,Z2389,Z2389⟩,(R u128 Z3197 128)⟩,⟨⟨Z717,(R Z4636 u120 120),Z717,Z717⟩,⟨Z1543,Z6080,Z1543,Z1543⟩,⟨Z2587,Z7340,Z2587,Z2587⟩,Z3463⟩,⟨⟨Z933,(R Z4949 u12 12),Z933,Z933⟩,⟨Z1801,Z6460,Z1801,Z1801⟩,⟨Z2771,(R (R Z7576 u21 21) u85 85),Z2771,Z2771⟩,Z3757⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4192,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1203,(R Z5174 u120 120),Z1203,Z1203⟩,⟨(R u44 Z2224 44),Z6979,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2977 121),Z7791,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4464,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1423 91),Z5451,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,Z7116,Z2432,Z2432⟩,(R u128 Z3246 128)⟩,⟨⟨Z766,Z4682,Z766,Z766⟩,⟨(R u27 Z1572 27),Z6128,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2632,Z7368,Z2632,Z2632⟩,Z3546⟩,⟨⟨Z989,(R Z4972 u12 12),Z989,Z989⟩,⟨(R (R u37 Z1888 37) u38 38),Z6556,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2811,(R (R Z7602 u21 21) u85 85),Z2811,Z2811⟩,Z3824⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4260,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u72 Z1235 72),(R Z5231 u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u101 Z2310 101),Z7005,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 Z3089 128)⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨(R Z1498 u85 85),Z5661,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2525 121),Z7142,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u128 Z3313 128)⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z4904 u12 12),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u16 Z1623 16),Z6158,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2662,(R (R Z7497 u21 21) u85 85),Z2662,Z2662⟩,Z3619⟩,⟨⟨Z1033,(R Z5037 u12 12),Z1033,Z1033⟩,⟨(R u37 Z1973 37),Z6674,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2856 u120 120),Z7654,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4088 u12 12),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1136,Z5076,Z1136,Z1136⟩,⟨(R u121 Z2102 121),Z6927,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),Z7701,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4332 u36 36),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1364 27),(R Z5363 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2361,Z7064,Z2361,Z2361⟩,Z3176⟩,⟨⟨(R u16 Z687 16),(R Z4588 u36 36),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1519,Z6048,Z1519,Z1519⟩,⟨Z2573,(R (R Z7322 u21 21) u85 85),Z2573,Z2573⟩,Z3378⟩,⟨⟨Z914,(R Z4937 u12 12),Z914,Z914⟩,⟨(R Z1737 u38 38),(R (R Z6412 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2703 37),Z7554,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4150 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z5116,Z1167,Z1167⟩,⟨(R u74 Z2163 74),(R (R Z6961 u21 21) u85 85),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2949 57),Z7760,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4412,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1391 91),Z5405,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2404,(R (R Z7098 u21 21) u85 85),Z2404,Z2404⟩,Z3201⟩,⟨⟨(R u16 Z728 16),Z4650,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1547,Z6088,Z1547,Z1547⟩,⟨Z2591,Z7347,Z2591,Z2591⟩,Z3472⟩,⟨⟨(R u27 Z945 27),(R Z4954 u12 12),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1814,Z6476,Z1814,Z1814⟩,⟨(R Z2778 u38 38),(R (R Z7584 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4226,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1210,Z5197,Z1210,Z1210⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),Z6986,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,⟨(R u121 Z2981 121),Z7837,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z512,Z4480,Z512,Z512⟩,⟨(R u91 Z1427 91),Z5461,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2436 44),Z7124,(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u128 Z3291 128)⟩,⟨⟨(R Z772 u80 80),Z4690,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1586 91),Z6133,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2644,Z7386,Z2644,Z2644⟩,Z3563⟩,⟨⟨(R u4 Z1001 4),(R (R Z5002 u12 12) u36 36),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u101 Z1897 101),Z6564,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2827,(R (R Z7621 u21 21) u85 85),Z2827,Z2827⟩,Z3830⟩⟩,⟨⟨⟨Z247,(R Z4276 u36 36),Z247,Z247⟩,⟨(R Z1249 u120 120),(R Z5271 u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2317 101),Z7023,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z644,Z4544,Z644,Z644⟩,⟨Z1502,(R (R Z5764 u36 36) u120 120),Z1502,Z1502⟩,⟨Z2541,Z7160,Z2541,Z2541⟩,Z3317⟩,⟨⟨(R u65 Z859 65),(R Z4909 u12 12),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u128 Z1645 128),Z6274,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2675,Z7502,Z2675,Z2675⟩,Z3635⟩,⟨⟨(R Z1040 u68 68),(R (R Z5043 u12 12) u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6885,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2863,Z7658,Z2863,Z2863⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29546 ok29546)
