import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s33110 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (node (lf 16040452263) (lf 7822176175558769311768) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 16576307232) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823917) (lf 891816085010481184) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11879456905) (lf 1008892084880957468) (lf 11879456905) (lf 11879456905)) (node (lf 2023591) (lf 963864888726962204) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 990888681219186736) (lf 1810525) (lf 1810525)) (node (lf 1728691) (lf 1044931877553176624) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 1035935129162006586) (lf 1286173) (lf 1286173)) (node (lf 106115557138605) (lf 7822284270745919422504) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321745) (lf 135805658841168) (lf 6510321745) (lf 6510321745)) (node (lf 68727329366077) (lf 999907975236288582) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745435815) (lf 131951597060120) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 1080969475765305396) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 8781641045777941495816) (lf 131407143297191) (lf 131407143297191)) (lf 141304359002353))) (node (node (node (lf 873787397950718084) (lf 3359103) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318524493969) (lf 1080969473886257176) (lf 97318524493969) (lf 97318524493969)) (node (lf 16443482325) (lf 84665818152986) (lf 16443482325) (lf 16443482325)) (node (lf 69826438291503) (lf 990900775847247904) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147957893) (lf 107213927809064) (lf 12147957893) (lf 12147957893)) (node (lf 12416622745) (lf 9150422815860589019164) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 990895284127760444) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549861) (lf 9445795912016963928112) (lf 16980549861) (lf 16980549861))) (node (node (lf 120958896808090) (lf 117661167542358) (lf 120958896808090) (lf 120958896808090)) (node (lf 4362592315) (lf 1080987067146305576) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 6936669400828223897608) (lf 6913040483) (lf 6913040483)) (node (lf 141304224653501) (lf 999920069864292432) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7046766601) (lf 963857191340261406) (lf 7046766601) (lf 7046766601)) (node (lf 459410047710543878) (lf 8412724209487914467392) (lf 459410047710543878) (lf 459410047710543878)) (node (lf 128108608659625) (lf 999883785980084250) (lf 128108608659625) (lf 128108608659625)) (lf 141303956250817))) (node (node (node (lf 1630343) (lf 123154966773827) (lf 1630343) (lf 1630343)) (node (lf 8855301943827497287824) (lf 8486511163792654336024) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9076798001593970114710) (lf 103358119960608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144046262788374702) (lf 1153042459476590624) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10268893319) (lf 107214464712756) (lf 10268893319) (lf 10268893319)) (node (lf 12685107355) (lf 8265105201110486532124) (lf 12685107355) (lf 12685107355)) (node (lf 53332690001951) (lf 1044942877702815812) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658034793) (lf 999902477678149692) (lf 8658034793) (lf 8658034793))) (node (node (lf 35736342749213) (lf 1008923977362178134) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325179) (lf 1008911881190768704) (lf 17114325179) (lf 17114325179)) (node (lf 7852630117) (lf 7305703361494888349704) (lf 7852630117) (lf 7852630117)) (node (lf 115457138711704186634747998) (lf 8707863122861712195676) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11745468579) (lf 1008908580776837178) (lf 11745468579) (lf 11745468579)) (node (lf 1044945627757707400) (lf 131956697792612) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835670185) (lf 8707745992987516633114) (lf 136904835670185) (lf 136904835670185)) (lf 3506473))) (node (node (node (lf 92919001391241) (lf 109964250251288) (lf 92919001391241) (lf 92919001391241)) (node (lf 516153) (lf 8412426952121298173980) (lf 516153) (lf 516153)) (node (lf 8255152219) (lf 127550328561696) (lf 8255152219) (lf 8255152219)) (node (lf 1153054011731804336) (lf 882802289357127728) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 101165338640520) (lf 131954482987054) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570810909) (lf 8264898036627138740254) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144037465621479638) (lf 135804450734160) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16980599019) (lf 1044942872669454404) (lf 16980599019) (lf 16980599019))) (node (node (lf 15235080355) (lf 1117018065000661092) (lf 15235080355) (lf 15235080355)) (node (lf 106115557171377) (lf 1144037462198173792) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008067021611204) (lf 891787498379329544) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 9445881521099733975230)) (node (node (lf 129754989985965) (lf 1135030261064368224) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906480325) (lf 1080987070233313366) (lf 15906480325) (lf 15906480325)) (node (lf 1941739) (lf 8707854079378573721626) (lf 1941739) (lf 1941739)) (lf 3506491)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 16040452263) (lf 954857689203769368) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 74770213502984) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127590573) (lf 1044938474622779424) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570256915) (lf 131954482839580) (lf 5570256915) (lf 5570256915)) (node (lf 4362543157) (lf 1116987276057837596) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556701) (lf 999897535378866224) (lf 68725718556701) (lf 68725718556701)) (node (lf 8121131109) (lf 8191345257408394657840) (lf 8121131109) (lf 8121131109))) (node (node (lf 4093878299) (lf 1144021520219095098) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472877) (lf 1026930677478359080) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332555735073) (lf 140754065293392) (lf 53332555735073) (lf 53332555735073)) (node (lf 114852675792889672658288700) (lf 1153030364848586822) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15503515811) (lf 756690508969213980) (lf 15503515811) (lf 15503515811)) (node (lf 5637709890) (lf 1080969476167958586) (lf 5637709890) (lf 5637709890)) (node (lf 9076870068535266164902) (lf 8781650052977196253192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304358969569))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 132503030849681) (lf 7896161310237346398232) (lf 132503030849681) (lf 132503030849681)) (node (lf 6376054867) (lf 806241100657721370) (lf 6376054867) (lf 6376054867)) (node (lf 567514583058202670) (lf 1071965570347876384) (lf 567514583058202670) (lf 567514583058202670))) (node (node (lf 810733705035399300) (lf 878307491728326696) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16711688377) (lf 954873082634993692) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717709) (lf 1071960072789655603) (lf 139103053717709) (lf 139103053717709)) (node (lf 16443547829) (lf 8117450201319434911804) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165851) (lf 126457260564582) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228341807) (lf 1080990365681238056) (lf 4228341807) (lf 4228341807)) (node (lf 15369789603) (lf 8117261021547782684680) (lf 15369789603) (lf 15369789603)) (node (lf 139104664395965) (lf 1153042459476590672) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 97318121824393) (lf 1008898685172187176) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044231) (lf 9298167925027583557696) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915977) (lf 1153006175592382490) (lf 136904835915977) (lf 136904835915977)) (lf 9482770506747171700928))) (node (node (node (lf 21991843241990) (lf 16107307075) (lf 21991843241990) (lf 21991843241990)) (node (lf 417827) (lf 9371954879332323426328) (lf 417827) (lf 417827)) (node (lf 8120967255) (lf 108863664209952) (lf 8120967255) (lf 8120967255)) (node (lf 141303419363565) (lf 1153043558988234784) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546503) (lf 123158389948512) (lf 10671546503) (lf 10671546503)) (node (lf 16845856923) (lf 9150593952646429409308) (lf 16845856923) (lf 16845856923)) (node (lf 4649011904371877396558) (lf 108857020432435) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 141303956185273) (lf 1153024867290447932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53330676293663) (lf 1117010368419266646) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 123158725492832) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 8781442887394336833544) (lf 130307766132963) (lf 130307766132963)) (node (lf 115457138711701987074490430) (lf 8781695135152958406748) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15772115117) (lf 1008911879311720512) (lf 15772115117) (lf 15772115117)) (node (lf 745551) (lf 136355549610104) (lf 745551) (lf 745551)) (node (lf 9150634525732254580904) (lf 8191246166121964421146) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375413))) (node (node (node (lf 6198790635083801870468) (lf 1026927927625547800) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1515699) (lf 900812294920142876) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 140746078707744) (lf 6376087579) (lf 6376087579)) (node (lf 2056437) (lf 8707746005082144538672) (lf 2056437) (lf 2056437))) (node (node (lf 405340461017030674) (lf 109964250480692) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 558479892791328796) (lf 1080980469405351966) (lf 558479892791328796) (lf 558479892791328796)) (node (lf 1144036915530088606) (lf 135804584968272) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17114816731) (lf 8191345268403510935620) (lf 17114816731) (lf 17114816731))) (node (node (lf 3489988642) (lf 1117019164512288870) (lf 3489988642) (lf 3489988642)) (node (lf 869299194305118384) (lf 136355549380728) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808365639) (lf 8707754990291166740488) (lf 61029808365639) (lf 61029808365639)) (lf 70927023841401)) (node (node (lf 1360121175547961382) (lf 5829873772398985314328) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 6376005711) (lf 1117024663345496150) (lf 6376005711) (lf 6376005711)) (node (lf 1925347) (lf 8707908122574102265882) (lf 1925347) (lf 1925347)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 35187660800040) (lf 7822203197156533583896) (lf 35187660800040) (lf 35187660800040)) (node (lf 6241820741) (lf 891811141637423112) (lf 6241820741) (lf 6241820741)) (node (lf 9298240007368015970476) (lf 107757508788256) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1728659) (lf 878307491057238046) (lf 1728659) (lf 1728659)) (node (lf 4362543145) (lf 8264925057125391384604) (lf 4362543145) (lf 4362543145)) (node (lf 558497487125119004) (lf 1153019922709741616) (lf 558497487125119004) (lf 558497487125119004)) (node (lf 8389566549) (lf 9445723854422925869104) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241394717) (lf 1008913531800387648) (lf 6241394717) (lf 6241394717)) (node (lf 139100905971869) (lf 1144024267790204968) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838113) (lf 1112518865097424988) (lf 8657838113) (lf 8657838113)) (node (lf 141304224768189) (lf 8781641079862801956934) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8486285992611741450374) (lf 864776900026302492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 1135039059975962682) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498665) (lf 8781713103371979554824) (lf 57731273498665) (lf 57731273498665)) (lf 141304358772929))) (node (node (node (lf 4765048839) (lf 107213659177000) (lf 4765048839) (lf 4765048839)) (node (lf 106114751766673) (lf 9298113859841822457880) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 84670381948954) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203907735783) (lf 127550328799264) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087519223940) (lf 1008913530189774888) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 9150449853405299277976) (lf 1117002669220626460) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344076) (lf 107757508788275) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1040503) (lf 891816085681651772) (lf 1040503) (lf 1040503))) (node (node (lf 10551960982613844549654) (lf 139651400097918) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8523341871) (lf 864790096044884020) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 891787497707929608) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 1153043558988234832) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128105521225897) (lf 116559776448596) (lf 128105521225897) (lf 128105521225897)) (node (lf 1035945575395639430) (lf 1135039060378615872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388489) (lf 846761397710192666) (lf 132506789388489) (lf 132506789388489)) (lf 9482761497348356702400))) (node (node (node (lf 21991843241990) (lf 139651064135806) (lf 21991843241990) (lf 21991843241990)) (node (lf 1466531) (lf 1144046256949018648) (lf 1466531) (lf 1466531)) (node (lf 6510256153) (lf 7986610208) (lf 6510256153) (lf 6510256153)) (node (lf 141303419363505) (lf 1153051255569743904) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253401) (lf 136352529481848) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 9150611967044938924060) (lf 35738222026781) (lf 35738222026781)) (node (lf 4649011904371608895518) (lf 1112510067527876678) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 1121531563521933496) (lf 8117459212916736180292) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53330676293657) (lf 1035951072684589152) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862567457) (lf 1008922876307046484) (lf 70922862567457) (lf 70922862567457)) (node (lf 130307766132933) (lf 7305793433487435923464) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358985919) (lf 8781713150650979549278) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 128654538801314) (lf 16107765904) (lf 128654538801314) (lf 128654538801314)) (node (lf 1679555) (lf 1080981572540874836) (lf 1679555) (lf 1679555)) (node (lf 7449976939) (lf 990876586591518746) (lf 7449976939) (lf 7449976939)) (lf 3359031))) (node (node (node (lf 7379454317793767399558) (lf 1135014318682636312) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2023609) (lf 8486258964412544385052) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 882803945067020336) (lf 14832853203) (lf 14832853203)) (node (lf 2056439) (lf 8117459201921619902512) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 131954483036212) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187741) (lf 1135039058096914462) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329693) (lf 135805256138832) (lf 70925010329693) (lf 70925010329693)) (node (lf 2072701) (lf 9445723865418042146884) (lf 2072701) (lf 2072701))) (node (node (lf 6711312424) (lf 138554572824700) (lf 6711312424) (lf 6711312424)) (node (lf 1153027620231119024) (lf 1144052855360962684) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777123) (lf 999873890375827464) (lf 131407277777123) (lf 131407277777123)) (lf 70927023808577)) (node (node (lf 12819243183) (lf 8264843990133075312664) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 1144046261780856928) (lf 7449862223) (lf 7449862223)) (node (lf 8322392170) (lf 882802288551657504) (lf 8322392170) (lf 8322392170)) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 4295368744) (lf 9150368770466037219352) (lf 4295368744) (lf 4295368744)) (node (lf 14832804051) (lf 135798813491208) (lf 14832804051) (lf 14832804051)) (node (lf 69826438324327) (lf 1062957271447273504) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14295441555) (lf 1035935127282958366) (lf 14295441555) (lf 14295441555)) (node (lf 8120639529) (lf 7822257242551085383708) (lf 8120639529) (lf 8120639529)) (node (lf 121510733455517) (lf 103366106153020) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980582645) (lf 9445732861622180626480) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684861595) (lf 1116999922857476160) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401632412) (lf 9150539916047970631720) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101313244) (lf 1112518865902731368) (lf 15101313244) (lf 15101313244)) (node (lf 141304224719085) (lf 9445732873716808532038) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 57727649128487) (lf 1026906486611935260) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 1080980471687053376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65977744932904) (lf 882790193923620890) (lf 65977744932904) (lf 65977744932904)) (lf 141304224686305))) (node (node (node (lf 11208302727) (lf 107215269789760) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607913) (lf 9150548914451132366872) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108007568553951430) (lf 1112511164086730778) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203773485231) (lf 999920069864292384) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838675991) (lf 1116999921246863400) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751533025091634) (lf 1080980469271134236) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298154428528259072156) (lf 990899682174271556) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2089207) (lf 8707755018878469062716) (lf 2089207) (lf 2089207))) (node (node (lf 14966579351) (lf 1035944475614822484) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 864793394579767354) (lf 12953575583) (lf 12953575583)) (node (lf 6778806341) (lf 1044909887320227848) (lf 6778806341) (lf 6778806341)) (node (lf 2089087) (lf 1071986461069115472) (lf 2089087) (lf 2089087))) (node (node (lf 1044936280432255142) (lf 136350985748600) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128106595131529) (lf 1135023667752697940) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 7305793443383040573466) (lf 128108474212521) (lf 128108474212521)) (lf 3522835))) (node (node (node (lf 110511187370119) (lf 107213927677976) (lf 110511187370119) (lf 110511187370119)) (node (lf 12685090997) (lf 7084261378811794538524) (lf 12685090997) (lf 12685090997)) (node (lf 65977140822040) (lf 120954265763872) (lf 65977140822040) (lf 65977140822040)) (node (lf 141303419314353) (lf 846773492338098224) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825475609) (lf 109964250431534) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860061) (lf 1135039057962696732) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862815) (lf 1153057307581481030) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615723) (lf 8781541999571487998020) (lf 8389615723) (lf 8389615723))) (node (node (lf 432380750814478360) (lf 1135030264486920288) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 96718788228421268288241696) (lf 1026943871886327904) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1099008067021611234) (lf 8560172030501967134728) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 140204578824415) (lf 9445804950002544263272) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12685025453) (lf 131955757809750) (lf 12685025453) (lf 12685025453)) (node (lf 1925315) (lf 1080990368634028116) (lf 1925315) (lf 1925315)) (node (lf 8255299691) (lf 1071941381092147226) (lf 8255299691) (lf 8255299691)) (lf 3522871))) (node (node (node (lf 10604380294) (lf 878307490923020316) (lf 10604380294) (lf 10604380294)) (node (lf 1564839) (lf 837764099160358940) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 96762392371248) (lf 16846151899) (lf 16846151899)) (node (lf 2056403) (lf 8781541988576371720240) (lf 2056403) (lf 2056403))) (node (node (lf 837756402579759250) (lf 878307492936286266) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021045) (lf 6862999535715749363752) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338081) (lf 135805524607056) (lf 6510338081) (lf 6510338081)) (node (lf 70926889492573) (lf 9445732872617296904260) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3154436131) (lf 1144052856904466556) (lf 3154436131) (lf 3154436131)) (node (lf 581699) (lf 1144024268192858158) (lf 581699) (lf 581699)) (node (lf 131407277777063) (lf 1152996279988125704) (lf 131407277777063) (lf 131407277777063)) (lf 70926889394241)) (node (node (lf 12819243183) (lf 7895918115857467949080) (lf 12819243183) (lf 12819243183)) (node (lf 6443114574) (lf 1135039062928752742) (lf 6443114574) (lf 6443114574)) (node (lf 139104396091627) (lf 999895880608120864) (lf 139104396091627) (lf 139104396091627)) (lf 3408231))))) (node (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (node (lf 1564847) (lf 7895963151853741735960) (lf 1564847) (lf 1564847)) (node (lf 14698586323) (lf 135804450734131) (lf 14698586323) (lf 14698586323)) (node (lf 139104396091565) (lf 103359462211616) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11812348040) (lf 1008913529384468508) (lf 11812348040) (lf 11812348040)) (node (lf 2023575) (lf 1008900885000749084) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 990890336124108848) (lf 68725987057749) (lf 68725987057749)) (node (lf 9224480056518695862450) (lf 1062946276331094064) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214830107) (lf 131954483085370) (lf 2214830107) (lf 2214830107)) (node (lf 106115557138589) (lf 7896071247040891846696) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838173) (lf 140746078945331) (lf 8657838173) (lf 8657838173)) (node (lf 68726792364093) (lf 1044943972181082182) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11342766215) (lf 1116976280136253464) (lf 11342766215) (lf 11342766215)) (node (lf 1859779) (lf 1080987067951611956) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394310) (lf 9445723832432693313544) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141304359002337))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 132503030849705) (lf 9371810764144247308312) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416773) (lf 98416625713178) (lf 16443416773) (lf 16443416773)) (node (lf 69826438094895) (lf 999907975236206624) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295441541) (lf 878297596123529256) (lf 14295441541) (lf 14295441541)) (node (lf 16711622837) (lf 7896071240443822080028) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218701) (lf 999902477677985843) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980549845) (lf 9445804919216218685488) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 123158724870211) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 9150593959243499175976) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 7231817306008113594376) (lf 7181475939) (lf 7181475939)) (node (lf 141304224522429) (lf 1044956066809086032) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 57728186064937) (lf 1008893187614048286) (lf 57728186064937) (lf 57728186064937)) (node (lf 459414445757054982) (lf 8486511185782886891584) (lf 459414445757054982) (lf 459414445757054982)) (node (lf 136905372803303) (lf 1044919782924877850) (lf 136905372803303) (lf 136905372803303)) (lf 141303956119745))) (node (node (node (lf 13355901063) (lf 123158389719136) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 1080987066072563736) (lf 1466419) (lf 1466419)) (node (lf 6510272597) (lf 103366105989152) (lf 6510272597) (lf 6510272597)) (node (lf 1144046262788341934) (lf 1044957166320730144) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14429659287) (lf 107215270019136) (lf 14429659287) (lf 14429659287)) (node (lf 16845873339) (lf 1080981568782778396) (lf 16845873339) (lf 16845873339)) (node (lf 69825498701855) (lf 1112516664463523908) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643749955258445950943288) (lf 1044938474622943292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 53328528793629) (lf 1026938375871692886) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819226783) (lf 131954281644096) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 792708306576998408) (lf 7315693637) (lf 7315693637)) (node (lf 115457138711704186634747966) (lf 8781650099156684619868) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12550791341) (lf 131953878761530) (lf 12550791341) (lf 12550791341)) (node (lf 127556839325832) (lf 1117018065336205412) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052579048063176) (lf 8781532969282489057306) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440943))) (node (node (node (lf 110511187435657) (lf 954870333587488792) (lf 110511187435657) (lf 110511187435657)) (node (lf 417831) (lf 1080950782456741916) (lf 417831) (lf 417831)) (node (lf 6241869851) (lf 129754385448992) (lf 6241869851) (lf 6241869851)) (node (lf 1153054011597586608) (lf 8117450194722365145136) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1269787) (lf 1116999921649516590) (lf 1269787) (lf 1269787)) (node (lf 288263915149099036) (lf 1144008873956327454) (lf 288263915149099036) (lf 288263915149099036)) (node (lf 1008928926708973726) (lf 122052099571763) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16980599003) (lf 1062957271447371844) (lf 16980599003) (lf 16980599003))) (node (node (lf 1859747) (lf 1135032463510175844) (lf 1859747) (lf 1859747)) (node (lf 141300197728441) (lf 1035953270164340836) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 8117459179931387346952) (lf 1892455) (lf 1892455)) (lf 9445881518900173848766)) (node (node (lf 1433647) (lf 1144037460319125600) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 9150593984532266614870) (lf 15906611405) (lf 15906611405)) (node (lf 16040943843) (lf 8781641055673546145818) (lf 16040943843) (lf 16040943843)) (lf 3522875)))) (node (node (node (node (lf 36286165565446) (lf 3408249) (lf 36286165565446) (lf 36286165565446)) (node (lf 16040583343) (lf 963864888458526744) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 98415417753608) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167116) (lf 1062952873400696864) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10109185075051814371347) (lf 1116999920441557020) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 3825639465) (lf 1135001674567352348) (lf 3825639465) (lf 3825639465)) (node (lf 558499136593936468) (lf 1112511165563125808) (lf 558499136593936468) (lf 558499136593936468)) (node (lf 8121131093) (lf 8560280138883256778800) (lf 8121131093) (lf 8121131093))) (node (node (lf 6241361947) (lf 109964250579008) (lf 6241361947) (lf 6241361947)) (node (lf 139101174472861) (lf 1035937876733116456) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313249) (lf 999920069864292403) (lf 70925010313249) (lf 70925010313249)) (node (lf 114852565098911132447113276) (lf 8191345269503022563398) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745419399) (lf 94568470151196) (lf 11745419399) (lf 11745419399)) (node (lf 6711451714) (lf 1080980471284400186) (lf 6711451714) (lf 6711451714)) (node (lf 9076870067985174806694) (lf 8707908112678497615880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141304358969537))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 106114751766697) (lf 8265096191712208519192) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376054855) (lf 846761396367941658) (lf 6376054855) (lf 6376054855)) (node (lf 4649079464414407147566) (lf 1153030364848504864) (lf 4649079464414407147566) (lf 4649079464414407147566))) (node (node (lf 954848893111255172) (lf 109964250382376) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416524441) (lf 1008916278163537948) (lf 12416524441) (lf 12416524441)) (node (lf 121510330736797) (lf 1071960077420576828) (lf 121510330736797) (lf 121510330736797)) (node (lf 16443416757) (lf 8560172059089269456956) (lf 16443416757) (lf 16443416757))) (node (node (lf 52229017165847) (lf 16107765955) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228341791) (lf 1117024660258488360) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 8559982879317617229832) (lf 15772475619) (lf 15772475619)) (node (lf 139104127525053) (lf 1044957166320730192) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 128104984289447) (lf 131952670801960) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575462789314) (lf 9371954901322555981888) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835915945) (lf 6936768489915630878746) (lf 136904835915945) (lf 136904835915945)) (lf 9482770506747171569856))) (node (node (node (lf 1610686470) (lf 16107724944) (lf 1610686470) (lf 1610686470)) (node (lf 417811) (lf 1080989265095852056) (lf 417811) (lf 417811)) (node (lf 6510272537) (lf 135802974158880) (lf 6510272537) (lf 6510272537)) (node (lf 132507192107185) (lf 1062977062656868384) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429708439) (lf 125357413204068) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 9298167905236374257692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 3542202753600629358622) (lf 108863664291910) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 1153058410315284712) (lf 8560280145480326545468) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 35736342732825) (lf 1135024766928781398) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356162593) (lf 126457260376166) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474425541) (lf 9445525674049088651272) (lf 128108474425541) (lf 128108474425541)) (node (lf 115457101795695841518534718) (lf 8781713149551467921500) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550791331) (lf 1116998270368809024) (lf 12550791331) (lf 12550791331)) (node (lf 876623) (lf 138554572865660) (lf 876623) (lf 876623)) (node (lf 9150666052579047833768) (lf 8560181047596826542106) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391797))) (node (node (node (lf 7379382255801213173892) (lf 1035935126880305176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1564857) (lf 7822176177757792567324) (lf 1564857) (lf 1564857)) (node (lf 6107586587) (lf 140749501890592) (lf 6107586587) (lf 6107586587)) (node (lf 2007267) (lf 8781532981377116962864) (lf 2007267) (lf 2007267))) (node (node (lf 405355854314045467) (lf 963877534721294388) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 558481542260097052) (lf 9150539910550412492830) (lf 558481542260097052) (lf 558481542260097052)) (node (lf 1843297) (lf 127550328799283) (lf 1843297) (lf 1843297)) (node (lf 17114816699) (lf 8560280149878373056580) (lf 17114816699) (lf 17114816699))) (node (node (lf 6711214114) (lf 1135033563021803622) (lf 6711214114) (lf 6711214114)) (node (lf 9445602264933595545776) (lf 138554572636284) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808136231) (lf 8781541966586139164680) (lf 61029808136231) (lf 61029808136231)) (lf 70927023841377)) (node (node (lf 11142328850567662002214) (lf 774704908015468568) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449747535) (lf 9298194964217533874272) (lf 7449747535) (lf 7449747535)) (node (lf 2056427) (lf 8781713113267584204826) (lf 2056427) (lf 2056427)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 35187660800040) (lf 7895990173451506008088) (lf 35187660800040) (lf 35187660800040)) (node (lf 7852499029) (lf 74772159815688) (lf 7852499029) (lf 7852499029)) (node (lf 9298226494919463764140) (lf 990899676335603744) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 109964250300446) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 1080959578549895196) (lf 4362543129) (lf 4362543129)) (node (lf 558499136593887260) (lf 882808893070671932) (lf 558499136593887260) (lf 558499136593887260)) (node (lf 8389566517) (lf 8560289146082511536176) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384602653) (lf 1026927930309902400) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100905906333) (lf 7896161319033439420456) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010214945) (lf 1071977664975962163) (lf 70925010214945) (lf 70925010214945)) (node (lf 139105067180253) (lf 9445723866517553774662) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1384489) (lf 109961632940060) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 1144024269400817728) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500754985) (lf 9445795890026731372552) (lf 66527500754985) (lf 66527500754985)) (lf 141304224751857))) (node (node (node (lf 9666409167489918369799) (lf 13087637648) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 132504104607917) (lf 9371900836136794882072) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631447) (lf 135800021450778) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192058031) (lf 129749620490272) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087519273092) (lf 1026927928699289640) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1531963) (lf 1135017067730141212) (lf 1531963) (lf 1531963)) (node (lf 8265136760400524181660) (lf 107764152664132) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 974951) (lf 8117459208518689669180) (lf 974951) (lf 974951))) (node (node (lf 10671579287) (lf 963886881576763476) (lf 10671579287) (lf 10671579287)) (node (lf 8523341855) (lf 1008905284121002036) (lf 8523341855) (lf 8523341855)) (node (lf 59930430972003) (lf 74772159660040) (lf 59930430972003) (lf 59930430972003)) (node (lf 9445872513899808129212) (lf 1062977062656868432) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128104984289417) (lf 117659288076374) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 1144046259633373248) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 8117414153830718210074) (lf 132506789388457) (lf 132506789388457)) (lf 3547567))) (node (node (node (lf 2684551177) (lf 878287699444989976) (lf 2684551177) (lf 2684551177)) (node (lf 1466515) (lf 9298275989428408090648) (lf 1466515) (lf 1466515)) (node (lf 8120868889) (lf 16576544800) (lf 8120868889) (lf 8120868889)) (node (lf 141303419347177) (lf 1153052355081388064) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214797335) (lf 138551552737404) (lf 2214797335) (lf 2214797335)) (node (lf 68723839311931) (lf 9371972895929856196636) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862875) (lf 1071965574978715718) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153058410315186360) (lf 8191246189211708604484) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 288248520107065368) (lf 131956428505155) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 35737953509409) (lf 1117009267364134996) (lf 35737953509409) (lf 35737953509409)) (node (lf 134705812644037) (lf 882780299124572168) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304358887647) (lf 9445804944504986124382) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 128655344124076) (lf 1008922874427998292) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794253) (lf 9150548947436481200212) (lf 1794253) (lf 1794253)) (node (lf 7315742819) (lf 999883785980477466) (lf 7315742819) (lf 7315742819)) (lf 3408183))) (node (node (node (lf 7379454317793767399556) (lf 1144021517937393688) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1564851) (lf 1080956280014962716) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 1112496871911751728) (lf 16846135515) (lf 16846135515)) (node (lf 2023651) (lf 8191246178216592326704) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 1116999922052169780) (lf 120409073885339) (lf 120409073885339)) (node (lf 139101174472891) (lf 1008900885806055464) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051105) (lf 129749620490291) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889607277) (lf 8560289157077627813956) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1368103) (lf 139654084452478) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 9150422825756193669166) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108608643271) (lf 1044909887320621064) (lf 128108608643271) (lf 128108608643271)) (lf 70927023611969)) (node (node (lf 1450159) (lf 1080949682676662296) (lf 1450159) (lf 1450159)) (node (lf 6443114574) (lf 1080990369707769956) (lf 6443114574) (lf 6443114574)) (node (lf 68177036656740) (lf 891809487940616224) (lf 68177036656740) (lf 68177036656740)) (lf 3457381)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 97318524526737) (lf 8264952076524132401176) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916741) (lf 1071955126732570632) (lf 14295916741) (lf 14295916741)) (node (lf 61030076833839) (lf 1071964470836232224) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295670931) (lf 1116999920575774750) (lf 14295670931) (lf 14295670931)) (node (lf 8120639513) (lf 8264979100320919928860) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 103362079621180) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114405) (lf 8707908134668730171440) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832345243) (lf 1135014321366990912) (lf 14832345243) (lf 14832345243)) (node (lf 9298010295745849426076) (lf 8265105207707556298792) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140752589668572) (lf 1071984262045827123) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719069) (lf 9445777909713082318918) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3825606697) (lf 131951865495580) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 8265105220901695832128) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 891797393312579610) (lf 132506789404901) (lf 132506789404901)) (lf 141304224686273))) (node (node (node (lf 13355786375) (lf 13423370384) (lf 13355786375) (lf 13355786375)) (node (lf 132503030800529) (lf 9298122867041077215256) (lf 132503030800529) (lf 132503030800529)) (node (lf 1108007568553951382) (lf 1071941381091909658) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140203773452463) (lf 1044956066809085984) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838659603) (lf 1135014319756378152) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550665754) (lf 9150539909450900865052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 1112510067393658948) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2023655) (lf 8781541995173441486908) (lf 2023655) (lf 2023655))) (node (node (lf 14966841503) (lf 131955624009812) (lf 14966841503) (lf 14966841503)) (node (lf 17114341567) (lf 1116994973712973882) (lf 17114341567) (lf 17114341567)) (node (lf 59930430971973) (lf 1062924286098145288) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023726687) (lf 1153051255569743952) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1044931881915957384) (lf 864790094165835828) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 127556839325892) (lf 131956429357152) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905372803273) (lf 882790194729222170) (lf 136905372803273) (lf 136905372803273)) (lf 3490077))) (node (node (node (lf 84122371432581) (lf 878297595049787416) (lf 84122371432581) (lf 84122371432581)) (node (lf 16443220149) (lf 7822131141761518780444) (lf 16443220149) (lf 16443220149)) (node (lf 1794139) (lf 135804450734112) (lf 1794139) (lf 1794139)) (node (lf 1153054011731837160) (lf 8117414165925346115632) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3825410057) (lf 1008913530592428078) (lf 3825410057) (lf 3825410057)) (node (lf 35738221977629) (lf 1144046257217454108) (lf 35738221977629) (lf 35738221977629)) (node (lf 122610245099679) (lf 120952453726259) (lf 122610245099679) (lf 122610245099679)) (node (lf 8389615675) (lf 9445624786226239815748) (lf 8389615675) (lf 8389615675))) (node (node (lf 1335331) (lf 1144037463741677664) (lf 1335331) (lf 1335331)) (node (lf 106115691421873) (lf 1035951071141085280) (lf 106115691421873) (lf 106115691421873)) (node (lf 1062977070778040516) (lf 8707745983091911983112) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 140203773386943)) (node (node (lf 15906250925) (lf 1144031962760986710) (lf 15906250925) (lf 15906250925)) (node (lf 1925339) (lf 1117024663211278420) (lf 1925339) (lf 1925339)) (node (lf 16040960235) (lf 1153006175592775706) (lf 16040960235) (lf 16040960235)) (lf 3359035))) (node (node (node (lf 11678122118) (lf 109964250284060) (lf 11678122118) (lf 11678122118)) (node (lf 1564823) (lf 864785696924631068) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 98418102501424) (lf 14967070875) (lf 14967070875)) (node (lf 2056371) (lf 9445624775231123537968) (lf 2056371) (lf 2056371))) (node (node (lf 981871590655615122) (lf 109964250529850) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399599773) (lf 7084360464600666636328) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329681) (lf 130849266335795) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889492541) (lf 8781695121958818873412) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6912598055) (lf 756688309945958424) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 9298167915131978907694) (lf 680003) (lf 680003)) (node (lf 128108608413863) (lf 8191345235418162102280) (lf 128108608413863) (lf 128108608413863)) (lf 70926620958785)) (node (node (lf 131404458762415) (lf 8264852997332330070040) (lf 131404458762415) (lf 131404458762415)) (node (lf 786513) (lf 1135043461646352504) (lf 786513) (lf 786513)) (node (lf 139104127639781) (lf 1062946276330831904) (lf 139104127639781) (lf 139104127639781)) (lf 3457383))))) (node (node (node (node (node (lf 548871) (lf 3424627) (lf 548871) (lf 548871)) (node (lf 16040583343) (lf 8264898033328603856920) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 806229004821676040) (lf 14698602707) (lf 14698602707)) (node (lf 132507057627309) (lf 990895278289027104) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1204243) (lf 1026927927893983260) (lf 1204243) (lf 1204243)) (node (lf 9076653869361316282518) (lf 1035922482765021212) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555767837) (lf 1112510066051481648) (lf 53332555767837) (lf 53332555767837)) (node (lf 2007157) (lf 1071953475720052784) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477275) (lf 1116999922454822970) (lf 33537319477275) (lf 33537319477275)) (node (lf 139101174472885) (lf 9150449844055423057960) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321697) (lf 140749501890640) (lf 6510321697) (lf 6510321697)) (node (lf 114852675792889672658419804) (lf 1062958370958999622) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15503532199) (lf 1134990678645768216) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 9298167918430513791028) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 8560289124092278980616) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304359002305))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 106114751783057) (lf 1008916277895102488) (lf 106114751783057) (lf 106114751783057)) (node (lf 1098999269653364932) (lf 135800021057562) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 567514583058399310) (lf 1044943972181000224) (lf 567514583058399310) (lf 567514583058399310))) (node (node (lf 14295670937) (lf 878300894658461736) (lf 14295670937) (lf 14295670937)) (node (lf 12953526441) (lf 8265006121918684200988) (lf 12953526441) (lf 12953526441)) (node (lf 123709890863261) (lf 1044938474622779443) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980549813) (lf 7305793462074738245692) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022454295) (lf 123158725681248) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362592287) (lf 9298167911833444024360) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 7305604282303086018568) (lf 15504023779) (lf 15504023779)) (node (lf 139104664527069) (lf 1062970465587003472) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727649128457) (lf 1144001176435408926) (lf 57727649128457) (lf 57727649128457)) (node (lf 3763523143490421145606) (lf 1080987068756918336) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 132506789404873) (lf 1062934181702795290) (lf 132506789404873) (lf 132506789404873)) (lf 141303419248833))) (node (node (node (lf 13356032135) (lf 125357412974692) (lf 13356032135) (lf 13356032135)) (node (lf 434227) (lf 9150593950447406153752) (lf 434227) (lf 434227)) (node (lf 8120885333) (lf 107764152565792) (lf 8120885333) (lf 8120885333)) (node (lf 1144045712696983726) (lf 1062971565098647584) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671546515) (lf 13423370412) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393243) (lf 9371909845535072895004) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364451415) (lf 1071964475467087940) (lf 69825364451415) (lf 69825364451415)) (node (lf 141303956283625) (lf 1062952873400860732) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 35736342749209) (lf 1035945575126450262) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325167) (lf 1135012670757371968) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 8117360100739585015816) (lf 7852564549) (lf 7852564549)) (node (lf 115457138711704186634616894) (lf 9445732885811436437596) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15772016813) (lf 954868683783176256) (lf 15772016813) (lf 15772016813)) (node (lf 127556839309448) (lf 131956832010342) (lf 127556839309448) (lf 127556839309448)) (node (lf 9150666052579048063144) (lf 891797393983979546) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457327))) (node (node (node (lf 110512261177481) (lf 963877532842246168) (lf 110512261177481) (lf 110512261177481)) (node (lf 417815) (lf 9371657643955939688476) (lf 417815) (lf 417815)) (node (lf 6376087635) (lf 130849266098208) (lf 6376087635) (lf 6376087635)) (node (lf 111830139851395718072385586) (lf 8191237171017337569328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437673631771) (lf 1135014320159031342) (lf 32437673631771) (lf 32437673631771)) (node (lf 558481542260146228) (lf 8265006123018195828766) (lf 558481542260146228) (lf 558481542260146228)) (node (lf 1144037465621479582) (lf 122057803939920) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 16980598971) (lf 1071964470836330564) (lf 16980598971) (lf 16980598971))) (node (node (lf 6778429475) (lf 1144039662764933220) (lf 6778429475) (lf 6778429475)) (node (lf 141300197728433) (lf 131956697563236) (lf 141300197728433) (lf 141300197728433)) (node (lf 61029942616135) (lf 8191246156226359771144) (lf 61029942616135) (lf 61029942616135)) (lf 9408965512754617893054)) (node (node (lf 61026184060967) (lf 131956697333860) (lf 61026184060967) (lf 61026184060967)) (node (lf 129757137707204) (lf 1080990368768245846) (lf 129757137707204) (lf 129757137707204)) (node (lf 16846282987) (lf 8560289133987883630618) (lf 16846282987) (lf 16846282987)) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 1008900884732313624) (lf 1450033) (lf 1450033)) (node (lf 6241820755) (lf 806241099449761800) (lf 6241820755) (lf 6241820755)) (node (lf 9298240007368016167084) (lf 1153024867290284064) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237139) (lf 1135014318951071772) (lf 1237139) (lf 1237139)) (node (lf 3825639449) (lf 1144008873822109724) (lf 3825639449) (lf 3825639449)) (node (lf 432396697558745116) (lf 1062947930162167856) (lf 432396697558745116) (lf 432396697558745116)) (node (lf 8121131061) (lf 8707854091473201627184) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569883) (lf 954870336271843392) (lf 51131384569883) (lf 51131384569883)) (node (lf 103915996946589) (lf 131954818482216) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838161) (lf 1112511168515915868) (lf 8657838161) (lf 8657838161)) (node (lf 141304224768237) (lf 8560280150977884684358) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15503581351) (lf 810733704497758236) (lf 15503581351) (lf 15503581351)) (node (lf 117111747322053) (lf 1080987068354265146) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 8781695088973470040072) (lf 1908841) (lf 1908841)) (lf 141304358904033))) (node (node (node (lf 2617319431) (lf 107212585435160) (lf 2617319431) (lf 2617319431)) (node (lf 97318390276241) (lf 1080980469002698776) (lf 97318390276241) (lf 97318390276241)) (node (lf 6376054807) (lf 84667764465690) (lf 6376054807) (lf 6376054807)) (node (lf 140203907735787) (lf 120952453726240) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087519273106) (lf 954870334661230632) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711622825) (lf 1026930676673052700) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 891820490371940420) (lf 139103053717661) (lf 139103053717661)) (node (lf 9298276040562678857908) (lf 8781532987974186729532) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52231030448159) (lf 136352865214584) (lf 52231030448159) (lf 52231030448159)) (node (lf 8523341883) (lf 1135039058768003112) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 8707556831907562078216) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513900345131228) (lf 1062971565098647632) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 128104447402121) (lf 105564660170816) (lf 128104447402121) (lf 128104447402121)) (node (lf 963880284776317062) (lf 1080990367291850816) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608430249) (lf 792718202181648410) (lf 128108608430249) (lf 128108608430249)) (lf 9482770506746634698944))) (node (node (node (lf 2684428294) (lf 136352529252472) (lf 2684428294) (lf 2684428294)) (node (lf 1482931) (lf 1080990364607496216) (lf 1482931) (lf 1482931)) (node (lf 8120885273) (lf 5369126944) (lf 8120885273) (lf 8120885273)) (node (lf 141303419363561) (lf 1071984262045827104) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14429642887) (lf 126456924831846) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 9371954881531346681884) (lf 1548349) (lf 1548349)) (node (lf 4649011904371877396510) (lf 108859637760070) (lf 4649011904371877396510) (lf 4649011904371877396510)) (node (lf 9445854497302812360888) (lf 8707908141265799938108) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53328528777241) (lf 1144031966183538774) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221944865) (lf 16107765932) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307497681093) (lf 846751502105542664) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358985967) (lf 8707908159957497610334) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15772016803) (lf 1135012668878323776) (lf 15772016803) (lf 15772016803)) (node (lf 876635) (lf 1144050658216755320) (lf 876635) (lf 876635)) (node (lf 9150666052578913616040) (lf 8707755000186771390490) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424565))) (node (node (node (lf 7379454313395251101828) (lf 131954482806808) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1515687) (lf 8264898035527627112476) (lf 1515687) (lf 1515687)) (node (lf 8255135771) (lf 846773490995847216) (lf 8255135771) (lf 8255135771)) (node (lf 2007251) (lf 9445615768031868780592) (lf 2007251) (lf 2007251))) (node (node (lf 405355854179819538) (lf 1008913530995081268) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 106115557187765) (lf 9150548917749667250206) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338141) (lf 127555362160720) (lf 6510338141) (lf 6510338141)) (node (lf 16846119099) (lf 8707854102468317904964) (lf 16846119099) (lf 16846119099))) (node (node (lf 54979071377442) (lf 1144040762276560998) (lf 54979071377442) (lf 54979071377442)) (node (lf 1153027620231151800) (lf 139654084264062) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108203214782563847118798886) (lf 9445624753240890982408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 70927023841345)) (node (node (lf 1360147564766552102) (lf 7084252369413516525592) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 6375989319) (lf 1117024664016584800) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 9445804907121590779930) (lf 1941613) (lf 1941613)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 3288711208) (lf 8264925054926368129048) (lf 3288711208) (lf 3288711208)) (node (lf 7852433477) (lf 98415418146824) (lf 7852433477) (lf 7852433477)) (node (lf 9298240007367613317292) (lf 999906875724562464) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161240211) (lf 963877533244899358) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 9150368772665060474908) (lf 8120705081) (lf 8120705081)) (node (lf 123709890978005) (lf 1112496872717058108) (lf 123709890978005) (lf 123709890978005)) (node (lf 7852564565) (lf 8707863098672456384560) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241624093) (lf 1035935129564659776) (lf 6241624093) (lf 6241624093)) (node (lf 9298023808194401697964) (lf 8265096200508301541416) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490653) (lf 1112516666208354398) (lf 141302345490653) (lf 141302345490653)) (node (lf 139105067180221) (lf 8707863110767084290118) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3288670247) (lf 954848892573876252) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 8265096213702441074752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738601) (lf 792718200034033690) (lf 66527500738601) (lf 66527500738601)) (lf 141304224751841))) (node (node (node (lf 1122439) (lf 107214464483380) (lf 1122439) (lf 1122439)) (node (lf 132503030833297) (lf 8265105198911463276568) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 990876586591281178) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203907735727) (lf 130849266335776) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 1035935127954047016) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 1144024266984898588) (lf 34638710399003) (lf 34638710399003)) (node (lf 9298167940976811344028) (lf 107760126132292) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974935) (lf 8191246184813662093372) (lf 974935) (lf 974935))) (node (node (lf 12819095707) (lf 1008922877850550356) (lf 12819095707) (lf 12819095707)) (node (lf 12953575611) (lf 1135006073687605300) (lf 12953575611) (lf 12953575611)) (node (lf 59930162520133) (lf 990866690986475528) (lf 59930162520133) (lf 59930162520133)) (node (lf 9335178535360133824700) (lf 1071984262045827152) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 128105521160329) (lf 123156846215264) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 1008922878186094676) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 8560136011600552755226) (lf 136904835899593) (lf 136904835899593)) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 878288798956634136) (lf 84122371432583) (lf 84122371432583)) (node (lf 1482805) (lf 9372062965723380514840) (lf 1482805) (lf 1482805)) (node (lf 8120967193) (lf 120952453488672) (lf 8120967193) (lf 8120967193)) (node (lf 132507057856689) (lf 7231970450385677025328) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677910025) (lf 139651064365182) (lf 1677910025) (lf 1677910025)) (node (lf 33539064504349) (lf 1080990364875931676) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 1112519963132674118) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056315) (lf 8560181070686570725444) (lf 2056315) (lf 2056315))) (node (node (lf 432363708182921240) (lf 131956429316192) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 70922862469153) (lf 1135023665873649748) (lf 70922862469153) (lf 70922862469153)) (node (lf 134706081079493) (lf 8117450172732132589576) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304358887615) (lf 8781713156148537688168) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128655344107682) (lf 1135023663994601556) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925325) (lf 1080987070099095636) (lf 1925325) (lf 1925325)) (node (lf 8255283307) (lf 1044919782925271066) (lf 8255283307) (lf 8255283307)) (lf 3424567))) (node (node (node (lf 11745353873) (lf 878294296783290396) (lf 11745353873) (lf 11745353873)) (node (lf 1466535) (lf 783720903631814684) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 891809487940640816) (lf 14832853147) (lf 14832853147)) (node (lf 2023603) (lf 8560181059691454447664) (lf 2023603) (lf 2023603))) (node (node (lf 102815008776339) (lf 1135014320561684532) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399665325) (lf 1026915284315570216) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338129) (lf 129754385449040) (lf 6510338129) (lf 6510338129)) (node (lf 68727732019293) (lf 8707863109667572662340) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3154452519) (lf 1135043458626453624) (lf 3154452519) (lf 3154452519)) (node (lf 1597507) (lf 900825490267832366) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 1062924286098538504) (lf 128108608643239) (lf 128108608643239)) (lf 70926889590881)) (node (node (lf 16040468655) (lf 9150287705672744402968) (lf 16040468655) (lf 16040468655)) (node (lf 663630) (lf 1117024664285020260) (lf 663630) (lf 663630)) (node (lf 8322392164) (lf 96762392346656) (lf 8322392164) (lf 8322392164)) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 132503030849709) (lf 8264979098121896673304) (lf 132503030849709) (lf 132503030849709)) (node (lf 134705007206597) (lf 1153019920025387016) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826438324271) (lf 1153029265336860704) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147990681) (lf 1135014319085289502) (lf 12147990681) (lf 12147990681)) (node (lf 12953526453) (lf 8412553052910864777244) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928845) (lf 135802303152188) (lf 123709890928845) (lf 123709890928845)) (node (lf 16712114389) (lf 8781695110963702595632) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730843) (lf 1144021520621748288) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808193998979228) (lf 8486466136592473571368) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17181712606) (lf 1071986465699643500) (lf 17181712606) (lf 17181712606)) (node (lf 141304224719037) (lf 8781713137456840015942) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3288670217) (lf 1116978479159509020) (lf 3288670217) (lf 3288670217)) (node (lf 459414446226858050) (lf 8486466149786613104704) (lf 459414446226858050) (lf 459414446226858050)) (node (lf 136904835916005) (lf 84667764310042) (lf 136904835916005) (lf 136904835916005)) (lf 141304224555201))) (node (node (node (lf 1237127) (lf 116561319952468) (lf 1237127) (lf 1237127)) (node (lf 132504104607889) (lf 9371909843336049639448) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108003719927611542) (lf 96760446189600) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1144046262788374758) (lf 1062970465587003424) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5838725143) (lf 1144021519011135528) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751532957909018) (lf 9298113862040845713436) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 999906881429028932) (lf 1826911) (lf 1826911)) (node (lf 2023639) (lf 9445624781828193304636) (lf 2023639) (lf 2023639))) (node (node (lf 999903581552459926) (lf 1117009268907638868) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325103) (lf 1135009372222488634) (lf 12819325103) (lf 12819325103)) (node (lf 7315726437) (lf 1071931485487104008) (lf 7315726437) (lf 7315726437)) (node (lf 70927023726655) (lf 1153052355081388112) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1044936279962468488) (lf 1008905282241953844) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 110514207752328) (lf 1135030264822464608) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905372803241) (lf 8117450182627737239578) (lf 136905372803241) (lf 136905372803241)) (lf 3359007))) (node (node (node (lf 92918464454789) (lf 878304192119652376) (lf 92918464454789) (lf 92918464454789)) (node (lf 1098981675520925874) (lf 7895918118056491204636) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376104027) (lf 122052099334176) (lf 6376104027) (lf 6376104027)) (node (lf 1085498367919587504) (lf 8781496952580097933360) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268893321) (lf 1026927929101942830) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311925) (lf 9298275991627431346204) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612319) (lf 120958292295760) (lf 140202699612319) (lf 140202699612319)) (node (lf 8523833403) (lf 990899676335702084) (lf 8523833403) (lf 8523833403))) (node (node (lf 319523) (lf 1035953271707844708) (lf 319523) (lf 319523)) (node (lf 141300197744829) (lf 131956429127776) (lf 141300197744829) (lf 141300197744829)) (node (lf 1099005867797004484) (lf 8781532959386884407304) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 9445881521099734106334)) (node (node (lf 15906349229) (lf 131956428898400) (lf 15906349229) (lf 15906349229)) (node (lf 128657491853506) (lf 1135039061720793172) (lf 128657491853506) (lf 128657491853506)) (node (lf 15906726115) (lf 8191345245313766752282) (lf 15906726115) (lf 15906726115)) (lf 3391803))) (node (node (node (lf 11678236816) (lf 954870333855924252) (lf 11678236816) (lf 11678236816)) (node (lf 2023615) (lf 109962706780188) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 96765009854512) (lf 14698569883) (lf 14698569883)) (node (lf 1859795) (lf 990888681219424304) (lf 1859795) (lf 1859795))) (node (node (lf 981886983818403986) (lf 1008913531397734458) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021037) (lf 9297969753449839362088) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332689952801) (lf 130853897093200) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889361469) (lf 9445804930211334963268) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6912532487) (lf 864774701003046936) (lf 6912532487) (lf 6912532487)) (node (lf 1614019) (lf 8264979113515059462196) (lf 1614019) (lf 1614019)) (node (lf 131407143526599) (lf 8560280116893024223240) (lf 131407143526599) (lf 131407143526599)) (lf 581033629485629504)) (node (node (lf 16040468655) (lf 9150296712871999160344) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 1144050660901109880) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 1153018270220419104) (lf 139104127639725) (lf 139104127639725)) (lf 3539303))))) (node (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (node (lf 1958063) (lf 9150341748868272947224) (lf 1958063) (lf 1958063)) (node (lf 14430134419) (lf 1112473779482869768) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590605) (lf 999902477677985824) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1812127763) (lf 131951864864796) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 131952939335708) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 999895880608145456) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389599349) (lf 1153018270220681264) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521691) (lf 1135014320964337722) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557073053) (lf 963880282695057448) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313297) (lf 140746079264848) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792889672658419772) (lf 1071965570347958342) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745419427) (lf 1143997877900525592) (lf 11745419427) (lf 11745419427)) (node (lf 54981219098690) (lf 8265006138411358617658) (lf 54981219098690) (lf 54981219098690)) (node (lf 9076843046387410583718) (lf 8707863076682223829000) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141304358969585))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 132504104607919) (lf 1144024266716463128) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 792718200235491354) (lf 1761367) (lf 1761367)) (node (lf 499957839600140334) (lf 1062958370958917664) (lf 499957839600140334) (lf 499957839600140334))) (node (node (lf 14295670941) (lf 878304193193394216) (lf 14295670941) (lf 14295670941)) (node (lf 12953526425) (lf 9150449837458353291292) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 1044938479656304700) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443547861) (lf 882808886426894396) (lf 16443547861) (lf 16443547861))) (node (node (lf 34636831121435) (lf 125357748936804) (lf 34636831121435) (lf 34636831121435)) (node (lf 8523358271) (lf 1080989266169593896) (lf 8523358271) (lf 8523358271)) (node (lf 15772459235) (lf 693629114774667272) (lf 15772459235) (lf 15772459235)) (node (lf 139104664527037) (lf 1071977664975962192) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 89464347826477860678582280) (lf 109962438246440) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127008023060679) (lf 9150593972437638709312) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 1071941381091754010) (lf 132506789404841) (lf 132506789404841)) (lf 9482770506747171700960))) (node (node (node (lf 1122313) (lf 126456924602470) (lf 1122313) (lf 1122313)) (node (lf 483379) (lf 9298167903037351002136) (lf 483379) (lf 483379)) (node (lf 5839167513) (lf 135802839924768) (lf 5839167513) (lf 5839167513)) (node (lf 132507192107241) (lf 1071978764487606304) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429642899) (lf 123156845822019) (lf 14429642899) (lf 14429642899)) (node (lf 12819325083) (lf 1080987066340999196) (lf 12819325083) (lf 12819325083)) (node (lf 69825364418591) (lf 1112519962998456388) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956283577) (lf 1071960072789819452) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 53328528793625) (lf 131955758227542) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325151) (lf 1144019870012129344) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280644) (lf 8707655911099364409352) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 115457138711704186097745982) (lf 8707908158857985982556) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12550774947) (lf 963875883037933632) (lf 12550774947) (lf 12550774947)) (node (lf 647235) (lf 1117019164847833190) (lf 647235) (lf 647235)) (node (lf 8855486620552901755048) (lf 8117459189826991996954) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522863))) (node (node (node (lf 110512261243017) (lf 1008913529116033048) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123072213014) (lf 774711505353768988) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255168603) (lf 130853897093152) (lf 8255168603) (lf 8255168603)) (node (lf 2023669) (lf 8560172052492199690288) (lf 2023669) (lf 2023669))) (node (node (lf 261225272941174802) (lf 878307492533633076) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 558481542260146204) (lf 7896161313535881281566) (lf 558481542260146204) (lf 558481542260146204)) (node (lf 1144037465621446814) (lf 122053777408080) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17114816747) (lf 1153029265336959044) (lf 17114816747) (lf 17114816747))) (node (node (lf 6778429481) (lf 131956831969382) (lf 6778429481) (lf 6778429481)) (node (lf 141300197695665) (lf 1117018063457157220) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273252903) (lf 8560181037701221892104) (lf 57731273252903) (lf 57731273252903)) (lf 2105473)) (node (node (lf 61027123601455) (lf 136355549151352) (lf 61027123601455) (lf 61027123601455)) (node (lf 5436465223) (lf 9150621006130030886998) (lf 5436465223) (lf 5436465223)) (node (lf 1958123) (lf 8707863086577828479002) (lf 1958123) (lf 1958123)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 35737416622121) (lf 1116987275789402136) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933445) (lf 846751500763291656) (lf 5704933445) (lf 5704933445)) (node (lf 8855504637150434525356) (lf 891820483057057824) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269907) (lf 1144021518205829148) (lf 1269907) (lf 1269907)) (node (lf 8120639541) (lf 7822203199355556839452) (lf 8120639541) (lf 8120639541)) (node (lf 558499136593936412) (lf 1071955129416925232) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 8389566565) (lf 8781641067768174051376) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093911069) (lf 963877535526600768) (lf 4093911069) (lf 4093911069)) (node (lf 139100905971885) (lf 1117002670025932840) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510223393) (lf 1112516666074136668) (lf 6510223393) (lf 6510223393)) (node (lf 141304224768221) (lf 8707854103567829532742) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15503515783) (lf 837755302262030364) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 9298167921729048674362) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 9445777875628221857800) (lf 66527500755045) (lf 66527500755045)) (lf 141304358904001))) (node (node (node (lf 4764803079) (lf 107212853870620) (lf 4764803079) (lf 4764803079)) (node (lf 132503030833321) (lf 9150539907251877609496) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232641470535) (lf 98416626106394) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192090799) (lf 122052099571744) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087250788484) (lf 963877533915988008) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16711622809) (lf 131954818383900) (lf 16711622809) (lf 16711622809)) (node (lf 139103053652125) (lf 1112497972765573188) (lf 139103053652125) (lf 139103053652125)) (node (lf 991351) (lf 9445615774628938547260) (lf 991351) (lf 991351))) (node (node (lf 52228882915351) (lf 138551888470140) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228243487) (lf 837768498280611892) (lf 4228243487) (lf 4228243487)) (node (lf 8634112179769926238370) (lf 882780298318970888) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513900345131196) (lf 1071978764487606352) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101716705222793) (lf 13423181968) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035937878814244998) (lf 1117024661869101120) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803301) (lf 7231970438291049119770) (lf 136905372803301) (lf 136905372803301)) (lf 9482770504547611443392))) (node (node (node (lf 21991843241990) (lf 138551552508028) (lf 21991843241990) (lf 21991843241990)) (node (lf 1532083) (lf 1117024659184746520) (lf 1532083) (lf 1532083)) (node (lf 8120967253) (lf 12013142048) (lf 8120967253) (lf 8120967253)) (node (lf 132507192074417) (lf 1071986461069115424) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7895918115861830975622) (lf 16107724972) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026805) (lf 8486529180390187106332) (lf 35738222026805) (lf 35738222026805)) (node (lf 4649011904371877330974) (lf 135802974240838) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 1153058410315284664) (lf 891820483728162884) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293661) (lf 1026943873429831776) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862567473) (lf 963886880033259604) (lf 70922862567473) (lf 70922862567473)) (node (lf 134706081112293) (lf 8560136001704948105224) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358985951) (lf 8781695136252470034526) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 102266259734690) (lf 123158725263456) (lf 102266259734690) (lf 102266259734690)) (node (lf 58280156708930) (lf 8265105231896812109908) (lf 58280156708930) (lf 58280156708930)) (node (lf 1925227) (lf 8781541976481743814682) (lf 1925227) (lf 1925227)) (lf 3522869))) (node (node (node (lf 7379454317793297612932) (lf 1116999920173121560) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515671) (lf 8412471988117571960860) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 846775148047990832) (lf 14967087323) (lf 14967087323)) (node (lf 2007219) (lf 891809488611885104) (lf 2007219) (lf 2007219))) (node (node (lf 405355854314037266) (lf 1035935128759353396) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 106115557187757) (lf 9371954882630858309662) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690051153) (lf 127551335628880) (lf 53332690051153) (lf 53332690051153)) (node (lf 9372081034554964132026) (lf 8781641078763290329156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6711312418) (lf 136355549569144) (lf 6711312418) (lf 6711312418)) (node (lf 1153027620231151792) (lf 1135043457082949752) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 108203214755541699262988326) (lf 990866690986868744) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 70927023808609)) (node (node (lf 11879702695) (lf 7822122132363240767512) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 1135039062526099552) (lf 7449731143) (lf 7449731143)) (node (lf 7315734628) (lf 846773490995822624) (lf 7315734628) (lf 7315734628)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 4295368750) (lf 1080959578281459736) (lf 4295368750) (lf 4295368750)) (node (lf 121510330785989) (lf 74774777298952) (lf 121510330785989) (lf 121510330785989)) (node (lf 1957999) (lf 1044942872669356064) (lf 1957999) (lf 1957999))) (node (node (lf 12147957907) (lf 1008913529518686238) (lf 12147957907) (lf 12147957907)) (node (lf 3825541145) (lf 1080962877084827676) (lf 3825541145) (lf 3825541145)) (node (lf 123709890977949) (lf 103359462211635) (lf 123709890977949) (lf 123709890977949)) (node (lf 7852564533) (lf 8781650074967428808752) (lf 7852564533) (lf 7852564533))) (node (node (lf 10478164998020239958042) (lf 131954483134528) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9298023808194401697948) (lf 1080980470076440616) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140752589668572) (lf 1153057309192093790) (lf 140752589668572) (lf 140752589668572)) (node (lf 139105067049149) (lf 8781650087062056714310) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2751782921) (lf 1008892088102420508) (lf 2751782921) (lf 2751782921)) (node (lf 8412670170696942895236) (lf 8486457142587358347328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731206381608) (lf 846761396367786010) (lf 57731206381608) (lf 57731206381608)) (lf 141304224751809))) (node (node (node (lf 10134560903) (lf 107214867136570) (lf 10134560903) (lf 10134560903)) (node (lf 106114751733905) (lf 1080981568514342936) (lf 106114751733905) (lf 106114751733905)) (node (lf 122609976533143) (lf 1112510064575086618) (lf 122609976533143) (lf 122609976533143)) (node (lf 131407411994799) (lf 140746078945312) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2080579607) (lf 131954482937896) (lf 2080579607) (lf 2080579607)) (node (lf 67624059232283) (lf 8412670146501176623132) (lf 67624059232283) (lf 67624059232283)) (node (lf 9298167940976811278492) (lf 135802840023108) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2040055) (lf 8560181066288524214332) (lf 2040055) (lf 2040055))) (node (node (lf 14966579355) (lf 1026937276360065108) (lf 14966579355) (lf 14966579355)) (node (lf 12953575599) (lf 1144013272942362676) (lf 12953575599) (lf 12953575599)) (node (lf 7315693667) (lf 999873890375434248) (lf 7315693667) (lf 7315693667)) (node (lf 9445872510601273245884) (lf 1153049056546455632) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 828759099802173576) (lf 16107536528) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 128106595147913) (lf 131955624050772) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 8707709964190497603610) (lf 136904835899561) (lf 136904835899561)) (lf 3490055))) (node (node (node (lf 92919001325703) (lf 878294296514854936) (lf 92919001325703) (lf 92919001325703)) (node (lf 11363716799950966136882) (lf 6198817663272125448220) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 540484737614643224) (lf 120958292295712) (lf 540484737614643224) (lf 540484737614643224)) (node (lf 141303419347121) (lf 7305757426680649449520) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2214797321) (lf 878307492130979886) (lf 2214797321) (lf 2214797321)) (node (lf 68723570860085) (lf 1117024659453181980) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162911) (lf 1153030368271532102) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523849851) (lf 8707755023276515573828) (lf 8523849851) (lf 8523849851))) (node (node (lf 432380750814494748) (lf 1117015865977405536) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 96718788228421268288241712) (lf 1117010366875762774) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9003074085041039229124) (lf 8191237149027105013768) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358756543) (lf 9445795942803289505896) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 128655344124066) (lf 1008923973939626070) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794243) (lf 9150593983432754987092) (lf 1794243) (lf 1794243)) (node (lf 7449960547) (lf 1062934181703188506) (lf 7449960547) (lf 7449960547)) (lf 3473719))) (node (node (node (lf 95668115996806) (lf 878300893853155356) (lf 95668115996806) (lf 95668115996806)) (node (lf 1466519) (lf 810742501396086812) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 891811144321777712) (lf 14967070931) (lf 14967070931)) (node (lf 2056419) (lf 8707755012281399296048) (lf 2056419) (lf 2056419))) (node (node (lf 120409073901723) (lf 1144021519816441908) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399665309) (lf 1035922483570327592) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657838175) (lf 129750358917200) (lf 8657838175) (lf 8657838175)) (node (lf 68727732019261) (lf 8781650085962545086532) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6912548903) (lf 1144050657881211000) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 1117002670428586030) (lf 565315) (lf 565315)) (node (lf 131407277777095) (lf 1071931485487497224) (lf 131407277777095) (lf 131407277777095)) (lf 70926889590849)) (node (node (lf 11879702695) (lf 7822131139562495524888) (lf 11879702695) (lf 11879702695)) (node (lf 6443114574) (lf 1117024664419237990) (lf 6443114574) (lf 6443114574)) (node (lf 132507057873125) (lf 990888681219162144) (lf 132507057873125) (lf 132507057873125)) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 106114751783081) (lf 8265006119719660945432) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804037) (lf 1153057303420731400) (lf 14832804037) (lf 14832804037)) (node (lf 69826438291535) (lf 108857020432416) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295474329) (lf 1144021518340046878) (lf 14295474329) (lf 14295474329)) (node (lf 12416622761) (lf 1080966175619760156) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 990895278289027123) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114357) (lf 9445777897618454413360) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832607389) (lf 116561655914580) (lf 14832607389) (lf 14832607389)) (node (lf 1564735) (lf 9150548923247225389096) (lf 1564735) (lf 1564735)) (node (lf 17181712604) (lf 693629111553441800) (lf 17181712604) (lf 17181712604)) (node (lf 141304224653533) (lf 9445795924111591833670) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7046832169) (lf 1134992877669023772) (lf 7046832169) (lf 7046832169)) (node (lf 387352453672615942) (lf 1080981571198697536) (lf 387352453672615942) (lf 387352453672615942)) (node (lf 128108608659657) (lf 990876586591125530) (lf 128108608659657) (lf 128108608659657)) (lf 141303956250849))) (node (node (node (lf 1368199) (lf 117660831580246) (lf 1368199) (lf 1368199)) (node (lf 8855301943827497320616) (lf 8412724187497681911832) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108007568553853078) (lf 98418102239264) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1080995317913796782) (lf 1071977664975962144) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10671562903) (lf 107214062059566) (lf 10671562903) (lf 10671562903)) (node (lf 12819341499) (lf 9371900838335818137628) (lf 12819341499) (lf 12819341499)) (node (lf 69825498701911) (lf 1112511166905303108) (lf 69825498701911) (lf 69825498701911)) (node (lf 2039929) (lf 990895278289190972) (lf 2039929) (lf 2039929))) (node (node (lf 18144022470681) (lf 1135023667417153620) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325087) (lf 1144016571477246010) (lf 12819325087) (lf 12819325087)) (node (lf 7047258181) (lf 6936768480020026228744) (lf 7047258181) (lf 7047258181)) (node (lf 69827243663455) (lf 8560289170271767347292) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1044936280432255112) (lf 864793392700719162) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1044945627757707400) (lf 1035953272043389028) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789159081) (lf 8560172040397571784730) (lf 132506789159081) (lf 132506789159081)) (lf 3490079))) (node (node (node (lf 92919001325701) (lf 878307490654584856) (lf 92919001325701) (lf 92919001325701)) (node (lf 466995) (lf 8264852999531353325596) (lf 466995) (lf 466995)) (node (lf 6241869907) (lf 122057803939872) (lf 6241869907) (lf 6241869907)) (node (lf 1153054011731837104) (lf 7305793455477668479024) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416393353) (lf 1035935128356700206) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311901) (lf 9372062967922403770396) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699579551) (lf 120954265763920) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114833147) (lf 999906875724660804) (lf 17114833147) (lf 17114833147))) (node (node (lf 1368227) (lf 131956697751652) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 1135030262943416416) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820260036) (lf 9445615746041636225032) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 9445881521099734106302)) (node (node (lf 130304812916909) (lf 1117015862554853472) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832738501) (lf 1144046260975550548) (lf 14832738501) (lf 14832738501)) (node (lf 16846266603) (lf 8560280126788628873242) (lf 16846266603) (lf 16846266603)) (lf 3440955))) (node (node (node (lf 11678236806) (lf 963877533110681628) (lf 11678236806) (lf 11678236806)) (node (lf 1368215) (lf 954857689472204828) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 135801497845808) (lf 16846119067) (lf 16846119067)) (node (lf 1859763) (lf 999895880608383024) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952621714) (lf 1026927929907249210) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021021) (lf 9297996775047603634216) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329633) (lf 130849870561360) (lf 70925010329633) (lf 70925010329633)) (node (lf 68727329366109) (lf 990900775847329862) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11342766243) (lf 1008889889079164952) (lf 11342766243) (lf 11342766243)) (node (lf 1630403) (lf 8265006135112823734324) (lf 1630403) (lf 1630403)) (node (lf 131407143526567) (lf 8707854069482969071624) (lf 131407143526567) (lf 131407143526567)) (lf 141304359002361)) (node (node (lf 1433767) (lf 774711505085333528) (lf 1433767) (lf 1433767)) (node (lf 6107603027) (lf 1144052859924365436) (lf 6107603027) (lf 6107603027)) (node (lf 139104396091621) (lf 882808885621522464) (lf 139104396091621) (lf 139104396091621)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p33110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1320bcc50f0e8e0f7c28081790a1a39023a3c50d0e8d1f160fe807a8e8f05e42878e1c82f305e43e28746956b40a471347c58a021f12513c1371b351f960558303015d1f161ef83e70a1e38823a3c17907ce143c70742b587aa0b3407582b3040e074c320865103c105e680983eb09d60f4c0bc84e10ea640ac80983d309d605e4270875307be143c3a341798a1e1f1480981791dd20fac15a850107be38fa3a3c3eb0a0238fa15ac3df09d60f4c3a984e50e8e14043f2810905691f9609b8d9e8e8f140470242b587920f4c275875309ca048c07183df07d20fac1e585011c7a17c437b80eb056a1d4c1ef876707aa38f42f882d30e8e37dc10387c78ca219023a3c3d5042e08640f181750c8a07b41d387c70fda20ac3a3812115691f1680983eb09d60f4c3e284e50ea640aa3e2c0411dd20f94240901307d60f2c26f850f1c3638648188f73205d1c76012806e8e231c4438e86828d8f00ec1da83ae82f313ac1f590131dd214041f483d3205a1d4c27284e1027204ec218850f2062010427583d5205e05e41f287230d8e19140f181fd1be21d260cf82148d8f311435e83d507a615f42c0828506c61eac363868305861bba0bcc6bd00820b343b383d507be316462b90330b020e9c1429023050e0d8c03a86410ca2020c6fb8b750f8a0cc43a48ff902f11f165c9820f162201841568a2708aa2f320bcce3d1bee0a1c62c82cd0fca0d645c9874910521ffc3e2819f0a7a05ac0bc81ec96eb2de45ba83270e923fec1ac503387be01041ea83af0c8a0ed40f181fd1a6a40746fb502fa05e0f7c70b503187aa19342bb863ca05f0f9480d8e3aa05b0fac280902d07be143c71f502d87d640ae2878e1aa043067410a5013a042404a814c7030be1409e1298251004140960ce8168a04701ec31989d0a0430f7c1f4901f8a02143c71c501d834a085280dc57707660eba80cc20700fd405e068815100de064c10c50158de217c2809c3e90a1e3852777c20700f53ba61f483e107c63ba480a901307c60f8427583d507a63bbc324875313a2139403a8640a02b0f8c1f085010a1a3bc2809c3e307c20fa477483e307c20f9c1ea90131dde19243a9863d074e3b442848e0e9ddf0fac7774ee98a023ba2809c3e307c20fac27583d309c21d4c777ceef0a12386a808d011202613d42808f44a027404479484ed1e61404627b850d0a063c82807c1b501be01ba806c02707be107c1c94f8d87c63e32805c1771eb5402628483faa00f0aac070462d8c5a0f72802c0c708753f1e35c83411f8d1d8635c876085fb0bf4372872ea0070a8c0544b1b8d6e2c6a369c6b7055216ec3694fdd8d6e1b4a410cfdd10413e0e35b8f829f933f2412b5001855e3e0a7fbc5bd1fed3ffe19d878f06e10aee12380e505753ff612382ba9ff71f947fcc82310413fde35b82ad0d993fd613d83709fe70ddc1c44b1b8b822c6a7f8c40108791fae3f587ed103d1f3640787cc8fb7208c3ed4fef8b4e3faa7f6c10b1a3d3fae0c285869fd315243414fd59faa095a7f3c6b70b6e1b327e1c6b71f853f9635b82ad0d3216f43664fe38cf21cc27f0c3450c7d1f3e152833b04720daa3d9c7b30f9d095e12282569fbf1ae436f875c9fbb208c4044fdb8c061cca7ecc7e9101b203c4064fd78dbe1cba7eac7cb10153f4e11a86629fa31ecc3f54fcf9bbe040c71d47fb8ffe1fea7e6c6b70d363f2c13686cc90031adc34f82a30d991ed63da88010cc93f2e29285869f931f9c3e5c8190f953f1e37587608fa31ed43e882669f8b1f943fbc8230fed3f0e34c86cc9f8319ec1424fbf8dbe1cb40ef87309f7b093c35c86eb0d050976126825c9cc739a437c8e629f770ca47dcc6db0573091c15c4fb78dbe1d7a39bc47501f51cce39b86690e652bee14a828f15f53ed635e80c3080210ea7d9c6b70d3628d27d8c6a10e6a3dd633b855896271adc7d84b058d461cd2581c2671eea1f92580c6b71625158635d81890a5a16122adcb051606111458043738ab619ac2b0436f86e609ac1b74fb1855a1a743684faf84d609e40de4fad975e2fec3b68bfc9f57023c07d4fa98d4e155a7d3c79106761d827d2c36706be0a127d1c27906d53e8615486d283d707ac591c2670f871f0c40787d4875f0dfc1d74b1f8d6e2c6e15686d294470c8c1988a22963319a433c842494730aac0dfc0c301c106ee0dd826d037d28d615686d0945f28d45178a390886291258ac2af0da52c4e15786d094ab295458f8b2308862c6252aca551636111458a4a558892113c5894a35947a28d42228a2a947b11242278a289467295451e844514653e7e0c685250b093e7634d86ca9f3701e403d806d00d6032c1a182ab1ed93e660fa863e8a770ddc29d838a9f2f14ec2f74f9586ee3e4e2a1838a9f231a843414f8f834201327c6c5e107b93e2e2ed83dc9f13058c3414f87833a3e16017804c9f071a643674f81833e14fc0b54f7f83e601ea7bec017002206cc0364f7b855606e27bcc2a706e13dde40c88029eeb208c3e84f6f868e1b7c7b74f738a7a17ba7b8c4830d221c227b7c6b909b21e0c3b04f6d8d7606141424f6b86821bac1654f69854e038231dc6b90c763d9e0c6858a9ecb2fdc2c88b2a9ec706142c24f61818610ea7afc1b103560a125f3c6b30d6a2f9a5b9c32106462dca7aec289059e0d5a7adc5210ad9) (ReplayFast.packedGroup 6 0x340e1f783e707963ad409181372132341c68181ed1bb53ad61a6820d07de0f9c1e5903909ca42641b78f3d0c6a3ad284dc3cb1c6638dc84cc6fb0be140ce1be83b920190f1e15a83ef07da0f9c1e38cf31e5a33dc79c8e3320661f0e09181371bae07b6082834d0792085c10c80e901d6054c0ba8329010e0a5c13387c303d9423620c908ba0a61a0a1e3c3cb078e17c2840c5310bdd0f1e15a908b0de20fbc1f683e7041a4264717834d021e085c0f190390246054c0ab83ed07ce0f1c8408ede878f0f1c846509988de12c475b840b078e107c1c48ee4a1170f7c37883ed07ce08341e3908b1dbe38bc1a6810f042e078c81c812302a6055c846c4510711422e1ef83d307de0f9c106908b0ea640cc70084e1024604dc326842707ce0f2c1e483c7211a38446dd8ee1069a043c2f7821901d2164400083a2a11b0f2c83e4e018ea63802845c3cb20fa3b9282ec5050919415e2888156a07f035c0294f9382063ba60948ebd89f23aee06b81549c8304dc7744e018f5a1e9c15483690276082c27283db0c810ad615a8eb11c82380275cc1e3042d380675990091c013ade81981391f25390615a8eb1207e390275ac1e11685390615a8eb107d23ad41f58ebb1d723904378820d1d6e3fec75e4f9787be417275bc3cb0ea640cc09d81391f260f7c7528f971d6e193482b508988223fca843c34d021e2bfa842c27b06d141761be905d0961420e20e8417094942061e585ef0a6241fe20f906186fa4182831c3cb1f2d41860138398a0bb107420b8ff0a0af1eb43d382a906d1414e1c185e907b940f62f585e90d0540de00b81cea057081c8244ff1894a0f727c9c46f0a2a1d4c25884e11e3b1af47f84ab5840e1912252c5e50bc61a0a15ace41056a129478287031dfd129615a820d07920fac8318ab5069a043c10b81e3094a40e40918137179a14246e3905301d52ad61e58ab51c412f361a681569727075c513c01700fd0ad615a84a51c3e3c04087834d042e078c841807b006a2bfc6b044a587d2388c1a6810f042e078c252807b00fa00d4091902b1ac926b614e8368894b0fa48308e22856b0ad472086f108de129478286fb1e121454258840b078e107c1c48ece894b0ad410683eb20ba26b47138f1d069a289c04184a5207a144c0918156944f389c1a6821703c6417401a9088935b0ad472086fb135a129682e84a5069a085c0f1905700f926b672086fb056a08340418035094a0d3482e908a894b0fac23790371c5638a428a8753144e138215ac3df07960ad44d683c707d23c547c98ed2856b0ad41ef83cb094a26b68408f04894b41741ea83c907d6129478e903d024604dc6e6820701d601ec159801703ad129672086fb07be0f54252899b179a08341a6899106de1e942878996894b12945c984ab1c821bec1f583df07aa08345e6834d20fe40f4091813b0272081c03d8015001a00fc4d680af01a2054a4d6c24d050a0a740f089ac979b0fac714820721090ad61068083056a2f34841ce1f20c3043c8304bcd87d2388c087908c856b0f7c1ea8e4107960ad47828ecf0df6420c83f8f090ea640cc03a86411f2e193478142b5841a417415a8083006a0f4c72086f1210e389c1a68bcd212f085c0ab81e3212b048c03f508787d6083482e8083006a0f7c1ea8e410df6421c83f509383c229f215ac101056a41861068083006a423470f8f01069a085c0f1807f02464182846c03507d242347115091a11e3c1c1f88f00a11f0fac1f48f16856b04041068083006a0ad47828e27211b0d34845c21703c6422682b807e856b0404106808307be390437d908320fe42247849033024604dc15a8dc4a113390437d8101006a0f7c1ea9087a032048c03a9085208f0d3482342b587921d4c15a50858796383c7158f970ea638943268640a1070f2c1f59081a0fa3b3a83fc3cb1db241f62a185eea0f711e42f283dca0f300741ee507781a202aa83ac16303ad41ce3a98640a0e31a6439a506f87061a0a836c46f208541ae00d80a895ff13e406b815895fb2bfc1678afca0d30a9c1b4506789e2123a832c0df050939067208df71e09418e1e58f1d20523c42830c4f902ad417e09b902ca0bb417409b810f0212366a82ec101021e04540848e21205a366a82dc40b01560344025505981a202a282bc123208d39061e58e410be23ae282ac64d0e9a1902815c0d702a53906720834d2056048c0879046a0a70acc828c5e7209f07840e9504d833a0132825c64d2093179c3204a278d7a11bc09c81230792289c103904901d6040425984190879412615985e703ae007c1ee50478a1e055a815d02b1bee3ae281ec20700f940ae815903ca08b143c1fd50438bce0f72820c19d043140fe27583faa07b083481b834d042e40ee0f1903980fa01fc01a8082a06711bc3a99032a06f0fa41f583cb1c56388c7148ab50ea6388481ac46f2067145427245078a0e0fea818c113091d40be28983faa05b023c39b502b879617c41f58f1d1d720d3c75c821703c601fc00a80172056040408a81091e1e1cdc6e6502b85ce408e15990138bce075a7fdc50d07f53ba6047847b01f539061e585f11c4d37de1e585f098b31af435c84e8979b0f1c27584b7096a05e4205838897270f4c5bcc6bd0d7213825bac3d503fe057c0e8467f84ea19fc2c24b118c9e18fa3a3c0e90002)) (q (ReplayFast.packedGroup 6 0x1b3a8a5c091081102ce0dd89a6815b02cc00780aca29317840ed81d0a28f000c0b55145a0fe450e1f0854d0aaa0e3c85884b90bf60f728a0c47d0d0544fe1f1860b21531c9438990b121521a0a88ac5e103b6445289ec5e10c1d44ee0ff81b8a2730f8c89bc71f0c1544d622d846f079e0fc476051338de2182a898c7b10f5e1b7c3b2512f86821bac3b24fe98a9e3fa2896c5250b0944ae0f18214a253100421d51278bb6192c30751258bb6191c3075123810a03b2890c46301d9447e22e848ca23b10dc067510788ba441a88dc53f07153e26298838a81e703cc23e847f1f12075288cc3e10aaa184c3518398a22f1a8c398511587c219542a8860ea2271d4c27046ed8dda0b2a888c0c501920082887c6f10be5443637c85f4a21715dc1d551098d4e1562883c4ed0919441601d8020a2071be42f851018a6205aa87fc6a921fb0a8412e50fb8fba1fe287cc1e3204143de3ea87e6a1eb158c1d050f388be1f4a878c1f300f943be02081e300fd43b623180eaa1d7106c34147e38fc620aa874c40b0155439e1e6848ea1cb1a6c2ce85250ab1438e003816aa1c30ee41cb43a58ac60e9286fc46321ae03a286ec6ab04b9436e22d840b0919436623180ed21af00241e750d58aca0e8283fc3df20fd434e1d990c0a1a315dc31f50cf80823bba848c04100fd423e04780aaa11b15e40c8506b88560e7a82ad06b2025412e2bb83aea01f010480d41af835206bc142500b808201e27cdc3df21991f0e1e685d101da1f0c7634f5d849e42327adc0351f3528f6338904a904714041fd481987ce0fd240bc5e520a9203e011900e900f1acc805480588aa28f2401c6b31eb515be359856e8adb1acc2b6438786ee0e1a1c5c37707150af612382bc8d871abc36147458d621d123a5c6b10e951d0e3588742874b0de41d2439d86f20e721d1c37907450e861bc83a08fff0c847ae47efa1221fb61f3908e81171fb404547e38fda1f8a3e9c80f0fa51ee640787b880671fbc01947bb8fde1eea3f9c7ff0fe51f7640c88028faf206440b47d590321f723dec8230f79199640386648fa7201433242678fae099a3dcc7d504cd1ede3e9826681171ee404540338f6e00ca866c0250729400635b90008da71e843694feb8d763faa7f7c6bb1fdd401620390049f6f1ae47db4fe7855a3f9a7e6c59d1f993f2e35d8fca8f9f1e3c3e74fa78d723e9a57dc29915f52c5635b8b149f3b1adc7ce4fa18d6e3e8251ac6b714693e7e35d8f9e87630dfc1d843ab86fe0eaa3aec6b90eb91d9635c87648ebf1ae43af440987021022368c6b70da11b3635b86cc8d971adc365439386fa0e4a3b1c6b90ec51b3e35b86ce8b0f1aec2c34f678d763d9a2c5c6bb0b15160e35d85829ec71aec7b145858d7616122c4c6bb0b110eb61bf83ac8a5f0e0c297439186fa0e421ccc37d07310e5e1be8396872b0df41ca4f618d7a3d8221cc6bd0871110635e844088771af421d443f8d7a10fa33fc6750cfd3f963c98fe49f6716dc7d94be78d5e2f9a865c0411efd432600d81c701f942c623990b0a18f07dc14250c58a96154c34150c386fa0f0c1ca500d86fa40321cfc379073d00e601b8038a01b0f0c806403980720a12314c5d10c5143061be900c80e713ec1fb407180e2003403950bf8bce07d40e850bd8e06123a85dc0d70a0a05627bbc2670cca3ddc3e950b9807e082403d50b78d421cd285ac2a7015142ce0998284a16311c434150af89f22f32848d09107da0fbc79750ad836a0a12855c10f021236723ecc2670fda1f62838c7ad20e21eba83ac5e920e938162e685cb0a4a162a6d9c6c50f61365e6cb8103022236ca6cbce050216365a854c38107b93abe75486f91d5d3dae1278f6aa14f244448e876f1231429600a80789bbb042408a8ddca1471ba43b050a184060a1284fc75504161902846c4b709661b94351908c8597093c19f82caa13b0cd4834509b805e1d02831c10f022a04246cf505f9142230c10788bea09719dc2f285870c893ade285848e9d6b093c1654e01840e179c0e8443d8d7a10f264dc255015d325e1a682168e83035c02545358bce074a299d0291add0ad6200868283db193436487a8811306947c24087856a0f9c0f68e0307da3b040438101020604446d8905f1d7d021e15a83e703da3b141f78ec7192e0fb47608c9b041a0f2c1e485f10bde1a3c84e8123026e36c407480eb010e022436d85351d7e048437c8ec90ea607845468a870e8219344128ec3103214cc40145358796380c2f886db0bde1a3c3788c971936327464c820d08de38047648355042e08640ab815302ea0ca4275829704ce3e5c3e98ea7103214d4401c8030cc9380675b851507be3804753864d20c63b0a5c9c75320951f0e15983c7840e179c5c941ed878e0ad41f683e7079607b479090291e5907b615a83e7078e3ad41a683ef041a1f0c15a83e7078e3ad41f783cb2136048c09b902919be336c0f68dd0a1370ad41f383ef078e426c84ec20d040e40e23dfc7ef0f7d426e1e590291e4d3ad61e58e33205238b2028c19d00a1341e2268aa2878f0ad41e384eb1d6a14541f3820d1a0e426a75ac3ed07ce08347178d07821e0d34681c21702ae078c0919038878f0ad41e38d0307da0f9c1e58f3121323cb2681c3ef07ce0834237909b069a340c3e1ccf319ee085c0f187c32071) (ReplayFast.packedGroup 6 0x4816204916ea327176c8c983dc9d4f3a9c7d5520388de138a900c3db0c1d47fe01e8fa4a227145488950eb884643aa8fec47501f947ee08591f988c612328fbc6b70b8945b630a860f0dc245b2892c551224947ce8f983f2a3eb177c2ee841d082e1a0a8f9c02f073e112c02551f18a120fca8f7c409193147b638f84b0a3d7452c25251e98a4a0eba8f2c515096d477e1bf8ff0a3a715ec14251d18bb619028e2c40f1eed46fe354825ca36f179c8ae51a7800601328d2c81b0e0d460606880ae8bd711e42f5515f88f211dc64c5135853e02ba86dc543070d416e82d8ff29ebb0ee48c04f5b8a0a0552762c03b075e3d6c1d64ec3851e1b0a760c4b709661a8c37086829d7f1bac1a0875e9d4f0cfc07e4e598fae1c1a701c12302a936c664c82c90ddd2c0e58183569a9b01142c283aa993b11fc23e8c998a9a155434145eb8bd60f723e1ce03193232746a680350f860dfc0118e590202040c0888db11d7e023c76480210e6e3a9c09b8133026a3d741d683af0876062420c828501be02aa72ccd4d00461f0c1bf80351c06326464e91351d7e477c72c8ec51d4e3d741d690db011e00840ad8f811d86203c8db807f214210dc7608411223d436e7628ea7226a3afc7018db12127118c763c41120b93b1689a8ebf1c061f0c6a6802306fe00d41da83af0ac6424c047802102b614148d390db1d8a3b0c825880f236e3b1c8d2807f0ba23b040f1862787e2189a849cd4d0f860ed489a8ebf23be04848d39092a26b35343e1837f1d923a9c89a8db108ea3e347ca8ec4a26b353401a87c31d923a9c7ae83ad084e380c1bb837f22363b0c8258ec721d23b147c6845b08de44d476083cb09f2474a874c54323213d763e1915f1a993b261da90c08f8735347018c9d0f86040408181111b623afc04784750e6e03f409b8eb11d4e3e5476283e31eba147438f917f09713ac6011841f20fe02ac05886a901be09723e1ceb10f863a9c76491d1011e3534011837908ea046c07d91c501a243a41c44ec99b62474470191df1cb2446c7618379193232747ca838907163b1429885e107c646fc76383ef23d23e3482991e5227e194c764836f06aa242a8f4ce0308b611bc760812909f2479e21584caa3cb0f8c2f08e591c06326464e8f8d20a644fc32985bb1d920dbc288835502b2114c48c51bf8bc2081c323863f0ae244fa8dac3e30c1d461e09d90388f87380c8ef8e591a9a008c7588379006a0df43e1808f0042056c8df8ebf0a0a436c76183b9230246dc762808700fe081c0e58ec701fe174422d83cea1b7477c72c819f02d614c429e8ec507c217841cc90db22b51f0e70191df1cb235340118eb106f236c48f28ebf0242118c282848d0816461c1c9839707c214c47628087236a0f3c07481230f85461e2058d4d07723b0c0cf91871d8e15948b884450b31461e6a68023006a179c103807b230e018c05551e586fa380c8ef8e591a9a0f7c860907f077214c4761819f02d6000c00390d5235e3b1c8368ec0a3c709540b451e1819610fa8efcd4d010300d404051b79a9a00d464c8c9d026604d48db91dda15a034403750ad835a42b28edc6a10ab147662378f8ca3af0fc41e751d588d2474e09484caa18f01e4863807aa3a345e475f51cf819e42828e6c20904160a128e5c41922dd42860ff90a0a393111c0aa51c7827204ec14250c78686431a203c4070879447e279911e810302047bf51bf88ea107c08d808f1f5602ac06891c4a2b3046c04780fc9a9b380c6a680d722b23afc0888505213605547588123237301048dc51599c0635348df8ea71f2a3b148ac80d71932327484d874100a60e2c88d8eb1005206742988ec3075e39642b986550bc244fa8e2ce03024604dc0aa84f91d81470e0588133231146fe86091599c0646fc1bf91c31d4e3e5476291c5020645628e2ce031a9a470c7538f951d8a0f8c8df804101ae3fcc2058053033a39640f9807f02460554275851109f23b24760871f08de12c28e1cd4d1c06035c8df83b31d8647060d08052a37f3534701909b1d6110ce2198408a37b02448ddc431081146e6805807f03e6020a8dbce03024604dc0aa84f31d8146d60428007016246ce12a816ea0ef021483b51b184d604f28d7c129235b11a407451ab807a00fc14250b3826a42ca8d4d16f07b9469e01d8e030a0a326464e83e1004a43341c985550816441c2468ec108b60eb4218916f22b5469664c8c9d08f60eb41d780ff086e06241638284a347147c4f0517986f245e28d0c0df0071467e0af8284a33b19042cd8644a3371d4c28f519986fe3e2a847c11b211d465e0228284a32b19543075193870644fa8c8c5d10bdd457e1db915ea31f0f8c3928421097146361da8027083e462e05580b1017e462615080e0a30f006c042808f03ae36c4159918588c6042c076518382c614ba8a6c69f229946061f08551219945fe2058ff2a2fb10ac8b8517b83de07428bcc411071145de05486ab015545d637282caa2e70a7c12e517187de15941ce516f8bbe45b62ee8682a2d702a486e80aaa2d31c7c30851678ac618fa8b2c20300fd458e85886830bbe0f728b0c55120fd457e88d8ec2a2bb081c0eb515b86fa0f841ee50d587de43528accf8d08ea36c28abc1a11f09455623f82c901f9454e0ed860ea2a33e24307514f8bb6191c868514d8546))) (q (q (ReplayFast.packedGroup 6 0x85a9c9c72b26ed4e462f0872b0c254e3e2f08610a71b0b0491a80f8a7170924122853f02dd4e1e0859386a71307d495e53878496091c8904fe19fc218f239bc3ad00460dfc04784750e6e03f401080cb067e4b640c4880f05094e1629285a11ec54e0e124824502dd40b608d902ca7030ed4866502584920914812537f849209140b45379848e09140879378a6fb1e54800537b88e632629bcc34d05c54ad61f392b4a6ef11d408e84b8a6eb178415f81d2a6e713e421583ed09954dc615786cea6df0054055536d87ce0fca9b5c3eb24fd4da600f81d0a6cf10448835365812e0082706d3651c1946d62f091b4a6830fa49a05365a08a1f0a9b1c45d091d4d86232935f8f6a2054384506f870241ba9aec1a5207d4d6e35290fca6b30f241f951478d3a1b2a7f8d147009112561be8417092a3fc29abc5e716214d5640c87c2a6a70de422e83ed079d4d4631f8643068e17949a7c4d90ec1430e01390c2a69b0f9c918534b87c241829a4c02f20d54d1e2f081d0a68b00941da8392a68701fc376c0f70dd94d0627e83f2a67f13cc22e84caa67b023c07f533b880210e28ebc45d23ad4ce68d3920aa66f28f475a47e3865a1b7415c87e30e854cd604780f8a0d70fb483553338aba0f842ac50638db61c226cbd0631b2d4cc63448595265f0a64361532d8fb63ee2995c69304ad4ca67e88358963f16f458f5327853a4c96352825ca6471e5c1548f82a643129c28f531f8f9a095a98ec6db1ff94c6e1a28762a6331db498bc6d70e894c5634d8b00a6271b743a242a38d3e0a8c36853118cae4c3e3908610a61b1cac308530b89d60fda984c37f07024a32983c84300414c163bf8f8281930d0c035806d0192037c0c08284a6071a74580530185560a1297fc42b15014bf6183836ea3cf11748f352fb842a0a4410b52f980d616fc03447298e521a0a51ac11914694bde0208020a5eb12dc25983dd0e521c5c20c906ea5e70dfc83652f187b21912891c2b322454bbe1a690baa5db0aac0db52eb8106486a7e2cfc5178d4ba677192e7a08a3862972c5e70c894b8e01d806ca3471bf48d152e187b2008296fc42b13ad4b760fe921aa5b7127c05852d9802e15841d752d780760eba96ac5250b054b4e0e7801b01f94b4619181eaa59f044c5e652cd82323902965c08d01ba02ba927c4ef249d05e61fa817907f53bde1f583e91ded48061e99200a59300941cb52c78e064b162e885f0a587091c19587d88adf05dc290856e962307f458852c1808215f41d752bf87d60fda95ec2c103a541e623f82c520f14aee2ed83e32422428c1ee52b9822613cc22e90bca56f0ee486645f987c60f6c2fc84b8a56b00bc1d0529d86aa4a72959c54d0aaa42c425852b1819610ea957c111091d025604a8408a55b3d7c14292ab86c208fa954c7210c1947b6237851523d9273e80584d7139d4a9e088848ca32f010c8cb52a58d3e0a8c12e43f98a1a0fe2951c02f00954a8600d8011015d4a7e28884f71c894a76288815880e70fa4039529b844a074294cc339027a09bc1b6529786fe0f7294ac5211eed4a4e1fd87c2a52301041d6528f854e0db2946c0c308794a2e13d826b01c14a260b382eaa0f341e407e5287833a014a942c3df07314a0e118836ea5030f9c93fc50f07e549f61ef927b804a0e6293cc3df072149de39587290aad49d608f80aca4e7127c351872ca4e313641a38762a4df0ebc21e40a38d5e0a6c05b87b88133028c04c8020a4db019c2df83c2967310ec4024b2f965e2ce453b82cf14f52ce659782d105aa2cc2597ca79165e0b6c59c4db38e3636ca59ed26d168a2cd41678b3ca4db49b459c82d7166149b616982dd165d34666618f951a3149ae39184b4a4d3067c59352678a9615c48c152658c924852931c1951eed49862a490b0a4bf031c010525d84a2058c858525b9daa2064770525986860cfc80952578dae486438492558fae2092929c5871611494627a924f87d20fe2761c68d1d8549362c98ad497c71f6c40a4bd78d761ae431e4bd380860eba5e7c163145f07840ea4805945e20145e7844b088e2f5a5e7cbd308a22f8a402c453100a11345e7524b807201ba924c3930abd2f065868bc10b2a2f22923c5d107d60f3a3e3c7530f8d4916085846301d1490e3818463091d12ee7f983f3081613ac25ac4b507a612ea920c3db01ee075a163c2c705921d7a064c0c9017e01aa91fc025076a3b1291ec5e103a948ee1f692398856475291bc0df04b202a291ac01b03a948ce017839ea46314041f94a35811e0b0407e46158b8228d2306c60d07aa1852917c633031a1612371c6df09aa3e9a0c3c021204e061c14246e18dc21b8c1ee522d855e0382915c3310e8548a62c78802a44f0edc01d904aa44b0df41ef83dc96273ecc5898396a4471b747fe5221866a3ad290fc69109121c2290ec30306d9486e020807aa4331b5c3a14fb79c261be470c47818f020d1431a8fb6a42f1a943728eb504d609725e3c76d064e0d625e1c6690cda135421d827b0ec12efe3188762961f0c941ac462d8c5a1d7a585c0f105952c265df8b0f1616163c5844bbf978616542c98bbe97872f1c2c88bc2a42b176c30852138dbe1d82833c45d20cd484623783dca41f192c31f520d87d60fd2905c53d02d548263a98642a40f00bc86a4765868e1d922b6d0fb0ad9) (ReplayFast.packedGroup 6 0x4f9602580291ddd4f8e8c18682a7c3023c09e53df840e40ac956807ea7bb42840e841bfa00a02c405582a1037d4f6e0149094a3cb11bc8f253d98aee0ec29ebc51509614f5699888118ff620429e9c44725454f463ee87f9100d4f3e0aa808523014f3635c86bb040e4b929e5c45d26e503be00d808501dd4e761a68105273a11440a953c98856251a9e3c44d128d4f161f383e91ce54f0e129824d015d4f0601180dd011a02aa9dfc03520314ef63918515096943ee9b9842b08ce43ea9ddc0df04b249d29dcc279027943ee1ce839f00620e2c7f988030d2a103c87d53b7823203f207ac0bf0509033e06e808d019d031606280f4a76b04a49ce53b3a16640b29d7c463020e3b1a8e9c3b7101e474c1d753a9a1424242877c12321dd27664ec8063146d4e760828bcca73704ec1059090a71b1d4c81550a5826e429407f5023a00a0082077d02301dd4e1e2319386a717078c90d5387820e12329c1c20b027601fa846c15f21194dfe1aa84ff02ad4de60089012a6b311d425c5187850a42848c3533d88f64cf28b1cec107b9456608e84b4a2ab0b0409e51538246424207ac33f01ea04f2864c3550431431e08781568557176c155502588ea4562685c50b194b0d440ab4ca3821e04547164c9fa67a0482643c4630216123a640c3d307b6184263ac03f218d31b635d86bd00820ec22fcc3e30c1a17e43094c6987d60fe2630c3eb07d23d0a620c3eb07ce35aa61ec3e707d23592615c5e122a5309e1f583e71c5130860ef930c981f0f8c8b14c098222447a600c3e30c160f6c25847c187de48ca18dc65703fa176c83942e588d20f3a132c46308ba374a131c469025203aa125c5e103e6074a124d359091d090e2f081f32579069e126824f063503b6129824f01f900ce6368263270e00cc07681a70e3e1bc4123824526f20b941a78c68834f00cc076871f1c1a40bc62040ed80660f8c12382450bc24e0c9c585310c1603b40d3937905c631841a7865318d1069e6208ca50ca640bc70640ed81da40940d383770492092c00580290066090c080939b04ca4de46008c2108ea023c8c7802321924554837802084cb04046208c2b26823904651426381da31b4131803301da076c613426383b631e212fc5e10c15069e6079379181100ce0198c6d270e083464f403381da00cc0ed8d0a806703b4640938d18f230f49d58c750066011c041924f201604dc643403386ee0924125800b04ca098c01987c104be098c9c581a726fd4e360ed80eca55b048c39c84ce9a3704dc03c821b00fd32060ed8c8098db07740764c5d823e12e261ac475146905b623f914081db3e249568c3502da4e340b6824b048e309c62e8c2b26f230849cd80ed07920fd2615c24b048e3104615939b1a3531760b68c2702363904636937924a23172636cc412682328a613c24b048e31b461e810f273a346c613539d987a4d046439391826e40b2956cc3502da4ab49c6cc79270f1f0c9bc8c4ca55b05b461a8c9f9046327a8fbc5e12719342e6139387190130d661a83e3272130d661a8cdb189a4e1c0888c2d0232390467184f308ba123c3788a3518cb0f4c62ac3db0c2530d6411824b048e31546858c3518ca346e07683c924fd342e08c8e412682342a64fcc9f19024de462a4d1387d648c261dc6bd01960a12601c72124252a5e35d91f6855715dc9d4416d82da192c601939d2236346a0b6cc0302da4e2c630416d82da300c2f081f303a2058c00b81d3048a0e14155823f1876157433486a10d5218441f18a9698770914307860d07c61b949938a9780fe4ab45858a96855705b460185e103e607440af8011002e006c0e98081037a0a7c1558f890c1a1b9403f8b0b015105b660180811876302463081a10a7e05b261dc1f30bc24af40e98c3b047e0bcc654cf890c1930ee0c98c3b048a183c30683e318ca4eca601c5e103e6074400b86551952074c6898c03047e3e24122860f0c1a0f8c372932700fe2c2c54b92ad1882045462a52ad821e044464f4d13989a4ab43e14c038326300c61dc53102d9300e61d83eb03e6195465485e103a2005c0e982430c1e18341f186e500fe0cfc16581331ebe30048f88c02995317840e992bd1a2614c4654823f032605b2654c24505e60bc41768611152e0f8c6544d13848a183c30683e305f20bfc54b8ca998ca30849c38c5498cb04440818c3482db0924122816c987719542f082431876344c6328ca9255b043c9d74d1383e607440af801703a62f5c815807f1ed60d1c09b81331f8e3d7c7d2823e987719540f985e104864af49568c3b270e4c3468952ad83e64dd432a85e103a2057c00b81d327522f5c815807f255a04e47e3872106ca18342d0823ea7670bfc17c8a96a7631a842ae53af848e09149c182e90a621bc430640f387b603ca9d6c3ed23a946368c690c0a7570f9c8f85237804648da90ec29d24394ea60fe920ea23b010c88e408b8496022a9bac1dd26e94e9e19c928ea597008c9655319864e4c62989c32d262515be2c8856ea4cf17a4933521785f2485a9d2c0c32459488e1969222900f16444035327860a4c9a8c1c5e923054e8e0618f1ca00b1af48024fe78d363f9a9d0c1dd273f1cac1f185e11f12184a986c3e326194e769c5920d19d54e6e081810918814e661bf91d8a72f1c7c1f184b6a32b14c48ca539586aa)) (q (ReplayFast.packedGroup 6 0x1ce43d3549f88f604dc27150d98cae4362a4dc6f109254f9638f8c00a7af0f8c9f2539f8a62443a9bdc47126f5436638f860ca12b11bc9eb422180fe088403c505b8e9e1a0a585c5e122b51f0615980fe8487526ca4f87c104864254585908920b5133e27984cea0b7077c017911b1e4619541258b67003600441c585310c1a0bfc82d4b0b805e446c1c58531213638c432a81f304962d9c0ed801b002e0044306807f0dca2c2c82d5095a1123c92267c129099d090e0408d331aea35bc08890d903be07cc1258b6704860acc00b8d27212a43b286cc0811a6635bc08883ef0736185c88d8d730caa07cc1258b6703b6005c0af81630b1618641c585310c1a01fc37881371e8e35c230cc2b31a6635bc0888d2702423dac86c8a850c322a323e0d49b273e0de43e08388a73f526ca4f80811a6635d4a54939f0f8552a6040810f223635cc32a83e30102092c0ed85e105661844378871f05ce0d446bc54a7826e4cf2a52c1df0485528e04793b6a943118c0838eb6a93f3e54a4dd49b1c215276945928ea9370204a4cd09b1aa5380e2758e02a5a711d408e92d2a92f0df401290268497076c12554958ba23dcaa49c5410a6e4d7aa48c6c117d9523e29e8af496b323040b388ca95e72ccc579816716b152362158be0a917030c21f53b18a3a2fc25b3c1f322912d8e1c183d107b218449d8860e95eb2d8c57a859316cd5226308860d0bba1572a43c4f9247537860888de0a90b12840574fe38cda3f8aa41c103022237429fac46f07c614549fa548181960ec27bbc5391eed51fe05f813ca42f1b9490b8eb505fe02a2a1ad11b1c954f9639593e4a7eb1c7c9fa47298e2e1ca2a0fc6b70d76199c33994349fdb07640e84fc18ce23f02694c2dd15152f267f68111020634a25e2cbc9178a164c586505786a2415a6dbd41f1b6e043c6d2547d861a02baa3dc2b322414b4e16092d2a8f342247915477a54a02ba398c6990e614e7e0ef939ea8eb076c308547380464f040588253050945b60ef860d0e4e45b2a38c6fd20cd47ce1f391f2a553077c954546f87b612e2a36c15f03ad37860818de0a8d714c461554699c7a042c6d2546781624d6c055546585f202c2a31c3b7075907c60f89374a8c30f8c615545f8e560f8c3094fed9fda34d28d0c72b0bf101c6011806d234201c2a2ec659258e3ca2a2dc70f0f590d9e1b3823e9f5704647d55459826e01e2a2bc5e71f3151560ec944aa8a73e0c367869d097150261269408a8a307d4809544f8ea641260fa9048944f289c85f544d85e202a2a25ca3507b64af2a24c1f321215106a2090bea88f1b248e354458f2a4532a21c50f1a7951060fe90132056076437582caa87f093c12881d6a87b1bec962543b8aee442c5e9863d1fc210ec33c8760a8731be496251838afa460aa1bc1d9217d50d62af85c8a86719e439654318ae6460aa17c6b90c8550b612c8284a857006c00880b0a85340b46ec448b879a122a825c6b70d721eba0fdc6590aee412c5e981fb1ebd412e32c904aa84f14c42f9542582da03fa971c3b725c5412e2bb904b0b962f4c02286c9050a07ee0fd87550c85508e2e685cb0a4a157a9abc57726ad50860888eb6a83b040c094937ea2cf081c8b34eb78df23ada9e7d41302524f3a9fad17f09614f9623a811d096d4d6608d935899a331b4668450d8a1a4f4e7ca8dfb9d0641146fd5187893e0c5a29fcf6b078d1436286853f230e3e546ba93a981ae4a1a944c0290e81461e28693f48f834f4c3e0453f8a7e0e2a87dc11f27811cde09193a88a7f00d428693e50a8633cc67b8cf519f214fc2a285391e661cdc30b92271e0a3fcc844840b081e3c9494487c3023e4eec9e091cd00fe048c87d8f2d02760a14856908c8e6f3fcc2a1850d27ca3ce429f8f330a72151467c8cf5006a102c208840f1e4a4a243e1811f27764f048509039230e3c141db83af075a474c39b84270276375c79684f926e70fc48ea518788164eec67c8cf5023e4f048509039006a0fbc9b981ad2766461c6eb8f2d09f248e29b9c123283a3cb427c842b26e64eb422d8a351bad50760918cf919ea428409b91871bae057c0c881030ac60e748e4c44323914a2667b8cf3021e0d34a0e8123205a375c09281272072078c108819b02ce065494487d905c61b6c332541d869a054c2288bcca7cb150c7195363824604a48168dc4a2a7040c0aa50fb87da43ea7a3c4f326c53b3639191588a1b3e542864de9823612d2286cff30a1a41149068e4f07f65074228922701064f9469d450d9f2a50747f9838b0a1a104429f8e4b1e8e4d047a68ecd272237a2766cecd1c964834a10939d040e454aa10d0451c9d507e08481031c154ef608f93bc8a1b102c1fd84eb082241142868e3d1ca249ae08f926aa83b411440c8e26a19f020c86753e1811a4f829b0d1d726c1506e23283cea8330fb41725417a1664242a0ac35502b1119e2ec8467079d504e08191aea8231a842af540f88da11ac9af540da236362aa05c8191ad1502614e82849ea348341fa83e91ea1501e00380e8a80b0964056540387e20b92a00c12320154ffe21e84e8a7fb15942cb47eb8fd60d629fdc31d03860c5a9fcc33706d54fde38185f4a7eb3e5471953f38ba2475a9f8c34f1c6d4fbe091902ca7db17441f783cea7d71e941b753e9885624829f3c33b0ec5) (q (ReplayFast.packedGroup 6 0xdfc02440f381ae4702024d29125b2408a002d36b0009002632c8437086215cc2bd8db2800b174405d8005037e002405d8005010235846658cc9199e333410682430f864b346e2810301e652d477f943901ae42ec28281550246049c09281f300fe00a40248291032e2c0a121c0811ac21744087943d1e1203cc1218eff0e0617cc06b850502aa321c0918dc5267a0acc81f816705d1090e20f907f07be11bc28a82218a62443c2584009817600142e880f3001206fe7b98f02801302ec78086170fde332c66785d1037e1f0ca5a8eff022211741e780092872371478481190cb2221a0dfcf010102358408792b91dfe4d8c75e40058ba202046368005182a14cc0df92cd1a4e040c7ca8d53073e35bc28282211ee635ca110c081259a349c6368c15073e35bc231802700820ecc94883af086e15eca1c8c87091a35e4378840b0cb20d943ab839709aa16743d441bf8a66174430b80811ae20fc41218027044206fc6b781110a32115c279804106fe023c08c8021158e15844f983b10246109c99f42218102305463683b3296a4a446b784270442515469345338ba202043e18f951aa6293429944578012349a121c08104850e7e20f907f07be047c23791bd244a12e42938728837f009c020837f083e41fc08f81bf076215847cf42c58a62102c1cb4009a80600248d7422189e647520b2c08f058a4eda002c39f14a200140b28459044213ac80a422194a2520c2e8822108ae2d2c4f94457a9064202110cf7328310596528837f0082009c8138c6d0ba20ecc94883af086e15ec0b2851f09ae135432c8fa5212208840fc82850d9217349cf87a882cb1164a41804107660ebc2b9857b252210c421b842706fe009c81385d102ca304c32c859b182e0e5c20590990be2035c22b877702b1426679491f91bb5304ea418c6d1826305c840c9dd01ae05545ae8123206b086c8484c178a22305a0b2c5d10f8650f4a2e816498270d94388875682cb520c3e18165182e3ca49218dda82cb01041d983af0af64a4421b837f204e31b42f68fa50eae1bc42f98531072e0e5458283d30e9e304c2724005873e29440b285d11ee63c8c79591d7000a1d020b2c39f14a24b4c28c8165202b520c8f74b4b82463aea0b2d4550f86185ca1e945d295e0dfc020802707660ebc2bd9291204e48e40b24a518ba22936840907e942f11a4a0983f121ad0e7e1cf8f951dba138e06b81112385116609b9448873f17441cf8f951ee63b821cfcb4b272252dc08180410ba20e7c7ca80d7207e138c1d88427142e1964773851102b211643bb85f0942f01041d88437032632cc0409391296e040c2e890991dce40d413681f701c2424450b8a4d09be188452844e3996611bc63685d1074e16942bd90991dce145480a813909c54266288943d02aa1f0c091811f2016424410d8a86a02b14547d290150ead40d602083b1086e14546368fa50eae1bc481a94270b8940d663686c90efe471c81a47578f621eb4364875705090e7e0408b4b272252dc081804118da174494883af086e10c42bd85731f2a035c1cf86591dce14440aa812313e751ec805439f873e1f0c08f89f3200e4e9484085cc873f32cc84c85f11dce1bc428a8fa5073d36ce7d285151b661a0c3a7945a96972d2ca5b8103295952de7ca8dbaa95b17447ca8edf295a36ea5a5d4b7021e2d2aa5bd02d02463e54a59cebd1dbd3e7e8968f9f004209e49f09090a95b52b4a0154af9e524ae479854ad86ee00248d78dbaa8f708a484854478e5212c2a0cc5051e454b4e27c85051e4114ae2958584a473032ca2451c38a0a470a8f7c0d7238739040aa505b8d521a0a720c1232891305e2828f2882cb01046368fa502ca1b2489887af03f20d1c8484c13a88e1eba5a5c7c30c3307cc0ec92d288c3048c75e439f8f5a36cc82d42439f2a354a0b2d0b3050a07e403f40f39f2a3b3a05dc00b010202ec8f78d32817702ec40c800b22ae38c205dc8190486002c1bc8081189e314c0f991151c6603cc3e181d9295a38b405d93ec81e71744017837901e638b4651870327da4d4c2f9845b08c638bc6ce808f026e03fc15982e902ce0132079c5d118a6313c0138379083e41fc1ef85310a96154c85880f31b3a17cc3789419096238bc28a943d1c6d03ce047902d0236470c84740bb88ba118c71792cd1b39002e906800a8117116c8ad400b8486426c1cd86170102022c6b994af1ade04440058d7507c2430c96a80811ade159486a91710002109c05d87c303be2a1408c824b28f6349a05dc081182a30641f782cd03b6092c5b38b4b150a186400d838f01e5002e088800a8117020484d8243017635bc088800b222a35d2005c0811826305c1f783790ba24fb49a9845b08be11842318d711a4e023c7208137023203fc3e182b30e0607cc2f982e900fe150429b816500521994005808b073d02ee040909b182a3064121841f20fe0f7c29885510a96154c6ba90b103e602eca5987c2817717441f7943d0be635e437884b126b213ac28a8d27247235c2045c0bb0115090e9068242a4c3153c93051ef87de0fd2079c55501e60b248f7545583e65152a5ac1f329670764a5654b1820636f2a57c39b01024032a56c027023e430420f907f07be16c42a585530b7242c411f84b9060a1ca404880b0a28b0df408f9145218152ae09b807ea953) (ReplayFast.packedGroup 6 0x293474f4d4b9bfa430486983b91cf6426c6a551f99ffa3a64743837d137a483475151f787c24d123abc0270ead47b67ca8ea09ffb49447434c0da51651fa5a2c7db18192cd639989e09663082c03f447f88fe11f486242db85b62d141708b3085b70b7c16d8b3497c71b6c3838be31ff9474e14f9324a25b168c9174fd5849a0a7c1424fad8b3e44b2758c68d1faa3b0a6d9ceb11f5a36cc5d951c384da09fc0704c1787c2305a8e0c025076a00ec0374eb18e723ac2664c3df19912c3e1498b0e96c70df45b14a27840e289a846c201211946f60ee91f69d8b26fc7624c578552315a753c08f1d4d30361968c0ca34f11dc8de5083894648fa067c657255100de01b80cea103179c84044078196420a063c0c7080d313e0768c4e99eb03b467a449d823e4bd224ac49d0929464e1f19192a2870df48a14ec187b63b028ccc6e707b9461e8d3816aa29f06747f84e0b8f864114705513b8076474a313c5d10c4d443e1bc93ec8a93081c09b8c6a837f15240df41fb876607ea703c7c307f6143c70351098f8a42e48ff510583c61d22873d01b001a1d5a86bc67d0ab142ee31e8fe1214542961aa8e0ca1333bbc2f38207002e00641ee807d0dda404a5e9cbd32251420e26b9128a10307649c45023a29a02a280ac2f103a93f2631a83450ebd3e7e00b801100d93ac67d68eb11b671dc46d94eb18ed22ec26d9c77717fd1a0613b86810875347610f82a527f1088e111913a99a711d408d84b28c6f18dc0c6852a82cb11fc0b24ccd811e4632664c025011e046c20f8eb118bf317c9bb4caba37e182a653c6450c7e1d4c3314ca18bc217a62f48558992304dc2724c8f86fe0df41dd883a991b420c60949c98a3e0dbc4e44c89a2060f34a104c83a70244249a24c7789f24ed2637c3e323d931ae01a807e98cf0624296858698c7439c2f94c5f823e023ca32902498af1e842d786cc98930aa434d87a30d9d2c3e0a28b0e98871acc29093d0987f1a04337842485ab27c450e82d51435030605f80c100f130a680889d713be11144e94c1b840e453a60bcc992701304e1be83df2421304603d834300f1303636e82b889a7134c1ee4c0b87c61c7c9324b4b8a165052581c69d0d9d29367b983cb07e9273602083ae937f0944129837f25ed26f62ed83e3242126ee040850c8eaf0f842a883b3072910462f0943e81db1d5c076820d0822020c90d920d103226446694411932203b410684110a1a128c4dd8c448eaf03b410684110a1a1d5c2518c45040e26ee9b58cc48eaf03b40f18215033a302c103936b0ead2646128824f236d10464c68410931f017c02b8020930b0f842a8860a882310440768251049e17840eb81e3130a1d2465393951c1a263c650850907ee0fac1038caa931f1c7c1f186530c1614c42a8838b192526160768411069a2612208c411131b07744c3c251049e48f2208c411188a26344c3882318ad261e13482772182107c9e180e100b2525a208c0ed1886261c1a78c6b1fe649442088c5f27ea315a4c6c98d001a3bbc9068c66931b03b410680230105261e076898584a2093c2f08eb903ad260e47882cf1205260606b897a92fb0d3446141438286051c09f8aa48287287c0a189ec8eaf067460d4491879a12420d3c11f034d18b6128824f03b648f2076c0ed0c5a1d5c62282511f2a2d9c631475784a2093c4be80410ead25f61be825104a6221a3abcc4901765144633462d81da0944129875706fa18b40208887804e0082316c8870cea18b2443c37d004e4a2481341a78e56069a3abc0ed0eae143c128824f07e60faca288cc48eaf093c1288f9528a21d5a3ffc3e323311d5e128920d16ce347233ac251049e5142316c0811836002c608449b83fa176c907438984a2094c1bf910481db0e2464483e9261603b21c4cc3f0712320c24d804106fe409c1c48c83004e4224638445786fe00ec22b459b88f64292251c035292d126e9d58c76871303b41398269049a094c28a837119220e2424d80d100465214054449b81da13ac61f824f204a30a424d8c6f06a204140ac449b84ea09cc1348675049e093408f918728e50e2613480ed0a2a19bc3678c9104e60dc42378c3f0cf609dc60680e101ae020c416897d13061ddc3b88985130e2604251862c81db30fc1c4849b0a1e09cc1348369187e03b418389b481db265c0888103190603b461445338b1a1972257c111132d126e61f8389093631bc25785331906142408889970b36278418989b48b3709344de8289049e2704641867b0cde09cc134859b0ffe1d9c37c87770eda32344ee89df13c61b34323875e8b371a4c7e44533987e0e2424d8c6f049e093428785330de2047c18b453393c21c8c8178c90895f143c4e4449b987e0e24127824d021e14cc2cd89bf1376272441c82d70a2614244e68c9119061c7c257849b191a4b148218c8e8b3730fc1c4850f049e09344e082cf137914ce127824d131e2634167899087130e246418c3f04a2094c0418035275631dc1bf802300410e26299827504e609a433a824d010600d4a4b8c7106ee0e24205811f28e503b623a80ec8a6730fc2878c6f04e609a41b4859b122214ca2cdc251049e094c2cd88fd0106008c01a80208b37093416788ed0a67020c01a84578046409a174c0ab054202c2121c6ed212106fe2a78c0e824f040c6e340498082))))) (q (q (q (ReplayFast.packedGroup 6 0x29be0858fce94db0cdc9ba417f82120c14180817f0c1a0bb41138e9094c70a0463a49d5a962384a0bfc0a513aa0a8408483050602183413c837101060c0c8d0817f00c60a0412680390ca61e846328a6b05da2994a518b09075e29f47e7810b1baa4d346e549d582120c141808a6b0542028404b803f14c5267e4cf89d494c709e41408a6294d70f441ec861294c7061c03d4a5b830e074a4d2c3e10731139e4d28c5509c906062738c2882ff0424180818102fe0bb40e7412f8f4a0dc2084c109054204bc13c836893b7113c42642bb86560aea4c4c4c306664c5a2c2c2d920c504be097858d054604bc08485850b1a0a840dc487b90f600822c2c12f013a276c08490ff0b0a26244cec063010526664cc8a6f0b1e29c24ccc5930b2a2b3a0fbc03500ed04be9ad92a5133a02744ed8ab1014a04bc547899903ee2b22097d2a5014a2b145588ddf1b6a0c7c19c89db013a0a8456f899d14c6042412e81e106de1a143d38653037212d454c8a8f14da2a4452d8abf157604bc5354a6d94be2b24536812f15992a462418e3b0a1e3c8a547cabd1596113c56e4a63951e2a442278a95152629863d0914c933b02744ed8db50672377c5588109158a4fac1b787670f462a4c15080a5063e46fc56c8a63153a29845698ab715a226740978a6f1cf6019c5564a63863e2b643478ad7153e298c56d812f14e639ec030899a825f1b6c123812e95bf02944ed809d021229fc56f8a89089e2a0c9f58a86977301840704adf950e1e841b7499d8d161a4456e49998eea1dac56f412f82ea1ac414c932f10121f6c7fc87d1057a04bc98b4989933226742ca8988976b163492945858b0a2ab2534c3392669276e6da8339158a040499a89db02120dbc3ce87a51bbe2b1405282a10202365c086904f237e44e24edc1011b6a0ce456280a505424cd45348d9693af13d480f49d393a612142448bbc93a72ed42438bb8933f04044e9899e934b0f4c27249a193ae276c4d284bf134137766ee8e0693b7130426189da9b6b0a846da4ddf85420cdc6dacdb52811199e19c813c83ef1da4566410985420974333809701420424562824d03ee3e940708059154307bc0af92e103ad07de08485f90542097433381f72812020494541f7a74e07da54dca6515612a6654c8aa1089e2a6a6dac66704b929a699284b493271e844004109854209740848667132608cc11e809d158a0a841268a7d14d231d4a044993814a1a94084822704662b1404e822b83a604361ea946e821308ac56282a121fa1a7c354809d021a409455781090b9a06cc070435fa1561f0a086d0fd0d52027404b869f04562b141af8237046208942e68a7d021a03f41ed81d286bf027487e8667158a0a84126899306be36d40704993a51e29a44c94db5835e01c24ebc9e313ae131c4d14b6f8d9e4c8c3d184b4821304246da810f1b45042608481031c112ace5598eaf1c152ace37e86fb1dd92aae5548ab309062aaa086c10d1c1236d40838eca821b2dbc6d1810d1c752dbe08981051bbd2d363088c8124092cee02c80e095eb12e428f440988121bbc3414ab18d720ceca044a85866e1aec0c6940894d30ce499a8d968bf3018c7b4458594d21654558422b854209743338ac516de5024150858d0b0a08e411581bd00ce2d322c2c09d012e0ce407c833b054209743359327254a46fc2c680a50bf2161482482331ee917e6593823315ea2cec54285f90a7a382a2fcc5f91b2d2a16544858f15092dbe150809701424a948df8ac51d46060c5328b270466089c81b82a1237e4a945628ea302be37ba59dcb3b0b1e165457b4b3b96de2a2416c8b3a94cb06245324ea3803e0f64751821f03ad3a8e00f80191d4606441138b269d4706345fac3d9003e075a593cb271eca2fd2562c33505422b141b44e5d8912121c49a4ac5854202040704a65831e37ba4e9c489090e274a52eca5d14ca2b042638acc94cb130c2608ac494bb297c52e84bf14c907de01f81f700ed396e221883e93ab267c4cb84831329267e4cf89d5090a278272bca831516120c53f4def81424d920c1c1831d4536ae69f8dee936707844d94d3f8f86143c69f936d1cad34fe72e8e070f86143c72d8e551ffa402c8418123026e34fc6d5900981ae454a72ed3410f85396e8048e5b0f86397493f5009a0121f0a7fec7c31ffa208c72d51ff8a061be464350678df2419a8fccc9920fd47b637892c49ffb3ff43e14e5d87d60f9c1f48e5d1cae381c1bf89bd0a193ff68f68e551032395c7fe8deea3db430404183b51032395a8d4c71f0a3946369f0918c9ffb1f0c1bf850d241a4d0470389bd1cb91b2e3658f9d0d32182a035c035217201ac0368c1101824c027bac1f50a693a8e0bf802096471b9c3ae41e9964607a274cc68d1d86396672c880a9d2317840e94e878a8614f47754bf386fa0f025d1c6691ee92e165c282cf1751294e26b91e0947719f433584249463294c518844514752e7605f84d902792e5e5d18b9708862e72593cbf3164e163c5944bf38b2a164c5f943a9a00a00841d480cd087d39ee13c826b036d39b61be915f235137f68af92009a973a446a58e6d1bfa0f8c8f64dfd9bfa3a6473d4dfd9bfa4a047434e999d323a8c9068e869d333ff49798e989a97352c748ce9110463a1a750c5db22b53a7e205949a9a973a1c8fc8ea11a96) (ReplayFast.packedGroup 6 0x17365fd848917b5016e4d780550f4a042405283050542016c2e68489162e06bc5db45cd8f4a2cb40d78bca80b7042418280a50f4a1a2c4d780550f220d743b382a101c24cbc2c985cd09122edc02d8bd88b9b1e443d2810906ba1d9c05283050b9a2f72345c68b0d0e2f724d7c7910f4a04241ae876706060bb41668a9f15b622244d78a930fc6188456a86bb14ca50224d7c109059a0c0c3b387a505420c1417681870f222a7c56b8adb15b22d144048687150a26bc53981af155d26be926932e93430ca415c499382120c1416686dd0576488c98980e3097a199c57845cd82120c14150868b265e164c5e58bf901c2016e02c805a835f019c070405580aa04243c887a506ba029401c86a906020c0c18282a1021a1454070930d035e19cc2ac90330abd06be08483050606043404b80a100721aa4150824d134242c40d7855880ab042404b80a10f221e941ae80a5030e00e43548301054203844db806300c2015402d85cb178a343c4d085c38aba4ccc1c9452da61214b20c3c109012e028435b830105da061c8a64127824e38822bac33b0ec114b61be838307a22d342af407194fe2a0c5458a8114f22a3436b8f71097e01c2273c33b0f160dc201cc0a500710c7e4e98aaa835b0d7428f418786ba15d20bfc7a50cc501c619684e6807306b40c3803902fe0424180830305da0a845dc807114fa1734097cde128d101c60c38109035a01c401c830106060a84126812f06b608f411285c31782512c5378a7c825f061c05083970212025c0d68071007205fc180830305da0c14150824d14fa04bc18f8993283e096c18182ed049a020c2fc89d5266a14b42e449938212096c04b80a106060bb415080d1049a343c7458a6f1d0e453c99a85c91afa14b619c89a0863f09341508109060a0bb4181830102fe061c03881ad01420e5c53e812f00720c7c584852d06e20ce499a853b13a914b60c3810906020d74a0488c514c904be296812f0b1a2f043d289e2825f042c088812f0bf326ec041412f9c2e3664534812e8b9b4cd4a5183db00ea074a204c339066e07da097c12f0b8506b60848301030e26ba038cf690d3e061c08482a105461b3c038835d0f421e2c030805500b6171a038c69f0d6e0424150824d05461b3c1ae80e1281206b4038418782120c0417682a1030e1adc34f86cf06ba028420494088aeb062ca044409812e062a0c3c1870bf200e408483010a3e10220c5c57502be062c0e7452d9cae17342968b5e8b9b12242438b50830f17e408482a101c2019c02c8187060210222e4d4a302ca45022bac15f25c20752296c48516a910264da89b9089e26c218fc6bb291e3442140c99f1a1d061e08482a10142025c070835d02fe1e443d2828100b62c9c18f83d707a649ec03d8d19030d0c7e08483010502016c593830300720bb4a518a7080b7042412d809701420bb4182824d0d7650240c4805b25c21bbc8378a648503042412d809701420bb4182824d0b8a2a5ca0485750312016c97084092612299202dc3d7004100e6084830305da0c14150824d063e029408691890072016c1eb847108e611bc7b08fa70142025c12d8b6f05021e941ae85c300ce2cec2e28a97004214b44c945c38b9a3db42e14281863e016c237851c80b70424182831f014a0c0c25c83d12312043418082ed05420a0428a80a1012e016c62c85c900ae29722e4c2a1063e462414085150b92016e19c805a8b930424150831f0502025c0508515229a0c14052830309720f4401c8301021a0bb462c89e10b922cec52ec1d314b70cdc0c349e182120c041768a8503a50a060848305063e029418180392312043428e87910f4a0d743d181af0d762a5c03385c2835f042412d809701420bb418282a1049a268489d948b081100e60848301014a0c14181810d05da48d401c405b81020dc201cc2a102120c14181831f014a016c35e930901420bb41809189021a00e40d7948b0a3a00ec1ae8a5a835f145452e40398542042402d86bd01420bb48c4824d06b6502401c8aa080b7462402d808105420c7c35b828104fa1aec1b8812f0a2a06e45938d1524a233c202dc10905da0c7c4f0833b23120a843c88371049a06bc01c8ab1014a49f402d82a1049a00e403883bb06fe29941d849e18212096c4f04a5d93820dc202dc05b1541278e1b8866304f206e45e049e182120c1418180a52312043418082ed054209344c980a11342270619b81d293430e0c1269409007205840104993a162102218fc10906060c1405284b482ff0424180830302fe02948d0417f82fe042418282ed06023194a51417f82120c0c180831f02fe262a273d2550e8905fe18f8109060a0c040bf8ab1151e09341508c65060646244e084e70c1a08f4030805500c6277c19b8a8528120dc41d786bd0ce61adc3298a5d176a345218fc24d05420424182830118ca05fc55882ed23122a3c4e0860d059a0c7c4c98a6f134201840318b09150a277a4d0c109060a0c040bf8ab1151e09341508c651342270619c8c3b09c204f24d0c109060a0c040bf8ab1151e139c4d08a6d2811268635e89a11a1a042c61c431f8c1a17b415086550ca60dc418f8339066e139c4ef914d202227024efc05500fd27064d189e113be27044f180e50d0e1da45f14a8f82120c14180860d0f4a147a538c98b14df3f3c53781111b45)) (q (ReplayFast.packedGroup 6 0x4b545fb4a5d87b2007c19a8a5b866e075a4f1c7270c21278617b81d493bf1a8c21249d58e1a1c6483747278e2a1c9c83749d382be07fc9a344db89b64ac24e0c5a71ec526e60bd862110051efe3df87e08db30d3c10b45238d1e1b642918664936b00ec1db806e933f1e2c3af49938db60aea08ec11d23f9172616081d502c617224c7c3db231e472a4c0cc1102790fe61fc8d9c8ceb06ec5864581808a16041d7449385ba124a1fcc3f91b46264c1c283f91b4620646cd867506fe30946118a4d07ea48340bc8da507d2369c9c08f8b22be368233ac3f91b4626046ca8d1f01064e2c80e43f99b3a0fe44dc8d9a87f3263c6d2899f1b4e176c32383e723e60fcc1fc8d1f0a0236a433a89b51b3d26e64cf8da7131e306c6d249b58a6244e24d8c65322d1263e4c08d95131e347c0ce899f1b4e3e540268f851b3200a480d8d9a933f48346ce498f931e369c2e8899f20fa0ee46cc498fa44e263c6cd499fa1d236646ce919107f614c47cd85011b3d264e88d8d98930326040408d1e930f0d943d44499894212642568f969303261c6ce8c25184648346d389811b4a3e546cc83f507f60fa46fb84eb1b421bc44118d9f08de3e5a4c0c98f1b3636749068da7184a308c2ed864b1f3215f47c781a1000605ac298913f1301263e40c8d9c892b107424a49879b3a020468f8da3241a369c9ab91f31b3526064118d9e8cff48dc8e346759eba0e2c6cc40c9819201e2339c3e1182e106c9a245f787c2009c4d291a700a917a61e292908b87009c2f0911907c215441ca89a50c1e184c20d85a50e2a4f8a296c5db0a32147c294c64920e514963bf921288230aa4366435d85521e8c581435b93be020a07ac34301e90c7e34e9370819b033492f4281880249ba115cb231fbe184210fc4a10849084e24f8424835f06a47ca8212835b06a4076862d0cea33d40d78cfc830306040d6821384a22d9c67a41ad830206bc0d641b780824a442d283b0835f001462741ad932203b467e4181932206040db81af035906de2d3867e835f09d413485bf037106b607689cd18f6264467e81810cf609cc13481ad014200d40119027189e06bc2de86530ebe34141b88355123a230c48c81b38c061da448d41af999633b42b28928835b09d413481b6830306a40c080ed033a30540d681af19ba008c1398269014200d43298c4f06e2409c68283550a16147c48841af833e33b20d6c4a31966008c1279025185e09341298ff3081602c408f8c4f0f860d349ce82170246078c6354181830206a60768c7a830303b40c08c4f04d209dc0508c1501c2020c4c04187851e3ac20c0c98d0822261c3e181e30c06084c127824d15fa093c12682d305ba2be2084c3cb1ee502864dd84a31965025e1f484fb099501c626f834701961d8433c844080cf406c00683b322160f542f28393072a10048624057865e02dc3e840558aaa39b201cd1890212015c01c86a906020c1402c803500a901661be838307b215742af8653135d015602c80390542025c05080210a52029402a810900ae49ac1b281870d520c0418182ed060a01c42e180670352296c0c041a98502267c35e8c85033e2952038c0590072025c050802100aa042402b818706020bb418280710f4e062c55840718b6616c47cf405980720a8404b80a1004214a4052810900ae0d9402a86a91772018c2e180590ca63ffc924926b06ba1d9c180830305da0c1416683d3294606a4a0486bd063e316c61b810300e106a618082ed0315016602a818702120c143d38a9b0b95015e01c86a902120c0417682a100b2016c02b8180830717dc2f441819942074a02bc2a100b2016c01c80a1014a015c354810906020bb42d881810a523e7c11e899306e10606150810905da0164180805b039d017e377906e80b3042417682a10072025c126830506021aa40c38057014a0284040837104fa0ce419d83370a5a016465089c080b309e413e805f00b20ee40108529035d017e2e5852500be157c1c983d513be19049718e0480bf474470289df25c5015e01c86a902120c0417683050542017c030806700ae06a405289b1012e060c1c981ad0b4206cc1b88337030206be9ba855e83030ce40848303060a015405284b51562061c33e926f030106b6a4483728307015c02f83d107aa00844e0852906e206cc999405580721aa4084830106060bb418282a1014a015411581af0142025c0d681832312018402b8af507aa27041e8802106e214a47be8558835309e40d48370830706b401c822b012e028415081af014a1aa408483d707a6060c1c9855f0ce614a4a04898f06b639ea0d6c109060a0c0c18080a5054200e402a822b13621a2c17681ad06e2087c74849b1847216cc1b88279037108ae11580550a3d08ae15080551362016c052810906020c0c1768305045526c602a80a500721aa4084830106060c1415089b101c201644da851f0a3a043423792250abe0e0c2948dee936b320457a83e30a3d26c6084830300aa0c1418080390d52061c052851f021a4304986942306e526be1be83d10c22157a4c9d37503a6157c36ec3d507251a2e086930c8b9b0cdc112837080b70cdc113837080ab26bc02a87910f4a1d9c052818702120bb418282cd0b9a016c40487db1ff21a2c2448bff13262e42345cbdf17161b7491193130576038c25e866715d1) (q (ReplayFast.packedGroup 6 0x164c4504c6591521ddc45c4bf392d21ddc48a49e3921624b43bb892e92fb012c32a897d17e626344f14bf387b20f440ef86110d6e1ae45f98c5f92e625bc3b8891697e70bcc5f9497d8caa012c4be827104fa1adc35c897312de1dc41b6891698b708c44254c59916e315e0b388f0987325c44b78777122d308e611895492fb19541ec83d112fa51d2611c9710eea25ba4bec20d035a25f260bc9730ee225ba4bec97d17e70f6400f81db03a925f632a83d107021b947f48c2a918325cc3b6897080970df46118c390096315c60b404b97e623040258c590caa25f262cc04b07b20f448a84bf3a23623045f98d4b182e3e1c6c74bf398b22fcc4954c5997e630e460b8c591eae192c05d8f5898b30dfc61c8c170706315c32585831252159440c8f3c98af206479d4bf386fe23045f94c39982e23041be8f951c3a426c6af4c1786fe0df476d8c1722363c6a60bc37f06fa3b6c02583d907a2305c6a58f950716465478f4c17841a2304025897d810620ca460c04b07060df41bf8c171c563b6c040897d059a30e478f854311960dcc2af858d0d521a6c460818711a130e61bf8c171c560df476d808112fa336466b804b07b20f4439386130a620e1c2058f0918720fea4becd4b009625f47064c17982e012c009801d118a20cc7f98063081621640578453229a234260bc37d182d25f61b7897c98ab24b461bc4491241309643084551259307e1c0837f109a1154224882d251a20fa60ec3d107060e043949376809730948bf8c55002600740258a7f01a24a8c1eb83d107060e0462c8c37183e360c60e8c56986f012c62a8c37184a0f5c1e889bb25023424682872718ba3ca262ccc2522f231561bf8cd919ae309402583d707a20e0c1c08ff3081631547898c578e52317262ad089184930e61bf8cd919ae0f5c1e88383070213ac28494471e2503fe1eb80fe986f309461c804b186e143261cc1dd009530de0ef8f951ca109262c9884c828f051c44b81511121012e025837f0492206471542498096383408782491a9638341a6810f0032085c0f1807f0246411a124c3d906fa0dfc0408c3704923b6c6af800b256a3bf42b18f9884930e2c7ca8248986f006410e823500f5092629883d907a20dfc61b8509275609248998f1e986f03b440c83d907060dfc66c8f1f227e3c4a025ce0d1c6e012c1b78d4b069a3ae471b837d1dce012c6a5834d1fe6102c28683d707a2006403f8123218e245c27586030962246c2418f2880970df47738d051a120dfc78483d907ae0f440098019003a020405d8d791e7a00bc7f9838b1f2a012c3e281fd081614c479d80d1046a02bc305919323a21a947df42ff85fe07520a3c147028a24425dec3d9177930a69ea8806984b0df4611c37f1db6305e40c8ee6980f076c41949e387b20f440ef89e2980b0df41bf83bd10752ffe1bf837d07752fee490930910c12fe649a893d17ef0e041bf84550892218c946893297c71a842ab49db93b64c1a5efc87911f20b6448d405587c201525eec0dd22392f661378ff4979700eca314a7794ee34a453d4bc988ea1ffa5e2c46f06fa107420b8ac4954307d45504bbd803e075207fc01d01f60bec07f4ac995923f2c31e4b6d8f2e10425b4cb6916da1dbc5ae4bb994d20f841ca4bb7815e29fc9524205840a179c0eb81d1057e07825c8c3b32215122e24591029717203429e86c296df1b7c34c877f0e5d08e615282391ffd2d563b486d7243d0c16182879b053a089c9fc4b519fb22ba25a6c6e50e692396472877711c52d1623d8c909677167c96a4b2d88061092593c0bf068e136409e8fc7204a146a061c0c3017e13a258bc7a11fed2c262538b08961b1614083835896131e647ed4afd8c1242da57cc30f23a52bc634486c295d30c8c1ab4adf853a0c041b44add9fce183256dc69b18ad2b3e98e81170f761f82146cacf05192b568cb83b095a31a7420848fda35601fa146c28d2655221643a887702ce2212302c60506761e3c11e8acd15a20bbc1838f790c6a4de482a4605867608f43c78f7915a20c1c566875f15aa181242ec8fd08aa2172302c6e70dd208f43c7860495b3077432f4ad78e12206c3e6932a95ab007400980a895a702dc961460587ba181432f4ad18f1e4a0a567d32d0f912b3614e830106d5063635d818d05092b2e2d883ba959318f40c68640958b17ac8454abf87c20e4a55ecc670b0e0e0c0104abb8bb6191c31e4ab79d0e3bb2557c34d04312ab616b8a76955707d47f64aa18bce404c7f68f6b266d2a7e0df8f8a897712ec693468b8e561a2a54dc4730dc212e225dc10107f22f2408784bb1a411a2e986898f0d1512ee1fc8a9f1a4612ec88d8d2a89772a843958a9b1a4a0f9c25d4a9b980e301454d4aa19f2a34b254fcc07180a43048a28d2d149a34ac1d992811a492a765f68bef0eee2e9254dc37f151d0e261ef9345082e10749c0803b076a009423983ab071247a43414a999f3a451c9424a958bc207749864a93a162458a1d5c6bd0d760eaa548d37b18c92a3e0ee85e11f1a06fca2f439187be11c423990c5072210741ed90b10ae614bc00b83ae950b192c90a4a81a162105c25292248c0f1c84329860c8bf717ec30383dc94ff51f40554a7d804e0f7c20f8c5e837f11c40df4a718e4207749324a6d8a7a06848c34a69a2be3a82532c39b0aca) (ReplayFast.packedGroup 6 0x22f42df89309a4b0f641e8860f18f625ba60bc68d0b6e012c2ff8c170b6e182414f854f07b20e0c00f83811f7a0752346c68d053e22a448b8d218b7e242a456c603122d084e35182128b6f1a3414f804b0b6e22b461c85bf13c51cc64bb876d12e916de346829f0096336445b85bb115516b6346829f0b5a22a41ec801f03a2075c6c785b70c0622da2dbc04b1a4a3dac45b8647058d16b614f83d90706007ca1f81d71b1e16b435b85bd0b6e22b489f86e50e6116b66c783d9003e075c0e8868d053e012c2d681b31ed60b1c32389168367246448e81b3122d16b614f83d9003e074402585ad18f625dc4b7876d0c0625d263dc7770ee225e430189728b5b363c1ec801f03ae3dac16386470c7e16b44954a5d8096335c3bb876d24e225da45fc04b123624643b48775123a49c448848ad87b20f442de85b70c15229643a8e5506aa37fa43ac34f06a237c2346c97d07b2007c34682a5195e0a7c346887503ba0f641e886110b6629aa43ac68d054a25f41ec801f14ba0dac423c2f306120752346c68d117e22da40ec0ed19651f3e03483bc8d1b0a7c4be804b117622dc323868d11721da43ba88bd11620cec3b184d5115e3ffc153844d10ad1a3614f897d116e22ec10085ed07b20f442d185af055222d430988b30a421a3c2a387f3103a365415482cd060e0bbc43a88a70db61c2c2448b0311590a7e3e7829f108e22941a4868c914b012c61c8d21116d211e14f87cf040225f41be8e671982330c02587271d560d3c346c8b7054a245a14fc20112fa0df47338cc11986012c63d829f0e4e180c755834f11850a7e63d829f009608044be837d1cce1a3446147f5888a2432346c37d06aa385a14fcc7b0f9e0a1c423820112fa0df473385ed009618043fa82ad053e2fcc45289751236258c47a868d069e14843d948a58f9e31ec30087f5055a012c4528cd7123236663ba891099af1ddc3bc8956914b012c63d87cf0c021fd4156829f040225f41be8e6719ae229268ec86f0eee217a66bc38306fa0e041a786fd1232239c775876905c20b5c48e887911f212843568fbc914b08041be81dd1d551fd63e78287108e08044be837d1cce17b402588b519b222a445d88b310020d3c290868f114a1ece2a387f50f66095a63dc7cf00960aa415288b9117e22ec3b488bd18f618144184c7b8f9e0a9445048bf8c0622823e7c847040225f41be8e671982330c0258c7b0e4e3aac1a78d990c06228446188cd19ae34743e78efb117e188446a4d99809608044be837d1cce330466187271d560d3c6cc89169b3711144874d9992fa36561ec801f195f4fe4694836a98f7012c1ec83d1195e31ec3088c3914ba25f468fc1dd06d532be4238d1f195e365466b82231b1d365668f820112fa0df47338e1700960d5441c8cfd1215363e1ec801f03ba0742694c33503ad347e100897d06fa399c0258e1706aa22a41b7837100b64dd2423c38306fe3fac45b884706fe347c100837d1982330c0258d291f9a0922423c38306fe161c13c826d0ac608044be837d1cce012c755836b108d347e2b1820112fa0df47338cc11986012c3938d9f1d56211e1a78d988403347c4238d8f0c06234468f8d8f0c0608042c6897d07060dfc6ca85951b3623346d0c6310b05366e0c0804b1b361dc46cc8d9f116a368497886609b430a941114d9f87060dfc35d85870e4e36761368fa29b370e0c1bf896d1fd622f26ccc38306fe24547f588a89b2b17fc0c0804b07060dfc4ae86bb0b06161c318872704da09e44b2836b0ee2244a6c7c8471a3e08042c6897d00960e0c1bf8d8f1b2a160c2c386311b32366c2ca89630ed225926cdc27904da012c4ba89770eda0dc448c4d9987b2007c1bf858d0706080468f88471b1e36542c186330c0207426cac37d06fe25a42ca895d159624a26c7c8471a3e08042c6897d009634a44b48bf312d622d43b482a51ffe25b2694c38306fe160c1c1837f1fd618c445c88bb0ed222f2423c58d07060dfc423858704da3f72692c8bb0eda22f256dc96302ce22ea423cd1f0402211c30188cc908f1634100804b12d6211c4b6876d1f422452423c20112d6347c2c683d907a2349448a8adb0c2618144234d2580960e041bf877912a22c548a3886b1272111c4a28d2389aa10e268fc58d04020e0c1bf89670b0e09b463d8d1e990b32144b74201840216341ec83d10d96080468fcd1f12dd34861568c7a9a3f1b040254d198d721b7c8374d159232163c4894cd79a3a1f3c978424987b20f4439381dd0c2508064be858d049206ec1008cd719420194422858f1099343e1ec8239054a016c3224ca19942249a66bcb1f049308042c6837d06fe335a100c58d0402301c12482010b1a301c1c1837d002600741bf855d0d521a9c6878d0d077e344603180ae9a1f012c36088b89a1b164c49644838906220a67ec37d06fe01941df420192fa33f42c6837d0706157435386a90c020f6400f8013003a07441008f7b015d3416496892f0ed224c267ec58d195f25f433048e586fa0dfc6578565198d235e47288d699b3319445d4249849220c2603c38306fa1a6c2ae497d92fa007c60382292291335e66b83bb124d335e1be837f0b220eec4554ca18b1e24b24bec97d03b62d8a648c96f12ce32162c988b698f70f641e88fc30d9a1a6c3054bf397e625aa63ac8d1119a)))) (q (q (ReplayFast.packedGroup 6 0x89c48b422390ee0df402581b3055e2acc66b830d05f6088c66b837d009606cc3bb86f1044e30e46928e63046a2132692c04b03660df41aa8fb6844706cc63982231a47257c47881671a3f22dc58d892a962b0e041bf8d22844706cc639804b06fa4ba437c8223162a2adc2dd88e902ce22aa58ac8b3162a16ec4934b1583660df400980191fa63bac58a81a100d23552111c3d9045e0ab42de81b9044651b266bc3d9003e335c68f82ad119e16f411181d09a3f06cc63988a1229a2d6266bc04b0eee1bc411383d9003e30e46578730855f0f64157887705ff06cc3998313003e0bfa157c2af10ee012c4ba877112f2089c61c83d9003e311c657ccaf03a132e6354855e995f0f6400f8fc90dd60752638c21d18e1316e00c807900f618d49384bb787b2007c5db4c478096089c61c81b307b2007c4278bb7846a078432f82fb22b921d661c830d10ea0d541a88bb71a7d21d61be8dff10ea2ede11a884e855f311c62d8bb7055e3f7449785bb12e12ede1be8381176e31ee34e8424976f004c00e8bb698e70e0c1be869b0abd316e4698c4790ee06cc1ec801f0e661a6439686e50626075243bcc5b10ee311c8a6888a98b7004c00e82550152311c4458b1526e21a6c44485bd1109311e623822710f2012c3bd851f1105311e1138879009600646228c4711161dec3b88883111e22243c08f6f00fd311e1138879188a06cc025838307021adc62388830ee622244478b6f83021ca45b74c47844e21e4622937d10a6127c43e83d707a20e041bf945304de10f4223887e988b012c1eb83d10026007444684b90eee222c18f90229883111c4a34a5b92de25cc3b48970858f0a7412e422787b2007c52d81d1044e0b1c112884a94b70b1c1138c5a908f0f6400f8846858f004c00e836f058e4bf418082ef14b642d41b84a5b87b2007c52d42c787b2007c1638371066e0742163c36f053a0a9c1ec801f00260074a2681d4844f004c00e8227188a016c153829d058e311402d829d054e06cc620822706de012c4688c4711a61da446a8c718c6a197a623c013003a31c2622cc41044e0dbc0098019003a01fc19c83711ef20a7462288d1188e234c638c30b0151311e02587750ed2232446a84d90a3931161ec801f05de075a620c3d9003e0aa402d8c4104660742620c2a900b60f6400f8d2906e1307635180b0982f0f649b44a6ba6aa3a924bec63503ad1fce05482a71ffd173626c8fc6844f08cc1ec801f044e0742179c38306fe368214fc37d06e5092602583d9003e07440ea85cd0c6a0bcc1548a9684030df470b8cc11986040c0888dbf1dd6059460e842120dd06ce1be820106fe496c3f9829f049206040d9897d0702305c177833514d60dc413882c31fd1305e3f983d9003e07740ea4a97952e305c4ad876912b1305e3b7877512f12a5e4ba89770ed6255a456c2ed03a91fce4be836f03651a5e1be837f0779180e62083f4853f09240d9829f0c0617fc9938b58868b16ec41d424987b20f44124860b0c2206cc4be8381068a1fcc34b8fe904fa347a34bc69706dd1fce1be881c8d2f0f641e8861105de0f5c377833b06e10d161ec83d10c2206cc4be8013003a0a9c14e82c786de0c1c0544249919e06cc4be83d9003e0c2412482a9195d09264be81b30612367414f81930c120e0c1bf85c50492162c8e88337159a23c40b3895e84930a7c0c98609152e06cc184897d07b20f441c18013003a0cec36f8acd06d609a415390a9222e02ba0d9c1b303ba09220d9c1b30493092446141b3982e22b495282c70492012c48d89190eea2444343829f05321abc34b8913036630e410085ed038618cc1a2863511f224543b188bf048e05dc29084d51122151c487832b0fe602f413342c78492012c456891b182e4a9448c8775122206cc1ec801f0032075c7b58fc7058e136480c463387060dfc3198f66915b09244564c1784920a7c4738c450c12305a622c24911ce092414f8697182f059c48946978492012c1c1837d0c0230e434d85070ab91a360728dae8a0f242c28385b5187118ee2838696849325f4124837d1cc20dfc2d6c8191cbd141e2d885af13c509262838349053e064c4be804b07060df4009838100320d3c1aa868d1bfe18ec2d682490a9e3ef40ce8d2f182e30e42da937100dd305e00980190b6218040378315013a0c62124c37d188a09222d6c35506fa31141a78dff118216b439885af04911ece3d989790ee625623d9c7790eda256a34bcc390b6a24aa346c04b053e083c283834912fa1a343d988d70d2e30e257cccd712ea1dec4ac47b3962a20048a387278026007405746978c6a1982346c04b0a0e004c00e85ad0e6220048a38b15015d16b63b88c7b11a9141e02585070b5918ee6398355188d141e31d837d103a1c9c2838cb68c771cac1be8cb919761c9a2d6c97d00960f641e8838306fa16b431d8c9521523aa428192928c7725f4025837d10e916de22289408b5b31c41a78c92853f16dc14f86990d6e0f641e8838306fa004c1c0801d1f064534800826921521094057429f8d1a16dc2d6829f040217b402583d907a20e0c1be838106fe305c69287810c760d1430785c52426070c57c86970ef6255426a8947088a084c49d469792c225a448288f30a420a2416786970f653496025829f0d1a305c6928d8f117216fc4964d8f8ee2) (ReplayFast.packedGroup 6 0xd1c5ce42f98d66012c3988af9069230e43bb837d0702109458c86ab17863f24479894911ae0914144932b064605ec3e487d1017a226c157c347269d088e223892084032adc48b41b3840206cc111810100260074058831f0151089e4b8877912a908068a681b3844e06cc02582ff04020abc61c88d11fa62132100c877062e012c3bb834105fe089c1be837f18720bcc5f982010b1e258c56589e284030c5c11182f9120e0b4417f837d04023aaa18bc341003a088c08083d705f203f417f82270366012c1c1837d06fe246447c86af048e1ab461c891b17be4ba417986870de61be43ba8bf312220c5c44888bf068e01c426c86170c6a243c3b088d70cd205ec2ab89131a2a14844018ed51de61fe421787dc8d5b089c43b89188683089c0258341123224743b4891b0d5a2edc11383410d5a2464025891d0ed2246c18c82230202004c00e92da8d5b012c1138341123224743b4887512350d06025822305f20bfc1be873106821dc4484897305a20604356889d0d823aaa44ec38306fa0e0439492770d76330c4b2858f12d91ab643a8bb68683012c39882270632088c17c8341113a1ab45b7489d84460404009801d13bd0d0611181010366004c00e89df0e650be61118101044e06cc0258013003a0be418c889d06821cc244ec04b044e0be418c8223020206cc009801d123224743b4891b06831b944f083408633319485342f9844e012c1c183811f7a0be418c8af91232366448d4319844604040d98013003a278460e42f98dd6088c08081b30026007407d8f6b06320be41a0d27301610c66111810101f63dac1ec801f0dd60d043af8aab05fe089c0d9804b0cc630e217fc2270096006415782ff1232246c3b48775123a244418c82230202089c17f804b055e246c48c877512221da448e80fb03660df461c92e90df21bcc37d83d9003e0c5c448897d117d0c5e47c810107ae0f441be80e5057636bc6de87e1062e12e43dd8117027e029442f42ff80960abc57c873100320bfc18cc3410dd6173480c875e85ff0c6415782230202089c18b82fe8633088c080804b055e2be439880fb044e30e40d98c4705fe0c646388731188e2fd217fc2230202012c1578af90e6203ec1138c3906fa0bfc938864f11490bfe1be889d0eee241417f889a913b0df448382ff1139311e1c183811ed6096c7de40fb87ae007407e85cd01f51cc639887770ee225e2157c2af10ef311c43ac1b313c2088c113804b10ea1ab43994875849a1a9468c801d02020f6400f801310ee24743b78911093e02ac43a90fc90ef09343528d19003a04040098c65093e02ac1508876988f088c08082270096004c00e837f016202a435193a3176e127c623877b18ca2554639c6b90dbe06048374c47921e11244884bb784462dbe0808013003a02c4559c6a30d1b0df41c0842485ff0b4434642af84460404113804b0026007448c82ff055e277e24f80b10096088c113891905fe127c0d989e10202004c00e89df0155278635286e505f21cba4efc2a10d4a21de12e86ad87b2007c43a42af86fa0e044ef81b30e66088c1ec801f055e1b943568875861e0752356c1010026007405842af8366088c0808013003a0abc39642ff8202004c00e8c6512ae1ae436f8c73030241bc35182af8d4a02c2117c5af0aad088e1118877045e0abc08f92a4855f08bc157822310ee089c0d9804b07b2007c17f87770ee21ab461c8875195e25e2356c04b094e0c444f042ff845e0abc11188770366012c35682ff094e27863528fd718c91ab61ec801f13c10bfe02581b306fa089c61c82af10ee0f6400f884d176e229411481d0845f0abc43b82270366012c5598b6f18722be411787311a422342117cab305fe14c45b788770446012c1578af909421ab41138c3903660e0c1c087770ee223d44bc8fbd045e311c18a422f82ce22ec11788d296df2acc157822310ee012c2538b6f1a3f2554639c77b12dd2dbe02582af156621dc11184a718ca1ae425682ff03660e0c1c081810e5231cc3bd88f302ce2dbc468822f845e0782639c93512ae114c222886726122502632cc6512b61dc44ab4c658ef61dcc4bb4b6f91621dec45c4ab792e61dcc4aa4ab385fe2acc55b8c5691db059c4764ab7836621dc28388c5176e20ea559cd1f163e141c45542ff855e088c43b81b300960bfc1c1837d094e2acca08894f0ef62582559c38307021adc639894f0ee6257c5b7896485ff0abc02582ff12c61ddc4af89610c77249c283c37d06fe16ec1dd42ff80960df40d98373044e18ea157c2270366012c1c1837d055e157c1b986a10a0d0abe1118877044e244c1578c651236129c2568911121a2acc4548fe505fd2ace113891318ca246c43b8ab706262acc5ac4ab7844e319448d88770446129c4888ab7044e06cc02586a5254a1cbc48c86df0ede2472632c2af044e012c4618c6512321da43ba891d122221dc0d98d21976e316a632c227055e088c43b8c65163e22a2632c11f254a2ade0b388e695670c3446142ff889e2462111c87704460f641138ab305fe246a559c2270366012c1be8ab306e6244c55b86f925d12ace1be804b03662acc1138c6518e6244c6908cd7115134862e0890a98cb0df402581b315661bc41138c391a42089c02586f118ca335c283891299af059c461830d11cd278618689e0855f)) (q (ReplayFast.packedGroup 6 0x3f2430b863111ae2fcc197817b04ce1fec914844512261a9c48640a38262015c48e804b12321dd448884d5121e1364051809f0fe9028e0988891123201c4473828f0d2602e443c407180ae04c448e804b07060e048a689190eea244408b887902ee3ef4038890f016a136444880a3027e217c05287f4816b04c41c0838300ae24740bb8fbd11f2091c8a689190d0e012c3ba8911022e2f7c35c824d20de1b5407d86af187206cc1458891117e0d1c17f86170c6a18c409e885f11ae2fcc05a829b065205ec3ec851b03d6207c240820d0e1617b4286428b87020e0c02b8131123a05dc7de914d1232012c3ba8911022e21e41eb83d10246028c09f885f014a12e428d407187020e0c02b8131123a05dc7de914d1232012c3ba8911022e21e41bf84d500e23d8444880a3027e217a0bbc131229a246402587751222045c1eb83d10d562bd208bc13100ae2474053890d12322c546cd40a38262224447c86db10f22f7c15d80e50fbe1f843e687bb022e122448680a310be0294473828f2655028e195824700ae04c448e804b187202dc21780a281873dac1ec801f0dd60bbc7e481d080af04c40258739063e2a5c52d80c30ed224642ab804b0ed2148402b8335002600741b7837105e242d202bc04b0ed223cc36b86b107b20f5c00f801d120a0cb4290836f177a0c1c44580fd00ae22e4152805b03ad015e5ec82d70d260a2c0bb88e302ea015c1b88339113602e615d931f0fbd015e122826b054e21bc99587c900ae02e43e8417785160b5c12283370c66016c4b482a702ee21bc99587c90fb61f4415d80b98172226c4a484d70279155e18f81310096030c3b489190e72296c1ec801f053a016c25081d68a4308f442644a1853a0cd4176836c8187012c18f8739152e04c448d89750942148449f80c308a621c2061c3d70072030c28e4521863e04c448d804b0e72296c290823d109d148639c804b063e296c0c0813112361284355805f053a0dc202fc3d907ae09f419a805e89430c7c025873914b6128429085bf1a091486025831f0e721482250c31f00961ce4250852197fe3412250c8bb11ea12840b3896289430c7c025873914b616c4682435b84f209b411e8370863f4534025831f06b60abc6248d22880f23c44af8167116d0d6e4b8876b12a90c7e203863b055e1b4c18f42f9924a0be448f431f855e3e842de88ab229a059c47442af8262245c283890a8263012c09887390eda1cc44608507125d04c6098897900960abc57c834912ea0c7c4b189e3162a252c61c837d06fe113422283bb10e224fc2df80a519b20d060b388f4863f012c1a482af13c60abc025834918720df41bf8aca855f04c4157892f0b6a2ffa157c131055e25c217cc013003a0c7c581831720050abe09882af0b7624ba157c131100224bc58d8adb11e9089e2dd91468263012c3bc82f902620abc1a087b3044e3f243348ff70a410d0615782f9026212841a0835b0a0e18cc4988b151f9219a436a86eb26e23fdc455891f124e218449088fb12520a440bb869101721ad41fe824706424a521adc34106b6257a1a0c04b0d364dc420388c1127621b458a8c40855f0be4098804b0682155c250858b055e23042838930855f0f641bf8b150b9a49c415786d50de61ab47e684070c7d1bce5ff85070b524d42356c617125622ac48f8927124223ec318869107fa091c62189288b172c6c49882af0cd23fdc495455780961de42c545218aae14822c5c227163e162c290c521080e253a2c5c04b044e155e2dd89248a4322c440088ec89430df41c0869d062e311421244078b5e301a1adc92b163622dc8a68c568683006403f431786fa0e042508c7a843b0e0c1bf89291fde22aa098c04b0eee0d2400c888b18721cc418b8131120a1bac7e4807e82630c5c02583490eee1b6c16983411a3a04c4144809d11e504c6025852115f2091c1a48731080e226c1928c3906b64c6c26a8949017a234410e82b90fbe1ee4098835515b234fa1adc34906b630e2290c731069230e431a835b909a234411a835a86830b4c36d82470692012c3bb8af90e62101c18b889b064a30e41498145016e0d043dc842f826218c431a8bf302f6235a098c17300960e0c1bf858b17e605ec46b931b097a04c43df82b8880f012c61c838306fe1acc35a8bf3129218c42c584d504f21d8a1a0c04b0eee0c5c44d82d3064a1f7c7dc431780961cc457c834918720d1c52e84d9177e18d45f988d7068e136402587770b9a241452e863516e60dfc0388bbf17ce2524593804b0eee05ec169824710de0a4c05c834085f3012c3bb83490026007408082df080e30e457c873101f60c5c054886f22ee02ac623814b120a0c84217889b068e13645df82f8885f0df41c080e5159e120421243178202012c2038af90e6203ec16f877706fe0bfc44d8141085e0c9405293a311e60c5c4a482892656241405e87c91f8e1ef425e8130885f050416f810100260074058893d188e1224482832101ca2b3a203c10100260074203831f229a02c2203c1010026007481142f997e60be4359810100962be439880fb069230e416f877707060e0424084211f7a24141238321062e0294437829302962b3c072889b14ba101c31a894911ae02e40bd83418f721f7c7dd431785be0404009801d11e602a4144932b0f921f6c4c9889b05ff) (q (ReplayFast.packedGroup 6 0x24bc01b87a50f1a242c498835710f6141c10fc37d07021a9c10f4357864e1b5c01b87670d0e0e0c1be82df06ae1fa43f3880d0fae1b0c5aa87070b1a247c2f68fa8868b1a841a2468d844624b4493868d0ef2084c49747798532007c0098019003a00dc3b387a50f1a4cc448589311026059c1938fd111d20d5c05382df10f51a36111892d0a0f247c17cc44508a62fea111c4eb07020dfc3cf82f9006e24bc9be8f8310c209bc21e822280d3212c28380690d1a20ea034c77900d11a36425837d06fe0eec0098019077a4be4984868c8de7093435286828913155c55984da84672d340ea4069909608cc02580690f261222346c84d107a111441f436b864e0c84484434587060df42ff855e846708cc1b58839068a210a344cd1f122d0dae034869906d6210a2dbc31f17f24c2422785b68b1f1a8c34c831e885f1a242c786c286d708cc41c80690ee6212c6398850868b1dec42642338de601a4119883d0d460d14009801f00320074346849f260e10bc1b5826b1b2910be00f801d00260064217806886d71bcc0348233107a1a8c1a2804b06d609a41548d19109a1dbc42846f3908e01a2371c27104fa0da21a2c069068a1e6c4254345841a01a40d981af0dc61a8c68c8851068a1bcc42147978d3234623bcc06904270df41c082128de701a41be838104261b8e119883c8d631a8c68c446791e6059c4b04233803e004c00c801d0466119c983884b00d21b7c35c8383070206043418699183d119e03482330dc620fc4258507088a2132119c8511096119c1a2884300d220cc119830927d5141e283883a868b012c034876f109a212c1a280fe88cf01a400f8013003200743ce879713b510be3ce8797085d0a8e4b9862112cd01c64b0859312b901a6038846700260064602806900da212c98486f30f3e1ac42dd82a30ef2396c45888ed129d1de6233801300323014034806d10961bcc2dd930310791bce379884c8b4b0df41bf85a507751dd61be837f0ca60eea379c6f308ce301400f801d0026006498380692612112441f46f388ce004c00c8c0500d24c24038806d10960df41bf87a515960eec2c686f3107201c4427829908ce004c00c8c0500d2212c41f88450eea059c417809d10691dd616f87670d0e1b0c40587d70f1a21445aa844d107a20b40c380a510691dae0e182b9114d1cc645c858f11651aae1be83810d561092385c3d907a232aa379c46710611b4e1ec83d707a20e0c1c0801d01fa41e417786850d050a7e18383d907a2184414f46b592e223c416e89168d631a6c009801900da01a42da8b008d5f0e0c1be8cb88d5b0e0c1c0824d20b51a1635b86b90f51091612289468c6318c44b7463b92c221a422689428c63259c2c7895e88cf119c425431f97f20c7c229845112ad0c7e433831f10dd136e318886509b6218a318c63109b6112c49a46319282114449945cd8f421e3c2c5c55709cf162c273894108aa25222c5c86710de1124432455787ae0e041bf84390a4310f406584e488830e041bf80cb0881139e226844b12ad136e223844310cd119e2338c8e8193032403d44c1994224a2250c6212455122600f80130032007421744678b7e20ea15cc6db06420b4c15c442f983e4c1a1adc97515e2258a098c131006e246a02bc03700ae25e219acfd106ad0cbe1c1837d0d0a1a3c343855f12c10cae260894c86530c84169835680bf0cec02f431f889e2fda17fc08d17b90abe0ef9310853708f44ce428b80760eb2124c7a506b508e63b5898883d70c4c584413f87c2449207fc69916d903ee20284da806f1bc401b40e582064f3a061c9cf252102f61ea8ec081730fc423340b58226342a038c84f006f01c402580b5006e308c05c823d017902e605c804b016a00dc6118a9700e20f6400f836f0186092475f81d48187012c05a8037017b007c0098019003a21343ba9306817301c402580b5006e2a5c19d8c230026007411992fd159a1fca01bc1eb00e202f4153805b01720dfc9368019003e0df41dd85a503220ef4031851d07024a340c0805710a21ae419d84d9006e0a1205ec1eb00e2015c009801d017a04fc1b780c309425132061c05700e2030c05e887303d604fc5de836f02464bf417780ff111e039448440bd8186048c05c81eb00e203ec1b780bd25fa181417780ff105a20dc072882e817b01c40f580bd182d03ee11c837d002600641bf829a818702e40f5807106fa004c00c837f01860a2c11c80fb053708f43e740fb81f60dbc05e82f117e90a2e0618057113e04dc28e40c383d602d40388057018625dc439889f067204fc5ec813d09ae11344a6413f847a2142061c1eb00e2030c05e8bf481cb04fc07283f883d702e41be837f077a07ac43680b900c6212a0f5c1eb00ae25cc58a93c6848b113443641eb816a25ba0bbc3d9003e045e11881d0817324ac03880b91076181446240bd87b2007c7e486eb03aa181462d40b9816a341402540b580e2015c15480b50a0e24c47ff823d107502d603882a900ae02d41b6833b12e502d603882a900ae0f6400f86cf0cd225cc19d84e71556267a051cb59114101c6157804b026224643ba89110a3a04c402589190eea244403888e7051e091402b891d09aa13644878891016a23e436d82d70146113442f40b5817a04c448c86af009630e402b891d07060e043758fbd1d7e) (ReplayFast.packedGroup 6 0x25d44b8804b02ee1a7402f82a900d208f43d08370863f012c02b895907020dfc1a0894b251a0c7a1a0c057009611244ac431f88aa21c2176c38106fe137c21c424987ae0f44053c0a7096e1aaa02bc17700960e041bf835d04461e0417686ab049225d4438844d12962c5421c851500ad09260bb835d0446012c1be837f00d20eec1de8065049225bc0bb822307020dfc17686ab006e145421c804b06fa01a41dd83bd00ca09243c0824485db012c111837d06fe01a41dd83bd00ca0924478804b02ee0d74111837d06fe01a41dd83bd00ca09241768341063e08c4467434192de00dc3b3837d06fe0eec2c68186863f012c0bb835d04460df41bf806907760ef4032824905da1e0416682e106263c7418f806900960f641e8888b043e182c2fc431f86821134429831f10ad0d06457887f063f059c10f863a85db0df41bf806907760ef40328971049301a411e87a5049216c45ec803700ae258c5588341117505de02582ed067612140bb831f0f223de458a8037129625d42268870863f121418f817705da0cec1ec801f0026007483484c70b1622b4058458b82ee0f64176833b20d2131c00f9014898f004c00e8adf060e02c224fcfbd03ad1216176804b00d20f6400f81170f160aa419d858e86db0cec154878b06d9120e241893f111a12144ac44839cba120c43e448980d20f641e8823d04621842176c37d06fe088c17683ba8633004c00e80af063226b2176c06905da05dc2fc42ed85da01a4025805704461e043d283d907a2004c00e860b0c22153c118805f15be02ba176c22300d21de4176831e862709bc84242ed8096004c00e80af0d6e0f641eb824d0d3e41bc37782ed06250c66009801d0fc90c4e009801d28ed09ce1c0837f0b6e2fe418f895708864a344a4420187060df45f141eb8b6a088a025c06906fa004c00e837f0446127c0f582730626012c18c82010b76089c1df88011a210c4e0f5849f044601a434b806306261c7c244431383d6127c139858b098e1a9437983d9003e075403483d9003e1afc18946a5849e1b943dd458b84461dd42c586a480e301c42ca859112d1162e11181eb00d2018c3c9858a84e71bcc18587c9041a0dbc37187cf04e61e5c4ea47cf8f921f36106850c8f931bcc1858069035e05dc1b786e313aa17e23d9c88310ce052c488479784d206bc10683688de7088c009801d0de61e043cb86b70152141c387914c8f2f07ac11187810b17127c2c546f3844601a41be837f0e8607ac24f84888d4b0df41bf83bf0cb21432119c8531116113443f41eb83d61e5c119824d0d4a09c437985068d4b1e5c11985bf861e4c920f5c7970446511411982130f02127c0348013003a012c05581eb0f66317a188c31100d108ce00e823304461e04009821301550c462df8cfc84674c843cc87970d4a129c18883d9003e08cc12683d907a2275430787bf84e246fa3cbc797094e088c3c08013003a2acc05747bd80d20df41bf83bb077a01942e247bb8d6e1a6483747b386124a0a3d7c38306fa5042189c31303c11e5e111870780260074358c7810151127e111837d06fe1c1c358827704d23c743c09305187e127c273478180d21de61be837f0e851c1e111806906fa0dfc383874380c60ef2383c01d0d721b7c2838013015d1c161eb874f09c11bce03483d9003e275437285f90d7f086c0eb46898f4a1732139c27d04e6275202fc27300bd131e34487af0095130e4b288f702ce22f2195c4c312b60cac44f44c38986225c25f88948987130c26389408d1b236c471845510b5164e1eb855709c1163e1b881308a0f0e0c1c086f288831a1c14a8e590d850d5e343829516a21b0a11dc1810881088e49581810476088c11c835708831e1c3cb813086af088c1a2c345124908e64858925126208e41a2c92d184a24941bf844f123e4e8c61b42398ee6012c3c9892f04720b3416e92a511d108e63b9804b0f2624bc11c882b1fa220943eb86d7003e004c00c801d1ee2247c1a28bc7029e054443d809f10c10d161488293115621842de930284734c6411c84bd097e224c22089208477088c11d8177068a0cec3c28f79125606042c78d18868b08ec1118925126224ac3cd804b0ede4c8c496417782ee01a208bc225022d05de1128176847724bc01b823b0f1e24aa0bbc17700d108ee4978037044624942ab8c550f4224aa111c92b044622ac10e8357125a08ec3b387a50f321e34485892f12621b5c1a285b305330be4250829911b108ee11188ab06ae24b40c0804b006e24bc11d890b0ee224c468c86a30a0d0d5e3cf8b1e85f300dc3b3868707060df41c088250fae0be448f86a7084a3ea424085ed0e090a66034838106fe0a6498c4345852a00dc3b386bf00d20e041bf8927194210bc40487f71ff226e498c88d9053312f421c80751242131c449423b8f320e0c1bf8fef00d208ec1b7851f1a1e1cac32f4223844624b414c820d068a0d5c49787990096164c485836f0a3e1cac28645938ee2083c498878111b10d5e111892d124e0e041bf80370ece1e943c69331121624c4404820f0fee3fe446c93190c6612f4494843927d215ba1a2c345125e00dc34387670f4a1e344858931041e1b5c19388d9118a18cc30089290d5e164c474932f05ba3a64404907d1ff217443a14299844624b414c801f0026006400e868d068a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c17982f880bf05dc034806300be088c122813104920dfc2f68087042e0d341fa803706fa3842124c03700be0dfc1be8a6a826305dc1888131006e06cc31082990f1a078c01b81b300321eac27382ed00fd091601b86890365088e0f58037036619341be833083d707ac02f80710bda00dc1be837f1cce088c77041eb82ee0df41bf81eb01020efa098c0710de204c407e92c5048907ae2b18037036601a432c88cf045a1712098c05f00e2158c01b81b307b20df48f6813119263aac756864d0c7a1d4c3c18d191c0e255438d87c309de3aa2098d1ed00be01c42f6856306fe04c407e81eb0447021c1fa4131806e06cc1ec837d1dc232dc772864d0c7a1d3431f88cf0f0a070c2838983122d03f62b18248809700dc0d9837d07021a8c025842480bf01c402f80fd0261053e61f8272828f00dc1ec837d17ae331a098c03703660b343b3896f119e0c3c0c388f081fb00dc0d9872307ae0e0c1be8375070206043cc8711198632dc5bc8cbb0c9a32fc663845d248d017e038856302ee00dc0d9876704920c44151805f048a07ac09880fd028e01c40bb83110bda0a5418f88090fee1f6c0a788bb11421dac451414f900e258c46e88cb0572070c47f40fd8ac601c4124805f048a07ac151817706220b3401b81b30ece0f5c00e8961117224644ba88d10a82201c0cd84670ff21ff418682f50fae3f4444580fd120a088c1908b0c826301c4098858b117104c601b81b30ece04c40a3c913185222a2098c17b006e06cc3b3820f052a22cc21788111005017e15181770ac601c41248311059a00dc0d9876700be078c310813111a2230c469905f06ad04c690681e302ee0c4401b81b307b20f5c1e8837d003e075c16082f505f636ec261888502161e3425b8edc80bf05dc034856300e20924151837d06fe017c3a1803703661e3409888d11192115442c4131806e06cc3c681770622060409881c30d1904c6166803703661d9c1ec801f02620c3415881d7028e053c45988b9117622a43b5854115f62e2c3ef414f859a17b4233832719ae244a0a3c6b900d2006400e814700ea473a098c34506b20cbc3d98131029e214a1acc8b91162115442b43459232217c22a8910865f17b401b81b30ece0a44193896112ae25d444589050a82121c19087eb0b090c9e148803703661d9c18f88131fa20d64190885c863f00dc0d9876706b60cbc361405f854605dc2b1824906220b3401b81b30ece1e0402f88d5117a130c48e897712ca21cc148830d05ea0dac998888f1026052c994405f82ee1e042b1807104920b3418f920d06fe00dc1be8ecf0ad615a465885ed0c3e174435981b30ece0dd410a85f103360f3c19786d7042e38449b083270dae00dc0d987670e8a017c413886f01a61ee218fd20d05f300dc0d9837d1dc2196473042a382ee158c0388249062201a401b81b306fa08f43c782a30c9a0be418f81eb241a398218fc03706fa0c7c198c2f31dc90c7e1a48621042d0be646a830109850bce01b837d06fe48341fa83e71db10a8e01b837d06fe496a14cc8bd041e2472124c7bd02ed01c62b181770c6201c41888730847700dc0d983d907a20df4309860f103a192432989d511ca330a11cc03703661c841be8c93192a275210ec177006e1dd40d942018b1a2d8a0bbc92b006e06cc18f81770f4208e20bbc92b07060dfc11d8fef02ee1634260821d0bfe080210ec23b1256064c0bb858d07060dfc7f784c1125a0c7c498821d006e06cc3b3892f0dae0d143d28299121508ee11d81770b1a24ac01b81b30ece0dfc455892d1a1a165449489270c660bcc96a88d91262185c3248331040224bc36b82f9243108ee495803703661e8411d82398f3e08e20bbc4c7049200dc1be838106fe10e40bb82a306fe24ac01b81b30c9a12163f783f482ef05dc49580370366143c49287990f3e1e342424249898e00dc1be82488b17083c48c44858f4a00dc0d9876709090c7e49580370b1606ca0a3c38106fe0bb49468147063e2152263c92b006e06cc263858b8f0e1e341a244c7897a24ac01b81b30ece164c3cc879f0f4a1216498892f125a242c02fc68700bd0c7e433814910bd092676f838106fe10e412442a3a7d23b52124c03706fa0dfc9f48ece848b00dc0d9837d0cb2194477d4223806e06cc1be8dbf0c9a370a0f5c03703660df4733864d1cd505de01b837d1c2e0df401b837f1c1e24ac0d9864d1c360fbc1fa8e1080af0a8c470404b8e1e41ba01bc04b07a20f6402b80370c16088c4dd8696829b1d3c21e827720dd04c60a6815110f100de1be837f044600dc1dd405f852a1b0c4109318806f012c01b81310cb2194c286405780ae017c2d8822280bf015c02f81eb009600dc09882230f6225bc3c08b150489017e02b804b006e04c40f587a880af0df41bf83bb044500de02f831f006e088c02b87810b99045e1ec8383060226ba02fc04b00ae088c0bb8013003a092435883d107b2012c0bb81170d4e182c02b831f006e017c3d3833b00d2007c1a0929b003e0d041ec901506fe41a41aec3131e3a139a1a0c06904620c1c0f04117809605dc02b831f006e017c3d3833b0d720f5c1e8837d07020dfc21284b7023e027c3cb906f0e9e10e4273405f80ae05dc025806907b20f5c1e8837d003e0e0434e82a900be109425b811f022e0da218fc04b063e) (ReplayFast.packedGroup 6 0x7e1da9290803b06740d08e928033075c17a81d0802701640bb803703660f641e8837d07020dfc02580130f3e0eec2da860b003a12f421c801927923b5a00cc01d006e06cc02c80130f3e0f643c4817706fa0dfc1dd85a90c7a0dd400c842b1db23b3c4b984c5248d007601b81b300b2004c3cf817706fa0dfc1dd86c50f461e041c0886d003a0c5c21285151c2a245c0a58888803b006401b81b300b2004c3cf81770f0221b4223893a803300dc0d9805900261e7c1ec878902ee0df41bf83bb0d8a012c35b83d707020064467801d14a610f413b906f0dde070c03f401d80b2004c01b81b30f3e251a009c01d00b205dc01b81b303d616d42dd86c5003e015c02f8013128e2554225844310da029449d405f803a00dc1be837f049a32b465e842b010d015e00f80590d6e00dc0d9870500ae41ba00fc0590d6e00dc0d9838106fe10e40a68556803b01640bb806906fa0dfc03285c10781004e01b81b300b21adc362801f002605dc2da83d107b2012c305806907ae0e0c1be8381003a028c0438071084a017c054849d068207843d6821b093d021e475894302ce22ba038cc59129e110c49b405f80960f5c1e8837d0702109404f84b680af01640bb824d04d219bc0c086d10c2a16d4203404b80b205dc01b81b300d20f641be877f0f261e542c9855700be16a431e804b198a32f402b80750655012e02c8177006e06cc3ca877f0aae1adc034837d06fe012c3a184da80bf00dc0d980590f2a1dfc2ab86990d6e017c36884db04d2012a02fc17700d20df403183c480b305dc1ec83d106fa0dfc02f808700b201c4305859f077501c602c805f006e06cc1c1837f0c92194c2c14059810e01c402f8177006e06cc02c87750f61016602f8177006e06cc3ba805902ee1e04435896900e2021c01b81b30f522c542268944810f01c402f80590472021c48a80a7049a093c47782cf1201029e02c8087014e254402f803703661c641eb837d13aa346435e8b7912da251425f8cbe814f0164043896900be00dc0d9837d0426207449c89d50d7a11144a2408780be00dc0d9837d0d7620744ea407180be00dc0d980710f3a1c7c05386bb010d029e01b81b300e21e1402f871f0f3a1e6c03480a7044a015c0a7814713a9029e01b81b300e2017c390871f0f3a1b8c043c14f13a901c602f8177006e06cc03483d907a21224038878f0c16021c05380fd022e0924648411780e20f441ec805f006e06cc3c7860b010e029c19d86b909120e0c0098019003a0dfc2c18abd0e9a09d48378223022e091207ec07107a20f6402f803703661e3c3058087014e0cec3c886b909120f5c1c1837d06fe330407e85830e9a41bc11184b11dd6120c08bc29f20d20c6207ec05f006e06cc038878f010e0cec244805907060e044b588ef01fa0b3416b906912023ef4111831881fb01644b4803703661d9c02f80710f1e021c4778ec310161f2c147896b0d0e095a053c05f0bda01640bb803703661d9c1c183810b1a153c2cf8fbd12d225ac47789010db60b5c74c407182ee1e0402f8037036601c4043865303d5021e14e83d907a21844180870a80e3017c01b81b307b20f44009801d0e4e07ac329860b0f4e087c054405f82ee017c2d2803706fa017c034805906fe233411a80711cbe2064730407180be01c401b81b30f4a01a40bb829b0b9901c602c805f02ee0c4445a8915041e237c02c891502ee1e044358069006e0df41bf80751132051470888191c1d017e467817706fa0dfc1dd806900b203f4032805f080e167c4b3405f80e20df401b837f02ee0ef476780591c2202047308cb700be13ac034806304aa06cc1eb80a7010e1f0c1ce810f069a109c21582e3179a08cc76f82b30246145464f40a7806e0df465b824d03660e0c1c08711061a096c3698889020636ea038c6af02ee1ef435d803703660df41bf807100be4c2c1f583e91db24e34769407187ce4c2c02fc24d07ae0f44139804b014d0166100813100b205dc1ec83d107060df402f823b0c2216c4354855c80bf01c401b81b306fa017c32486531df64834770405f80e204c402c803703660f641e883830702182c35481170d5a1b5410e870b053a1ea47de8971122e240c169805e843b01641e883d90262182c08b86ad0daa01c4166830100bf04c402f803703661d9c4b789710882245a08bc3d107b2182c3548037036609c434281170e1504c602c824d006e06cc100872113aa09c49924059840201640988563006e06cc03483d906fa1c7c38c8721043a053c4ea8d1917ae331c825829900ad053e1be814e826305dc009801d042604c214cc2250dc5016601b81b306fa0dfc100807100b2194c92d4059848a016410081770026007409883d107b2182c04f821f006e06cc1bf87b109120c1c1ae420180be0df401b92e880b3017c01b837d25d205dc01b81b300d20f641e8837d002600741bf823b0c2216c41df806300b21a9c057407180e2158c0bb82010622180463a42018b1a05dc0348201190a08b4124c06503750916383817684470f641e886a30d4e182a0f5c37d06fe0eec0bb405f82ee0df41bf805f1596017c2f6803703661d9c4b788cf0d5e23c40f58c850f5e061c03482cd0d6a08c40f041eb82ee0df42dc837282631e0405740fd8d2e05da02fc0fd06fa05dc1bf83bd006e06cc0f5864d00e2)) (q (ReplayFast.packedGroup 6 0xd761dc8bba86b7151c0b7431fa0560c7c80c43598bb614a21abc3b9259211fc04a90c4868b179c83943418c5e08e219ac6130e421982198c50902850cbe5dd806516410cb623c82388657194490443278a1a3bb2191c11325dd0c7e091873909a10c661ef82f8829f176c3238bd7029d0c5e93080fc860b0f8c182431188ea03f2187c531061b17840ee945e860b4d648d48cd28603176c89b42f988de091a17ac419084240f216ac2d51a960d446d542f3824631aa064c03501910bb6381903085c3048c9df42df83ba170a16cd3c1050a037ca0242d5869a4292168c011058f081c0e842bb8e42194c30842b58fb2148a0a1c819056a389c5268142856b20644118e21056a088c9288e228287050c40c8d31189603b471282bb1376383c01283b9058e208c71083df1f360e4c2a9854b082e126424a8276858f050c40c8d311c4a0aec4dd8e0f0772389c71482c71c423e6c2989190858f309c91842bb9032312c07682b5029e20644118e20856b309c1fa429b8c960a6a151d19b09d10a7e0ed8c0a8537077c38a9214845344641144013802641ea14cc013151d0a5600985fa8523004c54d428f80262b1213bc013152509ce0099110819b004c066426980263e2a130c0130751095e00984d2849f004c607409980260262126c01323b1092600992ba848f004c82142458026409a120c0130dc108f600992108477004c2f5423980260f72010c013004108ce08583f8845f0afc10181d28453004c0ee8a710bb63e2c10393750a6a4d1c161816318ce1a0c322847700ad089e00985db006a3e2c10390190dda404c633863f0c8a19241a384dd00ad08964118e3a837f158c2c8912b0c7d053e00986470bb60f8c7c5814f037e19ac2b8925d0a5d088e00989bc843f006c04693dc843b1944a2741478a7a067c0a3421b8aca067c59442138ca644e2100c1fd00fa1f1400b92590bce075c01e864f1ebe4124a2082410dd604dc884857483d71aeca1741778936319c5b3414da38e23f20a4c46f2225050e40c81491c4207ac70783df02ee38940d08047009a000c0a1816a8293004c0bb8e25034205340a48a4d1c4e192c0f58e0f07c207f47c591d1009a00a403f924f09ba388a025c01307c2449c54281fd09363e2c53486e11f96326413f826d04f211f402541eb82ee446c712418f822a42f20bbc013031e05340bb8e0f07be49448368e22831f05340a4864f1c4214041f983e91c463fec0c741b38b3e0e4a0c7d44f1c5505de0a681490c9e312c0768f951c4e126c2b8814f211238820a7c0130bb60f8c54f913e829b483471441499be606740238083009a00a49068eef1c51051e2fa817105ba08620a1c531218500e606e80388263004c0478886822f06142d08fca81fb004c7c640a78bba456c51d40a3828605240a2814113e1027e35382b4812f14644ee40878a1a3992038c351020a2a92034c69315ad016e5218087013e021c4f880690e1e291c02d82d9012e287202dc6790ce219dc33d80bd00b601a4239870f096e0f8c5228a470d0e1d9c04384810daa1c2403880a280d3016c522808708e6120436a8069059a1c5c52384b70d0e0f8c32f86630c2e18d42c68a490ed21c2492b881b04c220343614069810e19e433886770cf602f42398069096e0f8c32f863501471bbc04bc1c3141901a6009805b148a021c33c86710cee19ec33486df0dca292450e80691c1a2a4c3b884a9143e0c14056405b8026016c38b870f0dca28740348e0d0e26029c36f8a49065a091c7f28a05010e19dc8968a410cf219c433d89f10daa19a43e1865f0cc6185c2d78a93147e12a44038a2b0ff21fec34a87d51052310c15d874b07fe0ff404b405b810e016c04384730cee029c25b83e307be25fc2408a4713e2045c0518a3f00ea27ec2fc912d14821a3c3348141064a384407e87670f0e292495f925681fb3fdc32f8a050c2e18d414888071f8a292202dca1f05521e8402d40a7810e027e114897e810f19e433886770cf602f44f88473090228545218087014e291c25a84b707c60f7c0518a3f0d1e045c07e809f041a1b5433b87670f0e1e8432887091492288c50f881f24ae3f443108ae914820a444e08a04822f0b8416f8a1b14c2287a07ec68f142a19a407e8a05162e16f47fb8a1f0cba1d9c3c383230c2e495c52440fd8d1e285436a866901fa045c3b387870f421c2450f8a23103e0a4419a4117942a1b5432f86630c2e168c5208645100e1bac3fc8a1d0faa268207eca15041e287c506897f05521e8430286cd0cbe168c32240a7810e290c387809f014e16ec51240a7900202b2051c6770cd208ba04fc2271449021e52186790ce219dc33d80bd148a021c36f86e50e2e1c4c3878a49143a01a47068771143e413c11e897e810f29145218a150cf219c433b867b017a27c42398481148e12d425b83e307be027c04387770ed2287c52486eb03a618144bf409f948e19a416682e105be286c1638a1e810f1a1c36a86770e12206c40a880d1ff2021c524922b0942185c52089c1140a4cbc998858d1f5228fa043c8150fb61b5437589a1143901c63758a1d103e3f4440d880d0d0e1e3c3a68a1f052a0ca4361820d0a6501a615989f105a20b6416a8a1f264e291a02fc0130312063c01040598b3a3f2a02bc013214646643b0404b827a23f201bc19f1b19) (ReplayFast.packedGroup 6 0xe24111813f0536489c11280811b763b7c7308ee1020604a40cf90c9235a3b9c0039101060102261128227013e489c1dd809f053608941138089244e044488d90931ba9022604f829b044e089404480350676056c9138f811e460f64088936687b315247954089813e089c91382250102022204fc29b08060f641139227044a027c76e8ee1090e067c76f90c907ba3b9a04fc457013d121e25e802302220994279848d081647dc6dd8ee1235e03940cf800723c5100e1138225010206a404f8e6087b30a6c1139227044a00d404085db090e3b747308ee1033e0cec0ad816904aa12842798c090912102c3e1811928550a6e1139227044a148c1128227189e027c7084227844a012c6658227044a012c77f8e1f02220a6c6e284630806012c1128ccb07b10a6e025829b0a923c0214dc04b1dfe387c0888ccf1996176c22e8c0908160a6c201cec71d9d0a6e1f084bf24f508968228224813f0a6c04f42258a0e489c20184c704460892263c4030a0e446c263452d930201e2263d22724a2390a201c50701da100c111829b1046384a201c50701da027c9288e14813f176c8ad8389013e100a1eccf5d07b1089688d8224853f0a7c263452988c61302243c03b07c2525c243915a8a47446c7184487a7020ed41d58c9c8677008c243429b804a0ed41d58bb8813f489c01d83e1268a4e041da854d075a16041d58401013e0a6c19d44038076176c1f08025268a4e041da915b075a0eac2018c9d200a3d8421d812104de45aa285c1e3192d142628984fd1e31141e822814289cf0d3486344db870e05bc2058c9a883b3c2c20e8ed089a7067c10c44cfa23651e2263c64b03b63dd47e3904887a34944769433b9f6a0c168e081b904de10ea0d8c413081a1f4a09fc3e3098d012e18281b121020c142ed864b0362308402581df041a06b40fe849b010207ac8e8857907a20c142ed864b1842077c025813f1032134c19d94991c210f463ad83832556053219dc73903be20641e88f8503260e2c11f8531067612ee601860c87a309946938d33097635c20d8c4cf00960f44182820d035a06c41b3c13703b6289a0d8c64b03ea076c8a481eb1eea005c0af902b20323f1c85981b106cd134e18288191e4235bc1f6802f21ea126a268c4ff1949133e1f183d1098f11d413443d1860a0d6632581db1eea3dac8244227829e0f8c2ed8227040e0774538830d26ea274c1248fcb0c890c161e8835907c609a42398471060a20642638c53189e47e470844c787a20d6418284c7099e0f8c134847510320e6c21584f9275a36ec61783d8899f0f8c2ed823d10320e6c76f8ce507b1131e7ae881d029d0c1626384bd22360f441ac88191fe6102c2678e31290e0c146ea44cf87a20d644c8814e898f446c1e883591032088c7958ce5029d0f461e888191bea131684d8d4287a3131c1e88819099e3e1c262911b029e35ca267c4c707a20f8c40c839b0bb63e1c6a99161037612741e1823d1ae209a4215847108722c1a263c8191f0e131c8448d52898f120402588190aa20f8483086470bb6261460a8c190482499c87544c59f0e30521acc3d1009620647ae8359211239821acc04b1eba0f4440c90891c22044410393bf02464f2c24c8edf06b23b9a1e8c8191cfa0f447c38d6e89870f840138551130a269412090ea87a320647168e7d0bb6081c9df8123098637441e885490f863c8427c8ca31799130e02586470bb6081c31f857920564efc1a3881919ba33847168f5d1dba00d429694871fe63c84205814d09be203c06f85a910090af60cd820f0f720b8c17587df0db60af2250c5491dbd12661aa850b02ad05de1e18abe8113446c740404b811220641cd8177035a12640258e80893305dc24c8089035a0e6c025c1db0095126640c80890932455c6a1449982ee0e6c24c4177811220641cd84a102ee3a02250c0890942206488d8e608777446c791408981120eec40c820d093a0e6c1e1867487770e6c1dd849989460f621ddc81907763c8c8448ee087770e6c1dd88190932083440c9089033e38442828489040e1f0c29681dd1691126688d8edc858f4f841ff418186aa425a044c6491032022479182c71e6d022632481810736126404483d9804a0f841ec44c18222417224cc81909810b1e1068e310222142c1aa8d0281130f841cd80890c02430a044c08907c209a42ed82c7040e3a4400b93428113077440c839b030202242ed84988113022460c44c1a236067c77390c91c2112fe64e823889770fb4267449f89761f0a24ec49d093e35ca25dc2d527e237d2250c39b02ed127e24e819f1a8512760ce81a11d01012e24d86bb009512661638011045112569a08d868923042c25d4489a59e0d34091903b0421121e047802089070f8c9c9447f8842472a233c41f216247ac912444381064262220c7670a3910be4f38063149d107623d8ea0880f0f0c04189d086a71d6451e41a383460d4c10c430187c61924180432d8bbe0cb2202c413081a1f721ffc05f15790f9e202843887bb081c1ac43d9a79a08a411343d78bc20f460ee92bc84530f842ed81dd045103be633846301de00821e0d4a7039631aa1d4c34716610e5609190de870706ac0d8814c862f0c5c8da43818a7e40aa1bfc70d0f510df6381849120510dd693f814286d700941dc83df07260e5420e854b1501))) (q (q (ReplayFast.packedGroup 6 0x146c80880f904ae37740908ac684af1d9c28d901103be2d72115c8231e85044e3b3825681f301cc24d80f90456044c54a876705aa1cec27f801d0a3a11da089c01d1d0a50746ec835509fe1d9c08987c327de431a115c1db01f201cc24d8441003a2a543e182ef07c61d9c00e822b0e762a543e1835109fe043c9f784c715c604d45a38a8d243a129c0788b3716e20b5c59f444183b61102243d0352015110654a801d0f860bbc05d873b06a20f8c27f8767088200741158bab25322bbc09494491b890bbe1a884ff218e048c0949428822714749eb40f9893613fc3b3851b01f2128424d807301f21f0c1a88113021e020457f8d6e8227044ca3840f980e6126c3b3851b0986007407c873b09fe121c5f840f989fe00747938e8508ba044495786f1283a12645a58dd90246034408c808f1f56028c07c82ef1901130e3b3851b093613fc039801d03be130c39d8f2708ba1cec27f8111158e123c3b6811902ae04a46ec44c38ece11dc5f883491fbe4c6c54e8add047d126e0398767003a38d439d84c307c6126c6fa8a950f860dbc24f825797661d8c8978b2304ad126e0398767003a38d439d84c309ee076c1f1849a898f08ac5b044c38ece146c808801d1c6a1cec23b8bf10ec644bc7ef931b171a2fbc16993750f8512fe6368cd48977263c11c449b803a126a250c36f05aa2e920d3c1df034d126e11593b084af3f7c1358cab04ad1226a18913e890f1d8c98d937488ef2fc49f38ba4862f076c18b44739dee0fda221c1bb093a26aa0a7c14f08861dec3b98bfc8887053c5d9876f175d10ce79384f11e5d10763b1875d04d619a4366439198da505a01bc19d006d08069e68200834f069c1c842d187c626c213ac27505a1100e23b91ba812711dc04943dd8c2e29921ecc3df17890e4608f868a86cf0074653428d85ae0a3214cc98d05310b7e1d9839085bb263416f42d184fe298a049c09308650aae0a18e1e853f39bc27d8e7284af0d3c12b429b97e22fbc3b68ba484d31b443d4425797122e0416b8bb0809b1604026422993da341c553422384462e145c7422384460b7416b8b8684472df41698b7e82db2a2c5568a78829f2fc45f68771174902265998b5f05ba2d0202bd2a125964192026cc3b232e0eb2025c51913510076025801d009a332c02b814f003a012c0268eff00ae191c6678ccb0bb6081c31f85712112130c7674057803a0134044805700963c0c88d8ecf199e332c2ed816d04520774168416d80963c0c88d8ecf07c2110a02bc01d011201340258f031ac2446c0b68ece809b306c02b8257009a26446369144809b013400e8057196632dc12b83e3011209a41118471078a4b0494890b11ec2096c210927484af015c1f1909901120aac041424982d6000c826405786ce013400e808900ae354c1f0820d035a192c2ed804103fa0f6403f91d1068e095a02bc04d003a015c124416d87c206843258f8f000651ac0b54057803a05b432581fd23a242441a38123093615f402087c503420a6c02b841d1db905b632581fd23a242441a38123093615f402087c502da015e0d08f8f000605ac298805682db07f484883d9026e0f846dd40578c96015c0ef84ba80af176c3258bd7041a06b43e18ca3053e0f848ad8057224e182c38c822d02da0484539429fa9663842124cee11e460f840fe83d9212238c479580538246044475e404d81120f7488d8089003a0a7c1558e8119da12747f9804d00a60924205800301a219240b482191e6e09541a792750f850aae10681ad05550f7600e911b1ae50a7e00e84ce816b1bf405a835102461f0417342499f120a7a038c10f09a10076044804b003a09240388223063749446b2424980e203b42ed824906350eee041852c863701c4044801d04460f8c134847308e2494463680ed1b0a446c8fc8d5686031cac54842498c8e15dc55d8fe10bb6191c5eb83e3047209249308300803b494400e429f98da176c8c1913e803b01c414f80ed029e088c00e91870a620c34038808907c6110a14fc223053d0aae2ed864b17ae2f241f1849b03fa0aac1ec82690afa42448e88471049e44fc1a38555027a032c2f44071811201c4411831b07ba0eec2018d55083a35143a481e325d510761f083d98c960f62201d11b07770eec1eed2511af50eee6be857715761d4c7fd8d8286374944044807110460c6c03883678112433a18dc367223606841dd864b0bb607f418d909123a213748ad8e13205e3bc21ddd03f1c710d9e325836707760f848738f3f07b307f4134909109ba47421ddc2ab1dd50d9e325838503fa0aac84891d11e7e137c2f4435989aa146a157c4df07610a6e08584630e8d095e02b82af07c2176c3258bd72092076c7ba8c2b097e3daa113c6c10d96145c5f640719046012c0448d6300e239c40ce903f028501c666880ed0bb6192c0fe849b0c8201c41138f0b0eb6446c78685790706053409f836706b1089e1f483f309fa050a038c5db0c9607f43208cd101da3b441f0915b24a23c2c20e831b14d2095c23b84dd1b8e050c789912722da01f42898eb3024208c403842258c824ab481c413f83be4aaa04fc08300f5022604f80890446089c9138225027e446c795413f85360eec04f8089027e089c913822522363754a0e8f371f120c021ddc2250102089c9138e812236027e04482270ffe) (ReplayFast.packedGroup 6 0x3b240e483b5010e14645dd84f909da38b20e4c043080e072420f8224858f19b486b42258392009494285310086021c11284f91c620aac1f6842b22fa38d42f7839d0b9e459a112c1c90086021c16a82c705560fb416f8749292a3dcc23481e3044a38d2163c2d505da33241638dc485db0b541f6842b275a0b7e6648749292a3dcc0f18dd9079a08962e7822485ab38c4781842b275a33246ea42c784ee001ca0941c9810e072499d82d509da102c28c8be1181210ac15541c9804a010c04381c905be00d481582070bce4efc1d482c70c7d0b7e276851913ba254c9f98f35033e0cba0e4c5191c5a072427c8b5d2916401453f81e081f3056c13b409787e2132c87786268087025c07c80870106010c71b851d1af213e406b819d12fe26a48e192ec8087434c04183b30a32009c16f910b203607142bb86bd0d024014021806721a2473436485cb147244d216fc2ed05be38d2176c2ed13ba13e471642ed8ba221248eb42df89f2277204bc08701f20bbc04182df09e6120404b42df810e03e417782df20fe107c17642ef9a664d2415542ed8a62009c04182df218216e417780d12916453c0418d6105da10ac53e89b285df423c17680d7033a25ea176c4f91ac248ec69342df9dfe426c6b742d78bce3bbc103909f002e00f481c915520250b5628c81c88537032c9df4243804a0e5c87286c6839338b477f84f9291903e681980f91c5a0ee4043851909f22eea07cc08709da14641ae408781f20a6c74a8087149a3a4a0e1c1c90386090c11c429b810e0a6c7a682d522363bd216ac08705363d3472282d526ba361a16ac0f90536206478a83b51c8a143c5dd8ec90a310a6e07c8087149a41147214227876a009400f8227139909de0cf920a8457108420c8276838b0ecc2bb8bd3172103fe20b903c810f03e407f8df9103239cc64580ed0082021c80d8e9707d647c4744828d038903fe07f80f910323c647248d1701da14340208ef920363d4c1f591f11e8a0a6c0e2c2df010648940e2921a81ff03e407f850d1c2a2064769822b0106355c87c921a8457206476992271dee49fa07fc0f901fe03b4115829b0106206416a8c6d24360b7c91281c5838a26da16ad20d1e2d0a6e0768485051b0f7c1dc80250726105c95b8553071231b481e92248457403c28340ff81f208ac40c808301da03fc14683b300824a444e6900b182215ec61d86c9136e07841b1851922610a363f6814323e23c2a07fd00f01fd08ae07c802501fe0ee400f9227139a14644eb826116ba07040e381e121222e3416680cb087619e43b28bf1257e1f8a07fc8191e160cc41fd40f981f2143476f40f981f23cb407f822b14a23cba115ce2f19d233948078f0106d608aa07fc0f901fe3cb47908e7f1c5e4b1437f86f5258e1f0c8c885310ba2185c0888ce319ce14dc1468d710106067482089b71092266c10a82fb03c6270c90d82b90fde1f7c87983ce851b38bc790802507720e5c2058519051a14145ae428d9e4238bc0888ce319ce146428284c1158e117c18382fb0fa62e945c687df057103fe07c8f311e5e403c7808e2f01fe08ae84d8d7081ff0ee401a8025201e33a467285e724ce40ac10393bf213e1d3431f80ff072e1684037948b017e0d5c09e40ff99d2339487540f99e5603e476f853b1e5903e679680f901fe3cba113d2d904c103e67968e7f01f20f7c795819f0a7a081c123845b08ea38bc81c8dd30246040ca03816a81f303e479680ffa92a3caa07cc0ff1e5e3c847968f2b01f23ec429e81e116c9044e81483cd0a0a0bb207fcf2f1e423cb407f8e070e0607845b540ff9e5a3c8407cce7f1e5614f40cf816b0e92001c0ad81e320260acc16091851ba501ce05a80ff22c21d9c808801d0ece02d407f80f900e61cec5f84073844e044c00e8767016a03fc07c8f5d00e63a146bb822b051a3f8c3ab8439291a3c1a146c7670612053c0ce8f83055a2c82115c55107c244f2113c0b505aa03fa089c0b5222a03fe00e82ef044e044c03984f7003a3cd474280b504561cac3e1834f174a03fca484227803a1d9c14d801d00e610cc146801d08663cd405a83e10ece2d742fe8226851b007416b4113803a1d9c1468fdf00e602d417883030e7613dc00e8112860713dc39587c3003a38d41a883030c1241fa181cb6901fe2d02178c01d0ece0bc414dc73b05350bc600e828d00e63c9c219845d003a3c9c37892af1c690bbe39d84f702250a6e8088112851b13dc05a83e1003a0a349c7422b8ece2fbc089822b0ed20a6c5f642d78ece2fbc089822b0ed23e845f642d58bc2261214dcad10822155460041138ece2fc49f38fdf022508ae3b3822a851b1d9c4ee823104570a6c089c41d153903e65918fdf130902d605a80f90ece00741158edf1e5e38bc73f837706aa0a341f18a951c0e0dbc08982170c3a188c1e7845b01f90a3607c822b1c5e02d473f8355003a3cbc3b390110a363c842508477174a044439e8ac706160c0c1788bef17062e34146815884af17f489f40b581f208ac71780b51c0e043c00e8f2f20ae048c05d94491e0108ae07c801d205e08aa05aca95016908ae6348e46816b1d9c28d901101f2095c16a822b1e42044416b8e070dfa123c22d808f016908ae3b3901101f2007495f822a85af044408c8ac685ab03e400e8e471c5e344c71c42578ece)) (q (ReplayFast.packedGroup 6 0x38ec53783d98a1e3aea1d5c3df072b11d4123435787be4bca0e7c1cf06ad07c6020944916ce52940f88561290204f21bed44904961bb407e435790320d5c76c936b02850d5e9068e1b0a1e512423980d70a1e048c09b91531b850c5e32a831684771c7c32b8356839f073c0a1920d1032143c06b83f30fde07cc3a0802900fe048c09b81550206373a0e7c823035a10040e7823b06023d42197c27f27710cb61be83f2860331b407e832d03b60c0211dc46f21a60f7c636939907b2414c11d8e4f01e63d5211dc3eb273211bc1ef8394839f10040d690d3039e48342039341149a3d3a0e7c46f244a17b41ef8c6d008207cc865944907b208ec829813b026e100c1d8852b04da470c9068561024611bc2f683df004e41fc1d5839f004243948ed83c905960cbc04284b1039e040428a865b09b208c46d980e91bd9101e5268e4c880711bc1ef84d70962476c83f42ed85da0fca200d20d0783411471f43ab87be11bc82985ed083e0e5683f91db261612c21c4c3b30756003e1d983df07b208ec1c99279001e100c862437d89ea143c722437b87be0dea176c2ed1e810dee20f8cd286e748346a4433587c217840ee8b0b1bfa457c19a42df85be352a1b5c8191ad50cb6196944886bb361c9a08d3a86af1784a3a434f872a5122198c9d707e50cb612586ed161503de07b8b0a814f0f8419685f7014e43aa197c0ad237e0974830866907aa3ad40eb432782c6074218fc41b234d0c2e2058309804e4d2c55f855107850c1e0fe807f002e50da121c1a11c9507ee06b874127b60552033c06707660eac0fd40678c9e0ecc5c88577075610dc21880670c7a3f843ac8f5f218a171a0fdc64f076607ec12142af8c9e15dc1578642860b293470b42bb83ba178415d43038582023c08c9335246e42ca178c2b902ad0bbe3b382df8c9a010a16bc035026e0f0419d42c5a0520f340c74291822a4fdc162837c851b45dc59680aa84e7198c00e8660844b20640e44221949a3a2a0e4d20d1cf1021e169912080a70f7c11092848087014c021808724a23a0a084c11f2319014e043925100a5017e5268e7480a7014c0218d4b010e37d402f81090e46143473083df1a8631fc0d6907f083e29f408f8dad09720a44234812902061d1c23890c50939042604380431a96014c02f80831a8637d473e845d0222072488782d71d09017e6fa81ad00be089428681091cc108966fa8e7d022213cc2868e610a32265c08c8dad0252420c4d18e6f23c24b7a02fcdf5035a17e4730805f0213042473784f9085629f4139405f8bf239846fa8e7d08ba13cc28c8225076a017c9138e8507e2174449183ce80bf17e47308df51cfa146402f822589e604440128e6f08560894139d3ad1b59089608c808f1582522c99d80aa840b438c92240538086021c286925100a50426177828d044d014e0298dab1cc237d408781091a86020c26281c985be39ba084cdf51d920f7c73794871b5a042423a917d048e3a12084d0331d01014e9288dab1cfa1174276818e8087021c021850d00a649447714053844a04242868043010e354c70880531f2636ea029c109010e010c029850d186a38446a990870f85042611280430a1a021c0298e11196232d42408273040a0b340849227076e3b944e683f10ba2464496285630a8214dc312873f26be0deca0d41099dc204240e4420583c20812139c0430a1a021c0298e11006a32c465a84811d9e0fb413982cd05e23b9427c842b063d0bc61bc910f0172464496284652925072601a8ee106e614f40cf81c9292a3dcc4f2821900c23b941e68a4b02a24f7a139cecf1c221f0c0f0810f04e6046ca438dba84e738443e1834d1d9e29ec189843f25fd081670887c3021e0d3464b8b43150e078c81c83130236199a029c043010e014c1028ee3249e3bb2102c0530086422419340978bce081c8684053844a143404b80530086021c76e8ecf07da117401a8e1109e6443c9ef8ee4812f14340218053010e354c9a48ece80bb03348504053810e4944043804300a63e541f28edd08ba01741db92271796273477284270ac6025c2798e1080bb0dcc77082f104ee52547b9853d0e92056c77285cf13ca078c9df8205252e017492082730279014e0218053010d0bc60e48ee080a7020c286900b1dba354c0298e1085df0f7c9a28417076a433435383890756477a176c4ef09fa38f2145cccd2059090e033943a8087010c112d251010d06fe200828a8087010c79d8087044a090c0df9033010e010c79d8243044a06fc1dc80251e0a0fb47198cf519f23c9422e811109e63024247840b0de20e4c96483d30a62152c2a982ed0326146421593cb290e13240918dd70e72023c7d580350f5a509484e871c837f3c147198f33037e3c9427c842b275a33246eb41bf833e0fb49a985cf05da10ac8be839d037e3ce2176c16b000e056ca098dd7006a04c2121c2251e0a38cc84d8d74844b090c76490d30449090e7198f2508ba04442798c09091e102c37882ed004a00ec1da824325920eb421382ef244e3ce41f8851929521322177c5311e66067c0b5800702b6504c010808f1bad0bb671981111aea020c16fc4612015017e1da803b004a0eb4363900500be0b7c20082c725910b7e7b0830485ab10ac51b8be908a62f420e4c53d24d1010e02181c9044b020c22141c98392) (q (ReplayFast.packedGroup 6 0x4e6427a8d5680cf017c02a820d21f24baa02fc05f017a1f3202fc81900ce017c05e8300827f0eb49ec83c480cf02f43e68066824f142c84840bd803a483405e8127049a49446c44127a41a02f400e8126817b02f400e8485049a02f49068819003a422478840bd80ce483405e820d01060e2c2989251061a402c091801d2732381c723810f07b102f690680bd0082019c106801d0106402ca2c8123241a422471f829f1bc502f62f69251211204ba02fc06700aa017c05e828b05a502f605e801d268248346c440bda4a234da02fc1cf00be019c02a81ad027e4e64157838518da010496e939b03fa01fc0a483c525224b040268361023e096405e413f80ce015402f81ad039e04fc12f92cd1f2a34ec9d78d2c827f0074636838516ce04fc0e441f5a4b22a820e7c81900ce01540e7801d0602073c16f805f00ce01540fa80412956089400e828b9f2a12520e7c0670c06015403382ed00be073c18d837d05150c6e9068d3c85db0b7c22c805e85cb12c438d828e85bf206402f806700aa0b7c176831b26ae0b92176c01d10320bb4180cf951ad10bb60a482e5803a3e54a0642df839e017c033805505be206418d837706fa0b94145c28b1f2a3642172cd3d07f234ec69b83eb0ba20b9216fc1cf049a019c02a82af9f2a0dd2112d11b055d073e0338055044a073c00e825e85a73e5469d42af9a724d5c0a1428b800a125212fcf951afd049e8448d8080bf019c093805f1a8d049e033801d06e5019e0338055024e143211dc3e308ea046c25d9358824f019c00e812704760fd2093c12700ce01549cc814327ea40bc6a5423b87d60fa474b4225a1120152093c0552112019c112801d024d089603393d300a9019e03381ad044a0074126825f103208ec3f782210a120fca12fc143047708ec0f8c01d03e108ee6368316844b0154112823b1032097c7ca93411e29097e02a822504763e5412f934100aa446c7a6425fa6ae3d4211dcf951c8a0fa41964225844a019c02a823b272220640f98f951b9a040c20040bd89ae137c21880bd0e52190411a831c8477019c9c8822500aa5124091825f03b23e5411d425fa89204ec0918c6d00ce4e441128055035a097c1458f9526d637ac14fc10307b10a2e08f81f308de50dc123801b0022057c0a6825906c20ba4254831c84bf5124091822500be08ee6db83d8844b01547ca8143241a393c0a4943484430f8c11d412f9e8600747a0406780aa019c411801d1f2a04bc17683e91e8104be7ca801d10323c3c71e81fd212204dc0978400829307f402082af2121019e02f8055035a208c033920d0292446c7a441498292318419841499032052478841c9878a4b620a4ccd1027f19540f994490496076c4e981370276471c1c1813f22ea32a2033cf4b07d649fc71e405f9f2a0156033805510323504867806706e6015602a80670b5a017c00e8e69149a399c7fd8d4b0c9a025a02fc06700aa4834735405580ce0154867801d103239dc02f8055003a019c867881902924f141fb829f05bd052602a8319029101560a48067044a015486981bb18da01040e481ad004e430420f907f051615542a691432162093c08d914b086a0eea02ad0d3035a088402092eb08de489431b83b1086231b41ef91f500aa45bc63787250cc2097a0e4c8190392434c526920d1d390886020846f244a4bac31b83b1083e41fc29380830806402a0a4c067104620647388149003a403c1108e8c8517197474d80430d8206843b38a99165507161ef901b17220ecc00686bd072632340e2414980ce208c093d20d1d1d019e0938067029207ee40c8d508293049c03388231aaa05240fd8d59003a29346ad41fb80ce049c4118d5526ae05220f8c37d273207c20a4c149273249446ab41499aba05246ac94951ab505260fd81491ab507ee6ae80051a5d052632a939903b6178405a82d11abd019e411812700ce05240fd8819003a35a4145814303fa2064860907f24fe167c61e902f065635b2145ca4d1acd07ee411812700ce05241b5900d028602ec00291611ad1052640c8d6280cf049c41181ad03f60a2c0d681fd2122019c00e82d3083e49447fd8d871b26304c0a485e308050b4e0d681fd2122048c6368067149a41fc29882431a720c04695850f07920f2c1f481030be636141cf80eb02ae0b4c6a74301a4fe34e2145c1ad024e208c0fd828b07a20c041ae43d1a7320dd66c8936b1a750a2e8698a4d1b1a001469c424382360a2a0fdc1cf003a35fc0338a4d1af9073e9068d80824f049c40c81cf104607ec76883d103fa20640a1840102064e446dc41fb824e073c0fe801d03f63864200810f0206382c8408dc083f7073c0939357208a0c12093c1cf1046090c0fe8819024e07ec1ba83e907563c2a1bac3ab066107ee0a188190a1e0dd41f48dc9020607ea093c143024e04dc944807e824f0c640a18819024e100628781fa848706b441181cf03fa007484881230802090c20383e91e8239141ec810f0206382c53e8de6880f00740fe9091065a090e0918c6d201e007409b84070792090c18c812f07b1090e00e83f91c7a0e7c6db82430e8d101e93f801d063238f2200c1cf03fa4244091900f10461004203841107d22934721850f075640246f24411a01e29341f984f524fe390a203c9d707f5100618c81fd212204dc091900f149a) (ReplayFast.packedGroup 6 0x48428285070a96056428c8265154a13041898447087e2b022ccc50509ce048c249c34d08933ae4635400389f60fdc1558f5d0602067c86a856522e20864001859902d2111422484928aa3049c283854b0bee4224076808307d210cc282834d13920f842f085510bd5049e283854b0bee42242fd85070bfa0fdc28284e70246049a2fec45718da1d5c585867308f2089a2fdc0ed01061414805812309cd17de02380830bee017c28285f9a136035c14f940102a917de84483230be70fdc0ce8f8505561d5c90d9105060116e63f783cf0ba216e425f45518aa2194c9a58e9f130909260ce82488bd70afc01b90c3063614c49fe45e38b0241fc2a690b11615177e0ad85de8a07140c0c045df804606d430382850a62037426d431584b20c522eec1d91ee903e600e84a721020b0402f80f92025176e2838c350711173600e92e88b97172c2624233822208ca2e5c0ed0286322409744ff89fe0d5457245c7869a1c0c17345c39d9a141a2e0c72922b116f637d870308c1150e2a1853d07f516ee33694328b734d24261448b8df2140c24545b788ea08e20a5cf95094d028e05189e9029629622dacac90ec20af413c8fca8b63262c53d8a7500c2083c533414b81a205440a544af833e0aba1b1c519095d0ac61989179071106d606f86c9036a09641b182b08b5f0f7c013841f0236023c53e946726b1052e4fd8ae50296297a2d6d11b098d169628c897f0b4713e42828442837f06fc4ca45a18a222a722cec9fd13ee11144fc459587aa17942f190eb0731164e5af82311751164629e820487af426c9ab8410851b047c4c540f58232023c51a83d7237a057c07a828c8b1f4224239458b8a2214142304585821e0552053cdfd014d05e635d8178817b13e405e42db85b629da18bc62d062d11f600e82ee83df0fb48f34045808a07ba039c4bd00e50af61ed90ba84032644100427582be45ea129c26d04e9025623e809484a305d415e405784a2015a10fc253043d160e7ef875d0dd212c22c0c55508464d2a2bec143211210ca2bad089094115aea4a84c48ad30ecc013943121d60e5a2aec0b50801153e2a783008aaf52549744553a92a0c022a7d11b07ed1276283805f0ca61b641dd4037806e127224fc037093d099601b826486bf00dc1af40a1806e02822a5c0371945152601b8c308a8f00dc6164541806e33fa29fc037182914ee01b8cf68a6700dc79c452b806e3cd2291c03719dd145e01b8c188a2700dc619450f806e33e2284c03719c1141e01b87c28a0300dc66f44fd806e336a27dc0371c6913d601b8cfa89e300dc67944ef806e313226fc03718a1137601b8d0889af00dc68044cf806e33a2265c03718a5131e01b8f32898b00dc6ba44c3806e3c1225fc0371e5912ee01b8f3a894f00dc71944a1806e398224dc0371d09126601b8e7c892b00dc63e4485806e31e223bc03718fd11ce01b8f2488e300dc66e4465806e3c8a230c0371e51110e01b8f20888300dc7984439806e38ba21ac0371ae110ce01b8d52886300dc658441d806e32d2208c0371d9d101e01b8edc880700dc76f4401806e3b9a1fdc0371dc10fde01b8e1087eb00dc65b43f3806e3b921f5c0371e5d0fa601b8d7687b300dc79343d1806e3cf21e5c0371cfd0f0601b8dd4877700dc71b43af806e38b21c4c0371b750e0e01b8dd686fb00dc6ec4375806e30ba1b9c0371ba50dae01b8dd086c300dc6ed435d806e349a198c0371b890cb601b8dac863b00dc740431b806e35ca182c0371e550c0601b8e3085f300dc79b42ed806e33aa16fc03719e10b4e01b8f06858f00dc78042bf806e3582157c0371e050a8e01b8efe853f00dc737428b806e333a12fc0371e11050e01b8d6e825f00dc6bc40ed806e34ca04fc0371a85017e6fa80379046017c90681430bda00dc928812e806f050c00e920d0a0e206425f803680bf41149068143003a017c70d825f1ff6394a01bc28b006e2f2c076809e8517050c00e920d05164114726428ba23648340a1801d00be411470d41d583aa448c010425f8286007492893f51c8d07be0af81ee828700dc4dd805f02864b9a004c3af00120eb20a1cf95208a00dc02f814304be489c9068e1a84bf017c18241ef8af607bc0c8409f886e027a0dfcaa900c627ba0bcc4310e220d8c3d587a909ae0a2a02fc05f003a141c01b86c70afa489c641838502f100ee01d83b5075a489c0df825e851748bc848425f853610ea0dfc3b5058e06fc96442258362209a0fdc1370546527a0e7c2d905ee015a0e4c1d9057e3dd202fc05f0a0d0716a07910e80bf00dc764805e817b041c9c391d50252472204fc0552275017e1fa83eb10460f0202ac13b0406424201bc05f013e00dc0fd803700be027c02a820d25d648341038d5c806f00dc04f881907ea30f40e288230632358a01bc1c907ea0fa41e581c5013e00dc0e780bd1ee636120e7c1c907be0be40e241c983920fea0e2c3f507d607141fd41c9813e14042878d34838b027ca2140bd97221a040e24037806e027ca058819013e00dc00e920d1ad5027e02f8055041a408482681e30052027a033c637047100de033803706ba03b4033803700be01544118d7f1ab608341c492eb220a362a01bc0bd0eae007402f8055041a4bac0f183f500be01541f58037042902f602f801d1aba0fac1fb85011aaa))))) (q (q (q (ReplayFast.packedGroup 6 0xebc27e8501069a152c557821703ce0b5c22185a32322139c0b3812b04a1015e025805107b2015c7ae846507b217f416b82a322fa110a02bc0350676008c047850908e2015c08c80f480af101c1bb80350676056c011808f09320ebc28484fd0a02141c1a6854b05ae110c2d1911b07e202e4273815908ca04b409580d101b2017426d82a30a8a14e4215906b1fe60e740be91c480a312641d7850909fa14041ec847106d6040c0258035004601442868473080e174496285ef0a621a3c02b82cd292a14dc23283b9101e02f40c08a170166110a05ec0350772203c28484fd0a0211c428885a30167073c0e282a280af0ebc24c836b0a1a101c08185070242325c55781e30326015c17984e680af0d3401a85a318d6048c09c939d02a6034480b844b23820ee432e8ac31e3a2ae2028c04b075e0dac24c850908e201447ae80570a0e17f419a82a3290e110a02bcf5d08ca0d342694051809600d41d7836b02061264203805100ae162c0c0846080af008c01a850908e217840ee89d3045e446c23281b5043e177c0104051875e0dac0818499080e13f4280850702420d3488d846500a2056427380d9024631ac0f18ff30716084420a840f0a72059c0ca82e315a60adc33240518206101c01a850908e2162c7f9840b08a2113c9ce93c1024601fc85080df0d9227d2025c3af0286035c0a192870931000e028804b0a1a12846fd849b0006015c19692cd0a324b341e5811900be14142e881111102475a02bc05f0a0a02cc231810708ee06a424d848d0816443c06e829e80a3012c00180510142015c061853309ae00d407580bd06f9042e0af830281d713d42a08505006a321c37a80eb0ba614dc2f740eb822214149c38c8708c610140d887df01d6078c03f812305e243b2075c215042e4bec0ca834b05721edc09280ea8187014400180c300ae141402580a1006a042c9668119058228d419d8519266a057c07d8303003e133c145811108562b02085c10b0ba204442828023014200d40c685470a92144ca4a85f107821bfc37a83b9232214c429b92c90816441c26083730792117c3ee88250406078c03f8123027604e48ee81548407085c98c8628839f0ee400f89cd0ad2015421b857b1f8106362319495091a102c88791910a624b241da83b9055d042e0888505014200d4166850f0a7613c41c1846323f6123c205841301ba130c1bc83ef079e175c2ec81b10a06469206ec023006a0ed43638397270a01bc06880dd01be1cdc0aa40c380ae012c028850d00060fcc1fa80a1006a030c05e83888187118c97483f50a0a0284644855708020fec88781b508220edc5e589cd084e15ec0618055086e06340a640c3a6e6100a02bc04b00a20284286800309f6129c1fb84cb006a015c1fc80bd8606057c19d4057899617440118463021617c437886f9221e0eec8c882ab0a6214f41da938106020e5c1e983d50ad2102c16191070dde1d3c21c40518106073c00180bd0a0a0144966811906c50146041811100ae0fa406b805080af0444041804b0a0a015c0618051098a0d7423181550246443c80582be80a314140aa812300f200a402840c38a0a035c262856b06ba0c6c231910f057e0ecc06140578106012c282851904ca210410180d700ae16e402080c10a59080e26293f30869073e05e8083044d02f60768083033a08547c281e324360aaa025c04b00be000c2ba80b31eba160423b81a90bc207742fe83350b920a7c1e59487065902ce02f81110a0a027c04185f880af020c2d2404b8406012c00180571eba16040118035048a17840ee85fd0166135c16985c9066a0df4a4383ea8167012c001820300ae3d740ee89d30bfa16242f08581004600d412280bd0b920cd405940bd84e20a2c16f81b9033e159457b40b381660f04198917d06e502ce28c87ef08c614145ad88c7079e186c05e87490609015e02b908907e5015e0118035048a07744e980b306061784117850500ae42241c483fb0e9247ec0f1840b268e073c74840b387ea31b48bc828a80af16340ee89d30bc208bc0888023006a091428285ed060602cc1588463211210c420e841106f20fbc8fd83cf0816103420985d70bb207543da815b00ae1fc412a835a8167008c01a824503ba274c18185e1045e04441db913b1796273406e8437136a09949c285a71d8e181c2ae404b8006080c04182270a0a020c02582dd078600dc05942dd85ba4ea428b404b931a020c6368757006e06ec19a804a844f141408890890866035c84d815528021042101c00309f6080c17f8f5d06020c4c21c822722fa0aaa189cf5d0996313c19a42ffa1120fda07ad23701e9080e0768083211217ca043c0870865044e18283c1290e0aba02ec023006a09145e583b7139a3b14407857b022601d410190a100ba0da417f85191681044e8488391238e032c09085190cce2a9202ec1c100b9021e208819d005e013a001c0030a0e021c02f81131bf5021e28380870a0a0c8c96781230926131496383e8810f13ec96384a68007141c2a585f70006027c24d83e1053e017c8bc84a11eba0c7428285070a9643548be800107960b5c1968313010e321a1f0c5fd0ae9049e0ad833a8007154409385070a9642242cc800286270f8428285070a96056406880350046091409083131616116c260840b24f602b43df915e8627) (ReplayFast.packedGroup 6 0x1d7a032c02507be0e4c1dc9345006a10fc032809d100a02de0318078813b49ac54c406587be4d1421f812b07be020428e872326ee1d9c012839307724d1493e84a3006a027403281410996077c0a28101016e01fa0a2c4cb028905061ef9345004a0e4c1dc80810a3a1c8c9bb809d00ca018c3b384eb094605040b9817d01e6010c81c817f0f3e18bc1148497244905f60be812902ad05f6267914482e7144c1b9833108560516040851d0ece128c08f914515461e94021414187be020428e872326ee1d9c0128393077249f42518035020201fc0818513016f450c079820905b1019601283df0726020428e87230ece0b341dc934524fa01943cf817d008501960328481010205040df80b715da114c57340b785260c940a28b0f016e13bc26f82ab06021fa43dc81730332159c7e58b1c837f0194031812d146216745018a290d220c941078a13038227620a0c06500c604b42408081039e077c0f7859d1402050410781bf142228b424b8601068219720f7c44d028a2baa0efc2ab085610e20e7c12d088e1114518859d140e1a44192820f1432293c0e0c6010cba18d430b9257146504b609681c1088e111450741c1941211345a9412d94162d5c2298b4e825700d403c40b9938a272c22289c6813b020419683cb00be521c14f4033831a0f62018c03103be0d7a018c01d09f200cc1bb800307c602741ba851306fa020405c832d22360f040e78123025a04ac0ef8507069a056406880d9004600c41db8bcb136a424407e92d704c2169c0e09261240100c62a4833120d63fcc1c58031081e10547bb41df803a4e8400141cf89ce4dfc28382bb06c102761c2801d000602741f884d70102126c02b911b053214aa072d413000e10cc83f80270a6246cc07241c9800600742d181c906d6110c23981030252436c203815501ae050ca43803b054507262d18265254d07162408194836b02042408143032a426c0288e410985059e15c90f70651032e1fa83f725d212840f980cb07ca00141f9824708b63adc200821d02ce100a08ac115032a143208acf95022a000c00e93570b5904567ca8003003a45e426140cb822a032c119419b887200141f54167a572059c2838123060d059e2f3820d035a13cc95c911f02aa141c20580d103b23fb42ee81c904ea004495082f702cd050e0a1857c8153005400680a88287050c0cd8003036a010480d831b003a131421a84ed08ba071409180ed0a3204448678155091a111c2668157091e419c39c83490de204bc32887ac838b42440f181fd0e92027a0dac435057e06c610385e707da10ac276845d03de1324091873900fe191401483a483530fb421584ed08ba4d4c0f784c90ba617548839067091e0ccc11292188337000c0a18027033606a40d880ed0a0a42e4966835d08c6124428b853f0982102c103807d00f6048c8e3801502aa09648c041b18352020c96684910ea6009c00e84c50a2e14fc0fe8651065603b483985050b2a14c463186f121ca261a0d4c0270a0e00742628207043a0d14975864d07860a420cdc01d0b95065600e8002831b185c001418b8cf211e40c0852109c1060623c86e7047105f62f081dd261d059e05580ad011a50b2092d03d064e1a0a085cc990ea20dfa083cd4d075903de2e985d50ad903ce32e8042813b13e409491d523923fca02bc50700ae0fdc63b840280af00d488d809d08720c1402b8441019f14440c040578bc2015a04ec50718ee11a488d803306ee13ec26f830107e2500c2e7805706de127c28e83bb043213dc05a873b032a066c5a0849d0c0213243be81e7174210b421482b480af3e2410940038006015c1ec809d014f02ec151409d87b202741d7800508e60174203820d035a3fcc205808f03e6076c1258b672892274c1c880f100220ba204ec08102860f6404e83af000a11cc3ab80f308c902761b580810286101c7ca8473075e035c081838b0a6240fc0c980a70a0e077c067851f0b162a0c506809d15e5029e1668121014d022e29980bb0985015e0018057011603d605e80c3213603ae16980050985022e00180570116141408891ef01bb0204262800507d1022e02b84fb094e022c06e854b0195037622c843909da117485e80cba8aa141a045c4a71f2a0fdc11983f923fe0eec04592c70a0e512418f8463004e31b410681ad024604ec87680e9056602141b281f303b241d40c5814d0e220c52045c4a707f208cc2e8843907e20d3a02bc057018602f40889089213610441458505041a06b404085810612102c20d848d22de022a02ec24b01ee512202bc05700ba116404080ed0222141428c80ca80bb138c02b805d0a965294283405d81ba010409b8d1b00b9037628c843909da032e0ed824b289203c454140c38102032a02bc08100ae02f406180cb87d202ec15f40c38a0a422484d833108220c2c9c340bd89f602ec15540a7810207cc1258b670036005c008807f05961bb433c8669161610948c5405780ae02041ae823304965124159812321d90176636820d035a27cc84480a707ed015e119824b28920acc09190ed00a20fe2005c43907d6002c16340518a0a3aea025cc6d03b6092c5b3944913a60314008833f027a09bc05f80cb242e4a4456a8fad0ac2195430640038006126428483d908e2014402580350676015c239805d0167042c283405d81c6)) (q (ReplayFast.packedGroup 6 0x1bc0c981570526081c30b8081016e121424a845301a605ac5bb815d25a102de08893bf0246055406882070087139c0b581710a0e056c12a90131c020bec056403b806600ec032802507720e4c1cb83d507723d742518025000614c40408035040e4efc9e6919d02460d1c856806f01a201b402183bb221a129a036c75305dd010e0888f5a806700ec03284a3004a020401a83af093200cc28493bf0bce01ac23283b9072e010c1a390ad00de4234832406b803a11cc29e8f73028e067c0d185f50baa05c486480688087128c0128035233a01d4035804300d902760128b130d362c04037409388ca148c1768301055e0c1408881a880f30204856811706cd010e2d98bd680770194001809300ca000c03c827f04de009404085190536201401d8fb321c206e201dc065010214640128003003a00ec14d8079100a09fc137809d07721b447ee866b0d361d9c2c3839900860f543c38ab480f3030403c8061013b0a0c13d826f0946009492580bf277d024e09c93be80f3018c0604065804a0f7c93e934507260ee4032807904de020413d8371004a2a64139827f1f960a0c1ef84a3012602dc237814d244a073409c80cd013902de04082730ec614740a7825f05f211048be83d081270f7c25193bf050609fc13791c7057a091a03cc3df268a00941c983b924fa019413f8fcb050609ec13784a3006a01e47778207048e179c031814d07ce191431f878d0f0e201203cc76700ca0a0c01283df07260ee493e84a3010201e428a80f30e3e15342aa90b1097209bc93e811f237e4b2a03cc76700ca0a0c01283df07260ee493e84a3010201e4079846f01260b9203cc3df0215019601283df07260ee49a2927d0946020401a806504fa02dc21f807901721d9c06380f302171c7c95940c787be4d140128393077249f413c8fcb04fa128c01a820b075219141ed852709621c6c23340b987be4d140128393077249f403282791f9600d404082730172082c1d48642817300941ef839307722a64040827300f24d1401a8065016e10fc2c1880500c610241bd814f0776097c1b09487088101e601a8065016e01e428e40b78276459203cc3df00f24d140128393077249f403282791f96128c04087670a2a02dc1a1834701724b9407940b984fa451205bc3df0a2a01e4032876704fa00941c983b90946020401a8b31228a03ca03cc06504d600941ef839307724d1493e8081006a141c03c80b90a2a10fc0638b3101e6155436880b70692042c0958601067a07dc031812c82170f7c13e84a324fa15342aa90b104d600941c983b90da2452c08540b784d600941ef8393077249f405c851500f2020401a80c7166203cc2aa86d104f206e49a28fcb016e04f419b807e827b14540a2813d0ab502de01283df07260ee403c80b90a2a031c0408035166202dc079413d895e0a7a063c0b90a2a01e428383df004a0e4c1dc927d04d6020419c8343068e0cfc063812b20a203ca095c799237e05f2063c0430e3e155413440b980f2020424f851d027604aa03cc02507be0e4c1dc927d010200d43b3836f093e09cc54c8b99175e031c03c4065804a0f7c1c983b924fa020401a806501721d9c1b7849f04e62a645cc8baf027a01e603c806308a6288209ec0810ece0dbc24f8baf1732031c2278ba4818f02043b3836f0a3a13642378db304821a8414a872e8173031c05c8173199204f20bec6010f4a2cf20b9c02507be0e4c1dc817324f902e6063802507be0e4c1dc927d017205ce237851518de489425885270e36156205cc0650172141c1ef934501020a7c155834d004a0e4c1dc84af0102086414f40b987be4d1421f80c700ca00941c983b9010202e40b9850701020d341e5948719920cb205cc02507be0e4c1dc8081017205ce180843902e64efc0794173803a45f427d40b9804a0f7c1c983b9268a49f42518081017205cc00e871f0a9a155459d80b7028a1b8c83487a306d21e4415290b102fa05fc21583cb04360faa0bfcbe50aca0b541f5417d8aaa044c04a916f1b6105160a2842b173d051618283eb0aca2eb205bd27d0aaa00941ef839307721e943cf8183004a0f7c1c98035016e0f7c2db8145244905ce1dc83df010200d4079804300fe05fc3cf862f00f216dc9128063028b0d7c24b8228817302040b9814509f20c1405c869b0da209b47e58b970aca4efc1f540b9900a018c05c4173a0d20da41548804828b2e545cd8445088e2e9c98a8a1e818f0194040849f018e04ae04084491a95031e040802507be0e4c1dc9345153209cc032849f06de2e645d78445089e2e7c5298ba480cb00941ef83930772020403280c7025609cc0a281370906010a0a2c065018e0f7c095927d268a128c09e846f0472149c0a28a5318ba13748a58728828b49f4032813d08de0f7c11c8527004a0e4c1dc84b10e56476a095c72326ee425409e40c78256020401283df07260ee43b3827324fa14c49a280c70d8214ac8c88a95098d050618281370781031e040876704e60f7c063412b87be4d14012839307721d9c54c808104e649f45ed812b004a2a64040827307be0aac18083dd09f6031e00e80c6825702043b382730a222fb45298be9088e10ba063c2470bce2e8c23785b480cb00941ef9345006a01942378c6b0472027406381cd004102762378239240613a428a86390302) (q (ReplayFast.packedGroup 6 0x67c1aa83fb08020b440014019802a078c01c84a0802b0054027803307ea207417a8002802b018c1fb80150032074c0ee92e903ae006ca36804f00ca10cc041803080cb0fcc2e883f5103a0c0c1c48a170806000c635811f0cfd00661fb806300d2013c01983f5103a0acc16082c3071201ec03f80830246039c04280030046008420c8421038e049200ac4a1002a003400b8041006a07440eb8019010e0bec82c404f8942018c01983f7040e179c0328433033a020c7778017005238048db8019009e0bec06880a880cb0194034c10302220e2461a840680cb00d4166840b0b9a128410380cf080201941fd8543033e068c2f781710bea0f342ea84c100d101965c9847c80870204219810307ea207406b909b1dd21044201846f00860fcc00292e908fe0f8c11c4043810210cc2e681490085018e03280630077101c0e2803a80cb018c25080810866141c01983f707ea207408784190842426c2089449207a07cc09190571d7a100420187c704420fcc00292e880c7141c019840b07ee043c0318407223e100c0328389294e0acc2e3819525d101961fb84070066102c29440638a0e043c1a684190842018c1c48c7708060194048815901ae124c219409188de08341fa881d09d6144427284011ed61d3c341824d207a2f3a032c50718ee100c237810f069a08341fa881d02462f340a98455049a0a3c0f084ab16ea29ec54482a9238d018e8169391024642bc2014039a04210ca019c3f7007200cc250403987ea00e41fb80bb000a104497481c5080e018618b81f080af0714126840680730fcc2e6800708660fdc01c83d700870fec2a181a11fe100ee06584068073001c21980d707ed00ce10680070866020c0ce821503c600c690d909b0821001e01882e1006200744dd803325d200d404083f7094200ec06784010072101c28280430712118c24786f5098210342098023083a10c40aa80e902ae034406c80d3010a001c1a580af04aa05a40b7853724c500e601d80570072141a02bc031003a26ec01983f70076010c1c4802307ea028401a811f21f64eec93591cd09d6145403f8403024646bc83b8154808700cc018801d137600ec1fa80a1006a0cec01c80b2807700cc018801d13760fdc0888103021e176c203403980624efc0918207006600744dd808109424ba41fb82cd069a139c828815309d60acc06885c705ce0b8c20386f104aa12d40788389004602bc04280e68063000c01d80390202010c019806100c600c408d83f90102015a018c03900ca00cc030806302360dcc018838880cb00ec04080390066010c03080630202015a031c9bb25d20fdc1f984030ba2046c50b838880c300ec2838039008600cc12689bb07ee0d3408d82170712078c6358123027204ec0218033137600ec28383f725d22abc01c8101069a054c14b83f323224b1437b8701042e079c0f2841d08620fd405080d30fb2018489d84110a6e443c235866480c300cc4dd83f325d2150c8c8403b807600e6019803500464f0412280650072006c042809100c20fdc1fa83890206024c8d78403013a02b412d903d00c50276019804307ee0344001929d277a1002049c03300c20fdc03283890206010c1f983f50072021400d8035004609149e08507069a063404980ad01a2037c85082f302a5024e12a803301020fdc283834d02060bac17191af0de20acc201810d049a28ba030c0610005018e12c90a1003101864dd803900ca010c0198081049a018426583f900c60d7c02b40638bc207749dd821e80c326ec032824d0062010c4dd802300ca00e4042824d00360dcc08185e1006a03f422d80e903aa048c0ee807f0a16141a01cc0391376000c032824d00c2132c01884ce80c300e44dd80230156000c12685e1006a00840af816307c602c41748065048a4f04850828526ea46fca3392a5096a12e4608807f0a3a03ec03080630426041c5da8113060100e601180ab000602c401c80d105d200d403282452782010c01983f707ea0e2485081030b6216fc25a8e0300fd019601a8023048a4f04019833b011e0ba400184751d4e01944dd83f5233d019623a942b0906463c12e40438066020402f84a11376010c01180650796024c00183e3013a4d6408d9466813b019404083cb006612844dd803100bd024e042808f28260cb2032c081006612844dd824d0005010e0198081094226ec2f081dd045e274c23b81ad05b200ee08f80028067019400193bf024600cc00e8617007601940408043076a02dc0888093090a125418e8dfb053e14f42828c630352055437c80b901b2055c0b390ec812702dc08893bf024600d42f382070c2e009404080c1017e067c257852305da06a4049809d028103069df81230bce081c00e80350102130c0d884bf026e0d9c0778382817f4efc09185e7040e185c0128035010202fc049813706ce03bc1e040bf806a179c9df8207010214f413b815b0b2e0084809856306ce031205bd3bf02460074040805f0602129c155819f0b220fe40d881370871010e9df8123040e007401d8033004a0204021805f0602129c0cf859107f20a4407c8506808700ec0218032813b03bc1b34043804a0e5c01a809d0a0a00d40888025072e14c49df8123040e0554068806f032602dc6049387008602e604083cb026e0cb205bc03502224efc091815501a2) (ReplayFast.packedGroup 6 0x4204001404da5ba013201cc46500720c02035c5a3075e13b421c406180c213ac2d78015044218642838069a05a048c04080331f2a129c06b858480cb043c1c581550a62048c24390d880c3018400e8065002a052c0328015041a06b4030865103fa07ac02c801d001a02040198f95097e035c27c909b098640b40208123027e0554894810f0b8501961d5806188ea08340d6811b272e018426584a71f2a00541ef9225096e12cc38d80fe80c3003423a811b272e018c040803301ae13e42d7902d204a00540918133225e0554030810f0a0e003404083650e463b343d691290cb217a2031c19b097d01867ca808a80af015c263405984de09ec09988fc80af0014295404f88e6045400a404d803a00be0408033009e185c0408033009a06840cb830108ca0bb42918305055e04446048f4726a600bc1f683a124661bfc1fe80f6809f131c8ab84c2809b02040198f8526720aba021d0b311f900f60da847280770714014c0a707b1006601280bb09ad005e09b807d03fa0062006c47b026e02040199391008600340148041007a000c0fe801d03f601f4213843d1e3a005c1e1803b0c9e013426a87530b76289ca2b82310ac616a402b404d8c82190c1ea859f0731005e9c88043007a010423d800303f610f433e866d1e3a00740068017009a00541c99333072d005e9c88043007a010423d800303f610f409b81fd00fa3c74213801d007e00a400b800d010200cc327804f07260e5c1ea919d16221f1c1ac856300b216ec0e8823100af015c1d182aa80af168484d825e809f4e44001847b003a0f94123404d9f2a163a024c13721e1010ea5581fd000500ee0408041077900e608880508067004c076402184823e4200fc6990e59006e00190950cb500662cd8ebf1689004e00d8007081600642838013002a26ec1c3801d0a620c3400140138026006c003841f0006006c00384230836107c01a8023048a14142d1858b0a121d4c2528081040e1904326803a8027006c003840b0032141c0098003083e00544dd830f070d004e00d800708160064283801d1376005420f8033259a004c28493870a25004e019801b000e00744dd80150846106c20f80350046091404080190a0e129401090eb08f2004c3ac838d0192010c13680df007201bc589804900ea19141a98641003e05e4139404984de13a49ff84e5050205e428f4043840e001c00e89bb002a00d4011824521d6004c1c687590846106c2529383010240e4322814d009a15e47f58189013201ba010c01b000e00744dd8015084600d4011824508361294019938302c6008404693bf0086471c8e6857f0d8e14bc03c819080870064283801b006a008c00e80071376005420f8033259a058c01093bf024602142058081007200ec92292a707820e0c1e68f7280771264035846480730ee440740338036001c00e89bb002a107c01a8023048a102c00c850703920464047833b02ca48dc01993cd216605848754033806a0cec03f81cb2669006e0a1801b098a3e5400a8033086a13e420f85af01ca0d72019c1430066006c26280dd1f2a0c6400a4033813e00e409783550036020c28680150286006428380330a224e5494e815703c603440918077023e107c013936e8073006c0a1850d002a0f7c00c85070e46047c20f85af24d647941ae84eb01ca10d2019c01b0a1a00540a181030b5e0d7200dc14307c60064283872b00664ddc1ae801b0106040c0ee828c806700642838143061a102c28b853f0286006428391450a620e1c00a401b8036050a012cc6d0515006600c8143004a000c00e89bb002a0284003840b01020b34211841b03c24f341038535024a0b240e44025800600cc28f8753007200943cc902a804b007404082cd03c2043c3a9803513760054012800708460b5c09082db14f6029495290dd22e6026c1a68a8903da01bc8e083ff063a0e3c4cc40398ea61e948154033800600d49c1801d137600540128081000e0b34019836f06d241a43a9829d054a2d1403791c11b2e0e340c581e102422c14910816c8067000c00e8081000e0b3401c87330d462c143a68b4d168a365c0f08121150629ec0198b2e80730074040800705ae0b346cb81e102420b6c53d8a83006702940a889ea80330064003841f22fe0052018c3e3006a091463692d7047a093c2b98048803300c400c850d002a0f7c26282cd0106426452883e8803300c426280dd0bce00641ae8475244a3e5400a4019821e0b3407180190246415c097821d0ca210d4a2084f904c6521c0ad90c7059e0afc0b780970a7a0c6a00cc019070208d4513401983e6094c8658f7f0402006403e40318622006c1ae8105059a093421a8031290e0afa018c35d049a10d409484f90a2e14fc07e8031037600dc01980fb2522178c1e2403394ae125c570403181fa093421a85e1013e145c29f9261286244fc10981b7025e14741b780fb09fd006e00e851700c2030a00cc01703e9005601983f700c60054106801921020e24021803a803300541fb8063103a0fcc05d800508224ba402b94a50095005602784a100c600cc1fb83f5103a00540f181ff0032006c9748217069200c41818388806301a40f1939508020fcc96286f10ba207fc1fa881d142e100c001811f0a2a4fec0528259238e028a00dc01503c612841fb8063009e17840ee8215042e)))) (q (q (ReplayFast.packedGroup 6 0xbc163802906320a8a014c011058e07f40008081004a08340d694a10a0a097c8fd802700521f1c20583c30db900be040803300023e5400a81fd201e4244091802f003e00e2017c001010200cc016810301ae07f4848812302aa13ac7ca8015201e006c012820d035a00ec013802e80770044000801f060900be1ef846f047a32342e78052805b0004002801b002200341b9837d0662052400f83c08037003404080330036426c1fc401b8736006c05e80011f2a005400d8011087208741dd91ff06320eba014c0270c9e07f403c832b0f8e15c41ea859521d606ca008c08100664d24014801100560aaa014c0010052004401584fb1f2a0054001949521a60c02014c0011f2a0054807801100560086180801f810229b40194011897a00040408033001a3e541c4801f066201041fc800509f2035c1be81fd201e01fc1e08123065e004460685850a0e07640de81a113fd007e04093490065006e040909b006500060148003094e00b425f846f003e000497483df047a020401980d7041a06b46368027063e0e7c83f841f21a6382c29384c7004212c400d851509762a643608351149e52745d7402d801a0e0c015c10301023ba40194029801a0e0c0408033094e040c0148ee9097d00a600092e9001a0e0c00f84a70206020401981fd008201fc091805106ae11ca00fc0810066130c84d84a68003129c0068383010200cc0818ee9097e426c261903f0326143c000820d035e07cc02a814d008a16b2000c4a7001a0e0c04080330206035c9518ee9098612fc0008533029216b2000c0810066035c00683832546130c3a0802b005a00040818ee9207e0e2c29d84f1050e08340f99091024603a40aa815301ce0f241e6846d0a220c8413387d90ff620ac0f4856f0e8a18aa00cc4bd003a0034025401781d602f2008c26f2361003600694550a0e00bc008801d002a052c0878017024604dc7ca84bb09a212fa00bc011003a003400a8f95205a013a008c00300220c440214011800600340088015026e048ca2a85070622018c038814a802300348168015022a5124014400d801a090c006847507be091c00f8081006602f400880eb22ae015a008c00d08ea0f7c123801903e6007c10681ad01022d9c12581db0bc200441649119024a105c0bb400d801a007402e803a801b00bc00b800d2021005ea2a8507005e00f400b82c508c1005e01794550a0e005c01e803f0b7a1ccc1a8851f0b2500f6a2a85070a9600f42534017a8aa00bc3998507002e012425d91a308e5005e01784eb002e4042024c02f009a012428d404d805e515428385bd166900fe16283ae803f018400f803f0caa03d201fc061003e02f401780810066003428e800b213600fa021c02f0776010c1e8401f8082018400c801f005e08340d680810066003428e8059036e4a441d883b30b3e15cc2bd85a9002a01343b1806900d608ec7ca811b083210849d984bb094e1a0c6d9929f01ae0a9c02d406b803208340d684ad095208aa034c00d005e1d8c28e8019041a06b440280950b825184283928f00c601a40a784f90775016600f802f001a016432a89f3026610ec894866d0cf201cc30c872e80b307cc006900500c2006400f820d035a0164848843b225204d47af806f0af60e4403b806b00e501de00f806100eb006418b406b8cf219b4017872f00d64aaa037c061003208340d68059212204d47af867d0cda007c23a89cd076601bc03982950abd01ce017800d0a3a37a2037c66d003e00bc006851d00c2006410681ad0b8a1b3c154823f1bd219f412b806b8cf219b439782fd0239018600681fd0c9e007c017806107aa19047e3902480c30e5400fc00d0006007c327902b005e3f1c10082311ee9013610681ad04d607e41c84043800a12ea01fc0bd005e097c03980ea803f00bc808851b041a06b4040800303fa193c0f58059007e007c9168a42803f00bc001801d03fa193c01f801f0102146c808820d035a07ac02c914d0086185c01980d701aa13bc26f83af0776129c37c8b7b17524b440ba817b164a16ac5f5401f803e1b7c03b404380660a1c06d80e1143e0a2450d403f841a06b4001864f03fa07ac02c801d005e404428d8081006600fc23083bb0882117406b802f003a12ec10681ad0c9e07f40f580590b1a02045f68a4301c20a845c1818f030d00fe54e814f0b76484c36f843b25161cb43518804805f08340d6800d00c2000c28c801d03fa19440f5805900d601bc03c802f007e3e9483887551ebe010c11f86c900ea1ec421f8b0517da2f842228bd4807f06ac01f908c805f018400181fd0ca201e40378507001a01ac10681ad03d6016400e8519010200bc8038faf009a08b411b807b030a515a03dc05900863f541568089160a1cd43368b38809b0184001800d009900be030800300de007410681ad0ca207f40f58059001a02142f3945700f6020403c8519006601f401783c728da41d40918fa500721ec48ed8b0517820e9c0d08a54810b19440fe81eb041a06b411f8fa502be42fa03dc061000607f4328806f010a08fc1b6807a810b01bc95280610006141c006806b0ca21464824875506da1494111807d80de0184001801d038e00bc02081c302620f92017c06100060074006802e80f740ac00140798e9a01de2f2864080eb205c2bb86c90b8a2bf43d8406f80c2) (ReplayFast.packedGroup 4 0x67c180402980020aaa00fc029003e00ca014cec90a9d007e0238005049214c483f83c5002e269a007c19500310006000909b0025000600780011f0e00ca000c01f002a0004010c301000e107c00183af003a129c01a800f033e14f49df8123040a09dc09383f88003001c20f8003003a129c1d7840b09160eec000864d2055007e00f80331f0e003a00fd17f000d0006000806c8037000401b40198002143200bc0010105004600084a0801f000402f400d80020c72005c001053d00160dd800180020074001824d0002001400e8075000500261e2800a800b000400e8003000a07c40064005800a000410681ad00320024002400d80020074006808100660df41e092070661002e94889cd2436402c07d80668013000400e802b01790016000801d07d6000c0408033000a0c1490381f1058d00162678001003a000c04080330caa001420180b51fe60e2c220840b0a624f940d3800b087213ac28380d700c9001688a80018002006c00282ab1f2a0054004900f0041002600080051f2a005400d82ab002210e4012820d035a000c007800509f6154c0004005803600940088001005a00a40cd80171f2a00540f980030082020401980d70002040c002820d035a424409181550a220f4400f805707660022014c0011f2a0054016801b0022)) (q (ReplayFast.packedGroup 3 0x240078014800700740018005000200940038023076e108420c847f0061003622b8c4f275200ca004c005201e434c001400580020014157800b05564d740094005800a01040018009008e005c77740098012006400a803300260082004c195000b0014004801122360032004c0050002002c764803320fe14c400d9186800b007c00980470012403400f80130002002415781a5008e005c1df8005134d002600f8013008e005c01483e3001200040128027137e178a014c029003e004c02380172436078c0208c11201600040128019002a00ac283834d042100ae01389bf073e0422014c01f033a004a00fc029003e) (q (ReplayFast.packedGroup 1 0x4ea40094003800600340d64003800e002400a8019000a000401285e101fa000c93081b70911000e0038009002a006412680fd0d0203ec00191b8800f) (ReplayFast.packedGroup 0 0xc000800b0556)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33110 : (runProg 6 (evenMask 217) (s33110,get4 s33110 0) p33110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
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
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h22 h36 h38 h44 h56 h71 h74 h80 h82 h85 h103 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u134 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u22 22) u38 38)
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
  have u172 := (R Z3732 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s33110 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1187 85),Z4943,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2093 121),(R Z5894 u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2792,(R Z7435 u80 80),Z2792,Z2792⟩⟩,⟨⟨(R u71 Z385 71),Z4163,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1391 91),(R Z5094 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,Z6469,Z2329,Z2329⟩,⟨(R u121 Z2944 121),(R Z7663 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,Z4496,Z671,Z671⟩,⟨Z1537,Z5364,Z1537,Z1537⟩,⟨(R u44 Z2446 44),(R Z6624 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3176,(R Z7771 u104 104),Z3176,Z3176⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4747 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5604 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,Z6872,Z2639,Z2639⟩,Z3292⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3880,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1233,(R Z5008 u56 56),Z1233,Z1233⟩,⟨(R u74 Z2162 74),(R Z6233 u80 80),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2824,(R Z7455 u80 80),Z2824,Z2824⟩⟩,⟨⟨(R u74 Z499 74),(R Z4256 u22 22),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1423 91),Z5135,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,Z6510,Z2368,Z2368⟩,⟨(R u121 Z2977 121),Z7686,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z4560 u36 36),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u27 Z1554 27),(R Z5399 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z6768,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3199,(R Z7803 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u18 Z1005 18),(R Z4776 u8 8),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R Z1788 u36 36) u163 163),Z5732,(R (R Z1788 u36 36) u163 163),(R (R Z1788 u36 36) u163 163)⟩,⟨Z2677,(R Z7302 u80 80),Z2677,Z2677⟩,Z3308⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4023 u8 8),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1252,Z5037,Z1252,Z1252⟩,⟨Z2222,(R Z6305 u80 80),Z2222,Z2222⟩,⟨(R Z2856 u103 103),(R Z7478 u80 80),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4320 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1481 85),Z5165,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2389,Z6554,Z2389,Z2389⟩,⟨(R u44 Z3069 44),(R Z7707 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z780,Z4624,Z780,Z780⟩,⟨(R u91 Z1592 91),(R Z5457 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u18 Z2559 18),Z6820,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3232,Z7834,Z3232,Z3232⟩⟩,⟨⟨(R u85 Z1069 85),(R Z4842 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1868 u108 108),(R (R Z5775 u36 36) u56 56),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2693,Z7359,Z2693,Z2693⟩,Z3514⟩⟩,⟨⟨⟨Z184,(R Z4084 u36 36),Z184,Z184⟩,⟨(R u27 Z1363 27),Z5067,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2284 37),(R Z6333 u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z2910 u104 104),(R Z7644 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4408 u56 56),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1519,Z5201,Z1519,Z1519⟩,⟨(R Z2429 u103 103),(R Z6608 u104 104),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3136 121),(R Z7744 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4684,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1643,(R Z5493 u22 22),Z1643,Z1643⟩,⟨(R Z2593 u82 82),(R Z6848 u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3260⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R Z4887 u8 8),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u101 Z1937 101),(R Z5819 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7385,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1193 71),(R Z4957 u22 22),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2112,(R Z5969 u80 80),Z2112,Z2112⟩,⟨Z2797,(R Z7440 u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z424 1),(R Z4176 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1395 27),(R Z5099 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2348,Z6474,Z2348,Z2348⟩,⟨(R u57 Z2948 57),Z7673,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4512,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1541,(R Z5376 u36 36),Z1541,Z1541⟩,⟨Z2450,(R Z6628 u104 104),Z2450,Z2450⟩,⟨Z3181,(R Z7775 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u91 Z977 91),(R Z4752 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),(R Z5659 u56 56),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162)⟩,⟨Z2645,Z6876,Z2645,Z2645⟩,Z3296⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨Z1237,Z5021,Z1237,Z1237⟩,⟨(R u44 Z2171 44),Z6246,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R (R Z2830 u56 56) u183 183),(R Z7459 u80 80),(R (R Z2830 u56 56) u183 183),(R (R Z2830 u56 56) u183 183)⟩⟩,⟨⟨(R u74 Z506 74),Z4272,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1427 91),(R Z5148 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2372,Z6525,Z2372,Z2372⟩,⟨(R u121 Z2981 121),Z7691,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z728,(R Z4572 u36 36),Z728,Z728⟩,⟨(R u27 Z1564 27),(R Z5408 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2523 121),Z6773,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3203,(R Z7807 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z1021,(R Z4792 u8 8),Z1021,Z1021⟩,⟨Z1811,Z5736,Z1811,Z1811⟩,⟨Z2681,(R Z7306 u80 80),Z2681,Z2681⟩,Z3312⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R (R Z4035 u8 8) u56 56),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5041,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2229 44),(R Z6314 u80 80),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2887,(R Z7482 u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z555 91),(R Z4344 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1493 85),Z5175,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2403 u175 175),(R Z6569 u104 104),(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨Z3096,(R Z7711 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z787,Z4640,Z787,Z787⟩,⟨Z1606,(R (R Z5466 u22 22) u36 36),Z1606,Z1606⟩,⟨Z2568,Z6827,Z2568,Z2568⟩,⟨Z3236,Z7838,Z3236,Z3236⟩⟩,⟨⟨(R u85 Z1077 85),(R Z4852 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1879 37),(R (R Z5783 u36 36) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2697,Z7365,Z2697,Z2697⟩,Z3563⟩⟩,⟨⟨⟨Z188,Z4100,Z188,Z188⟩,⟨(R u91 Z1378 91),(R Z5078 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),(R Z6345 u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2931 121),Z7649,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R Z4432 u36 36),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R (R Z1525 u22 22) u158 158),(R Z5281 u56 56),(R (R Z1525 u22 22) u158 158),(R (R Z1525 u22 22) u158 158)⟩,⟨(R Z2434 u103 103),(R Z6612 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3143 121),Z7754,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),Z4700,(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146)⟩,⟨(R Z1653 u80 80),(R (R Z5503 u22 22) u56 56),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2606,Z6853,Z2606,Z2606⟩,Z3265⟩,⟨⟨(R (R Z1169 u7 7) u21 21),Z4904,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u37 Z1960 37),(R Z5832 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7392,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u152 152),Z4970,(R (R (R Z1222 u8 8) u22 22) u152 152),(R (R (R Z1222 u8 8) u22 22) u152 152)⟩,⟨(R u44 Z2128 44),Z5994,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2803,(R (R Z7445 u80 80) u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4212,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1399 27),Z5108,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2354 u38 38) u174 174),Z6490,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,⟨(R u57 Z2952 57),Z7677,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u6 Z686 6),Z4528,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1545,(R Z5381 u36 36),Z1545,Z1545⟩,⟨(R u44 Z2454 44),Z6664,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3188,Z7785,Z3188,Z3188⟩⟩,⟨⟨Z985,(R Z4757 u8 8),Z985,Z985⟩,⟨Z1759,(R Z5703 u56 56),Z1759,Z1759⟩,⟨Z2651,Z6881,Z2651,Z2651⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3988 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1241,Z5027,Z1241,Z1241⟩,⟨Z2207,(R Z6263 u104 104),Z2207,Z2207⟩,⟨Z2837,(R (R Z7464 u80 80) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z510 74),Z4288,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1446,(R Z5154 u36 36),Z1446,Z1446⟩,⟨Z2376,(R Z6537 u104 104),Z2376,Z2376⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7697 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z749 u7 7),(R Z4588 u36 36),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u27 Z1571 27),(R Z5432 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,(R Z6784 u80 80),Z2541,Z2541⟩,⟨Z3207,(R Z7811 u104 104),Z3207,Z3207⟩⟩,⟨⟨Z1033,(R (R Z4804 u8 8) u22 22),Z1033,Z1033⟩,⟨(R Z1817 u103 103),(R Z5748 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2685,(R Z7345 u104 104),Z2685,Z2685⟩,Z3316⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u36 36) u132 132),(R Z4048 u8 8),(R (R (R Z166 u8 8) u36 36) u132 132),(R (R (R Z166 u8 8) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5053 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2236 44),(R (R Z6319 u80 80) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2894,(R Z7487 u80 80),Z2894,Z2894⟩⟩,⟨⟨Z565,(R Z4360 u22 22),Z565,Z565⟩,⟨Z1503,Z5180,Z1503,Z1503⟩,⟨(R Z2407 u175 175),Z6580,(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨(R Z3102 u108 108),Z7735,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z796,Z4656,Z796,Z796⟩,⟨Z1622,(R Z5474 u22 22),Z1622,Z1622⟩,⟨Z2579,Z6839,Z2579,Z2579⟩,⟨Z3241,Z7846,Z3241,Z3241⟩⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1890 101),(R Z5792 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2703 37),(R Z7371 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3572⟩⟩,⟨⟨⟨Z192,Z4116,Z192,Z192⟩,⟨(R u91 Z1382 91),Z5083,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),Z6454,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2935 121),Z7654,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z647,(R Z4456 u56 56),Z647,Z647⟩,⟨Z1529,(R Z5308 u56 56),Z1529,Z1529⟩,⟨Z2438,(R Z6616 u104 104),Z2438,Z2438⟩,⟨Z3158,Z7758,Z3158,Z3158⟩⟩,⟨⟨(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R Z4716 u56 56),(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146)⟩,⟨(R Z1657 u80 80),(R Z5508 u22 22),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2621,(R Z6858 u104 104),Z2621,Z2621⟩,Z3271⟩,⟨⟨(R u85 Z1176 85),Z4914,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1972 37),(R Z5849 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182),(R Z7424 u80 80),(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182),(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152),Z4976,(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152),(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152)⟩,⟨(R u74 Z2150 74),(R Z6000 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2817,(R Z7450 u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u74 Z489 74),Z4236,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1403 27),Z5129,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2362,(R Z6502 u104 104),Z2362,Z2362⟩,⟨(R u121 Z2973 121),Z7681,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4544,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1550,Z5387,Z1550,Z1550⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6692,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3195,Z7790,Z3195,Z3195⟩⟩,⟨⟨Z996,(R Z4762 u8 8),Z996,Z996⟩,⟨Z1763,(R Z5721 u56 56),Z1763,Z1763⟩,⟨(R (R (R Z2672 u36 36) u56 56) u180 180),(R Z7297 u80 80),(R (R (R Z2672 u36 36) u56 56) u180 180),(R (R (R Z2672 u36 36) u56 56) u180 180)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4008 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1245,Z5033,Z1245,Z1245⟩,⟨(R Z2217 u108 108),Z6276,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2847,(R Z7474 u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u27 Z522 27),Z4304,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1469 u21 21),(R Z5161 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2380,Z6546,Z2380,Z2380⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7702,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u71 Z768 71),Z4604,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u91 Z1585 91),(R Z5443 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u18 Z2551 18),(R Z6789 u80 80),(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3211,(R Z7815 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z1037 u82 82),(R (R Z4810 u8 8) u22 22),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1860,(R Z5759 u36 36),Z1860,Z1860⟩,⟨Z2689,Z7353,Z2689,Z2689⟩,Z3410⟩⟩,⟨⟨⟨Z176,(R Z4064 u22 22),Z176,Z176⟩,⟨(R u74 Z1345 74),Z5062,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u172 172),(R Z6327 u80 80),(R (R u44 (R Z2248 u36 36) 44) u172 172),(R (R u44 (R Z2248 u36 36) 44) u172 172)⟩,⟨Z2903,(R Z7635 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u44 Z584 44),(R Z4384 u36 36),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1510,(R Z5188 u56 56),Z1510,Z1510⟩,⟨Z2418,Z6600,Z2418,Z2418⟩,⟨(R u57 Z3110 57),Z7739,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z4668,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1629,(R Z5488 u22 22),Z1629,Z1629⟩,⟨(R Z2589 u82 82),Z6844,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3251,Z7851,Z3251,Z3251⟩⟩,⟨⟨(R u85 Z1123 85),(R (R Z4879 u8 8) u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1899 101),(R Z5807 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2714 37),(R Z7375 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3579⟩⟩,⟨⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z4148,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R u91 Z1387 91),(R Z5090 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),(R Z6461 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2940 121),Z7658,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4472,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1533,Z5340,Z1533,Z1533⟩,⟨(R u44 Z2442 44),(R Z6620 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3172,Z7762,Z3172,Z3172⟩⟩,⟨⟨(R u27 Z947 27),Z4732,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5550 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2627,(R Z6862 u104 104),Z2627,Z2627⟩,Z3280⟩,⟨⟨(R u71 Z1182 71),Z4929,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R Z5864 u56 56),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168)⟩,⟨Z2781,(R Z7429 u80 80),Z2781,Z2781⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z4944,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u121 Z2096 121),Z5930,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2794,(R (R Z7436 u80 80) u104 104),Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),Z4164,(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨(R u91 Z1392 91),(R Z5095 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,Z6470,Z2341,Z2341⟩,⟨(R u121 Z2945 121),(R Z7664 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u6 Z673 6),(R Z4500 u56 56),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1538,Z5365,Z1538,Z1538⟩,⟨(R u44 Z2447 44),(R Z6625 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3178,(R Z7772 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u91 Z970 91),(R Z4748 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5634 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2641,Z6873,Z2641,Z2641⟩,Z3293⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3881,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1234,Z5011,Z1234,Z1234⟩,⟨(R u74 Z2163 74),(R Z6234 u80 80),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2826,(R Z7456 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u74 Z500 74),Z4260,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1424 91),Z5140,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2369,Z6513,Z2369,Z2369⟩,⟨(R u121 Z2978 121),Z7687,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z724,(R Z4563 u36 36),Z724,Z724⟩,⟨(R u27 Z1558 27),Z5400,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2493 57),Z6769,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3200,(R Z7804 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z1007,(R Z4777 u8 8),Z1007,Z1007⟩,⟨(R (R Z1789 u36 36) u163 163),Z5733,(R (R Z1789 u36 36) u163 163),(R (R Z1789 u36 36) u163 163)⟩,⟨Z2678,(R Z7303 u80 80),Z2678,Z2678⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R Z5038 u56 56),Z1254,Z1254⟩,⟨(R u44 Z2224 44),(R Z6306 u80 80),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z2857 u103 103),(R Z7479 u80 80),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4328 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1482 85),(R Z5168 u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2392,Z6556,Z2392,Z2392⟩,⟨Z3074,(R Z7708 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z781,Z4628,Z781,Z781⟩,⟨(R u91 Z1596 91),(R (R Z5460 u22 22) u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u18 Z2560 18),(R Z6821 u104 104),(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3233,Z7835,Z3233,Z3233⟩⟩,⟨⟨(R u85 Z1070 85),(R (R Z4845 u8 8) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5776 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2694,Z7360,Z2694,Z2694⟩,Z3539⟩⟩,⟨⟨⟨Z185,Z4088,Z185,Z185⟩,⟨(R u27 Z1368 27),(R Z5069 u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2285 37),(R Z6338 u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z2911 u104 104),Z7646,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z618,Z4412,Z618,Z618⟩,⟨(R (R Z1521 u22 22) u158 158),(R Z5221 u22 22),(R (R Z1521 u22 22) u158 158),(R (R Z1521 u22 22) u158 158)⟩,⟨(R Z2430 u103 103),(R Z6609 u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3137 121),(R Z7745 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4688,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1645,(R Z5494 u22 22),Z1645,Z1645⟩,⟨Z2594,Z6850,Z2594,Z2594⟩,Z3262⟩,⟨⟨Z1148,(R Z4888 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1939 101),Z5820,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2738 101),Z7386,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z3859,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨(R u71 Z1194 71),(R Z4958 u22 22),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2117,(R Z5970 u80 80),Z2117,Z2117⟩,⟨Z2800,(R Z7441 u80 80),Z2800,Z2800⟩⟩,⟨⟨(R Z429 u10 10),Z4180,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1396 27),(R Z5100 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2350 u38 38) u174 174),Z6476,(R (R Z2350 u38 38) u174 174),(R (R Z2350 u38 38) u174 174)⟩,⟨(R u57 Z2949 57),Z7674,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u6 Z680 6),(R Z4516 u36 36),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1542,(R Z5377 u36 36),Z1542,Z1542⟩,⟨Z2451,Z6653,Z2451,Z2451⟩,⟨Z3183,Z7782,Z3183,Z3183⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4753 u8 8) u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R Z5676 u56 56),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162)⟩,⟨Z2646,Z6878,Z2646,Z2646⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1238,Z5022,Z1238,Z1238⟩,⟨(R u44 Z2175 44),Z6249,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2832 u183 183),(R Z7460 u80 80),(R Z2832 u183 183),(R Z2832 u183 183)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4276 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1428 91),(R Z5150 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2373,Z6526,Z2373,Z2373⟩,⟨(R u121 Z2982 121),Z7693,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z731,(R (R Z4576 u36 36) u56 56),Z731,Z731⟩,⟨(R u27 Z1565 27),(R Z5412 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2525 121),Z6775,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3204,(R Z7808 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z1022,(R (R Z4795 u8 8) u56 56),Z1022,Z1022⟩,⟨(R Z1812 u103 103),Z5737,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2682,Z7332,Z2682,Z2682⟩,Z3313⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R Z4036 u8 8) u56 56),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5043 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2230 44),(R Z6316 u80 80),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2889,(R Z7483 u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u91 Z557 91),(R Z4348 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1496,Z5176,Z1496,Z1496⟩,⟨(R Z2404 u175 175),(R Z6570 u104 104),(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨(R Z3099 u108 108),Z7719,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z789,Z4644,Z789,Z789⟩,⟨Z1614,(R (R Z5468 u22 22) u36 36),Z1614,Z1614⟩,⟨Z2570,Z6828,Z2570,Z2570⟩,⟨Z3237,Z7840,Z3237,Z3237⟩⟩,⟨⟨(R u85 Z1079 85),(R Z4856 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1880 37),(R (R Z5784 u36 36) u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2698,Z7366,Z2698,Z2698⟩,Z3564⟩⟩,⟨⟨⟨Z189,Z4104,Z189,Z189⟩,⟨(R u91 Z1379 91),Z5079,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2294 37),(R Z6346 u80 80),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2932 121),Z7650,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4440,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R (R Z1526 u22 22) u158 158),Z5282,(R (R Z1526 u22 22) u158 158),(R (R Z1526 u22 22) u158 158)⟩,⟨Z2435,(R Z6613 u104 104),Z2435,Z2435⟩,⟨(R u121 Z3144 121),Z7755,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),Z4704,(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146)⟩,⟨Z1654,(R (R Z5504 u22 22) u56 56),Z1654,Z1654⟩,⟨Z2613,Z6854,Z2613,Z2613⟩,Z3267⟩,⟨⟨(R Z1173 u7 7),(R Z4906 u22 22),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z1961 37),Z5845,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7395,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1223 u22 22) u56 56) u152 152),Z4971,(R (R (R Z1223 u22 22) u56 56) u152 152),(R (R (R Z1223 u22 22) u56 56) u152 152)⟩,⟨(R u44 Z2129 44),(R Z5997 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2804,(R Z7447 u80 80),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z447 65),(R Z4216 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1400 27),(R Z5111 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2355 u38 38) u174 174),Z6494,(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,⟨(R u57 Z2953 57),Z7678,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z687,Z4532,Z687,Z687⟩,⟨Z1546,Z5382,Z1546,Z1546⟩,⟨Z2455,Z6665,Z2455,Z2455⟩,⟨Z3192,Z7786,Z3192,Z3192⟩⟩,⟨⟨Z989,(R (R Z4758 u8 8) u36 36),Z989,Z989⟩,⟨Z1760,(R Z5716 u36 36),Z1760,Z1760⟩,⟨Z2656,Z6882,Z2656,Z2656⟩,Z3301⟩⟩,⟨⟨⟨(R Z113 u7 7),(R (R Z3992 u8 8) u22 22),(R Z113 u7 7),(R Z113 u7 7)⟩,⟨Z1242,Z5028,Z1242,Z1242⟩,⟨Z2209,(R Z6264 u104 104),Z2209,Z2209⟩,⟨Z2839,(R (R Z7465 u80 80) u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u74 Z511 74),Z4292,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1447,(R Z5155 u36 36),Z1447,Z1447⟩,⟨Z2377,(R Z6538 u104 104),Z2377,Z2377⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7699,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u71 Z761 71),Z4592,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1572 27),(R Z5436 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2542,(R (R Z6785 u80 80) u104 104),Z2542,Z2542⟩,⟨Z3208,(R Z7812 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z1034,(R (R Z4805 u8 8) u22 22),Z1034,Z1034⟩,⟨Z1847,(R Z5749 u56 56),Z1847,Z1847⟩,⟨Z2686,Z7347,Z2686,Z2686⟩,Z3339⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z4052,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5054,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2239 44),(R (R Z6320 u80 80) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2896,(R Z7488 u80 80),Z2896,Z2896⟩⟩,⟨⟨(R u44 Z572 44),(R Z4364 u22 22),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1504,Z5182,Z1504,Z1504⟩,⟨Z2411,Z6594,Z2411,Z2411⟩,⟨(R Z3103 u108 108),Z7736,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R Z4659 u56 56),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨Z1623,(R Z5478 u22 22),Z1623,Z1623⟩,⟨Z2581,(R Z6840 u104 104),Z2581,Z2581⟩,⟨Z3245,Z7848,Z3245,Z3245⟩⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z4869 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1891 101),Z5793,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2706 37),(R Z7372 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3574⟩⟩,⟨⟨⟨Z193,Z4120,Z193,Z193⟩,⟨(R u91 Z1383 91),(R Z5084 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),Z6456,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2936 121),Z7655,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z654,Z4460,Z654,Z654⟩,⟨Z1530,(R Z5320 u22 22),Z1530,Z1530⟩,⟨Z2439,(R Z6617 u104 104),Z2439,Z2439⟩,⟨Z3160,Z7759,Z3160,Z3160⟩⟩,⟨⟨Z936,(R Z4720 u56 56),Z936,Z936⟩,⟨(R Z1658 u80 80),Z5529,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2623,(R Z6859 u104 104),Z2623,Z2623⟩,Z3274⟩,⟨⟨(R u85 (R u71 Z1177 71) 85),(R Z4917 u56 56),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R Z5853 u56 56),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u182 182),(R Z7425 u80 80),(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R (R Z2778 u22 22) u38 38) u182 182)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1230,Z4984,Z1230,Z1230⟩,⟨(R u74 Z2152 74),Z6022,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2819,(R Z7451 u80 80),Z2819,Z2819⟩⟩,⟨⟨(R u74 Z495 74),Z4244,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1404 27),Z5131,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2365,(R Z6503 u104 104),Z2365,Z2365⟩,⟨(R u121 Z2974 121),Z7682,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4548,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1551,Z5390,Z1551,Z1551⟩,⟨(R (R Z2485 u80 80) u104 104),Z6693,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3196,Z7793,Z3196,Z3196⟩⟩,⟨⟨(R u18 Z1000 18),(R (R Z4764 u8 8) u56 56),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1765,Z5725,Z1765,Z1765⟩,⟨Z2674,(R Z7298 u80 80),Z2674,Z2674⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4012 u8 8) u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1246,Z5034,Z1246,Z1246⟩,⟨(R Z2219 u108 108),Z6285,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2850,(R Z7475 u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u27 Z528 27),Z4308,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1470,Z5162,Z1470,Z1470⟩,⟨Z2381,Z6548,Z2381,Z2381⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7703,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u71 Z770 71),(R Z4608 u56 56),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u91 Z1586 91),(R Z5451 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2553,(R Z6790 u80 80),Z2553,Z2553⟩,⟨Z3219,(R Z7816 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z1038 u82 82),(R Z4827 u8 8),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5770 u36 36) u56 56),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2690,(R Z7354 u104 104),Z2690,Z2690⟩,Z3456⟩⟩,⟨⟨⟨Z178,Z4068,Z178,Z178⟩,⟨(R u74 Z1352 74),Z5064,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2276,(R Z6328 u80 80),Z2276,Z2276⟩,⟨(R Z2906 u104 104),Z7637,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u44 Z585 44),Z4396,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1512,(R Z5189 u56 56),Z1512,Z1512⟩,⟨Z2421,(R Z6605 u104 104),Z2421,Z2421⟩,⟨(R u57 Z3112 57),Z7740,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z830,Z4672,Z830,Z830⟩,⟨Z1634,(R Z5489 u22 22),Z1634,Z1634⟩,⟨(R Z2590 u82 82),Z6845,(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3257⟩,⟨⟨(R u85 Z1125 85),(R Z4882 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1901 101),(R Z5811 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2729 101),(R Z7376 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3589⟩⟩,⟨⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),(R Z4152 u36 36),(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R u91 Z1388 91),(R Z5091 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),(R Z6462 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2941 121),Z7659,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4476 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1534,Z5341,Z1534,Z1534⟩,⟨Z2443,(R Z6621 u104 104),Z2443,Z2443⟩,⟨Z3173,Z7764,Z3173,Z3173⟩⟩,⟨⟨(R u27 Z954 27),(R Z4735 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5570,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2630,Z6869,Z2630,Z2630⟩,Z3283⟩,⟨⟨Z1183,Z4930,Z1183,Z1183⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R Z5869 u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨Z2784,(R Z7431 u80 80),Z2784,Z2784⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1189 85),Z4945,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2102 121),Z5966,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2795,(R Z7438 u80 80),Z2795,Z2795⟩⟩,⟨⟨Z406,Z4168,Z406,Z406⟩,⟨(R u91 Z1393 91),(R Z5097 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2342,Z6472,Z2342,Z2342⟩,⟨Z2946,(R Z7665 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z674,Z4504,Z674,Z674⟩,⟨Z1539,Z5370,Z1539,Z1539⟩,⟨(R u44 Z2448 44),(R Z6626 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3179,(R Z7773 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u91 Z971 91),(R Z4749 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨Z2642,Z6874,Z2642,Z2642⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,(R Z5014 u36 36),Z1235,Z1235⟩,⟨(R Z2164 u108 108),(R Z6236 u80 80),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R (R Z2827 u56 56) u183 183),(R Z7457 u80 80),(R (R Z2827 u56 56) u183 183),(R (R Z2827 u56 56) u183 183)⟩⟩,⟨⟨(R u74 Z501 74),Z4264,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1425 91),Z5141,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2370,Z6517,Z2370,Z2370⟩,⟨(R u121 Z2979 121),Z7688,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z725,(R Z4564 u36 36),Z725,Z725⟩,⟨(R u27 Z1559 27),Z5401,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),Z6770,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3201,(R Z7805 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z1008,(R Z4783 u8 8),Z1008,Z1008⟩,⟨(R Z1791 u163 163),(R Z5734 u56 56),(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨Z2679,(R Z7304 u80 80),Z2679,Z2679⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4028 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5039,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2226 44),(R Z6310 u80 80),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z2858 u103 103),(R Z7480 u80 80),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4332 u22 22) u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1483,Z5171,Z1483,Z1483⟩,⟨Z2394,Z6562,Z2394,Z2394⟩,⟨Z3089,(R Z7709 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z783,Z4632,Z783,Z783⟩,⟨(R u91 Z1597 91),(R Z5462 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u18 Z2561 18),Z6823,(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨Z3234,Z7836,Z3234,Z3234⟩⟩,⟨⟨(R u85 Z1072 85),(R Z4850 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5779 u36 36) u56 56),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2695,(R Z7362 u104 104),Z2695,Z2695⟩,Z3540⟩⟩,⟨⟨⟨Z186,Z4092,Z186,Z186⟩,⟨(R u27 Z1369 27),Z5072,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2287 37),(R Z6341 u80 80),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2929 57),Z7647,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z621,Z4416,Z621,Z621⟩,⟨(R (R Z1522 u22 22) u158 158),Z5261,(R (R Z1522 u22 22) u158 158),(R (R Z1522 u22 22) u158 158)⟩,⟨(R Z2432 u103 103),(R Z6610 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3138 121),(R Z7746 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u18 Z892 18),Z4692,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨Z1647,(R (R Z5495 u22 22) u56 56),Z1647,Z1647⟩,⟨Z2600,Z6851,Z2600,Z2600⟩,Z3263⟩,⟨⟨Z1155,(R (R Z4890 u8 8) u56 56),Z1155,Z1155⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z5828 u56 56),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R u101 Z2740 101),Z7388,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1201,(R Z4959 u22 22),Z1201,Z1201⟩,⟨(R u44 Z2118 44),Z5982,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2801,(R Z7443 u80 80),Z2801,Z2801⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4184,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1397 27),(R Z5101 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2351 u38 38) u174 174),Z6482,(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,⟨(R u57 Z2950 57),Z7675,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z681,Z4520,Z681,Z681⟩,⟨Z1543,(R (R Z5378 u36 36) u56 56),Z1543,Z1543⟩,⟨(R u44 Z2452 44),Z6656,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3186,Z7783,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z980 91),(R Z4755 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1749,(R Z5689 u56 56),Z1749,Z1749⟩,⟨Z2647,Z6879,Z2647,Z2647⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3976 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1239,(R Z5025 u56 56),Z1239,Z1239⟩,⟨(R u44 Z2177 44),(R Z6261 u104 104),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2834,(R (R Z7462 u80 80) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u74 Z508 74),Z4280,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1429 91),(R Z5151 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2374,Z6534,Z2374,Z2374⟩,⟨Z2998,Z7695,Z2998,Z2998⟩⟩,⟨⟨Z734,(R Z4580 u36 36),Z734,Z734⟩,⟨(R u27 Z1566 27),(R Z5413 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z6776,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3205,(R Z7809 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z1025,(R (R Z4802 u8 8) u22 22),Z1025,Z1025⟩,⟨(R Z1813 u103 103),(R Z5743 u56 56),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2683,(R Z7335 u104 104),Z2683,Z2683⟩,Z3314⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R Z4040 u8 8),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5047 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2233 44),(R (R Z6317 u80 80) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2890,(R Z7484 u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u91 Z558 91),(R Z4352 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1500,Z5177,Z1500,Z1500⟩,⟨(R Z2405 u175 175),(R Z6571 u104 104),(R Z2405 u175 175),(R Z2405 u175 175)⟩,⟨Z3100,Z7727,Z3100,Z3100⟩⟩,⟨⟨Z790,Z4648,Z790,Z790⟩,⟨Z1620,(R (R (R Z5469 u22 22) u36 36) u56 56),Z1620,Z1620⟩,⟨Z2573,(R Z6831 u104 104),Z2573,Z2573⟩,⟨Z3239,Z7843,Z3239,Z3239⟩⟩,⟨⟨(R u85 Z1081 85),(R Z4857 u8 8),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z1885 37),(R Z5787 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2699,Z7367,Z2699,Z2699⟩,Z3566⟩⟩,⟨⟨⟨Z190,(R Z4108 u56 56),Z190,Z190⟩,⟨(R u91 Z1380 91),Z5081,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2296 37),Z6449,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2933 121),Z7651,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4444,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨Z1527,Z5289,Z1527,Z1527⟩,⟨(R u44 Z2436 44),(R Z6614 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3150 121),Z7756,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R u18 (R Z907 u2 2) 18) u146 146),Z4708,(R (R u18 (R Z907 u2 2) 18) u146 146),(R (R u18 (R Z907 u2 2) 18) u146 146)⟩,⟨(R Z1655 u80 80),(R (R Z5505 u22 22) u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2616,Z6855,Z2616,Z2616⟩,Z3268⟩,⟨⟨(R (R Z1174 u7 7) u21 21),Z4910,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u37 Z1969 37),(R Z5847 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2753,Z7397,Z2753,Z2753⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152),Z4972,(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152),(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152)⟩,⟨(R u44 Z2131 44),(R Z5998 u104 104),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2805,(R Z7448 u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z450 65),Z4224,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),Z5112,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2356,Z6496,Z2356,Z2356⟩,⟨(R u57 Z2954 57),Z7679,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u6 Z691 6),Z4536,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1548,Z5383,Z1548,Z1548⟩,⟨Z2464,Z6676,Z2464,Z2464⟩,⟨Z3193,Z7788,Z3193,Z3193⟩⟩,⟨⟨(R u18 Z990 18),(R Z4759 u8 8),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1761,Z5718,Z1761,Z1761⟩,⟨Z2662,(R Z7295 u80 80),Z2662,Z2662⟩,Z3302⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4000 u8 8),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1243,Z5029,Z1243,Z1243⟩,⟨Z2211,Z6269,Z2211,Z2211⟩,⟨Z2841,(R (R Z7466 u80 80) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z512,Z4296,Z512,Z512⟩,⟨Z1450,(R Z5156 u36 36),Z1450,Z1450⟩,⟨Z2378,(R Z6539 u104 104),Z2378,Z2378⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7700,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u71 Z764 71),Z4596,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1580 91),(R Z5441 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2547,(R Z6787 u80 80),Z2547,Z2547⟩,⟨Z3209,(R Z7813 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z1035,(R (R Z4806 u8 8) u22 22),Z1035,Z1035⟩,⟨Z1848,(R Z5754 u36 36),Z1848,Z1848⟩,⟨Z2687,Z7349,Z2687,Z2687⟩,Z3341⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,⟨Z1307,Z5055,Z1307,Z1307⟩,⟨(R u44 Z2242 44),(R Z6325 u80 80),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2898,Z7633,Z2898,Z2898⟩⟩,⟨⟨(R u44 Z574 44),(R Z4368 u22 22),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1506,(R Z5183 u56 56),Z1506,Z1506⟩,⟨Z2414,Z6596,Z2414,Z2414⟩,⟨Z3105,Z7737,Z3105,Z3105⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z4660 u56 56),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨Z1626,(R Z5479 u22 22),Z1626,Z1626⟩,⟨Z2584,Z6842,Z2584,Z2584⟩,⟨Z3246,Z7849,Z3246,Z3246⟩⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z4874 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1892 101),(R Z5798 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2708 37),(R Z7373 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3575⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4128,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1384 91),(R Z5088 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),Z6457,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2938 121),Z7656,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z656,Z4464,Z656,Z656⟩,⟨Z1531,(R Z5321 u22 22),Z1531,Z1531⟩,⟨(R u44 Z2440 44),(R Z6618 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3166,Z7760,Z3166,Z3166⟩⟩,⟨⟨(R u27 Z941 27),Z4724,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1659,(R Z5532 u36 36),Z1659,Z1659⟩,⟨Z2624,(R Z6860 u104 104),Z2624,Z2624⟩,Z3276⟩,⟨⟨(R u85 Z1178 85),Z4918,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R Z5857 u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182),(R (R Z7426 u80 80) u104 104),(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182),(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1231,Z4995,Z1231,Z1231⟩,⟨Z2160,Z6026,Z2160,Z2160⟩,⟨Z2821,(R Z7452 u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z497 74),Z4248,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1421 91),Z5132,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2366,(R Z6504 u104 104),Z2366,Z2366⟩,⟨(R u121 Z2975 121),Z7683,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z707,Z4552,Z707,Z707⟩,⟨Z1552,Z5392,Z1552,Z1552⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6702,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3197,Z7794,Z3197,Z3197⟩⟩,⟨⟨(R u18 Z1001 18),(R Z4765 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R Z1786 u36 36) u163 163),Z5727,(R (R Z1786 u36 36) u163 163),(R (R Z1786 u36 36) u163 163)⟩,⟨Z2675,(R (R Z7299 u80 80) u104 104),Z2675,Z2675⟩,Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4016 u8 8),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1247,Z5035,Z1247,Z1247⟩,⟨(R Z2220 u108 108),(R Z6301 u80 80),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2853 u103 103),(R Z7476 u80 80),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u27 Z531 27),Z4312,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1473 u21 21),Z5163,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2382,Z6550,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7704,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4612,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1590 91),(R Z5452 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u18 Z2554 18),(R Z6791 u80 80),(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3220,(R Z7817 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R Z1039 u82 82),(R Z4831 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5772 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2691,Z7356,Z2691,Z2691⟩,Z3460⟩⟩,⟨⟨⟨Z179,Z4076,Z179,Z179⟩,⟨(R Z1355 u82 82),Z5065,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u37 Z2278 37),(R Z6329 u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z2908 u104 104),Z7641,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 Z593 74),Z4400,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1513,Z5190,Z1513,Z1513⟩,⟨Z2424,(R Z6606 u104 104),Z2424,Z2424⟩,⟨(R u57 Z3118 57),(R Z7742 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4676,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1636,(R (R Z5490 u22 22) u56 56),Z1636,Z1636⟩,⟨(R Z2591 u82 82),Z6846,(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3258⟩,⟨⟨(R u85 Z1130 85),(R (R Z4885 u8 8) u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R Z5812 u56 56),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R u101 Z2732 101),Z7383,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3591⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z4156,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R u91 Z1389 91),(R (R Z5092 u22 22) u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),(R Z6463 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2942 121),(R Z7661 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4488,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1535,Z5350,Z1535,Z1535⟩,⟨Z2444,(R Z6622 u104 104),Z2444,Z2444⟩,⟨Z3174,Z7768,Z3174,Z3174⟩⟩,⟨⟨(R u27 Z956 27),(R Z4740 u8 8),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5591,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2632,Z6870,Z2632,Z2632⟩,(R (R Z3288 u56 56) u192 192)⟩,⟨⟨(R u71 Z1184 71),Z4934,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u57 Z2067 57),(R Z5870 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2788,(R Z7433 u80 80),Z2788,Z2788⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z4949,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u121 Z2106 121),Z5968,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2796,(R Z7439 u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z417 1),(R Z4175 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1394,(R (R Z5098 u22 22) u56 56),Z1394,Z1394⟩,⟨Z2345,Z6473,Z2345,Z2345⟩,⟨(R u57 Z2947 57),(R Z7666 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z675,Z4508,Z675,Z675⟩,⟨Z1540,(R Z5374 u36 36),Z1540,Z1540⟩,⟨Z2449,(R Z6627 u104 104),Z2449,Z2449⟩,⟨Z3180,(R Z7774 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u91 Z973 91),(R Z4750 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u162 162),Z5656,(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R (R Z1733 u36 36) u38 38) u162 162)⟩,⟨Z2644,Z6875,Z2644,Z2644⟩,Z3295⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3883,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1236,(R Z5020 u36 36),Z1236,Z1236⟩,⟨Z2170,Z6245,Z2170,Z2170⟩,⟨(R (R Z2829 u56 56) u183 183),(R Z7458 u80 80),(R (R Z2829 u56 56) u183 183),(R (R Z2829 u56 56) u183 183)⟩⟩,⟨⟨(R u74 Z504 74),Z4268,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1426 91),Z5145,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,Z6518,Z2371,Z2371⟩,⟨(R u121 Z2980 121),(R Z7689 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z727,(R Z4568 u36 36),Z727,Z727⟩,⟨(R u27 Z1560 27),(R Z5404 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2519 121),(R Z6771 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3202,(R Z7806 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z1014,(R (R Z4789 u8 8) u36 36),Z1014,Z1014⟩,⟨Z1799,Z5735,Z1799,Z1799⟩,⟨Z2680,(R Z7305 u80 80),Z2680,Z2680⟩,Z3311⟩⟩,⟨⟨⟨Z141,(R Z4032 u8 8),Z141,Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5040,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2227 44),(R Z6312 u80 80),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2886,(R Z7481 u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u91 Z554 91),(R Z4343 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1487 85),(R Z5174 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2401,Z6564,Z2401,Z2401⟩,⟨Z3091,(R Z7710 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z784,(R Z4636 u56 56),Z784,Z784⟩,⟨(R u91 Z1598 91),(R Z5463 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2562,Z6826,Z2562,Z2562⟩,⟨Z3235,Z7837,Z3235,Z3235⟩⟩,⟨⟨(R u85 Z1073 85),(R Z4851 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1878 37),(R Z5780 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2696,Z7364,Z2696,Z2696⟩,Z3543⟩⟩,⟨⟨⟨Z187,Z4096,Z187,Z187⟩,⟨(R u27 Z1377 27),(R Z5073 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2290 37),(R Z6342 u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2930 121),Z7648,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u141 141),Z4428,(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R (R Z1524 u22 22) u158 158),Z5277,(R (R Z1524 u22 22) u158 158),(R (R Z1524 u22 22) u158 158)⟩,⟨(R Z2433 u103 103),(R Z6611 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3142 121),(R Z7747 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u18 Z898 18),(R Z4696 u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1650,(R Z5496 u22 22),Z1650,Z1650⟩,⟨Z2604,Z6852,Z2604,Z2604⟩,Z3264⟩,⟨⟨Z1157,(R (R Z4898 u8 8) u56 56),Z1157,Z1157⟩,⟨(R u37 Z1959 37),Z5829,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7389,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1206,(R Z4963 u22 22),Z1206,Z1206⟩,⟨(R u44 Z2119 44),Z5985,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2802,(R Z7444 u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4188,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1398 27),Z5106,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6486,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u57 Z2951 57),Z7676,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u6 Z685 6),Z4524,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1544,(R Z5379 u36 36),Z1544,Z1544⟩,⟨(R u44 Z2453 44),Z6660,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3187,Z7784,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z982 91),(R Z4756 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1752,Z5691,Z1752,Z1752⟩,⟨Z2649,Z6880,Z2649,Z2649⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3980 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1240,Z5026,Z1240,Z1240⟩,⟨Z2181,(R Z6262 u104 104),Z2181,Z2181⟩,⟨Z2836,(R (R Z7463 u80 80) u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u74 Z509 74),Z4284,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1430 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2375,Z6536,Z2375,Z2375⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7696,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z737,(R Z4584 u36 36),Z737,Z737⟩,⟨(R u27 Z1570 27),(R Z5431 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2537,(R Z6783 u80 80),Z2537,Z2537⟩,⟨Z3206,(R Z7810 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z1032,(R (R (R Z4803 u8 8) u22 22) u36 36),Z1032,Z1032⟩,⟨(R Z1814 u103 103),(R Z5747 u56 56),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2684,Z7343,Z2684,Z2684⟩,Z3315⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R Z4044 u8 8),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5051 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2235 44),(R (R Z6318 u80 80) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2892,(R Z7486 u80 80),Z2892,Z2892⟩⟩,⟨⟨Z560,(R (R Z4356 u22 22) u56 56),Z560,Z560⟩,⟨Z1501,Z5178,Z1501,Z1501⟩,⟨(R Z2406 u175 175),(R Z6572 u104 104),(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨(R Z3101 u108 108),(R Z7733 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z793,Z4652,Z793,Z793⟩,⟨Z1621,(R Z5473 u22 22),Z1621,Z1621⟩,⟨Z2578,Z6835,Z2578,Z2578⟩,⟨Z3240,Z7844,Z3240,Z3240⟩⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4861 u8 8) u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z5789,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨Z2700,Z7368,Z2700,Z2700⟩,Z3570⟩⟩,⟨⟨⟨Z191,Z4112,Z191,Z191⟩,⟨(R u91 Z1381 91),Z5082,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),Z6450,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2934 121),(R Z7652 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z4452,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨Z1528,Z5297,Z1528,Z1528⟩,⟨Z2437,(R Z6615 u104 104),Z2437,Z2437⟩,⟨Z3155,Z7757,Z3155,Z3155⟩⟩,⟨⟨(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),(R Z4712 u56 56),(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146)⟩,⟨(R Z1656 u80 80),(R Z5506 u22 22),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2618,(R Z6857 u104 104),Z2618,Z2618⟩,Z3270⟩,⟨⟨(R u85 Z1175 85),Z4912,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1970 37),(R Z5848 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182),(R Z7423 u80 80),(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182),(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152),(R Z4975 u56 56),(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152),(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152)⟩,⟨Z2148,(R Z5999 u104 104),Z2148,Z2148⟩,⟨Z2806,(R Z7449 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z488 74),Z4228,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1402 27),(R Z5123 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2359,(R Z6501 u104 104),Z2359,Z2359⟩,⟨(R u57 Z2955 57),Z7680,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4540 u56 56),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1549,(R Z5386 u56 56),Z1549,Z1549⟩,⟨(R (R Z2482 u104 104) u108 108),Z6688,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3194,Z7789,Z3194,Z3194⟩⟩,⟨⟨(R u18 Z992 18),(R Z4761 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1762,Z5720,Z1762,Z1762⟩,⟨(R (R (R Z2670 u36 36) u56 56) u180 180),(R Z7296 u80 80),(R (R (R Z2670 u36 36) u56 56) u180 180),(R (R (R Z2670 u36 36) u56 56) u180 180)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4004 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1244,(R Z5032 u56 56),Z1244,Z1244⟩,⟨Z2214,Z6272,Z2214,Z2214⟩,⟨Z2845,(R (R Z7467 u80 80) u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u27 Z518 27),(R Z4300 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1457,Z5159,Z1457,Z1457⟩,⟨Z2379,(R Z6540 u104 104),Z2379,Z2379⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7701,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u71 Z765 71),Z4600,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1584 91),(R Z5442 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u18 Z2548 18),(R Z6788 u80 80),(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3210,(R Z7814 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R Z1036 u82 82),(R (R (R Z4809 u8 8) u22 22) u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1854,(R (R Z5757 u36 36) u56 56),Z1854,Z1854⟩,⟨Z2688,Z7350,Z2688,Z2688⟩,Z3347⟩⟩,⟨⟨⟨Z175,Z4060,Z175,Z175⟩,⟨(R Z1330 u10 10),Z5057,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R u44 Z2246 44) u172 172),(R Z6326 u80 80),(R (R u44 Z2246 44) u172 172),(R (R u44 Z2246 44) u172 172)⟩,⟨Z2900,Z7634,Z2900,Z2900⟩⟩,⟨⟨(R u44 Z583 44),Z4380,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1507,(R Z5187 u56 56),Z1507,Z1507⟩,⟨Z2415,Z6598,Z2415,Z2415⟩,⟨(R u57 Z3106 57),Z7738,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z801 u8 8) u144 144),Z4664,(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨Z1628,(R Z5485 u22 22),Z1628,Z1628⟩,⟨Z2588,Z6843,Z2588,Z2588⟩,⟨Z3247,Z7850,Z3247,Z3247⟩⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z4876 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z5799,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2712 37),(R Z7374 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3577⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z4140,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1385 91),(R Z5089 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),Z6458,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2939 121),Z7657,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z660,Z4468,Z660,Z660⟩,⟨Z1532,(R Z5322 u22 22),Z1532,Z1532⟩,⟨(R u44 Z2441 44),(R Z6619 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3167,Z7761,Z3167,Z3167⟩⟩,⟨⟨(R u27 Z945 27),Z4728,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5548 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2626,(R Z6861 u104 104),Z2626,Z2626⟩,Z3277⟩,⟨⟨(R u71 Z1180 71),Z4928,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R Z5863 u56 56),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,⟨Z2780,(R Z7428 u80 80),Z2780,Z2780⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1232,Z5005,Z1232,Z1232⟩,⟨(R u74 Z2161 74),Z6028,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2823,(R (R Z7453 u80 80) u104 104),Z2823,Z2823⟩⟩,⟨⟨(R u74 Z498 74),Z4252,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1422 91),(R Z5134 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,Z6509,Z2367,Z2367⟩,⟨(R u121 Z2976 121),Z7684,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4556 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1553,Z5394,Z1553,Z1553⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z6764 u80 80),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3198,Z7795,Z3198,Z3198⟩⟩,⟨⟨(R u18 Z1002 18),(R Z4766 u8 8),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R (R Z1787 u36 36) u163 163),(R Z5728 u56 56),(R (R Z1787 u36 36) u163 163),(R (R Z1787 u36 36) u163 163)⟩,⟨Z2676,(R Z7301 u80 80),Z2676,Z2676⟩,Z3307⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4020 u8 8),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1249,Z5036,Z1249,Z1249⟩,⟨(R Z2221 u108 108),(R Z6302 u80 80),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2855 u103 103),(R Z7477 u80 80),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4316 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1475 85),Z5164,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2388,Z6552,Z2388,Z2388⟩,⟨Z3052,(R Z7706 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z778,Z4616,Z778,Z778⟩,⟨(R u91 Z1591 91),(R Z5453 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u18 Z2557 18),Z6818,(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨Z3225,Z7833,Z3225,Z3225⟩⟩,⟨⟨(R Z1041 u82 82),(R Z4838 u8 8),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1867 u104 104),(R Z5774 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2692,Z7358,Z2692,Z2692⟩,Z3465⟩⟩,⟨⟨⟨Z181,Z4080,Z181,Z181⟩,⟨(R u27 Z1362 27),Z5066,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u37 Z2281 37),(R Z6330 u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z2909 u104 104),Z7643,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z605 74),Z4404,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1516,Z5191,Z1516,Z1516⟩,⟨Z2427,(R Z6607 u104 104),Z2427,Z2427⟩,⟨(R u121 Z3132 121),(R Z7743 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4680 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1641,(R Z5492 u22 22),Z1641,Z1641⟩,⟨(R Z2592 u82 82),Z6847,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3259⟩,⟨⟨Z1136,(R Z4886 u8 8),Z1136,Z1136⟩,⟨(R u101 Z1936 101),(R Z5813 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2734 101),Z7384,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3593⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4160,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u91 Z1390 91),(R Z5093 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),(R Z6464 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2943 121),(R Z7662 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4492,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1536,Z5361,Z1536,Z1536⟩,⟨Z2445,(R Z6623 u104 104),Z2445,Z2445⟩,⟨Z3175,(R Z7770 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u91 Z964 91),(R Z4744 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5601,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2633,Z6871,Z2633,Z2633⟩,Z3291⟩,⟨⟨(R u85 (R u71 Z1186 71) 85),(R Z4937 u22 22),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u57 Z2070 57),(R Z5871 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2790,(R Z7434 u80 80),Z2790,Z2790⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33110 ok33110)
