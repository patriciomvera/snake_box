import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s11113 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 12249124496039062568972) (lf 8925921332) (lf 747678908312502292)) (node (lf 10403094675) (lf 1585320401457315920) (lf 6442893364) (lf 10403094675)) (node (lf 1384489) (lf 132507124957360) (lf 139646433132598) (lf 1384489)) (node (lf 94905178124558541550665770) (lf 3162439) (lf 139646433427532) (lf 94905178124558541550665770))) (node (node (lf 581639) (lf 62128917192781) (lf 139646903238752) (lf 882790193923850266)) (node (lf 3825475609) (lf 62129454243941) (lf 8053686324) (lf 3825475609)) (node (lf 1532075) (lf 66527500640313) (lf 102261292892218) (lf 1532075)) (node (lf 8523341879) (lf 3277145) (lf 131948912345172) (lf 8523341879))) (node (node (lf 7379454317793767374980) (lf 52232775720983) (lf 95665565122606) (lf 12348522552)) (node (lf 1812111373) (lf 1958091) (lf 1144031961552699444) (lf 1812111373)) (node (lf 7010555477762724118670) (lf 17114710206) (lf 102261293056058) (lf 7010555477762724118670)) (node (lf 46734412128323) (lf 3424615) (lf 139646433263712) (lf 46734412128323))) (node (node (lf 927837190414786694) (lf 14564376776) (lf 927837187193028654) (lf 14496284760)) (node (lf 10551960982613844508694) (lf 8523735087) (lf 102259682132022) (lf 10551960982613844508694)) (node (lf 31339638579237) (lf 3457327) (lf 6443139148) (lf 31339638579237)) (node (lf 14564270279) (lf 3449251) (lf 81373255860236) (lf 14564270279)))) (node (node (node (lf 1597579) (lf 100949364644900102929465414) (lf 8926298164) (lf 1044916484390223892)) (node (lf 83572884127876) (lf 827491) (lf 102260219002932) (lf 83572884127876)) (node (lf 7046897705) (lf 974931) (lf 8053850166) (lf 7046897705)) (node (lf 12752216234) (lf 3457357) (lf 113257751511118) (lf 12752216234))) (node (node (lf 79791760605869320014184452) (lf 131955422724240) (lf 126452763656294) (lf 101165807632416)) (node (lf 14563877015) (lf 66527500738601) (lf 113256409186356) (lf 14563877015)) (node (lf 12550758539) (lf 13872496543862660726840) (lf 927843784262795322) (lf 12550758539)) (node (lf 17114325167) (lf 3440993) (lf 126451891093588) (lf 17114325167))) (node (node (lf 13624254603) (lf 14497276054) (lf 7896044228741662457902) (lf 13288128572)) (node (lf 4093911053) (lf 7584194661) (lf 8053850164) (lf 4093911053)) (node (lf 8781505959783715618958) (lf 3514795) (lf 1144016568389992506) (lf 8781505959783715618958)) (node (lf 13222035588) (lf 3285391) (lf 131949449314400) (lf 13222035588))) (node (node (lf 3288473613) (lf 1654938) (lf 1144009971320127534) (lf 3288473613)) (node (lf 2885984291) (lf 16175194319) (lf 1144016568389681206) (lf 2885984291)) (node (lf 33538661720085) (lf 3522869) (lf 8053751884) (lf 33538661720085)) (node (lf 15638143177) (lf 3219847) (lf 666610816484802574) (lf 15638143177)))) (node (node (node (lf 7158066364012550996100) (lf 114912858300559) (lf 8926462004) (lf 891794096388620308)) (node (lf 1237015) (lf 13134568226422340206628) (lf 102262634922036) (lf 1237015)) (node (lf 12416524453) (lf 8523817079) (lf 139646433263670) (lf 12416524453)) (node (lf 34638576148527) (lf 3375445) (lf 1144027563506466894) (lf 34638576148527))) (node (node (lf 1384581) (lf 48933972369477) (lf 95663954493486) (lf 118757993938976)) (node (lf 14563942553) (lf 131957033582760) (lf 6711574580) (lf 14563942553)) (node (lf 11409850508) (lf 14093884496544902529118) (lf 963872580610719802) (lf 11409850508)) (node (lf 12819243169) (lf 3375461) (lf 139646433427540) (lf 12819243169))) (node (node (lf 1155085) (lf 53332287348821) (lf 8855274920576303972398) (lf 15570108476)) (node (lf 2214780943) (lf 7584211047) (lf 8053882932) (lf 2214780943)) (node (lf 16174686383) (lf 3195157) (lf 8855473085556978401338) (lf 16174686383)) (node (lf 127008023060679) (lf 3482023) (lf 1144046255204073572) (lf 127008023060679))) (node (node (lf 14026940559) (lf 6510338127) (lf 1080959575597514798) (lf 14026940559)) (node (lf 55528894275619) (lf 16040911023) (lf 131948912148534) (lf 55528894275619)) (node (lf 93696104730989123407855654) (lf 3473719) (lf 8053850188) (lf 93696104730989123407855654)) (node (lf 13893198019) (lf 3408255) (lf 828740403070435342) (lf 13893198019)))) (node (node (node (lf 1220741) (lf 1712209) (lf 102263507845178) (lf 87970996813846)) (node (lf 83573018345606) (lf 130857454854342) (lf 6443073588) (lf 83573018345606)) (node (lf 3959808043) (lf 8523800679) (lf 1144046255204073526) (lf 3959808043)) (node (lf 69823216705583) (lf 3359063) (lf 131948912312404) (lf 69823216705583))) (node (node (lf 1646737) (lf 1531272257522515988) (lf 837765192095285294) (lf 11006345252)) (node (lf 12550627475) (lf 909411) (lf 117654187327540) (lf 12550627475)) (node (lf 131403519221927) (lf 115457101795695841518534718) (lf 1080966172667183162) (lf 131403519221927)) (node (lf 12349472928) (lf 3506533) (lf 9372026971011221946454) (lf 12349472928))) (node (node (lf 5301723147) (lf 66526426865689) (lf 95663149383726) (lf 13154107460)) (node (lf 6375563279) (lf 8523735143) (lf 1144040757645852724) (lf 6375563279)) (node (lf 16174686353) (lf 3408159) (lf 9372026955618059157562) (lf 16174686353)) (node (lf 5973286983) (lf 3506547) (lf 1144040757646000230) (lf 5973286983))) (node (node (lf 11879587985) (lf 53332690018385) (lf 1080959576134516782) (lf 11879587985)) (node (lf 56628540203047) (lf 1974385) (lf 1080977167783411766) (lf 56628540203047)) (node (lf 66524279136309) (lf 3473723) (lf 126451891093580) (lf 66524279136309)) (node (lf 1663115) (lf 3539327) (lf 9530228750) (lf 1663115))))) (node (node (node (node (lf 1138823) (lf 12249124497688531337228) (lf 102263507337268) (lf 7231952420594004721684)) (node (lf 10403111059) (lf 1585320401457315872) (lf 6711328820) (lf 10403111059)) (node (lf 3825541159) (lf 132507124760752) (lf 117654455762998) (lf 3825541159)) (node (lf 94905178124558541550665754) (lf 3211591) (lf 113256140800078) (lf 94905178124558541550665754))) (node (node (lf 1171591) (lf 131955422773448) (lf 8926462052) (lf 10335256602)) (node (lf 5973155865) (lf 66527500755045) (lf 139646433067060) (lf 5973155865)) (node (lf 1400971) (lf 1693419988264484952) (lf 1035930175722324026) (lf 1400971)) (node (lf 8523341871) (lf 3318163) (lf 8053882964) (lf 8523341871))) (node (node (lf 9597722763) (lf 103367511432038939215151174) (lf 1144009971319881774) (lf 12751192124)) (node (lf 4093861909) (lf 1958059) (lf 6711672884) (lf 4093861909)) (node (lf 8781505959783715651750) (lf 17114710206) (lf 1035930175722487866) (lf 8781505959783715651750)) (node (lf 46734412161093) (lf 3457383) (lf 1080990361923141728) (lf 46734412161093))) (node (node (lf 927837190347636870) (lf 14564376728) (lf 95663954755630) (lf 15570108510)) (node (lf 10551960982613844508686) (lf 7449731119) (lf 102260219002934) (lf 10551960982613844508686)) (node (lf 33538930286629) (lf 3375413) (lf 6711574604) (lf 33538930286629)) (node (lf 14027399365) (lf 3473785) (lf 87970325725196) (lf 14027399365)))) (node (node (node (lf 1335443) (lf 100949364644900102929465358) (lf 131948911951877) (lf 9932603412)) (node (lf 83572884127876) (lf 843875) (lf 102261024309300) (lf 83572884127876)) (node (lf 11342766245) (lf 811059) (lf 139646433230902) (lf 11342766245)) (node (lf 12550750362) (lf 3490125) (lf 1144027563506270286) (lf 12550750362))) (node (node (lf 1187975) (lf 5839167571) (lf 139646903238776) (lf 10737909792)) (node (lf 10805780629) (lf 66528037642281) (lf 1035941170838618164) (lf 10805780629)) (node (lf 11879669925) (lf 1040507) (lf 8486430117691059191866) (lf 11879669925)) (node (lf 139650796044462) (lf 3473761) (lf 1144040757645852756) (lf 139650796044462))) (node (node (lf 10403045515) (lf 118761685827734) (lf 837765194645454894) (lf 13959299132)) (node (lf 4093812749) (lf 7584194637) (lf 139646433230900) (lf 4093812749)) (node (lf 1450033) (lf 3383707) (lf 1080966172667314234) (lf 1450033)) (node (lf 13423386756) (lf 3375473) (lf 1144046255204073568) (lf 13423386756))) (node (node (lf 9731956877) (lf 69825498701911) (lf 963865984212058158) (lf 9731956877)) (node (lf 11208532131) (lf 16175194287) (lf 5637767222) (lf 11208532131)) (node (lf 11363464596172608782356) (lf 3359031) (lf 139646433132620) (lf 11363464596172608782356)) (node (lf 1663051) (lf 3416479) (lf 675618013457858574) (lf 1663051)))) (node (node (node (lf 172037) (lf 114912858267791) (lf 139646903238708) (lf 936830092662407188)) (node (lf 3691175955) (lf 13134568224772871192612) (lf 113254932774964) (lf 3691175955)) (node (lf 15637749925) (lf 8121147495) (lf 1080990361923141686) (lf 15637749925)) (node (lf 4228341815) (lf 3391829) (lf 1080981565829988436) (lf 4228341815))) (node (node (lf 1646725) (lf 48933972369429) (lf 1035923578652360750) (lf 10738188320)) (node (lf 14564139161) (lf 128108541313192) (lf 131948912214068) (lf 14564139161)) (node (lf 11812503692) (lf 14093884496544902529086) (lf 102261024522298) (lf 11812503692)) (node (lf 12752191664) (lf 3391845) (lf 1080981565830070358) (lf 12752191664))) (node (node (lf 5167521805) (lf 66526426882133) (lf 837765196256067630) (lf 882809986878046270)) (node (lf 6375612439) (lf 8523751535) (lf 139646433263668) (lf 6375612439)) (node (lf 16174686377) (lf 3162391) (lf 1035930176930496570) (lf 16174686377)) (node (lf 127008023109831) (lf 3359091) (lf 139646433427556) (lf 127008023109831))) (node (node (lf 10805715085) (lf 8523620447) (lf 95665565466670) (lf 10805715085)) (node (lf 10773132748219717271556) (lf 17114718415) (lf 8053686326) (lf 10773132748219717271556)) (node (lf 93696104730989123407855638) (lf 3359035) (lf 139646433230924) (lf 93696104730989123407855638)) (node (lf 1695947) (lf 3441023) (lf 78071634296846) (lf 1695947)))) (node (node (node (lf 1351813) (lf 53331750412365) (lf 139646903238740) (lf 82469680807958)) (node (lf 1677910037) (lf 130857454854310) (lf 6711509044) (lf 1677910037)) (node (lf 3959775267) (lf 8523800631) (lf 139646433427510) (lf 3959775267)) (node (lf 8523341883) (lf 3408215) (lf 8053850196) (lf 8523341883))) (node (node (lf 1384601) (lf 1531270608053633044) (lf 95663954509870) (lf 118758262374436)) (node (lf 12550627467) (lf 909355) (lf 117654455762996) (lf 12550627467)) (node (lf 105015240155279) (lf 2089198) (lf 102262635135034) (lf 105015240155279)) (node (lf 1597507) (lf 3539301) (lf 1144031961552978006) (lf 1597507))) (node (node (lf 5301985295) (lf 103971162662587912732344344) (lf 95663954690094) (lf 118761215164496)) (node (lf 4228046863) (lf 7449927759) (lf 131949449314356) (lf 4228046863)) (node (lf 3691421747) (lf 3490079) (lf 113255335444556) (lf 3691421747)) (node (lf 5973286981) (lf 3375481) (lf 1144046255204139120) (lf 5973286981))) (node (node (lf 14027071633) (lf 53332690018337) (lf 1144009971320422446) (lf 14027071633)) (node (lf 783718705347707014) (lf 13577312605488510992464) (lf 6443139126) (lf 783718705347707014)) (node (lf 66524279119913) (lf 3506491) (lf 1144040757645852748) (lf 66524279119913)) (node (lf 44535388872717) (lf 95666437521454) (lf 84672327663636) (lf 44535388872717))))) (node (node (node (node (lf 1204363) (lf 1695823) (lf 8926167092) (lf 101165002326036)) (node (lf 5704687637) (lf 1585320401457250336) (lf 139646432886836) (lf 5704687637)) (node (lf 3825541157) (lf 132506722107568) (lf 6711672886) (lf 3825541157)) (node (lf 94905178124557991190806554) (lf 3375437) (lf 113256409235534) (lf 94905178124557991190806554))) (node (node (lf 1237127) (lf 114912791167120) (lf 139646433263621) (lf 104463939911706)) (node (lf 10805780631) (lf 66528037642343) (lf 113255335444532) (lf 10805780631)) (node (lf 12550791339) (lf 1693419988264484920) (lf 102262635069498) (lf 12550791339)) (node (lf 12819325103) (lf 3375457) (lf 139646433263700) (lf 12819325103))) (node (node (lf 10403029131) (lf 103367511432038939215151126) (lf 7600896323561772761134) (lf 972885277557686332)) (node (lf 2214764557) (lf 1663147) (lf 126450683084852) (lf 2214764557)) (node (lf 8781442908838841073806) (lf 3162371) (lf 1080966172667281466) (lf 8781442908838841073806)) (node (lf 55531042086981) (lf 3359083) (lf 126451891093600) (lf 55531042086981))) (node (node (lf 2214731791) (lf 14564262040) (lf 95664223191086) (lf 2214731791)) (node (lf 794657) (lf 16175194343) (lf 102261024309302) (lf 794657)) (node (lf 33538930286613) (lf 3391797) (lf 126450682986572) (lf 33538930286613)) (node (lf 15638012101) (lf 3506553) (lf 9395732492) (lf 15638012101)))) (node (node (node (lf 1597587) (lf 100949364644899552838074382) (lf 131950321729588) (lf 104463537258516)) (node (lf 10000416900) (lf 57731139018789) (lf 102261292744756) (lf 10000416900)) (node (lf 11879653543) (lf 679987) (lf 131948912345142) (lf 11879653543)) (node (lf 4094124085) (lf 3359055) (lf 1144027563506303054) (lf 4094124085))) (node (node (lf 1253511) (lf 5704933443) (lf 837765192095268910) (lf 882793494203629600)) (node (lf 14563877013) (lf 132506789404841) (lf 1080977167783411764) (lf 14563877013)) (node (lf 11812552868) (lf 1007675) (lf 8855364999165921312826) (lf 11812552868)) (node (lf 12819308721) (lf 3490145) (lf 131949449314388) (lf 12819308721))) (node (node (lf 11476787339) (lf 14430027926) (lf 837765194913890350) (lf 14496235580)) (node (lf 1279039888104259596) (lf 7315693645) (lf 126450683117620) (lf 1279039888104259596)) (node (lf 1450159) (lf 3178761) (lf 102262635266106) (lf 1450159)) (node (lf 1630279) (lf 3441009) (lf 139646433427552) (lf 1630279))) (node (node (lf 10805715087) (lf 6510338135) (lf 95664223289390) (lf 10805715087)) (node (lf 11476967587) (lf 17114718439) (lf 6443073590) (lf 11476967587)) (node (lf 11363446580124630417428) (lf 3408183) (lf 126450683084876) (lf 11363446580124630417428)) (node (lf 5302231115) (lf 3359103) (lf 82472901722126) (lf 5302231115)))) (node (node (node (lf 303109) (lf 1071971074416656582) (lf 102263507681338) (lf 118757188632596)) (node (lf 5838921751) (lf 108203214782563847118798886) (lf 5637767220) (lf 5838921751)) (node (lf 15637881001) (lf 8121147479) (lf 126451891093558) (lf 15637881001)) (node (lf 69823216705591) (lf 3473749) (lf 6711672916) (lf 69823216705591))) (node (node (lf 1253521) (lf 48933972254741) (lf 1080959575597154350) (lf 127554087092256)) (node (lf 1269787) (lf 131957033337000) (lf 8053751860) (lf 1269787)) (node (lf 91277957943850287122169894) (lf 14093884496544902398014) (lf 102261292957754) (lf 91277957943850287122169894)) (node (lf 12752191648) (lf 3424613) (lf 117655798022230) (lf 12752191648))) (node (node (lf 79174300680324) (lf 66526963769431) (lf 9371783754641110941742) (lf 936856480941473860)) (node (lf 6375612431) (lf 7584211023) (lf 1080990361923141684) (lf 6375612431)) (node (lf 1450129) (lf 3391773) (lf 9371981919621785370682) (lf 1450129)) (node (lf 1646665) (lf 3391859) (lf 1080990362460094566) (lf 1646665))) (node (node (lf 11879456909) (lf 8523604055) (lf 1144009971320225838) (lf 11879456909)) (node (lf 92370051022980) (lf 17114718383) (lf 139646433067062) (lf 92370051022980)) (node (lf 1515577) (lf 3391803) (lf 8053882956) (lf 1515577)) (node (lf 13893197963) (lf 3473791) (lf 9529950222) (lf 13893197963)))) (node (node (node (lf 1613957) (lf 62127843434573) (lf 8053850117) (lf 10066821142)) (node (lf 3825410071) (lf 130857387475110) (lf 126450682921012) (lf 3825410071)) (node (lf 3959775243) (lf 7986798647) (lf 102260219150394) (lf 3959775243)) (node (lf 4228309039) (lf 3178841) (lf 139646433230932) (lf 4228309039))) (node (node (lf 1646745) (lf 1531272257522401300) (lf 95664222945326) (lf 11140562982)) (node (lf 102264984453258) (lf 811051) (lf 1035945568885194804) (lf 102264984453258)) (node (lf 105015105904783) (lf 17114710206) (lf 1144016568389894202) (lf 105015105904783)) (node (lf 4765294659) (lf 3359079) (lf 131948912345184) (lf 4765294659))) (node (node (lf 783705509597364358) (lf 103972048106303450790821912) (lf 95665565302830) (lf 13959413840)) (node (lf 6375530511) (lf 7449927727) (lf 1144046255204073524) (lf 6375530511)) (node (lf 3959857203) (lf 3309861) (lf 113257751363660) (lf 3959857203)) (node (lf 7047159881) (lf 3408249) (lf 972881979761164350) (lf 7047159881))) (node (node (lf 1543675923) (lf 53332689952801) (lf 5100716084) (lf 1543675923)) (node (lf 8486285992611741450374) (lf 13577312605488510992432) (lf 6711574582) (lf 8486285992611741450374)) (node (lf 12416516248) (lf 3522875) (lf 131949449314380) (lf 12416516248)) (node (lf 12249124497688531386436) (lf 837765197128482862) (lf 87970862596116) (lf 12249124497688531386436))))) (node (node (node (node (lf 1335435) (lf 44535523106831) (lf 8926265396) (lf 882786895388966932)) (node (lf 83418980840614172431630340) (lf 1585320401054597152) (lf 102259682132020) (lf 83418980840614172431630340)) (node (lf 3825606697) (lf 974947) (lf 131948912312374) (lf 3825606697)) (node (lf 105015911211163) (lf 3440973) (lf 1080977167783460942) (lf 105015911211163))) (node (node (lf 1368199) (lf 131955422773392) (lf 139646433263623) (lf 882790195668746266)) (node (lf 12416393367) (lf 66528037642341) (lf 113256140750900) (lf 12416393367)) (node (lf 11745452171) (lf 1693419988264353848) (lf 1144016568389828666) (lf 11745452171)) (node (lf 17114325179) (lf 3408225) (lf 1080990361923141716) (lf 17114325179))) (node (node (lf 11476770955) (lf 14497276102) (lf 837765193840148526) (lf 13153894460)) (node (lf 4093911061) (lf 15973564586) (lf 131948912312372) (lf 4093911061)) (node (lf 8781505959783715651726) (lf 3293443) (lf 102262635233338) (lf 8781505959783715651726)) (node (lf 109964384813188) (lf 3457387) (lf 1144040757645852768) (lf 109964384813188))) (node (node (lf 2214731789) (lf 1663131) (lf 1080959575597416494) (lf 2214731789)) (node (lf 10805772432) (lf 17114734831) (lf 1035930175722176566) (lf 10805772432)) (node (lf 31339638464533) (lf 3424565) (lf 131948912214092) (lf 31339638464533)) (node (lf 15638077641) (lf 3187075) (lf 104463000387596) (lf 15638077641)))) (node (node (node (lf 1597603) (lf 114912858300615) (lf 131948911951879) (lf 107762072190996)) (node (lf 10201768068) (lf 13134568226422340206660) (lf 1080966172666970164) (lf 10201768068)) (node (lf 15637749927) (lf 13651140118577370775602) (lf 8053882934) (lf 15637749927)) (node (lf 1564735) (lf 3457359) (lf 1080977168320561230) (lf 1564735))) (node (node (lf 1253509) (lf 5704933395) (lf 95662612316206) (lf 114359947362336)) (node (lf 12416458905) (lf 131957033582792) (lf 6443139124) (lf 12416458905)) (node (lf 11812552844) (lf 2089087) (lf 927843785873408058) (lf 11812552844)) (node (lf 12819308705) (lf 3514795) (lf 1144046255204073556) (lf 12819308705))) (node (node (lf 13624270987) (lf 1777753) (lf 8486340039101441851438) (lf 770108)) (node (lf 6375612443) (lf 1957999) (lf 131948912345140) (lf 6375612443)) (node (lf 16174686383) (lf 3260681) (lf 1144016568390025274) (lf 16174686383)) (node (lf 98530627489893313900199942) (lf 3457393) (lf 1144040757645852772) (lf 98530627489893313900199942))) (node (node (lf 11879456911) (lf 69825498701903) (lf 1035923578652721198) (lf 11879456911)) (node (lf 1351717) (lf 16040911055) (lf 6711509046) (lf 1351717)) (node (lf 11363464594523139899412) (lf 3424567) (lf 131948912312396) (lf 11363464594523139899412)) (node (lf 5167996939) (lf 3383707) (lf 87970459942926) (lf 5167996939)))) (node (node (node (lf 1155205) (lf 1071970524325265550) (lf 1080966174076698682) (lf 9932881940)) (node (lf 84023517546404981246148614) (lf 131407277777063) (lf 117653516156980) (lf 84023517546404981246148614)) (node (lf 1400875) (lf 8121147447) (lf 131949449314358) (lf 1400875)) (node (lf 4228341807) (lf 3490133) (lf 126450683084884) (lf 4228341807))) (node (node (lf 1384593) (lf 1531272257522516036) (lf 1144009971319865390) (lf 101166076067876)) (node (lf 483355) (lf 893003) (lf 139646433132596) (lf 483355)) (node (lf 91277957943849737030778894) (lf 14093884496544365527102) (lf 1035930175722389562) (lf 91277957943849737030778894)) (node (lf 12752126112) (lf 3457381) (lf 1080981566367072342) (lf 12752126112))) (node (node (lf 5301739535) (lf 66526963769429) (lf 927837185985052718) (lf 8560226106682844512324)) (node (lf 6375563287) (lf 7584210991) (lf 126451891093556) (lf 6375563287)) (node (lf 1974449) (lf 3359007) (lf 1080966173204283450) (lf 1974449)) (node (lf 4899528773) (lf 3424627) (lf 9372026979807314968678) (lf 4899528773))) (node (node (lf 14026940557) (lf 8523604047) (lf 1144009971320258606) (lf 14026940557)) (node (lf 1368103) (lf 16040714415) (lf 113256409186358) (lf 1368103)) (node (lf 31339772813353) (lf 3440955) (lf 139646433263692) (lf 31339772813353)) (node (lf 1663171) (lf 3506559) (lf 114358739402766) (lf 1663171)))) (node (node (node (lf 188423) (lf 62128917192783) (lf 8053850119) (lf 10067099670)) (node (lf 5972893719) (lf 1908841) (lf 131948912148532) (lf 5972893719)) (node (lf 1433771) (lf 7986667575) (lf 102261024456762) (lf 1433771)) (node (lf 69823216672815) (lf 3211609) (lf 126450683117652) (lf 69823216672815))) (node (node (lf 1646761) (lf 1761367) (lf 1080959575597170734) (lf 11811651632)) (node (lf 4093911067) (lf 109412288176133264657432618) (lf 1080981565829988404) (lf 4093911067)) (node (lf 131404458745999) (lf 2089150) (lf 963872581281824826) (lf 131404458745999)) (node (lf 13356277955) (lf 3408231) (lf 8053882976) (lf 13356277955))) (node (node (lf 927820697673220230) (lf 103972048137830297584074776) (lf 1144009971320061998) (lf 127557308317776)) (node (lf 6375858199) (lf 8523735119) (lf 139646433427508) (lf 6375858199)) (node (lf 3959873587) (lf 3359023) (lf 1144027563506122828) (lf 3959873587)) (node (lf 13490512069) (lf 3424633) (lf 14496325720) (lf 13490512069))) (node (node (lf 10134659219) (lf 53332287299617) (lf 5637586996) (lf 10134659219)) (node (lf 1035920284480454790) (lf 132507124957392) (lf 131948912214070) (lf 1035920284480454790)) (node (lf 1531963) (lf 3547567) (lf 1144046255204073548) (lf 1531963)) (node (lf 12248998395249496195084) (lf 95666437783598) (lf 90169885884436) (lf 12248998395249496195084))))))
set_option maxRecDepth 524288 in
private def p11113 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc441e441398272096a1e5c221043e115a131c25706220f2c141410f84ee09cc230402784c60fca005c1d309f219a4126829d0152043c00580268d831aec17d466983a6091a330c2a70645196632c86690cc11ac6358810c8d7f1ac4191436586ca0f7215dc3c905760602119c36707460f5c0b58233064d1af619286bb87460f3235cc20107160ee235bc2d30596088417d406b85a60c44153806b07910556096813102aa015235ac1f7038d1ab635683f48d131a241f946b3854e0434358832481e70a9c07946b1875e0f7228cc3b70a311abe15883c88d5b0ed417e43cb8cde0cc2035c3cb05f5010e021806b00a91aae11a807d010d1aa6055808a84ff09fc3304083810602a2353c2c502591a960228054860f0c1c185866d879219b40c046a3808e1a3603b80548d130e8c192467f868e0f6a047c0ad011d19de090818a8ce70bbc1634239810a05aa10ac2510456085404282388b6f0b34085433586220cd22c9c6730b26095c2db467384aa09442d6451981de043227cc2ef03a60a62278c1a1039d0f9e0ad83d687a3068c19a412983460b840944147823e051a1cac11f058d042e0e2810a871b127c10d84ac80230044163423984720e4c1cd438786360c5c2ed438585be19da122c09504a609121b0c3610d410dfe18e80f90d420bc6346817085370a7c14d426387460c9a10bc05b05c617a210ac22b04c50826162812e807700dc01d80e6830f061c1634183806a08a2031c0b703050136026806283d30f4417685190a0e0f9c28b84ff0a1a082412b84f90cc20bbc0f9826103a60a6410b821503d201c411442ed85da0cea0c4c1a50311090e1158237072a0e441db837f01e6090c14f81cd0531082616f84f1059a086c0f681c503fa0e1c1c2835d071a03cc2f48209053e016c0e6843f05e20a62334c2350c2d01761cc83da8097012c02e40a78106026605380988cc70a8c1924189824a0622289c04b00c50fbe15183d3859a0f4a1a0c04b00bd0bd617a834087d708dc1cb83b887a30f4428383e784e609c428c83bd09f10f4628b85130a1a0abc1e8406180e201821f0c07b01cd0f7e041809887b3095c19143d3838a03ca1e8c2a30cc50f3e0378060877b0bcc19d43b3868a00a21d6c1950ce508461458210869f0cb4334428f83220d3a0e7c32b075903ce144828e802b00540794097803e025a043c013010d008601081ce866b0cac19a429585160a521aac3eb06a90e4e1f58392875f0fac1d9434787de0d1a1ccc3ef07790dfe1f7839886d70fbc1b5435787de0d5a1b4c37f06d10e5e1d7839687170ebc1c5435b875e0d6a15fc3d1057d0ed61e883ce87470f841ef436787c20d9a1aec3e107690d361d1835c868b0f9c1a2430f87b20c3a1a3c3d3061d00a61a6802880030d1c0004675838a0b341008051026203bc085433985a20a2c33f429386561a220c0c32d03010616196818483070cb40c1429186560ce2086c2890521042e14482928153009405440fd821a03f207fc10b01fd03ee090812c811300640444027804e03ea02ac01700a9023600c808c80c7008c03141c9803219d2030c02300c10176011805c80bf008c02f408b8032022a04cc0250131023e00c808e81eb006c07a401d803a07220e3c01d038d072e00e81ca809f008c027461384aa1982308c1f3058d0d161a2800084230b6414a404f80e20844027805e8bd307b410d820a840f184c2f482070c211a8614582dd063a03e414a469f82ae04ca334c1190cd11a761728300871f0f441c7469b865a04640c881808d330a5c1bc435f87de0d7a34bc15706011a56172829a87d30bac0a88300876f0f441db435387ce0d4a1eac3eb07aa0c3a1a8c3e906a10dbe1f0836e87af0f841eb830e86cb0fac1b2469387860de209cc02902720e82348c14f05d6051a347c32d032a0eb21bec37f06f91a361b883c387a20f0a142c0e505090e361f7838c8d0b04e4014468385a60cc21e3c2eb06050afe1e382be87db0b9c19d41f183e607c21a5c125058d0cde25084b50822134414482cd038a0f040c7812100ea062c077826705260b1c1d8834b07da1a14167868302530cac19b40bb825202ec0c5468b807200f4073468985be0cda343c2e907010eb618d833486930d241d64685834e137a131c25104890986130803d04c51a0e34184df0667069c19f41f585c20cac18d819f066507c617482c6802307d40f880108d0709cc264468186560c6416c8332878b0d2c1e282be8cff0a8414a436186c20fca1c4c3d107110f2e15883ca8cfb0b4c1e4c32b06650f06090818886c30f841e0434f8232057c0c240a981520262198c32b06610a5e1e8836081ff009c07d82f101fd04e61e4834e81fb009c14b813901f919ee00d810b01d603d21c0c121058d0226040808881ff042c01380eb01fd0dd61f3838086b30dd41f58358867b0bd40d4833c8cf3065c02d80e280eb0484098812d0316011403a80548cef0cac18d81a1067119d603f808c86e70fbc1b946738656057c18d81850cda0cca113c66f0501088e1118039044d19c610d82848cdf0ac41d245d78bae1752336c3f10cd70fac1ba466982ba06022ebc5d70cd213542eb827306220cac19a83ed06960f6c335832702f2144a335c2570b4d19a60d085128ccf0394141466583e609a2158c3ef07d90abe157803f0561) (ReplayFast.packedGroup 6 0x1d41dd80ef06d205b205ec2e5021d01ce02f81310356051c05e81ad0a82130c0af814100e506b60d6833b05da0b0413480b5051e0de41db83c304621b2c1a6856c835b028418b805f031e0f140bc815b05e20a6a05ec05f031e112c218815f0179051e02f83ed035504c6050805f031e06a42a4815f099602f60bc8085017903ee17b8394817b06341ef85a88143028402f818f017a084415d808502f2017c0d28317031e051c1f9836706de05b40b980ef024203ec09881ad0362010c2f88628817b028415d805f031e056c26384c302421462050c2bb00be069405e80a0821f19dc133838081430aec02f81a506560c5c0c782430142073c34083c908da043c23782cf00160ae2121c2bb07e60d9c1218179010a05b4077815701f5090e1fa83b7080e130c24c85b701de01d205ec32b062e056c21884c309320b8416681c5057a131417282430972020c253838503da02f41fa42bb861a0c2c0af832f05760db40a0c179031a05021b6c32f00be063c2d482ba828f0c5c0a3430d80be063c185854508ae0fcc1d1848b0d0e1502185c32f00be06ac1f4829f031e0c2c0e7830d04ea12e4119853e861b017c0c78681061a150c11984c4861b017c0c7831707920b7c33680830466129a185c3f507e60edc1d1830709320f4c261425382f205ae042818d02d5090e129827504850af636583af07dd0aee02f818f0422132a15cc45b08d608ac0ab82890da6042a14dc2ed0a8503ce0e280f284730fcc2ef83d680bf0f0402f41478142115c23840a1833e0af202fc05f04720cfc285405f8536017c11c833f0b820a241648573069a0ec40a3837308ea0284209828e853708e4088833f0b9508e611c850504720444283805f02c2066c22b416182c2120211cc05f047208ce0c68179032a057c188832d05760ae4119423980be06540af8111042108c62de856f07de170a108c4c702a2130a0a9c0b70759051e0a6814682a308c422b414186ee0d9c11c411182ae06dc0d980af02fa04443428152824f03e41bb836f02e1017e19f84e50a9206842a4805f0a8a115c1f9832b024e08c42a04127861a0c2c1f1405f8a92139414d8543024e017c225412789ca122c0ad8179062e0bc42a0405f82a20bac1f48303053e017c0f9839480bf14a41c283f50786084407b81430282049c02f429b89ca122c0ad817906560c5c172866904c214fc11582530bba0f541b683dd01ee0a6c19446698cd219b62728083070a14a2334c4e50916056c0bc831707ea0fcc1db836f02e203dc34a829f0a820f4c28f4083810619922c5c28f0d261a82126c1e704490286196858b08ea046405040f3854e1afc079408383a619a4041824c852b03e414a43c786221a0a1e2c48b0666132a039c46d0986065c2d44045808a01ca192c1ed01790b8e0a883c684b3066417081190cd9058615382c906220fd41f98231076e0e8c0868161064908c6153828906220cac1fa83f3076e0e8c11883d682170b3408583d301de0a7c342830081430b8c0f683c4813b096419380a1013a038235cc2c3025d1abe17086ae81670924059824c8ceb1264263821d094d186e28583ed0a0d104e05a8664817b0e241db8289059a02f433a41eb859a0714175814f072a047c0f586a7025e03bc02886b902150af617083c885770ddc1f982ba85730af415c43eb8bea0354315434b85d60d2a11ac64d0c8e08d430543e785d60e521f1c48b07ce1392189c64f0bea037430e430984ae0d341538313076e0c241f18322862707141f5834c861f0a8c2bd42db810a104a118c323046203ca119c31702b608ca14ac2d1054a0c4c14a42bf846e0e5c187428b85160b6c15f461185ee18421a6c1c501e5051e08f86d1028e03fc0964297852e0ed409a82fd01ee0a6a000c34d000102f608b82be801b006c00b81328013002400680bc87cf0c5c1f345eb8daa186c06a85ea8dab034c06885f28d670b243594047808e01520aac155008a04c2369c34707611b4609780430281051e0978043028d1b3e04284dc815302a41264519854e0b24356845702960fd428c812c8d9b055c18143718232057c07c8171026a0a5c1b841758d5a05d4344c2a70d12115a356c2d30592115c15386ac85e303e417886cb85461a82343c2a7060d0a460f9868681c70b8413b805b01c60a4235ec6bd05f90efe16482a1077e1aae15086a08b5305740c6806282eb052c0ba81b2863f0a9c2d4430782f20c5c1924245863e091215cc2b9060d027e04f86aa8d9309cc27846638626198a10bc271042d044e08980f481e70b24079438584ee0e12108c31904210a3e196828e811302ac04440ff81d603fa2f8c0d101a617c2362c595059a15821b6c3d506da05c2342c2c302590f7e362816a829307b40fe414182920b0c0a043a1854a165a071c3a101c5029605283de868301b41a043a186b60fda1a1c05b0bed077e158868e838f1a141d0825e80bf01c402f407380e60152045c1bf03be071a040c0810115012601a803904c9011e0238049058d0bce0f281c6815b0bcc1a1400f801e03d2045c0ad01150efe08683af875e0efa2d4c2a50b3d078600d8017026102ce05981e104c901ae164806a8b47168c15085a8811b020404646c7899e0a8c26a46c586e60d8a361c1e3038d054e0a98115060108a603b822888c301dc112445785a6)) (q (ReplayFast.packedGroup 6 0x714054808b0c060264059406384e6166402f806281e709d413985b281e3038c2ac82730a89038e199854504e20ef429640ad8346038a051c1a103461102028c0510af901ce042861680a301cc02883c10aad01ce02885570b5a145c031812100160ccc0d285db070e11e41e883f5071e085c2c781f3058e0bbc2ea80f909b60614042866502aa03fc300406380a2155c005827304e2176c056858e80a3014403985db04e6002a028c0730bb6018c03985db00a20fc41fb866b069215f403985db001602dc07281310b1e07cc28b80fb014501ce039847905ea01cc0d4847880e70ef42c7800b00e6145a051c28f08f1018e0ca851680a3073c28b400b8016151c0ba805080a7002c2a3814900a3051c1cb838b0016151c20f841d0ae213240ae818d00a206041bc8377076e0d9c2cd808502d605bc08285bf059a071407883d3047608f40ee822b045a08bc051825f038e0e74029834503de0802028c00b0a8e046423980510b92053c175839501e619ec35340518ae2018c2e682d30016151c02881530a1101462cd800b0a8e045c08c8473029a18440978589043a0142031c0630b92062c19e847305ae002c2a3832d0992166c1a783bd0b7e15c41bc83250b11018e00585470316018c0c5800b0a8e0de419e8473023204d20c5c00b0a8e0634264413587860b9c09a814b06020a7c0c541358016151c17685c505ba04d4284418b85da142435085c4813b0c7404e406380c61422028c147071601440c581c50b7d062e10182b703fd051e264837b0016151c2d4800b02ea151a09ac191028e03e434c81348017002c2df4185811a062a005c6770b360ccc2e68509063613240ad832b0ae20a24090815501de16dc1d882b107320d1c1c2822b0b12099c2da829101f6002c2e484730d5617120bac1930a1105b608d85cd04a216ea056c1a701590566299800109f505460cd81a109c504a61fa8128815302a41234149832a1422005c2ef0015051618f85a28217042c2a1414181ca098a085c0e5021504de1e38221044d042e29b810b04ae154a085c10b0aaa050414181370749042e1de83ed0a46088c08585508283150c1388273028104de1588136828314ac1de8554826f13c4273412b82ae04ba068c5f901a2187a093c3110661042e1de833b067a14ac160844f00b6087413485130bed03ce175811f029e042c0974059859a016204ec15f024e051a049c2e509f20c0417f829902b20744112407381ca02dc138828f06b219e202bc09307da015c130807304ae0274049822b02da125c25f82210cb60ef4111409d80ae0274039826104ae177a04ec057062e057c19683d5068e0e6c1ee839100e6098412b83d9064e08dc0bc80f3053e0c5c0af832d09760274151828d097a18ec33d869481430a9415184ce813b12fc0a284ba812702741158092813b046c02b809d0236000418b815f065a0d1c1b1812b0141046e12b805e81e709b4122409d84c2177a049c07304ae015c000816d0981015e02b83ed00ae0cf418b833f077a0cec176818f05820b3c134851300e6088c12b816d0126027402e842f07960b2c0a8409d893a10cc25582210685024e21a84ad09aa127c08c813680b307140a440578282015a01ac0350449015e0ba8073035a0c5c11082cb02a2095c079800102be109421385cf032602dc0728083050e16341d583a9074e0e9416a827103da0e241c783b5074619ac1ab85e903fa0bec04e818501c2016402b81c303820aac08d8093076506b6000807304ae05b4251417580e6000412b816d09b9052610d814882c30b2415386610d7605820a8c2d1054a0542031c15f0326018a0b6c31702f204ac1b2832682c30b5410f82fa826f03e410d827100b60a0409b835f0749017618b82a5052a01741ec41518d820f620a3c15f0d35028626980a109450516144867f0cc104c6137867080230ba4008406b8442124a000c00102c201ac0f98195065e0c5c0bf8145026203ec0d5864302ea06342584131832a04c42594145862e16642ca84af02f21a22000c16100be095c0a38195062e057c0a2800108ae05441f983a3064e0c8c0bc82a50976020c266400184ae0c5c0008179064e0f6c13981de8003065418b815f065a127c267840b081e09cc05b80010d1d051612b8195062e0514137829307e60fdc1d18349064e0a040bc821f0436127a0b0c32f028305fc088814107ce06aa035c223032a058422b83f3074601ac34385950b0a063410f864a80d712bc25284b1043e01aa0b0c2230b32159c259858704360634325414780be095c18b815f065a08fc135822b04c208e43474145832a057c11984ad02a212a20a0c157058a0b040fc812f0d1a1b32096c15702661a1409686a30d9904c62d4837d07f209cc347412b82be094a05fc60b0bfa02fc06485fb0d4a178208ec2c10601042e021814481d300dc01a817c802b04ac163400185120fd41f983f1076e0f5c33583d30b6e08bc1168185055203a400a811d0001028614481c5057d017e039805f031e0284285833309ca1414276810b0a0e0d341d883730b521202085c07301420be430d40a180e6017c0c783110a0a13b4050850702ae07ac085843b0d5e0ec2050c07300be063c0b0845680e7028418b805f031e01cc0d381a5084211d42e084cb02f2056c04282f10b8e02f42e58573069a) (ReplayFast.packedGroup 6 0x142b2802d0ad60044173851d09d6064c0bc833d015a1162016c4eb0ad2159c24a80050aca00040d0815b02f214740188563018a1162015c33d0ad5001600285668047008c020402580a600f2011c02d0056008c01280e701a102b60af80f3015a0dfa035c337092202dc26884b5001612840728009038a007408884df05da0fb41de84d7044603ec157806b0cad04460cd82730c4e18b4329803b008a06c400c40ad853e04b203fc07f0d51000e34682290006118202fc14900a1013e005805f007b00f4027859c807b00f429980ad05221664056811108c600f42998121022e13ec0aa80eb0b2d045e01e85330242002c0aa83a0815b1584088846305c2160c13b805b03da02b42cc821d04160e3c09440ad8ac2160c0f6811108c6016c13b82e1065600f429986c5025e0fd41c7820d0416073410c80050b2e0c641458117030a013410385f30186031c056412f8222118c1e883110015044601e81890a65013e01e83330a6500f6257803d02fe04f201ec03d07da166201ec03d032613ea01ec4fb00160cf4231815d02f20bb42cb82a506fd00c601e82e3009e0d2a002c2e502ae0c0c01880050031011e0ab869f0d0a011a025c1b5009606e2066c13702620442004c009025d0186030813f0199006e0d282f7003504be0fb8268809b010c02683cf025d050627f81470a7104de1978140824709ac30940fd84ae04da006c15b001902f618b80fc801b067c05e400580ee011a001c00700060014091800c82c701240584035806a0f820acc303060a0b94159415583e619ca064c1d30495023e0e4808f049100be01780c90bc6032c2fe4153809204aa08ec143049a04720a7c31106360c6428a414988a2119c02b843e80d701ac33a40bf82421ae410482c680d701ac1c640598d8e014202ac055017e0164017412d82960c02089c64d0c3a090432740ed85d21a5c09680ed03e10166065805881db03b408941338a760954298412b829204cc0954149826618c2095c63304f218ba093c1210255049628f8573000213b2007c1cb003a00fc00741118222049a01ec125034a1a4201ac03d0069051e00080570b5d050e160830281bb0ba418140d580e20892013c3110d9205e4013409d82f20272068c0dd01aa034204bc09b012d05060d1819b024d04f600580ff0151035606a80d30bd9037630c863301ba17ba017c02f0c55032606480c70bc104d62f5862a8183030406185e481430be405082a7099903e607c800a80d70be433a821f00d504ce09981348223064c221409780fa025a07ec307098e0c1c1ec84b281f30144110821f0ab902f60bc80f90221026605e809881d70d840fa401581d603f40f286b5002904ee0f4817900a104d613f865c826709f413d865a826306740cb81a309d1049e22a81a10871044618d81708107020c085410d89c2056c24340ef8912056c27140cd827a013c16340bd87ee0d2409840b984e6050202cc0c70bc5004600883330b4a043409083c10cee043c0c485010b62063c0aa846902b605e418b80c501de16ac17286b30b5d004619980110aee004419985d300220ccc2888333031211dc02f811b021a02140ad8179033a0c5c072832707ba0f6c1f2839306aa0dac1a4823d02e60a1c14181fb01ae0332008c33300b215cc086812109ea16040ad8179062e046c008857f022202f40c781a50af602e41bf845e80230b2415381610022157c07781550cc901660868085066602a40e2818900ea03bc2db83b907160e5c02c823d023605b423d851b0b22020c14885d9077e0142086c133026a049c19984dd09a6137c0c484370242043424282bd09b104ce19984cb026a049c1998132826b0ccc25b413389a60c2426f41278666128a08cc03d0305043608682e502ae1b343538301025e079c33d8461041e0a72086c2e5058d00463588328801b00340084075801a01d2020c00d008103fe02f8158813b064404e406f83ae01ba062c31d05e100ce188868880630ab434e402f8c1603142f2401b824a050a00cc133025e03b407a400d8032003420883330066100a00cc02f003600c400c81470c72059c0be8640803300bc00c80310276182a019c40500ae1002006c00d0856108401780190066106c132825705b6185200bc2e70601003607f841103c2048420c818d023203fc0f0812108320664211801700a20b241618117001a052c20882e1026a0d3c18c8379052e10a207fc127021a03fc0a5800c821b0c4400b8119082e043420640ff8622046407f8415081204360c6813481ff00c400b8033056a0c4408c82e100320b2415386ad05fa1af40cc83cd08060d7407f810c828f00bc018813b828e05f409d41478032006c0b181650bfd04ee00c801b0c6e05a4302413582ba096200bc01700361a7a08cc11907f604d408c83fb00320ffc042860a826b04640c681e102420ff207fc16301fd049e09081e0823f0b4c17e409984de026208cc11f03c103fe0b38608815702ac073406f837a0082025c06f009502c605880e6809704ec02540fb85460a8402840f3863a0b740c8837081e313d42b5858100ae149a071c375004102e61878580815302a400540b38d9e16ba054c05f0b39014e02f805281330b7c093406381c603c403180f300c616e413685ca80c7018c02881e909ba16bc2e8808502f219dc2bf80b9011a))) (q (q (ReplayFast.packedGroup 5 0x4c0c6806a807b04741344039804a144428280390a0609cc241808f00e613f2012c02507da143201cc0250a1a00e41f685108073143c282823f0079009628280390a220cf421e80390a220ef427b821f04e2016c01240398a0a09cc28784ef01fa13f201bc0af007605f2016c677008a02fa014c02d00b1009619f865d00c217e2010c039006e01ec03c8158802b06cc00a81b4803f00940544015805206c41e08079015600540d8814d019a0084022801e805700ac26e402f8966015c247402983620cfa011c193033a0102010c6250186183200fc5e701961832009c013002a014c315401580da010c00985e500d218fc025861d0c9e06c403f401380da0134033864d0c9e09e4325801303aa076404a80d48027019c326804d0c9e09e4325807104f618ac02581130c3a0194305809b0026007c010823503c61b0c00a80d5011606ec014820501c61922010c0670c9a013432782790c9609ec315804b0226008c10282130c9200bc010806f03761b0c323402f80ce012c089864d0c3a0194305807d0136004c00f838306ea0d441ce808704ba00bc320817b0051008e025861d0682020a00ac1e3020200540578022809b019c025811300961874026802f0bea04d406d8088805f00bc02580a10c39013602680670c9a012c30e80650c16026c009801f012e04e408d81c6812f1904033864d00961874032860b01360054323823504b60e741cf835306a2025c0bb809e809b019c32681db03ba013432382f30ca1028632781af00fd02260d7864280db012c1894067809601b4033402f80ca010c017406d809602c4036831280ff037c32140658096187403f80650c45020e06b862280ff022402580678c3a18ac069864e80a7019c02985e4809701fc315864f07d6033c31180a7009501fe03f864f014217d406c80828143182c02180c10105025610986488107029431140158c82041400a863880cb035c327405380ca010c2fa40158c82040c08381090c7a18fc00a8650809b07640ed8649037e191a00dc00b00361adc2ba401b8592002c169814f0d6e0bec08f84f30af203e40a580eb0672117407b801a8083112c019844904da114c21683150872025410a8446807b09840914033889600cc22a83ed08a2111c22982570066115421c83bd062e11140b0844c8067112c01e844500660b64041403381ca114c1398032807b112c072845304de0b7c019c263088d00c630b864f0cb2031c0b18632805b0284035402b89a60c242514005800a0be4016856b005611641de855b00b600f4111821f009a17da015c02b005b13ac2b48005092a05e40d080330ac500162b48567092a) (ReplayFast.packedGroup 4 0x1a9401e40038d1a000c03b8047000e00fc07a400f8012055c00b8011003200ec0db81b9022a0fa40d54009802e003c008800b0026156405984dd0ba216bc004818d038a046c05b801d0c42191404086068027003c00b80110016004c00d853d031a12da00dc309005606342a74017802e008c176800f009e0fb4157801b03d1008e00b800f0022002c176833d004a010408582bd091203bc0bc8023018900960af800b00ae003c19e82ed009e004419f83ed031e0abc00d802f0276169c062805e8037002c15382210cbe039408c83e10c69005e01c8017067a0bb4008800b0a6a12c42cf802908c9005e19e82ed009e0044005802500ae042c020848d00ba008c0bc815b0a960dfc0ab829f002d003e008800f003500a60c6809c80371484014849a801f00440078527090e002c08684e105da0cf4011817902160314020400f801e0fb4176833d003600a60c68012803700a423e842f093a02dc2c5400f802203c2005c00b008601ac007853b0a4a00242a6808501ca00740e2801b0cca0234307401b8a4a002c297821b04e2195401a862c801f002c00886770176003c139801b02ae049c016868d02a61a9200dc22301f21972007c075001e19dc04681890022028c087800b01da0bbc028814f0cfa0fd41e183b50036051413980308087)) (q (ReplayFast.packedGroup 3 0x46c1398667000609cc005831107520e941d182b107b213c419a829f03d20fa409b40078016000c188817f009e19dc05a8011000e003c1108273050a19bc341400f8006002c0bf804f0cee02d4008800705a602e4002400783d2003c24f80070009004633b808d0176055c133801101d200dc02a4011802a06e40c3802100761a2c174822502b1003e0f48063065e039436481a101320fcc1fb83a306920d6c05e828301c20c8412782570b2602442c385a10192198c2eb4009809e000c005827304420f1c1fb83490509001e08d80268007000c00b801e800700240ab800f000603740a180070256011413440078092) (q (ReplayFast.packedGroup 2 0xc197800b024a09cc0728009066a0fdc1a4800502360a0a004c1a103361382000c00700060cbc00580ff0012003c0a0801107e60dbc1d18013000212241838027053e04cc1f4809300660034085401380060544005801107e219ac27185a908fd004613984f1066a066c271400f8012002c001800701fe) (ReplayFast.packedGroup 0 0x1000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11113 : (runProg 5 (evenMask 217) (s11113,get4 s11113 0) p11113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h86 h91 h96 h106 h109 h111 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u126 (R u96 (R u86 Z1541 86) 96) 126)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u117 (R u86 Z2788 86) 117) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u122 := (R (R u126 (R (R (R Z3206 u94 94) u118 118) u125 125) 126) u128 128)
  have u110 := (R (R u126 (R (R (R Z3208 u94 94) u118 118) u125 125) 126) u128 128)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have good : Claims4 f s11113 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z1949 u46 46),(R (R Z4254 u90 90) u91 91),(R Z7104 u111 111)⟩,⟨(R u65 Z418 65),(R (R Z2475 u46 46) u64 64),(R (R (R Z5320 u90 90) u91 91) u112 112),(R u65 Z418 65)⟩,⟨Z970,(R (R Z2907 u118 118) u128 128),(R (R Z5472 u91 91) u106 106),Z970⟩,⟨Z1469,Z3642,(R (R Z5706 u102 102) u124 124),Z1469⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z2044,(R Z4670 u112 112),(R Z7354 u94 94)⟩,⟨(R u4 Z563 4),Z2667,(R (R (R Z5360 u90 90) u102 102) u124 124),(R u4 Z563 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z3072,(R (R Z5526 u102 102) u114 114),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u15 Z1572 15),Z3729,(R (R Z5775 u106 106) u114 114),(R u15 Z1572 15)⟩⟩,⟨⟨(R u68 Z174 68),Z2196,(R (R Z5219 u91 91) u124 124),(R (R (R Z7696 u64 64) u94 94) u128 128)⟩,⟨(R u14 Z657 14),(R u117 Z2744 117),(R Z5389 u90 90),(R u14 Z657 14)⟩,⟨Z1176,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z5566 u112 112) u114 114),Z1176⟩,⟨Z1717,Z3787,(R (R Z5842 u112 112) u114 114),Z1717⟩⟩,⟨⟨(R Z332 u79 79),(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5261 u112 112),(R (R (R Z7847 u64 64) u111 111) u128 128)⟩,⟨(R u15 Z728 15),(R u53 Z2821 53),(R (R Z5419 u91 91) u102 102),(R u15 Z728 15)⟩,⟨Z1290,Z3540,(R (R (R Z5665 u102 102) u106 106) u112 112),Z1290⟩,⟨(R u68 Z1853 68),Z3861,(R (R Z6747 u64 64) u128 128),(R u68 Z1853 68)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1998,(R (R Z4290 u90 90) u114 114),(R Z7135 u94 94)⟩,⟨(R (R Z487 u78 78) u90 90),(R u57 (R u53 Z2512 53) 57),(R (R Z5330 u90 90) u106 106),(R (R Z487 u78 78) u90 90)⟩,⟨(R u4 Z990 4),(R u57 Z2921 57),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u4 Z990 4)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3675,(R (R Z5735 u112 112) u124 124),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u4 Z158 4),(R (R Z2082 u102 102) u112 112),(R Z4698 u124 124),(R (R Z7443 u64 64) u128 128)⟩,⟨(R u68 Z581 68),Z2681,(R (R Z5367 u90 90) u114 114),(R u68 Z581 68)⟩,⟨(R u117 Z1069 117),(R Z3076 u58 58),(R Z5535 u112 112),(R u117 Z1069 117)⟩,⟨(R u96 Z1588 96),Z3760,(R (R Z5780 u106 106) u124 124),(R u96 Z1588 96)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z2238 u105 105) u111 111) u123 123),Z5226,(R (R (R Z7753 u64 64) u94 94) u128 128)⟩,⟨(R u14 Z666 14),(R u53 Z2754 53),(R (R (R Z5400 u90 90) u112 112) u124 124),(R u14 Z666 14)⟩,⟨Z1180,Z3337,(R Z5571 u112 112),Z1180⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),Z3823,(R (R Z5847 u112 112) u124 124),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R Z5276 u106 106),(R u4 Z346 4)⟩,⟨(R u1 Z817 1),(R u117 Z2835 117),(R Z5430 u91 91),(R u1 Z817 1)⟩,⟨Z1305,Z3570,(R (R (R Z5669 u102 102) u106 106) u124 124),Z1305⟩,⟨(R u68 Z1864 68),Z3868,(R Z6898 u111 111),(R u68 Z1864 68)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2007,(R (R Z4302 u90 90) u124 124),(R Z7155 u111 111)⟩,⟨Z493,(R Z2582 u58 58),(R (R Z5337 u90 90) u124 124),Z493⟩,⟨(R u68 Z1010 68),(R u57 Z3000 57),(R (R Z5498 u91 91) u114 114),(R u68 Z1010 68)⟩,⟨Z1564,Z3707,(R Z5751 u124 124),Z1564⟩⟩,⟨⟨(R u68 Z166 68),Z2138,(R (R Z5201 u90 90) u112 112),(R (R Z7482 u64 64) u128 128)⟩,⟨(R u68 Z590 68),(R (R Z2714 u114 114) u124 124),(R (R (R Z5376 u90 90) u106 106) u114 114),(R u68 Z590 68)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z3232 u64 64),(R Z5542 u106 106),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R u96 Z1640 96),Z3775,(R (R Z5787 u106 106) u124 124),(R u96 Z1640 96)⟩⟩,⟨⟨Z228,Z2243,Z5231,(R (R (R Z7768 u64 64) u94 94) u128 128)⟩,⟨(R u15 Z710 15),(R u53 Z2807 53),(R (R (R Z5405 u90 90) u114 114) u124 124),(R u15 Z710 15)⟩,⟨(R u96 Z1217 96),Z3413,Z5577,(R u96 Z1217 96)⟩,⟨Z1799,Z3830,(R Z5859 u114 114),Z1799⟩⟩,⟨⟨(R u68 Z367 68),(R u15 Z2410 15),(R Z5294 u112 112),(R u68 Z367 68)⟩,⟨Z873,(R u117 Z2845 117),(R (R Z5450 u91 91) u102 102),Z873⟩,⟨Z1363,Z3577,(R (R (R Z5690 u102 102) u112 112) u124 124),Z1363⟩,⟨(R u117 Z1909 117),Z3882,(R Z6989 u111 111),(R u117 Z1909 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z2030,(R Z4410 u124 124),(R (R Z7201 u64 64) u128 128)⟩,⟨(R (R Z540 u79 79) u91 91),(R (R Z2660 u113 113) u123 123),(R (R (R Z5356 u90 90) u102 102) u112 112),(R (R Z540 u79 79) u91 91)⟩,⟨(R u53 Z1038 53),(R u57 Z3010 57),(R Z5505 u91 91),(R u53 Z1038 53)⟩,⟨Z1568,Z3716,(R (R Z5770 u106 106) u112 112),Z1568⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z2159 u46 46) u58 58),(R Z5208 u91 91),(R (R (R Z7530 u64 64) u94 94) u128 128)⟩,⟨(R u109 Z644 109),(R u53 Z2726 53),(R (R Z5383 u90 90) u112 112),(R u109 Z644 109)⟩,⟨Z1162,Z3237,(R Z5547 u106 106),Z1162⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z3782,Z5813,(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩⟩,⟨⟨(R u15 Z296 15),Z2258,(R (R Z5248 u102 102) u106 106),(R (R (R Z7816 u64 64) u111 111) u128 128)⟩,⟨(R u15 Z720 15),(R u53 Z2817 53),(R Z5411 u90 90),(R u15 Z720 15)⟩,⟨(R u96 Z1228 96),Z3462,Z5583,(R u96 Z1228 96)⟩,⟨(R u4 Z1827 4),Z3840,(R Z5867 u124 124),(R u4 Z1827 4)⟩⟩,⟨⟨(R u68 Z377 68),Z2459,(R Z5307 u124 124),(R u68 Z377 68)⟩,⟨Z935,Z2859,(R Z5460 u91 91),Z935⟩,⟨Z1398,Z3594,(R (R Z5699 u102 102) u124 124),Z1398⟩,⟨(R u117 (R u109 Z1917 109) 117),Z3886,(R (R (R Z7035 u64 64) u111 111) u128 128),(R u117 (R u109 Z1917 109) 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1950 u46 46),(R Z4258 u90 90),Z7120⟩,⟨(R u65 Z424 65),(R (R Z2477 u46 46) u64 64),(R (R (R Z5321 u90 90) u91 91) u114 114),(R u65 Z424 65)⟩,⟨(R u4 Z978 4),(R (R Z2909 u118 118) u128 128),(R (R Z5475 u91 91) u114 114),(R u4 Z978 4)⟩,⟨Z1470,Z3644,(R (R Z5710 u106 106) u112 112),Z1470⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z2077 u102 102) u112 112),(R (R Z4682 u114 114) u124 124),(R (R (R Z7361 u64 64) u94 94) u128 128)⟩,⟨(R u4 Z566 4),Z2668,(R (R Z5362 u90 90) u102 102),(R u4 Z566 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z3073 u58 58) u64 64),(R Z5527 u102 102),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u15 Z1573 15),Z3756,(R (R (R Z5776 u106 106) u114 114) u124 124),(R u15 Z1573 15)⟩⟩,⟨⟨(R u65 Z202 65),Z2210,(R Z5221 u91 91),(R (R (R Z7740 u64 64) u94 94) u128 128)⟩,⟨(R u14 Z658 14),(R u117 Z2745 117),(R (R (R Z5397 u90 90) u112 112) u114 114),(R u14 Z658 14)⟩,⟨Z1177,(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z5567 u112 112),Z1177⟩,⟨Z1723,Z3789,(R Z5843 u112 112),Z1723⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z5270 u106 106) u112 112),(R (R (R Z7852 u64 64) u111 111) u128 128)⟩,⟨(R u15 Z729 15),(R u53 Z2822 53),(R (R Z5421 u91 91) u106 106),(R u15 Z729 15)⟩,⟨Z1299,Z3563,(R (R (R Z5666 u102 102) u106 106) u114 114),Z1299⟩,⟨(R u68 Z1857 68),Z3862,(R (R Z6792 u64 64) u128 128),(R u68 Z1857 68)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2001,(R Z4297 u90 90),(R (R (R Z7136 u64 64) u94 94) u128 128)⟩,⟨(R (R Z490 u90 90) u106 106),(R u57 (R u53 Z2518 53) 57),(R (R Z5333 u90 90) u112 112),(R (R Z490 u90 90) u106 106)⟩,⟨(R u68 Z999 68),(R u57 Z2927 57),(R (R Z5493 u91 91) u112 112),(R u68 Z999 68)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3677,(R Z5737 u112 112),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u68 Z160 68),(R u57 Z2086 57),(R Z4726 u124 124),(R (R (R Z7452 u64 64) u94 94) u128 128)⟩,⟨(R u68 Z583 68),Z2684,(R Z5368 u90 90),(R u68 Z583 68)⟩,⟨(R u86 Z1103 86),(R u57 (R u53 Z3116 53) 57),Z5537,(R u86 Z1103 86)⟩,⟨(R (R Z1605 u79 79) u91 91),Z3761,(R Z5782 u106 106),(R (R Z1605 u79 79) u91 91)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z2239 u105 105) u123 123),(R Z5228 u112 112),(R (R (R Z7758 u64 64) u94 94) u128 128)⟩,⟨(R u14 Z669 14),(R u53 Z2756 53),(R (R Z5402 u90 90) u112 112),(R u14 Z669 14)⟩,⟨Z1182,Z3341,(R Z5573 u114 114),Z1182⟩,⟨(R (R (R Z1764 u102 102) u106 106) u114 114),Z3826,(R Z5849 u112 112),(R (R (R Z1764 u102 102) u106 106) u114 114)⟩⟩,⟨⟨(R u68 Z361 68),Z2407,(R Z5278 u112 112),(R u68 Z361 68)⟩,⟨(R u65 Z840 65),(R u117 Z2836 117),(R (R (R Z5444 u91 91) u102 102) u106 106),(R u65 Z840 65)⟩,⟨(R Z1311 u58 58),Z3572,(R (R Z5671 u102 102) u106 106),(R Z1311 u58 58)⟩,⟨Z1871,Z3875,(R Z6907 u94 94),Z1871⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z2010,(R Z4310 u90 90),(R Z7160 u111 111)⟩,⟨(R u15 Z505 15),(R Z2585 u58 58),(R (R Z5352 u90 90) u102 102),(R u15 Z505 15)⟩,⟨(R u68 Z1012 68),(R u57 Z3001 57),(R Z5499 u91 91),(R u68 Z1012 68)⟩,⟨(R u15 Z1565 15),Z3708,(R Z5757 u106 106),(R u15 Z1565 15)⟩⟩,⟨⟨(R u68 Z167 68),Z2140,(R Z5203 u90 90),(R (R (R Z7487 u64 64) u111 111) u128 128)⟩,⟨(R u68 Z592 68),(R (R Z2716 u114 114) u124 124),(R (R Z5378 u90 90) u106 106),(R u68 Z592 68)⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),(R Z3233 u64 64),(R (R Z5544 u106 106) u112 112),(R (R (R u86 Z1128 86) u94 94) u118 118)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z3776,(R Z5798 u112 112),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩⟩,⟨⟨(R u14 Z243 14),Z2245,(R Z5232 u124 124),(R Z7773 u111 111)⟩,⟨(R u15 Z712 15),(R u53 Z2808 53),(R (R Z5407 u90 90) u114 114),(R u15 Z712 15)⟩,⟨(R u86 Z1221 86),Z3422,(R Z5578 u124 124),(R u86 Z1221 86)⟩,⟨Z1808,Z3833,(R (R Z5861 u114 114) u124 124),Z1808⟩⟩,⟨⟨(R u68 Z371 68),(R u15 Z2411 15),(R (R Z5295 u112 112) u124 124),(R u68 Z371 68)⟩,⟨(R Z885 u22 22),(R u117 Z2846 117),(R (R (R Z5451 u91 91) u102 102) u124 124),(R Z885 u22 22)⟩,⟨Z1364,Z3589,(R (R Z5692 u102 102) u112 112),Z1364⟩,⟨(R u117 (R u109 Z1911 109) 117),Z3883,(R (R Z6998 u94 94) u111 111),(R u117 (R u109 Z1911 109) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z2032,(R Z4586 u106 106),(R (R Z7254 u94 94) u111 111)⟩,⟨(R u4 Z548 4),(R (R Z2661 u113 113) u123 123),(R (R (R Z5357 u90 90) u102 102) u114 114),(R u4 Z548 4)⟩,⟨(R u53 Z1041 53),(R u57 Z3012 57),(R (R Z5507 u91 91) u124 124),(R u53 Z1041 53)⟩,⟨(R u15 Z1569 15),Z3718,(R (R (R Z5771 u106 106) u112 112) u124 124),(R u15 Z1569 15)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z2161 u46 46) u58 58),(R (R Z5215 u91 91) u112 112),(R (R Z7560 u64 64) u128 128)⟩,⟨(R u109 Z645 109),(R u53 Z2729 53),(R (R Z5384 u90 90) u114 114),(R u109 Z645 109)⟩,⟨Z1163,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R Z5548 u106 106) u124 124),Z1163⟩,⟨Z1659,Z3783,(R Z5815 u124 124),Z1659⟩⟩,⟨⟨(R u15 Z301 15),Z2264,(R (R Z5251 u102 102) u112 112),(R (R Z7836 u64 64) u128 128)⟩,⟨(R u15 Z722 15),(R u53 Z2818 53),(R (R Z5412 u90 90) u124 124),(R u15 Z722 15)⟩,⟨(R u57 Z1239 57),Z3465,(R (R Z5653 u102 102) u106 106),(R u57 Z1239 57)⟩,⟨(R u4 Z1833 4),Z3858,(R Z5870 u124 124),(R u4 Z1833 4)⟩⟩,⟨⟨(R u68 Z378 68),Z2461,(R Z5311 u124 124),(R u68 Z378 68)⟩,⟨(R Z964 u91 91),(R Z2880 u64 64),(R (R (R Z5466 u91 91) u106 106) u112 112),(R Z964 u91 91)⟩,⟨Z1409,Z3595,(R Z5701 u102 102),Z1409⟩,⟨Z1937,(R Z4190 u90 90),(R (R Z7067 u64 64) u128 128),Z1937⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1977,(R (R Z4274 u90 90) u106 106),(R (R Z7127 u64 64) u128 128)⟩,⟨(R u14 Z459 14),(R (R Z2478 u46 46) u64 64),(R (R Z5326 u90 90) u91 91),(R u14 Z459 14)⟩,⟨(R u4 Z984 4),(R (R Z2911 u118 118) u128 128),(R (R (R Z5488 u91 91) u112 112) u114 114),(R u4 Z984 4)⟩,⟨Z1473,Z3671,(R (R Z5711 u106 106) u114 114),Z1473⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z2078 u102 102) u112 112),(R Z4689 u114 114),(R (R Z7369 u64 64) u128 128)⟩,⟨(R u68 Z577 68),Z2671,(R (R Z5363 u90 90) u106 106),(R u68 Z577 68)⟩,⟨(R u117 Z1064 117),(R (R Z3074 u58 58) u64 64),(R (R Z5529 u102 102) u124 124),(R u117 Z1064 117)⟩,⟨(R u96 Z1581 96),Z3758,(R (R Z5778 u106 106) u114 114),(R u96 Z1581 96)⟩⟩,⟨⟨(R u65 Z206 65),Z2212,Z5224,(R Z7743 u94 94)⟩,⟨(R u14 Z663 14),(R u117 Z2751 117),(R (R Z5398 u90 90) u112 112),(R u14 Z663 14)⟩,⟨Z1178,Z3317,(R Z5568 u112 112),Z1178⟩,⟨Z1729,Z3801,(R (R Z5844 u112 112) u124 124),Z1729⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R Z5271 u106 106) u114 114),(R u4 Z339 4)⟩,⟨(R u15 (R u14 Z762 14) 15),(R u117 Z2833 117),(R (R Z5424 u91 91) u112 112),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1300,Z3564,(R (R Z5667 u102 102) u106 106),Z1300⟩,⟨(R u68 Z1860 68),Z3863,(R (R (R Z6847 u64 64) u94 94) u128 128),(R u68 Z1860 68)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2003,(R Z4298 u90 90),(R (R Z7144 u64 64) u128 128)⟩,⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z2576,(R (R Z5334 u90 90) u114 114),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u68 Z1002 68),(R u57 Z2928 57),(R (R Z5495 u91 91) u114 114),(R u68 Z1002 68)⟩,⟨(R u14 Z1506 14),Z3680,(R Z5742 u114 114),(R u14 Z1506 14)⟩⟩,⟨⟨(R u68 Z161 68),(R u57 Z2091 57),(R Z5194 u90 90),(R Z7465 u111 111)⟩,⟨(R u68 Z587 68),Z2699,(R Z5369 u90 90),(R u68 Z587 68)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),(R u57 (R u53 Z3123 53) 57),Z5538,(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,⟨(R u96 Z1637 96),Z3762,(R (R Z5783 u106 106) u124 124),(R u96 Z1637 96)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z2241 u105 105) u111 111) u123 123),(R Z5229 u114 114),(R (R (R Z7762 u64 64) u94 94) u128 128)⟩,⟨(R (R u14 Z674 14) u46 46),(R u53 Z2759 53),(R (R Z5403 u90 90) u114 114),(R (R u14 Z674 14) u46 46)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z3351,(R (R Z5574 u114 114) u124 124),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z1765,Z3828,(R (R Z5851 u112 112) u124 124),Z1765⟩⟩,⟨⟨(R u68 Z365 68),(R u15 Z2408 15),(R (R Z5292 u112 112) u114 114),(R u68 Z365 68)⟩,⟨(R u65 Z843 65),(R u117 Z2843 117),(R (R (R Z5447 u91 91) u102 102) u112 112),(R u65 Z843 65)⟩,⟨(R Z1312 u58 58),Z3574,(R (R Z5688 u102 102) u112 112),(R Z1312 u58 58)⟩,⟨(R u53 Z1874 53),Z3880,(R (R Z6916 u64 64) u128 128),(R u53 Z1874 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z2024 u111 111),(R Z4398 u114 114),(R (R Z7166 u64 64) u128 128)⟩,⟨(R u15 Z512 15),Z2635,(R (R (R Z5353 u90 90) u102 102) u106 106),(R u15 Z512 15)⟩,⟨(R u68 Z1016 68),(R u57 Z3002 57),(R (R Z5500 u91 91) u124 124),(R u68 Z1016 68)⟩,⟨Z1566,Z3712,(R (R (R Z5768 u106 106) u112 112) u114 114),Z1566⟩⟩,⟨⟨(R u68 Z168 68),Z2151,(R Z5204 u90 90),(R (R Z7488 u64 64) u128 128)⟩,⟨Z599,(R (R Z2718 u114 114) u124 124),(R (R (R Z5379 u90 90) u106 106) u124 124),Z599⟩,⟨Z1151,(R Z3234 u64 64),(R (R Z5545 u106 106) u114 114),Z1151⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z3778,(R (R Z5799 u112 112) u124 124),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z2248,Z5234,(R Z7805 u111 111)⟩,⟨(R u15 Z714 15),(R u53 Z2809 53),(R Z5408 u90 90),(R u15 Z714 15)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z3452,Z5580,(R u96 (R u86 Z1222 86) 96)⟩,⟨Z1818,Z3835,(R Z5863 u124 124),Z1818⟩⟩,⟨⟨(R u68 Z372 68),(R u15 Z2420 15),(R Z5297 u112 112),(R u68 Z372 68)⟩,⟨(R (R Z914 u90 90) u114 114),(R u117 Z2847 117),(R (R Z5453 u91 91) u102 102),(R (R Z914 u90 90) u114 114)⟩,⟨Z1394,Z3591,(R (R (R Z5695 u102 102) u114 114) u124 124),Z1394⟩,⟨(R u117 Z1913 117),Z3884,(R (R (R Z7000 u64 64) u94 94) u128 128),(R u117 Z1913 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z2033,(R (R Z4661 u112 112) u124 124),(R (R (R Z7256 u64 64) u94 94) u128 128)⟩,⟨(R u4 Z554 4),(R (R Z2665 u113 113) u123 123),(R (R Z5358 u90 90) u102 102),(R u4 Z554 4)⟩,⟨(R u53 Z1043 53),(R u57 Z3014 57),(R (R Z5522 u102 102) u106 106),(R u53 Z1043 53)⟩,⟨(R u15 Z1570 15),Z3725,(R (R Z5773 u106 106) u112 112),(R u15 Z1570 15)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z2162 u46 46) u58 58),(R (R Z5216 u91 91) u114 114),(R (R (R Z7596 u64 64) u94 94) u128 128)⟩,⟨(R (R Z646 u78 78) u79 79),(R u53 Z2732 53),(R Z5385 u90 90),(R (R Z646 u78 78) u79 79)⟩,⟨Z1169,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z5550 u106 106),Z1169⟩,⟨(R u1 Z1663 1),Z3784,(R (R Z5839 u112 112) u114 114),(R u1 Z1663 1)⟩⟩,⟨⟨(R Z328 u79 79),Z2266,(R (R Z5255 u102 102) u124 124),(R (R (R Z7841 u64 64) u111 111) u128 128)⟩,⟨(R u15 Z723 15),(R u53 Z2819 53),(R Z5414 u90 90),(R u15 Z723 15)⟩,⟨(R u57 Z1242 57),Z3495,(R (R Z5660 u102 102) u124 124),(R u57 Z1242 57)⟩,⟨(R u4 Z1838 4),Z3859,Z6581,(R u4 Z1838 4)⟩⟩,⟨⟨(R u1 Z389 1),Z2463,(R (R (R Z5315 u90 90) u91 91) u102 102),(R u1 Z389 1)⟩,⟨Z966,(R Z2881 u64 64),(R (R (R Z5467 u91 91) u106 106) u114 114),Z966⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z3596,(R (R Z5702 u102 102) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨(R Z1945 u46 46),Z4198,(R (R Z7081 u64 64) u128 128),(R Z1945 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z1984,(R (R Z4286 u90 90) u112 112),(R Z7129 u94 94)⟩,⟨Z464,(R (R Z2480 u46 46) u64 64),(R (R Z5328 u90 90) u102 102),Z464⟩,⟨(R u4 Z987 4),(R u57 Z2920 57),(R (R Z5490 u91 91) u112 112),(R u4 Z987 4)⟩,⟨Z1487,Z3674,(R Z5713 u106 106),Z1487⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z2080 u102 102) u112 112),(R Z4691 u114 114),(R Z7374 u111 111)⟩,⟨(R u68 Z580 68),Z2677,(R (R Z5366 u90 90) u112 112),(R u68 Z580 68)⟩,⟨(R u117 Z1065 117),(R (R Z3075 u58 58) u64 64),(R Z5531 u102 102),(R u117 Z1065 117)⟩,⟨(R u96 Z1583 96),Z3759,(R Z5779 u106 106),(R u96 Z1583 96)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z2236 u105 105) u111 111) u123 123),(R Z5225 u106 106),(R (R (R Z7747 u64 64) u94 94) u128 128)⟩,⟨(R u14 Z664 14),(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125),(R (R Z5399 u90 90) u112 112),(R u14 Z664 14)⟩,⟨Z1179,Z3325,(R (R Z5569 u112 112) u124 124),Z1179⟩,⟨(R (R Z1762 u106 106) u114 114),Z3806,(R Z5846 u112 112),(R (R Z1762 u106 106) u114 114)⟩⟩,⟨⟨(R u4 Z345 4),(R u110 (R u109 Z2330 109) 110),(R Z5273 u106 106),(R u4 Z345 4)⟩,⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R u117 Z2834 117),(R Z5426 u91 91),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1302,Z3566,(R (R Z5668 u102 102) u106 106),Z1302⟩,⟨(R u68 Z1863 68),Z3866,(R (R Z6855 u64 64) u128 128),(R u68 Z1863 68)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2004,(R Z4299 u90 90),(R (R Z7151 u64 64) u128 128)⟩,⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z2581 u58 58),(R Z5336 u90 90),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u68 Z1006 68),(R (R u57 Z2929 57) u58 58),(R (R (R Z5496 u91 91) u114 114) u124 124),(R u68 Z1006 68)⟩,⟨Z1553,Z3684,(R Z5747 u124 124),Z1553⟩⟩,⟨⟨(R u68 Z165 68),(R u57 Z2093 57),(R (R Z5196 u90 90) u102 102),(R (R Z7478 u64 64) u128 128)⟩,⟨(R u68 Z589 68),(R (R Z2713 u114 114) u124 124),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u68 Z589 68)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),Z3211,(R Z5539 u124 124),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩,⟨(R u96 Z1638 96),Z3763,(R Z5785 u106 106),(R u96 Z1638 96)⟩⟩,⟨⟨(R u65 Z214 65),Z2242,Z5230,(R (R (R (R Z7767 u64 64) u94 94) u111 111) u128 128)⟩,⟨(R u15 Z709 15),Z2806,(R (R Z5404 u90 90) u114 114),(R u15 Z709 15)⟩,⟨(R u86 Z1212 86),Z3355,(R Z5576 u114 114),(R u86 Z1212 86)⟩,⟨Z1787,Z3829,(R Z5856 u114 114),Z1787⟩⟩,⟨⟨(R u68 Z366 68),Z2409,(R Z5293 u112 112),(R u68 Z366 68)⟩,⟨Z864,(R u117 Z2844 117),(R (R (R Z5448 u91 91) u102 102) u114 114),Z864⟩,⟨(R Z1313 u58 58),Z3575,(R (R Z5689 u102 102) u112 112),(R Z1313 u58 58)⟩,⟨(R u53 Z1881 53),Z3881,(R (R Z6945 u64 64) u128 128),(R u53 Z1881 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z2029 u111 111),Z4406,(R (R (R Z7171 u64 64) u111 111) u128 128)⟩,⟨Z517,Z2646,(R (R Z5354 u90 90) u102 102),Z517⟩,⟨Z1023,(R u57 Z3003 57),(R (R Z5503 u91 91) u124 124),Z1023⟩,⟨(R u15 Z1567 15),Z3713,(R (R Z5769 u106 106) u112 112),(R u15 Z1567 15)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z2157 u46 46) u58 58),(R Z5207 u90 90),(R (R Z7521 u64 64) u128 128)⟩,⟨(R u15 (R u14 Z602 14) 15),(R u53 Z2724 53),(R (R Z5381 u90 90) u106 106),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1155,(R Z3235 u64 64),(R Z5546 u106 106),Z1155⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z3780,(R Z5811 u124 124),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩⟩,⟨⟨(R u15 Z290 15),Z2254,(R Z5247 u102 102),Z7806⟩,⟨(R u15 Z718 15),(R u53 Z2810 53),(R (R Z5409 u90 90) u124 124),(R u15 Z718 15)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z3460,(R Z5581 u124 124),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u4 Z1822 4),Z3837,Z5865,(R u4 Z1822 4)⟩⟩,⟨⟨(R u68 Z373 68),(R u15 Z2421 15),(R Z5302 u114 114),(R u68 Z373 68)⟩,⟨Z917,(R u117 Z2848 117),(R (R Z5458 u91 91) u114 114),Z917⟩,⟨Z1396,Z3593,(R (R Z5697 u102 102) u114 114),Z1396⟩,⟨(R u117 (R u109 Z1914 109) 117),Z3885,(R (R Z7026 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z2038,(R (R Z4663 u112 112) u124 124),(R (R (R Z7291 u64 64) u111 111) u128 128)⟩,⟨(R u4 Z555 4),Z2666,(R (R Z5359 u90 90) u102 102),(R u4 Z555 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u57 Z3015 57),(R (R Z5525 u102 102) u112 112),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1571,Z3726,(R (R Z5774 u106 106) u114 114),Z1571⟩⟩,⟨⟨(R u68 Z173 68),Z2189,(R Z5218 u91 91),(R (R (R Z7651 u64 64) u94 94) u128 128)⟩,⟨(R u14 Z655 14),(R u53 Z2736 53),(R Z5386 u90 90),(R u14 Z655 14)⟩,⟨Z1175,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z5552 u112 112),Z1175⟩,⟨(R u65 Z1689 65),Z3786,(R (R (R Z5840 u112 112) u114 114) u124 124),(R u65 Z1689 65)⟩⟩,⟨⟨(R Z329 u79 79),Z2267,(R Z5257 u102 102),(R (R Z7842 u64 64) u128 128)⟩,⟨(R u15 Z724 15),(R u53 Z2820 53),(R (R Z5416 u90 90) u124 124),(R u15 Z724 15)⟩,⟨(R u57 Z1248 57),Z3536,(R Z5662 u102 102),(R u57 Z1248 57)⟩,⟨(R u68 Z1848 68),Z3860,(R (R Z6685 u64 64) u128 128),(R u68 Z1848 68)⟩⟩,⟨⟨(R u65 Z415 65),Z2472,(R (R (R Z5317 u90 90) u91 91) u106 106),(R u65 Z415 65)⟩,⟨(R Z967 u91 91),(R (R Z2906 u118 118) u128 128),(R (R Z5469 u91 91) u106 106),(R Z967 u91 91)⟩,⟨Z1447,Z3620,(R Z5704 u102 102),Z1447⟩,⟨(R Z1946 u46 46),(R Z4214 u106 106),(R (R Z7094 u64 64) u128 128),(R Z1946 u46 46)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11113 ok11113)
