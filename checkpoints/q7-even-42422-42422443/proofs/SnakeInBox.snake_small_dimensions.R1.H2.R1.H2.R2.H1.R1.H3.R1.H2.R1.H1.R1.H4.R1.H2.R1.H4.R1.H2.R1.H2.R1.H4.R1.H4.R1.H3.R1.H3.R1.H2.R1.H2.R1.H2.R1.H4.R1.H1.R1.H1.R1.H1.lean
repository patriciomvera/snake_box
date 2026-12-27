import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s37403 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277113) (lf 127555697705016) (lf 286725)) (node (lf 15369281699) (lf 1080981567373705302) (lf 15369281699) (lf 15369281699)) (node (lf 140200551866551) (lf 138552827412566) (lf 140200551866551) (lf 140200551866551)) (node (lf 134705812644005) (lf 101164599672846) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7379454317793767374980) (lf 3506535) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879620749) (lf 1080959575597367342) (lf 11879620749) (lf 11879620749)) (node (lf 7047028807) (lf 1022425976594284558) (lf 7047028807) (lf 7047028807)) (node (lf 2056363) (lf 7231817313704694988822) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 1080959577006932014) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 9298185932829023305780) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298454544) (lf 1022421581366280248) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 999895884634652698) (lf 2007251) (lf 2007251))) (node (node (lf 14832378011) (lf 112159246368844) (lf 14832378011) (lf 14832378011)) (node (lf 11511025036863824265240) (lf 9298185936127558189114) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245001371) (lf 6936714439023520940044) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204511576254) (lf 127554087092256) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 1335431) (lf 3227973) (lf 127555966140476) (lf 1335431)) (node (lf 127005338427555) (lf 1080987063388209159) (lf 127005338427555) (lf 127005338427555)) (node (lf 4094107681) (lf 131956831289446) (lf 4094107681) (lf 4094107681)) (node (lf 1071984270166999206) (lf 108861181181966) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1207006482449645572) (lf 3539313) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34637904994343) (lf 9298167915131978907694) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107537483) (lf 1022420479572934678) (lf 6107537483) (lf 6107537483)) (node (lf 1941733) (lf 6789149499130388987926) (lf 1941733) (lf 1941733))) (node (node (lf 100615582834835) (lf 963869285364187188) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025196665124454420) (lf 117659958689846) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254295) (lf 15235268670) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549861) (lf 127553684439066) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832607373) (lf 1144026464464650316) (lf 14832607373) (lf 14832607373)) (node (lf 105016045559987) (lf 125358016593996) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980353243) (lf 118756651761676) (lf 16980353243) (lf 16980353243)) (node (lf 3195149) (lf 101166210285606) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3211601) (lf 13153992772) (lf 1351813)) (node (lf 3825606697) (lf 1135039056553410672) (lf 3825606697) (lf 3825606697)) (node (lf 8338874188302428700867) (lf 9298194958719975735382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257833) (lf 6789122476433113088020) (lf 15638257833) (lf 15638257833))) (node (node (lf 79174434898054) (lf 3359103) (lf 79174434898054) (lf 79174434898054)) (node (lf 131403519221903) (lf 8264979113515059462196) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 1022418281220735008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114734831) (lf 999902481436082198) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825475609) (lf 100064618463286) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424759956) (lf 8265060181606887161914) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 972895731106496662) (lf 1022438076188426328) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 134155989614776) (lf 828750297735561248) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 4228046863) (lf 139647037456462) (lf 4228046863) (lf 4228046863)) (node (lf 12685107381) (lf 9298185946023162839116) (lf 12685107381) (lf 12685107381)) (node (lf 53332555800657) (lf 675618014800035854) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227927) (lf 8560118009296671146032) (lf 3227927) (lf 3227927)))) (node (node (node (lf 79791760605869320014184452) (lf 3539291) (lf 14899937368) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 8043600166933097791534) (lf 3959775267) (lf 3959775267)) (node (lf 47834058006599) (lf 9298240000213807661152) (lf 47834058006599) (lf 47834058006599)) (node (lf 811083) (lf 8560117993903508357140) (lf 811083) (lf 811083))) (node (node (lf 11879456911) (lf 837765197128482862) (lf 11879456911) (lf 11879456911)) (node (lf 7583703057) (lf 117659824472116) (lf 7583703057) (lf 7583703057)) (node (lf 12322920481182758551622) (lf 1044959919126413348) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507124990128) (lf 10066984982) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6107127827) (lf 102263641718842) (lf 6107127827) (lf 6107127827)) (node (lf 101717107859607) (lf 125356808634426) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 78074720927756) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050138345532) (lf 999906880153747488) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2886000675) (lf 16107044869) (lf 2886000675) (lf 2886000675)) (node (lf 516151) (lf 1080983764853276750) (lf 516151) (lf 516151)) (node (lf 123709958095008) (lf 7231844330904412749838) (lf 123709958095008) (lf 123709958095008)) (node (lf 3408175) (lf 14899609648) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286731) (lf 3473723) (lf 108864268189756) (lf 286731)) (node (lf 15369412773) (lf 1026940570734198874) (lf 15369412773) (lf 15369412773)) (node (lf 1144019321196298414) (lf 126458467762266) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 8707908163813707907236) (lf 7231979438893234110478) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1812062219) (lf 3309929) (lf 1812062219) (lf 1812062219)) (node (lf 15906250893) (lf 123156980039726) (lf 15906250893) (lf 15906250893)) (node (lf 5973352521) (lf 15234875406) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 84672461881366) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182836929063844724740) (lf 1144009971790233646) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 9372080995515052818484) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 16845832248) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 999903581216161818) (lf 2056371) (lf 2056371))) (node (node (lf 12684845197) (lf 981896878013235276) (lf 12684845197) (lf 12684845197)) (node (lf 12416639145) (lf 9372026955618059157562) (lf 12416639145) (lf 12416639145)) (node (lf 9224362949183415074970) (lf 792710505600253964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293443) (lf 6936768495413189017636) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3342663) (lf 122058542022718) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1144037459110920199) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441185969646010416) (lf 139654083887216) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 62129454243941) (lf 9530114062) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13758472331) (lf 3506547) (lf 13758472331) (lf 13758472331)) (node (lf 91276186993368266130636814) (lf 9298194936729743179822) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 124809469149206) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 91269531746326) (lf 1957999) (lf 1957999))) (node (node (lf 963853893275631750) (lf 1008905281637974068) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740181) (lf 131953610063926) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110882003) (lf 15235317828) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 8560027928508030550048) (lf 8523800663) (lf 8523800663))) (node (node (lf 990895282853200012) (lf 1105998) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105015911211163) (lf 139651667968076) (lf 105015911211163) (lf 105015911211163)) (node (lf 1135030266232520908) (lf 127552744914956) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326221) (lf 7305766428382346068006) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3424599) (lf 14899773508) (lf 188423)) (node (lf 11879653543) (lf 1144052852877934716) (lf 11879653543) (lf 11879653543)) (node (lf 97926681079912863791333380) (lf 9371954915616207143002) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241481) (lf 999887088138846228) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 3473791) (lf 1140973581) (lf 1140973581)) (node (lf 131403384938639) (lf 9371783757939645825076) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 1022435873407041568) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718383) (lf 8117423158830949711894) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805780631) (lf 981884783385329718) (lf 10805780631) (lf 10805780631)) (node (lf 1499191) (lf 9371864826031473524794) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 124809469722716) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040507) (lf 7969840204539308245024) (lf 1040507) (lf 1040507))) (node (node (lf 1288063580033433614) (lf 14362402902) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 16980091067) (lf 9372026965513663807564) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401323098192) (lf 5903651735997144842254) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408159) (lf 103365904662576) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384583) (lf 3408225) (lf 1384583) (lf 1384583)) (node (lf 1532075) (lf 8855274920576303972398) (lf 1532075) (lf 1532075)) (node (lf 98531217821732469624815622) (lf 9371981942711529554020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 103364025614356) (lf 1958125) (lf 1958125))) (node (node (lf 792721505079378060) (lf 95666437734446) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16174686383) (lf 131953475846196) (lf 16174686383) (lf 16174686383)) (node (lf 62127843434573) (lf 1022421580158320678) (lf 62127843434573) (lf 62127843434573)) (node (lf 958563) (lf 1044957169407819798) (lf 958563) (lf 958563))) (node (node (lf 10404369013426299748362) (lf 963872583899070522) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015642742935) (lf 139650460008506) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696388745191374922) (lf 666609716033650700) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1139548161054703804) (lf 8117459193125526880288) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013854883) (lf 16912449541) (lf 12013854883) (lf 12013854883)) (node (lf 1040447) (lf 1135030259721961550) (lf 1040447) (lf 1040447)) (node (lf 843875) (lf 87970459942926) (lf 843875) (lf 843875)) (node (lf 3522863) (lf 8117414170323392626744) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 8117540273311982485564) (lf 548899)) (node (lf 56628540203047) (lf 1135026961187028997) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019321196298414) (lf 125359358771296) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731273252903) (lf 999903580410855438) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476787339) (lf 3506539) (lf 11476787339) (lf 11476787339)) (node (lf 846773498378748044) (lf 138550143057966) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14564270279) (lf 1022420479438716948) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 7231844335302459260950) (lf 7315693645) (lf 7315693645))) (node (node (lf 12147957909) (lf 918833289090400308) (lf 12147957909) (lf 12147957909)) (node (lf 6863008549520194945170) (lf 9297996782744185028662) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 15235252284) (lf 14430134419) (lf 14430134419)) (node (lf 1126034062429536434) (lf 972862187813601306) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12684894357) (lf 1035940073541779532) (lf 12684894357) (lf 12684894357)) (node (lf 833265998702641304) (lf 1008918473160114252) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725987057755) (lf 8117414146134136815628) (lf 68725987057755) (lf 68725987057755)) (node (lf 3383707) (lf 104464611000356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 999920076306743358) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1135032459349426276) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 8486484176279750525014) (lf 1597507) (lf 1597507)) (node (lf 62129454227497) (lf 1044957168870948878) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1679501) (lf 3219847) (lf 1679501) (lf 1679501)) (node (lf 91277957943849737030778894) (lf 100067638165556) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 1022420479841370138) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 792716003158392854) (lf 7584210991) (lf 7584210991))) (node (node (lf 1253401) (lf 1035926879402246196) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 9298122883533751631926) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 15235334214) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 7305658338692754096160) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813711) (lf 125353251864654) (lf 2214813711) (lf 2214813711)) (node (lf 9224218816401005428890) (lf 8855419052257054507084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699612375) (lf 5682272792713718054926) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178773) (lf 11140726822) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1237127) (lf 3227993) (lf 14899789894) (lf 1237127)) (node (lf 12416524453) (lf 98967723868206) (lf 12416524453) (lf 12416524453)) (node (lf 125907840311491) (lf 9298239996915272777818) (lf 125907840311491) (lf 125907840311491)) (node (lf 8855486620552901755048) (lf 8117306064141126238228) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214731789) (lf 100064618266629) (lf 2214731789) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 8855355988668131672116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 15235022880) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992464) (lf 999906879482658838) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393365) (lf 1035927978913873974) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855638) (lf 1008908577555464250) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205854838808) (lf 1859806) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2089211) (lf 7305766425083811184672) (lf 2089211) (lf 2089211))) (node (node (lf 794657) (lf 15033475168) (lf 794657) (lf 794657)) (node (lf 16980091061) (lf 15033172046) (lf 16980091061) (lf 16980091061)) (node (lf 12986944727638820388896) (lf 7305604285601620901902) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195173) (lf 8117450194722365145136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384581) (lf 3375461) (lf 1384581) (lf 1384581)) (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 9372081028500401651824) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941675) (lf 107762072190996) (lf 1941675) (lf 1941675))) (node (node (lf 1812127763) (lf 963865986829303854) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 9298122882434240004148) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412305) (lf 15235072038) (lf 53331750412305) (lf 53331750412305)) (node (lf 974931) (lf 7010483408616565243930) (lf 974931) (lf 974931))) (node (node (lf 14698111115) (lf 1026922978682372154) (lf 14698111115) (lf 14698111115)) (node (lf 855785096552431766) (lf 9298122885732774887482) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12765696388194831515674) (lf 8559964867118130970636) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141422) (lf 990879885126402080) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 55528894275619) (lf 17046683653) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228341807) (lf 1135033558256894030) (lf 4228341807) (lf 4228341807)) (node (lf 1859747) (lf 7305658328797149446158) (lf 1859747) (lf 1859747)) (node (lf 3309873) (lf 104465953177656) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 8560280145480326545468) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1026943869403299936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228325425) (lf 139653010145376) (lf 4228325425) (lf 4228325425)) (node (lf 131407277777063) (lf 999906878945787918) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877562298508) (lf 9298122879135705120814) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 15638143177) (lf 1044959918052671508) (lf 15638143177) (lf 15638143177)) (node (lf 16175177933) (lf 999887088273063958) (lf 16175177933) (lf 16175177933))) (node (node (lf 5838675991) (lf 12080685108) (lf 5838675991) (lf 5838675991)) (node (lf 31339638464533) (lf 8265060179407863906358) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1022435875420307518) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 999920073890824218) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832607393) (lf 1080976069815566412) (lf 14832607393) (lf 14832607393)) (node (lf 94905178124558541550665770) (lf 1144026463994495052) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977997) (lf 107761535320076) (lf 123709890977997) (lf 123709890977997)) (node (lf 3260681) (lf 8560081975002093977638) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3440975) (lf 891820483728162884) (lf 303109)) (node (lf 7046766631) (lf 1135033558995271782) (lf 7046766631) (lf 7046766631)) (node (lf 14161584323) (lf 9298167937122211463254) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 6493929535256949604372) (lf 15638257893) (lf 15638257893))) (node (node (lf 5301985295) (lf 3441021) (lf 5301985295) (lf 5301985295)) (node (lf 97318524477583) (lf 9297978767246163886132) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 15234973722) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 999900282412793878) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893719) (lf 1144013270325116980) (lf 5972893719) (lf 5972893719)) (node (lf 134702591025301) (lf 9298239977124063477814) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 15235530832) (lf 118211661586583) (lf 118211661586583)) (node (lf 15638143161) (lf 91270202834976) (lf 15638143161) (lf 15638143161))) (node (node (lf 4228128783) (lf 131950321729614) (lf 4228128783) (lf 4228128783)) (node (lf 8389107771) (lf 9298167931624653324364) (lf 8389107771) (lf 8389107771)) (node (lf 139653010940122) (lf 6936651389728249266190) (lf 139653010940122) (lf 139653010940122)) (node (lf 3293461) (lf 6936804530807277813808) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335879) (lf 3391835) (lf 14764703824) (lf 335879)) (node (lf 15637881001) (lf 9297969756748374245422) (lf 15637881001) (lf 15637881001)) (node (lf 1026930679425286276) (lf 9371972933313251541088) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893003) (lf 792714903646765076) (lf 893003) (lf 893003))) (node (node (lf 5436088337) (lf 139646903238663) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 1008905279020580916) (lf 1450033) (lf 1450033)) (node (lf 1062970472097464460) (lf 1022420480512458788) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057856689) (lf 108861718052886) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14564139161) (lf 1135007169977434119) (lf 14564139161) (lf 14564139161)) (node (lf 101717107957927) (lf 1144016568389845050) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 5903597691702104670220) (lf 15101272279) (lf 15101272279)) (node (lf 68727329366109) (lf 104464342564896) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15100813457) (lf 15301640199) (lf 15100813457) (lf 15100813457)) (node (lf 4228341807) (lf 16912449614) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961569) (lf 84671925010446) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162407) (lf 1044931877553176624) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646737) (lf 3359079) (lf 1646737) (lf 1646737)) (node (lf 12685025451) (lf 11677581358) (lf 12685025451) (lf 12685025451)) (node (lf 1646665) (lf 15234859020) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 127553281785876) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 1026916381478387758) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 9371927873127721943092) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 1022438073504071728) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 999887088541499418) (lf 679987) (lf 679987))) (node (node (lf 981886983751221386) (lf 1135009369000722439) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 3825655849) (lf 9298140900131284402234) (lf 3825655849) (lf 3825655849)) (node (lf 121510733439131) (lf 720652911562194956) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544902529086) (lf 999920074293477408) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414891845003001860) (lf 1026938371710943318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216672815) (lf 119861129461846) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280612) (lf 792711605111881742) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 12348686392) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 999903583497863228) (lf 90119)) (node (lf 125906229436579) (lf 1135024762163740677) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551866543) (lf 139652339056726) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108474179749) (lf 8117414147233648443406) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1138699) (lf 3539303) (lf 1138699) (lf 1138699)) (node (lf 15906250917) (lf 1135002771931119662) (lf 15906250917) (lf 15906250917)) (node (lf 5436416069) (lf 78071970005006) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 693636811356061718) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 1080959577141149742) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 9298194940028278063156) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461164236816) (lf 1022438074040942648) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007219) (lf 96767358402586) (lf 2007219) (lf 2007219))) (node (node (lf 10403094669) (lf 13690830853) (lf 10403094669) (lf 10403094669)) (node (lf 101717107974313) (lf 8855473085556978401338) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956933029675210) (lf 738667310071709708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555359906676926) (lf 7010510435711887654948) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597575) (lf 3260741) (lf 107764890763326) (lf 1597575)) (node (lf 127005875298467) (lf 1080987064931844192) (lf 127005875298467) (lf 127005875298467)) (node (lf 4094042145) (lf 138553901154406) (lf 4094042145) (lf 4094042145)) (node (lf 1044962122311188646) (lf 972855590743834638) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1207006482650996740) (lf 3359091) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 26941189316623) (lf 8855464071760653877294) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107553867) (lf 1022421579084578838) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 7010510428015306260502) (lf 16980484301) (lf 16980484301))) (node (node (lf 118209782161559) (lf 981883683739484212) (lf 118209782161559) (lf 118209782161559)) (node (lf 93091568025198314593222676) (lf 119858981978166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104419557713788998) (lf 16845881406) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549813) (lf 6125057710773940551712) (lf 16980549813) (lf 16980549813))) (node (node (lf 846764701211852940) (lf 1144026464598868044) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105016045559963) (lf 126457528238156) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305037) (lf 999920072951300108) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 8117414160427787976742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3244369) (lf 118760409858116) (lf 1613957)) (node (lf 7046832169) (lf 1144046255673950320) (lf 7046832169) (lf 7046832169)) (node (lf 1613893) (lf 9298239994716249522262) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 6936696429023057936404) (lf 16175145189) (lf 16175145189))) (node (node (lf 95667176464518) (lf 3383707) (lf 95667176464518) (lf 95667176464518)) (node (lf 96218744414351) (lf 8412553066105004310580) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 1022420480244023328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194287) (lf 103364159832086) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972959257) (lf 12214255621) (lf 5972959257) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 8412634134196832010298) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917878962077846) (lf 124809469689944) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 15571026104) (lf 999900283083882528) (lf 15571026104) (lf 15571026104))) (node (node (lf 1288063580436119574) (lf 14362001413) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 12685107381) (lf 9371972922318135263308) (lf 12685107381) (lf 12685107381)) (node (lf 53332555800609) (lf 8117243010447808053262) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277079) (lf 101166881374256) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1106053) (lf 3342685) (lf 14899970140) (lf 1106053)) (node (lf 3959775243) (lf 9297978763947629002798) (lf 3959775243) (lf 3959775243)) (node (lf 47834057990211) (lf 9372026976508780085344) (lf 47834057990211) (lf 47834057990211)) (node (lf 811051) (lf 101165002326036) (lf 811051) (lf 811051))) (node (node (lf 10805715085) (lf 837765197262700590) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795094032) (lf 119858847760436) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12322920481182758551566) (lf 15235055652) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507124957360) (lf 118757322850326) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 3959644171) (lf 12482723845) (lf 3959644171) (lf 3959644171)) (node (lf 105015642841255) (lf 126456320278586) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272217) (lf 5903624713299868942348) (lf 15101272217) (lf 15101272217)) (node (lf 114852565098911132447113276) (lf 107762877497376) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11208532131) (lf 16107217008) (lf 11208532131) (lf 11208532131)) (node (lf 8523341879) (lf 1135026961187029070) (lf 8523341879) (lf 8523341879)) (node (lf 123709958062240) (lf 720654011073822734) (lf 123709958062240) (lf 123709958062240)) (node (lf 3440943) (lf 127555160834096) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 990895278289190972) (lf 548875)) (node (lf 8412526037914533249156) (lf 1026940570868416602) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139650796044470) (lf 131956025983066) (lf 139650796044470) (lf 139650796044470)) (node (lf 9003056068993060733092) (lf 7305766415188206534670) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9597722763) (lf 3359083) (lf 9597722763) (lf 9597722763)) (node (lf 12684927117) (lf 125356003328046) (lf 12684927117) (lf 12684927117)) (node (lf 7047094345) (lf 16845488142) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 6493974572352735019030) (lf 8389533805) (lf 8389533805))) (node (node (lf 1243006692703223812) (lf 1144009971924451374) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12282388627) (lf 837769591484006454) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 1022421581634715708) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 104463939911706) (lf 1859795) (lf 1859795))) (node (node (lf 14832328845) (lf 1008918475777507404) (lf 14832328845) (lf 14832328845)) (node (lf 12416639129) (lf 9372080998813587701818) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956382669815962) (lf 8117360102938608271372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3416479) (lf 96768029491236) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3375437) (lf 12751339582) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1144037459715145824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441185969646010400) (lf 139654889193596) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 57731273498665) (lf 118756785979406) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187981) (lf 3252619) (lf 1187981) (lf 1187981)) (node (lf 91277957943850287122169894) (lf 9298239972726016966702) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698504387) (lf 138003608682518) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 6789194535126662774806) (lf 7584211047) (lf 7584211047))) (node (node (lf 7896026202252887867526) (lf 1026919680013271092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996995749) (lf 138550679928886) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 16845930564) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 90170691190816) (lf 8523800631) (lf 8523800631))) (node (node (lf 990895282450497676) (lf 117656804573262) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224227824150620029098) (lf 8265105227498765598796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025195735) (lf 7010429358823966933006) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162383) (lf 855775194034716710) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3473751) (lf 13288210502) (lf 319495)) (node (lf 12416524455) (lf 6715425586424339398702) (lf 12416524455) (lf 12416524455)) (node (lf 11953940559313576148996) (lf 9298185953719744233562) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241449) (lf 87970862596116) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214731791) (lf 3506559) (lf 2214731791) (lf 2214731791)) (node (lf 131404458745999) (lf 918833285265195060) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793849541) (lf 1022438072430329888) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144046262788341934) (lf 999903580947726358) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12416393367) (lf 1008906381149601846) (lf 12416393367) (lf 12416393367)) (node (lf 31339772698647) (lf 12482887738) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549291054346977352) (lf 1044959922884509788) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1007707) (lf 8117414157129253093408) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 14630469637) (lf 1318945) (lf 1318945)) (node (lf 16980091067) (lf 9372081008709192351820) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401323098144) (lf 6493947546356924235790) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3490079) (lf 855780691592855600) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646727) (lf 3473761) (lf 1646727) (lf 1646727)) (node (lf 1400971) (lf 9297996778346138517550) (lf 1400971) (lf 1400971)) (node (lf 118210990497987) (lf 9298240002412830916708) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941731) (lf 7305766418486741418004) (lf 1941731) (lf 1941731))) (node (node (lf 1204243) (lf 95666571952174) (lf 1204243) (lf 1204243)) (node (lf 132503030849705) (lf 138550545711156) (lf 132503030849705) (lf 132503030849705)) (node (lf 44535523155985) (lf 1130507971215212582) (lf 44535523155985) (lf 44535523155985)) (node (lf 958547) (lf 14899396630) (lf 958547) (lf 958547))) (node (node (lf 12550627475) (lf 1008908577555300357) (lf 12550627475) (lf 12550627475)) (node (lf 855785096552530086) (lf 8265105217603160948794) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12765696388745191374874) (lf 81373255860236) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1139548160517701820) (lf 999907979665391648) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013887651) (lf 16912523388) (lf 12013887651) (lf 12013887651)) (node (lf 34638576148527) (lf 1144037459110920270) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 738668409583337486) (lf 1876195) (lf 1876195)) (node (lf 3211569) (lf 8560136028093227171896) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 999917877149237308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1135026961187028999) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228358201) (lf 126458870415456) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798918) (lf 104463134605326) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877965000868) (lf 139649654702126) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 15638012103) (lf 1022421578950361108) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 720658409120333846) (lf 8389501005) (lf 8389501005))) (node (node (lf 810731505810817156) (lf 98964972617780) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 9371783759039157452854) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 16845865020) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 122056126103578) (lf 2007157) (lf 2007157))) (node (node (lf 14832378005) (lf 1080976068271767557) (lf 14832378005) (lf 14832378005)) (node (lf 1531963) (lf 1026932871938031692) (lf 1531963) (lf 1531963)) (node (lf 68725718605901) (lf 103363488743436) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178761) (lf 107763145932836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3490125) (lf 120959030493246) (lf 1089541)) (node (lf 2751782949) (lf 1135032459483644004) (lf 2751782949) (lf 2751782949)) (node (lf 4765294659) (lf 8855419057754612645974) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960348811304) (lf 14899331086) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 105015240155307) (lf 7896026217641687826484) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535388921925) (lf 1022421579353014298) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735143) (lf 999895884366217238) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910037) (lf 1080962875541815348) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447573) (lf 9298140897932261146678) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 16845946950) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580633) (lf 747685504442744864) (lf 16443580633) (lf 16443580633))) (node (node (lf 4228128795) (lf 125353386082382) (lf 4228128795) (lf 4228128795)) (node (lf 9224227823600260169882) (lf 9298140910026889052236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144037465621479638) (lf 5903633721598635327502) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195157) (lf 118758396592166) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1368199) (lf 3277145) (lf 127556637229126) (lf 1368199)) (node (lf 15637749925) (lf 7896017207143898185774) (lf 15637749925) (lf 15637749925)) (node (lf 125907840344261) (lf 9372081016405773746266) (lf 125907840344261) (lf 125907840344261)) (node (lf 909421) (lf 90169885884436) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 1105925) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 9371864822732938641460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970472097464516) (lf 16845635616) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577312605488510992432) (lf 107762206408726) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563877013) (lf 1080963975187660854) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407757334) (lf 1026922976333381690) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691792317210438467608) (lf 2056414) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056411) (lf 855771895499833376) (lf 2056411) (lf 2056411))) (node (node (lf 6509830169) (lf 15033491552) (lf 6509830169) (lf 6509830169)) (node (lf 2072765) (lf 15301640270) (lf 2072765) (lf 2072765)) (node (lf 123710025212121) (lf 693632413309550606) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227941) (lf 107763951239216) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646725) (lf 3391845) (lf 1646725) (lf 1646725)) (node (lf 12550758563) (lf 8265060175009817395246) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 1022405085738827788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 9932767252) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 981880385338818606) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026295952) (lf 8265123228703135580212) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62127843434513) (lf 16845684774) (lf 62127843434513) (lf 62127843434513)) (node (lf 974899) (lf 7231844337501482516506) (lf 974899) (lf 974899))) (node (node (lf 14698373275) (lf 1035930177802911802) (lf 14698373275) (lf 14698373275)) (node (lf 855784546461073558) (lf 8265123232001670463546) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610379350227) (lf 82472767504396) (lf 122610379350227) (lf 122610379350227)) (node (lf 14093884496544902529086) (lf 122056528756768) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528894308389) (lf 17046741118) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705583) (lf 1144040757645852750) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 747675608838094862) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 882806687403638840) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 120958896275516) (lf 1597573)) (node (lf 100617059377319) (lf 1035951068658057312) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228325409) (lf 131956697071716) (lf 4228325409) (lf 4228325409)) (node (lf 128108608413863) (lf 107761669537806) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 1062952877964951692) (lf 8855419035764380090414) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1044953874296258756) (lf 15234924564) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1974509) (lf 87970996813846) (lf 1974509) (lf 1974509))) (node (node (lf 3691175955) (lf 12080021511) (lf 3691175955) (lf 3691175955)) (node (lf 33538661720085) (lf 12214452278) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 124809469476926) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072821) (lf 120956614574106) (lf 2072821) (lf 2072821))) (node (node (lf 12684796045) (lf 1135019265209892940) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550665754) (lf 117661435084876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 108861046964236) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293449) (lf 96768163708966) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3457359) (lf 999907982081310788) (lf 565253)) (node (lf 3288670245) (lf 1144040758115811430) (lf 3288670245) (lf 3288670245)) (node (lf 13624729795) (lf 9298185951520720978006) (lf 13624729795) (lf 13624729795)) (node (lf 16175145191) (lf 6789077440436839301140) (lf 16175145191) (lf 16175145191))) (node (node (lf 81605370723237347941498886) (lf 3473789) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 7527109350565335220276) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132727140365) (lf 16845586458) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 8560117995003019984918) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797333) (lf 1144013270459334708) (lf 2214797333) (lf 2214797333)) (node (lf 103915996881045) (lf 9372080996614564446262) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 127558583386192) (lf 122609976533143) (lf 122609976533143)) (node (lf 16376463576) (lf 792721500716531744) (lf 16376463576) (lf 16376463576))) (node (node (lf 1812127759) (lf 131950455947342) (lf 1812127759) (lf 1812127759)) (node (lf 68723570860085) (lf 9371954907919625748556) (lf 68723570860085) (lf 68723570860085)) (node (lf 139653010940118) (lf 7010438366023221690382) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326229) (lf 7010591507102250238000) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335889) (lf 3440987) (lf 1818704) (lf 335889)) (node (lf 1400875) (lf 9371756733043346669614) (lf 1400875) (lf 1400875)) (node (lf 1026932878448541828) (lf 8855473106447699329120) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 892971) (lf 96766955749396) (lf 892971) (lf 892971))) (node (node (lf 5436219409) (lf 810743599364210734) (lf 5436219409) (lf 5436219409)) (node (lf 3288719401) (lf 1026919677798498356) (lf 3288719401) (lf 3288719401)) (node (lf 8707854107422429315212) (lf 1022421580024102948) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990184) (lf 972859988790345750) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7969822190145161576596) (lf 1135007170716205110) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107957911) (lf 117660227125306) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509721) (lf 6493893502061884063756) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020088513050675347548) (lf 7305793446681575456800) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123156108083344) (lf 15435874309) (lf 123156108083344) (lf 123156108083344)) (node (lf 516155) (lf 17046683726) (lf 516155) (lf 516155)) (node (lf 123709958095064) (lf 6125039686479826386958) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309863) (lf 11811815472) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384601) (lf 3408231) (lf 1384601) (lf 1384601)) (node (lf 11879669901) (lf 963865983540903982) (lf 11879669901) (lf 11879669901)) (node (lf 4899528773) (lf 16845471756) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 5903651740395191353366) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 1026916381612605486) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 8855446060660679245876) (lf 3557187619) (lf 3557187619)) (node (lf 53331750395921) (lf 15235153968) (lf 53331750395921) (lf 53331750395921)) (node (lf 111830139851395718072385586) (lf 87971265249306) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797013) (lf 1135009369739460666) (lf 10805797013) (lf 10805797013)) (node (lf 3825655833) (lf 8855446063959214129210) (lf 3825655833) (lf 3825655833)) (node (lf 121510733373595) (lf 8117288045344570212364) (lf 121510733373595) (lf 121510733373595)) (node (lf 140203773386943) (lf 120957017227296) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10773348927598900822020) (lf 1026938371845161046) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341879) (lf 123159664394326) (lf 8523341879) (lf 8523341879)) (node (lf 107598382910851810972958756) (lf 96766553096206) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3473719) (lf 118759604551736) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548871) (lf 3391803) (lf 104466221613116) (lf 548871)) (node (lf 12148088997) (lf 1135024762902249558) (lf 12148088997) (lf 12148088997)) (node (lf 140200551833775) (lf 123159932829786) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003074085041039229124) (lf 999902480899211278) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1006739467) (lf 3228009) (lf 1006739467) (lf 1006739467)) (node (lf 12685025421) (lf 117659421818926) (lf 12685025421) (lf 12685025421)) (node (lf 5973286981) (lf 124804099866638) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 8117261029244364079126) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7748434236364146507923) (lf 1135002772535476270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 9371981916323250487348) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1044959920468590648) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 101165404979226) (lf 2056419) (lf 2056419))) (node (node (lf 12684845205) (lf 13691297868) (lf 12684845205) (lf 12684845205)) (node (lf 101717107974297) (lf 9298194943326812946490) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029675162) (lf 90169349013516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 747687703466000420) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3342661) (lf 999907981678657598) (lf 1204363)) (node (lf 127005875364007) (lf 1144037459110920197) (lf 127005875364007) (lf 127005875364007)) (node (lf 3825606689) (lf 139653412798566) (lf 3825606689) (lf 3825606689)) (node (lf 1071983720075411622) (lf 990869989521752078) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155211) (lf 3391859) (lf 1155211) (lf 1155211)) (node (lf 34637904994319) (lf 9298185929530488422446) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980291) (lf 1022425977131155478) (lf 13758980291) (lf 13758980291)) (node (lf 2072813) (lf 7305658333195195957270) (lf 2072813) (lf 2072813))) (node (node (lf 118209782145171) (lf 981883683873701940) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447603) (lf 123157516910646) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419557713788950) (lf 124807723745348) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443547829) (lf 738678305187987488) (lf 16443547829) (lf 16443547829))) (node (node (lf 990879889287708812) (lf 638981) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 103916399648923) (lf 131955086458956) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 120955675049996) (lf 16980386013) (lf 16980386013)) (node (lf 3260685) (lf 103365233573926) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3260753) (lf 999920076709396548) (lf 1105927)) (node (lf 7046897705) (lf 1144046255204073479) (lf 7046897705) (lf 7046897705)) (node (lf 55530505150531) (lf 8855446081551400173658) (lf 55530505150531) (lf 55530505150531)) (node (lf 132506789388489) (lf 720657309608706068) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95667109314694) (lf 3408255) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015105904783) (lf 8855274923874838855732) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 1022425977802244128) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 7305766419586253045782) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155865) (lf 12214902838) (lf 5973155865) (lf 5973155865)) (node (lf 9002857884217955877012) (lf 8855355991966666555450) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 15235481688) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 101165807632416) (lf 2056315) (lf 2056315))) (node (node (lf 1288063580436119566) (lf 14362386518) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 139100906021045) (lf 9298194953222417596492) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 999881590177972238) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162395) (lf 846773492338098224) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1187975) (lf 3318163) (lf 127558113624156) (lf 1187975)) (node (lf 1433771) (lf 9371765740242601426990) (lf 1433771) (lf 1433771)) (node (lf 56630687948871) (lf 9372081019704308629600) (lf 56630687948871) (lf 56630687948871)) (node (lf 614443) (lf 7969840197942238478356) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 918829990421299246) (lf 11879456909) (lf 11879456909)) (node (lf 11879702697) (lf 123157382692916) (lf 11879702697) (lf 11879702697)) (node (lf 12322920480632667160590) (lf 16845668388) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132506990739632) (lf 999920073622388758) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 6107127819) (lf 12483338298) (lf 6107127819) (lf 6107127819)) (node (lf 105015642841239) (lf 131953878499386) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008925627905540248) (lf 6051198665889813790732) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104127525053) (lf 891800692518862880) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013838499) (lf 16107044871) (lf 12013838499) (lf 12013838499)) (node (lf 516143) (lf 1026943867054456910) (lf 516143) (lf 516143)) (node (lf 123709823844512) (lf 8117288046444081840142) (lf 123709823844512) (lf 123709823844512)) (node (lf 3457327) (lf 7010609525898806263864) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 122058407804988) (lf 286739)) (node (lf 1368103) (lf 1035947770123173978) (lf 1368103) (lf 1368103)) (node (lf 139650796044462) (lf 138553095848026) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074083391570215076) (lf 855761999895183374) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403029131) (lf 3391851) (lf 10403029131) (lf 10403029131)) (node (lf 15906152589) (lf 126455514972206) (lf 15906152589) (lf 15906152589)) (node (lf 7047159881) (lf 1022407285298987028) (lf 7047159881) (lf 7047159881)) (node (lf 7584194637) (lf 6789122477532624715798) (lf 7584194637) (lf 7584194637))) (node (node (lf 1243022086067363844) (lf 819754097153851444) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12550824099) (lf 102266795671606) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 1022435875286089788) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 107762474844186) (lf 1859763) (lf 1859763))) (node (node (lf 14832607387) (lf 1026932874152804428) (lf 14832607387) (lf 14832607387)) (node (lf 12416622761) (lf 13690847308) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 96766418878476) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 8117414159328276348964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3391821) (lf 999917877283455038) (lf 1597587)) (node (lf 8486322024707362447494) (lf 1035953267547095140) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1441185969645944864) (lf 8265123247394833252438) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 62129454243913) (lf 999920073085517838) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13758505101) (lf 3449251) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943850287122169870) (lf 9372080992216517935150) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698504331) (lf 15234940950) (lf 14698504331) (lf 14698504331)) (node (lf 8523751535) (lf 7010555464011580047382) (lf 8523751535) (lf 8523751535))) (node (node (lf 963870386017198214) (lf 1026919680147488820) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103915996995733) (lf 139650191573046) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 1022438074980466758) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 6789149504627947126816) (lf 7986798679) (lf 7986798679))) (node (node (lf 990895282853150860) (lf 119855827861582) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9224227824150620029082) (lf 8855401037858544992332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862875) (lf 666610815545278478) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 104464745218086) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3490135) (lf 999920076843614278) (lf 581639)) (node (lf 15637749927) (lf 7527082325669036064814) (lf 15637749927) (lf 15637749927)) (node (lf 11953940561512800755716) (lf 8855473103149164445786) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16175145161) (lf 6936714443421567451156) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288473615) (lf 3539327) (lf 3288473615) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 112162266251316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 124809469231136) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 104463671476246) (lf 1974385) (lf 1974385))) (node (node (lf 14563877015) (lf 1026920779524898870) (lf 14563877015) (lf 14563877015)) (node (lf 93694038668630720082395158) (lf 963872580610670650) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210438467608) (lf 15235514460) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007675) (lf 999902482107170848) (lf 1007675) (lf 1007675))) (node (node (lf 270361) (lf 14630821978) (lf 270361) (lf 270361)) (node (lf 1548469) (lf 14362001486) (lf 1548469) (lf 1548469)) (node (lf 1585320401323032608) (lf 7010456380421731205134) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522847) (lf 104465416306736) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1187973) (lf 3490145) (lf 1187973) (lf 1187973)) (node (lf 11745452195) (lf 9371783754641110941742) (lf 11745452195) (lf 11745452195)) (node (lf 127008023060679) (lf 9298240003512342544486) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056429) (lf 855765298430066708) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 11677319173) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849681) (lf 139650057355316) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843434569) (lf 1022425978204897318) (lf 62127843434569) (lf 62127843434569)) (node (lf 958515) (lf 127553416003606) (lf 958515) (lf 958515))) (node (node (lf 14698111123) (lf 1008908580038639674) (lf 14698111123) (lf 14698111123)) (node (lf 855785096552530070) (lf 8412679170193105797178) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12765696388745191309338) (lf 675616915288408076) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9335178535360133824700) (lf 108862389141536) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8338730055520019054755) (lf 16912449543) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341815) (lf 1135032458745249870) (lf 4228341815) (lf 4228341815)) (node (lf 1892579) (lf 90169483231246) (lf 1892579) (lf 1892579)) (node (lf 3244337) (lf 103366441533496) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 118759872987196) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1135026961925505114) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228358193) (lf 131956428636256) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563847118798886) (lf 882783597659455502) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280492531852) (lf 8043744282121173909550) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14564270277) (lf 1022424877485293588) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 7969714098252183502870) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 98965106835508) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 918834384776822838) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 1022424880303865918) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 10335420442) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684894349) (lf 1080976069681348684) (lf 12684894349) (lf 12684894349)) (node (lf 34638710399003) (lf 1080976068271784012) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057741) (lf 104463000387596) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211529) (lf 14899511332) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3359055) (lf 14899724350) (lf 106501)) (node (lf 3288670247) (lf 1144039658604183652) (lf 3288670247) (lf 3288670247)) (node (lf 13356277955) (lf 9298140915524447191126) (lf 13356277955) (lf 13356277955)) (node (lf 13282160193960214593576) (lf 127552879132686) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5301739535) (lf 3391869) (lf 5301739535) (lf 5301739535)) (node (lf 97318524510351) (lf 8264961099116549947444) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458688581) (lf 124804905173018) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927759) (lf 96767089967126) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797335) (lf 1135006071070359604) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 9298167919530025418806) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 124809065988176) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443580601) (lf 999890387479085088) (lf 16443580601) (lf 16443580601))) (node (node (lf 2214780943) (lf 126452897726542) (lf 2214780943) (lf 2214780943)) (node (lf 1548349) (lf 8412724216084984234060) (lf 1548349) (lf 1548349)) (node (lf 123160269373654) (lf 6124994650483552600078) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227925) (lf 120957419880486) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1630343) (lf 3342681) (lf 14496235600) (lf 1630343)) (node (lf 12416589993) (lf 8043591159733843034158) (lf 12416589993) (lf 12416589993)) (node (lf 918844288368394372) (lf 8855464099248444571744) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893027) (lf 6789194534027151147028) (lf 893027) (lf 893027))) (node (node (lf 5435957261) (lf 126452763508743) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 12080234548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990904631520952460) (lf 1022408385884373028) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577312605488510795824) (lf 999907978994302998) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416458905) (lf 1135007169977434117) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730988573316399126) (lf 1080966172667134010) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054346862616) (lf 15571116136) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 2056379) (lf 8117423164328507850784) (lf 2056379) (lf 2056379))) (node (node (lf 6509830161) (lf 15301640197) (lf 6509830161) (lf 6509830161)) (node (lf 1564735) (lf 15435874382) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 8117261024846317568014) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260709) (lf 108863462883376) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253521) (lf 3424613) (lf 1253521) (lf 1253521)) (node (lf 12550758539) (lf 8855355985369596788782) (lf 12550758539) (lf 12550758539)) (node (lf 1035945575462789254) (lf 124803965648908) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056431) (lf 120956211920916) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 1008901982968873006) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 8855419039062914973748) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1022418282294476848) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 720660608143589402) (lf 811091) (lf 811091))) (node (node (lf 120409073868947) (lf 1080966174076698682) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 8412697184591615311930) (lf 1515577) (lf 1515577)) (node (lf 122610379350219) (lf 6493974566855176880140) (lf 122610379350219) (lf 122610379350219)) (node (lf 1720444884832141374) (lf 10738073632) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10773132748219717271556) (lf 17046757502) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8523341883) (lf 1135039055815114830) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 999890386271125518) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 107764488110136) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1044957171957956668) (lf 1138823)) (node (lf 127005338443943) (lf 1080987063388209157) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228259873) (lf 138553766936676) (lf 4228259873) (lf 4228259873)) (node (lf 131407143297191) (lf 891790796914212878) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206973497100812292) (lf 3482023) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1433647) (lf 9298140893534214635566) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 16845537300) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 6493992586751244533782) (lf 16980484325) (lf 16980484325))) (node (node (lf 5838921751) (lf 12080701492) (lf 5838921751) (lf 5838921751)) (node (lf 93091568025198314593337380) (lf 1035927976699084854) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587159) (lf 138003609010238) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007269) (lf 1044957169676255258) (lf 2007269) (lf 2007269))) (node (node (lf 14832279693) (lf 1135019265344110668) (lf 14832279693) (lf 14832279693)) (node (lf 94905178124558541550600218) (lf 119860458373196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 122055186579468) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 7010591501604692099110) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3490127) (lf 8560181070686570725444) (lf 1155205)) (node (lf 3825541157) (lf 1144040758250029158) (lf 3825541157) (lf 3825541157)) (node (lf 14161600707) (lf 9371972927815693402198) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404873) (lf 7969669061156398088212) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96216999387275) (lf 3506557) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155279) (lf 837768491972378676) (lf 105015240155279) (lf 105015240155279)) (node (lf 59929625468997) (lf 1022408385615937568) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 101165136543766) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410069) (lf 837769595174993974) (lf 3825410069) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 918836583800078394) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917878962176198) (lf 1859664) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16376463544) (lf 96767761055776) (lf 16376463544) (lf 16376463544))) (node (node (lf 4228079639) (lf 138547525812302) (lf 4228079639) (lf 4228079639)) (node (lf 8389107765) (lf 8486529206778466173004) (lf 8389107765) (lf 8389107765)) (node (lf 139652943790294) (lf 7231799294908138962958) (lf 139652943790294) (lf 139652943790294)) (node (lf 3162391) (lf 828759093828583472) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598041) (lf 3473755) (lf 15570108496) (lf 598041)) (node (lf 3154468899) (lf 6863008546213539004462) (lf 3154468899) (lf 3154468899)) (node (lf 1026932878649892996) (lf 9298194964217533874272) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909387) (lf 6936804515414115024916) (lf 909387) (lf 909387))) (node (node (lf 9731956877) (lf 819750798618968110) (lf 9731956877) (lf 9731956877)) (node (lf 7583703087) (lf 1080962874132250676) (lf 7583703087) (lf 7583703087)) (node (lf 1062970472097415308) (lf 1022424878559035428) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1085498367919587504) (lf 990874387568263190) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269787) (lf 1144014369836744758) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 119859250413626) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384969) (lf 639588118269378572) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 882793493264105504) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1335331) (lf 15436128358) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 1080981565829988430) (lf 8523341883) (lf 8523341883)) (node (lf 1013431976714764448) (lf 6493974567954688507918) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326247) (lf 118759067680816) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646745) (lf 3424615) (lf 1646745) (lf 1646745)) (node (lf 11476967565) (lf 1008901980485697582) (lf 11476967565) (lf 11476967565)) (node (lf 5436416071) (lf 1022399588314824718) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 6493947550754970746902) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 1035923580733145134) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 9298167918430513791028) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 16845766704) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056437) (lf 90170288537626) (lf 2056437) (lf 2056437))) (node (node (lf 10805797005) (lf 1144016568860000314) (lf 10805797005) (lf 10805797005)) (node (lf 3825639465) (lf 9298167921729048674362) (lf 3825639465) (lf 3825639465)) (node (lf 122610245066955) (lf 999887087601975308) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204511707358) (lf 1044957170078908448) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10773348927599102173188) (lf 1035945571099918422) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8523341871) (lf 125358687682646) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 828740402130911246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522871) (lf 120958627840056) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155659) (lf 3440955) (lf 107764756545596) (lf 155659)) (node (lf 15369314469) (lf 1144031962157006934) (lf 15369314469) (lf 15369314469)) (node (lf 105015844192430) (lf 125358956118106) (lf 105015844192430) (lf 105015844192430)) (node (lf 9003074085041039229092) (lf 103363622961166) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812045835) (lf 3260777) (lf 1812045835) (lf 1812045835)) (node (lf 15906349233) (lf 119858445107246) (lf 15906349233) (lf 15906349233)) (node (lf 7047028805) (lf 124809469083662) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 8559982887014198624278) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 1135002772669693998) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 9298239976024551850036) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 15235219512) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 103364428267546) (lf 2056403) (lf 2056403))) (node (node (lf 14832328853) (lf 13691314252) (lf 14832328853) (lf 14832328853)) (node (lf 12416639157) (lf 9298239979323086733370) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 7231916387398939181068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 6789194542823244169252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3162439) (lf 108864402407486) (lf 1335435)) (node (lf 6715398561535624495238) (lf 1144037459580928096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11806195463340117327904) (lf 138554572243056) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1908841) (lf 122055320797198) (lf 1908841) (lf 1908841))) (node (node (lf 13758472331) (lf 3424627) (lf 13758472331) (lf 13758472331)) (node (lf 34637770711055) (lf 8855473078959908634670) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698520779) (lf 1022438071759241238) (lf 14698520779) (lf 14698520779)) (node (lf 1941709) (lf 999890386807996438) (lf 1941709) (lf 1941709))) (node (node (lf 819738705199775878) (lf 1008905281503756340) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101716973740197) (lf 125356540198966) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419007622332438) (lf 1044959921273897028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800679) (lf 999889287967440928) (lf 8523800679) (lf 8523800679))) (node (node (lf 990895282853200020) (lf 1089614) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105015911276699) (lf 138552156323916) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353229) (lf 14899314700) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 7231979452087373643814) (lf 3293453) (lf 3293453)))) (node (node (node (lf 122887) (lf 3342673) (lf 120959433146436) (lf 122887)) (node (lf 11342766245) (lf 1144052852743716988) (lf 11342766245) (lf 11342766245)) (node (lf 11953832472922519257092) (lf 9298167939321234718810) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789388457) (lf 7969714097152671875092) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 9297996781644673400884) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 124805307826208) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 855766397941694486) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893333) (lf 963870384875814966) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424645268) (lf 9298077849736501100602) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 16846094424) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 846764696245076000) (lf 1024123) (lf 1024123))) (node (node (lf 1288063580436086798) (lf 14362001415) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 1548475) (lf 9298239989218691383372) (lf 1548475) (lf 1548475)) (node (lf 53332287299617) (lf 82472901722126) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359007) (lf 999902483180912688) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1253511) (lf 3375457) (lf 15571075176) (lf 1253511)) (node (lf 1400995) (lf 102266258800686) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 9298194966416557129828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 8117414150532183326740) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 918829990555516974) (lf 11879587985) (lf 11879587985)) (node (lf 11879702673) (lf 125356405981236) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412365) (lf 1022420480646676518) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 120956346138646) (lf 974965) (lf 974965))) (node (node (lf 6107389979) (lf 12483354682) (lf 6107389979) (lf 6107389979)) (node (lf 100617327796375) (lf 138550948364346) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703836) (lf 7969885240535582031904) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11476983971) (lf 16107233392) (lf 11476983971) (lf 11476983971)) (node (lf 8523341871) (lf 1080987063388209230) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 999887087736193038) (lf 827491) (lf 827491)) (node (lf 3506479) (lf 846777890384609336) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548883) (lf 3244349) (lf 12617121852) (lf 548883)) (node (lf 30239724216359) (lf 1080983766262743130) (lf 30239724216359) (lf 30239724216359)) (node (lf 139650796011694) (lf 139652607492186) (lf 139650796011694) (lf 139650796011694)) (node (lf 1892455) (lf 8117423154432903200782) (lf 1892455) (lf 1892455))) (node (node (lf 10403045515) (lf 3457387) (lf 10403045515) (lf 10403045515)) (node (lf 15906349197) (lf 131953073193006) (lf 15906349197) (lf 15906349197)) (node (lf 13490512069) (lf 1022418280415428628) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 7010483406417541988374) (lf 8389501029) (lf 8389501029))) (node (node (lf 12147925139) (lf 837768495663366196) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 8264979114614571089974) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 1044959920737026108) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 108861986488346) (lf 1728691) (lf 1728691))) (node (node (lf 10805747853) (lf 1026932874287022156) (lf 10805747853) (lf 10805747853)) (node (lf 12416622745) (lf 963882476215320652) (lf 12416622745) (lf 12416622745)) (node (lf 53332555817037) (lf 101164465455116) (lf 53332555817037) (lf 53332555817037)) (node (lf 3547567) (lf 103365099356196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3440973) (lf 118760007204926) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1035953267681312868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441185969377509408) (lf 8412697199984778100822) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454227529) (lf 120955809267726) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13758505101) (lf 3187075) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943850287122137102) (lf 819754093462863924) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 981896882577490058) (lf 16845553686) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584211023) (lf 7305703369191469744150) (lf 7584211023) (lf 7584211023))) (node (node (lf 963870385950048390) (lf 1035926879268028468) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 99517816152213) (lf 8043744286519220420662) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 124809469542470) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 6936723457217891975200) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813719) (lf 123154362794062) (lf 2214813719) (lf 2214813719)) (node (lf 9224227824150619963546) (lf 8412697194487219961932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202833862871) (lf 81373390077966) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293455) (lf 108862791794726) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1171591) (lf 3211609) (lf 120959567364166) (lf 1171591)) (node (lf 11879653541) (lf 810743595673223214) (lf 11879653541) (lf 11879653541)) (node (lf 125907571876035) (lf 9298194960918998990938) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175145129) (lf 7231862348601457147924) (lf 16175145129) (lf 16175145129))) (node (node (lf 5435957263) (lf 98965106622469) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 8265060178308352278580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 1044959918857977888) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129454063665) (lf 7969876227838769135638) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780629) (lf 1035927978779656246) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855654) (lf 981886979388588090) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054346977304) (lf 16846127196) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2072827) (lf 103364830920736) (lf 2072827) (lf 2072827))) (node (node (lf 270353) (lf 14630838362) (lf 270353) (lf 270353)) (node (lf 16980091061) (lf 14630469710) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401054597152) (lf 7231817309306648477710) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178789) (lf 882802289357127728) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253509) (lf 3514795) (lf 1253509) (lf 1253509)) (node (lf 12550791339) (lf 918829986730311726) (lf 12550791339) (lf 12550791339)) (node (lf 963880284776317062) (lf 9372081023002843512934) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941707) (lf 104463537258516) (lf 1941707) (lf 1941707))) (node (node (lf 1812111379) (lf 11678031918) (lf 1812111379) (lf 1812111379)) (node (lf 16174686377) (lf 8855401024664405458996) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192783) (lf 1044959919260631078) (lf 62128917192783) (lf 62128917192783)) (node (lf 974947) (lf 6493974574551758274586) (lf 974947) (lf 974947))) (node (node (lf 12550627467) (lf 1026922978548154426) (lf 12550627467) (lf 12550627467)) (node (lf 828762948696850582) (lf 8855401027962940342330) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584816600607743361050) (lf 999881590043754508) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089087) (lf 972865486348484640) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 16912539772) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 1144039658134208590) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 7010510423617259749390) (lf 1859779) (lf 1859779)) (node (lf 3260721) (lf 855785089639366712) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 999920076172525628) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1026943869269082208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228358177) (lf 138553498501216) (lf 4228358177) (lf 4228358177)) (node (lf 108203214782563297027211302) (lf 7969876223440722624526) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624369291) (lf 3408241) (lf 13624369291) (lf 13624369291)) (node (lf 1062952877965000844) (lf 8855401021365870575662) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 15638012101) (lf 1022438071625023508) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 8117288050842128351254) (lf 16980517101) (lf 16980517101))) (node (node (lf 3691192343) (lf 12080021509) (lf 3691192343) (lf 3691192343)) (node (lf 33538930286613) (lf 112162400469046) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 104460249071678) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566517) (lf 118757591285786) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832377997) (lf 1080976068271767559) (lf 14832377997) (lf 14832377997)) (node (lf 33539064422427) (lf 1135019264605536332) (lf 33539064422427) (lf 33539064422427)) (node (lf 1567320846489067596) (lf 999906878811570188) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3227913) (lf 6789194543922755797030) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3408207) (lf 127556100358206) (lf 172037)) (node (lf 3825541159) (lf 1080990363466727526) (lf 3825541159) (lf 3825541159)) (node (lf 13624713411) (lf 8855446079352376918102) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 5903633724897170210836) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5301723147) (lf 3416479) (lf 5301723147) (lf 5301723147)) (node (lf 105015240155303) (lf 8486322028001467220020) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132727140421) (lf 1022438072027676698) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 828744800177422358) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410071) (lf 1135006071204577332) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025317) (lf 9298194941127789690934) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631447) (lf 124809334456400) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443449529) (lf 8560036935707285307424) (lf 16443449529) (lf 16443449529))) (node (node (lf 4228128791) (lf 131948912164869) (lf 4228128791) (lf 4228128791)) (node (lf 4094124085) (lf 8486511192379956658252) (lf 4094124085) (lf 4094124085)) (node (lf 1144037465621479638) (lf 6493929531958414721038) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277077) (lf 127554489745446) (lf 3277077) (lf 3277077)))) (node (node (node (lf 139271) (lf 3359067) (lf 122060555386960) (lf 139271)) (node (lf 15637815465) (lf 8855247898978539700270) (lf 15637815465) (lf 15637815465)) (node (lf 8412634141899923931268) (lf 9298185957018279116896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007725) (lf 6936768486617095995412) (lf 1007725) (lf 1007725))) (node (node (lf 3288604689) (lf 131950455947269) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 981883680853704756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 1022418281489170468) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192074417) (lf 8560181045397803286550) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563942553) (lf 1135007170581987382) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091763) (lf 1135009369000886330) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509769) (lf 5682236762817187397644) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 999903581618815008) (lf 2072701) (lf 2072701))) (node (node (lf 15100813465) (lf 15301910628) (lf 15100813465) (lf 15100813465)) (node (lf 4228341815) (lf 16107044942) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179297) (lf 999883789201260558) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 990888681219424304) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384593) (lf 3457381) (lf 1384593) (lf 1384593)) (node (lf 11879669925) (lf 9298077843139431333934) (lf 11879669925) (lf 11879669925)) (node (lf 1035945575395639430) (lf 1022438071088152588) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958091) (lf 14899380244) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 1008901983103090734) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 9298140896832749518900) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 1022420481317765168) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 8117288053041151606810) (lf 811059) (lf 811059))) (node (node (lf 120409073868939) (lf 1135009369605242938) (lf 120409073868939) (lf 120409073868939)) (node (lf 3825655861) (lf 8855419042361449857082) (lf 3825655861) (lf 3825655861)) (node (lf 122610379350171) (lf 7231844329804901122060) (lf 122610379350171) (lf 122610379350171)) (node (lf 1720444884832075838) (lf 118757993938976) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10773348921001831055364) (lf 981902375571374166) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4228309039) (lf 1144046255204073550) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076773038304280644) (lf 91268994875406) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 1044936275599687736) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 14899707964) (lf 1204359)) (node (lf 100617059360931) (lf 1080987064797626464) (lf 100617059360931) (lf 100617059360931)) (node (lf 4094107697) (lf 139653278580836) (lf 4094107697) (lf 4094107697)) (node (lf 1071984270166999238) (lf 999907978457432078) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 9887797105876965343236) (lf 3506545) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637904994347) (lf 8855446057362144362542) (lf 34637904994347) (lf 34637904994347)) (node (lf 5302231115) (lf 1022405086409916438) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 6494001593950499291158) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546404981246148614) (lf 963869285229969460) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 1135007169977630774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1044959920871243838) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007221) (lf 14899429402) (lf 2007221) (lf 2007221))) (node (node (lf 14832607381) (lf 1144026463994478597) (lf 14832607381) (lf 14832607381)) (node (lf 94905178124557991190806554) (lf 123158993305676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832853197) (lf 9395896332) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 8560118003799113007142) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3539279) (lf 122058944675908) (lf 1220741)) (node (lf 7046766629) (lf 1135039056419192944) (lf 7046766629) (lf 7046766629)) (node (lf 14161633475) (lf 8855473100950141190230) (lf 14161633475) (lf 14161633475)) (node (lf 15638257865) (lf 82473304375316) (lf 15638257865) (lf 15638257865))) (node (node (lf 783705509597364358) (lf 3539325) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131404458762415) (lf 102266661453876) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132458639373) (lf 1022413883174158368) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 8117414151631694954518) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893717) (lf 918834388602028086) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 112162668904506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917878962176150) (lf 2056272) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16376332472) (lf 7010591498306157215776) (lf 16376332472) (lf 16376332472))) (node (node (lf 4228079631) (lf 139646903238734) (lf 4228079631) (lf 4228079631)) (node (lf 1423205656064114740) (lf 8855464088253328293964) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1843297) (lf 7305586271203111387150) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 999900284157624368) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598057) (lf 3490139) (lf 120960775323736) (lf 598057)) (node (lf 3959808043) (lf 819750794927980590) (lf 3959808043) (lf 3959808043)) (node (lf 1630279) (lf 9371981940512506298464) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 828743700665794580) (lf 909355) (lf 909355))) (node (node (lf 10805715087) (lf 819750798753185838) (lf 10805715087) (lf 10805715087)) (node (lf 7583703081) (lf 1135006070466002996) (lf 7583703081) (lf 7583703081)) (node (lf 44535523106831) (lf 1022438072698765348) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367919587504) (lf 122055857668118) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3959644179) (lf 1144014369970962486) (lf 3959644179) (lf 3959644179)) (node (lf 105015777091735) (lf 123157785346106) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384921) (lf 999877191997177868) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675216444) (lf 8117450185926272122912) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2617548835) (lf 15436144742) (lf 2617548835) (lf 2617548835)) (node (lf 4228309039) (lf 1135024762163740750) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764448) (lf 7010483402019495477262) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359023) (lf 120958090969136) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646761) (lf 3457383) (lf 1646761) (lf 1646761)) (node (lf 12685025445) (lf 1035923578652573742) (lf 12685025445) (lf 12685025445)) (node (lf 5973286983) (lf 1022405085873045518) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 7010456384819777716246) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 1035923580867362862) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 9371954894725486215220) (lf 12282405043) (lf 12282405043)) (node (lf 101553901283135817486237712) (lf 1022420481854636088) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 91269800181786) (lf 2007267) (lf 2007267))) (node (node (lf 12684894363) (lf 1144016568994218042) (lf 12684894363) (lf 12684894363)) (node (lf 3825639449) (lf 9371954898024021098554) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066907) (lf 87970325725196) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204511707326) (lf 14899478560) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 12148056227) (lf 1080981567239487574) (lf 12148056227) (lf 12148056227)) (node (lf 105015911309487) (lf 131955757547606) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132901) (lf 999900281875922958) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178809) (lf 14899675192) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p37403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47fe0ac8080a3fb0ba436182d2a3f704dc0a28524a3f30e748f78570a3ef143421e846ea3eb472c2c486850a2a144c13591f384ce00c2840c3c7210147c6187830d22d545fe3a886c922fd47be406881f10c142d63a886c50efd215e85a8856a38f1cc48e351ed81ce076a424c8ad109147ae437883ca3d3207c40651e78ff621fe44e887ea27b199c89e8808a2731d341f79138a3cb230440191e38e921dcc3798398a3c342e445951df8da60b6416751dd8e9a0f5c89c50cb8e9a0f6c0b391d70736199486551db8a0e15a28ecc74d02ce15b28ebc3db20f547562328d308f23215c0e8879110ce17328e9d1630d09474645b8868906b230c41a51438bd2450a8e7c7270d661dc28e6c0e10181472e33d870b0b11472616c842ca38f04741aa51c588ca184a8b2c86d22c9470e31486d2a383125c04051bf8eaa41c41d89073061a0c3c8b747c5915e1f128ded12100c141c63aa868304e609d483851bb8d321b6a8dcc6ad233946de3568770911f223c33351b58d821df28d9c11d1dd545b63aa870f061a0c3c8b6858aa3631d542c2870f07651e2e3c588b4a35f13a436a51578e9612843499156a35b1c548d5c79111661d728d4c26f0d09469e386830d061e46968b58684a33b1d2c436919d22c9461e8c38848a33f1a9c8cf51a3902610b28d0c269078e467e0588296a33b215c3b887910dce22cc3ad519b9186215a8b2c74b0ada15ac32e91648eef1d243bb51998eaa09d40bb83b0a32f07442e651958d721dda8c9c8b5116e20528c8c5cd216a20d28c7c72b0ee921b63a388c1118a1e443c588b310b2463a3c6c78d10d9463e2b6856b0cb21bac3ad518d81f604ba8c5c11d07ee0844751518990ae1e4444a86d4a30f22b446351858e921d6c8c1c7e923031d2439386b30ee5185e2f48616a2ff100c3bf517d880a1dfa8bdc24d048e181a8bcc5ed0be208a2445c7911116199a42fc78d10bd45de349859322eb1d248b9875b214b22cc3c88857118242928b9c4a30d721d2437386eb0ee242cc2b45171916e21628b7c4ad22db12ac018516b8952129401850b3a16621628b4c097087e040c0185167a292231a8b2c6f10ee1458e2f785f100614586277902aa2bf1ca43b84831913a20c28aec6d322b722d445b8896a2b341dc44a5157918a1e2c42c88c10f2222cc2c9875b0dd615a28aac6ad22a71d243b951518bd61a8479b514f81620a523f4d12b11811e3e3c787e8a29b107c1a7514b8c2a1f8e3f19149915a21f28a3c25f055545161e383aa911b2234333514388ca185a8a0c87f113a212a89fc0e505e544f644e888ea27702c414c513985fa0e6289bc66509c544d612f82fd073d44ce0a681268ee31d243b8513184be0b74155512f8a0e128c2b8512d90ae44ae46188b2a25322743f25127818a030c01280750251449611386c70455448e0798112a243224c3cc511f86161c4407f836c8c3310d423842bb80a6186415d8228a23b010412381e30415446e1af8390868f00ec09f810c867b0cf43818346a233014c12482b7044d445e2868584a22b03e407b8710a2270c041d5511185fe0db2887c70f0a79442e07a843d22153d9e29487109ecb3d947b3847d1edd4436081910b8afe145a7b2c47f09123d92884c03f02a20202879c61b092643ca883c5ed0c3a1a12882c71f068143c602a90f0a207014c13282670451440679b86850ea605e287fc249048e0a4a7adcf5b08fa11ec7ae4f5b9eca120c7ad50f1887611ba835d06b08ea123c2694f378eaa09a43424f2984ca43c2791cf231e6e08cc7944f23847208fc79150f380a643ca87ec0530496020287dc4070d92102a87cc5810d0943de13286a721eb129c34250f3845600bc23945358a6a1c42878c6c705a143be02a8493010143b67c086cf1ee943ae3aa840aa1d317b4873c7510e2143961c890e38e3e0d12870c17b02fe0d1286fc331072143760c7819506891f4645887d0a1b3091c86c50db82aa076a86cc05303c608aa86bc2b721ab014c124822c904f22bc41350d3900a22dc3e450d18e8e433c2b6839b10ae1bb43c888b30ec5433e3a3880310161e443c688b310be15ac2b686eb0cb21d8a866c3f101720712865c6f90add4326134829903160ec2863c74f0d3a1c843b450c58e921cac1fd8778a18742fc3b190c191661e4440188a30732198c37d50bf8caa196c37d8399217b229c4568806a17701d42b250b99186200a85bc74905fa1cac1cf908d0ee5172684e85c8a16b230c43350b38f162312837d06f0b1542c627385cca15f0ddc21550ad86020d12855c74f0d4a0f4c38d8768a15317ac30250a78ea6129c2c450a58e921ae425187710de215a2851c8cd085a20763c7881ca143125439d509f82ce0e7a84ed07710cd426e08e81c2a1331c6c84bc74f0d4a1db284ac7610cb60e62849c451006142463aa82690761423e3a4908ea1131d2484487911166420c402878b118a423e3ba87770dce194c3ae508387361bb4841508d918a422e45b8804a1131d2440188c107361bcc3ba508785f20e62842c4e70b91420e1ce865b0eb9420613483aea0ff0c1c207488d916e223283ec435091e1c7422c507b8e96059c1ce5079902641de46188c0a0eb1e3446550738b121c3c1d850718b1241be2898515006141b62f686c7044a1892835c43b08ed41a624f846509c1) (ReplayFast.packedGroup 6 0xfc02082ff1a7d351e35b872f0422452c15747df91861f7a69fc387068533be1198cee9a6748640304d2b80c248640514977878e25da4c2c03d008209a44c24d1d8d821dfa684c03d00821b7433c829499cb1b0c17486dc99a746d485a852f06ba1d0a657c6bf0c41327685c881298f7156439d4bc38bd62f0a43ec87d115a20e25e1c71d0c8618124c2c3c7053125c60e88f7e868f0d1c01e80430cfe135c4b889849467227443b49719a7e34ac25c8c7a92931d443aa82bd0819214635986128f2f22ac3cb80608f6714043a2cbc300c10d1e1a386fd1466482c32786750dc225c43a28949243e18ec3668d3f19a61ecc39c88510102157c0a68153193a45d4699847d006e32bc0248d09028234fc06c86750dc20ba46a381dd1a3a339411e83190fa301843e881f49a3b342413f8d1ca46b17e43ae923390ea22b445c517588e600bc1748d479a121d44384875504520dbc204841b1a45214607082ed10a2322a68ec4211a2521463a887550372103469147b39a7e1bf490f8cd301b2351c24481430b8e140442188ab10a2154c28c87530ea216f46a943478dfa28cc905864f0cea1b844b887451292487c31d86cd1a7e334c06c92330e7e351c0a185c7068e11d48ba80e10102052c1c58d1c868f34fc6a384890e0e14642a98851109e22ac45888430f66140c1a391750a8203840a58080868f186469584b9096e31ec6a781a1050206746898ce5193a0c6c1a35233a466157c04080e122ea14bc6a952338ea61d4423a917501c202046a985630b6548c615b8228a43f488c679873e8f7b22bc3de4d1d8ea61d443aa85bd081632ac0db8d1ca283158c0404cf382aa487a4a4c68f0c76189c2f3804f00aa252439c8cf322ea4502452c8b7114a1bea8bacd3f1a66137c64551418e0e014402a85411356351c28f8d3299e70144657494980a601443a987510e121bf439f836f129232bc679834b1a1133ce0298cf29293151c4af894912a2250435991750ab2251c2838465228145d64af894b0b2245d23ccc79900c148be914810b245b213c915c8b10f6548a62428554a44f018404e92198f421e5290ac59124291ebe3f888650f5d48562c98b9e8e8b19d43a286e0a413303460b858f174d480e17c82fd157148061a888c70ff322b43fc50d58b5206b2675c719114f22b445386fa970b22ac42847ab915e1eaa505c40b059d1d16905863b0c9e25c451987510eaa1bf4505873f242a1d141c58b8505d210246914b8587ba0f8c58849378e4e1acc2a0845f0ef2459c30947458c9e18ec37e873f242a189c2f387450e0e24dc1769209010243bc1ea80511472150435987272406281249bc64f0c761bf439f92150eaa24dc1c390d519d648045c28a6b16220f9c90c52018ea21d54204920099d71d443aa84091472241c4ad83e719d524de31385e70e8a1c1c3aa82f1010243bc028897b1472241c49b85410d661c9c1f3825f076e0be450289bd07324714910c87f101148563a88a4905d22ef43a88aad18de1d545c580750716485459d840907b233aa8a0c72d0a4645043094a0b8ea230ac905863b0c9e189c4b885f30bce28cc33f86cd141616fc2b185592442489c39487450eaa25ec51c83dd0d66480e3bc92031379489e04080c701ca03846a985d309b211746a78d3f18f6322c6958035097602142418503013e489642087a191621e82910ca051779282e60b920b0e72193c51989ef2446282c6848cd308424884689522382ae487e073808099d7084467549718cea25c490ec6430db528be1db8209126d25c65198675145e25c465dc2550c9e1b72519c67513f7193436d49718cea1b8465d89fb0eaa28cc68983b912e225bc5de4a33997628c45198bbc945f32ec4fd86fd0e7a193c3268d131a121084517520d81560a5a65dc9fb0eaa1bf465d8d13241a1cfc68481570842334a906c643071e48345c083b7160148361c78643240f0ef41dc8ac299771bf439d8b4382b21cf24fdc6fd16861cfc4fd8cbb02ae334a65dc9fb0dfa2d0c39e864d0c9e481c517ccd30cea1b8469f920d01ce0204877804f1a66322c26f89b293f71bf45a1873d0c761934327873f240e19d490f86e11a7e27ec2ac921d197527ee9068565244602048778a2f13f634cc23289b2a447039491185d31aa5488e63d8d3f0cfe353c26c84bb1741488669f86fd0e7a193439f85bf0b8a32ee6a78d530aca06342988cbb035e32ba90fc6fd16861cfc2b18a0b8abe1d4c3a88a0aa43b17146084a0b8b66354a504ca0b1412020290cc2110ea21d542049218a43701840fb87d18fa21e5290cc22d19d5485e84587f6a42b014c86a82290716006487e4b438cea2d0c37047998f32042c44987b6a4271554890c0612242214a5a1d20b0e72351c9038b43034206546a78cd30bca170c6084b43a40e482c90687391a8e34fc16c863b0c9a0dd41da867f0d9a31ec06a8b4308ba484c26c4bc397861e5a909c4b12426066466952138912050c2e385552423140c907c851178722ac4214bbd85e202025a1cc7b1a7e1d4433f875509ae34ac25c8bbd16862f0c1ee92052301483669f867f008600f426b8d2b18f612e44c6520b8cea1b6a904c6810cea43f4040804f05ad43ae3a890ea8fa722ac3e952078e0a19d437e86430dba09fc3035205a0f210a2901c8c910fe4712900c3dd1a45)) (q (ReplayFast.packedGroup 6 0xdca48fcde11d2206ec779490f9dee3a5c0dd8de4921b17a435b872f121922d68e888b4921b084430a48e18e8e44aa46ec7150d1e1d763a3875c896b17b43f24033a47200ca031cf8f1cd20c647f6403393d6010c5e183470066261425a8062900b1fe445c40638bda018c2038d1d124e4514690406380de01b400a80631a7e24ac46d890f129e1a3c38a83d9127246d405f891f11ba076a25ac8ef13d60ef44c280330bda010c5e18041068e201468e88e1147625f41ec8cdb1a2a28d42fa84b491c30f9c6904805806619f4020803d130a27ac1de829505b21c5c3a38043178600fc1ea8c9b19c60c642148815116e22d4402875d10061a3c4b748c1807e01046488cd9063233fa3b9c03d00820a62019c9eb00862f0c1a38033121a26143b78063003201c48a2894f1a7e089c20487e51f5a1dcc47c88e111fa1a3c38a83b923051dce3b983b912e6084449e47738d761d1c491872b04221dcc51688c10d1e46b24a7d1450e8e24ac46d890f0d1e1c5435d83b923c925361e0803f008224be38f90ac9247253438a894e921b243403180710032248c11387e500862f0c4fc892780c601c400c82270082010c4ae8909146a28ec204897d07be179c35b872f04223e9c7c183b904be17d48ee92210c29243649189bf1a3a00fc020890d124e236a486c06300e2006411387e500862f0c01f8041121a249c495892f0bce0f5436086db0dc2244c31382d90172351a486c03f0082249c48649bf807e010449c89278e3e48ea491c043178634fc49589390d1e1c548da8d1d0c660f5449189bf123d248e3608063003601cc31d86210c3e334c237491f921e0ee400a806d00c602fc46d8747003201c411488dd124e07443ae8de9116a22dc40a8f39054610b246ec92f121e005c00a8063003601cc2d685af124605e4239891f1226059c05c84651ba100ce4f580431786018c00c80710066089c3f28a1711ba34226c2d079085534263b7806f062601c41c884090e2e0ef48a2894f06ee3fc246ec06f062601c41c88717077a342447c88dd11fa1a3c1f191829a130ef438b83e7129e0ddc1e38fec929f25344a7868f2305285e0318071003200cc11387e500de0c4c1c88347130a27e44ae8409121228ec1ef8f9c93f3101c68e488584be47723afc7470ebd200e12f90868fcb18ec6574033862627ac3a38043178600cc4428985100623e44b79207228a1f92401c1cb13d61a3c38b8747007a01041de914524821d7445988b5118622dc4018815085a0b6414a887704b6421c4b94885868e00cc4df80431786221451a49bf8c6626fa442c3470066261444289bf80de01b401f803d002e005400d8043236a1b040ed85ad0dc217540bc84dd035612bc4d8c2790d0922164f583bd130a1a3c38b8747121225f412f82f907b246aa019c9eb0e8e010c5e18347006623e41de8885146a0f9c3f2898512dd1f9635d80431786097c17c83991012203444e881f0fca23348c08a2d0c7632bc4b6c877041a0b641554885877a1d1c01f8041236a347431983d512de097c17c839910062034461881f102621844428a1703a2392c21583191e552216037806d00e201cc2d685af141227e44d88167225d21de31d86bf0db918ce2008d1c806727ac4b68985137e451434785e70e2e1d1c01f803d0066010402186cd077a49047958f931ca636143ae813b01a222ec45a889d116e21dc40a85f90c4e121c68482d908520df43198885111222ac43287a30f3602740018060937f27ac4b689f3077a1a3c2f387170e8e26fc3139234937f1b0436d496d93d60d1c4b68d1d0d1e1c5c3a383bd227a39c44df863b147623f44b983e70d76479612f912b8eba44ac8f249bf877a1d1c02189bf228a491a4dfcd0905b23474484897d07b226fa923d0370bea408a41dc89d107544f61de8d1d0d1e1c5c738913d2483460c8a2c3e707ba238289ec3bd0d1e179c3a3890912fa0f649204e71860e09a48a249a187d2460a4b6c9eb0d1e1c5c3a383d51ce218ec4b688fd077a2614924897292db39c431383d513d61a3c38b8347077a460c4c284b5236a1b044d0896d04f21b824b6c01500da018c05f86c1077a189c1ea81f30d1e179c38b8747007e00f40198041052a1a1416c913d034a16343b188bb116622d444e88c3116e21dc40188150bee492c926896d1ad636bc7258e7301a212e402381d3090634aa4b6d24705f225b2926c3bd063210a2925c575002a006c2d184aea48f25b447a825f073144f600b80150b0205e24d0c03f007a005c00a81ad034621c62bb8178896b1a3c2f387170e8e00f4021897d227a242412f82f90732127440188c310e222cc2fb87630b1a12d426d89a09ce327ac73885f51a120b641ea868f007e0ef438b8747248e39e2924c25f05f246ae1cc91ab100539c668482d907aa1a3c01f8043077a1c5c3a38e71248f1d7418c9245917e207421449bf92fa28ec484825f05f20e646578809041a22744df87e50d7a0aaa8c1c74723061d72920c03d008644f424e89bf09ae4902921c52b0e21490624f89a0a27b25f4484825f05f20e6435b913ca47f0c443884d3f8e3e34fa7cec21106ee3e7291ed1e7246d48ee18083c3068948e601e804105d2099414a523785ee0ddc1a752198cf21b82905c25f05f244f41cc5175a25220228a5c4891a6542f685e86fa9a7f) (q (ReplayFast.packedGroup 6 0x149a935c2d305aa09b411545238a46212442d526984721e5a933c26f0755499692d856ca4c70fd440691f6a4c3023c0624dab9b563f8292fc209067d4976766851f205d496e8968762a4b3168c2f25257823e1ef43c4525584ca1a12929c5a5212d494604791cca49f023c06048a38b1e1284451524d8d921df2925c58f238949263648782a48f1c8434e9238a48307447bd523b8d421a1291cc5a10ecd48d62ca92318d261d6a457c4e7115d48be349859323b644b43ad5221907621728fcc1b10b9947d635185a70ecd476e2838593238b12842b445998b32160a8c7cf1f035e3baa8c2cde9036e371a8bec1d10b9544ee12b8650a26b128c2b4512b81f6049a893c6930b2a461288dc5ab0a1a160a886c68f0ec5442e12f839ea1bf06d47bf50c981c2030a861c43508e51e163c28788926f1d2449b47b3809a1eca695c0351a5542fe3a991f4a16f1d348fc509f8eaa432284ac7472185420e3a39094a0e7013c895506f8ea641ba32bc657217d41ae3a390828c0b17ac3024d478bd2351a834c72d238928be1dc8a2e99e7015483548c38eaa41ca45bc74d213d22c61f790b6915f1ad4834483d8bd220f2319c7510c6522b63a8917c90071d3440148518bd22142455c053246122a612a8cf291471d2c8ed489d8296446a44dc051224d224e353913a91230fac89a488f8e92463a444c5292215221e294910c90f3094486f439d8e9a0e722fbc5e70bed042601b81088c2717a430941fb807207ea0fbc03903ed07e601c81f883eb00e40fa444980761122223c03b088d112e01d844a814300d4050409d806a027204fc035013d028e01a80a2823f012408f40bb808e02ea10ac04b0429085e02582168427012c109421980960862086c0370219113601d844c83fb00e40fe410b806e042a233c04d08cd11a602684688eeb1d243ba46158bd21852416c8b7105921ce45b88728f37230c3cd486f918621e23fac8c30fe91f1e46187c69047224c41147d591261f523d2c8930f49211644988868fdf224c3f748219126211240fc8ab10411f0645587c08f6b22ac3da47fd903e1ff23e6c81f0f992136437884c906721bc41947cb90de1f2a43ac89d111d219644e889a8fe722b43f94863915a21d2408c81110c52096408882490ab204442a48479022211a414c81110511fc643288888fb721943f847d990ca1f6a3ebc8650fad1e1e45887868f0b22bc3c2479d915e1f6237dc8a90df51e6e45186fa8ccf224433340618f3a01823cac79b00c11e4e3ca80608f131e4c03040138f12004a3c3c787002547f60f785fc901b203440f88cd22a547de1fa816707361be43a4839d0cca1bcc32f915323cb231442cc8b710b215c28cac74923290e663a68398873f1d341cf439b8e9a0e6a3adc7470eb51d8e3a387628ec31d1c3b0456d8e9615b22b8c74b0ae115a63a585688ad71d2c2b5456f8e9615ba2fcc5e70bf117ee2f385fa8bfb179c2fe4ef380aa3bca738c04f1ce144ce02891329a3b1d4468e51cd809e4732657c5ed195d468635391a0868f1d3c1a351d180aa47da840c7552101472e13291fca36b1d448da42bb84920aea892c053224945ee2f5917aa24700fc891461980aa18628c6c051231946b635c915ea22f1d4c88b51138eaa444a879c24d21e5089e02982268453014c114422b80a608aa117c053045d11ce02a847288ef015423b447180aa11c2237c05508dd11d602a84748f031d443c0477f8ea21dfa3bec7510ef91e0e3a88782845b014c11645878ea6161a2c2c7530b090ece3aa83b28b171d4c2c545838ea6160a2c4c7530b1107b62f881ec888317bc22040c5809e0312312c5ed0c4904a6028812882570144095412f80a204ba096c0510259030e02780c2817f013c05f40c1809e0302089c03f0225049e02881268c0f17ac303460b8bd6182a311c5ed0c4518862f686208c3f17b430f420b8082082a22bc04308ad1156021845488b7010c22d44598086116222ec04308b90eae3aa83aa875b1d541d643af8eaa0eba1d8c755076118262f586088c1b17ac306476d8e9e1db23b5c74f0ed51da63a787688ecf1d3c3b34e6d8e8e39b2629c74718a5253e020894e97871a545e151ab8d3648e28bcc753239545160299178a0fb010c83e47858f0a004a8a0c5d70ac944f68ba82b08f6711f43d9512f836237ea895c0bf012242b60498684a10f3bfc79c81b11bed41e671a81b11e4141d623985ef087a1c42814c711020a3e0a812c67d04ea09cc3888fa78a1e14440184f9d9e9e403c2e390149f0719f47c14f93827e00ec9174f838cf602648b14f519e9e3fb42128fc89def00b401284ae907b1acc30a47798e921ae4271877920ea20f2779c43b08e13a4637f873a9ce3024c06047e58bda08943f24e6d8e961d345bc4e6b8e3a17ac303873d04a225ca729c71d0c861cea629c74b0e92314a6f0c0550a85319e2f385e918cd374624f84e709c536ae7ff84251efd345639387291881342670982a31f5925be1c5896e99b70e2c091836e8c0b1c74850860499a71c0439f4a358d761acc5544a2d84d20f1c0be8296942f17944fcc561228126fe0a6814b0e7d261638189738e761cf40ac839092df0e24040495d8c9e0e2439e494f80d20084105493d9b5639b426f8e6a9257384481484df2049249e7a88ddf09be3d4a491c05100a6) (ReplayFast.packedGroup 6 0x4e061d786790efd083e107938124e54e163d287b6a7030f4c107535785f20edc1cd534d80ea0bca9a3c3ff04de0eca987c43d0a2d2e268de8b88a3af0474398939a9713214c2a84b838e361cea510c3cb24e51bee38d876886a70c1c1ff8a20841f309c2c6820f269a218442f91e9117a0d4c50e8b890df61bb45a2c167270128761f493908df70ee49ab91d686a71bec107934d10be22f443091e910b621243fc85d30b1a16bc1a98b29115a168c50e8693268e1d6c376938116c928765a2938514e90d4e1f0933b16de2d54283811d0e62149c22f846517061b14312820d238e0d4c50e930e841f16349c9820f060e30a49d1c3e92722217c9cf9164a7431a4c3b0420f8df6159c594820f07c21cac3ba91570b462e929c9c5670ede4cdc107537781f604a2980c30708024e5237dcc270df64ddc9a646fba6ee1bec183930127264e7e0ae92eea73b1bc432e8568a72716348b28c28a6031bec2009301060e057413483b2a6034ddc2c693008df7159c37d53778ace4e4c9bb539b86ee0bdc1a84a2184de2884933533b87c2059c99d5399870e4d8a9cbc307272b09a41e383aaa7271dbc2dc5391919622f49c7c7770eea194c9c6c6e70eb54e2e0b383db26f54e2608e8350a70f074484d538587724e0e12f91d6a7030ee41ed9304a6ff2d542738b44a6fb10043bf53798cf20eca9bbcc2926ee4de29bdc3b920d54de69a388610f9a4de44568b65182a2f5c54781d121994de62c68b2907c2309c5b2933b87724cea9bbc567266e083c6135375860e1c4295ec54725794d6638f9358a6d7218442f91e911964daa9b9c3fb111d4dc6332839ea69b16349a6536f87fa1dd29b6c16726d70fd43bb87750cbe1bcc1cf536987fa4d929b3c3bb10054d9635d8776a6c70bfc88253618e461da2456c6c911594d7e38d873ea6bb0c24114535b87e2097c45b5359870e1cfa9abc65b0ec54d5617f8387067d4d4e1328296a6a30994169534f81a2028a9a6d301268f059c5b2533788020c1c99b877ea67f1b242018782841f083c614532584120d1284fc3c306024b5499246fb8b72083e2c68b29041e174c2d785a307c24c2c98f856910b6217c3fc88bd0df62b443ad8713267e4d3237dc8bd0e8e0bdc1de87170ec6195434993470df52b463498ad107860c0484f534d8dce1bb41a8811d17fd427e34386930d1e2efc104909ea6970f0c889534995a2139c56e532587864c928d3c301204a444a107cb2907c2469c10753478e622eb2857c3bd215d4d1691a875f077a2b428d3c5a902ba1d544f189e7078e09a4353908107621dec8d35343849e0bca9a0c4a30d7a139299fc3750e7d28860c683b2841f2ca42c6820f0b5128761ba89b78e3e1cfa107c4b122fe4c0442e9129107626dc0e881cf039a288450e8be7153e128c05c86bd2612139423e850310861e5c16d820f055d26de98089b7267d4c062b684a317ad26de430919b0f9a207443381c3038a17342e58049022e122406789b726022a3a4dbc4b1136e13fc8d0884305b21e5c1bc842ea67f2f9c9808a9e874b0e94388532b85fa0fb4995525f8e4a497a99ec75b0fd21dd299dc2fd26094ce681283b0a2f71c748bd53378cf20ecc0c683aaa66b02e46a353338e2e2ba2998c1150376150422f84e4a65f1ae4862530f85fa4c3a92dc69324b530fe3978731187d4cb60a38126a657218442f91e9119622dc32f90c4a653082430353278e5e084448691e7a3ce0d3a992c30107594c8e1f68b88a64321b43ba531f894612845ca530187ee4c0298ec4cf0d094c6e0b3839f0cca476298cc7170ebd4c5e05c86bd05591e6e3cd88b2a62b0bf48e3531384223eb2988c0b90d7a3742987c2f715894c363418296a617141c5ff5309894602e435e84e2a60f0bf41cd5305a19e0e6a981c14d025929a61fb83ed14d14c0625180b90ada4bfe0e287cd10c14bf6125822ca5f71c0c3bf86790755474e0bb81750752474a97cc17308154bde3328570a5eb44b42b652f386020d02978c3e923294bbe1e39090a5db052409352dd8d72465427392dd1ba14bae10492e98d421832973c69f08b14b960b991bea5c7129c96052e18eea42742e552df84d20eaa96ec1b90b994b6e253859f0b114b661808710a5af1d7c45a85caa5ab0ec4137840e8e8b1d1427f52d390be232c3ba52d1918a1e2c3ad52cf8d1e1c543ad52cd8b4e1db2965c09101894b261349112a58f07fc1494599894e1662962c43908a94b0e362877ca5831a9c05884d8a57f0fa43ba5187a30e149295ec6270e754aee313845f0c3d45ee31c917aa56702e4709517b8c3e188c33486c722f64acc11352b98fd21d7295bc6c70c3d4ad60b98588a567078c30352b185f20eec95652af886a11ba956c75d255747841cd52a98c7e1cec953c6c50922126430f52a583b21792951c3e90eed4a860d78ecca53f0e84205529d8b4a1d9a94dcf751eda137c6f45299849a089a94bc8bd0eb54a560a88390a52716742ed5291a2e215a2947c71f07214a36223928b904a0182944c69d250f1c843b352858922124c39d44538d3e114c8545283914a2312940c08f017d49fe07d927d8296049a93dc71b23e949e63528766a4ef0964328527582e60c0484852738e3649c63528768a4df0f0c1d8526d84aa0e42426c4a30a0e21ec440917123d621342b884e50376)))) (q (q (ReplayFast.packedGroup 6 0x10d422c461d809a388430e853b1c65208e41188528c3b0d9c0258df7009a38848798e3513b201f403f812b0056187411549d9809a38840258df721e638d40978367009a3884016802b08e618760268e21009637dc30e871f20fa1c74a5d8e1b1bda17d44ec4367809637dc0268e2119163224a5e814d0a661244a21805106ce0d8439e861b20e952f6a5e8de90292322c64494c3298b510409354c3a97a37a40a4804b1bee01347108c8b19120da41b38361223e14e409454bd809637dca5e836906c2384c20d8e00a97b01347108c89297a322ca20812f0a7314e438854bd809637dca61804d1c420d9c0f494bd0455530e124824b298337ec2128e00a97f092c11554bd8c361cea3ebc7d7024d448e0a39122a977082c88e82530c4152e6186827307554a6631292990c3d52de27c84ef14dd52d634f84510c1952ce3538298a963039426b51bf82e6167c8df54af81be4a028b6c70f22d909d6341827304ea41baa56c5070ae152ae3959152a95300ac10554a78d7e18ec36d54a58d2e0f161e29360a4b7476c2c9925aa93b4ae43b846e58a0e5272371c6e50cd21b8a834c5e920d1528e0a48128a9431c3c2b9857f20e20ecaa4fd12d0add52762c8949b8eb644b489a51f989de128c357868b0b221d6c45d88b3117a20ec8cd878d09c647e42b6462d847e18b2a4cc5b10f05525e79d8f5308323d02a4ac11d1dc1524e0a5812ca92322ec43286d0a2db162c256916ca91f143429e548d8f161d72a45c6a1052d522624f84e0a90f059c74454858b56445aa41c3e322a516662d58598a903090c069809d0fd70b8c3d087eaa8ff0c1c1d5547d8c6e1afc36d50a188ba125c850547b8b5a1df2a3cc49708b951de24b8456a8eb20ec2705473823a3a22292c6ed0dce1bac38987f910920d4429283750a8e1cfaa38cc9d085151be3a8946d85fe1c42a35c6ad0d1a13e436854698c4e0b64369546783c6089aa32c2530ca1518e1fd909aa8c3047474d545f84121a84149545d860a043c1a0545b822a0db2a2cc3872221515e38b83bb0eb947f622191fca8ab1844832545382a61592a28c50d25b54ca63509328a34f1d548d3544fa2b21b42a26d449029a04a4899852d06ca511aa25c64f00660202a24c0fd01fe511e3998710a88b0a9c10941f5863207d2a21c12b288303fc07e8710a87f1b1c167543d8cd219dc26b44dd8c4a194226ac4dd0cde1352a1dc30306120e42a1cc30d04e60ec2a1bc47b0866042ca098446a86b184410a54338d42181a3eec8290fb950c601a80d50f1150be0688035009203b43cc542d8ce21a0c26c542b866a044aa14c7250c19509e02680491da9509636287828fb71e543ed82e296270f9c1ec83df16251eb63d689708c5f171c830462d809600e40ef862d042a1e743e787890c5e07daa11c447104b20943d4542185e6506e03f807b0ac94d3603d934c8f5b506c06380e701c6037c82d84ef09f238cc7f08da705ba02143d6541b8b7e506ca0fc15703b5506e92686cd283a3f8416e941aa83b0bcc12a82570e8550562df9414a837416c2778a78a5c7167c9715419892611d2a0bc6690cee136292ac6a724a9505603e81daa82720943dd5411a172204c215540f852650360ca8294a4371b3c833462d807218b4314921aa817093c14c515d8d164572a04c07f05e5464e8579193280f1a2c38b9405877a1d72a01c2ff06d5500636382250c414ffe4328818a7fb1a94391c7230ed94fee11e8039009204dc8de53f98d4e136a9fbc45d08aa1594011864b13f11f063e0811ea7eb040438853f381da042a3f6c7b50fd94fc60f2820aa7df180410553ed8212001c04e53eb8e3a181a9f4c35b0e211f5e1b387108f4f1f5c3d353e7a70a042a9f2c60308b14f8e077810a8f5b4f743d6809ea7c348ac08547b98fae1ee29efc435218618e422c47ad8f421eb29eec08501754f6e04580dd01814f66386836ea3c71d349ec8875101223248f153d98dde1bdc9ebd15327ab42341cc53d384d24bbc1e38301061a0a5c14c93d1849e082a8aed15d0eb54f3e17b837706394c862c89320a79b039c86d51c1808647029e5c60308b94f262d192c0a78f304c2c88c08a78b143429f53c38a0e30329e0c6f30731252607082bd129241ca9dfc35f02591fc63ca87f10c694ef60828030a777097c1565345811602fa861c48f2185434e0ef81f497ef20740e8842e978f0d7415b92fc95a30fc412f90cd21a60e72107c20f0b3a305410785a117ee167c2bb858d23222b445e38bf50d72139c1f481d126671ddc84ed09d0b992b462c69333268a0d4c59483fb0e56223c99e88c515a24e4e3c583bd0ebd4d169d988c50f164d128c8c30125dd2fde107859f0b4246442c68c71179207449c9878d0b9a139c5fb53b98c4e1d0a9bac75526e94ede13483aea76b137c2935347860e4d1a9d9d36925e22a029d8c14902594ebe06f80c28f7f042491587be9bbf06ec6ef53a78fe60c7a107c20f1815464610791910b5a302a8ebc3e123ad46469d3859f0aee16348408403182a07445eb8ba523222a3a5d6c4e717594eb61ba842aa74f083c62293a717c14eae9cb8b28a75309bc9a553a783a216348bf8a9b01724e9c5d8919189ce464498853a7878e09a48d08893049e0bcc07380e11bd14e9611f91bca727163450e8c28a6f30c1c200937926f9) (q (ReplayFast.packedGroup 6 0xba45e895b3151246544649129262d4d8634389d313a24d8457283b705f254f41e98c170d1e304430295c0a3e702c42f584a7217e136c342816d02e211448f9547187b251c4a8655b785d24d4aa9ec6872b8a4d8457295b7183256fc60b868f1822274c4e886058d82190c38e953d0c0a1cf473582f112dd57162c695c5182e1a4c5cf859f180a4d8457282f9168957162d38b9f0d22431c6085361879a570c60b868726c1570e1e689d313a21a3c3498c11296a2e7aadbc2f9076e56daae0d5b7183156fe1e9876aab7b47a445f875eab7742e41cc44538c8a114aa5ac7250412224ca5a826b04ce00c4182810f068956e61e79360ab6f0f7432986870cb60e64ad888090e561c9c8948b25182612d43f2820d15120aac16c8876ab6b553430f55b387aa0f8c1d58307164956c6329865b27ad56be158866509c9562e8f4958aaac3190c83e51ff84aa47fa411c35d2231153e2e088228a971154ab0845880bb152c02e854e904b035425c844d104a028aad6c51f01e2047aad5c04902721e5aad4c05f00b6028c4128448a15b09c416490ac8a8715642a153cb892e4f2aad3c60304155696077813f0215568e0a28796ab431a6c36f4447828a1552002c03b103e1e5c0028446ab3f0384940559d80461152acdc6690cf20a4aaccc097012a1a1290bc3030061130634984a10b2613021aac2fd06aa485c1cc4823890612dc4118446a5b31d5496c47238b4e1c8aacbd2ef1e6e56560b7816b22c5564e0709072ab23456c36a42d585ba1b4a166c2d50cf20b32156c6b10559563e2f486ab1115563631c94008e431a74390558b919a1ddaac4c8c521164c1aac3c5870b1214342dd557d829255f409485150b054b9e97384d8ab0b22ec51985fcab070c1c9335581aaf20712abfc0df249d55f60a494f526ee1622abdc50d0b62160aa31d37328c655e63e588caaaef1c0c1b655758d16515aab9c26b013155c612f88b0a7e704cc9f9556fa9ea1c42ab6c53b025155ae0a5835f024d55a63d09544a7eb040c9fa55678976558e0429562aacb01ec03b81daaac7032404f55618d3e181aaafc03b090646f2aaec4910101556e39b9114a28312440ab852f228155663d1809f2a1f12c422a4d33810e0354699951285371264a874291852219c414d427d84fa1a12a87c1572a1d555e015822706161c429f0c55127c2213a411c8230a9955561159553a24a187aaa8c02d08dd553e24b84588c3b187410546018e3e1802aa6c435091e1152aa5c4950ac9544e06a9512aa93035425d809eaa8f035425d9545810e027aaa1c1572a83037c0ed553f84960e42a9ec6430d2a1b72a9dd44102510d961b28710aa731244237553781e604a2a9ac3570e2154ce12990eeaa631c7c1808f66aa5f005c00f8080aa5b0794188552b802a00740404337866e0c9c3885529897e027aa93c07500ee0d5c1928390aa4b5104a805523886e115aa90c26526990ce6193820a8653044c19483390e211ece11e8039028203643d9551f82764f8aa8ec5312a214f9624b93e4aa370da488c4799806e1e62a8cc037027e12243cc5517886618442335515810a544e25c809ea9a71a6ca695511829a4ddaa87c03d01c60202a86c3b72a170f6440155098e560f8c1bb920522a5541e1e793fca42b10e422d5209a42a482460285951739485690a92088f4f16a40c690c6856b0ad41608684814302843d390d2aa0b03bc18c8108aa07124c30d8ef28c03180488e5501829a14c409447d183be012c3e854ff8096120430887950fb2085aa7ec02f0056116403e8112a9f701e403b845929f300bc10554f781de48b609f810b245a1532a7ac53701fe04a2a79c0fb226553c623a847700f200a405f50bb80f242ea0fcc23303be07e2957c48f255d53be15c8229004e02faa76c03b090a46f267bc87310f533d667a8cf7084a33fa67ac421084633d2a72c67d29c953ae1c38d0499af014402993d8991f013c03282d705e532366468cd719fe0c6c64754e58532336414b4d3b87a61a9437f87689a4f12e406a80a29a4b0c5c09e810899df349469384831a753386a728cef19c153a618d90d2a68b03749a254e7810e027266cc5eb0be24f42646ccd919220c546464cd9862e0c6466c54e5847e08e466a4cdd807600e466e4d258916121c69254e383be1f42407c7b5101d5386a6f8792a7db1e5c3c987a324564fb2a6fd22b0219325601b803b1929537615e82f29a870cd46824ccd999a34e42e38d42a9b703bc7c94d058bd617c4a634ca5809a01246524cc9a9b6332c6828cc8a9b7536c2e385c51a81536e69b85c31a695366332856ea9af17ac2f8825304155356283856aa9a70bc437054d18bd617bc22c54cf8bd617b493b913b298548f639783df121a084491e54cd9a8a34f42e38cd09a0b17046634c9999c2326418c8d049a0717ac2f68c1f185218a46124cf98bd617b403580690ca1288e6658d03084a33e250cc5eb0bda286c50c86291445532e0ac808104aa094414a54c984520dba942c6ff2509531e128820aa9873344683842519f552f61248228a97709641c853298bd617b4890c07d00f61942390c7210ed943ce0b8816d006141f6392932886cf01241b38dc693b344842a6461d8d4242a21b3c3670e3e448c6d7804b1bee18741b08e0106ce012c6fb891b063237b438e911c90a7) (ReplayFast.packedGroup 6 0x5cc137926ead3b129c9e440138026084ab4dc1250a220412b4cc63728015a5e361840ea183103c9ca465787721d1c1eb82fd0e62195c860875ca2df45bcb4ac67b0e215a4e24689d8ad231c7c180902524dd45be181916ead1f0f3492f568da42e1c42b45c6a701624f3c21481ef05b20a529e2c55927895a2638f83870e8111262fa8448a76b047439893b5039149be180926ead0f122c3cb417582ea15fc8b193749d7f047475f53898e624e22b42c37708515a0e24f8874ad031af443a4b1d8d5e2c72b3fc05300aa1892b3ec683052923e630488f8aca30b7435896612ca24eeab3dc07f045159e60b99190acef0f9498b5225a44a13f2b3ac3c72b8559ce0f1836eace3078c114566f8786570a304c6a10c1159b62ce8173290959ae0778108acd313a455e566782ce0f6c9ab523f8d5e1b4a009c7d9002509c6016802f247d09b6138826d0061599625684ab242e00c40ff833ea6ab1c7c9aa5663852a12949f2566187b2097c1ce565f90fe41a2b2ec3cd016250b48cf565b87ae4c1ab2cc4af0d09595e2868710a91f16aca47455ba33642e4865415b8ab6056ab2ac1af0855594e1858030aca306c4216564b8d5e592ab27c45909a95936112836e8e471a8c391564b89d21b422b7c8070ade198445347e388165822155c2ab0fc61852b24c5a30162505ab23c62720f9577618195dcac8b1b14310564381ea044a331c74d10b6218445391e90cc60e7ab20c49508a958fe0b390b6ac7b11944269068ac4352d4b1055dd84ce5772b1dc66f0d060a62b1cc4392c69133613296210d4e09942f5913904121332b10c5eb0d4244e4b109634ac6f4f6c0d45603ac0605e2b19c041007a0a42a14c17901ea06b23c1c6c9080a1e0a303d4292c66181ab1ad13920fa58ce24b845497831a343448bc0ac6300b40bc562fa7ea05e2535c3db07ca29aa992c725264943d634c90f4a0ff420483f92eeac5b060c14c562b83fe0a62b14c183066a0a42b13c0fb2ad52ce659c82dd14c5589621092c99d8206d47024dff9e8637fc75c480f8b4602c40d643bf901e0efa8d7c3c12591424e35791ae9fcb100c13783ae84eb09d48b683b09f771c948494f3f9fca3eec2118f3eac4755ac09381110681588621b8684ac3f19a433b84d2ac3b10dc22d561b892a1162b0cc6b10da53d2e31c86209c07380c7a581b51d7d424e34f90a92126181aac1c3ff2b05585e21b8454a5ab4b541d6561580c2211c27e56138b3a5212b08c6070c16123c21a869f08a9583e0a98112ac1b092c114486f90de2252b05c14d025150fe112943ea36346c43418586ac130b3c8e682d6ac0f00a4060560589aa1364021916aac0700a428b50938406424ab00c3e329554a468af850725222312affc88b112957f634d86e0869f097c17e8211069e0aacafdd1290ff54b1e13392c6843f0bfc0ff821eabf3052c09455f7abee0f741eb8b2cabef2da41f18b0cabeb49840628091076157ce7a78f070362381aaf8c5af249957be36182e90d361b74149862703de579aaf6c72b20ee42e48a9865f23b9087e136821f03d943c6a00906d092647448788588abd7237445990b920ee1c5434792ad073a1bccaf4c65f22a5579e34787150bf145be387830522de162aaf2c59d2bc50b5635882d4abc7577c87985850b0e1454af0c4ad0061577e28984ab0b054fe625380b127f14bd6250859325ea4b3a94cc02f087a4a62aeec1ff03d95756aea875cabb71a6caecc26905254b469be867925a1575e1dc825f11ba57568f091dca3bf1b1ca0082250c4e477aae9c3b90eba22cc85c83dd0e56477432f92b8ab7722cc32f95baa1ff09a434d90feaba309a4a3f496d92da12d2ae7c2650d361a12ae6c1670eee1dd432f865d0de242daae5c49308dd470e16e91c2ab931adc31482d4ab8f1d74ae2c7e926e5570e2ce92e4ab031aec05c958122a516662868598a9670c1c1d853d18d4e52cc9e88296a4cb12842c99264a5734ae48a95367a8ae47849b355c18c522432ad9c30725dd512e326944aa7ef12549fb53398eaa4ce28e9c75523a524de2f48936a8e319fca3852878d164a1a9f0c13f27c1028611980a0a9ff08e4a7f432982a20ca2647c069191d40963aa9024a0eb015483a480d8e562032a5ac3cd29692096241882485ab1a2c16a55318eaa54c2aabd1452aad50be09a942ea5331b1494c54ab8d5a52aaad6c1392b59111e2468446aa0b04f4a825517890e545aa8ac0cf2a2953a611994e8a9df0384a774cbb8d3632eaad3c13b021550d611c943483eb08f40fa53df892e4f7aa9ec2532b4d1c8e1e88722a7df094c9f7433984a20ce2a9bc1472a6d434e11990d2a9cb19aca72542b82a250aaa01c387280541a635a9068a8fb1a54a3e53dd81924f729dfc14b277d20f6393883c90a31c9c42848ab849222aa448c74d1121221e21c8886a8cf091ca334367808e0d9a429c48f10a54bae24a94d0a2731c9497543478cda0d1a30cc48f0c3120361f7880d227151c69fa809702f14d861db82dd28e137fe0da8dfea48b0ef416e9245280d4b46200947ea50f4b44a555217860a485a8f8d16b23e205ac1d846058d0e181460a86890d1a1a2c6088b9f250e305a266d255099a0a52943c5a7250d18169b08b5f078e09a4343865b13a627445108c170d1e1a4cae18c11173e18148d08c1905b2))) (q (ReplayFast.packedGroup 6 0x198e33185708f7f03b409987beabd70f74af557d58d5a1dda6a3c6291a8d5f4e3149068ac7b1cb4b1e515ba2b648c2bbac6292ee95f46b2f885cadcb1cacb7257cf877247dabe3c6a72f8d5f36430885f23d25f2e45e938aa5af07441dc92d6af931b6434257c7ac925ad2be2c04d0096185abe1c5a301625e063539780af831b04a3d51198d3246a2435d11910d5516ea2d81c2af7f22ec43282d4af7b141c0b38570af77190c37157b98d824872bdbc71b25394b860e883e925c15ed62d29782a7e706e47174473892211ca858c1d121614e4616e9092a643163c8ab93910eea217c378924aa3f31c5c8fc521d8d2a487294bc7150eb622d42e6520d8d3648328b2d38527e5456e8ad96aa90db21b48b293210eee217c3738653252d5ece0478178af63137c77057af8d5a4a4291cc6970e3648e2bd6c591259d5eae16e842caf531ab495157a786ee4912bd2c83b09c9538e11994e2af471cdc2968710af430c3c1d95779883a3fc2b61d7790b425b0ab75c85f2dd55e7e2839134af3b579c91992ceaf371974309579990ca2022bcbc6990dc15e560768798af230ee4bc8545f84ca0ba41e6945eaf27128443a46578a0e195abc8d08b0f16477432d875ca3ef0fd48fb4cbb85de32ea8d4c755235111262438448a1ef1d4c87b50f58ea643d2bc7c7292e99185e3938616a78b16ac9e24bc18d162f0219cc1e506715de62d083cb02e60ec4381977911851f4601c87d0af1b12842c784c4af1704ec3cc531195322aa42328a82a23320ec988459b8b5a166cbc391192f1319dca3d57878cd251ea266c6c305d21332bc2c5af0ef95d5e24f84e90d5e138c27080b5016e5d5abc1c6a52b7d5e0626c84d5282e1294aa791baaeff16bcbbec77d21f61e02b08d4672c215dee1f6839eaef319bc3b657778d5e13bc36857758d561b423f3d1eb0fcd443e3a887110a8a443c0a694c48adf0fb42b757738d360ba437057718b5e46d2bb7c25f0731424e3469092a5570ee4955875eaedb0edc18e576b886a115a9b8d08b22e24dc2672c69b19c95da637a924aaecf13bc36a57658d5a1b42a44c4e7291151a683e946928bd5d8e149829703fe00c4b7d808d0b114dc69b88570ad071a4cb415761823a36eabafc67709b52e4e27784f917255d7627c8acaadbf5b7cba6575b823a30d2995d32b0ad95d6635295b8ab9b0f3452c51f7a3ee4234ae6575788c21e12baac2650d860ba41675753a3d22334405885f0a0e454c32e8570aea31b0c168574f89d22f62ba6c6b922a55d1e35d9746adcb0bf41f796e4ae970994168574984ee0a0c34257478d722a0aba2c0f52c1d5d0e31e86bf08da187aab8c6bb2ae11a0605384a909b10b4e34082d2a91709a4a455739828e04aab92c0b926812bee57d96c0a57356c495c51d38b02474aa6cc25f2e7d4466b9c87668c6f1afc31b861e995f1afcb928637223232ba966c01f259915be17e874b02ce5cc42b794d8ae8303f4097573f873247843b1573d8d161d6a966c06702251a8e35192ccae77010c01e84daa74f4e9c45c57398e02160a65dc2512b3632ea95dc49f0da24aec2705737a88204bab9ac14b02555c9634a9724a50f1ab4943572384be5c8ab99c26528bd5366a6c839ea17b1e8405146618cca198485e88b6ae630fb417e81670cc5457e859915eae5f0be419053d787e61aec12f93d6ae5b14349ba572b8d060b4ab94c0b305ad5c9e16c86e0ae4b18dc36e57238d7a127c445568189465a02b90c679052d5c7e34d8294ae3b1c3cb2984ab0b155c6e2288440abc3577caf08582ae3305c4256858aae2f1a6c14b46178d66185ab8ac4a72af54fe62cf93f8ab7b0eecade479b85f21e6ca2b57138d1221d2b88c45b09355c3e0d381ad2e1b02340bc54ef849253bab85c3f126cd5c2606f80c0ae0f2ee45f484e918c12b6656c8aceae0b05cc97757038b621e0ab29c3092ca55c062059004abdf0994af756ffaaf65bf633b96c0adf71a0c25584ad0ee600c2b7cc5a12a0d2bee33b96ee95b32bec2748ad8adef5b3c87d96c0adeb1a5c3b3432b86561c42b79c583031a162ab78d1292ced5bbe28685b10b155bb6020803f0689478e35c849f23c55bae45e9230ab6b1afc31b95b521515ba60b3936b0ad55b6eb6d8ac1077a2df2b73c30102e64b52b72d5b12ba509b68bc826d0b115b8e7bb8ee3035e3c5ab70c7530d8643dab6fd0b322695b761e19582ab7b56f440156db87720edc57e56d9831a062426c51a98d8646a2b6bc49729a1573e36195ceadab3dec7fe84251fbd5b4e05881a8ada31d4436491a8ad9f16c43c0540980f25022b66c7510d9243dab65ce2b036a3b8ab64c6a30b4d5b1e2da87808b4f169cb62c3cb0ed55b0e0b99070ad8316c43be56bf8172381ab5dc3cd2d7509b6289851504da1a12b5ec3010786499a7aace0f1d9206d47aa56bb85d25ae6132919ead6f128c0b383db216d5ad61e6830104d2565c44981ff23e11fd63fa8812ad6707442165599a7ea56640bc52678806499ab58c58d22f90e1617f8111070a0d02b57c6c50c3d586616e9618ad5b125422e48a187b2225c44a88a121161f7c40e9650ad570b7435886d48c1b010c020860cad5307441f0842ead4f17ac96c83010a1e4ce4303816f04063e9ab52c1d107c210aa8c4c2dd0d624622b51c2ff2d1d5a8625384d8ad3f) (q (ReplayFast.packedGroup 6 0x1b762f682111849048669d86dd149225fc0908aff0ce619ac9ec8ad301ca1b8267ac3b717152b261de83b91591335e01e80a5021e458a57cc6730cd61b8236ec97f15fe19cc3358af919ae0a1436e4cd792fe00f409095331a1e0ef41dc8387197f19cc33d870d0cd62b2449d959695f304844bf803d15fe193405589f512dd288e33e866b0525281e33d866b09ae34f463c8af91a5125fe57f8121144653ac65f867d0cd60a5417493d902420e1ca998aff0e1619ac2f6873915a6014402a893b147a242c4bf85412a1a2704503965f101132fe178985899331ce42f24af989722ea2569c38b2895288e1e3867d024219aca75829885470a8c0e3412199ea6124c288cbf19ae1c3437f98570686616c01e81a117e6288c0908b0915f202c42c98ad2824354ccc288cf5309232fc57f8cd730ae616c01e85f10bde32649de80ab014a00c4090981eb0bb059c5b4585bb0a26124c2cc67d0cd60a52c2bccbf0cfa19ac0cd8294b097093411453bd8e1619f4386866b0be217bc14a819b014a06249de584999ea61246688d110842341ac24c3c715fe6144c244cf595fe17b42f898573096614466b8aff0ce619ec33e870d0cd60dac67a9859081a1dccacb585995fe0ba4c2b4cf5832a05fcad98cf4b0af615c33598510cfa0a4ac2bd85130ab19f4335940cb0a7055c39f585195fe1bfc39e804119ae19cc33586ff0c9a193ca6986e1010226fc83a4bbd8082093c5de584b8492612ac27c67b0cd616342698bf3241161362ca8ba8b0970ba411458498e1a0ba41778285228a33d41b55847ab2a0ec2a99c62727b32bfc94ec6730cd61b6a83ac70d0bda17c41b688ab27b133d633e866b052a0ba42064cdd84a654cc61ec49909b92fce2f885ef19e92fbe35586af17e52bfe2f585ed308e2bfc5f79277070e125c61e8d291a7a19ec57693c9077a2ea468884b7097235340d08c78987b2bfc615866b0dfe4a725f7d84715fe1bfc5f7873b309235525f7c70d0e0a17ac2f686ff18d23a442b0855920ea30f4698846517dd0c7617c83bb06392bfec238d0326521ce4c228aff03b6533257fd8470bda17ac68194eb24ee125c66e849308f20e1c39c8627185219f43358c591452317c57f86890d5635146718d3103e634ec63283bd280e344445d88650da60b64170829530960654668584b828610744ec8d210a3e0d7c6564d039a063552c24d4eb19c617d49758d28b08f1bfcc1f93293076611439f8499308e076ca6758478dfe1cfca6185d71aa161162f585ed308701e403b8650b07717b42f5983f0dfe60ea67ad0f322f1330e1e58b6299831b3c67d4cbf99ea330c660841f197d61061e1833eb07f1bfc39e583d8dfe1cfac1dc73f093244eac1cc5eb0bda1bfc12698378e7e60d624c8650addb1004c194b838ab22e0a8d3c71f2dda469ac19c5af0f0160c68e791670c2d60be1f382dd1f9960b67bd905f0b8e4162111c02f044611c2c15c7371ecd60a616e8fdeb04f1a8431c93eaa0ab17142e19054b04b4e9c3b1582387721d82c10d6530e2122be457887d20d1607e326864f0101413682b8e2d09be4132c0ece2f1dce06d47bd581ba0b6414426f8e32b01f1434c07524ba2e21e2c92586eb300d606603580670ac9605e1b88310b02b18a45b1567f8d8a59fa7c0d0791f013da60da8f6909be3dc29ffc2dd27fe5aaac09c63b0c3d54ce0209532b0231cac1f19236b01f014402a8544b01b26ec4dc8030ac23082489d558186121c42aaec71d0c725842996c3fd2b014536211841d2009451e079932c910b0154aae47fd8d7a0bf41eb87310422450c43d888321161e3c3fe8885229a451ab9dc6830ce25ceac05c173210157ee8e395fb05615ca61069728ade3052c9bb42af83a25fe2154c2af0cbe0aa2b5bc3db219a128c12f81672d6e15c421196f110b960261a891e908420e6a470c6bb11c1601e2c99230a62b0fb498a57538b5a5792af4c1b11c210e7e283975326e20e7c46295e8b00b46048b3883caddf1ca48a94355823a0d528a1c72d22855a3638f87530cf612b4b4656958ea65a542c5516f8e3e1d4c28685b122de5bbab89c5e72e25600e12f931722ea41ea84ac0e105e5132637a86e90dde1bdc84a44c38992196426155d381560a429eac7152ba5238647098030dda4f52c01d1530dce2382a55c3ef29556006345875c8ccf179c348849f0ccd56e634b95b884e70c3413983b2afff3b0c0da8e06a2871ad48a157fd8a0a15c2bfdc4a30ad95fe61f090aeafef0f7c92257f5811a00c2969d2d30ad9595e3a99656ab771be437886eb07724ae61ee95b1257256ec3ae57f38e3e010401f8342ac231b14b0896aea7ff4ffc2165611ac2218828f0d1e12edd56be35e80b92b5d5fc67008ebd036a3d12bf7c04b29c55fa63a697e8afdb1b048dd456b82ce15aabf5c1d1252f1a3c2ca84e7252d453e353914eafcf5f9c2b857e982ce128cb40880910ba4d6c37c8570a19b059c25190cd0f9245c484585710df2442abf3c8610f9a0722bf2c8b311b956de34d95b6ae471d34b9157e3afc6134ab26d64d08195f8e0d084d6afc33f4c2fa8f8aa237167488d574fae9e2e9abefc6ad0d762a3abeed0b920ee5f6e1ee93c08fd31fa43bb57d987e61ddabebc58b0baa16229b7c72926dd4f063bb87750cbe4f02b40c25f2d0115ae2b586f91689) (ReplayFast.packedGroup 6 0x35bca1a84b9132d086e12684930c36194202bc0471b8a4d1452281e700ae0a3c6b7405780963a9c164821b044a1e0c0238dc5058e3b2c15c8eb3053a509c001805700b2011420e84191d323ae406f815511aa02048778ca91dd23b7c04f94350fd52356025804d11b260c446a4ca9891e3b7c25c8ed0948b012c75380471b8a0b1c76582b9148a3aca164c0471b8a012c75382c71d960ae475982c9148b105476042c9808e37140258ea7058e3b2c15c8eb3079a107420c8e991d720554a9f42c3891e5daa0f3c0471b8a012c7539427195632a4856807901c23b7c0f382c3058e0b2476586852a063bcc77486df28025094a1a8b2907f629120f3c0471b8a42b406e80e100ee012c7539107044e519c0f38294a20f011c6e290ad01be3a640708eb300963a9c883835d084a3ae2883c0471b8a42b406f8e9901c23acc20e8ecaa15b011c6e2804b1d4e509c65590ad220d50d6a1a86cf1d65441e05f8029004e024404991072cf611c2856c0471b8a012c7538cab195242b406054358d9a012c75380471b8a0ae4124909483eb07d43dc9504a7b30fa41ed8a6ca77b4b0c23a503ba07e137c81d530582ae031c0ed529d8e560bf41cf5281857a02fa907c0d12a3e47069c29544a30711f48de5145890246f263ec0e118f944262a085b4a1cb55a43c94ca599da28f465250a384b24702667c051199d3e0e24484fd241e1532696d09f081533b6026804b19d934066808d2c9d2308c48a28ce09a5f09648844d299a524bac69496d71d2134862eb941e9a3f1e94ab14d0f82665e52685c14903b5340e23f95a2947b0d8451e4d019a82147c6534cff8d1e1c548c14cc19aaa330469e4cf99a72137c6974ce982924dda673c70b19af014402a8540999f03cc8b14cbf81e6540249cc04f127132f63d094e6994717c42f7803d2fe9328612482b92289327e0bf829698fb0af49404c6f81a6539a634c4bb0145317e042809c802350d4308801108d12e2e06380c0960b03543c94aad857a432252ec04b04721e4a004c00901390d0638686ff04fe0d0466c4a5b846e0d2c1094a3b87c62972512d0a3230125fe37f98390e791b7651281af036231f21f5c04f00a60b5a090c12107c225fa167c6ff0e7a1cfc0a9981e8243048459683eb059e0ba436e983a92bf055c8f6476da81244ea167c12107d6257c167876d0815257e313895e944b327c0dd8c7e92bf1b74c1f4939807e17c42f7808f01ea00c2167c6730cfa0b3c49c8d1e9277059c2c8930487d70fac3b6c3c70ed90fae1f581210eda1b742048d0106ee0f3452d49398bda17c4460c24d04551db63b68d0b0dba33fc49d8a2512722304513493982421b744af8cff127624e4513495f8e1a33fc2f686ff12bd2896090840a927701440298ca08edb1b742f5876d144a007c033894f1276044c6464a258eda34ec5128a4716120edc5138b8a944b0ef4512476d824217b437f86dd0e1a0cfc86c83eb0ce619f42f5876d00d6013c48582d105d244ecc1f476d8dba1c3437f83412fe60fac33e866b0eda0ec451d83b919ae29b414b945d1f060af46904a3b87d61db469d86dd0e1a5fcc37f945d22c604842f6833f21b20d041f5867d0cd62ab40528f83052e0af48a38d0119d20d2c651476d824217b437f86dd0e1a0cfc86c83412fe619cc33e866b01ea458c0478b0514760e4c0c3876d08160b5c5564a3b8dba1c34bf986ff068203d48b181210bda0cfc86c8a3a960b1b7438697f30dfe0d0407a9163024217b419f90d9077228ee04781210ce619f4aca8a6d08160b5a4afc33f068243648a38ca087d704842f685f1053a08bc4af840919d208441f58a3b1a160ee469d8c6e947717b42f88121053a08bc4af840919d2084436e8d0106ee2c1451d83d118dd28ee2f681210be20a74117895f081233a42f5821118d2575c1f5495f8e1a4bbc2f685f102420a741178c5f053a04842f6895f042228ecaca4ca199420d2c67343eb96c60844536434f8e5e1adc1f5834e992b01f403f839098c7331465e8611199d317e2078ce898b31a3c38a9585259d28f62f685f1297d28ae8bc9208944b24e41dc8cbe8dbb289436e929c92bf257c51e82111215289636e8d02940f355469485f519c51b7609082590e721b745129329072228ac503833515fe1c3437f819d21ba179257fc67d0cd60a62503c6ff0cd628ac3b482590242289499483910bd633e4c2291c10c4e1c3487281ef183e30ac69e8d29140e5e74140858d096e59745d44a2b84b228949948cf9308a47045158285140d28ae5128cf9308a096499491c102420e441998331062617ac2f6927708f21ce42f8822b19c634f467d8c9501b635146788c9b027e5fba514cc9b29b632e2513c67d0e1a611a512c5ed024217c412c822b19e2289457c82e9152528962f68121184a084459646dd8cfa19ac37f86dd15fe289c5158a251452607c1c789bf29ae0ba49de8292945319cc33582ed0dc1289612c812126520e441898aff0bda317c63186ab0bd649dc23c8a2b308a470462c8a29144e289439c85f10456189c69d8c651a8a33c469e8d0f01b6436c66881430846538c688887919c5343e38a984f22b92bfe57f8739299a4f3457c4aff8e72611486d94cc95a709642f585ed0dfe49dc90f8af88dbb17b409085f104b208ac678897f0dba2a4a4bfc1211659))))) (q (q (q (ReplayFast.packedGroup 6 0x3dd2523c64300da09fc3714a438a1a1502507d289137913ae0ed8a0e816b127c27580b509c527fe2dc89ff13a528fe0dc81b71b8928c6033806503b5287e0278051143d27fe033806503b626a4027805113fe283c50fc5c51c4e06d476f4a0f80aa013c7b98de709be3daa4ffc055009e41324eece3321be3baa0fac1df03e90d0e38f8342937314c4981499b81be436a4cac14b29ea4fa4a62498da3d6227a4c2c015223e46924bec03521c9112e219847b089525d601a80d50f2924d61288335295250aa499c483007603640a08792920b00d406487889203054c089871f2856125439c854b08720ca243ec1570bae1594aad85290651184e309887d09c123f61b8935d06d923e60e8909d2fa923d6241848b207923be01b80351ac523a61e0939891cb1abc432883b09d24aea46dc49f0d5e138231ec71f308118363068f5908323d12306c4252ef102a6353826b01520a52304c14b251e53121e7c35f113a1c7ca62434580724e9214fc71f060a0d12039c4f909d22d42038c015010247fc12b873c80db1a5432193ea80870db4455836e808318f436d4033807612e4241928c802f19a433c8298802b00cc00b806d00e20bcc00a83cd2c6500fe45d8760807b06d46ab4015807e189c00a8041008600f40398609131901ce00a803d0066265400b88e505ba00fc036807105e6010402197e0807f00cc00a803f007a265201fc03f002a236c49a806f133600f600b806d00e200cc179803d0082010c35382950d06135a037d7bf280d00fe00b806d00e200cc179801511b624d401e8041120a240447488e50d16501c45d88650d4e0a54bbb973b0b4623d200dce35206e0a9c7db40198e2e0eeca6c40158066005c036803d008601c400c801505e60f3a00ac015006626e400b82dd11d1006600a80331372005c4c288e8802b005c0198015120213a43578935120a1a4c24f860d11b60064020807100de00fc45d883b10ca1384368845f0c4e006cb57822911fa18447c2406f8086410201fc6930e2e1d743ad84bf12f9006e00b80410086189c2fa88f8802b183446d8033126a290c51f8717007e139c50f806f07aa02e400a85af0b5a27fc9178a0e802b01b4039860d002a005c05f803d0036010ca12847111de12e46af406f948600cc49a8a3f0d26236c9b3897500da005c019807105e6277201fc033126a290c51f869311b61c5c3a386bd00da183400a8017017e01bc01f8071146202e46d68c8312660c649188dfd117622ccb41972305e60e444ba8df908020a7c7064a3180da005400b80bf008228c2521c4e9130928c605c8dea930b00cc00b806d00e20bcc16e8fda92fb00fc01e80411ad20c6c6c14933807a010c70a84bf1ab9242638b973c8c1b18340198a43002e236c036807105e6183400b8909126a291ca0388b3217254344ee897c92271a2cb8548db806624cc00b88db05ba01b403882f3002a02fc48980b91bf500ce49a803292cb12d431d8d1d06ba1cf24a6c4a10b1e476249ac01700da01c41e9963312ae0bca48cc211228523be81d8e18901b54d438883251309183600b806d00e2203417989650c19206638d92528c1b1834406801700da0104038881905e63e2a40cc919101a28fc16e88ee8c1b24644068a3f11de0b7448c880d147e23bc00b806d007e0104021807105e60f9c72d894d126a0c6c18c84290c1a206451888650d125f844cb494d802e01b4038880d05e623bc48c8a3f305e1dbc69f894d081142b625d8fce92ef0be49eb480d901a00cc4abc6970df5203647786bb12320ed41e983e712ee097c40689571a7e24d4ac5880292ef24644bb496587a658ca48cc8ef07ce25944a6891893c72314bea491993c642b4462878b280e2462856d7d513c525964b288ef802e23ba4b2c9e30d162594687c3b911c30fcc4704cab8d7e604a4f1ccab13c5238612f88e099571d5c019c69b006527ae108981093bb0f1cb1949d791922194bb249a7a40a1dda4cbc6ad0da5235634b95be879f3f4c25c8d8c802f0f3c46a89eb132e34fc48c8717002e09948d589e30d5a1a2c3ae949d117622cc393886520ee27748568776932f34fc48c83b50776560c4b249458092343a1e7c3cf0082010c65589d68ee718ec39d43cf928a269c3b983cf12c91dce4cb894d13d624641de88dc879f005c01e804104ca46ac4f186ad0d124f544f587730d4a0f3c1da829512320b64a8449a7916641dc00b89450e56520c00b86b9134d441e1f19286a15b0f548ef4ec1856e0dba75cc3bd29393a3e25085932521377e024925699d7179c6754a458d161d824f9c69324c927460dd8e98939b0f848c949c59de2377c747401793e63ae44e6917f12ca059c00b801502f201bc4568127128a2744af8947313892746037806d03b629144e8456b8ad644b4c114eb980de01b4364947b13a207440ed8017115a5b044a2812728c22712753c52510b516862d0927899571c749744ca98d4e0a52522c1d11df5265e1e487728c1b1c7430648d98e3e0bfcb2b460d8d42183246ac3d30ee51fae1e3947e8ee7099435287728593014c02786830cee0b5a10dc427193a4d5a0f3d56309be489202bc0571ade079c0258ea7284e1a9c34d86a104363ba41648ca91dbe50d44cb42c983ce1a8435394272ed63b4476f942700963a9c0f3869b0d42086c77486a700ae) (ReplayFast.packedGroup 6 0x267e128839093270ee41ee9153118a422c3c5875f0dda420a101d4e30406272c2ce88d3006a00dc6d28e750336495c80d83b912c5181e274915a840753a44e5858d13b6267c4b1969d134a51744c989d50e2e234c4f8891727de5e1c01782030c0d264ea2e89d51386245ca3787f31172515caba86931325270e01a8039006e0f3483e82092c6a3604726864b0c92008c0558111010126961ee9181118a422c3c5906b02ba52148c088c5143e517448b89c313aa2694b239166aa07072c2f2499f91a64aea4c9c99f2f82264aa74c3b50772272c469925712c548ce3479233221900fe3498593007e51c2a71d7b513d153661f196dea997169446a54b585e21b8aa54c3872d4552861f1978ea93b1c7439d54898d860ba4bcb5167a0d2459c8d6533587c20b7499a5187823a461c8625483a22a583aa39c6031e5548161ba874287f30fe49025471806a00ec2508593098d51be01c803707765cba261c4f90985518601c803b0e3217f2a2ec68f11ba48ce9199434a1df27ec12b90ee807f20c401f5435807200ec38a85fca84f0ef41dc8aba879f052c1e75425a9d20c6c3ea82cf8f6e001200ac015059d333e00a8cce944f00545134ad3802a2b4a5f9c01517e54fde00a981ea2df00548b753ef802a5d4a9f4c0152d19221600a8884a7ab0054c1052e5802a4b929d2c0152cdd4e4e00a97c6a6bb0054b615351802a5d8a13ac01504e9474e00a91d2a6730054b2952f3802a5782974c0152e3909b600a826ca5b30054b5352bb802a59d295cc0152d214a3e00a95e482eb00540ba528d802a5ad2944c0152cc93eee00a8fbaa5030054b105265802a578a92bc0152b8547c600a91f0a4470054a5a5217802a485a8ffc01523fd47ce00a91f2a37f00548df50f3802a43ca90fc015299545b600a94a0a2d700548b65169802a4fda8b1c01526713e9e00a8fa6a04b00548125029802a40a287ec01522d1285e00a8a1692df00544b749f9802a27e2877c015243d42fe00a9222915300544545071802a41c2856c015217d41be00a916a9faf00548b14fd1802a41ba6c5c01521f9361e00a90ee806300540184081802a0202439c17b10e533de67b8d871fae12e47e84d87897e42b267bcd8b1b1212dc6c3487382fe4e6491294d30e3e05fc4398cf7236a1cf439d85d721b533de0bf9399081e05f4adb4873802a1c7c439981f071e614a439c17d2b6e019c0ed939912ae190c31d864f0c9a189c1ea815d080e103c49781732ee207bc34d8a2d05b2494c43988eb128226cc4da890d19ee579a439c87313fa251c99a88f090e7019c4398951141a23fc08e84a30a0e02e4bf34873a0d2429c43d8a0910e6579a929ca15140a26f48538a38a40b084490247d188fa1f42912c6c12d2d025e04b84aea21b1c548865205a286459cbc751d9845a4bf41268742a3871c2c38387012e6d46ae289850d08ed469e3f49800a34b1b243628228a30b46140e081b91d35456e349915a9a7f013469f401985f20062681c04d1a05460e18091a6873f1ca41cf512d87e2600a866c3f12199439601c97eea1c31d2cb404dfd8d1237f246dc4e911b5437e34793d4863b1c5c18e50dd8be25602853c6b52c79427638f90e0800b04cc002504d81de349231ec3010c7940f60709280a0770c2cb4d43858e3e0e127dbc71f25e53e1638f92d89ee31c7ca2e4f6b8e3e51ba19fc71f067d015e02480569ed316c4c074f5f8e3e4fba37ec6fd0dfe1c041944edd87e25942712c71f2c451f4611d87d09c2b0f0cb734dfd8d56470a6f9c71f21b937ae17c976c9ba31d1cb414dad8e2e56f26c1c66f2df535ee34a95b48e4b0f34b1446078e4a181a6b4c3e32bd9323e33d94708213014c6474033802a126412b9222800b03b40844003897200143d1809f0006002c0194d638872553a6abc36124f934fe06c9182948f3dfc81a81b91c65290e7a7841b1fd9287e3c5908b05f2515c32d839893ff1014364935093331ca495c484b8a0e149c9a0883b1095230e1b9836b01fe57e23eec1731185173e77381bb1c5d13ae0d88dc2897b06bc7734469939e16444f7421993ea11a410c898688d34b8c4ff445783720704749421993a626a435c84eb0e9201540298023009e01ac25884e7093e115c4cc85cf1ba2389c70e8df31906385441b883b0b7612f4219847b111a232428c81e1265e4da48e784690fba08622e7c4e700a2173c51881d11d25173e27389990b2a1ae40da81c1232a2324465883b0f1a52242e785470a3e27bc02a805124f22724507c7010a8126660278051148d1c866bd8f7109723d7a275c9d313fe1c8450784eb122a1c5c4cc88c50f1648d4521499980aa4dcc9b491cf136a250483688ea89d7283c4e9872113fe34fc4cc891d143e17146ab806700ca16ec2754a1f9332274c03380651ac616ec50f81db1ee5358e39089ff141e34fc48e8d578a1a261c8538d5702ba0fd41dd90889aaf429c0b98966933334fc4e98a0f0e4227fc0278051148e26649718910933313bc02a871725c6266431b8991239e4e4c4624d3f93a61c8402780510b2a139c523cedd1c4a019c03280551a7d283e50784b1148d34fe0ed8f68948f008cb1a4a43a5c62602507c9ff25c6261a390ca0f0e4227ba520c05500a2290a507c9d3141e019c032804f00a24a245238a4109de3b8471481db036a)) (q (ReplayFast.packedGroup 6 0x4d40a18e3ca28b01348a25633890e25127a3c41f1e8d58b61639466926748ac4994095812a0b4221ac43500613a1e6b88c6f1d0d58a635090a98e3a42a2aa5c1572a95588e3838499092614f2699c4831a655886241843313b557fe69d85a8a1d719ac33d84d693a327440934fc1a2461c7c4e84f9f8e3e0cbc3884ddb8096011c6ed4f31809a012c7984f99a1d60f3a7cbcf991f2e090c11a8f9e9f2f3e647cb82391f813e6611b824504823e627d0cfa1046a3f0aafdc35f2e69504e34285812b31112ea09844aa38714dc8e155ed848a5a1a8c3c30720493bc639491869cff1284b1f4dcd9cfe3bc40da8dcc9b6757b40df81b3037a36caaf6c9c5036206bc6dd49d18a5a0d92007c00f13a206bc6e242c5858a4b2a007cef913a2379a003cf93000e003c4ed5165a1b6614c0ed4ea1846a09047504da5a2ca02726ccd5ed2bf6369425b8d98abf712e425d9046abf337ec78181bb1d6957b68208d9f097e4162821cda10972410aaf2c441242d578e6fd84df1fa957866b084df1b3549c638d927124f1570e11e82411f1556f62418002a4e31c6c0cc927094f72f7416e8a7aab6b1d3412f86b12bfe5aaa230c46109c1565610884652b293a8e108811d1d454bde44c97768a47141c291979ea0f7059c8cd90b925ee41eaad8c71f0bda51b2893c717224d4a760b3929ca47717ac91d432b8e3e0caaad1c67928f5565e3a584f909421b5444b91712ed22232acac0b90d7a471cafd87fb0cca5e920fdc4950e6e0ce4727871080b743242dd82c1057a1dfa004c0050f6e1e943ea81fd03f6016c00453ed806e4fb2a8ac0df2c0e11ba413c05303d2561411382e70c7e0202008c79d104e0042233c47b0866137ca8a846710521ea215dc1e30576014c24b86032e9241bca91558fa882528aac4c51f01da4f823cdc1570ac90b5e9a3826f080a1b2416b47478e8e1e6a4ccc2f9076e1c5c4cc486387b20edc4314eef8d8e3d2a4e8c1b113a1372e6e58eef036a39f2a74c02729d156160f4822a9bab045448781af036a37527aecf5d097e35e23b3c66b0ecd56062e38f14aad303840404ffb9e8a3fec2e38ff8a4c71c9c931492b8ede16e4495553380a2014c1b854e9804a0c42a71c053049a02029bfc52d06dd17262e497d494ff1ac435786ab14fd18be317905a94fb2a7c2748a7c968301cc9bf8b7a80e701cc5a084ef167952ae7818f150d9e3c821f5c6710cd20faa536ca3b14d948163139204a93f00b401783108fe317d424387f087970f2c40c47598cb21bac3ac8568a8eb1c5c1dd96e490db0fd40b3886ca82350449ab54719dc24ec47ba513da7623b3245bc2110d6e0fdc12f82fd227a22daa37c0c50186009c03b8226a8bb141cb5b545b8e3e0e1c39e543588021e02a11c2f9076e0e629e0c4ab27d122d62e688b50ec14e760c08f3ca71f51d442e538dab1252aa9b6c075072122961f082f70e96141c08e88a50fee4e6a9b2c2ff070e0d0a8ddc3e30e560ee417e8d692b6222ccc11515b8d8e09bc1ff8225268e0b5eb04808f05ad420e68e90b5306e1cf2835cd7f1ec612e47ba4edd84a609641a14e51877a496a727c43908b139362c480f90225361612a8251052136064d2833f0606089a692c0ed1a49330e06494e6993b00d406991bc966f04e423f851f0aa528d606a9544943f0f8c6c2937293e30eec50f49dbaa2612e4a1149d58bd61c7438849cb8eca1dd43bb885f2739270e35093ea934b0bfc19f494382a6552a447c24f067d1d9646587650eed206e31c871d0e791d9646597d510361d9435c8bd69037232c45e8591271d1d9640d87651196269240dc94313861d94465918110362aa45b187750eee223c378865d166e560c9a383ff060e0ed40ae81d10ae210ac43083750f9a516a4d2d1950eee223c4d249c39196202c9b6494391964d923b2c8d51386250c4e58765076a232c8c0880b2782529c66149c39196270a4e5c9431196255c4e1d7d5232a2f5a4b1c6f90735250e2c688cb2faa22f44a18963232a1dd43bb86e70ca61d6c4d28bf492c7232c44749439196223c46587770b1a232c45e865312864e343ba494391961dd44659181146a197c40586f3116e250c4b149a5ae8e1f9458f4963a3022d8cbea888f170e1f945884943946a0d4c59b491785864854b56853c91db1284c038593293d235e2c6950691a71bb4c00482b877220aa44fc2472ce1218e2168c9d100520be1e0919104d20c0499286a1041258b2415c68b0ec222ec45988bf225242e440e8edc8c2b0f84b5944c38e965e4a1b5c035007200ec01b8e511aca13447274203806a00ec261403fa9c600fc10143238ab2394a01fc9db06460dac30a803f2f86260a30ac32313c1114eb2491ba86d700fc38e898306d618544f084530c86496437188a90e85185672988d686d72784036864311a615842b185a30dc646ec1279417015a0202191c9db0d161aac01f8039006e20ac38b83bd280e517445d88b913aa21fc43287f30e3a0c8c190946f279e0dd417a86f312c6250c39e86272c321854476820d07fe0daa415c9171306234c41583b9244651744ea482b91a6260c48b939312c500fe3a386930b261284a38882f105620c441988631176227ca1a803f0d56563ca03876104b60ed44ea9469122d00fe3499471105e218ca1a803f077a27844ea9561122d) (q (ReplayFast.packedGroup 6 0x43b4a5588f5035e200c38f871d0e6e082c72a91a51c721e8c3678e8690071c4439e832512e50ab63a895012606512445693791ed643b4a558a7300e63aec0d981b104be200c404912905ba0ab26dbcdb70d9e5accb298dcb0e721094782576b8d9a17b42f59835198154bea80814d1fce54bc24c8cc0a41741d479297830b6a41d48bc920b0e721ccc7f381a527b65d766db96b3084a5fc2905d07521da52ac0d293db24165d260d88e28a4174f6c2da91790366372c9818fe7115a29cc35883b50e021c7c38e85891d762f045c9849d078e179c039874d24153a2e0258d671b1a3f4c7e18f03046e34ca6eed059305229ca6e5c1b1035e371a6dbcdcb1bba06c40d78db69bbb37740dd8e8a9e57038403844bd897a3dea77acf451df63ce479581f51c953a4e7498de303763bd27ecce951fb53af672584251cc53a167ec8f02921f243c6d24dd592de4ce439e94e306dd12f625e8f1a921f5a442128ebc89d73a146ea84eb121d1b7636e8cb8ae77190404050eda1da3cf274bc70f06dd379674b81c11bc9025620382d1012a19f49fa531da5d64c72b9cd2eb2cd14b9e26a802909524b9aa4bcbf30b02525ab90c5770b515b9e0b985b4acfb538c16380e8acd319ac33d84d2ac6319ac33d84da820b1c343858104abcb485c882559381e65ce27c3c3b9157d2aee55d84f91581395e72b831b062e3e1a19ed105067a1c3413e54c9856e0bcaa4bc1710afe57943885491a92215dca0f81a2a923507c0d64dbf809236fa986c783299149ae24a9616a34b3e5c6d987969d0b37547424f01892a10e42a54eb3805e089a72fc1e3234936c672f8db10d9e3acc0d78f00a0eb42eca0f49b1850e26c27f3c14d1fcd39ee19e83412e910cae33486790ce60cac14a4e5dadce10942118e5c9b93095cab44d819cf637225f2c2492e6e0b9c6c04bb584f60a243424b9397262f945c984e917693fbe335867d052d3f9e3a8953a9faf19bc9864e418cd25c8271dce3b1c813f16248847498c7099496544679a52318c63f8cc7198a119c6394fb98d4e1362049c09301892fbe3568bee9f1354bca9581789caf3e247dc83191cad3ef6364926a9e8f2cd42778b1e851b252c277894084fb0a3413e4f418cde59f279fc2dd14e53cce16e88629cab04ec72a4f2d8c52317272ac1411ca9106ea4b841b084a10747f74f1383623c4a792c1a5050a069a78ed427077259a2774d2070772605273ec68b29223a7a722ce7d1c893a7e38b98009be3013402580471be139860138e9e9acf00dc01d80351acd187630e93f11cc135e612583592b0935d66ba8d789cb306dc0da8e0c9b7f01346df4e419cb238dc09b8e409d771b3456c84ef2eb93aae2d881789d3b3a7409a81411d561b3c75d4ec7857a564c83a84069aeb035c6ba4d799aea036c0698d789acb00dc01c80351ac93ade014963086230e9c38841e983d20d8c1884db19e3a06bc77448f588fa23d24e2cdb113893a7e01581789d3b04d40a08eb69d03090411a8f2c820b04147eb42718bde09c272fcf13035e3b7a6dac0491b69373e6e781b51d01121e2438e5e9cfb3ccc7a08ef503ea3c9273dcfc51fce108c7de4dc99e763d1c7a044579b82115c7634db380925cea4e2c9c51b6637240e08e7a9c7339f47558e391d3a07d474f4ead9d5a109420e8f3e9c7704ec71d5769815602027fbc7bb1fe720442cb4d719ada1b3c6b84e618be21c42243cff31d6e3fdc24382431289395672a86cf1cc13f1621084251f895d8e0b78030aea724143d593dc83d71d4438896d10d0a0acc0f59816ae7701340258ea49b6b012c0238db4807b06bc01e573780a60924040573581be342ab97d3771e05538679e8dfb036a3ad27eccf3d035e3ad240fc4f909de260204ac407012a05e2318d1851c263d640da8ecc889b125c16184dc800712e4a8980030f4618c440f844c9f9f03540648e289d6300dca704e8d836a3ac24edc48313b5396609e813b02663a326e6ce591fb23f3c7de8dcd1d615c8e6cf8c5f1c515c767258f2b1e723d3ca128e9aadf7349c04e80851c355a466f48d7f010a5a42b73ce550842395aab4c04f2ad158ce36495989b9b0914b194db19b6637340dc81b71b613cc67a28f631e623bec7ba813d1a6529961f68a64adaf3cf47e496c388423f0a82ec34b0701414e829905d0902412a829c48b08fa414ab5ac24f04aa0cf26c4cf6b2ef935d66ba80d101b236226bacd7501aa3cea6accfcb1ab25ad2b53d6a71bc5356606a80cf1ab15ad66bc80c91bc53f2e06880d90196357220dcfbd08363f2a008c48100215ace77d8de903763a6ab53c4571ea53ab6755841b1d595a8e71481b51dc138ee0a081351c75369672d8eb51b1a36940428dfaad37075c0ec8080ad2f3f0c79e841b1f995a466bf8e4b1b4a3a6ab46c8950da15a1e2c888b48cdb19b433f84d89d7b398c75e8d8f2ca23802b40c2d92d015a0e78a8f75035e3b82b40cf51296f108c20f8f449d2b3fe42128f7494fb04ec74a4a738d9a52dc53e8a7283bb0774109567b80aa123c0405675836a3a0ab38d58521b2438ab37c23b1a5504ae0a5812aac7f014cb1f412b86c204aab32c8ad260536fe0238dbeacbf03b408f5647ac8e38d2b29ceed036a38d2b28c0851b49591e0da8ee8ac7f485c01881e321c558f60da8d6e9d2b04fc0998e949c7b) (ReplayFast.packedGroup 6 0x4a829a8c03d003612642b285b52a3a1ce485d879b24161dec92785810ea21b3491d952104ca4a867ec8a7305ba5382905d24f0c610cae33c8669052a0caca964ec79ea252dca704ead8e661d449fa917f074e1004a238e8da532145a72ed7831caf4824c0e4d5b81aa036c0678d5a977317145dc427d87ee565200dc27d0162006a406d3f51b7a330213ec03d0036023483a87510d9a0624c0c941b21762d0c0c5880d0ef616d42c08bf302da09f4746871f0e6e395c17982b30512440272bd0ed1ea239746c094b71cae3aea746cbf30afe1cf47638159110a525a406cb43007a58a40c4818b28366064a8e87510d9a42d4b63877f0afe16040b686690cf21b249ed8fc5227e1104876959b26a2187439b8f511d5a105c0da8e12803741d401e801b1fea20340d685770b6920360c68fb8803742ec00d94910b69006e00d877b007a1d442da857f0aee160440686ff1362006c01e90750b6a15fc2bb90bb249e203439b8b432a3a32d48768e8d1b323c162e28b9e9d1b43b47148e951d192036a0d98190ea22fcc406873c92275ecc66093f48fa35a8c7ba401ba0ea00f4a8e87510d9a42d4b63877f0afe15dc2c086690ce61b247e295bf24c26064a0d90bb16860bcc22096e721e642a43e887030e3e1cdc1b6841b045a366400d47d18e7a1c440ac943a803729cc0398b931d76006c3148913178900f601e8f050b5a175c2e987d10ea21584b9c937927b64a84399920b29054a86b9c907925414de6a9b82aca54f1d44b57846f005a10f4089871f1df94a8626a81a908b22edc016960ea417445426a81a9065a1c44897c4390a2d43a639b955b0652520c28b838d004627e283cc71d0d3e4fac88a942b0e793ef6a9b89c49e1b3c340d88e1a9dff42d44568fbc8fa33c1401e85d30bae3bfc78285d70fa23c142e985d703493fd625385b49e0b00f405890bb283e00f483c859f0b693a2e0a9960f0aca1c7c24c873c9d033a046c7ce8b05be10946c78ff51a663c12745ce8b1f353a067b18d7f1e7a3bec7408d32a0f313544a181a49dff54dc77f50298dfe1c343859028a0cb1a9c14b4f979ea25a04b614f2d8d9e40da78dc19b09a93bfe05881a49d431a9c13382949d2719a4baf4dd39d26374c0d896749ba7374c0d78dc09d3b57e43678eed037638d22ffc5630ac21d4439c873304ae60ec74386c91d3900f62ff85d7007a174c0d395370fa206a274ec0e50ac615844fc82f32a56008c13282892cb117fe01e92730d9a506c85d8ea105e622b498182650d92507cc0c803d0ea217fc0a98565093200f485d941f1d42506c36682f30d9222b4981877f299253748bf8b432c8a58a474e4efd8e7a44541944e9d9caa2e4c03996b31f023a740e883b91e5917fe0d381a30b52029414485750bfd3a8601e92732176507c75081532a6e159424c8da89d4300f475090bb283e506ca4893db1dfa1ccca9782ac9dfb42eca0f803d1d4252449ed8efd0e6e43b4b408e389dfb42eca0f941b2a5e36a25a1c49508ba159438e8b429d4342eca0f85a924123a8276bc79b24e212646dbc5a91b6d3b1e39e953512e53abe2108ffc9d4332d439c901b296e3f7a74ece071d8606ec7834e8781ca44fc03480709cf301c403482f29cab38a478a81bb1dc1173e2e78f1a9b9f1084bff4dcbad025b5a6dec0e500e136a687694ab035e5a0c74286cf1dd935c648f8efb1d3606f47ac4bab9b1a36a43678d9e972322b447e491f923e3c2c0db8e88923f06cc95042798ea242d4874862507420b1caab81e881ef396c73c86cf1ce5016e0d88e12807b0f3402d875102a6067c07b803d2a6e175c2d68113004a3bdc8e6891f0ef60a1c13c86dd0d09247e0a98113004a47344e2403d80b6067c07b81530ea21b344a1856509322edc0c8819b224650248bf88ad0d9249b43bf82871d8e13ac48f8b91096e00f47494b91ad6607445cf403d896e12fc01e8d6c81ef016ca9b8b910bae5a0c2b0875103362eac6cc83cd1aea54dc0a98751022600b401280f901ee54e415680c1018a01dc45686c92ed60e443bf9447058e52ac47a90ed1b663e5c0d78e9d1a5635c47424bab82a6590422e92c5005a275419681129723016ca9b81530ea2250ca0d90bb0aca22149538499295606440cd90ed17222eac5dbc71f06661cf25d5cfdb2ed6520c39b8e94972332d46cc85c517222eac5db81af08ca3abc3678ed69b6f482465accb520b133de38d83d1290532d67ef86cf20c9321616e8cf717222eac5db84651fa9247e48f8dcf036206bc6de405b80b6174c2eb8f2500b6174c2eb8751034a4f6c6db95011b961374a248c85198e06c465a4dcb8ac2175c3a886cd1b963a1c3678e5520f13a1e6e586cd1c723956a6794489c7344bca554dcba1da3344a244db7834a1f469ed82adad66372c6ec81b51d11016e85d941b30321b342da920b0aea0ab402d81a10ea20bcc1438279115a1b2404c93030bff041434242ada416066485d82ad0bfe030c45693032d0517fea0d976b0ea25a0ca80944909bb43b4ba494aa855b482c0cc86cd034235d42da941b2ed615d42b990bb076a1d441568db7018603048bf88ad0d9200a401380910efe54e4b208685058e36cc71c84990e72511c26e8e3b29d217fc1898ef51d0a39547878eff0fa23bf272acd67035e3a846b98d331da538e66b38d752ed6)))) (q (q (ReplayFast.packedGroup 6 0x15940c6859d0532093c4448e5f1756398410590a90e722d0a5d5c01b0efa19e447a86cd249a19a40308b3d25863f143c09511269a063414c824f1cbe1d44339888918fa2b2ca1a926d168738ec6ff96251ab236fc7ad8f4d1afa392418b93ed046e3cd2444d3cb11112cf600d806111ea1df433c8669249a1b344bf8acb81ce0bcc0bf940a92ff50249a689138bc2159247ac97f12261ce447a801b00c25444926818d24c23b1a4bfc06100361df4339875112261ccc9fa88f50f02544439c84990cee19e433492c3249a1b34adf81ad07460a54129865104024984bbe930d0e1e5bcc0bc801d1cae27e40638dff29c21094b484913803601843be86790cd2244c0c6829691131254b56871d11121cf2489c8f50036178400d92c31f8a49345a187ad190a2a2247ac01b00c21df4406c6790cd2327a030c01b25863f149268781101a1c7439b87332d5a244c4bf81a3078e09fc556840700c2374c1b48e451e26389a030c00f06d201845654829836238c2030cdf111ea35646b38f813036421c53782390f2601843d088291e1a545c6938d9a9597359c7258d7f1e463cc2537c13b0282398a4bfc01b101a1ccc489924d295643b46d481b1113638ca489c01b0efa19dc9618fc5101a1c0438e96ad0e362f042c587330f020f5492686cd275e13f407382f32836093c2ec8017078e244a49ccd991ff239cc8259041027a50da489cd9930362e5c5378b3d26ce2b2a27ec01b249a4ebc9618fc51dae2eaca5585bf0bb2021c65a84fd20b5203600d877d0ce61e0440689131fce2ab40074913901a006c3be867312261ce47f38da892272034489801b0efa19cc33c86690e7a3f9c4bf8fd900364b0c01f877d1f8a19e4334829504a6397c49c4bc79b663a024bfd3cb052924e66d98e3b1d01244e00d924d0d9a606485d891328124d3403849138036506c406878112261ce4876889d1b61244e406801b2176493439e84990aca053406182ac901b006c3be86730cd24b0c7e2924d0f021d4436693af20ea16fc2b085d903b23f9c197880d0e7232d45d594ab010e222472a84fd9756356c25d809f0f52211c47a981b09f9222639c92c52d5a54d4735480d8d9a006c926907503b20cbc2ec877d0ac24ebc0ab86790cd24b0c7e2873d22d23664c0d82951302094cb4d400f801e3c7a197c5630ac239e20f4d175277500f63a8877b065d006e01e801b030600f400d81e9127203d43a89261101a45fc2d697b28bff12ec25b8d7683d3006c01e81850d9a07a457f8fef1a8660ea0f4c03d0bfe006c07a8153022605ec3a881872a3a1b3440685bf0ac207a439c832912021c949538889178e1f4447a8dbf1ab2366448981cd12fe35846fb8d2b0472594a4bfc1b51ae6079c76c49139ab235fc6f481e71ed907a63a8880d0ac216b43bd80f502a6044c38f81850e7a244cacc92a11d6e1a84388953903d20a445f286252275244e38f873d1d5a20bca32863c901b03d474596e725420ca22ffc01b007a05ec8414467affe3d3a197c711074e56620f4c32f04a64fc2081d21721c502566b681b51ab9023611588ad0451010e75a81b71f99006e01e951d003616b42eb846703d23adc0c49539101e1d442b08563011a05e4021801f0e721cdc40640439d6e1d4404681790202040c00f93db0ac6158436680430e66511c2ff8673308a25fc3bf8dd50129010e046817903124f6c080802b2d5e244c07280431f120b94203863083d307a439b873922fe006c23393db007a158c2b085d72a3a1b347438dcfa1da594ca7086cf0fa107a601e801b08ce07a40c485d7101d36064ea961a83d31b346c0801b0b5a119c2eb803d031217fca8e81e89b0300f400d84670312175ca8e93db0ac61584489828101ca5cdcb8e8cef9b9e5fc2489cf9721d9119e00d85610ba616b401e87511b021cdc8d284672e724b9cb174467803600f42d691a51b021cdc39c875108ce494448944678036158c01e951d0bae174c2b08d810e721cdc8d285ad035a3adca9c96412416323cb57803f0ef6119c4568751079a25cc936824b0129119e0d6875124c2101c6ac8dbf06ba0e247c480e904fe26c46778e9108ce07343cb87a318f236649a7520b8efe1b249308630a34b006c2e985d7035a175c01e917f24c254741d18630a10754743184d81807a547400d85d71b021b249308f518ef618c26c0c01b0bae174c0d6803d003616b43bf83a31d6e174c6c0871d2c36135404b8d672a721ccc37f85d72a3a38ec3a889b11b3235d45d580a30f46414c8d280531da636fc0748d2b046227e2769c2c724c1360600d85d30bae06b400d85d70d9a3604c1d94c29b031d4401e801b0efe0e8c9fa85ad2a3a5eccacc85d7050e243e6ac890e867b05642b241eb9c3606d476941e9a7b63b1a00dd20b007a006c39987510d9a12642b2932927ea1e6ca0d98190e725474841877b031202c42da857f0b0205cca23833d03d236049a6828903d536066c080731d760edc7a850838e661ce43a890b52d8e1dfc841857f0b0219a433c86c913aa3f1489f81890526180c0f2844121e54a862bf9602a41700f42da85770b023ee401e85b50aee006c24c879b035a00f400d87510d9a12642b293290b6a15fca23951d0e721ccca0d90bb0f36482c9a891210ef61d449fa83cd074e493c36681e90c4a11bca4f88ad05e6) (q (ReplayFast.packedGroup 6 0x36da147cf1b0cda0cb4185426d9aba03da103c74f0ece33da07bc0f70312081c07b8195222e09b45db80f7051e56fa136c0b101ed081e07b81950a624f6c0c4975c81ef0e946ce850d2f0603dc2c28583301e577c9f4817f0b0649ac6cc867b0b0a05743a983b51fb249940b98ebb00e60be41ed839b1e8208048f481e5178222fca239457196a2ee487640f79b3a14343a983a50abe15742d8852f0a620864103954302fe2fcc2c4866f0cee49ac25684ab01ee1ccca2393d5065657e479f929f04d90cae78a8e7301de24e207bc0f7295603bc74e8938840f06940b986cd1fb2081c0d2815d0ea60ed419580b3249e6114a2382f500e60f6c1cd880b23d21f2c46681c52faa074460c432b840e1ccc0d285811aea08643a980e902da05c45f9808129c6511c6ad90a1088243cc6ea8267065e0cac168841b1e7e3692103cd750e7a32d4876871d2d5a366478282069b3b0e94bc192091b4648246a78db70e66157c3668d9d034a14b40ed9543308a5104a2687d7059a37726d1c17f2da936760d295430b9d32a62068a46874b0e9435396a0874b157c1d281db09aa50b46ce871f0e3a53ec6544d9d8e7a1354a168fb90d4e598a1d2c4d5282e06941d2871d0e66586c75b83a30efe16e469343a5ae721574973866d034a4fd40bc83a3074a14b430680431e7936262af8d889b2f0f949ec4d8980a2531429693d49aef2a245488591150d35b66a7832c8ecf1bfc3b3432d8e660cb26aec3cd22450cb6a23832d2905356e38e864b0e791516b0d88530a1e151264fd2c101fe327a234c46913a5327e21b961a976f4824b6a4acb8c1a5a5a1d2c7550749270ebc1897f81624822489c0d5238109b6b95826c91133bac78f81bb1c6517fe2ff90571b4612e482248299df23d0c7248f2703ea3cd2390d15522b2265a27ec4fd0e4117fe2ff8d97096e36722ffc4bb097e40fa27ec5ff1eb90b9ea59840e85cb0b9c172808089bb05cc2db4487a8ce08bc181833e865f0e9c20542079b9a109424340ff840e270a030d18f1efd006e00d86cd00c2054ca9b80ff065e060c9268d5d28121592197c01b01fe0184a9b86cd065e1df43398751033e19e4334829909ba556ca1544dd8efa093c72f924d281219cc3a8819f030e19e49618c9f2906584439e432f8d9a006c03080ff065e49344bf432faa6e1df433986770cf219a492681530ea2039c0c88acb23da161c874832e81ff018407f819d00c203fc0c793db09b903fe00d877d0cf219a403080ff033e0a5a07fc06101fe006c3be86790cd2061414b44dd80c254dc0a9801b0bc2159424c8dce81ff006c3be86770cd2136407f430b976e41e4b07802d08b103fe07f801b00c20c2c0a9849912250c2e07f801b0efa19dc2c386692b7e17846db40ff80c205ec00d877d00c254dc33986770cf2054c3a8858711123b5c2b081d921d203fc39994e3290649bc6c48e972ef903fe39e871d2d5a13f2030cd5b00c20c2c0a6801b1ada1e0409480fd01fe5444b32934525863f142c687510efa275433994491fce1c4c38f871b0e6e4c0ca1a836909ba0b640d0828114fe35da26ed0ed2956137471c86cf105135dec0d8d771b023ba48ae4d8196ae0edc56f4d6d80c2065c6adcd6d00c2356c185814d00361d443c0877d0252544414286690cf219cc01580fd28821dac1d8951b05021c7c39b8d7720b65d3c1de8f1c9aef3e3c7d28fed1cd207d47834d5b9ab635b6185814d00361d443be8129005a03fc07e89d52c36587a6adc30b029a018400d92c30ea21df49ed81292a223f1433486770ce656fc2c3944928821c7c39b8db70bc2065407b981b20b6356c7f19001083e40726adc6cf1f8e3efc18b8ad48617006c6ad86cd00c20c2c0c58d5d0036493436680611ab60394a104d5d8ac6493407282f3050a0954197430b803649346ad830b0d9a25fa6adc06127b60c2c1568dcf03121ce4763430b80c202c403080e300361b341858d5b04aa49341794d5b80360c2c39c8d27a0b6486c7f0430b8d9a006c0ab806101c60654a0f817d06160cbe926877d0ac20cbc33c9737193f1c0c1b783b12ef90c2e03080e3283e055c0be819500361e04926877d0ac24ef49d786771a4e101c6ad916929c60dbc387830b0612327a6add05b203e57e420f86cf2001349e03080e302ae006c0be877d0cee19e492693af283e15849de8195076250e4381870f061e1cf48b48c9f8882606c4d480a5006132160c48dca97cb033c06d8dfa9757591c7be4b43955a492486448f5831a372a0f5c0d301aa3f6a030c01b0ea21df433c867300c21c7c47a93992efa3e1418083b127ea07aca1e843902e6145a0f5cb4300361df433487510ce601845d5871f11ea4e64bbe867906020ec492695f51fce4b0c7e286cd052e2b2c3e8981b171a2f940f584b91b4d2f966bf84b91ec52eae39c8495258a5ab419b93ea9687006c03088f527323edcbbe48f5879a018603086cd00361df4a1e849511ea49349a696490ac92cf63459591300123d600d877d0cf219a414b801b0efa0184a1e88f5282e2cf42d190ba967b493406148f5803623d43be80611112505c0c682ac91eb1d440a68129005a03fc07e8d80911319dc33488892a96135a444c5d9282d018600d878100c223d463e86cd167a49343be86690cf22b2ca88867325863f143a89409269a) (ReplayFast.packedGroup 6 0x1d7a325c377143d0b2e165803d07a60ed46138c15174a2f5c349859509ce074445a432d8e4e4b82165c3c724f600f41da864b28a205740bf82cb18520fa419642cb98e231845c38bf5059607449788f59118a102c84588d926ae2c1a325d27b007a309c6148c1516ca21b46054533817222da275c3f100310cb68448b6485970fd45c340618b22302a01ec061007a09fc33d866b1a52110cbf18d3d1a52110c2f585ed0d9a157489d8a0717250b0615f840c807b0f4c01e42b581c239c415a428f978e1362143c2870372192a143d5e91e1109e60278f2a84db0b04864403d84da1d4c01e806112be0a1c29885b104f249440b985810c62103415f89b084f35a0c1568279155a0fa448f8f58850f09b428680612e3225f48e686772d8201844af89dd148e053402883c700c21574165426d807a018413685310b7248242d4895f050e1b243bf82bd30390a1e2dc875121920f1c2758eb7012e3d444d8426d807a16a49049062807b4b8c147828700c2257c1da826d0a5214c42dc917f0d921dfc15e82ad0e9e3adcb0d869f0e3a00f2136c95f249a23bc1368f7f065a291c81a925103663c7a196d24d07aa0af44ee814d0a662744c0d871317d636c45f4428780c21b349a691ed050e4b0414283cd078e19fc33b84a509aa586c38e959929063c92159c6ab16390a3e0c6806103320a3c159924d0d9214c43bf82bd05590ace14780610566013c61e42b38b3e16e40cc8a4700c206640c6819f051e167c2dc89dd029a01446a982bf05660adc6ee870304fe0f1c92a81ed081640ec837428f8b3e06840cf818d00c2066486483c7065a0a3c4148780851f0184864832d04fe101c14788298a620ab2147c3670ea2356425892c30efa50f430c89dd051e51341b48f8120a6421c11c882914de34ac6d3432d8b7232a213cc279065a13bc5cc4c3d8abe15741724bc7894a593a4bec50d2de523be831905b0b8a3dfa3a7c189031a1352365c6770cd25b62328c68b2371192e0d98dd68c1b0acc15f868486d73de477281b51c590d8e345959114890b2e172840c83eb567c4ee40f7afc616a2030c061198203dc0c686cd01ee01849948499308a538c2f5867319ba1ce40cf8d0719e2338c65c81f51935018607b819900c109e627c832c849b342415082a51bed03a6074824d037a06fc6e3424d9bb2070474440e99c263b340dd8f0a817b3774156406181ee06346d4873300c203dc298852d017a1ce42af80e90b521d3c4e88dfe81d301443a996571c4e5312030c3d31b521ce407b80bd00c214bc742860d055a09340d087330abe126436685a90ea6595c2ba85b107420b14074840d059648ec61e424d817a36a407b819f0342094c6b2864b28f2093439c8e3b1fb201842978bc681d30e84b3e8363082102f605e8da90e66157c24c80f70d9a06841b5865104f20144298808101d2354c299852d0abe531438895b120da4fc405480c484f303dc6d4836b0b3e063405e86cd055a1264030852f0a52194439985b90d8a0f3413c436b9b5201dc1b5873304a6157c6ee80a901810dae07b818d055a36a4126825301ee06840c6819f017a1ce47ec80610a5e3bd42c6825306d6093403b86cb2c0e553a365cdb31c76363a05ec0f70b3e06340d0819f0d3e36a431c864b0e661ce42af84990d9a23bc028852d0a6214cc0408c9f01d2359c6a9852d0abe2744a628d8921ba02f404886cb12f9359e2988dcc91df12c439c88ef1ace0ab2477ce3b11de3dd479e8e4b1e8a35fc77d8e9b146a090402487a31a661ed47b1950528e5359e39c8e3b0d3e18e42af84991c62359c26b84a91de60314b41891f2cfa36cc6c74e318996247c03082c50b721d443bd931c9b9b37343c04ddd8a62354c6ee4da981ee066407b818d1b51389eb8c92e88ecf1d9c6dfcdbf1a9937fe3068fe09bbb27445234dd5a0663b9c0e08e2e9b5336a42988d269b9f4ce41b64dcd8ea205344e8d44113a136fe5f9920891f30fa447c4db781aa56f26d8c6ad234d230e38788c292034bac48041e788fa079a6d2d2c91e9931a606a8c68890f4bf42434da3849253226cec0d301450fbe1f7929c9aeb0d7c7cc486d8b2221b26b6c697294d35763459776920b011c4824d5b877257aa67bc1332cbd32d609d8e3c993f1294b8d4bbb8ab2523a5dcc14923d92ede7b4916e81ff192c07f4985848e397a4bed533130924e61e192d890f31b0cbb948038d4247ca309c6b50c2519b6068897c83cf03540f3421b876e086a0bbc717304905d60bb81748a8b1c7c944441b8d4e4a321d2c68323e10cb65f584e91775081e79c8ea9036a37da07bc0f70e72330439b855f040e1d4c28696ff2cae0a3c10c83a5065a4f6c6e743a58a1a1d4c0ed817f00ee162440184ad09564f52196c7390e6e33043a98efd21da06940b88dcf0182549c021841d06573cb4815420781ee1ce465a89c301ee1ce4bc18db719821cdc2af855d282e135433682070efa1dfc294982b2a6a21e419283a104e2152a103c0f70e723304bc18db70cda0a3c26a855d25ce32d423487370b723ee47a08c9f0a8a129410382011f4d0c2e9048d4c851f1cdc2af97a306b65312136c5b91aa5081e9ea880281ef03dc0c28191040e1d4c286911722f214c41968da8840f03dc0cd80f70322530c07b8191030a09b403082070aba14a414792091ada))) (q (ReplayFast.packedGroup 6 0x119441d887f09ca5ca48a14f5b8c4e01ba7aac5711ea342cc8ca4f4389724122537c5e914dd3cfebcc96aa8c831c7c79f421d843a19043104f3f8d561cfa51dc3e714753cc64fc873a9ba337444044ef58c723bd48bd4f2d8412609a3a7c5e70e9d3cae38a8b609e4f2264b0c4f238e6208441ef91e722853c761bb97f69e3732543a14f198e2e27ca789d60d06e53c365448b9f27222f42784c34b0a4d239634688e48c2711943094f058c4e459a77dc20d01660b323a3c7170e8d3bd69579628914f1cc417e88a69c7b423471e47f182761fc2521ca4320093ba602397529dcb19bc33b86da9daf1c0439e432b86563f32767d1b5249a50726e7d5331b9d252635289489c8f32d453e8e469d9708dc1208f9a9d933f2c0648de89d8f32f43c94ec19a52110c8754eada2da162274ecfef1f3e0a4274cc24104863faa030c061184d1f1659f859516cd191eac08efa8c5f18bc7bf41698f8a05a2322c6470c8a0202044c08701123582637cf1f1fc2369c73b901f1ffe41349c28c6e9d2f3a244f74e919d820db2745c73f0e060dba744c595130d3a1e306840c9d031cd43884e799df637a40df8f589ce745347e484171f99384680f84231fc135f681a81b71dd5357e6be963d1abd37967088ecb036a3d5a66eccdd1bca3d52731c717220d39863a1873f0e3a51e272fc45d08b601fca7c4e179d9e06d470b4e57aaf2070a724d05f1dce147c8274e4581da5e2a71ec3f3221538ee71c8e3a93af275cbea4e3ba6462ca271cc3fb16510dc6112837094db1c7ca364289851242b2532ca6514d938c6c268c2a95cf1c5438b8ae687f32f645488c0116560fe46114cf199e24822716d2091b513126356915f0ae10e7e84c839e8b873d5c81685c3206125fe0da8e22873f0e7c972897f182e31242dd901e92ff16ec4bf4dcd9b9a60b24bfc97f20c51aae1c786aa9bff1c0439d4ddda7ee1cea3f8c23f0fe1375e13380309ba740bc2e18f589b9b41547bb85c11ee936ce9a6926c85870b0c6cc439f9b520e7c90491a1016206b40d484dd02de54dc616d1cd13b9270e25191e52e9925fe7bf85c320c10e7e6d4897f073e2d9a2d9c85f0ae10e7e616839f0b663d342e19012873f25fc6008c0d18560f746c7935913860e7c5954d8f876e2baa4bfcc2d1b5216445ae8591181e0ee44bf4c6593322b8a616cc2d18322d7c6328d8e815b1934056497f87ba42240ae897f0351363e1ee93592e0130b66168c650b6e405a616cc6516be305c616859318320f74844815d17f62664b698ace985b30b45794c659b1e2d7c1dc8c39188e3194283872907ba5b7c5f44da98b6e418a6c7d6db1b1e0ee461c8c4718ca0f749ac8b3513860e7e17e81a902ba0e7a6c7cc4916f93626205903498930ee45af4c2d985a26646244d679bce070474c4d65984e16545d24d09955a1b8231bd11d0c6e436263acd29097e12dc63a4cf19a52110cb344cdd99ba06dc0da8e0e99bb3b240dc8dc295a3125426a48b787b627c440a97f881ef0fc46d640bd81ee34ec05e42cb8e72530a07bc8b70aba02f433d855f01ee0b2c4be853115a219cc33586ff0332063436e846984f21b8207bc0f7116e02f457c84691a9932a68e797db16c503de2ae80bd29a219ec33580f6916f0f1c45b4c718aee603a45bc03d182a02f433d88b7007a151c63885b112f931c609085ed1842473c465878d2d622b4610c8bf2916f00f445b8c14859716c48da40bd95a202f4165855f0aba274c64f44698abe15742348c9e95a302f46384a259c5a06c478c493ba09e51547da40bd878e02f2433c4e71ba502f605e88671a3a0b2c2af91b523da14c43608aad2d82157417782f11f120ab2433c3d3017a219c45bc03d076a151c49d40bd916e289446a818d059606642af855d0e3609e405e4a25916e0b2c16c855f0aba0ed4568895f05de0ba41788c9f2ad22214206805112ce32ac1ee8a25211205744e24a25947207445124ad1916e0b2c2af855d15a2257c17782e905e2327cab4840d1f1201444e242eb85d60bb40404c9f85de0bc404048b785960b6401e83b518522d941f481d12fba468a165c2cb18c222dc638c03d182922de1e383d3059600f41da8547116e24ec630c6c12bf924ee6138b651276302a45bc2cb10cf16c4b7e897c85970b2c4339239078e318460c8b5f182e2f441ee92f1116e2312630c2cb10ce2b443a983e903a231842068bc72b9d318616588671eb206640bf8bc72b0d2b465ed81d118562da41da8c3d175251440ae8ad12dc22a4a61ec6930b2a139c45a4bc78cde19dc370486d964630248ad8a8690cf0f1c16583b5187a219c34b887710da2d7c6028c61182521b634b887711aa16342a3886d065a3022436c69710ee23542c683b50a8e47dc43692e090cf219c5af892ba3ee3012433c55f0aba151c5e38b5d139e0f740e897dd10ce172c2c6920912562f3a5e3d1f716ce2f1c5a54c618d66498a495c699015a1a0436f86bf0d86587c20680c50c3224aa61ec3b50a8e2da460c8c0f12760f4c615493b87b6164449d86ed25ad1d663b087590ebd2fae38b8ae4978f164434f4b998e56536258ec6431cd529be3a487272506473a4e8cb4b23762c6a45bc3cd13e22b92056c6990c864fdc056828e90db1c9c5b1482987b25dba3a7d10d0d1e438445d46ab871a020234fd173214a) (q (ReplayFast.packedGroup 6 0x9e439e8007093260ec2b18c9e84f3136c003873904f217ac04c866b0dfe1da4339827909b634a42219669067a350c1a0867b15fe060c144830a8bd73344339866b0db6355469e8d4d0b8a286213cc007067a350c04c86ff02b20d042ac856104f217ac1c3959315fe060c36e45eb800e158426d833d02b20d0404c86ff2c1e4b3407a8dbd0351136e19e80990e150cf604c83410e1a17ac8718281035a0d0404c870d0bd6438c140866b1a52110c33d84d71452026433586ff000e1da41a0870d0bd6438c14086fb09b60cf237dc09900d604222f5c3410132336457f80070e7219cc33586db0682336404c825502b249b489f95830cd61bfc3b48d29088617ac6888c9b19c6281c903831b16011b7e33985eb0cd617b437f86e120761cf227ec18b1265136e2d48099021231c40d1434181321bec66842cb896e2e92084c5f10bde16a487981a2813334a42218341021228ac04c83410cd656fc08486df1a9902660848007030a054c37f82cb0ac209e433e82850cf6026466786dc82130b2c1a08d2908860424142963082130d0400380bd021260643b341098212001c16582850682158c2b08c9f1a9a31d44c34109859660ec1ba85eb000e15842f6913b050a0d042b186ff04f216fc2f780bd08e6136c13f82d9076a19cc33e85e109fa35643f8810913ce0f5400d8bef134e04823f8cbf30b7a006c6408d290076337c64b87f11a9528ae0cd96308dbf061451542cb8cd619cc51e86df068234a42219669059656fc6608d4d1aca305251ec2cb000e02f4339866b09321b84994856485971bfc51e82cb0e7a066c69b4c8198ea2e92165c2cb000d28f61a08007017a19cc37f8a3d0e7a1874640877f277e324481881a499230624c2c4c818682001c339866b0dc228f466089e717e6178405e85bc947b19cc33586e1000e1584a674341833e0d0205ec55901790d061a086ff147a1cf253ec1d118290d0651e80070682063453e43418ce617ac33585ed0682094c370983494fb28f40038a7d0bda17bc51480bd08e631ce26d89339a52334469e8ce3193632e4683823d1266541253ed4c3147b063400387390c3a17b42f78a29017a11cc65281a130b228f46708d290076334469e8c9b197231e409d8d329453001c382c5d31aa1001e003983c89b732046508cec800f001c6a184db030a31ca26dca7d192206a40038c911a52110c1998a7d0cf619ac26d917914521c12648ca7d000e28a4335819b0ed645e46788ccb196e02946678ca694fb001c0cf870b833a3512382d12319f234ec904461d9a52110c38587050bd61bfc12883310c391bee67d84231a21001e5148d29088631dc37d9669199229f4648800718ea2e7a648cd2913a62fcc335818919461dac07592091962350253ec6fb22f234a42219669145229f40d383d324111bee37d8a291a52110c33d866b192233340c584d71a765c82648c6fb145234a4221867b0cd617c42f7818b09ae274c87995fe8df7533437d4af98a7604b237dcaf9145219f4386866b207e0ec437d8c912db6438c63fc28103452be657c85eb0bda1bfc39d9277299a28a4339867d0e1a19ac6568c7f076232440d186fb2db6288c1c38a0b233e1dfc2d496f7277d31fea66903e98e7060c57f4a298dfe28a439f44fd9a52110c6638c7309fa33140f38c7e945341045148d431a1a2bfa6a2cd4315fd3436514819d0bc928a62df8a291a3132c67c98c96941719cc33e85ed0be253ac14094bf141528a62f2818b0b7e28a2649c2590b7e19cc0828c93113a1dfc0904c9384b2041444e83e9192528a66948a291a8932466948d0d1922536c6584d379a866162640c04d008e320269ac3cd29ad31de6948483090a34d2505ca0b0242102451d8c92947b1c140298ca1147a40a2003cd291a8234dc64b800718ed41062f2819f0bca16fc81fc1a11a313ac624180069a3334a46a284851a52351469e8c9b000e31e266acc0d17b2308c8538c009967351469e8cfb193604fc06d8cd51d61324e6948d191926536c6594cada50a11e46a28d3119365624656503b84a660d281cc253067d33e66658cb7194f06bc6534c8799f2321a818d3db0db9335611d823519a940b634b87688e8b137c3a2501da056171c8174fe78dae5f22534ca6916513e862448fe69e2f1d4c87c4ecb9d963e8273cce79037206cc6ec409381261a12789cf1306d9191e3238f16a02f406c80a85c1201d1f5eaab87d6a02700f400d4f81891248447c05001847245127fcc55926bd3fbe38d86fb017a1cfa723c2231c8d3fae1268fcd1f360a9c6fd4ea199a61502732c6712431391e30d984a996b051409e8e64886b32d421a4e378e0214fa53ecd29192e32dca6d8d40886b29f472381391c6d02a67a086a701523a8421a84d6845f08bc116802700ee02fa7f3c47f090a40e26d1c2811b4607b27ecc2432d253f1e2af855d01013efe228943c9e930f8c3959201218918fe31f973a9c873efc721813f1e913efe0a1813b1cc93e5e69d8f9694770f7451d4fb9849644927c0c4890aa52b667c08ad89f3329c454784e914f13e5e13486a51c823f5c3424f818b7e3aec9a44bdd80ee4db25c7cb8f1ee92eb68a4865925ed2e3e5d68b8f09f22f725d6c4ef17590fce1f9958b2edd39ae3508e6a8e8b11f43a24c498a0e31227bed15923593da642385029ebb) (ReplayFast.packedGroup 6 0x1741838165174e2e949cf865082cb0d4c2d185a502ca309c34686ad15224a8c16e88c910ca5d3c36a416586a65f7c8ab92a280bb22942d185a50b1a01745d38ce3174a427c0ae865080bb22942ce85a518a616fc2c684a119e2309c59589e913da0fa435697d50d1a1cac94888c7118a4b4c67387f922e205740b081652572471467086f50a1260449cd888d022a0784b718787109e0172678c46922ae4dcc5944cef932a1cfa676c9bf19252a4e7d38c70914b16946158c29114a0d4c54983e526b22bb403792052489229661485a50b462ea46158b2d07c216346768aed114a0ef48c988b911663c640d787f923364e6c37891c499db0f0c84f815d030e4bd44978209183d339e600846917fd338e5d38acd174a398c58b4ce195d211a45754cdf84be4d6c37b84c299b32a7416e8c5099a31cb43094ccf8e3e1cfc1928c96800f001c78b4ccd800e3f9a3ebc0070fad024e00380929997001c9214949800e2522664c0071d010d960038364998f001c7434cc5800e3e7a5dac007176929b60038a6c8c1b001c3064cc1800e54ea4d8c007136132e60038efc996f001ca214cb3800e3f02658c0072c6532b600394129953001c6ba4ca7800e563a0fdc00703f50aee00382ba879f001c1e74ca5800e520a304c0070c11265600389949947001c88c4ca1800e439a43ec00710f9236600388d89937001cc154c97800e595a649c007298932460039598991b001c8874c89800e46a2643c0072e59320600396d098f3001c87b4c77800e5b3263ac00721e931ce00395ce98e3001c7c24bf3800e54c25f8c0072a492fbe00393f4866f001c19b4bbd800e54d2194c00706512e46003955a95ff001cab74539800e14e2569c007288128f600392549457001c7b54a29800e5132513c007288d288e00393749433001c8394a0b800e4452503c007223d14d60038534934f001c7b34939800e3cda499c00722011a1600386848e23001c3884929a3022fc2490c4652e4924566058ae31cc62c8a484c699294d156e2ad8b6891cb242457148a592122bb2413c6710cf21b6a401c12f025a00943f8c07501811fa69b5856c8ed3389cb4a4767afa25e7a386c5072fcd0c46003875106211c2e4599077217232a2382c007163e236456f46ffa65a2a4237dd18d0c611b7e35687e914891b7636288e48cfb04749da8e828cf758fcaee42b5a192001c15a467387c2426a335c3692e96103230ec2ad155a35c2143c61d050e3be40df8de68c3b0a1c7ab45f19d6239ba2f7c7030e7d17b60038735132917ae1ea8e7887e71aec1f945699d5a46c21acc70f1c4d09e61ac827882431d4c09044fd9ff23fba04dc09b1d91136e17e977a820b04dc08240a78d62029a239c7011e010876363821c88d3164c8ab91b70dce128437896eb0ad10d0e0e58cee8007120c00143418e3e24e219ec2b72cf90cc63469596861700dc69942898e62229213cc249104d04862cf8802821342d45c84105846e4172053c3d9226102665d08cff17450056079956c800f029c04c8d29088659a400a804f0242015400385d71a9234e464384b71301026608481210e1a001c04c81970326176408293cd000d04860908d29088659a400a805100aa339c4e48d01130e12dc69e412184f2029e00a8a31000d0056053828917e6005469484432cd219ac3b5830a814f00543358007014e055c33e86ff0ac2076403881210dbe0a4a090c6730cd6001c053856102ae076437f80710dc2175c3be8121002a289c39c896f1982102c71c8d1a8513005400380a702ae17648f68098814f1bfc053873e820b4414a7240a79a52110c0539669002a19ac3b58dbf0dfe1cec00a85bf020a0a2457f8d431a310a26003870d0502063c0be80a51be6324a082c0150cd619f414b8007002a289c05385db0b7e063c0be8a2329d6282c05285af29260412053c00702aa029c8f68279800e16fc0c981971a31029e00a80998cd6001c33e8197052d005637f80150e7a0054003866b0dfe187408495bf032a2fccc2c80e704aa3cc46788d4c802b0054003873900661b7cc2a40158dfe1cfc0038191002a001c14293cd0b7e346200ac67d0cd6005437f87410c3a026200ac0070322029c00a870d1a6a0d0a084c199000d029ea6b867d0cd6026614a8195000d005663b80070bda17c45699285194a0054189833326b20cc4a5f8cb2802b001c33e866b1a0a5032003c27906820264386866b0dfe1da400a80a7067e0a0476080070212274c74b8d4c8213026413c870d014e441400a804f00a2061c36e400781320d0413c870d014e0cfc140801500aa013c00385bf0e0a34a42218d3d1a6231e46cc81e71911029e00a8007003e583c1a08cd904f2005404c8d290886323448a80a71252042448896691a52110c33d866b09ae011427e410989ce34f2053c015000e24542f6893100aa15648ea8920802b0d0437f82790e7a001c24c983b01320a2405380151a52110cb34866b0dfe1da46df40a78e1a441419f8153177900561a086ff04f21cf4c1d80990cd61da40038d29088619ec08494b109ae0054a25814d014e062c08241098682336414486ff04f202643358769000e17b42f885ef0212157c0a985a908e643cc639410986820a2437f82790e7a001c24c983b013219ac3b4867308d236f4084818722461b72144c3410dfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c13483c72bb60a5c129976886a71abc445433d947629920fac26b1bad059673282d0801f05942b780190ba6003c19e8353060e0f1c7bf901f1c22108420b8fff206a4bbc1c4889d03e90cf618388e9030e4bba007c1650ade006429185bf0ba615642b085630b460cf42b5801b0a6606340d0801b277a003c6d58b4304fe4144c0d8f7f20b63ffc3d98f94801f1df433c86690f021d4439c873707122ef444e92c5001e42a45a180c5052a009ca63456b881a2742291c56f0032174c2ac85610ac605942d1859d1aa60cf42918f7f20b61cdc6608eeb035e3c7c0c6818b1d6e407c6d396411e86509a299cac5203d148e1728daa867b0cf4299819f2a6e4d54a2c85230ea21032299c3cd2731148e1c382ff0e3e148c660840d06de26143be433da8b60cf49cc81a11aa614ca19ec38705fe0674a9b833d28b114ce1c382ff0e3e148c660833c82cb16742b780190ab215ac00d81650ba6151c2c693030a66168c44691b3180522364468bbf08d22e6a299c5a3165a1ab42994bbf8d5a441c3758ef08ad705942b780190b3a15642e985470b1a2ca42d1856b258630fc6058bff17ae13ac610456b981630a42b58ba48ffb0f34b994533962e2c8c7478b2082cb16742b780190ab2174c0b292c30036493459487fd151e2d945eb853318411ff65bb8c3317c231343fe8a9a82cb15bc00c859d0ba616345df8bcd0d1605946074bcd88160fa481a4bbf881638ec81a4baf8d261a3c5df474f8e2a306a2b7caf502ed148e38f8cc128b10cf619e836e82ef05dc2b18561193e05dc37187390ba636aa275c4650a4505de2c6816126b2168c2ce8e5315ce2ebcbb88633115a2e640bb874f09d505de0bb856e975f05842ce85a30b1a4d647298ae714fe2ebc5d48aed0d260ef43b18f1911660574ad9855a975f1634385830727451c2e573870b17330ef47c34a7f981e30245ce8ae30d661c9c3498eb88e171c2c3af49c78c1a1b82402c9950c6119168a3949322090f8e34d893883e71a5432286da82c3017400c81610e3e1b0439f838f29a637720b0c1610032017457a97b92ee216742d28c67181a2cac6008aeb175e30720bbd25b13e6059c5ad416180320174bb8859d0b46163468e97b915ce20140b08b171642394455841618b1a2014573816117362b3453f8ba082c316344028ae702c248bc57041618d26163440284a115ce0bdc1f1917f077a27cc92d8763150a2f344e38bfd117622e41bb816101721af441d87f302ee4d0427180b5279e041c23e83c703e6390c3cc480597f22b8c6038b23077a475c402910c8f0f1a6c36d43e390f2101a02ec5a500ba30ac02e859d0b4616942c68c0d174e2cac250872b07c61e1c5cc909f02ba4b4a5ccc05d0b4a1674606858d0b462e9c2508b2b15d62e645ec4ce38bce2ebe38c8288973330341f1872b0d724cbc5cc88c9118e231428293c310761fe48b88c0127364cc42b64a7f8bce0a223a7c6930d1e2eba2b7cb3f14e22e843a78b8c80bb16742c68a7f00ba15bc607405d94fe01724e8cd97206901762d1858d19c201748bb89d099c32da499d8b2c94ff178c00c887914fd2bd634d94a694ff103c00c859d0b7a0c8c34d8269078e43049db85ef0672062c14c48a5951a29441de89a0913307fc19f4607950e4dbc5fc456f964646ec5ae405d962e46ec59f40198ade00642d2859d181900662b7805d0c0e22642d1859d17621a4c2c69337115a2ddc54d83f100324d6457a4899915a4cdc2ce858d16ba1fa64158a8689d72d7454384eb15c5181e2b786070b3a302a303c05d0ade168c3f4859d0b1a2e745918bf9179e13a41f0811d0d5e181c543917f16ba0ee4770836329263a52303c4e90d16181cb558525113115be02e88a50ade1694613456f94fe15ba5a3cb47172e5adc53b4a7f94fe16942c6933716ce2f645a2c1672ff529fe43091e910ba168c2d28ba70d1a4cdc4568b6717b22a443578cde8adf169461385a30b4a163459583e116561fa45ec974f18025e7c2838731023a217442d8525107615bc9848b6722fe2a424c9c3c31f6d229602e87e9114a168c9858993266e22b453f4ac587720ef45624a7f96ca2f5cb5b8a8e93272ca45ff8ba523b604741f088e590b6149491748a58b46163445293370fd222b44728b3f105629c2472c99311c922963f488a514fe2cfc99d8b1694ff264c590933b16b5264e34591db245e217438986ed10ca1cec5a286272c962d2a452d17f0d1622945cd8b17171a141c1f0811d2f3e3a9ca4d48a593265574472922f114a1c543578bd2932729fc45288e5979a2a142749391131a4c22452c68b23b648bc42e871310ca1cec31382d51f321b423f4c5af0bc51db638e876c8ca30f34a34405d8b4a167402e8c0d00ba1674605865100ba16742c688a50b1a0fa448a88c50f164b3c3f488e4922b46545e748a58d5a2294b9e88b320ee4bc45e748a58dce264c5ae488d9646245488387150fd320bc60346518b3a0174607456b88d233c48ab8353276501762d185a50b1a01742b58651174e12843f44651911a19445d2488d914a22323f4cb6702ce1fa23c3cb670f0e2caa328cb3f02ce1942452c693094211a45b2816707ea43441dd935919c12236250846916522d943c3c167265515ae2d18ba90b4a30ac02e858d0d2605962b58b6880bb168c2d2858d114a) (ReplayFast.packedGroup 6 0x19c032804f0c9a193c4e293951f11093622997710646156452085a713ea014402a85410e1e3a841ba81cb0baa23544f78879179a1aec029804f07ce1ddc466881d085e10ac16c824d076a0ef4732840f081a0ec49ac815d1222249497a892c979b23ac483890b11e645dc47344538162114c32185a32f01079e6e28d6f1daa079c76f4b9f87ca5eaa5a2c6c90efd2d0e39b8bbc965b43640f195528c331b1c30c4b2594da0bfc9bf492b8b5e24aa155c6b704220aaa57dcdf70696371a572c1b51e692a2633b85750ef9274e569913290b34c5c25188590fc126fe2ac801a9097047405c884a925705842ef48d78b5a3adc2d7846e8e470ba436086e08ca31b8487786da8c0b26fc66045a780a23782295d35928b640ec9aa44cd95a604ba0f4c3d903d220a218fc31f16be28841fec4cd15120c7c5af8c170a5646bc57283fd182a0f94bd3939716490ff61fe8c191a3a14ae1fe8c19099a2a2429582d905ba305436095a1063e2d7c1fe8c1913a6133429582d915120b7460a85a715ca10045928627247a18ec60945a78eaa1b04134869b0d0a1c7c1e09191258e43f4188452b87fa306418f8b5f08022c941ea8c170a5622ec45988bf233620742d38c150d821a6c8da860515ca0ef4b424605863e2d7c3aa82690d0a12744e9919118e205748e985050ae230122d3c86510fe44a41fe8c19063e2d7c2008b2507aa305c2668a892f4e0b545728627105e3044ae08c132c8a083415480b917a114ae60b831f16be274c29583c1105e3044967858d25ca48240589417083514ae30285a687fb0ff460b84cd15121aec3b7831f16be181483f815d02e63014951919d119223142c6920914661e2c2958c11105e169e5728beb280914ae18f8b5f04d20f1c44981ef016218144e9871511ba17f41de844315ca3a4c20d43fd8ede133418f8b5f13a64d7460283fd118a45c4352852b173e128483f815d0ada1634b62452b8d4a0c7c2d38b5e87fb133454483fd0a565f5460a452b899a2a241fe91811ada304a266c31f16be13345108c16899b14ac60c84cd063e2d7c3028beb0ca22c94ac1915b076a268460946518a563064266811b15c914ae18f917f16bd133618f8b5f2dba2c9418083c124ce3064395919102ba4b7c1ea89d32cf2301495f84cd173e12848ab92d311ae305a266c30107824b7cb5c82bf08350c7e2668b250a56306439582fd1256305418f8ae52c022324432865115124f5c1dc8c170e463c32328c65115f6305a328c4cd164a14ac60c892b182a580413288c910ca1ab418f8ae50c0a437c3288c1095f72f4418f8ae5099a2c942958c1912563054b0088c52df23014a83858d22e22d12295c4cd164a1d444958c15063e2b9438f839315f614ac5fd801b023a5df439f8995079a3b0a295c4cd164a0fb417e8afb165a0e6c405885f16861d4418f8ae50e3e14ac39f8ccf17a20c94602871109465ff257dc31f15ca0ee457d4b4392563054809852a965b0c7c572815d02ce2edc602452b899a2c941f682fd1256305418f8ae507265df45e885b1180a059c4b184a3073622cc405885f2ff615c42c686eb27fa600460b44cd8a56306418f8ae5099a2beebac8c168a5724ac60a831f15ca28ac2958a65a6b228ee294801a8a5724ac60a831f15ca14ac60b838726b21df400d866909f914ae3c18a891256305416e86b1063e2b9451582ff0c0a0ee445086d30c4e0e1cb44801b202614ac296935506de5abc44f492b94ca0ee44958c19165a1b043028afb2d82301451d875c95f72bec18f8ae516862c945dfd45b27324d64326945296872fec53283b915f60c7c5728349023a19147614b2d8e2a5ee46084b1382a6227c9b24afb863e0f34572492b94ca13361dc860511c22a24266892a94cb0c7c57295b9182d0c7e5328c19063e42ac60b431f863e3054a038b2d1165299618f8c15076e0be48558c17280e22e445987f9217220a454488ad164a0f5c98391d712c605745fd8afb18090c7e18f87ed87a6255a18fcc1706262fac36683b705f21814a2b88b9116622fc3f990b9103a20a45328b2507ae0ddc8579307279e0c7c3f6842894cb0be41db90b910522a244568b2d18311fb611d80d705c61fb4a8f46ed880a50fa266c3f50ea62cb444a88b3099a47a44668b12899b0ee4302875d17d61bb446e8c1107320994266865f14c92cb683b8b13a5e22f42532c3cd28d2305251dc8b30772258e85c816707b6258c83d48e98e3a18e48bd852f0e75234e38a980089271a34b2543718d8e0894310862506e2096424988a902aa361c06f82cc8f730be41db83dd0d5a0ddc6b4938d1e92204cb2a4439a3ae2b32173c2e7075d07de1838bc313aa394c21c964082370fec395871705ee0ef41bb88d32b8a23743ae865322a63d2446388cd02361fcc3fc881d279e0c7cc0890af0476077c0fb87b92b4d234e1bb83bd0e2e54242148653291a205244cc0190bb9191609780fd0c890eee1fa83bb2fba27c445988c5211d22362c890ca9117422c3c588d31051024e9658092901338a49d7926111365a0a0e4c4a30d7a02e49c1825f07e2059c89690cd1012202c85b80d7225220ec3e5850b05625c9498481c9046a11f409a8dde8f6707fc549435584be1cb410883548ad70c0c44c433d96260cf2299c24d1f99148e17c871707764e9caba4297993e)) (q (ReplayFast.packedGroup 6 0x37ec0d88f03017f321406c8e5b006e1e5c3d181cb1b1a559c47a8fde811702fc045808f1b1a539c78140bf817e00c414e81dc88a303ec78181b11bf6072c0798e5b01d600942138fdd0182031403a8fdb0b8e122422885192459114609688ad0b7616f421ac59d0bc9109e1d28427086a3f847e6951d2a0214c44dc8f03005a00941b481b11f363b2c6fd804b27b60314a9c8d8d115a3f547ed85bb08fa174c33684bb1fbd10d62138fcd277e14c47f0442783663c0ca8e8fe0874b33f40a18141026a04ec7ee8fc31d6a396c8a380f32a6e0d6c37e852d0e210d0e603859318390c8e033807b00fa5a6a161c13301da251408582310f7659ec42a92291fa5088e12c8d8683cb3f3cb918fcf2df505de05293d2824b17048304095824a009c13483c72872056c3538177126602c40f382232972468404a8bb9035a132c8e6889303c60794100c1d1063d07968d08bb90162056cab584b11bb6392c6bf8f631e723dd47a28483046e04f40f24095878e468409294390d4e009c8e681e7016209a4449820104460b0c0c08d59012a5a42161c1ad051e01f48f64095878e04940bb802704d250e40ad86a71266088c05881cb035a132c16191a104d20f1c44981250396079c013943902b61a9c0bb8933239a52e4017824f237e02c425883230b723fd496884030a3232541c88db317ba487c09886cd121211c41a183a5012a5b2a1d2c1cb0fa2171cb6543439f42385c241897f1db502560e58d590aa63e0442790bd01290c8e8d08125004e30b2161c3c7024a009c8d091cd0685088e1e3943904d2224c10080b1030e088a0f3c12504d20f1c44982010162168c0f3880f044753f426a41e7878e09a444981250b464684017824f01625a6c26a93e508a607641e382691126468412780b10b462b4417995831e3507967e78d2a82ef02c4353867702ee168c26c41778cee0f1c0929439004e46848e694b904d2224c0f1820103ca00bc12791bf016212c4960943d030e06049f294fb10a61164b0d847902ee0afc36082f282ef37c46ac82bf0b724304317874306be10d40f38bab1abe34ac11c8ae51be90496092815b861e05ac977412581620f1c13493d1074a454444991a1049e1a9c3aa815b21024bbc3068307244a04920adc0b1078e09a49e883a522a205ac0b78fbf006104961d2934d05e6044c07394b103461144bb140b780d6567202ec6950c862f0c38e84531ca62c74b20895d004652d44fc40138ab25dc4191815b170631ec3a187030e261c7c111801300ba02dc71b86e31dca176c12a858d113a446c0c08199075a30ac56489811166156c60740b7aee216ac37181251856303cc2e80b6824b055493695b302ba30ac05bcc0f15da0ef44f9405d8ab2056c63d870119ae004c3a1815504461c7c389870306465dc4229834700ba02dc2d585d50dc60954454926d2e86049413485a7079e56cc2a0817d0585049653f85930e1502de43c815b18f615643808cd700261c7c3a186e311525d0c111805d0e2602dc34988a4816f15640ad87430dc631ec3808cd700261a6c2ed8155032e066429e88a908d638dc38f926d024a07d414c81ef0e06095444e8181075a163489184530646245c02e82230b7e02dc1f39207200902de1f3902b208636542f88c5880bb15640ad8c7b17061d0c009871f02aa1b8c936870119ae22a4ba182d903960dd43818aeb17b2308c1f487272302233440e8427076a0edc5b392ef2b06057437f40138ab2056c3a18c7b0e02335cbb885e500ba0e2c1a486e30ade003c5c1858d02ee16ac111832308a60d1c629870119ae1c4c60689ed183a2f6425083e90d221ae464f84792e86004c611893f0886116c2478727119200a40168a0f2dbe28cc41d91cd065255ac28585f7016a24f4493862b2f15004e35c85e713da27a4ba1849b184624fc22f853b0e4e24dc31588c92dbe20ec43f88750a12142c27297250c2e02dc0f08012925b2b8c08d8b228adf15642f1417782b605dca5a856e82ef15640ad8c7b0e02335c5c197712e8617940bb8c2a8adf16ac111855902b631ec3808cd70e861c7c389870317065dc44b78c2b181e2bb42c983bd19c24e7c4f94223aee2114c1118ba8849b103c91282d084472bd4111815b18f61c042ac8cd71706114c2f28177174d088e2ac815b18f61c0466b874317060c8c229824d01ce1c7c0aa926d04aa072c381977101025d0c2b782690b4e0f54ad983ff02ba088c04ccacd077a02622d3c3b302fe51fa2b7cba7284e0fa404c424d82b61b8a111cbcb178a2e5c53b87272659056ea65864f049a1934b4d815b0ab2114c5d3856f0bc9067e4b781231d41056ea65864f049a1934b4d9771131218ec0bb858d125a169c250815b00ea30ac1f4819f0ada059c14b8b66833f217c465893e82b71564b4d805d010225bc09185ef02b63a84745836d033e088c4558dca9313193c126864d2d3615642f249818d262b9c3b1493f98564604611492d8c9a18ec5dd8ef32235169e326824d0c9e5a6c126863b0ab217940bb83fb8b4a3032126c4530ab22904bb889f500a201542a0870f0a0a18ec12685e50b1a169c4c0899113121c9cb6f83d507f6248c49f45a78ab209342f2858d2ee229044fa805100aa1504282863b0b4e0f544e791c510be232c488d18113bd169e2ac824d1482014402a85410e1e) (q (ReplayFast.packedGroup 6 0x38a423e805300a22bec4688dc71c66147c7158df7046e04dc1b38d3f237a37a42eb894b09e22502161ce2900aa3884028805306ea371c719851f1c5637dc11b8137020a0dbc40082ff119e34fc6f485d7146107e60298df703be01446e3806500d22bec1618daf259a0c4c0fc87cf0fa61e743d18a5b1b3a0a74191c2f300050b0e18c81eb8f7e33da045c2370696377a021c31b0009002e02592688007010c00180091e7a022c00595f90253037c065c14f03b5022e0048f3d0016010cafc808b1cb6002479e800b00863c0cafc80df0006032c0cc941f1fbe3f74ad287b70f4a551c7ed40cb9cb6000c0048f3d0016010cafc8eb513363f0c7e48d250f621edc3de80cb19ee14640048f3d00163ad40218f032bf2037c001954303b63f7403e95ad2a2a3f52065c00300123cf400580432bf23ad478181bd1f9a266c7e18fe106920d2c7cd82c728ce3f6c0f58f8b01964fea021c0091e7a0b0c0218128858700249ce412980123cf40948fdf00123cf4abf8dfb02f6396c0048f3d00163ad409981dd1fb504c6071941e813f54dc8a391230a5a29b2021c00b1d6a03c4076848f1e05002e0058e5b006e05240018cfd2e6a0d9c6fd80431a16559406380e3079e3f6c6c68fc3027a04c4781818122563f7c1b495671d961e8c04f95ed1fba28a47f1413180065cd46858dfb01c6363409887a3198504c60058e5b19fa010c0019565079e3f0c09e87b527c5010e00197351bf6010c7e68149225604c2021cfcd0292000c0ed80c701c63f6c6c68043026306fc7814043810a02cc7e6814901f606040bf8fdf1f92559c209879f1f861eac1b08f9b054e02ec7f0956d2bc5002e0058fc319fa03cc02194a3228e063c659819306d236347ee8fdf1f363b2c0a2804b0261027e0648035013d04c601a80031a16031c06f8fdb1bf6027e8a5956680873f340058fc30322104c7e4400b99fa03cc0a4809e8007000c75a800b00863f7409f8e5b01e605147e1813119fa027e089871f132a3f82021c00b00063ad467e83a51e7a050409d8fc31cb603cc021800b074a3cf40a08fc300063ad409d8e5b01e657ec89183331ce5010e29683288017010c005845081174f6c6c6400b80063ad404f8e5b0a8e002c0459536813f010c7f080031d6a0c8c0a580370b7e33f44ca8fdb09120d6c78195a501de53dc915809f0a323634a51812d00560d847cd804b05861e6452e82331fc63d7c7c5435b9fb6111c1ad43239f860c8cad28f030862010a223d57f17c910c6086831702fe3f221adc0031d6a33a428c814901f6002c7ef85bf2ada3f6cabf95e31f0612ec094432380860c8c0018eb502923f0c04f8d8d0b7e1eec42a84471fc61edc01b8cfd1fb612242a68519294604b49ed8367237a3b2cae183690c02281a191c09f1b1a3f6c161d3db17c9027e3dd88550f6e1e942a3800b1fbe000c75a85bf1fb6179424484bb0292153451a85192e5d002e004846b1e79000e021846b0586396c00181eb0645000e2df835b1fbe0e947ee82c31cb63f6c78180031faa002c0c78d8d010e027c3d18b85166d002e25d8322800716fc1ad8fdf074a3f741618e5b0006002c7e9808b255d002e7ed8489027204542a7854d001657e442793db0f4236340f5952880073f6c24481391e06146428f8fd5031e36340f580870976027c3d48847255e140c7e989db000610c4ae58fe28647063c6c642c386b63c0c7ef813301e23f6c2df810b0f6e1e941d28fdd091248b428c851f1faa4abc7e984b7146a363407193db17ca0c8c161435b86b6123e0bd8e5a86b711ac7ef8fdb2afe37ec09980ed06b511ae2ea8fe088a33f741d2c5d71fc10d6e09481dda7ce559a094c17d1b19022e7ee8cfd01163ad48a3912314da14dc7f0408b80123cf40bd8f03029e3f7c28c8115027206f407895f91fc23f342d782c52e124f6c7ed80250106363408981eb097649bc04f840b0f460d243e040439e7a00260ee8d8d0252072c0458e8529c23ad47f08fdb0196023c5c5804900860e9400481871fbe12ec69580f528563e2c1198ed31f35002672d808b1d6a3f840e594e11d0a023c5c58fdb01960124722808b1d6a396c07681dd1b1a04a40e594e11d0a3f6c0478b8b00860d6c7ef818d08a23f8cad387b7091e12c425c8fd308d611447f18fc9046236347c5831b046600247cd85f306ba0b1c7599476891f1e94051446b896212e49e58fd288a308fc11c8f8b1f36109e1ae962c86b7022c75a8e5b01da07746c68fdb2b4e1edc3d28c6883bb022c0e593db29c104a60e5808b1d0a372c09481891b1904a60458eb51fc2072ca708e851b96010c0c68fdf1fb6032c0478b8b00920e9425d8d2b1da63b2a065c48908fa120c7ee8fd51fa614bc957408b9fc207442138fdd0116146429b853b1faa04a472d8037019611fc02683a503ba2762065c0d1019636349ed8dfa83bb109c0ee8fc31d960914ae18fe30c021cfa0eec08b0a6e114467e927d1aae0d6c7cd823919923f8a094ccfd228e02fe536912281173f6ca9b84510252052c09784271fba0e940e58489011600a43f883671bf606c40dc8f031f9a0da476580be81171144094807501163f340d981b91e06493c6fd408b884e3f7424480d908a204a40a595371cb600dc03a812f069201441d281cb06d23e6c765804b0f2a1e5c3ec87a30116) (ReplayFast.packedGroup 6 0x47b40dac04f00aa4a6c04480510fa206d426f8ed8865b137c3088fb084f702e4044421980aa013c10c981b1351086613d876f08a6086213dc27b05831fb44f7427b80aa32ac1ea891111961e34462878b0ede0cb400985bd00261674011806b08aa015465583470ede18bc31386e31dca09ec6cc898684f70a145da827b0fba0b02317c9df1352459c4e4432d8ede18bc3b787570dfe4b3c2dd802300d6290422a854717860c7c4c790851365086651885b90c5618bc02a8cab009e014418f82190aee16ec5208547065a270443389a2865b0cb44ef47959d120c7a385c30712451bfe2d482188dfb37bc7d484df1f551a5600f801d10e119b62c688f8864b019c032804f00a2076c192428b85160692317c58d043118ae2cf82188c4703b40ee43238d9a0194034829d05ba0c8a30bc6af2ecd1836286875313a917c60d49745035914b629687d68bbf58e489c45b3a6ae292a2d3c71f242e1c42155c72f05ba243415591490cb63c9a2c3d5c110de37f22c1c4f91e7e54321e7c59d079d156e2d697890b0d0f3e2d692c32bbe5bfc23b947b0cee1b242c392610d820f3cc0d8b56879f142c2d6947b0cee161c0ae85830f020f541e790b910265bfc2ad801b184d156e2ef8cd303964eb21e7c39b26ae59841e7454f91425aaa29ec6c118e9142e5cc8d8f0a1514e60aa83908a172e645b3450981724e444c684f08a0721ac85844f18d5e127c27484e28997165491a88bb116622f441d90770f1a4b72247c40d0ea6129c3538cc72d7111ae5648cf488b32b2458444579f7a069a228cbbd0e7d112e8a381aa888f3f14a0c873a88631a5458e43cfa40622b452c43698b22059c1b443a589460d6a1b4d0cf2196217cbe5435b8772059c4b183db11664decc00880b0dd616ca199cf611c3206d4768432787d20f6c5a44325ad4e396422b4315a5aa102a161d01d1eb109fe27c88f880b73d6402d8f0a83f3038c0ed41eb817a333a0f2d3db0345066e8f0875c823f16c400d4105832e3f5a078c71f0ea234748da8407070e0bfca2d93590c9a28a44d3836f1626159205bc4a11891026e07d92ec811714e41b940898116026c0448e0700a20ab431883a312cd028623f922c8117022c700806521b6015471080891c0e05fc6ec80511b8e06446d780a11c65026e0448e0700aa38840288dc7013606440bf8daf1bb238cc51880a18b7e175c7148e2b08fa147ca7b409b80a2371c6f4813507260224703808b1c02019c032806900d6322c15689dd0c62073c0e88f89030a15fc6d7803701360e4438f83250e21026e0458e0100aa38840298df700a2371c645836706ae2ef466487371c6a38ac11c851f2d25022605b83b90142026c6f4808902fa46444b340b7813637a404480a1032e541c4f740a1813637a4044817d031e36bc0cb83b5011638040298df700a2371c03394251bda253cbc180a1016e28bc4bd40b7a76e4bbc1ab899e81430ef448e4089816e4b346b0809b1bd202dc0c98e2f01e2386c25f817b1bb202240458e0100a637dc1898335014237b2078c09b1bd202dc0bd8dd9011235840458e0100a637dc011806b01e20c4c19a8ded08aa12c405040f1a59a02de1da80551c42014c6fb80511b8e00846d794251bda02dc078894f2a7a431c71a86110c4624c41de8a3881e3008c03584591b5e01446e380531bee50946f6808b1c020c9c1da9324816f02dc18980f0816f01446e380531bee50946f680b7129d03c60288dc71ac200143db87a503c902de70d80511b8e04cc07680551c4217cc225810a8137015471080511b8e04d404d80f11bda253c2f981051ac23f2c9668daf016e386c219811f2b5212e4714411f80aa388470d847b00a250bc6e340b780aa38840298df706ce180c71a8239090234ac25880b6820b03c46f682810846000a078c0f11b5e026c96640f180a637dc02894251b8d026e0298df700a2371c04d8daf01e23f2c06b8003050250946f640f1862601446e3809b1b5e00143db87a5245600dc09a80551c42014c6fb802306ce400471a80f11bda04143c993e500a637dc11a8003050207946b0410580aa3884011847b058503c618980511b8e026c6d780050f6e1f5402990d31bed026e18980511b8e04d40458e0100aa38840298df7004601ac19a8ded01e2026c6b090d321ca1f4c23d87a31c36543c051409b80a2072c04d40f1839601447e5809b83060ab2045c05300a2371c57d810504fe022c0f58dae8117066c6b08035020a0154710802300d6047c6f4809b0116120423d8e351c3611549f2954f096237b42f9806d03f1022e082805300a237dc6e38137011603c42108dd9030a381a08fcd61020a014c0288afb1bee08dc6e3813700ce0d9c0c8817b1c0e37640788e33023e1ef420f800323da175c7148e2b091250c20cdc18f03360ccc6f4427f862a37b413f828b0502381c18bc41f000509fe1898021062a37b4082805300a22bec6fb82371b8e04dc02a8e2106ce358401a835b1b5e33dc18b87c31c0e09fc00180d3193a451423d8e352a7a386a1adc31325990cce2108e06862b014418c83151b5e381c0c8818505590416082831300a2371c02a8e211c66147c715851906ea019c0358565259a175c6d78de906320c5ca608ded04fe381a161d3e51c35041616180511b8e014c6fb833310020412199c0551c42)))) (q (q (ReplayFast.packedGroup 6 0x106a2a2c00b0a8915260058fba8a87002c940450180164992234c00b24ad1156005922287d7002c8ff41218016048214dc00b05350d6e00591be865b002c8794325801645b2191c00b23050b26005916a8583002c8b1428d80163e9a13dc00b204908ce00590fc840f002c50b41d3801625ba0dac00b13f105e600590be8113002c4544081801641c2035c00b20dd01a60058fd08063002c018406780160202032c00b0d82106a02acee31d36171c7704053a9aa15b42508b9a80a315240e985ca809f13bc45a40458d821a12011c8d50332255a010c6c107c5007e2ce855a803b0a4c0d08f408017019c032801d0042002c00f89c0801726a400e80210016013c02a85b93035002e00e80210c56002c4f380230042262c40f866d2f0641643ca899c8047008400589e70646008c34686ad00aa014c4d788eb09f23ec4825804505b21b5444a90772c02250483691cf136901163568053009e3ca416689b507aa4604308944e804705e4010c021130e002c00e802113ce0114034802300d611546cc804f00a226a427481b502fa3952034c9f50b3a273c2348986808b01142d289ee808b279c191804f0112015402980692f06241c4ce868d008a0b6479482cd147226f41ea918109d223248258865065a592a022c6ad00aa26f4849889520ee43148e7895b20da28e2010c01d0b46008403484b10b7e013c044978325c602c49e48a15137a011424e862f2ac61ea497881bb102223148b885970ad901a6bc18a48804300744fa80210b4601ac35380b1051d011602a804f2bc2367a010c00b13ce4b8c4d489cf09464bc41ad88c512ce1e2ca03882f1239007e0ed81b4803b002c0348021008a019c032801f003a013c02881db1376277415686951d56006c6e689ae80d3002c0344179946206d2034c2c1008a1efa010c207008a007c00e8021004601a4c068179115a0c8c4754179851a26ac4b0801f003a01444a090fb023a51ec0bc9487135901a614680452cfe0b042d68069140227f44b489f70bd208ccbf486870d165edc5024069808a0b042d6828d00d2013c164827b04650b2600e801f02f259fc0288b63141a059c2518507295a216c43088490f9a19f44a888ad2d6e23fa160c055009e606a146c05500a216bc2a14233808a08cc14688f084670114119828d8f7e4932119c903003608cc85388f30b5a4a4a103c045003e007402780510f0216b40bc80e8808b01a4b3f805300a20b0414682c9040e0c94c1983eb008a26d475189aa808b013c02886fd01725d8402243eb80aa014447f88f111d6119408e8ec4864b0b241038069064a0fac47b916111d50fae19282c900d259fc02783eb143626d405c84ef1c190fae164828d00d2014c98943258592081c14680692cfe014c51b931312050b26146967f08060b2451b89030422007c00e802100461bfcc0642c980ca100c03383230592076c0da88ea8593100c191828d00aa013c475981b0c5e16bc08e88f0851b0b044a9828d08060c8c46f428d8582254c03482c1040e237cb3f895100aa013c4a080b90dfa382c7068465051a60cc02242c188021c2a034c2c100d20f54027870b07ee09ec4a042c187aa01a41038781120623ac16088f10b5e23dc277832485830f540348207120623acb3f88ff009e014428c801b0466429c479817301d108ce31386290e761c7447d420785920fac640406980d20f6c1f288e280d30f543a882c907d61b2413286848017081c3de800b1a3a01a20cec0e903023752034c9c107ce23ac16483eb19120f744b0400b840e34740054045928e08444fe400b8f7a27043de82070d9a0154011804f00a201ac0448ecd2056409c23e800b1cde1f0c258819d08aa408a005c00b0626081c8158055204e11f40278089019e014c7d680511d9a0b043de86cd00ce0194022806900d600dc0998005206a1edc4109001237a06ec28084ff206e08d41198f0b0b2a4c8400190332f3a1b5c2bb921d1411002e103902b00aa409c23e804f0112033c0298fad00a23b3416087bd0d9a01143e0947d259a39bc01b8133001613fc3a28841046a08cc3d080031f22558c1408d948017015481380511d9a11f40278089019e40d436687c10016210c0dd85011e16165499090330aee28348938924801701447668133006e014c7d6800b0c8640da3e1c0cf09fe21043d081bb2ac63c2c0c18d948f83253c7c880531f5a08cc02a9027009e02240288ecd0f824b34737419d896e12e4819819d1b291f0623e80cf12891bf602a8053009e1bf2317c04f01120154028862e8f7b081c02a804f00a2022410c81c10c5f5ec476c4219a056137c8134207840e08643f689bc84330154027981b0432081c3de86c100ce318434d86db0c4e18bcb3f8013299616b492947bd8fda2922103c219009e022410389c1017221e448542078f7a081a3dfc04f0112019c032805500a201a403581b503b616b47c48e5509be3b640dd8f0e8f7b21e4360921d236a013c044806700ca02e447d81b50e2a076c22980130b5a239c478922f11e5081e02a8cab136a019c0328053009e01443de896122fe18cc47589410422081c75481db023a004c4d547bd8d8248744d9804f0112019c0328051077223744598963135a5f040ed89af055a1f4423381d1019e06140c496908dff013c044805500a63ebc26f8fb08c5f) (q (ReplayFast.packedGroup 6 0x2f3c1e697b9180e179c1e98c0d06962d74571844f115a2a1c12f950d0d7a3742227cd1d0d361c8c203441987a630340cd834b16ba004c5fc83cd18c90f4e1e9819b8336106484c8c0c883310641a58b5d089e2c8c3518c0f21be51d4603956115c51a8e1a58b5d089e2c8c1eb841907e60ee43a89771200a101c5fc8c732912047477b812f1d85113e20c869b089e10641a58b5d07721b043bf88ad1a122a1cb5f8bce8833106460785fd18161a2c1a58b5d0772106460788e1150e099435690df28ea35a46038ae3112a51a220ccc0b0832181e54380a78d62029a20cc3f306962d741dc819b0d921dfc20295f116462fe408e8ec3231a451c9d881a6814f1a2c1a58b5d07b20b741fd93670fc2225c57180a70da60834313907d2c8a301cae48c0887e70d2c5ae83b90eae106460583f30832302c34d86a30fc20d2c5ae88bb116628cc85c8607181e3474bdc83d5180e57bc5438bcf04be543435e896d01e22b8a351c34b16ba0ee43ab878b07e7237460397b907e6303a20cc34b16ba0c7c3258a870d9a0ee43ab841910e2303a325c68b07720f6441582dd07f6205444b842d0b8a5aaa1fdc3b91115066e0cd8c0f07f6192c40c8c0c8c9716341a58b5d237617f62fe8b2287f716340cd8c0f07f6302c18f834b16ba21c413f871b23ea2e721fdc19b181e0d2c5ae895710e1066e2c683fb063e49cc606834b16ba0ee43a8864b236a3474bdc83d5180e1c54347910d117628ccaf78a872bae36b40cd8b2315c60bd49ac871f134e2efa325c34b16ba0ee4605882b0c3f106454343fb87f616341a58b5d001e17548da924d0fd2302a2a1c2650a850d2e510834a89535d641a5c3c7181a0d2c2548b2286970d2437e8b9d0c3e0c041a590c1232205bc417815b078e31c490a864b1d1a4a643d98103030e060c6cc464b8c3e0c041a5834918e2056c1e391af1c4a46440b78a871812121c10895dd108200c45fc843d023a3a942328bce8c3f2b8c30f8b23012a056c60683c706962a1c3aa83bd1e3a24b46058c0f0d361b04325977129a62fe40978a19023a36e405c8bce8c9716a4904901a8c3f30341e384a9a5a2113e2fe8c0e86970f1c43c8c0b069620648bf871b063e303c3518b9d04fe163484b434b878e21e46058c0d0d16560c1a586fd173a0ef457196bd181e20bc6038b230e560f848aa88c9107621942278669179e13a446d964b2eea117c313861f1811113e1e3958316460d2c60683bd15c65af4607872b10f2302c1f09155119221944178c070dfa2e74345844f12721b1c5e78c090c52592a227c3c710f2302cac18b23069630341de8ae32d7a303c4178c070e2a441c2c6872b07c24554464886510da1bf45ce826f089e0b648498bce889f46447eb8293145a02ac1028206869745fc60783c72b062c8c137834b063e0f2c606844f180e1a3c38a95c686970f840e893730c96232c50f8ae30f960dd4180926f1f6e0cfc0ae816f02f6518c0e18bf9069621040f18f2e894b21c45ae441998161a2c3908bcf0d5e074445a87510e4216fc3ab86c904ca48240588a3d094a12a444c9801167a22e416c87f3233e46847a083cd16ba07bc57193cf063a2c8c1ba8419080a27fc6e797351eb1226638a8717180e1154571472189de2f3a37ecb230dfa02548d7882f00ca100c6038c0b150e161c60486c508351bf60f38c0f2d9221b404a41e78dfa079a303c75710e22d74303886d15c5181e3ab83bd113117f61f487570bfa2b8c38b83bd0e42301c44c805d1b62302a2fec3e90eae1c7c17f83872952301c38a868f11420ed41dc935526c62d740f781ff021e21b4b6e8a2323221bf4543816f173a0a340188bf90c0e54dc21e8729267a23241b78a3310ca227c2fe8cab096e5aac60548a1980e1c861f488dd116641dc48a444f87d224b43908b5d0772113a390c82f1259113e1e6907d22721154b1a8627089e2e7434988e1150e517cb998c0b05b20b9439083850e562c8a436cc0d105e301c347871504d222641da886d11922314519878b259e163490480b10836224c8fe8e9291330fcc459907710db21c49b4937316ba473c43643f3981a226446e8c0708aa2b8c04a87171d3e2d74b72875f18160be459183f3150e5a649e395bb14dd22664508c0c90e330341dd8ae311325f7443888b3180e1154450d20927422e7244cc3b9181921c6bee97e490df1aecbec486b80d628f2433c2dd0005169e2ea800e8017002c2d3419f8016067a0f3c00b03cd1946005865086e3002c1b840958016025242dc00b1131210e005892a83eb002c0fa484180162a4a0f9c00b03e50a5e00582968033002c00c4161801605823d9c00b0f65003e005800e8ed3002c3b446418016190231fc00b0c7d20860058fc68153002c054481f80163cc22b4c00b0ad1203e0058ddc8d57002c355439f80160e7a175c00b05d502b600580ac8fe3002c64f42e580160b921acc00b06b11f7600596048faf002caf247cf801636f2081c00b02051f0e005969a8f83002c8514033801600ca038c00b00e11efe0058d2e8f7b002c9fb479580164fba3a2c00b27811c2e00592e48dff002c9d246fd80164e4a13ac00b04e91b5e00593388d2b002c6c1467d80164bca336c00b25d118be00591868683002c1a0462b80164aea308c00b2571156e005928e82eb002c0ba441b8016) (ReplayFast.packedGroup 6 0x1d442798b4b0e3e139c2d044f38c3e12c42df860709e6154467244f3896213ca30fc4b10b7e181c45687511682168438f861f09e72d5c349859509e5187e28c860f115e1194313904b08ea3f1478d45a18a32183c26684470b41181e28c86c90efa16d430788ad0ea21c6c266844724722d042d0cee1209611942d045c98d2e252437045a1823a2c2a2a8c6270c7622bc5b144f383a216fc55e8b990ec222d445c8b410ff234748eb8405161512962c88758887338f44374437881a365c7ac442f84ce58aa1ffc16f0f650f9e2778b1486bb0d744d243d3903a5aa21e8d42903510f2e27c919710ae25321e4ca0b17de068a0eac68d0d5a4a4427c87650b924ccc4eb885f1066050c246855103aa15b4bc68cbd109d0f1638f8cc085ab0e0c10289a48553282c089422fa3ee066a029c1f7174e014c5d4822f03ee2e9c1e5831f03ee2e9c1e486a50132014c5d4876b0b1a2e3427788f8845f129459f41f78132014c5d486ad0d160f4c59f81f7159a501c1de8717117622cc4329077218a2c5c1178a7104de0ffc8ef89a1174508be04c81f7159a501c459907700a64da45d441f780a62ea41e98b3f2cf202640298ba907a62cfc1178b170786560c53882dd07d21a2c356898303364a8c46488c7119a44a441d886510922074b5582d503ee2e6c3948507078a2e3412ed3172e4a02e4279825d29fe0aa21e2c1cd23f610ba0fbc05317520f4c59f822f162e0f0c04c86ad03364a8c462917106021c7c51182c10a0a05740fb422f80a62ea41e98b3f0132580446291710692385484f819b02ba31c428281f78c3e15c2029c09903ee006c0298ba726be0dd49388b9b14422cfc11788ad29262c5c08e8e9b03a25ed418f422f813229c49b097591599014e04c81f700361b34029831f045e2cfc8bf8a7105ba000ca0e80e705af003c2f2422f83ee014c18f8b8d01321a2c00d839307b60e940cd85ad249a5df4538935926ce2b32029c053167e0f6c04c864b14e2099436483b903a207dc5cd822f159a501c4f882f9116e22ec4598815162e42e4216840507320b6432f86650dda2e347ae8ba2845f1c7c04c8053167e192c53886c907720f6c0e881f700361d442a18ba111a622ec45f8865103a10ac1ba87410c4e35745c6405380a608bc1de9679159908be02981d101321a2c1178acd18e20b5c53883e527fe13bc5c642d7a67e100c192422f813207dc5cd9407117622e445f887f0ff220748eb8b9f162e29c48ad82d7174608348a18b8c80a707440fb8b9b0b7e02643458757033648241178761117222cc45f87f9233620740298b9f02ba29c49a396bd08722c5a117c09903ee0ed41de8acd25a2056c4178c712d7a2c5c7468ba114e2161c5d141f783ee0c7c2d780990d9a1564af88a7105ba000c76780e710b507de04c81d1171a13bc0fb92711ee907de5c6809909de16fc5d381f7241216a482c41f7971a026427781f714e21b240e894990a1a16c4b818403162e2cfc45b83b9159a40343a2897c83ef07dc05c8b8c83ef026416e829d03a22e342df86cd09de07dc79d93af1bf107de9a691ed2192378a04cc099045e16845388ba503ee2b343198b3f2a1a47a445f86a3076e237430341f7845e02640fb85a1086e2e9431980f0845f10dc5d18b170e5e168453883df042207dc5d280990d822e341198b9b1a3a5b0420380b9045e1a5c1e28acd247a48dc31387fb2b4244a416c82a8845f2e8c5388b17042216a49048fb5045e38ba119c3df042224642328881110647ac3c795ae83ef2e9404c85a114e207dc59f977117362e34be0945d033507de21b85a1174a02643198b170d820f8c0fb8acd0e3e0f048d79191090e5774119831083ef02645d2977117361684538843717460bdc1bb8f231719026621b8ba30b4229c435b8ba517521c9c1f383d1174e0f4c8a98b3f118e1d543fc8721159a02644f581f7162d1c862d08ba907a22e9c1e98b3f174a0c041e090c128b60e1437ec64d052d1b4e1e1870a87a32e942d08a71175210dc5d1872712ae1b4c1e88acc8da7255c1da897707922cfa30fc4a31719181ebdc8ba08b4321e45d2443795ea2e92020c6bf00810f76655863b0e3e1dcc39e852f283642ec1c7888487a70f741e988c523022e8c21b8ba50c0e187c5d043eba96a0facad0443787ba278c1e9c3b907ba422c3c589f126f62374566815d1742177cb1a9561227210dc5d28a450b1a16241e944a58d4a5edc18f871b07ba168493c819b0b1a1d944e5885f118a422c25246a38fda2e9a30fd0df0d1e343c58b87e514e1181e38e86071af62e8a303c60703360f748c088c521161e2c3f6938b174d181e30388c507ba46045d1871d1af5181e1ee9247174e27c4ab08acc894b5ba437c83f526350f4ebe7819b87a6029c0cd8c0f069612922fec1d107b610ac4f888148337066c60583d3069617f45718c0d16ba3474bdc83d5180e1a3c9b38a87115a113a0cdc3d303360d2c053831f181a0ed45ae86cd0c96187a2fec3cd0335106645680f0814f17f4607841918160f4c606819b06962d743038b2307ae029c54395f117f20f3457191d713e21fda303c5fd181e106460583d3181a181c2fe88ad181d17f61e98c0d03360ed41a58b5d0d4622cc6b485fc8d470f4c60684191816066c1a58b5d2aea0f345714419833610646078453173a))) (q (ReplayFast.packedGroup 6 0x39a409e91412012013480780f901d604c46c940f99fda08dc1208245047a03ec7d28fc920423e3c07c900681d70c2caa59006819f03ac06780f38226364a067c0eb27b6381c067900e81d7405402c80eb1b26063c0a08f071cd203bc0068fed028a03cc804804d08fe1e64120823d1f920a047c740f382823c1c077805901c600347f6814502924f6c1d383670f3208c41228d87204103ae0068fed202a05140a08f0700b2052407990090a760e9cab6953701d639a480785430972401c16780fb0f3103ce0a08f07006a00347f6901501e6340c3d194e681e705047838087001a03ca0a0c00d1fda0164674951d02f6146429d8cb5201205f46c9957f0302381c064901b202a403c80b84bb05723e0a079d00f01f602fa006c0591a26265438180f3001a4012079cca9277e0d7cb1395650b5e0c52012c9950e0653d41b0824b1aae2be4664802b2aa900360128e07001a06fc783400d804a381c1b380591a262654674809b2a3a05ec0be853b06920d8480a8e691b2640247d2813f08fe003411c87352041003606489050f321e740069444804b01640129734817f5884803402580b255fc689814929ea17549ed970903560094194405980b23e74a8e80bf197e079205fd51d2be5016605f8f4f028e050c80480bf1e9e17cc7f6814103c640541d3837d255e4f6ca9b9007201e364c07980591b6d0df60f19015074e3d3c05f85f306ce54dc07941e38286402424880bf2aa254020a1cf4f03c6547478381431fda06c40d995011c0e4014012903d05771094001414383c654747838f4f017e050a0f1c0bf2a6e405423f8f4f009a02fc2f980f3028f5bc4783814383664efc80240f39cd203cc80a40fb9fda08f407d40f39e9e00dc7f684251f92050c9098fed046e08f47d28f8f03c6546c52140bf9e9e17cc28c85310a7640548048143009a11fc05f8e69006e03cc7f68f9d13b21534427837d29bd03ee15d8f8e81e73d3c07d81471e0e589c80281b901e5051e0a380bf1cd214c480a853b201211fc28c94f6828f14c47ce40fb9e9e02fc0d681a32c4e49fc07d8147200a06e470341478aee5744bd940f3a7b6381a05fc14701e614dc68980bf024d0e9e244900e868b0adc45590d7113e00ac1ae960e85773fb46898237048209147d28fc905764082167c04d255e402201cc137009208f401c817b031e3c1c6c98ec7022703548074063892a17247a78d13022a018c0a981af1e0e03d448081130e3e1cf46e582719b92119a031ce69092a17247a78135009207bc2f98d1300c61ce481084730e6e0d142a587110f6e06dc0d78005200a3c1c1898b43074e09c2031ce6903de3fb403193fb059d17ce06c900e8b93175c3cd44df83023c1a15cc4df2afe381a07cc1e30c02344c07c85c91fda208c8028bef15a63c1c0de8ec281f318041278d1301e603d407c955705720adc07445c986ea0094016824f0fae0a048078d9303c6082c2f988248b43036423e961527b6137c7034551827e00dc2448b048a87244c9f14179849e05e215dd3e5005a0aea124c24902f10d961b28406815f0b9413286a720ca0a4c057820500cd13f66388a6d081513ce31486128797163c1e544e78a2a00c225ac3f10946059cbf486f50dd21bbc37b866288d702e416e86af09de185c44a87df106a44dcb3b445988d611621a9c74b09460d4a226d0ab18550ff610987d912e90d0e1e395da83ab12840ea428989f2465c925886884471434b8c800a843b52ec0aa85e482cb175427340c18c7623040b240a78c8201f44074009915a1b243a8800916c6087405396c101821c7440d863922f64aa44b992af23a20cdc30540c18d92029ca3d96c100122d8c3bf88ad096203040e58223168251c42798b5a81831b24053947b2d8200245b1877f0efa22b40608223896a18ec15b86e2818312c45a08223051204bc096918d004a01d478a80c12e910a2610e84b10fa25a0c9ed82c70aee36642268620814f22b4364877d0efe00245b1821d051257c43a880a70e3a3bbc31c917b25521334163873b11ae175c15640a78efa0ff414484fd0e261c7c5ad80a70bce1bd432a8b8106862d4ca4d8b7489fb4aa43e184b121421d44266877d09ce36649ed82ad17de5c32273c5d302c10ff63be97b505131d44258828916ce1c6c9388d6d04462d0467696a32d062fbcbd942898b6a23a43ab8f2b09cd00262a1800909fa0ff414495f116b50ff61fe8b4b0b2a42c4434924b033513f60048b6684472d047ba40098d920a242a885430b4249c43bf877d0ea212c400496f5205a1a5c2e4818d09fa26541564009abe249c430786c90efa1d445a080090d3a13f464889952d050026364877d24e21dfc7ba8751044602f45f8900f0846002415e87d084471d4439f873b0bda610c89082230a8214443e897b32d051686938877d0b6a1694b7a8b6f003617922a1c2890d9212c4b60947b169a2dac0e8854316e249c491c8b8e8a871b24b60947b16d607443a88757187a4a5c285854316d9154614486c90e361c742a896c128f62d345b88b6d2fd62daa2a8c71b0e260a245ad95f116ce139e25892090d261d6c45e878d07fa42c45a542898bd21b2445684e70aa21c4c38f871b07fa51ec053c289245e029a144cb11158e0a245bc45519696146430784470ea213342328ed909e7047458644e7915a) (q (ReplayFast.packedGroup 6 0x59c43091e926ae2964ae681e283e707cc1118d1d07aa16bc9808b670d820d241188a0303925adc1db850514562bc2118c4b50d0e097c0b385072e4e21620f9c2231a3a0f5436085af2602079445685ad17be2a0c5ab850704be39fc1da8d8103c70e1434d94d305aa019c02081f303c5088e2d7930103ca1284456822304622fd45418b570d1a1ac4bde885d10c247a466f4231915a2a442d788ad03ca4c0411185070a125adc5c3422398862f7c54c8b710d1a12d20f2c8ad1736141c9808b4683bb174c0b285d50b4616942ce80190b4e07743609771115a4df4bdc8af503c739b40f18bb3186a2f8c54e8b79189e312c24f80b908ca1af412f84e523d6199a0f1cbd900a62d9c5488c1d0d2212d20eec5d50ba600642ce80130b7907561f48a1d10be014c8e286930dd61bc499e41bf8d821e1a0d1c6252b961882034c57300d1051e2c781d4828b1c7c5de93628287440c13586d706dd05062898440827b1c0c39e40a78e3e029a09bc3b70bf904d63a688a682631d4c11141298b360f3a00ec66f003904661ef82aa82270fdc1aa410b848e2cb207ec7551f2d03ee3458bae81f3106c04a40f380f201fc2ce820681d745fc65840d981ca368a065c14915fd03260b78030817f068cb9081ac81231a64269406380c61cfa043c5ef0e06018e019873c80bf049c096851101fa328201cc0bd0e7d003601c800d0be63d3a006c039001a3b0c02f8e07019206ec09e8d9280bf4f6c079803980c6017c80b8f9d0072381c0068ec30376137a01cc063202a0e9c02f8063010e40248078f9d01be018c80a800d1d8600e4734970927b600a40418d93017e0244065823101f6055403340cb806e56acaac409181be505402f408780be018c7ce80df27b655fcb848e711b264ebc783809100be018c689900f202e021c30c8685099e5532043c00d1d8600e47348133200e12e42a1405f80be018c80a800d1d8600e473480ed074e48b202fc063202a003476180391cd203b409980490a32147c804810b0f6e017ca7680f880bf003476180391cd203b4099810b0f762154031901500be1552031c0871e9e17cc0068ec3007239a40248467035e06dc783900518fa000c0658e45201e018c80f40cb846a090411d8fa51fda109c7c74087828e016680f900f001a3b0c01c8e6901da04cc04380cb01b252bc0be8e071b26077402c40d98196021c006926108cd032e0068ec31e0e032c0d78f4e81973c1c043800d1d8606ec9d78e06810f021c07580d91e9e003476181b701964012075c0eb01b30364aa18e07007239a40068ec3283e038cb288d9281d7003423340d9a01e03649828f4e810f021c982900f001a3b0c01c8e6901da04cc024879908fa45048044087a01e3d3c06c800d1d8600e473480ed00925e2c031c47d0916120c8049021200e14bc9ef4039a01e018c0068ec3028a3c1c01c80df0376381a01cc0391c0e0514783800d03763b0a01cc0eb028a3c1c01c80630326407c2eb818f1286364c80384d51b32021c06a84832a262e6c3d080630bae063c6c98035029e0034761804902321e4c11891ed1336019c00184991d3103ae0318193026a40542448d9301aa406c25d81451e0e55140068ec3009200d409c87a30f2e3c1c031800d1d8606ec703800d1d863c1c9d780cb037a4012065caad058e03ac001403980c605ec80f8f070252401c01c9015090a003476181390a32018c06585bf0a9a04d44278d930f420502065c1431e0d00e601c855700f2032c031403980c605ec7838129200e00ec0068ec30092344c0c9901b031e364c25f901f10fa04c40898fed0072551409b8f8f0f461e5c0bc82410005051e2eb901e8253344c0318129203e063c2948147005a583c38f8cc5197200cc1484147831e12540c9961b2c821c7465292e7001504a6094901e828b05ec031414380c6053c0068ec303765504703412980c605ec78381351b2600d40068ec3202a04e402481bb037a381c80283a70252050480793af155a1e8c06a82c7000603ac3cb41298252018a0a0c0870baa403caa4901a827b05f47834135831e018a098c48508f64054297900881f34abc8034063801a3b0c7a7813100c640540068ec31e9e04d402480f5030e406c0c18d9301a206dc233900518fa403c0018489097610947f6942b2cde3e3a031cf4f001a3b0c098813d200e407c07c900f0ba6060c44385f102821c7c0068ec31a2632e466293df1f1e402423e80628283407c07a800d0b5631c4bd98466827b3d3c0068ec30286407c07c900f0ba6406c25b84831e9e17cc0068ec3026a01246c981a9036e119c8028c7d000610947f68c992042090c69540f9801a3b0c7a7813d02a6407c0068ec31e9e04d40248d132036403c06c81410e0214a42b2894308f2124424c90072012408439e803b086612dc07c8f8f047e4a2c22441419a2605040a28fec8283403c80d814102a600347618f4f026a012468981470aca250c2488499200e40248108cb9007612dc122871f0b4217c20a3cf4f02a600347618d130aba06bc78381830be21c7c2128cb904e23f220a0cf4f0282406c2e2900e828b2e441944143830604c20a0cf4f001a3b0c09ec187026306bc78340f9972250aa006c00d203d03ae11a8fa4819f0b7c76340598302406a006c059001a3fb40a08f07019e175c2988cbf2a02) (ReplayFast.packedGroup 6 0xec20efc30121c631fc18090e303be09dc88941df83be0b1e9ac840f05da029a0efc301220a077c3aa871f18fa269cb1389dc83bf0c04882962718fa438c0ef89dd03ba0b2a0efc301058e438c0ef82cb850206b20efc301220a529438f875527321ce420787111dca328c0ef42c78602441411e84dd2c4e31f44ee40cd819a317a15cc5a9055707748da41ed8eaa29b418083b122260d740f6816f051909460bd909d04a24412125c38f02223eda123c24b048e0cfa14cc255111d0a1e737831b1f21024e049828682971ef4371405b8bd6016a012c14b0049094e26a80288493008c3a1413da7b60b3207ec26904a60ec438180fd23220c1c8d08197027a57641a186a104920554a5d873b2d5a349c82d90630596412209ec26904a60ec4183919101fa07ec09e42718b26014a0fdc155133d04f62f781fb0279094e0be80fc83f7094c14d40fd81fa05cc13a40fd84e2078c134971720ca03f4a4581fb052108c62ec800e83f71d540fd824906721ce439b83b10e22349c0ef85d90462309a0fdc1fb04930034124800283f71d5419c87390e6e07ec1d583b10e220f540ae85051a4e17fc5d88b95263e3d545e4427184d2522c148827106720eac1d89627053206040bd82ab1336418c775905b1b4e418473b8e330272188a155c27129160a4419c829904d20ec40c085da853309a4a45829104e20ce41d8971720ca03f442d8173126a4352138cdcb04d24194a4582910bde0ec40bd81811326397c014426b8b26066a12bc187073d092620f8ffe8473026c8a381ac83c739043be41df8af216a20dfc1512c8506de7738f7b303a06dc63e903282f31a6426b40458ea201120bac0190bc900a66cc80528047008c11e815503b21ef40df4023847a05540ec87bd00461afc3c34023847a05540ec87bd049209c472981d308a6004c135802f004621e4b064023849209c41c48e530026114c11e815503b21ef40e9826b005e082c01694a300525c2477286e308f20d24011817501ba36d40f1859d02f205cc12b817d02fe142c14e90191cce402c8088fa31b223e3409f823903be0ff20f1c23d02aa07643de8ee50dc61cec38180130b7a176c0c081992122078a135c4772e21078e1a3826b03c509c611e815503b21ef493686e2849308f40ec80a68437086c4649181058e310210dc87f107a308a0f1c73b0e060dca0bac23d031e05440c992a503221ef47298935002e1e1a079c69b0531037657a858d11aa114c00980dd180203cc0ba8c2b2f8246d4bdc819b03c6307466a8b2b0c4e338c39e871f15d505d62c688d501ba308c0098c0117b23c1415580f381e6066c2c688d501ba004c6008c230e5a05d4595821b18565ee460e8cd517b2338c31384650d6a213448c8aeb0dc62a4438f838d05da207a10dc0dd0b1a23540ba801310f20fe20bac0f30336114c2c688d501ba004c1c48175036a176c0f185bc82eb16349528739296903ce2c688d501ba03cc1c4838b070e2bac0ba838707160e2495287391dca1b8c0bc82ed04ad05d62c688d52f8230ac1ba8207036a1ef40e58dff1dca1b8c2c482d902ba0fa40b9821b16cd03ce06e858d11aa5f046158bd91846004c600846516560fe4a5088c910fe2144313831481bb05d42c6845300a6164c0cd97c1068e004c079864d0c9e190ca3c94190f86081c11e85e100ea1ce43998cb704e21b0c1768bc71cca0504124857f1596164c0cd858d08165a7c65281a501ba0ab2138c45300a6164c0cd80f30c9e19343e1823d0e7205d4be0840f1596114c029858d01e6193c32687c3040e190ca3c830a81e705d4079858d08a6014c2c9819b2f823b9437182b91dae1d0c2c485630ac205cc1758270857316340ba80f308a6014c2c9819b2f820c54315827188120cf481b417588a6014c2c9819b2f821634009887902ea516c77286e304e209541c5825702f109c676b8743027a16242b1817326ee10341b6417590f2163422980530b26066cbe083470026193432787c3047a17842b187390e66181447e840d144605d437f857d1c9a06949a282ac81e7163422980530b26066c3138ee50dc60b3c12a80f328b60e2c0bc82e904ad05e62c48dff0ac205e415c4257a8b601743718ee52f82114c009817326ee103412b834f08b609c42f2849b0f850d3e01781411e261c0c850425788ee111c01787031e2503ce167858d0c4e3b9422980530b26066c009831504ae11d486191ab01e616240be8d98862b1b8c12a88271dca1b0c1768207036a1f0c6ff8c950b1221cc0b8817f02f659c4b0442578c4e1b8c167825506ea0b642c68ee508a6014c2c9819b2f82095c2c487010a2637fc40f9641061703946cc42578b26066c0b9926104ae104410c8bd516362d2c1a78a78859f189c155c6e305561d0a163d78f125109262c4871102e21b5c19795852c1105e62b085d702f200cc1248089010e156c41381ec8573162472687010f9e0692155c56304e315843f8426b8d36331a12bc1730679086610c8e12848b158c2b087f118c108dea6585d9001e174c8da8c2b0b3a066c2ec800f0b1a004c11b8bd8847b17940ee85e2846f0fa411b86f11ea244d211bd6df0a0e3002118c00f0bc1088e32487c283e74bfca5641e584ae49643e180b1092e13520f1c8ad0b5e16b40f284a12602088c3608d1d07aa07cc54c8a672f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x21fc42490b90f8e1e3440e85cb00a210ac2168241017600ec290874702c6000201dc6930a4e071c37386f3008e5cfcbb786650fb63ba401d84c680030904024811d07021ffc400879d0fde46f464e955f0002131c10b86650cba0e740dd82b105c5058e12086930e5a149c224811d0702200442291bd193a557c91984c70c6a5e6a05dc3b907b61bac37c851d25565dbc0e3816305c61ebc05d47078e2e1c5456146bb91b228ac2dd40d981b210ba1d6c3ad0ede1ca43ba91cf0ee22d8c35d8a670fca57da1d6c4d7118a1e2c0298715246248d406e831e8707039ca0e42bfa32246bc1e1887300c9053e07c82bf234103561e3800c812f0f6ca11407180e2076485d4071831e507c0da8561029e064403887010e0e1c3c15486ab012e3b5a038d41f032215840a780d50e061c240388e9d05510356a0f85d702f606440a787c501ba03541c1877c81ab175c2df83ad20b6369c6a98f1f09760354513954520ce1ea42458f68875b175c2b087d7075a1e6420643ad875a27423ebc56105ca349c6a98a268f8b507c2ec85d720c51e6e18383ac8f3303f4172907e84fb2f9c62d8a9f04fa30da07aca3310ca17e491f81ef05b203d23cbc49902b2019a372c5a715361c5434786e489cf1d4c273800a8cf7009c015867a8f0f15f43a2435da1560d7210dd0ab04350ae685582b8817f42ac05f4459a1561162285d0ab0a151dce8558cd88e0b42ac382476ba1561f12030d0ab00c11d968558e308ebb42acb83475ba15635da3acd0ab1b011d5e85597208e9b42ac7a3474ba1565d3a393d0ab26211c8e855975a8e4342acba3471ba1562f0237ed0ab16711bde8558a6a8de342ac90446efa1563452374d0ab18ad1b5e8558a128d7b42ac50846b9a156256235bd0ab12a91ad68558b108d6742ac59946a5a1562cc2351d0ab15391a868558aa88d3b42ac52c4697a1562a62348d0ab140519f68558b568ceb42ac5ef466da1562b7a333d0ab188d198e8558b708cc342ac5634655a15625e2325d0ab16f1188e8558b068c3f42ac5484619a1562cd230bd0ab15f9184e8558c5c8c1f42ac531460ba1562c7a303d0ab167517f68558b7c8be742ac61c45e9a1562fa22f1d0ab154117768558a828ba742ac62145c5a15631aa2d4d0ab17e9169e8558aaa8b4b42ac5c345a1a1562f8a2cdd0ab18a116668558c6c8b1f42ac55c457ba1562bc22bcd0ab15ed15ce8558b028adf42ac2d44569a1562e5a2abd0ab14ed15568558bb28a9b42ac625454ba1562a922a3d0ab17d9150e8558b008a7f42ac61d4537a1562e0228bd0ab1655143e8558c1c89d742ac61344e5a156308a26fd0ab180113768558aea89af42ac5b344d381a6489a184c4b700a509ce18496f32e3214042bd866c810302041398569076612ac256830f861e00c21d7c173075d133e9ed826d1c81130e0a7818f23da5c5a24dc2ff26c654dcb269110890b4efca9b936286770e1c19d83cd26c50cee242833b177d12161c383cd1349120e184967288ff15642d785db2f0a5dc40cc8197070739040738016848f0bfc46c8383048e4d8ca9b836e88fb4ebc2f2447b90c21f34a8181c486bf05cc00f40fb87d203ec35c85590b56167488b815d0a1a14fc08a85dd0396395c3bb40fb802642ac3a9850d0136166419f966d0b56167488b81010a1605741af871308e6275407d875d116642e45a583f51ab62b6a239d0ab17b1119e0c9817b0b11116e0b792ee824b418c092905a81e322b407844579b9a0c7a225c72b2735112602680490a4d093e12793f0887f05ccafb44338b2a0262164c70b2e0a05cc2ba82c8884f1ccc5f8441b8ea61c7c46c860528b103c638f896501e1104631892611ae1102627789d6829b053466043f585f20fd41cd43fd8bd21acc26143f9876e059c1ed9410879f141c57042d38e960b4a1d3d06320b612dc824437f81be03a21bec6c3138d0dce0a985e486db07341bf842a86bf52142d58101192d022e17f95b120da089404588c286bb0cf4961858d001e05d42b785470036310c6368c5106aa2fd219ec5d506790d5639684ea869f0f340064345912247bca56433f91b2026a19ec5d300310ce6096812f00f600b4015822703450c8e1f884650172382a080c70f0612040433e431ba1665bba18ac2fd07c2141c0b393710f9219ca00bc6c92686005a11cc2390895026e04d93c486230f84594430b9afa3dfa04dc59d0b56521404d94f30bb90bb60048a6685a70bf41f685070cc25ef42839730859f0f34166c6a7016210bc3ee42cbac6e115a163c3a503350b062518465271e52b214cc679130a53bc14a4297891256aa13dc0110f11095e0c2825684ef23641e24207919245520efc67505a503d696080b11e81025e03f80771dba019c3df903880cb0194afe80651cca444c04b93592449025e371864d0e723edc088829680cb0c0484881df02221bf404b81df00ca05cc0c38301053252944138ee528b6444c20782ed1946081c716409783be01940b980f50e3e1b0468e83110a2e10fc1f1406586021c7c3aa8c970e2209ec160850f04ee01948da8097134e333439d427786461c7c180875502220b1c2ae8ccb05d632ac2078345070e2c92034c30123321c7c3aa83b128721a0c034871083bf077c360830104ee1df403290e3050252940d681dd2e4109de18090e304ee) (ReplayFast.packedGroup 6 0x1ce4118822d1275032e0b480cb001e07745cc83b50066064c9b18d888197020c1da8175019607d40d181fd9d5e3dea0fac6a701621a041e8417582d2020c01983b50006107c7f88ffd081a5ae40d140cb80662e641da816901061c7c0ba81a32066353c206840b057a0bfc9b1817b20c6032c2e74175876a3dc4166416980662e641da83d5082e104c6cb95f705fe4e641c3945928065a3ca9b822502d2004c2954169870e4e641328f45098614aa041c0331732020c1ea841b2bed010635f869b0c76092402083eb0e79020e041803317320ee45b4956102d20c7c9718f2b00a6132c5a54169aac22d84b4e833f075a2d6a08cc753070a09da041c0331732020c3a98119071a0e1c304408380662e6408c838708162e6401981190ea60ef4766808302d205d4087832882eb1d4c19b8e6f070e0e3c38f83b521c63e4418194250e763eb4a5f82792ba618fa0b4c387071a1c7c39c907d197240dc38883371cde0c141818f91000a509411f87b71f5a1f547dc822703fa21ac2fa90a12045020e5cc8033077204641de83b50a2614540fa8083066a05d44498f912c821ce42ef9023206e17d45b040838a261c3c2b390e31cde07fc00280ed065a139c3d88f0b010605a20bacb99070e0ee401983b5066a224c02985df242a3cac81183f71eb240ac80e8175096e2dfc5bd9287161d0fde0c9818f1b31046638f83b51ee2151408c8ff10842107c7ac8003010e325c882846700e2334a08cc40b05fe23649aa935928b6126cb47903a806704640198b99236a0f7420c844e81b316440cd4033877200cc0298009002e03645cc840726b209145b2403397320ed4019811981b20ee45b240338d4e02c421787950065036606c8b9907720ed408c805307ee0c7c2778b4a87ef1a9c058842f0ea21c7c2d183f70fb9046606c83b909d22d2a06ccb990772036402984551e560ee406c80530d160ed408c88bb10ca5aac53396b905b22d2c35786d482332e641dc80d900a60ed435380b1085e1d4438f973d0b1a046453386c910d60fde0878bef0355046634596ab112a20d4971819b26122d2a06ccb990d161b341dc83b509620bb4b558897105a1e2c1fb819b023248d418f80170f2a568cbc3830301b24b1a08ccf2b1e5a41f42ef8b630c4e28ac08c8b0c87ef1304c03844322723caa0f2c3e514cd00ce360869b0b4602c4bf697970d020f4401981e487675ee438343a182e615ba1cace2b0b8e38a21c0c36b2c4e28947bc435f8e5a13ca1aec07d00ea157c32043538d1e12d2036c55908fe16bc42d405d8e3a114c1a38bc300da190c72984950e7a01749628336867b146408e913c85c707d491d42c1a336128c89a856d0dea0e5c1a942b19c7e064c77342a387ee047415191c6848345c43c584a4817740dc77681bd1e41005e5a28d1d0176005c85a983305c609041588c331536313423280b90efe0cf49d7804705810cf619e8fc502e90cf67108f6d1136498448f42e38176005c1588be08177005c05d801717ae60cc85a801705c6128c19e8a67152e5f34bde433d802e02e45b2832387e2059c70992611e150b8e2d485d30b4e16642d284a312424884bde42c18cd22ddc54d8be105820fc405c92af19e6383c7068e09096e2ec2160cb7718662a6c5f08323189908760be880c802f60cc00d821d002e016c31898332de24ddc9a68aca802f1dfc0ec82c102fe005a160c1d93066006c023877f0cf219a410e875101d2329ca51802b05820034a0e8293130a3d7c7f5832b29560e5453342c1b066006c10e80e9294600ac3a88ca703b2011c3bf8195283a19e43348295130a3d7c7f5832b07b6299a00bc17d002e3902158c5ad0f01090619e8780843b11f49d78018842f011c980934b17ba030c86d863103e749fcbd0927c82c73dec9f99032808f4c0405d8163003645fc02381c7a83a07640ba4047808e02ec1af917f02c60f1c00683bd03ce056c134801b00060b7420a81c718e249bc897817502fa060401441c7949629545298a4d023a23948ed40bb8176058eb768050817702ec1a48401275502ee8bf80bb16522ffc5eb8a8f0466308205dc04722fe0d7c36292c326fa0ce459480bb02c6189422f8bff03362f5c54787311095058e59481dd28de0f1c0f38163034709c40cd416382c62b74577811d1b8602e452b4163877a0ddc7018fe903ae54fa05dc6c526fa45fc1af87510e3e0f0c63892991d1a068c5059467053d011e980804700a31564028404789be45fc05d804724c24c048c6815d06be079c0b185a90c1616842b4801b0a0e12842b888610f9a19cc0e5823c82c7058c2d386a30aae1abc28384a309d215c4160885d0dba1a820b1c3d50172058c594859b023a4c7c386416381720f5400d81630d661c8c2aa84e91b81058e05c8507094615c40f9847b03960d72023d2ef01764c048bf835f06020e840b189bf1652174c2cd80470c46557467185c482c71c0c2f7873b17ba3254a5d87bf03ae05840d340bba60245fc85a877f30661e04023867902ca006c23e80bb07665d0407440bbb06645fc98090b5008e006c11e877f0cf24d2c3c0816502fe0eac97d85ef043a1cea023c0470ba5014623f8842808f2ca42d385a90466166201dc6fb00b500061ed81d10d2616541dc93a1099222d461e88bb117222cc45e88bf09ea13e427d88312252)) (q (ReplayFast.packedGroup 6 0xed47398f59000a40bc0aa8d2321b6037c81583671c2603343d1879f0f521e843d58847206a009410c80bb0aa20a5c73780151d9902ee691823b048608d47c890371f5a180430d94191af214d2012c48906ce000c069803527ba0b7416d8feb09fe154414b802509760ac2024c1bd076a39cc7ac815503f2077c38f8313076a39cc7ac81bd0006003c2df80e3000a40bc0aa8d23031e39bc0cb817d027e40cc785966b01de1eec4088597206a2654766902b0092036c25b95192046090c3e080ba83bf003c26e81bd076a39cc7ac800f076e063c0d1817d03f61e6c26b41bd862e3fc209ec4f909de15a2099c0bd0e8503f639f876d0e85031e387827281133c7c0de8eea80b340d471981c11dd5001600281d900b2022400280fd018e175c4e8800502ae0224099856103b21f0c6c5813d1b090226099800501fa031c20680892d72102c2eb85d900a6354c1d38495258a2d0a044c089000903f609980050bae022407e4133878e00142b080c70bae07640e995f71b11031e39c80050112001406386e30bae011c1c4977c818f00142b087c28113039c02cc2550369001683a873902ae47b4371808903f2076cab29543018e04cc38f800306ce001414e93a903be3bfc1c395f713a640ac81b8d951d9a122c121803506562ca408b87da800b055c8f681330e3e0c4c39c808903c602f40ab91ed0006550cab281f900b2105400181571a4640dc6ca8e13010a0334a4087a30a661ed429680e91d9a05ec0028e6e83c7000c01e832b082a0162099c15703b602245ee8737017a04cc317947e8267142c02c410b88ca16a2044c08900b202f483a408982ae076c044838700f2039c0718739021604ccbbe8751076a078c19b829083c714a483a4133876a078c5f985c88217039c071871f076a266c205840f0eaa31c484f830104de05ec5f7816f213a04cc168810b087a58fa099c3b51c81022639c8157283e01e45ee873706ae142c3aa907519360aa4044899b06ce000c73b90671c66076c121803700ee038c654905b1b4e3bac24580850266134a0b0c23702c107b60bf800c836f03747fe8003084a3dec0eb81d90295069e007800c83470a1c006419f82f6095a0baccdb1c8e067a040c173010105ae0079800829f448c9ac914681e7315454f8be7188a0d4c5bd40f18eee455c0fb40cb90c222fc2524069801e01a204fc6c11a3a1b841ea91c880d34c6445f881d055d019636983c300d1010631980f0806709a43aa8a6d03da07fc146400f801e0192011c7031b664d3404394090bde1f3c2b785f0801f008c0078033076a027c84f83b50066003c011809f01960104079856f02731bc46d440f380660ed4020800f013e032c125816b024e03cc1ff892e81e715bc0bd86f11ef6108c0db409f84961d541c3939926aa4d64a2d809f0932120c2b2861102de2102065c0330046019e18091af029e4302032c023001e01042dc80330082003c04a86f10ade418a02fc2f12419008e0078033076a017c68e80670752008c0be81811a3a1b040328633012a03ccb8b81fb12be3984129402380ce0ed4019805f0d8246d468e80650046003c02080950eae1bc492040678066017c007804100ce0ed43608d1d00ca18cc04a86f10ade07f40d38cbb2529019e1da803300be1b0406583b10e061a6c32840658e3e019443986510ce249ba02fc3b50066003c02f806700825af4638808384d24644417818b030e15bc8328fb701f21a9ca0486ab0cee393ca58406780be00cc0078041012a15ba02fc3bd0066003c02f809500ce01045798acf0b262b6482c406780be00cc04a800f00821bc40208033077a0d2c0fb828915d1017e02080330046017c2c884a880bf00cc8d783d5105e09a4033816b02de0574011871f26020ed4125805f001e020c42087b30ad607d4449837505b204e40ba8c1b172641620bad2cf07a622fa09ccb27259e2fdc45f4083806646bc1ea882f18e21414b5e9301008244bc9878e8d02d2020c5948b2700361c547248b2f11da2e6a041c041010604e45cd88ed0e2a2ff20b4d61f01f104e66188c33152a161c6174083808200cc25494d510c21f349c34067a32200ca011c31f001f00cc007804701ba0aac360824529a6008c12487bd03ae07f2007c3b50066068c125830102ea16fc1de919108b6003c0ec8083030205ec0be909d04a206d403395831cea08e43d9905f08f23b9c09c800501da1eec7c98855208e154c9578e48801f00cc0d1830108b646bc0208175001e3dec0fe8423070e000c86085e1056e57740b441f5a32218f4392892e836f06dc00141a382ea0ef45768033012a01040ea819a82eb00cc02081e7034505a642085bc819709a40194083860243049cc817b2321010601983b506b6014c041804100660ed438581730b1a11a41de8aed063e3f94528850315a9020e01983b524e9010601983b524ea1dbc01983b50e1605cc13a85750b1a0d6c2348755077a41fc6398053063e09fc574403380662e641dc808302d201045b4831f03364c842c88053139611544628b610f165eb2020c0cb010600cc5cc871f07720ed41c68387008205d42c681a308aa1a9c0589649059a0a3cb2e84d50d0250b4087829f2812214c24b810b0fc505d65cc803302d2032c1c3817503ba36220bac40b2065010606e80410026008c43c8b631f8a) (q (ReplayFast.packedGroup 6 0x23600784ea810b003c1a74081870e126a03fc00f01a90136801818d02fe02f42e1401980320032024c1150376150428289c2805f3d3470281b92005008e240827a8003008c5a28d1d0002000c9a6802f07060214208937700b500be5a28d1d0002000c9a694090046005c2b240018002008c5a28d1d14f6000468e8023168a005c0178c37152e0f9405c81d11eb24ebc709402f85ba008c0008b45150900060118b451a3a0004026809d00fe00bc02484ef08ca412a024c07f010200045a28d1d00920b74001808581c25072024cd1d168a1dfc0118001010a00bc040935900fe42d4046808f00920d843a184731eb62b52047c9850cf219a40478383281d023e43394bd005603f40959184811b02040268001168a34747f5838301760b0c153808e810b020404e8001168a42d48ec80cb013a02142328b1a810b02045a290b523b201fc04e804d000202140468faf04222c6a046cb450002008c68e802e810b13bc03c86270c52527459382111f6101fe040800100fe0f94817407f813a347403f846517ad01fe68e8b45004600040179027009a020400080230efe2d1468e90b5005e021400183831eda171c825402fa16a53c423b8475005e01fca04808d1fd5032e1ef9312810342d4011801b013a00045a28d1d002e1d44b638081001a032c285871f08361814243918b1651032e040801700465b1c3bf8679075d02060408781002e008cb63832500361dfc33b8d1d041e4ad2040d0b500463f1400d809d000234741f280810216409a040cd1d0efe000404e8023003642d47e28081076a005cb63804d0cee0f9408990271652119420d8add03a204dc7ac837503325594abe8108810302045aa409da16a3474011809d0036308205dc3951bd1027605d804d00022d1468e90b5013a000ca048383058644ec1ec871d16c61cfc8d793011b6502ee02680010efe19e45a28d1d216a1cec3a1871f013a000c6d9838305860f643f58b62813b0b74610408f9f663ec42e38f38810b19a415082a51f5e38849a28298810311941f29026809b005c18f4001802e0c7c011800100362d1485a804d151a01e43138629293a2a2a03cc4ef19a22eb4834404d968a29e2024d25d204d00065a287811a3a42d400b8a9f154e2a04024800114ce083c04040498b4e2a6c372859115460d543b3871d257900065a2877f1a3a2a0485a8aa708ca169c00b8a9f004619a41ed8001204e29d42cf8cf2804b17cc2f482330c25008e5a280230092299c01296cf1a3a005c02680790bfa19f420884ef01724ebc71440798092009401196cf168a005c20893af01d205fc0c08dd516be16441f9404d8b4a2dec5bb84110b224ebc0ce4049804a5b3c5a2801708224ebc074817f030200346ea875b07e2006201cc613264e1862012c0390ea21e042988cef0e3a009401196cf0efe1aa45a290b5002e0034024804d14ce1d6c2a586a10bba1a8c2f186890c5213bc160968c809b1e040248025001a1d442988cef0e3e008c3bf8b45099e1bdc9598758809300940d340398ea21e042988cef0e3e009401196cf168a34740068ac50b4e16942d4859b01720c8a012c7810a761d44298814f00465b3c28c877f0cf219a45a28d1d002e009427580390e3e1c740798061009229a4091804d177206640ca81db052a53ec129404d9b9a063432381b31eca392c07793e11eed01267379033033206342b781a11eb23c2c258920f1b2900e64ca8038804b5b3c3bf801700922ee40cc8195004a505c378903280931e0429896cf0efe005c024826d009a17ac0c686cb0de2058a026c2c3063d012601287810a62000c7ac82c301ae1e0429d9027009a1d44298814f1cde04ec01b902f0a3210947ec8ff10bda40da012c0232d9e2d1400b8003063e0ed4012868b0ded009637b802500921644065876123d222cc8cd888d03c901261ed8b4e804b13bc0cd841d2d0d008e3bf8017078e4bec9c0802322ca039c10e40238efe19e41e383ab2696347498096cf168a005c0128095004500963bf8b450cf2347410b8aca803300541da802500923d642108ff100f2062c0c18019010a5c3c140829e810b05b404793db0c6101e60248f5908423fc401283b500f206b4042857702da0c2c047c11924f90216042808f076a01e400c8025002a348c75b810305060ad2042c0491eb210847f880250e3e348c3188995148d01e60248f591b2a03442108ff1004a1c7c1898015021e0cd47c880bb00f2493c7098085013a1e8c3e990d31f5a355c31840bb82a209546919569100a40d2024c3b5002a00940bd96b51cde05f46ca818120660c4c00780490b7e1f0c05d8053097640aa05dd03309622b44817813f1fee0432024c04902f60064737817d1b2a0604819801501ce00941da90db17721bc47f88f711d9a12c469297b30f6e347c709404980920054012817b1cde05f46ca81812066039c18985011a4240bc09f810d0f6e1e94634902a809305ec01283b5008700bc33d4025808605ec01240439eb210847f881bf004b142c00cc015076a00647f884211eb2021c96f4019876a00548d78173072639bc00792df04d2574404a81f31d9a00647c881a3077e010a00cd26d02b20554140824f035a10c400c87a6802b01246ca800f002a40d42df81dd206640ac25d8c691fe61ea200ac003009236540698035037a) (ReplayFast.packedGroup 6 0x464084941b0ea203ac0688427037a023c399815302860874256857d0072289a0a1c407028632b434285751e4909c64d88bb5035909be33782b503f509b623692b684af165418f424f8372030a044c0892069078e0eb81bd047105de1278de482c7083c061409d813a0f1c075826925de1c3ca1c805f02b64bb40ed941f221201f421d84710072058c0bb40459ce2011201dce71095e00ec21d81e284a305cc206424f947e359a110c5bb1bc903b6285800c814303b428f85c10141071e0b980eb20fe02740a7416b853a05aa0c8c8ad14ce05ae0e3886682cb0bb45338c7700a503263aa871f17de0c0438886c7256e188421e8221019103d62328f09228501460288017049e000cbbe85ad02ca066c1ba801b0e7e1c7407a850f09ba137c671851681eb000c1ba801b0e7e1c7438987430c4e0f54007816b034e22ec4598a3304a20ddc59395e7063203d473a95930322061425e40f58d1609c407a8b1a84a30f3c83d8abe849f05b40ce824f04a22b9c029800f24b62b841bb8b2084a313741bb8516849f05bc0cd403baea200ea001c6cd0005071e36681c6813f027c01d41b7836e00ea0b0c16100750106020803a8123024401d405f80be00ea010c0210075017602e803a849b0afc01d424b876600ea036c6cd00d909263669094848b0cec01d42438d9a216a120c2450075037606e803a847f14f401d4045808a00ea0bcc179007508ee126803a8297052c01d4239849200ea11bc237007508d615c803a8467209c01d4231868600ea116d71f0075029e053803a844f113c01d40c1818200ea112c3dd007508761f1803a8027004c01d42198d9a14aa10bc37d007508463668772841f21e401d42099cca00ea0ffd717007507f6772803a83f72f1c01d41f98d9a1d720fbd5a1007507d6175803a815b02b401d41ebaac200ea0f3d5fd0075078e31b803a83bf487401d41d5af7600ea0e4c873007506feba1803a837b1ef401d41bbafda00ea0dccce50075068eadb803a833b5ee401d416faf8200ea0b6c4530075058e657803a82a35d5401d414f991200ea0a0d6bb007504fe36686fc827743fc01d413798e600ea095c6330075049ea53803a824727ec01d411b9ca600ea08ccd1d0075044e43b803a821b0d1c01d410ba39600ea084d1b500750406321803a81fb18ec01d40f78db200ea079c6c3007503be360803a81d71a6c01d40e38d3200ea070c64f0075037e326803a81b71b3417940d785e200ea06ac2e90075034e177803a81a31b6c01d40698dc600ea01cc30d061d000e0018039078e069c30f40478d1601a201cc403078e000c8d792d130161dfc01d86c9008e074401c869d14aa293c345800f00d3164402740478d92005c0d385e280731b2401d81d1007229844e686a280731b2401d861f0b2247e40348a5e8007011c001402589de138a001c0030efa19e433492c3000210041ea803b0f5a0b7403f85e90c3200e430980b9004a31c499a8d470a22189c374926f068205bc2a440038002100401d829d01a20b74001934d23da18740ad81268073186430b837705ee184c01c86290c4e39ac37440d1800200ec16e80d10e3e31c451d873f071e15fc20091c30ef60a74930800301f247b4378856f3039034614e803b10ce000463e8401269a44ac8f683a3001a36ccbf880950fa200ec56c800f06ee1d32033c067012903362d182ce80670f0401940cb890a1912045c71f01150076341801c8153003c3ac409d878e0b2204dc10106b1026600788d2811f09643cb408d89560502041c66b081501863a880ea80770234030803b0ace13ac4f289e11852023c0239301063e29f4594859104820f84034881510d210b457496a522fa173418083c32d7a31c41ba837906f6122406d91051712451c0418ebe811f0184614808d007613ac5b2816707b60da418f808f16525dfc9838bff100e195c08e8524811f018461489e100760d244568a8f17ae51740e440618076159c275800f23ee2d940478099013601840f3831e813713ac01d800f0d3e2f5a047c4b10b26075201dc03b0336023c04d8bff09d6027418f86ff008e2ba408d8c28813b13ac007800d07862ba48eb87f5055d00ee0478b6505fa00ec1a4809d053a101c00b8311013613ac0548bff04fa2f9c08e86c50672575c05c8dbb18aa51bc7a540a996ca023c1a4809d0622023c17e809b09d6003c41481d1100e202c85c87f90f96204c21682a317fd02765b2808f0076066c2758a8f001e1b24a3d8a7d116e0d3c574403b81362ffc0478349081638ec04d811d06920cf476688030075026e0cd808f09d60d2404d831f013a02a457480cb00d102a62d883e10692026c53e84eb001e14343a9871f176e1d146388c8d19422fbc0ae957b16ca0bd4b2d858d23d242e495588bf10261d3c9d0842d01320b6489c820909a202a204ec4eb001e30a408d800d03d62ba2047c4eb011e066c59488d915d2003c04e8c2907762d94643871d18362374459907725e22f5a04ec8d915d216c43c18a8f013a4c045b240cb8b1a5c54219409d89d65bfc2c680f6811f066c594808f013a13ac18f8a7d001e2f5c61e92e3013102766148bff0b5a22b49618bd7151e308405c84650b3a007caef926108ee387a047c4eb001e00341e38bff0ede13ac5b2899915d21d4c1e6841b14da0204295848f0bbd)))) (q (q (ReplayFast.packedGroup 6 0x1754028804100e611a401493db01d2007c2d6840b00a21f0c020801f0baa01cc00682470a15014600f85d500a201bc039846901d901ce0ca802880df014400f85d50bae16b437f93591a5a57dc811902b061240ca028c01f0baa175c01c84972939010696296172fad00e6b0e92150b11007e2ad804108d200e4028850b0b3a007c2b54051801a010601c855b004e5c24015817f2c26528c44440398b3a1782017c3e907c2181a00fc0050bb500760208003005e0074028801d0072007c017800f00821a2c00180731d3e22ec45f91291076219440e807507ca0b749b3806f2d565eac0e881cd16a225ac12e8b7280eb000c03a88ad14cd01d6039800f1d3e22cc85c9667033501ce001807907ca0b7403983fb04be1f8498b8ad480e7025c560401d8072007c0178041000601d400e80731582059404bc09f157901ce039800f0d16153c03cc8ad14a101ce9718eba803b0104017801f00ea003c74f88bf103a22cc85c88bb10ca000c345801d00f24b8c03983db040210b203cc0032d561b540b2865f012d007603c86270d9e22b400182dd02ca0f6c34587172562003c74f88bf103a22e43f980b90036047c286801c81730f6c007873b0e0200742d8874310120dd40d8842a803b057416c85850b1600740f7831d084a3dcc0cc810480f301bc0078e9f116642e445d886500061a2c0b283db2846197c36892e3115a29ca03ac0410072007c017800f0172006c03a80c1164e1c7439d86270c720acc03c80c71cf901e65578ab5156601e455b40c181320304063d2e307ce2c62060c003116642e406088bb10ca1a2cb5586d10c4e1cec0b2870107b6014c96d8c7702ba16ca060c65f0d5e2c2c04b8aae8173010400196f680eb003c18f8b1b03a21654027c68b009d014658d82c7161900e6042802e803f01040178017137e007c01c871f0e761cfc1ba825905ae0f5400781cb085620543c5809904462c9a01cc041005e007c00b83d5137e003c02882d7039610ac40a878b280e2ac200fc1a7137e000c4568191003e26fc0b5819b074a29e200fc01f0b5a05fc121402f8082000c01c802f025216b44df93592ef900be01c8041000600bc2fe867d013e0592017c31f008200e428b8075000600bc00d87ad00021c743a8877b08a2144c2be851505c500be38e87510a1a16c4b8188d90c1a1da4285809b018e49840c0802f06ca369203ac0410072145c03a871b01825c0c05c85690e0a160c2ee40c188e6137c04f84ef03a20f6c30f850f00a6101424f8f5306be099427286ed17720dc203acc7700ea02e630f809f813e11aa03ac0b903a21774799866d145601d46b193f8817302e445680c108d6187a05ccc77018213bc05c40c183a2177479984550cd902e663b86590ca6196c04f80b909c2167c09097150d8a1c9a05cc3db106e422ca1184550d39027e32c86530cb60b7405c96770fce0092032c5fd0c9619f453384ef05ba11ac984865b107e1e3c98b4039808200e428b800309ae26fc9ac806d08e622b435780650d4608442bc80b905f20edc0f4406580ca137a01cc0410a2e0c7c23981d1000600e4325809f0f06029c351838705fe11ac344968f0a99027e001864b03a2027c45680a6815315bc3789058813f2994515403983a2000c26b8039115a049a020c0410a2e003c0ce8041164e001c00581090b6a237445f881d001a02f438a811907aa0c7c0e880d10856038c1ba82350de239847bd819504a501060ce800b008222b409580070182044c077831f03a2027c351857910c60b640f3409f83a203ac04f80a9076e433434e409f92c6204c04f41278eb64334239411380162b9c07581128183135c12580c100a6038c0058113863e034600380d9001e1d7c45f881d013d030626b800f0496002c003869304d61d8c45f881d063e03ac04f40a784221a8c4318578811f0f6c0f2407591b2006cb444065915a517430f403989de059c3c897fa8017002c0ec81090bae078a005c10903ba09042f2400782de001c084800b279a01940bf817b011e160407680ef0ea239ea005c039021201942bf8007001626dc047850b00ca07b4003400baaca1d440aa8119039201a41c887351779001e047810900ca16042bf803901de1d4400583b5023203ac09b89b103ee001c089840701c2099c11484510e061cd41b78115040203bc084806501d6001c12d85810ea204dc930811907aa05740e18de90f92422c1ce816501722d2a005c08f0ea200e408485b100ca15fc2c0857702e20674076871f044a029c005873b088e01d422080ad2141023e0b98065811e019401c85ef2e09023e18f80650072034439f871f0a163984077808f001a079c14281990051023e285803901de1d44060808e813f074404f40d180ca00e466992da80cb019409588ad00724d640778127063e142c01c80ef0ea203440474127a79a079a068d3af018309bc0604065844e01945ee90db22fe030c18f808f807203bc3a8808f26b204ac2858dcd151203067ce89b103cd023e15680391b9a04242d8812f007200ac08c93bf15121d0c08c80ef0ea2023c10e8406811f030407b8216807300e40dd80ef2d8242eca0f803902121d44213808f037a054c08c823f058a129c2cf80b104e2243a01cc0d1041e00e2068c0eb024d00e607796c1033a5ab47e2808d03ce03bcb6090bb283e) (q (ReplayFast.packedGroup 6 0xa600083e90ede0f340658003003a0bfc1c3808124be0dbc106821b09ca18a4c18853f08ca151a00ec2ff079a1c7c8c8967902b65b74511845b273257d40198187030605ec06585bd225e0ccc6af836b02d212fc029401b879a0b5400083e9001a005469180190116036c12480e700b5005e03a801c800700a401680010ede000c205801b00a6005c34485e72f5223241e683e90d5a1d240768875001a00641cb8f0a805300043b780030816006c1e683e9003a167401480fb00320b2a00ec00107d20342001c003002e18a4313801c805b000c00b86290c4e135c00ec4e500021dbc8d7840f0192464200dc0010ede019c26b85170036059c00180170c52189c00097a9118a422c1e6871f07de136cab884df04b6187c272873d233e09b41c782e480374b8c0cd40178006189c83e850e80070004bd488c910ca000c28b82dd05b2231484583cd0ede005c02992e300ce467cb5c825b14ce1a8c0b384da802f0004bd488c910ca0026249847280070004356876f132e196c346868900a6115497180670a6e2c9c2a681671161000601b801d0692000c0008017080e43ec0748009079a069c016801a800300dc0018009008e0ed4007801b00823dc42b5801d0692000c03580c10001010600480370006011c007801b076a00741a480410003101c00040418ea21b2402096b8808f0d3c0044041a79a041201bc44d010a0022016c7510e3e1a9c05880c1079a041403093532c76018c9e683350b4606aa012c3cd015d0026020801d07c2002417e802d0d16003c0128717280e5c2c4f8837723264ac4aea88b90fee205429181cd039e06bc12d865f04c21fcc2148037069a4e6c6f582d905be012c39781ef0c5a08548a78e7d0f3a014c27b8788804b0094074819b074a2b52012c00f0d16007417e83e1004a014c12b8761116642e48ee839b0cbe199418f800f0d161d8445f881d117a1e3445d88651062074427c82032d4a18542e886d1098a0dec170848d1236033a012c00f0d16007401280830a9e31dc5284025801e1a2c17e83e1008e5e44aea92ad106e197c332816715e603640128ad6808f2fac1b4819a805b0104004810b005a011c26e801d06ee0edc9b081070bc60744b5283f9014e205c2cf97150ff202a2083c01d06ee1b2418f81d107f231e40cd40a986ee4d848eb8696808f00741a481292efe005c20380c1093a00740cd80a909bd0026020810b09ae00740048053157e003c1f08717280e3c741bb88b9117e299c3f9881d04ca5a2a004c00f003a0d24258800905da101c35882dd1e3a005c5608abb0b2a0d8a020c10b16d22bb41ed844d0d16042c22c871705f227c4956887b02ba059c0cd810b08b2011c22692e30b3a01d40148107008204749ed805b081610348788c0317b6044c60f411d808e00a42ce81a522460dcc30e8f411c99044ebe98c248083011c38e80412865041ea0388b90fe61c5c0f78321020e0a2c0d34047889a044c18f805325c60744085845903360da40238b588227042c22c82570d160c7c0e884f91169042e03f8003089901962768064820b02c4353871f079a10bc1e4886a81ef117c232906d09c9038e38787450b1101b6977939502ba0f5418d94ac80cb128c230402d889a006e04b806d01ee17f430c806501c6020c00d94950be5006e30c85f3023a006c082805327623dd4097802d025a01f42378803231a18642f985e91e2a1d440d884f11906387426688390a361c4c09a41059db646349d888031e223dbc0d88e2281ef01b4071808300ca007426f811d03a251c2071c19b00ca038c331806d00a60f2c2f940e3803a014c07182ed05fa1cc4283805309420f5c08e81672f7a0c549b888610fee6022071c05300da038c25080f70bfa059c1a240f78d1a13e48c488a281c71ac414e86b50c32097c09f833081530fb4054406d81d2066c032805300da0bb400e801707aa014c25084df01531cc408e82d31d4e5ef2036c097053a101c00b406580da025c04c80a900a61a34b7b80ed080e038c1f080651a2e56d42f183cb0d4503b624f84a10b41038e35980e30c1502a692685b1013202a2071c6b5096a183a027c3cd01c5009602781b1004903a62d6801e81c7099407580d505260814963805f1042038c115840b02a1038e38f81bf01fa1aac3a040d1813240aa024c4a309c21de422f8048818f038c26c40c5826e0312060c7510d9228f205cca2700d102862898030813f1034511840e813304f40fc4083a5c6020a04bc3490039020e0038079863e13e402940758b56007a039c1d703b2078c0da81bd01a601a2037c40d01e60354041810a80a3002c2ce80510c5606e42068d9701ba40ca028c0510052167400f875300de03dc15a80dd084e6072037c0510e7216740db4051805210d2020c01f0b5a16ac020862700a62f6c2268c03092613a424f8cd1112e30943c580990c72307a020c6272f52014c346801f0b56010446488c510ca1e2c249899705b2586404c940714f22f4c3fe8ad48083014c26f84731efa124a014c04102e6007c2d585d70baa01040be817b00524abc2bf8ce92afe16b43a9817f001a142c0288145081501466ea8051064e01bc77081c11c5101be25d8d6b1b42366c0508d7280a339bc766902f204e02848154041803e17542d5875300a201040eb8073001a11a428583c5003e) (ReplayFast.packedGroup 6 0x2440298d9901ca029414081890306207c442801f001a04e404681030a15001e003840a803f1c2c00140078002025c003917f044d001e04b8001000e000c203401d8002006e04b82270002001c001401783b2078a008c5ff00a5002e8248da70972416a001c00100060044005801301ba01cc0b0826900020f1c02f815b025e058c107840f19b90046001800101d60044084802101de04640ce80f900a6048ca918017013a05f40c08d98802f004400080ef01f2000c0ad8017226608d422b40178022000407780f904d20f1c02f80eb008a08d472e4011800609a400083c700be004438185b9002e006c197924f0bde45940f981768037000c00883010002019c13483c700be03ac83f80d5029e068c11880a50075005e0008269078e017c0ad9133283e09a400083c700be058c107840f02ed0046000820f2181000e1348001078e017c0ad8755049a0c1cac19301012a4bbc06180110de20e840018017283e006c41080e101a63b5c05c401b8b76582c1b540178002017c00b8da8800700040088269078e017c18392ef2b06030c1268095260257441c58002802f1d0c0de80df02e90046039823d04d20f1c02f800903a6004c183815b036a582c09d836e8013037c2b0823880071bc41d081db0b720e02000c00300fe002497180530006003c00083e90dbe095c00086ad07d21ddc46488651076000c00780111b621c5c389805300121d4c07d801f15aa13a424984f10c4e02cc39d85610b9205343e84011810a000a004c003001e00041f48011001236c2008c0010006003c1f48db10002000c0078717033647dc55f40098d5a066c07891f708aa3caa001c01100064b8c02940038006006c285800900021dbc20597a9119a2074462908b118e1fe4464886510760fa4258868d002e00742c786b70d721a9430586b506da424c46d91e307ea0b7c231826102be5d5a00ec01d0af619b43308509212613c498a869d05b23bea00ed1d70f72198a00bc01100360024000876f0816005a00dc01100020024bd488c70ff2232441d800307d21dbc1e380670c5605cc38580530b1a09fc30b86190e564e6c08a80990bd2395405984f08023000400497a9118e1fe446488651076000c1f486ad0ede004428c801b0d6615e436b86bd0b421cacc08939b0f72045c325806700a6142405a90930926236c16f802280370044000876f00125ea446387f9119220ec1f486ad003a019c00d8053028e145c18f84730e961cac9cd85590091007600097a9118a422c00e401180020024bd488c52116231c3fc8003004a004401480330b1e0fbc3304033a3ae599c35a40298af6599c331401180021dbc2de800300125ea446387f9004a2324432883b07d21ab40ad8067025e014c02b80290af61a94348867530220ddc17b872b0a1202d4849849311b60d4416f84810022045c3c4402987d21284bd488c710921fe4464887f0d5a1d24394850700da0bd40148ef50a2e475c9c4866d01ea15ca014c7f9005233ac8d9858e80532c9c8eb8542804b0fa43598723089615e200dc00309b90026012819b00020024bd488cd103a232c3e588c910ca006c00183e90a1601d4006803d00520744215842d06ea0b8401980b128a205740c2817f038a070c75e96511afd00ce1ba8053277251aa014c075063d009600086ad25462314845801b003b000c26b966709b9006e00183c72b060254029861f0a1211ca004c003000200241e383072b065c1404a92ef00a6057400d85090b4202dc26f401b8d2e02dc351400980021ab41f48777119a2074462908b1192219441d80030ede006c313802900660b8416f8009003a011c2db836d004a014c0588da7006a028c3d080370caa198c325867d00ca1e4a01bc3e923ee508c33385a10cb61022012c6ad07d21ddc4648865092651ac2f4401d8c4e4b8c029946b0c2e17f41f494230cb65d94971807880130004001801b005200cc16f82e105b2009431386ad07d21ddc466881d1192219441d88c5006e007497180530926002433a401d90ca189cbb28265053a422c43f8a3306920fa4020805309ee011c1b6804b003a563401f84e52f8a60143c4879d0426078417d83fd0732192a025c8652eca13dc51986ad0e921c64a3085f90bee07c425984b7088a5c4c02586632f5e192a025d1f707ea098c36b815f0f09011e33091f70af1010631380b1229e168c0f784d50886180c2fd801c806f1a3434480530b464b8c000800300660b64132914f0162007430184d48067189c35683e90eee233440e88c521162324432876f132e10b432d868d0396074402992e30066168c2de85e08067185ca1185fc804b00a400d80010c3e0b74bd4915900021dbc2068627132e1a1c346868900a64b8c012801d27921c7432480ff0cfe19dc64785bd0f86024a016c2b7279a257c5dc8e8a8037000c285801a8053000c285402580020fa43b785b72069006e001800109ba006cbd488c52116542c26b401b80020fa401286ef0036081a012d4010c3d006e30f84df09ae000400d822e803b15348fb853680374b8c41d8053001311cc07b88da80070024001801b00060e1c1e682ff24be0862004c003079a1c7c00083e90d5a1dbc00e840d00521ddc4648865070e3dc439e8627004a0024029402591b2087c13283cd070a1a9c066919f004a01ac2dc9623198d))) (q (ReplayFast.packedGroup 5 0x1aec1ae803d22ca324c1bf401d8332069a00cc08f005a40ca002c005002b00ac00840058002008c18f8753002200bc0e883e90a1a0064002871f11b20d7401e8c93037a00741bf8f58800b00640118011005e0fa4002801f002a05fc0cc819528a200e412940158002038407e8011005e14343a9800d0a160084b828001010e0c1cac285ef002a0824aa1803e804300040708539060e332200fc001063e074400f820f0075006600081b900460fa418f81d1002200bc3908777119a207400c83b5004200ec016850b002a0d748f64021800205cc119804a80330034215837502650016000850d0e3a04040ef811b0e7a03cc05e8531000a012400c84cf055900760148f58803700040238002800f001c1e6858d0002000c075801b063e007402980b1028210bc06c86f70042043c3ee4021879a02c40d681ab0392006200ec01b000e12c4378401b80020372003c0072d3a000402840078002007418f858d2cf21c7c00d8021192e1434003804501c60c0c3a2817b009a374a010c0eb021e59e41e68021006200dc0c7842f03461a549d785892ae60282018c10f02220f3403889430aca002c0d484910ad6029404680308043564c0bd8041000e011485d8020803b16341e680430a020004017858d009e0f349cc96790e3e325c00e82f501c61cec0ae803506ba02b201ac31f006a1dac21984390c3d013e1e680430a021e1c000804d83d61404019802f065a14bc2ae808d08ba02c4063401d803a013a025c01d05cd012600e809e808f00740e34045803a57da020c01d033d00fe00e823a807b007427e403b803a10da01bc01d073d00d600e876480670074ac3402f803a16ea016c01d081900ae00e85b88047007422640118022008c0c0802b1112008c0088199032606040cb802b01122ab44cd8c6e8057004418f8971000206645dc8197041207fa008c31f11de55940158001063e01a40ea812502ae1ccc14d80ad21420042015c01d005600bc019800301ce2ee49e691652aee00b4206403391de0c7a017c01d0056026c2808027239a0c7c0e88f7f01ce2ee49e691652aee3a44128888880570c7c0178501004e00ac8e68033025e007402c92f9111100ce00e9117087e0074aef9117026205cc285840b009900be00e831f20c60364001802f1b1100a60bf8018804b007400082ad00de016a011c971063d008600e85bb0442493c044401f803a00040e3401b91b20912005c00502b20004005873900d21cdc0868cc10c39002e0108001000a1ce40fe801b003e061c0c5818d046e05e405f800b00a500860008159092a15940b6805d2d59007e000873900d209540fe873702b2) (q (ReplayFast.packedGroup 3 0xf4022800720650016008802f002a14343a9801d000a1c7c35d835d007a324c6b840058002007400a8005002200bc3a9800f001a02f400f811b00ee006c06b80ab004a318c137822d0416009c062401f8002007c0de801d002200bc0998001037a052c30e8255113a093c02d401f8002007418f8015000a0044017850d25b6014c03e807b0abe191c6e6811b08ba003c00681a120d606cc0d781b10586015405d889d155a0aec7fd401d80020054008802f003e00740ed90db22ca507c03e81490e861c0c75080fd1de600cc0cc800d2e0a142a00ec001002a001407381fb003a00ca00fc011005e005428687530e3e) (ReplayFast.packedGroup 2 0x8005000e00040028013000a000400680dd0012003c001800b046e06dc0fa8018801f00140008017047900360028563000a075c11e400782da0142002c001002200543a9831f005e00142bb81730b02001c285800d026e02f40bf808f005a374c00c4007802a00140b980110aee00bc28687530d76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37403 : (runProg 6 (evenMask 217) (s37403,get4 s37403 0) p37403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h86 h96 h103 h104 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37403 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R (R Z7732 u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R u86 Z897 86),Z4608,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1592,(R (R Z5759 u42 42) u106 106),Z1592,Z1592⟩,⟨Z2601,(R (R Z6991 u64 64) u128 128),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z174 68),Z3791,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1114 86),(R Z5264 u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u4 Z1828 4),Z6074,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2750 117),Z7180,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4238,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z5406,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2055,Z6498,Z2055,Z2055⟩,⟨(R u121 Z2933 121),(R Z7340 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4472 u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1418 u60 60),Z5575,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2336,Z6796,Z2336,Z2336⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7488 u64 64) u128 128),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R (R Z7768 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z956,Z4659,Z956,Z956⟩,⟨(R u32 Z1618 32),(R (R Z5779 u42 42) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2661 u123 123),(R (R Z7021 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3832,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1134,Z5296,Z1134,Z1134⟩,⟨(R u53 Z1879 53),Z6194,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7216,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z522,Z4280,Z522,Z522⟩,⟨Z1313,(R (R Z5464 u42 42) u106 106),Z1313,Z1313⟩,⟨Z2199,(R (R Z6598 u64 64) u128 128),Z2199,Z2199⟩,⟨(R u121 Z2977 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4510,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1474,(R (R Z5666 u42 42) u106 106),Z1474,Z1474⟩,⟨(R u78 Z2384 78),(R (R Z6877 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3373,(R (R Z7587 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),Z4716,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1706,Z5809,Z1706,Z1706⟩,⟨(R u124 Z2701 124),Z7071,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3880,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1165,Z5333,Z1165,Z1165⟩,⟨Z1945,Z6306,Z1945,Z1945⟩,⟨(R u117 Z2834 117),(R Z7254 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4328 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1337,Z5525,Z1337,Z1337⟩,⟨(R Z2239 u123 123),Z6674,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7438 u104 104),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4552 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u86 Z1531 86),Z5696,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2465,(R Z6911 u104 104),Z2465,Z2465⟩,⟨Z3425,Z7641,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3741,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),Z5214,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1770,Z5848,Z1770,Z1770⟩,⟨(R u53 Z2731 53),Z7126,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4198,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1202 32),(R (R Z5373 u42 42) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z1998 u47 47),Z6394,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R (R Z7282 u64 64) u104 104) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4380 u103 103),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1375,(R (R Z5545 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u124 Z2285 124),(R (R Z6730 u64 64) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3182 u64 64),(R Z7465 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4573 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5728 u103 103),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6938,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3538,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3594,(R (R Z7753 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u86 Z908 86),Z4626,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1601 u96 96),(R (R Z5763 u42 42) u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2609,Z7001,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z186 1),Z3799,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1118 86),(R (R Z5270 u42 42) u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u4 Z1836 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4250,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1276 121),Z5417,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),(R Z7367 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4484,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u124 Z1429 124),Z5583,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2346,(R Z6823 u104 104),Z2346,Z2346⟩,⟨Z3325,Z7502,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R (R Z7784 u47 47) u104 104),(R u65 Z30 65)⟩,⟨Z966,Z4671,Z966,Z966⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5785 u42 42) u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2667,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u86 Z264 86),Z3840,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1150,Z5305,Z1150,Z1150⟩,⟨(R u117 Z1907 117),(R Z6222 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,(R (R Z7226 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R Z541 u79 79),Z4288,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1317,(R (R Z5469 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2216,(R (R Z6626 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u57 Z3011 57),Z7409,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1487,(R (R Z5671 u42 42) u106 106),Z1487,Z1487⟩,⟨(R Z2395 u106 106),(R (R Z6883 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3380,Z7598,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3719,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),Z4732,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1735,Z5822,Z1735,Z1735⟩,⟨(R u124 Z2706 124),(R Z7079 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3884,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1174,Z5339,Z1174,Z1174⟩,⟨Z1950,Z6330,Z1950,Z1950⟩,⟨(R u117 Z2847 117),Z7261,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4340,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1341,Z5531,Z1341,Z1341⟩,⟨Z2249,(R Z6690 u47 47),Z2249,Z2249⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7448,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4556 u42 42) u106 106),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u86 Z1535 86),Z5704,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6917,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3462,(R (R Z7651 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3759,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5231,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1789,Z5856,Z1789,Z1789⟩,⟨(R u117 Z2737 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4210 u103 103),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u86 Z1212 86),(R (R Z5378 u42 42) u106 106),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2033,Z6414,Z2033,Z2033⟩,⟨(R u57 Z2916 57),(R Z7290 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4388,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1384,(R (R Z5550 u42 42) u106 106),Z1384,Z1384⟩,⟨(R Z2316 u47 47),(R Z6742 u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3206 u128 128),Z7470,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4581 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5736 u103 103),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6945 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3543,Z7693,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z7759,(R u1 Z17 1)⟩,⟨Z935,Z4641,Z935,Z935⟩,⟨(R Z1605 u79 79),(R (R Z5768 u42 42) u106 106),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2623,(R Z7006 u47 47),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z213 65),Z3808,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1123 86),(R (R Z5275 u42 42) u106 106),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u68 Z1853 68),Z6130,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),Z7194,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4268,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1282,Z5429,Z1282,Z1282⟩,⟨(R u121 Z2125 121),(R (R Z6566 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7383 u104 104),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u78 Z690 78),Z4496,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1441 u96 96),(R Z5656 u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2351,Z6844,Z2351,Z2351⟩,⟨Z3341,(R (R Z7538 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R Z7791 u47 47),(R u65 Z34 65)⟩,⟨Z970,Z4686,Z970,Z970⟩,⟨Z1659,Z5791,Z1659,Z1659⟩,⟨Z2679,(R Z7034 u47 47),Z2679,Z2679⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3868,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1155,(R (R Z5317 u42 42) u106 106),Z1155,Z1155⟩,⟨Z1924,Z6254,Z1924,Z1924⟩,⟨(R u53 Z2810 53),(R Z7232 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z546,Z4296,Z546,Z546⟩,⟨Z1325,Z5479,Z1325,Z1325⟩,⟨Z2222,(R (R Z6650 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u57 Z3015 57),Z7416,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4530 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1498,Z5683,Z1498,Z1498⟩,⟨Z2439,Z6901,Z2439,Z2439⟩,⟨Z3412,(R (R (R Z7622 u64 64) u104 104) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5198 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1744,Z5833,Z1744,Z1744⟩,⟨Z2715,Z7091,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z345 4),Z3914,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1178,Z5359,Z1178,Z1178⟩,⟨Z1968,(R (R Z6346 u64 64) u128 128),Z1968,Z1968⟩,⟨(R Z2880 u64 64),(R Z7269 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4352,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1364,(R Z5535 u103 103),Z1364,Z1364⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7454,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z4562 u42 42) u106 106),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u78 Z1545 78),(R (R (R Z5710 u42 42) u103 103) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2480 u64 64),Z6925,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3489,Z7663,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3775,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R (R Z5248 u42 42) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1814 u103 103),Z5871,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2741 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4220,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u86 Z1224 86),Z5388,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2039,(R (R Z6446 u64 64) u128 128),Z2039,Z2039⟩,⟨(R u57 Z2921 57),Z7298,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4400,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1392 u123 123),Z5557,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2321 u47 47),Z6762,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7475 u104 104),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z873,(R (R Z4585 u42 42) u106 106),Z873,Z873⟩,⟨(R u15 Z1567 15),(R Z5745 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6964,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3550,(R (R Z7704 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z7764,(R u65 Z22 65)⟩,⟨Z943,Z4652,Z943,Z943⟩,⟨(R u32 Z1611 32),(R (R Z5773 u42 42) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2646,(R Z7013 u47 47),Z2646,Z2646⟩⟩,⟨⟨Z225,Z3828,Z225,Z225⟩,⟨(R u86 Z1127 86),Z5283,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u68 Z1864 68),Z6162,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2782 117),(R Z7199 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4274 u42 42) u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1302,Z5447,Z1302,Z1302⟩,⟨Z2189,Z6582,Z2189,Z2189⟩,⟨(R u57 Z2955 57),(R Z7392 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4500,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1469,(R Z5662 u103 103),Z1469,Z1469⟩,⟨Z2376,(R (R Z6862 u64 64) u128 128),Z2376,Z2376⟩,⟨Z3355,Z7576,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3683,(R Z7797 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z4704,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1694 65),Z5800,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2694 124),Z7041,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u15 Z301 15),Z3876,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1161,Z5325,Z1161,Z1161⟩,⟨Z1937,(R (R Z6290 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R Z7245 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4310,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1330,Z5504,Z1330,Z1330⟩,⟨Z2230,(R (R Z6662 u47 47) u104 104),Z2230,Z2230⟩,⟨(R u124 Z3098 124),(R (R Z7422 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4538 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 Z1504 32),Z5691,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6907,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3418,Z7633,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3735,(R (R (R Z7839 u64 64) u104 104) u128 128),(R u4 Z146 4)⟩,⟨(R u68 Z1016 68),Z5206,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1762 u106 106),Z5842,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2724 53),(R Z7112 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3971,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1182,(R Z5366 u103 103),Z1182,Z1182⟩,⟨(R Z1974 u104 104),Z6362,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2898,(R (R Z7277 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z592 68),Z4363,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1369,(R Z5541 u103 103),Z1369,Z1369⟩,⟨(R u124 Z2274 124),Z6716,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3175,(R (R Z7460 u64 64) u128 128),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4567 u42 42) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u32 Z1555 32),(R (R (R Z5715 u42 42) u103 103) u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2493,(R (R Z6931 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3498,(R Z7676 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3784,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1104 86),(R (R (R Z5258 u42 42) u103 103) u106 106),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1818,(R (R Z6026 u64 64) u128 128),Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4230,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5396,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,Z6478,Z2044,Z2044⟩,⟨(R u57 Z2928 57),(R Z7304 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4415,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1399 32),Z5564,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2328,(R Z6787 u104 104),Z2328,Z2328⟩,⟨(R Z3237 u47 47),(R Z7483 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z888,Z4598,Z888,Z888⟩,⟨Z1571,(R (R Z5753 u42 42) u106 106),Z1571,Z1571⟩,⟨Z2582,(R Z6976 u104 104),Z2582,Z2582⟩,⟨Z3575,(R (R (R Z7722 u64 64) u104 104) u128 128),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R Z7738 u47 47),(R u1 Z8 1)⟩,⟨Z899,Z4613,Z899,Z899⟩,⟨Z1594,(R (R Z5760 u42 42) u106 106),Z1594,Z1594⟩,⟨Z2602,Z6997,Z2602,Z2602⟩⟩,⟨⟨Z175,Z3792,Z175,Z175⟩,⟨(R u86 Z1115 86),(R Z5266 u103 103),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u4 Z1831 4),(R Z6077 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7182 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4240,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5410,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2056,Z6518,Z2056,Z2056⟩,⟨(R u121 Z2934 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4473 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1422,Z5577,Z1422,Z1422⟩,⟨Z2342,(R Z6800 u104 104),Z2342,Z2342⟩,⟨(R Z3263 u123 123),Z7492,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R (R Z7775 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z958,Z4660,Z958,Z958⟩,⟨(R u32 Z1620 32),(R (R Z5781 u42 42) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2663 u123 123),(R Z7022 u104 104),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3833,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1135,Z5299,Z1135,Z1135⟩,⟨(R u53 Z1885 53),Z6198,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),Z7218,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z529,Z4282,Z529,Z529⟩,⟨Z1314,(R (R Z5465 u42 42) u106 106),Z1314,Z1314⟩,⟨(R Z2210 u47 47),(R (R Z6600 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2979 121),Z7398,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4512,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1476,(R (R Z5667 u42 42) u106 106),Z1476,Z1476⟩,⟨(R u78 Z2389 78),(R Z6878 u47 47),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3375,Z7593,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,(R (R Z7811 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),Z4718,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1712,Z5812,Z1712,Z1712⟩,⟨(R u124 Z2703 124),Z7072,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3881,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1167,Z5334,Z1167,Z1167⟩,⟨Z1946,Z6310,Z1946,Z1946⟩,⟨(R u117 Z2836 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4329 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1338,Z5526,Z1338,Z1338⟩,⟨(R Z2240 u123 123),(R Z6678 u47 47),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z7441 u47 47),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z4553 u42 42) u106 106),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u78 Z1532 78),Z5697,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2467,Z6913,Z2467,Z2467⟩,⟨Z3427,(R (R Z7642 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3749,(R (R (R Z7850 u47 47) u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u53 Z1043 53),Z5220,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1776,Z5849,Z1776,Z1776⟩,⟨(R u53 Z2732 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4200,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1205 u22 22),(R (R Z5374 u42 42) u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2001 u47 47),(R (R Z6398 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R Z7286 u64 64) u128 128),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z4381 u42 42) u106 106),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1378,(R (R Z5546 u42 42) u106 106),Z1378,Z1378⟩,⟨(R u124 Z2287 124),Z6733,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3183,(R (R Z7467 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4574 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1560 32),(R Z5730 u103 103),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6940 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3539,(R (R Z7687 u64 64) u128 128),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,(R Z7755 u104 104),(R u1 Z14 1)⟩,⟨Z914,Z4628,Z914,Z914⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5764 u42 42) u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2610,Z7002,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z202 65),Z3801,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1119 86),(R (R Z5271 u42 42) u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u4 Z1837 4),(R (R Z6100 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2755 53),Z7190,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4252,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1277 121),(R Z5420 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z6534,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4488,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u124 Z1430 124),Z5586,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2347,Z6825,Z2347,Z2347⟩,⟨Z3331,(R (R Z7511 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R (R (R Z7786 u64 64) u104 104) u128 128),(R u65 Z31 65)⟩,⟨Z967,Z4672,Z967,Z967⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5788 u42 42) u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2670,(R (R Z7030 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3854,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1151,Z5308,Z1151,Z1151⟩,⟨(R u117 Z1914 117),(R Z6224 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),Z7227,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z543,Z4290,Z543,Z543⟩,⟨Z1319,(R (R Z5471 u42 42) u106 106),Z1319,Z1319⟩,⟨Z2217,(R (R Z6628 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u57 Z3012 57),(R (R Z7410 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4520 u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1495,Z5673,Z1495,Z1495⟩,⟨Z2428,Z6892,Z2428,Z2428⟩,⟨Z3382,(R Z7599 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3721,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z5193,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1736 u42 42),Z5826,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2707 124),(R (R Z7081 u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3885,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1175,(R Z5352 u103 103),Z1175,Z1175⟩,⟨Z1955,Z6334,Z1955,Z1955⟩,⟨(R Z2857 u103 103),(R Z7262 u47 47),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z580 68),Z4344,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1349,(R (R (R Z5532 u42 42) u103 103) u106 106),Z1349,Z1349⟩,⟨(R (R Z2263 u42 42) u60 60),Z6694,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7449,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z758,(R (R Z4557 u42 42) u106 106),Z758,Z758⟩,⟨(R u78 Z1536 78),Z5707,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6920,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3465,(R Z7654 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3761,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5233,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1793,Z5858,Z1793,Z1793⟩,⟨(R u117 Z2738 117),Z7138,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z387,(R Z4212 u103 103),Z387,Z387⟩,⟨Z1215,(R (R Z5380 u42 42) u106 106),Z1215,Z1215⟩,⟨Z2034,Z6416,Z2034,Z2034⟩,⟨(R u57 Z2917 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4393,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1389 u123 123),Z5552,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2318 u47 47),(R (R Z6747 u64 64) u128 128),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3208 u128 128),(R Z7471 u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4582 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1564,(R Z5737 u103 103),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6953 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3546,Z7695,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z7760 u47 47),(R u1 Z18 1)⟩,⟨Z938,Z4643,Z938,Z938⟩,⟨(R u32 Z1607 32),(R (R Z5769 u42 42) u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2634,(R (R Z7008 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z214 65),Z3823,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1124 86),(R (R Z5276 u42 42) u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u68 Z1854 68),Z6134,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z7196 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4270 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1288,Z5430,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R (R Z6568 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,(R (R Z7385 u47 47) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z691 78),Z4497,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1447,(R Z5657 u103 103),Z1447,Z1447⟩,⟨Z2356,(R (R Z6847 u64 64) u128 128),Z2356,Z2356⟩,⟨Z3351,(R (R Z7545 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R (R Z7793 u64 64) u128 128),Z35⟩,⟨(R u4 Z973 4),Z4688,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1663 1),Z5792,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2691 u60 60),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z281,Z3873,Z281,Z281⟩,⟨Z1157,Z5318,Z1157,Z1157⟩,⟨Z1925,Z6258,Z1925,Z1925⟩,⟨(R u53 Z2817 53),(R Z7235 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4298,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1326,Z5486,Z1326,Z1326⟩,⟨Z2224,(R (R Z6652 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u124 Z3092 124),(R Z7417 u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4532 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1499,Z5685,Z1499,Z1499⟩,⟨(R Z2448 u103 103),Z6902,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3413,(R (R Z7626 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R (R Z7832 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),Z5199,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1750,Z5837,Z1750,Z1750⟩,⟨(R u53 Z2721 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3934 u42 42) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1179,Z5362,Z1179,Z1179⟩,⟨(R Z1971 u104 104),(R (R Z6348 u64 64) u128 128),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2881 u64 64),(R (R Z7271 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4356,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1366,(R Z5536 u103 103),Z1366,Z1366⟩,⟨(R Z2267 u60 60),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7455 u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4564 u42 42) u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R (R Z5711 u42 42) u103 103) u106 106),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2481,(R Z6926 u104 104),Z2481,Z2481⟩,⟨Z3491,(R (R Z7666 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3776,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),Z5251,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,Z5970,Z1815,Z1815⟩,⟨(R u117 Z2742 117),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),Z5390,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2040,(R (R Z6448 u64 64) u128 128),Z2040,Z2040⟩,⟨(R u57 Z2922 57),Z7299,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4402,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1393 u123 123),Z5559,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2322,(R (R Z6763 u64 64) u128 128),Z2322,Z2322⟩,⟨(R Z3233 u64 64),(R (R Z7476 u47 47) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z879,(R (R Z4586 u42 42) u106 106),Z879,Z879⟩,⟨Z1568,(R Z5746 u103 103),Z1568,Z1568⟩,⟨Z2560,(R Z6965 u104 104),Z2560,Z2560⟩,⟨Z3566,(R Z7706 u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R (R Z7765 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z948,Z4656,Z948,Z948⟩,⟨(R u32 Z1612 32),(R (R Z5775 u42 42) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2649,(R (R Z7015 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z228,Z3829,Z228,Z228⟩,⟨(R u86 Z1128 86),Z5288,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1865 u104 104),(R (R Z6166 u64 64) u128 128),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7201 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4275 u42 42) u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1305,(R (R (R Z5454 u42 42) u103 103) u106 106),Z1305,Z1305⟩,⟨Z2191,(R Z6590 u47 47),Z2191,Z2191⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7394 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z695 78),Z4506,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1470,(R (R Z5663 u42 42) u106 106),Z1470,Z1470⟩,⟨Z2377,(R (R Z6868 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3357,(R (R Z7577 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R Z7800 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),Z4706,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1698 65),Z5805,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2697 124),Z7042,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z304,Z3877,Z304,Z304⟩,⟨Z1162,Z5328,Z1162,Z1162⟩,⟨Z1939,(R (R Z6292 u64 64) u128 128),Z1939,Z1939⟩,⟨(R u53 Z2821 53),Z7246,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4312,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1331,Z5508,Z1331,Z1331⟩,⟨Z2233,(R Z6666 u104 104),Z2233,Z2233⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z7428 u104 104),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4540 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1507,Z5692,Z1507,Z1507⟩,⟨(R (R Z2452 u79 79) u103 103),Z6908,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3420,Z7634,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3737,(R (R (R (R Z7841 u47 47) u64 64) u104 104) u128 128),(R u4 Z153 4)⟩,⟨Z1023,Z5207,Z1023,Z1023⟩,⟨(R Z1763 u106 106),Z5843,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2725 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4190,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1187 32),(R Z5367 u103 103),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1975,Z6366,Z1975,Z1975⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z7278 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z595,Z4364,Z595,Z595⟩,⟨Z1370,(R (R Z5542 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2275,Z6719,Z2275,Z2275⟩,⟨(R Z3179 u64 64),Z7461,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4569 u42 42) u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R (R Z5716 u42 42) u103 103) u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6933,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3505,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3786,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1105 86),(R Z5259 u103 103),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u4 Z1822 4),(R (R Z6028 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),Z7173,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4232,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z5399,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2045,(R (R Z6490 u64 64) u128 128),Z2045,Z2045⟩,⟨(R u57 Z2929 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4416,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1400 32),Z5568,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2330,Z6789,Z2330,Z2330⟩,⟨Z3257,(R (R Z7485 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R Z889 u22 22),Z4600,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u15 Z1572 15),(R (R Z5754 u42 42) u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2583,(R (R Z6981 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3577,(R (R Z7726 u64 64) u128 128),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R (R Z7740 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u86 Z901 86),Z4616,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1597,(R (R Z5761 u42 42) u106 106),Z1597,Z1597⟩,⟨Z2607,(R Z6998 u47 47),Z2607,Z2607⟩⟩,⟨⟨(R u1 Z176 1),Z3795,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1116 86),(R (R Z5268 u42 42) u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u4 Z1833 4),(R Z6078 u104 104),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),Z7184,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z436,Z4246,Z436,Z436⟩,⟨(R u121 Z1271 121),Z5411,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z6526,Z2083,Z2083⟩,⟨(R u121 Z2939 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4474 u42 42) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1423,Z5579,Z1423,Z1423⟩,⟨Z2344,(R (R Z6805 u64 64) u128 128),Z2344,Z2344⟩,⟨Z3317,(R Z7495 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7779 u47 47),(R u65 Z28 65)⟩,⟨Z961,Z4669,Z961,Z961⟩,⟨(R u32 Z1623 32),(R (R Z5782 u42 42) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2665 u123 123),(R Z7023 u104 104),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3835,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1137,Z5301,Z1137,Z1137⟩,⟨(R u117 Z1903 117),Z6206,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7220,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z535,Z4284,Z535,Z535⟩,⟨Z1315,(R (R Z5466 u42 42) u106 106),Z1315,Z1315⟩,⟨(R Z2212 u47 47),(R Z6606 u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2981 121),(R Z7405 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4513 u42 42) u103 103) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1479,(R (R Z5668 u42 42) u106 106),Z1479,Z1479⟩,⟨(R u78 Z2390 78),(R (R Z6880 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3376,(R (R Z7596 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3692,(R Z7812 u47 47),Z88⟩,⟨(R u4 Z990 4),Z4719,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1718,Z5819,Z1718,Z1718⟩,⟨Z2704,(R Z7076 u104 104),Z2704,Z2704⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3882,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1169,Z5336,Z1169,Z1169⟩,⟨Z1948,Z6322,Z1948,Z1948⟩,⟨(R u117 Z2843 117),Z7258,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4330 u42 42) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1339,Z5528,Z1339,Z1339⟩,⟨(R Z2241 u123 123),(R (R Z6686 u64 64) u128 128),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3105,(R (R Z7443 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4554 u42 42) u106 106),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1533,Z5700,Z1533,Z1533⟩,⟨Z2469,(R Z6914 u47 47),Z2469,Z2469⟩,⟨Z3441,(R Z7646 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3756,(R (R Z7851 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5221,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1782,Z5852,Z1782,Z1782⟩,⟨(R u53 Z2735 53),Z7132,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4206,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u86 Z1209 86),(R (R Z5375 u42 42) u106 106),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2003 u47 47),(R (R Z6400 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z7287 u47 47),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4382 u42 42) u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1379,(R (R Z5547 u42 42) u106 106),Z1379,Z1379⟩,⟨(R Z2290 u106 106),Z6734,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3204,(R Z7468 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4575 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5732 u103 103),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6942,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3540,Z7688,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R (R Z7756 u47 47) u104 104),(R u1 Z15 1)⟩,⟨Z917,Z4632,Z917,Z917⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5766 u42 42) u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2611,(R Z7003 u104 104),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z206 65),Z3803,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1121 86),(R (R Z5272 u42 42) u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u4 Z1838 4),Z6114,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2756 53),Z7191,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4254,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1279 121),(R (R Z5421 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z6550,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),(R (R Z7376 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4490,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u124 Z1435 124),(R (R (R Z5653 u42 42) u103 103) u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2348,(R (R Z6828 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3337,Z7527,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R Z7788 u47 47),(R u65 Z32 65)⟩,⟨Z968,Z4674,Z968,Z968⟩,⟨(R (R u32 Z1630 32) u64 64),Z5789,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2672,(R Z7031 u47 47),Z2672,Z2672⟩⟩,⟨⟨(R u78 Z269 78),Z3861,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1153,Z5312,Z1153,Z1153⟩,⟨(R u117 Z1917 117),(R (R Z6230 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2808 53),Z7229,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4292,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1320,(R (R Z5472 u42 42) u106 106),Z1320,Z1320⟩,⟨Z2219,Z6638,Z2219,Z2219⟩,⟨(R u57 Z3013 57),Z7412,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4524 u103 103),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1496,Z5676,Z1496,Z1496⟩,⟨Z2430,(R Z6895 u104 104),Z2430,Z2430⟩,⟨Z3384,(R (R Z7604 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3722,(R Z7827 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z5196,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1738 u42 42),Z5828,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u124 Z2709 124),Z7085,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3886,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1176,(R (R Z5353 u42 42) u106 106),Z1176,Z1176⟩,⟨Z1957,(R Z6338 u47 47),Z1957,Z1957⟩,⟨Z2859,(R (R Z7264 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z581 68),Z4346,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1362,(R Z5533 u103 103),Z1362,Z1362⟩,⟨(R Z2264 u42 42),(R (R Z6698 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7450 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z4558 u42 42) u106 106),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6923,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3467,(R (R Z7659 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3762,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z5234,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1799,Z5864,Z1799,Z1799⟩,⟨(R u117 Z2739 117),(R Z7139 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4213 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1218,(R (R Z5381 u42 42) u106 106),Z1218,Z1218⟩,⟨Z2036,Z6422,Z2036,Z2036⟩,⟨(R u57 Z2918 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4394,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1390 u123 123),Z5553,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2319 u47 47),(R Z6758 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3209,(R (R Z7473 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z859,(R (R Z4583 u42 42) u106 106),Z859,Z859⟩,⟨(R u15 Z1565 15),(R Z5741 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3547,(R (R Z7696 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R (R Z7762 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z940,Z4644,Z940,Z940⟩,⟨(R u32 Z1608 32),(R (R Z5770 u42 42) u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2635,(R Z7010 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z218 65),Z3826,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1125 86),Z5277,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u68 Z1859 68),Z6138,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),Z7197,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z493,(R Z4272 u103 103),Z493,Z493⟩,⟨Z1299,(R Z5443 u103 103),Z1299,Z1299⟩,⟨(R u121 Z2128 121),Z6570,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),(R (R (R Z7387 u64 64) u104 104) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4498,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1450,(R Z5659 u103 103),Z1450,Z1450⟩,⟨Z2362,(R (R Z6855 u64 64) u128 128),Z2362,Z2362⟩,⟨Z3352,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3680,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),Z4690,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1689 65),Z5794,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2692 u60 60),(R (R Z7036 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u15 Z290 15),Z3874,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1158,Z5320,Z1158,Z1158⟩,⟨Z1929,(R Z6270 u104 104),Z1929,Z1929⟩,⟨(R u53 Z2818 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4306,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,Z5492,Z1328,Z1328⟩,⟨Z2226,(R Z6654 u104 104),Z2226,Z2226⟩,⟨(R u124 Z3093 124),(R Z7420 u47 47),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4536 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1500,Z5687,Z1500,Z1500⟩,⟨(R (R Z2449 u79 79) u103 103),Z6904,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3415,(R (R Z7629 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3732,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),Z5200,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1760 u106 106),Z5839,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2722 53),Z7107,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3955,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1180,(R (R (R Z5363 u42 42) u103 103) u106 106),Z1180,Z1180⟩,⟨(R Z1972 u104 104),Z6350,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2883 u64 64),(R Z7275 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4361,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1367,(R Z5538 u103 103),Z1367,Z1367⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z6710 u64 64) u128 128),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7457,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4565 u42 42) u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1553,(R (R (R Z5712 u42 42) u103 103) u106 106),Z1553,Z1553⟩,⟨Z2484,Z6928,Z2484,Z2484⟩,⟨Z3493,(R (R Z7672 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z5254,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1816 u103 103),(R Z6006 u104 104),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2743 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4226,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5393,Z1235,Z1235⟩,⟨Z2041,Z6450,Z2041,Z2041⟩,⟨(R u57 Z2926 57),(R Z7301 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z644,Z4406,Z644,Z644⟩,⟨Z1394,Z5560,Z1394,Z1394⟩,⟨Z2323,Z6781,Z2323,Z2323⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R (R Z7478 u64 64) u104 104) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4588 u42 42) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u15 Z1569 15),(R Z5748 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2576,(R Z6968 u47 47),Z2576,Z2576⟩,⟨Z3572,(R (R Z7711 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7766 u47 47),(R u65 Z24 65)⟩,⟨Z950,Z4657,Z950,Z950⟩,⟨(R u32 Z1614 32),(R (R Z5777 u42 42) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2658,(R Z7016 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3830,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1129,Z5290,Z1129,Z1129⟩,⟨Z1871,(R (R Z6168 u64 64) u128 128),Z1871,Z1871⟩,⟨(R u117 Z2784 117),Z7203,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4276 u42 42) u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1310,(R Z5459 u103 103),Z1310,Z1310⟩,⟨Z2193,(R Z6592 u47 47),Z2193,Z2193⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7395 u47 47),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z696 78),Z4508,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1471,(R (R Z5664 u42 42) u106 106),Z1471,Z1471⟩,⟨(R u78 Z2378 78),(R (R Z6871 u47 47) u104 104),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3359,Z7579,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,Z7801,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),Z4708,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1700 65),Z5806,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2698,Z7048,Z2698,Z2698⟩⟩,⟨⟨Z310,Z3878,Z310,Z310⟩,⟨Z1163,(R Z5329 u103 103),Z1163,Z1163⟩,⟨Z1941,Z6298,Z1941,Z1941⟩,⟨(R u53 Z2822 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4314,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1335,(R Z5521 u103 103),Z1335,Z1335⟩,⟨(R Z2236 u123 123),(R (R (R Z6670 u64 64) u104 104) u128 128),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z7433 u64 64) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4548 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1513 32),Z5693,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6909,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3422,(R Z7637 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3738,(R (R (R Z7842 u64 64) u104 104) u128 128),(R u4 Z156 4)⟩,⟨(R u53 Z1036 53),Z5208,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1764 u106 106),Z5845,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2728 53),Z7118,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4194,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1191 32),(R Z5369 u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z1976 u104 104),Z6370,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2907 u128 128),(R Z7279 u104 104),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z599,Z4366,Z599,Z599⟩,⟨Z1372,(R (R Z5543 u42 42) u106 106),Z1372,Z1372⟩,⟨(R u124 Z2276 124),(R Z6725 u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3180 u64 64),(R Z7462 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z811,(R (R Z4570 u42 42) u106 106),Z811,Z811⟩,⟨(R u32 Z1557 32),(R Z5721 u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2502 u104 104),Z6934,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3506,(R (R Z7681 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3787,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1108 86),(R Z5261 u103 103),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u4 Z1825 4),Z6034,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),Z7176,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4234,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5401,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,(R (R Z6492 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u121 Z2931 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4418,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1405 32),Z5570,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2332,(R Z6790 u47 47),Z2332,Z2332⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z7486 u47 47),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R Z890 u22 22),Z4604,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u15 Z1573 15),(R (R Z5755 u42 42) u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2585,(R Z6986 u104 104),Z2585,Z2585⟩,⟨Z3579,(R (R Z7729 u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R (R Z7747 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u86 Z903 86),Z4620,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5762 u42 42) u106 106),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2608,(R (R Z7000 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨(R u1 Z180 1),Z3797,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1117 86),(R (R Z5269 u42 42) u106 106),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u4 Z1834 4),(R Z6090 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,Z7186,Z2753,Z2753⟩⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨(R u121 Z1274 121),Z5413,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4476 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u124 Z1424 124),Z5582,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2345,Z6821,Z2345,Z2345⟩,⟨Z3319,Z7501,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R (R Z7781 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z964,Z4670,Z964,Z964⟩,⟨(R u32 Z1627 32),(R (R Z5784 u42 42) u106 106),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2666,(R (R Z7024 u47 47) u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u78 Z263 78),Z3837,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1146,Z5303,Z1146,Z1146⟩,⟨(R u117 Z1905 117),Z6218,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7224 u47 47),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4286,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1316,(R (R Z5467 u42 42) u106 106),Z1316,Z1316⟩,⟨(R Z2215 u47 47),Z6622,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3010 57),(R Z7408 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z701 78),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1485,(R (R Z5670 u42 42) u106 106),Z1485,Z1485⟩,⟨(R u78 Z2394 78),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3378,Z7597,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R (R Z7814 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),Z4730,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1734 u42 42),Z5821,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2705,Z7077,Z2705,Z2705⟩⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,⟨Z1172,Z5338,Z1172,Z1172⟩,⟨Z1949,(R Z6326 u104 104),Z1949,Z1949⟩,⟨(R u117 Z2845 117),(R Z7259 u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4336,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1340,Z5530,Z1340,Z1340⟩,⟨Z2242,(R (R Z6688 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7447 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4555 u42 42) u106 106),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5703,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2472,(R (R Z6916 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3460,(R Z7649 u47 47),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3758,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5225 u42 42) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,⟨(R u53 Z2736 53),Z7133,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4208,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u86 Z1211 86),(R (R Z5376 u42 42) u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2032,Z6410,Z2032,Z2032⟩,⟨(R u57 Z2914 57),(R (R Z7289 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4384 u42 42) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1381,(R (R Z5549 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2295,Z6740,Z2295,Z2295⟩,⟨(R Z3205 u128 128),Z7469,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4576 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1562 32),(R Z5734 u103 103),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6943 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3542,(R Z7691 u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3601,(R (R (R Z7758 u64 64) u104 104) u128 128),(R u1 Z16 1)⟩,⟨Z922,Z4634,Z922,Z922⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5767 u42 42) u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2613,Z7005,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z212 65),Z3806,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1122 86),(R (R Z5273 u42 42) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u68 Z1848 68),Z6126,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),Z7193,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4258,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1280 121),Z5424,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6562,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R (R Z7382 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4492,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u124 Z1436 124),(R Z5654 u103 103),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2350,(R (R Z6838 u64 64) u128 128),Z2350,Z2350⟩,⟨Z3339,(R (R Z7530 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3674,(R (R Z7790 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z969,Z4676,Z969,Z969⟩,⟨(R (R u32 Z1631 32) u64 64),Z5790,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2678,(R (R Z7033 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u86 Z270 86),Z3866,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1154,(R Z5316 u103 103),Z1154,Z1154⟩,⟨(R Z1919 u103 103),(R (R Z6232 u64 64) u128 128),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2809 53),Z7231,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4294,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1322,Z5473,Z1322,Z1322⟩,⟨Z2220,(R Z6642 u47 47),Z2220,Z2220⟩,⟨(R u57 Z3014 57),Z7413,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4528 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1497,Z5681,Z1497,Z1497⟩,⟨Z2433,(R (R Z6900 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3388,(R (R Z7617 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,(R (R Z7829 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5197 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1741,Z5830,Z1741,Z1741⟩,⟨(R u124 Z2710 124),Z7087,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3910,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1177,Z5356,Z1177,Z1177⟩,⟨Z1967,Z6342,Z1967,Z1967⟩,⟨Z2878,Z7267,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z583 68),Z4350,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1363,(R Z5534 u103 103),Z1363,Z1363⟩,⟨(R (R Z2265 u42 42) u60 60),(R (R Z6700 u64 64) u128 128),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7452 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z4560 u42 42) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u86 Z1544 86),(R (R (R Z5709 u42 42) u103 103) u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6924,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3488,(R Z7661 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R Z5247 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1813 u103 103),Z5868,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2740 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4214 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u86 Z1221 86),Z5386,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2038,Z6442,Z2038,Z2038⟩,⟨(R u57 Z2920 57),Z7295,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4398,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1391 u123 123),Z5555,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2320,(R Z6761 u47 47),Z2320,Z2320⟩,⟨Z3211,(R Z7474 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z864,(R (R Z4584 u42 42) u106 106),Z864,Z864⟩,⟨Z1566,(R Z5742 u103 103),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6962,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3548,(R Z7699 u104 104),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7763 u47 47),(R u65 Z21 65)⟩,⟨Z941,Z4650,Z941,Z941⟩,⟨(R u32 Z1609 32),(R (R Z5772 u42 42) u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2639,Z7011,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z219 65),Z3827,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1126 86),Z5281,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u68 Z1860 68),Z6154,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),Z7198,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4273 u42 42) u106 106),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1300,(R (R Z5444 u42 42) u106 106),Z1300,Z1300⟩,⟨(R Z2131 u106 106),(R Z6577 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2953 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4499,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1455,(R Z5661 u103 103),Z1455,Z1455⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z6860 u47 47),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3353,Z7567,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,(R (R Z7796 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),Z4696,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1692 65),Z5798,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,Z7038,Z2693,Z2693⟩⟩,⟨⟨(R u15 Z296 15),Z3875,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1160,Z5322,Z1160,Z1160⟩,⟨Z1935,Z6278,Z1935,Z1935⟩,⟨(R u53 Z2819 53),(R Z7242 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4308,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1329,Z5501,Z1329,Z1329⟩,⟨Z2228,(R Z6658 u104 104),Z2228,Z2228⟩,⟨(R u124 Z3094 124),Z7421,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4537 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 Z1501 32),Z5688,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2450 u79 79),Z6905,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3417,(R (R Z7632 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3733,(R (R Z7837 u47 47) u104 104),(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),Z5204,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1761,Z5841,Z1761,Z1761⟩,⟨(R u53 Z2723 53),Z7108,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3958,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1181,(R Z5365 u103 103),Z1181,Z1181⟩,⟨(R Z1973 u104 104),Z6358,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2892,Z7276,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z590 68),Z4362,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1368,(R Z5540 u103 103),Z1368,Z1368⟩,⟨Z2273,Z6715,Z2273,Z2273⟩,⟨Z3158,(R Z7458 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4566 u42 42) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u32 Z1554 32),(R (R (R Z5713 u42 42) u103 103) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2487,(R Z6929 u47 47),Z2487,Z2487⟩,⟨Z3495,(R Z7674 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1103 86),Z5256,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1817 u103 103),Z6014,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2744 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z5395,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2042,Z6454,Z2042,Z2042⟩,⟨(R u57 Z2927 57),Z7303,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z645,Z4414,Z645,Z645⟩,⟨(R u32 Z1395 32),Z5562,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2325,Z6785,Z2325,Z2325⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7482 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z887 u22 22),Z4592,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u15 Z1570 15),(R Z5749 u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2581,(R (R Z6970 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3574,(R Z7721 u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z954,Z4658,Z954,Z954⟩,⟨(R u32 Z1617 32),(R (R Z5778 u42 42) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2660 u123 123),(R Z7019 u47 47),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z250 u14 14),Z3831,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1131,Z5294,Z1131,Z1131⟩,⟨(R u53 Z1874 53),Z6174,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),Z7215,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z517,Z4278,Z517,Z517⟩,⟨Z1311,(R Z5462 u103 103),Z1311,Z1311⟩,⟨Z2198,Z6594,Z2198,Z2198⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z697 78),Z4509,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1473,(R (R Z5665 u42 42) u106 106),Z1473,Z1473⟩,⟨(R u78 Z2383 78),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3372,Z7586,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3688,(R (R Z7805 u47 47) u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),Z4714,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1703 65),Z5807,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2700 124),(R (R Z7052 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z328 u79 79),Z3879,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1164,(R (R Z5330 u42 42) u106 106),Z1164,Z1164⟩,⟨Z1942,Z6302,Z1942,Z1942⟩,⟨(R u117 Z2833 117),Z7253,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4324,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1336,(R (R Z5522 u42 42) u106 106),Z1336,Z1336⟩,⟨(R Z2238 u123 123),(R (R (R Z6672 u64 64) u104 104) u128 128),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z7435,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4550 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5694,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2454,Z6910,Z2454,Z2454⟩,⟨Z3424,(R Z7640 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3739,(R (R Z7845 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),(R Z5211 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1765,Z5846,Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R Z7122 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4196,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1200 32),(R Z5371 u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1984,Z6386,Z1984,Z1984⟩,⟨(R Z2908 u104 104),(R (R Z7280 u47 47) u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u15 Z611 15),Z4368,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1373,(R (R Z5544 u42 42) u106 106),Z1373,Z1373⟩,⟨(R u124 Z2278 124),(R Z6728 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3181 u64 64),Z7464,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4572 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1558 32),(R Z5723 u103 103),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2503 u128 128),Z6937,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3536,(R (R Z7684 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3789,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1113 86),(R Z5263 u103 103),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u4 Z1827 4),Z6042,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),Z7179,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4236,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),Z5402,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2053,Z6494,Z2053,Z2053⟩,⟨(R u121 Z2932 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4420,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1406 32),Z5571,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2334,(R (R Z6792 u64 64) u128 128),Z2334,Z2334⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u86 Z895 86),Z4606,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1590,(R (R Z5757 u42 42) u106 106),Z1590,Z1590⟩,⟨Z2599,(R Z6989 u47 47),Z2599,Z2599⟩,⟨Z3581,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37403 ok37403)
