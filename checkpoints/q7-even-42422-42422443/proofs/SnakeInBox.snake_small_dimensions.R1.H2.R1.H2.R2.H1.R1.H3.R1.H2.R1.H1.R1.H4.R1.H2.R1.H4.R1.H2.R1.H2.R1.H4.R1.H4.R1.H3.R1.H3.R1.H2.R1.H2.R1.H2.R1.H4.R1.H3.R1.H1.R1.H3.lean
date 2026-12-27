import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s29892 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 120959031246904) (lf 90117)) (node (lf 8486285992611741450374) (lf 981896874993221684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040730823) (lf 1022424877485293588) (lf 16040730823) (lf 16040730823)) (node (lf 62129454063665) (lf 990906276760911886) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7379454317793767374980) (lf 139647037456436) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131404458762415) (lf 1035927976699232310) (lf 131404458762415) (lf 131404458762415)) (node (lf 103367511432038389123694614) (lf 1022418281489170468) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 8560009908611962896406) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403111059) (lf 8926494804) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 8412679180088710447180) (lf 3825639465) (lf 3825639465)) (node (lf 6376087639) (lf 138003474939984) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 936853186433122330) (lf 3383707) (lf 3383707))) (node (node (lf 1319053) (lf 139646433460231) (lf 1319053) (lf 1319053)) (node (lf 5436416071) (lf 1026940570130219098) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 8560172032700990390284) (lf 15638257865) (lf 15638257865)) (node (lf 3359043) (lf 8560226086891635212320) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1335431) (lf 3383707) (lf 140752253812792) (lf 1335431)) (node (lf 11879653543) (lf 119853210615860) (lf 11879653543) (lf 11879653543)) (node (lf 1071978770662473870) (lf 1022425977131155478) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8892402629997261095088) (lf 6789122476433113088020) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1206973497100812292) (lf 112159112134714) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11216124826914795094032) (lf 1026932871938015290) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076770979996205891734) (lf 124809335062566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443449529) (lf 8560117995003019984918) (lf 16443449529) (lf 16443449529))) (node (node (lf 100615582834835) (lf 117656804884566) (lf 100615582834835) (lf 100615582834835)) (node (lf 17047216302) (lf 1026932873548824652) (lf 17047216302) (lf 17047216302)) (node (lf 827491) (lf 17181728988) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 1153043560733065242) (lf 3195157) (lf 3195157))) (node (node (lf 6375563279) (lf 963865983540740142) (lf 6375563279) (lf 6375563279)) (node (lf 14564335817) (lf 139646433460320) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 5682272792713718054926) (lf 614443) (lf 614443)) (node (lf 3375445) (lf 7231952429390097743908) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1351813) (lf 95666437783598) (lf 8191327254005001420868) (lf 1351813)) (node (lf 1400995) (lf 100061195747382) (lf 1400995) (lf 1400995)) (node (lf 132505178579089) (lf 1022424877887946778) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 990893083023835156) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 139646432919559) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1035945568885194810) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 1022425979412856888) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 7969930271034297679894) (lf 2089211) (lf 2089211))) (node (node (lf 5972959257) (lf 1144034161046044762) (lf 5972959257) (lf 5972959257)) (node (lf 14161584323) (lf 8322285652) (lf 14161584323) (lf 14161584323)) (node (lf 134705812644037) (lf 5682272791614206427148) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309861) (lf 7969786161343779700768) (lf 3309861) (lf 3309861))) (node (node (lf 11208532131) (lf 95665833803822) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1022418279878557708) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 855768601125404686) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490139) (lf 7674728331454972461094) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605869320014184452) (lf 1144009971790233646) (lf 1153040265822011472) (lf 79791760605869320014184452)) (node (lf 1941669) (lf 100062001266742) (lf 1941669) (lf 1941669)) (node (lf 46734814781461) (lf 1022424878290599968) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 7305604289999667413014) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456909) (lf 112159112527948) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 1144039658134208570) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 1022431477776384068) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304358887615) (lf 7674566195271317061658) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 50031738707987) (lf 1080989262411497479) (lf 50031738707987) (lf 50031738707987)) (node (lf 1630279) (lf 1035945568885276758) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 8191075021639542636556) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178809) (lf 120959031050272) (lf 3178809) (lf 3178809))) (node (node (lf 1026913085091496068) (lf 1144009971320455214) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724033677) (lf 1022408384407977998) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 8560009904213916385294) (lf 8523751535) (lf 8523751535)) (node (lf 3457383) (lf 1153029268558086192) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548871) (lf 3252619) (lf 7674728341350577111096) (lf 548871)) (node (lf 1384489) (lf 112158508154932) (lf 1384489) (lf 1384489)) (node (lf 16040730767) (lf 1022435872601735188) (lf 16040730767) (lf 16040730767)) (node (lf 13577312605488242360368) (lf 1044956069359321102) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2885787659) (lf 981884783251111990) (lf 2885787659) (lf 2885787659)) (node (lf 105015105872015) (lf 8855464076158700388406) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881991) (lf 1022431475628900388) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 1153012774138593302) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 139646433132551) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 9371909871923351961676) (lf 12416639129) (lf 12416639129)) (node (lf 140202699612375) (lf 140752723771472) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 1044939577490210842) (lf 3260681) (lf 3260681))) (node (node (lf 14832279693) (lf 95663149187118) (lf 14832279693) (lf 14832279693)) (node (lf 5973286981) (lf 1080983765658763354) (lf 5973286981) (lf 5973286981)) (node (lf 15638241449) (lf 990906276626694156) (lf 15638241449) (lf 15638241449)) (node (lf 3342661) (lf 1153040262600785952) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 3506559) (lf 140751448555600) (lf 1597579)) (node (lf 15637749925) (lf 119855089664052) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192781) (lf 124809334931478) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 7969714097152671875092) (lf 958547) (lf 958547))) (node (node (lf 1155211) (lf 117656670355514) (lf 1155211) (lf 1155211)) (node (lf 132503030849681) (lf 1144026463994478650) (lf 132503030849681) (lf 132503030849681)) (node (lf 53332287348821) (lf 1022418282294476848) (lf 53332287348821) (lf 53332287348821)) (node (lf 15638143161) (lf 120959030968342) (lf 15638143161) (lf 15638143161))) (node (node (lf 963853893275631750) (lf 119855827910746) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 175925618933792) (lf 117654187327572) (lf 175925618933792) (lf 175925618933792)) (node (lf 1876195) (lf 140753059471464) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 855774099891585056) (lf 3162391) (lf 3162391))) (node (node (lf 1288081172622163982) (lf 1035923578652409902) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 5167996995) (lf 9372026979807314968678) (lf 5167996995) (lf 5167996995)) (node (lf 2056429) (lf 6789077437138304417806) (lf 2056429) (lf 2056429)) (node (lf 3359063) (lf 1153035864822644772) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 963865986829303854) (lf 140752253911108) (lf 188423)) (node (lf 11879669925) (lf 1026920777309962294) (lf 11879669925) (lf 11879669925)) (node (lf 6107603027) (lf 1022435873004388378) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 1153029266679037972) (lf 2023635) (lf 2023635))) (node (node (lf 5435957263) (lf 963882476215304199) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 119853210615866) (lf 1499191) (lf 1499191)) (node (lf 12765696389844702937114) (lf 124809335210040) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 208915598884980) (lf 8191327228716233981974) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 12416393367) (lf 125353251864672) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 1144039658134208596) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 8191029985643268849676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326247) (lf 855785095008026656) (lf 3326247) (lf 3326247))) (node (node (lf 12013887651) (lf 963865986091106350) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 1022431474018287628) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 8559982882616152113166) (lf 7584194637) (lf 7584194637)) (node (lf 3408225) (lf 1153040263003439142) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384583) (lf 8926167092) (lf 1153049061915164752) (lf 1384583)) (node (lf 26941189349415) (lf 8043744286519220420662) (lf 26941189349415) (lf 26941189349415)) (node (lf 12544308434414017740820) (lf 1130517866417356832) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007269) (lf 8559982887014198624278) (lf 2007269) (lf 2007269))) (node (node (lf 14027202705) (lf 1144026464598868044) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 131949717749818) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 1130525565414785092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099734106302) (lf 1153009475872096282) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 119857170497674) (lf 1144039658738401380) (lf 119857170497674) (lf 119857170497674)) (node (lf 12027736542807803314182) (lf 8486529212276024311894) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870067985174806694) (lf 990883186882166796) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 7305793446681575456800) (lf 3391803) (lf 3391803))) (node (node (lf 56628540203047) (lf 100063880069172) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629957) (lf 1022425976594284558) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735087) (lf 8191147080333092323342) (lf 8523735087) (lf 8523735087)) (node (lf 3309929) (lf 8191291214212866113584) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286739) (lf 3375485) (lf 8191246182614638837816) (lf 286739)) (node (lf 7046766631) (lf 125351037141044) (lf 7046766631) (lf 7046766631)) (node (lf 14966907023) (lf 140752723279892) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363505) (lf 1153049057485979662) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403029131) (lf 1035927978779656246) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 1035927978175676470) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 140752723410980) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001657) (lf 990888685111476246) (lf 17249001657) (lf 17249001657))) (node (node (lf 10182836929063844724740) (lf 117656670437462) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1414197357163462682) (lf 981896877275037772) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 53332690018385) (lf 1130525566756962392) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244301) (lf 990906277566218266) (lf 3244301) (lf 3244301))) (node (node (lf 2214813719) (lf 1080959575597154350) (lf 2214813719) (lf 2214813719)) (node (lf 7047159881) (lf 1080989262411497568) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 999920072951316492) (lf 909421) (lf 909421)) (node (lf 3293511) (lf 8560289137286418513952) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 8926494727) (lf 140752388079710) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 139646433230900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396716465226405969936) (lf 140752723296278) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974899) (lf 1153009475469443092) (lf 974899) (lf 974899))) (node (node (lf 1171471) (lf 126452763508794) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 125351037141050) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1022435874480783408) (lf 53332287332377) (lf 53332287332377)) (node (lf 1108019664322756792) (lf 7305793441184017317910) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1677910037) (lf 1080983766262743130) (lf 1677910037) (lf 1677910037)) (node (lf 175925618933792) (lf 119853210615892) (lf 175925618933792) (lf 175925618933792)) (node (lf 1876069) (lf 7674485122781442850828) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 6494001599448057430048) (lf 3359007) (lf 3359007))) (node (node (lf 270353) (lf 918829987132964910) (lf 270353) (lf 270353)) (node (lf 13758980291) (lf 1022395190134030348) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 7969669057857863204878) (lf 2056431) (lf 2056431)) (node (lf 3490135) (lf 990888686185218086) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 95666572099630) (lf 8560262136579375169606) (lf 1237127)) (node (lf 1400973) (lf 918834385179476022) (lf 1400973) (lf 1400973)) (node (lf 6107586627) (lf 140752723329050) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 999920073488187412) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 112159246516300) (lf 3288604689) (lf 3288604689)) (node (lf 11437512781245968695318) (lf 119855089664058) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610379350219) (lf 124807724646468) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089087) (lf 8560289131788860375062) (lf 2089087) (lf 2089087))) (node (node (lf 14563877013) (lf 131950455947360) (lf 14563877013) (lf 14563877013)) (node (lf 97926090784102505085681668) (lf 1144046255204073556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 8191048000041778364428) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 990893083829141536) (lf 3244337) (lf 3244337))) (node (node (lf 55528894308389) (lf 981880384600621102) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124496039062568972) (lf 1022439170599796748) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177957) (lf 6789122473134578204686) (lf 16175177957) (lf 16175177957)) (node (lf 3514795) (lf 1153022671488221232) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 8926265396) (lf 1153043564893814872) (lf 1384581)) (node (lf 11142328842871013457958) (lf 963870384137617462) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 65427317923927) (lf 138003474546720) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800631) (lf 6789122477532624715798) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 119855827861588) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 981896874993287244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1022431477910601798) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 7969786158045244817434) (lf 3162371) (lf 3162371))) (node (node (lf 1269909) (lf 126452897906790) (lf 1269909) (lf 1269909)) (node (lf 15503794375) (lf 9372026971011221946454) (lf 15503794375) (lf 15503794375)) (node (lf 62129454243881) (lf 1153018271025725452) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522875) (lf 8191237162221244547104) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952419553286) (lf 119852807700532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707800064226900869260) (lf 140752723230734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194287) (lf 1153022669206519822) (lf 16175194287) (lf 16175194287)) (node (lf 3506539) (lf 1153040263674527792) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 990910677626060856) (lf 1204357)) (node (lf 3825606697) (lf 117654187327540) (lf 3825606697) (lf 3825606697)) (node (lf 999913480043151502) (lf 1022408384944848918) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132506789224625) (lf 8191029990041315360788) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476885643) (lf 1080963973643681799) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 112155823800378) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 1022424878693253158) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248985305) (lf 7674674279463350894614) (lf 17248985305) (lf 17248985305))) (node (node (lf 5838675991) (lf 1080981567239487574) (lf 5838675991) (lf 5838675991)) (node (lf 140200551833775) (lf 1080976068271931468) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457315920) (lf 124809469722718) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162383) (lf 999920073890840602) (lf 3162383) (lf 3162383))) (node (node (lf 6375612439) (lf 8855256906177794457646) (lf 6375612439) (lf 6375612439)) (node (lf 15638012103) (lf 126452159529056) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 5534689832924518449166) (lf 909411) (lf 909411)) (node (lf 3490125) (lf 6789194542823244169252) (lf 3490125) (lf 3490125)))) (node (node (node (lf 303109) (lf 95666437570606) (lf 7969930296323065118788) (lf 303109)) (node (lf 3154468875) (lf 126452159529012) (lf 3154468875) (lf 3154468875)) (node (lf 16174948557) (lf 1022408385213284378) (lf 16174948557) (lf 16174948557)) (node (lf 111830139851395718072385586) (lf 6789194534027151147028) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956875) (lf 8321974279) (lf 9731956875) (lf 9731956875)) (node (lf 12282388643) (lf 139646433132602) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210304249880) (lf 140752723509296) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1024123) (lf 1153029266813255702) (lf 1024123) (lf 1024123))) (node (node (lf 2214797333) (lf 119855693922394) (lf 2214797333) (lf 2214797333)) (node (lf 5570617411) (lf 1144034160575987796) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076773038304280644) (lf 855765302456254476) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457315) (lf 1153012774809681952) (lf 3457315) (lf 3457315))) (node (node (lf 10805772432) (lf 918829989817319470) (lf 10805772432) (lf 10805772432)) (node (lf 1794251) (lf 1022405085738827788) (lf 1794251) (lf 1794251)) (node (lf 1859755) (lf 1153003977508569102) (lf 1859755) (lf 1859755)) (node (lf 3359067) (lf 8560118003799113007142) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335889) (lf 1080959577141149742) (lf 1153049061244076102) (lf 335889)) (node (lf 1450125) (lf 8412634131997808754742) (lf 1450125) (lf 1450125)) (node (lf 14430134419) (lf 1022413883174158368) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 5903651740395191353366) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715087) (lf 1080976069681348684) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091751) (lf 131948912312378) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733373595) (lf 138003609010270) (lf 121510733373595) (lf 121510733373595)) (node (lf 1720444884832075870) (lf 6493974574551758274586) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1269787) (lf 139647037456480) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 8486484176279750525014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 855771899526119436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 882809991307231264) (lf 3424565) (lf 3424565))) (node (node (lf 10773348927598900822020) (lf 1080959575597514798) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912724082829) (lf 140754333827084) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941733) (lf 7674566188674247294990) (lf 1941733) (lf 1941733)) (node (lf 3457381) (lf 999903582692818992) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646737) (lf 126452897726516) (lf 140753059414120) (lf 1646737)) (node (lf 97318524510351) (lf 8855419040162426601526) (lf 97318524510351) (lf 97318524510351)) (node (lf 65427317907527) (lf 140752723378208) (lf 65427317907527) (lf 65427317907527)) (node (lf 2089207) (lf 7674566193072293806102) (lf 2089207) (lf 2089207))) (node (node (lf 10134659219) (lf 125351037140999) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 112158508220492) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 140754334302278) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293443) (lf 855785094605373466) (lf 3293443) (lf 3293443))) (node (node (lf 1810587) (lf 131950456045680) (lf 1810587) (lf 1810587)) (node (lf 15503909063) (lf 1080983764853325914) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960214593576) (lf 120959030886412) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3440961) (lf 1153030366995988512) (lf 3440961) (lf 3440961))) (node (node (lf 127005338427555) (lf 8321974324) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027415751) (lf 1022408384810631188) (lf 14027415751) (lf 14027415751)) (node (lf 2089199) (lf 1044939576684904462) (lf 2089199) (lf 2089199)) (node (lf 3457393) (lf 1153043562209460272) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 999903583229689912) (lf 286725)) (node (lf 8486322021408760414342) (lf 112156629106740) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027382927) (lf 1022425976996937748) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488510992464) (lf 1153035863346249742) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1138699) (lf 918834388467810358) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 1080963973644025910) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110882003) (lf 124807321780260) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783959) (lf 1153009475603660822) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013723795) (lf 9060712532) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 8486466156383682871372) (lf 3825639449) (lf 3825639449)) (node (lf 8523604059) (lf 1022439175163199568) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 972881983452151834) (lf 3178761) (lf 3178761))) (node (node (lf 14832377997) (lf 139647037456508) (lf 14832377997) (lf 14832377997)) (node (lf 5973286983) (lf 9371972930014716657754) (lf 5973286983) (lf 5973286983)) (node (lf 15638257833) (lf 1153029266142167052) (lf 15638257833) (lf 15638257833)) (node (lf 3195205) (lf 1153035864554209312) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3408255) (lf 140750643249220) (lf 1597575)) (node (lf 12416524455) (lf 1026940568519524404) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 1022431474689376278) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 855771900062990356) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9887797105876965343236) (lf 112159246352442) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702697) (lf 1035940071326974010) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061472918) (lf 1044959919260631078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248887001) (lf 1153022669743390742) (lf 17248887001) (lf 17248887001))) (node (node (lf 118209782161559) (lf 1144031962022789206) (lf 118209782161559) (lf 118209782161559)) (node (lf 139650796011694) (lf 9371972922318135263308) (lf 139650796011694) (lf 139650796011694)) (node (lf 843875) (lf 17181925596) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 1153049058291286042) (lf 3227925) (lf 3227925))) (node (node (lf 6375530511) (lf 981880382318657582) (lf 6375530511) (lf 6375530511)) (node (lf 15638077641) (lf 1035953266943115364) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 5903633721598635327502) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424597) (lf 990893084097576996) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1613957) (lf 95663149137927) (lf 8560262135479863541828) (lf 1613957)) (node (lf 1400971) (lf 963870381587251254) (lf 1400971) (lf 1400971)) (node (lf 1080978823225868432) (lf 1022425977399590938) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007219) (lf 1153022669609173012) (lf 2007219) (lf 2007219))) (node (node (lf 1140973581) (lf 112159112200268) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741530148) (lf 1080981565829988410) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232909905947) (lf 1022431476971077688) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056411) (lf 990906277297782806) (lf 2056411) (lf 2056411))) (node (node (lf 5973155865) (lf 1144034160575987719) (lf 5973155865) (lf 5973155865)) (node (lf 14161600707) (lf 139646433230932) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 5903633720499123699724) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162407) (lf 990888685782564896) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 8043744282121173909550) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 124807321583628) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 7305604285601620901902) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 1153029267886997542) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1106053) (lf 1144009971924451374) (lf 999920077514719312) (lf 1106053)) (node (lf 1941645) (lf 1026920777310175286) (lf 1941645) (lf 1941645)) (node (lf 48933972254741) (lf 882793496149786656) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 7674539171474529533974) (lf 7852564565) (lf 7852564565))) (node (node (lf 14026940557) (lf 112158508154887) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 1080990361923141690) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675210) (lf 1022435875822960708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358756543) (lf 990879889286758426) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 50031738707979) (lf 125353252061284) (lf 50031738707979) (lf 50031738707979)) (node (lf 56630687899719) (lf 1080981565830070358) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 1153009474932572172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277113) (lf 999903581619077152) (lf 3277113) (lf 3277113))) (node (node (lf 1368103) (lf 918834384642424884) (lf 1368103) (lf 1368103)) (node (lf 130306960662733) (lf 1022413881966198798) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584210991) (lf 1153009475066789902) (lf 7584210991) (lf 7584210991)) (node (lf 3211625) (lf 1153030368069730352) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 990899682509619256) (lf 155659)) (node (lf 2751782949) (lf 1144026463994478644) (lf 2751782949) (lf 2751782949)) (node (lf 14966939847) (lf 124809334915092) (lf 14966939847) (lf 14966939847)) (node (lf 13577312604388730732592) (lf 140752253468686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5033271307) (lf 100064484393014) (lf 5033271307) (lf 5033271307)) (node (lf 131404458745999) (lf 1026920778920919094) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804653084887) (lf 1022435873675477028) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577650871) (lf 6789194535126662774806) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 139647037456468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717040758936) (lf 981896875395989580) (lf 101717040758936) (lf 101717040758936)) (node (lf 17114587355) (lf 140754334384208) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 140750240301082) (lf 3293449) (lf 3293449))) (node (node (lf 1810581) (lf 963865983540690990) (lf 1810581) (lf 1810581)) (node (lf 7047028805) (lf 9372026973210245202010) (lf 7047028805) (lf 7047028805)) (node (lf 16175145161) (lf 1153035863212032012) (lf 16175145161) (lf 16175145161)) (node (lf 3162439) (lf 999920074293493792) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3539327) (lf 120960776126552) (lf 1335443)) (node (lf 12416589993) (lf 1144034160575987764) (lf 12416589993) (lf 12416589993)) (node (lf 53331750395921) (lf 1022439171270885398) (lf 53331750395921) (lf 53331750395921)) (node (lf 958515) (lf 990879888884105236) (lf 958515) (lf 958515))) (node (node (lf 13758472331) (lf 8926265402) (lf 13758472331) (lf 13758472331)) (node (lf 16174686377) (lf 117653516222522) (lf 16174686377) (lf 16174686377)) (node (lf 53332287348809) (lf 1022424879364341808) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153056760913527000) (lf 999903580947988502) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 963870386017198214) (lf 1026940570868416602) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 21475295280) (lf 1080981565829988436) (lf 21475295280) (lf 21475295280)) (node (lf 1892579) (lf 140754334580840) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 7231862355198526914592) (lf 3211543) (lf 3211543))) (node (node (lf 1288081172622131214) (lf 1080959575597203502) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 6107537483) (lf 1144040757646032998) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 855766402102116366) (lf 1941707) (lf 1941707)) (node (lf 3408215) (lf 1044956070835716132) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 981880385204600878) (lf 1153049061109858372) (lf 319495)) (node (lf 1450155) (lf 1080963973643714614) (lf 1450155) (lf 1450155)) (node (lf 5704933443) (lf 124809334964250) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 990906277163565076) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 963882479503720524) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 1026940568519524410) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388194831515674) (lf 1130525564609478712) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 208915598884972) (lf 1153040261929697302) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14563877015) (lf 125353386082400) (lf 14563877015) (lf 14563877015)) (node (lf 55530505150531) (lf 126452159529044) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229092) (lf 8559964867118130970636) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359023) (lf 7231952427191074488352) (lf 3359023) (lf 3359023))) (node (node (lf 8338730055520019054755) (lf 9371909855430677545006) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 1022435872064864268) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501029) (lf 1153006176531857422) (lf 8389501029) (lf 8389501029)) (node (lf 3440993) (lf 140752253665318) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1646727) (lf 5637570567) (lf 999920078051590232) (lf 1646727)) (node (lf 26941189316623) (lf 963870382258569270) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 1022435873407041568) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1153006177068728342) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252850316) (lf 117656670355540) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505322647) (lf 1144046255204073530) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956382669815962) (lf 1044959921273897028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9408965512754617893054) (lf 1153012774407028762) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805797005) (lf 1080990363332509798) (lf 10805797005) (lf 10805797005)) (node (lf 98531217821732469624815622) (lf 1026938371106963542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 7231916387398939181068) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 7674728328156437577760) (lf 3440955) (lf 3440955))) (node (node (lf 88858040197222780681601030) (lf 112155286782004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 1022431474152505358) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 1153018271159943182) (lf 16175194343) (lf 16175194343)) (node (lf 3359083) (lf 1153035865627951152) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3391869) (lf 990906279579484216) (lf 548883)) (node (lf 3288670245) (lf 131948912214068) (lf 3288670245) (lf 3288670245)) (node (lf 16040648847) (lf 140754333892628) (lf 16040648847) (lf 16040648847)) (node (lf 141303419347177) (lf 5903633724897170210836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403045515) (lf 1035927978913873974) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 1080963974449463350) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976631447) (lf 140754334023716) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577798361) (lf 8191147084731138834454) (lf 16577798361) (lf 16577798361))) (node (node (lf 10182981044251920580612) (lf 117656804655190) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1414197357163397146) (lf 9371927886321861476428) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 53332690018337) (lf 1044959922616074328) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260685) (lf 8191291202118238208026) (lf 3260685) (lf 3260685))) (node (node (lf 2214813711) (lf 95665833541678) (lf 2214813711) (lf 2214813711)) (node (lf 13490512069) (lf 125352647884896) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 1044956069225103372) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 1153043561135718432) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 139647037456389) (lf 140753059168360) (lf 1089541)) (node (lf 1400875) (lf 125352647884852) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078722576) (lf 140754333909014) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 811091) (lf 7231862348601457147924) (lf 811091) (lf 811091))) (node (node (lf 3154255887) (lf 131950321729594) (lf 3154255887) (lf 3154255887)) (node (lf 3691421747) (lf 126450682986554) (lf 3691421747) (lf 3691421747)) (node (lf 103971162662587912732344344) (lf 124809335144496) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153056760108089528) (lf 7674728322658879438870) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 2214797335) (lf 1080983764853276679) (lf 2214797335) (lf 2214797335)) (node (lf 175925618933792) (lf 1026940568519524436) (lf 175925618933792) (lf 175925618933792)) (node (lf 59930430971941) (lf 990869992742436876) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408159) (lf 855775199403229216) (lf 3408159) (lf 3408159))) (node (node (lf 794657) (lf 7896125293534955274286) (lf 794657) (lf 794657)) (node (lf 14698520779) (lf 1022398488668962828) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 990874390923231246) (lf 1958091) (lf 1958091)) (node (lf 3211609) (lf 8560081975002093977638) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1368199) (lf 1026916381478387758) (lf 1153040265150922822) (lf 1368199)) (node (lf 1450149) (lf 7896125297933001785398) (lf 1450149) (lf 1450149)) (node (lf 6107586579) (lf 140754333941786) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 1044956069761974292) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 1026932874152804428) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 1144034160575987770) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350171) (lf 124808529952848) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902529118) (lf 1153043560464629782) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416458905) (lf 8926494816) (lf 12416458905) (lf 12416458905)) (node (lf 97926681079912863791333380) (lf 139646433460308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65428391796839) (lf 6051252709085342334988) (lf 65428391796839) (lf 65428391796839)) (node (lf 3260721) (lf 8191183119025716002848) (lf 3260721) (lf 3260721))) (node (node (lf 10773132748219717271556) (lf 9371927869829187059758) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12249124497688531337228) (lf 1130525561656688652) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177933) (lf 855771899660337166) (lf 16175177933) (lf 16175177933)) (node (lf 3375461) (lf 936853187909517360) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646725) (lf 9060483124) (lf 1153049062452035672) (lf 1646725)) (node (lf 11142328842871013457934) (lf 981884780768084022) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 52232775720983) (lf 1022439171941974048) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 855771900197208086) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 8926265428) (lf 5570207763) (lf 5570207763)) (node (lf 9076626847213796245654) (lf 1026932871938080844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 1022435875957178438) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195139) (lf 990888685379911706) (lf 3195139) (lf 3195139))) (node (node (lf 14832328853) (lf 1144040758115811430) (lf 14832328853) (lf 14832328853)) (node (lf 14430036163) (lf 1144031961553010774) (lf 14430036163) (lf 14430036163)) (node (lf 62129454227529) (lf 7231952416195958210572) (lf 62129454227529) (lf 62129454227529)) (node (lf 3350935) (lf 8560172043696106668064) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 6442926132) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898132620) (lf 140754333843470) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 936853185627815950) (lf 17114718439) (lf 17114718439)) (node (lf 3285391) (lf 999920075367235632) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 8191327247407931654200) (lf 1335429)) (node (lf 7046832169) (lf 1080981565829988404) (lf 7046832169) (lf 7046832169)) (node (lf 1071971074081079438) (lf 1022413882503069718) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 141303419117745) (lf 6493947549655459119124) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 13624369291) (lf 1080963975187660854) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 963882476215304250) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061571270) (lf 1022425978204897318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985273) (lf 7969822184643240591382) (lf 17248985273) (lf 17248985273))) (node (node (lf 5838659603) (lf 1080981567373705302) (lf 5838659603) (lf 5838659603)) (node (lf 12819284142) (lf 112158508318796) (lf 12819284142) (lf 12819284142)) (node (lf 1585320401457315872) (lf 138003609256030) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211535) (lf 1044956070164627482) (lf 3211535) (lf 3211535))) (node (node (lf 6375612431) (lf 819750798014988334) (lf 6375612431) (lf 6375612431)) (node (lf 14027399365) (lf 1144040757645852768) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 5903624714399380570126) (lf 909387) (lf 909387)) (node (lf 3211601) (lf 990888686051000356) (lf 3211601) (lf 3211601)))) (node (node (node (lf 565253) (lf 95666571788334) (lf 990906280384790596) (lf 565253)) (node (lf 3959775267) (lf 131949717749812) (lf 3959775267) (lf 3959775267)) (node (lf 14027432081) (lf 1022413882771505178) (lf 14027432081) (lf 14027432081)) (node (lf 2023669) (lf 990888684977258516) (lf 2023669) (lf 2023669))) (node (node (lf 11745239183) (lf 9060712506) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 981902372551442490) (lf 12282388627) (lf 12282388627)) (node (lf 14564384969) (lf 140754334122032) (lf 14564384969) (lf 14564384969)) (node (lf 1040507) (lf 7674737329858134196246) (lf 1040507) (lf 1040507))) (node (node (lf 3825410069) (lf 119855089664007) (lf 3825410069) (lf 3825410069)) (node (lf 97322144410151951708749891) (lf 125351037239380) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280612) (lf 7231790286609372577804) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 6789194540624220913696) (lf 3178789) (lf 3178789))) (node (node (lf 1335331) (lf 981880382318870574) (lf 1335331) (lf 1335331)) (node (lf 1663115) (lf 1022407284762116108) (lf 1663115) (lf 1663115)) (node (lf 2056395) (lf 5903651735997144842254) (lf 2056395) (lf 2056395)) (node (lf 3391835) (lf 1153022670817132582) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598033) (lf 95666438111278) (lf 990910679236673616) (lf 598033)) (node (lf 1941681) (lf 8855355989767643299894) (lf 1941681) (lf 1941681)) (node (lf 14698569923) (lf 1022418281220735008) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 6125012669280108625942) (lf 2007157) (lf 2007157))) (node (node (lf 11879456911) (lf 1080976068271767559) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091735) (lf 8322285626) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066955) (lf 127558584090728) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902529118) (lf 6789122479731647971354) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3959644179) (lf 1035953267547095140) (lf 3959644179) (lf 3959644179)) (node (lf 1026930679425286276) (lf 8855419057754612645974) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 7231844329804901122060) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408183) (lf 891817190561988640) (lf 3408183) (lf 3408183))) (node (node (lf 10773348927599102173188) (lf 95665833902126) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 121509793849541) (lf 1022399588314824718) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941709) (lf 7969714093854136991758) (lf 1941709) (lf 1941709)) (node (lf 3506533) (lf 1044939578966605872) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384601) (lf 131950321729588) (lf 1153049062854688862) (lf 1384601)) (node (lf 105015240155303) (lf 981884782647132214) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232641372183) (lf 140754333990944) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023655) (lf 7969714098252183502870) (lf 2023655) (lf 2023655))) (node (node (lf 10403094675) (lf 126452897726548) (lf 10403094675) (lf 10403094675)) (node (lf 3825655861) (lf 1144026463994544204) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 1022435876628267088) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 990893083426488346) (lf 3416479) (lf 3416479))) (node (node (lf 10805747853) (lf 1144046255673950320) (lf 10805747853) (lf 10805747853)) (node (lf 8486466154191170060422) (lf 119855089713242) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 140750240186380) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473729) (lf 7969930276531855818784) (lf 3473729) (lf 3473729))) (node (node (lf 127005875298467) (lf 139646432919604) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966989003) (lf 1022413882368851988) (lf 14966989003) (lf 14966989003)) (node (lf 17114718383) (lf 140750240202766) (lf 17114718383) (lf 17114718383)) (node (lf 3482023) (lf 1153049059767681072) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3506547) (lf 1044939579503476792) (lf 90119)) (node (lf 8486322024707362447494) (lf 1035940071326974004) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16040845521) (lf 1022431474555158548) (lf 16040845521) (lf 16040845521)) (node (lf 13577312605488510992432) (lf 8191327224318187470862) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1006739467) (lf 100064484294710) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 100063880413238) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 1022424878559035428) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783927) (lf 7305658333195195957270) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161207443) (lf 139646433132549) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 8855401037858544992332) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523604055) (lf 1130525566220091472) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 120959031001114) (lf 3211529) (lf 3211529))) (node (node (lf 1810593) (lf 95661404356654) (lf 1810593) (lf 1810593)) (node (lf 7047028807) (lf 1035947769384976474) (lf 7047028807) (lf 7047028807)) (node (lf 16175145189) (lf 990900779068473356) (lf 16175145189) (lf 16175145189)) (node (lf 3227973) (lf 990910676015448096) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3441023) (lf 140750777466950) (lf 1204363)) (node (lf 15637749927) (lf 1035947767908483124) (lf 15637749927) (lf 15637749927)) (node (lf 53331750395977) (lf 1130517865746268182) (lf 53331750395977) (lf 53331750395977)) (node (lf 974965) (lf 7231844334202947633172) (lf 974965) (lf 974965))) (node (node (lf 1207006482449645572) (lf 8926167098) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11879702673) (lf 1080976068271767610) (lf 11879702673) (lf 11879702673)) (node (lf 9076798001593970114710) (lf 140752723427366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248886969) (lf 936853186164686870) (lf 17248886969) (lf 17248886969))) (node (node (lf 118209782145171) (lf 1144031962157006934) (lf 118209782145171) (lf 118209782145171)) (node (lf 139650796011694) (lf 1035940072803582028) (lf 139650796011694) (lf 139650796011694)) (node (lf 811075) (lf 1130531064717836382) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 6493992592248802672672) (lf 3277077) (lf 3277077))) (node (node (lf 1288047087359016974) (lf 95663954542638) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 15638143177) (lf 1144039658134405220) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 6124994650483552600078) (lf 1958125) (lf 1958125)) (node (lf 3473749) (lf 8560118002699601379364) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 963865986695086126) (lf 999920076709412932) (lf 1105927)) (node (lf 11745452195) (lf 981884780365168694) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 1022431474957811738) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 7674728321559367811092) (lf 2056439) (lf 2056439))) (node (node (lf 2214731791) (lf 112159246417996) (lf 2214731791) (lf 2214731791)) (node (lf 11363716797751741530132) (lf 117656066375738) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12765696389844703002698) (lf 1130517868027969592) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1711436586065756268) (lf 8191291199919214952470) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10268893333) (lf 1144034161180262490) (lf 10268893333) (lf 10268893333)) (node (lf 14161633475) (lf 1035953265466703956) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 7674521151578461880332) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211559) (lf 8191147090228696973344) (lf 3211559) (lf 3211559))) (node (node (lf 11476983971) (lf 963865984212058158) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 1022424876948422668) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 990876589946519566) (lf 7584194661) (lf 7584194661)) (node (lf 3318163) (lf 990906278371524646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187975) (lf 100064484048948) (lf 140752254009424) (lf 1187975)) (node (lf 1062946280492531852) (lf 1080963973643927606) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 64327135043605) (lf 1022425977802244128) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564533) (lf 990876590483390486) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879587985) (lf 112159246745676) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 126452159529018) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675162) (lf 124809335308356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140203773386943) (lf 8191075029336124031002) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14698111123) (lf 125353386279012) (lf 14698111123) (lf 14698111123)) (node (lf 56630687883331) (lf 117656066457686) (lf 56630687883331) (lf 56630687883331)) (node (lf 8781695141208057757862) (lf 7231862344203410636812) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309881) (lf 1044939577892864032) (lf 3309881) (lf 3309881))) (node (node (lf 56628003282983) (lf 100061195714612) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510062301325) (lf 124807321600014) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735143) (lf 1153012773601722382) (lf 8523735143) (lf 8523735143)) (node (lf 3228009) (lf 7969930285327948841008) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286731) (lf 3187075) (lf 1153029269094957112) (lf 286731)) (node (lf 3288670247) (lf 119852807913524) (lf 3288670247) (lf 3288670247)) (node (lf 13624729743) (lf 1130525562193559572) (lf 13624729743) (lf 13624729743)) (node (lf 141303419363561) (lf 8560289127390813863950) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2885902347) (lf 100064618610742) (lf 2885902347) (lf 2885902347)) (node (lf 7010555477762724118670) (lf 9371972910223507357750) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110881943) (lf 124809335046180) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249001705) (lf 855780696290361366) (lf 17249001705) (lf 17249001705))) (node (node (lf 1220629) (lf 981902375437156438) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 8486484170782192386124) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114587351) (lf 124809335472216) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 990899680496353306) (lf 3326217) (lf 3326217))) (node (node (lf 1810573) (lf 981880382318608430) (lf 1810573) (lf 1810573)) (node (lf 5973352521) (lf 1144034160576266330) (lf 5973352521) (lf 5973352521)) (node (lf 16175145129) (lf 990910674673270796) (lf 16175145129) (lf 16175145129)) (node (lf 3211591) (lf 1044956070567280672) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 131950321729543) (lf 140751985426520) (lf 1597587)) (node (lf 15637815465) (lf 131948912312372) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192721) (lf 1130525562327777302) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 8191075026037589147668) (lf 974947) (lf 974947))) (node (node (lf 1187981) (lf 9060483130) (lf 1187981) (lf 1187981)) (node (lf 16174686353) (lf 119852807913530) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348761) (lf 1022425978875985968) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153056760913526968) (lf 1044939577221775382) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 963870385950048390) (lf 1035947770123173978) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 21475295264) (lf 117656066375764) (lf 21475295264) (lf 21475295264)) (node (lf 1859779) (lf 5460875833932270125068) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 8191093047033168429088) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 95665833590830) (lf 1318945) (lf 1318945)) (node (lf 6107521091) (lf 1144046255204171888) (lf 6107521091) (lf 6107521091)) (node (lf 1941675) (lf 7231799294908138962958) (lf 1941675) (lf 1941675)) (node (lf 3424599) (lf 140752253648932) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 981880385338818606) (lf 990906280519008326) (lf 581639)) (node (lf 11879669901) (lf 100063880101942) (lf 11879669901) (lf 11879669901)) (node (lf 6107619411) (lf 1130525562596212762) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 1153035863748902932) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 981896878013235276) (lf 3288473613) (lf 3288473613)) (node (lf 11437233557518980268054) (lf 1035947767908483130) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 104576584825607806998102042) (lf 140752723574840) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1711436586065756268) (lf 999920073622405142) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805780629) (lf 126452897726560) (lf 10805780629) (lf 10805780629)) (node (lf 55531042021443) (lf 1144040757645852756) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003056068993060733092) (lf 1153003977374351372) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457327) (lf 7674674284960909033504) (lf 3457327) (lf 3457327))) (node (node (lf 1351717) (lf 981880382721572910) (lf 1351717) (lf 1351717)) (node (lf 12248998395249496195084) (lf 124809334849548) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315693645) (lf 6125039686479826386958) (lf 7315693645) (lf 7315693645)) (node (lf 3473761) (lf 990893084902883376) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1187973) (lf 117656670355508) (lf 1044956074325377112) (lf 1187973)) (node (lf 61026184060967) (lf 8412679167994082541622) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106587159) (lf 1130522264463933472) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800679) (lf 6125039690877872898070) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 117656804573268) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 139646433460282) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853197) (lf 140752723673156) (lf 14832853197) (lf 14832853197)) (node (lf 17249067249) (lf 855780696558796826) (lf 17249067249) (lf 17249067249))) (node (node (lf 1319067) (lf 1080990363466727526) (lf 1319067) (lf 1319067)) (node (lf 12027736550504451858438) (lf 1035945570361720918) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129454243941) (lf 7674638245168773726220) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473723) (lf 7969876233336327274528) (lf 3473723) (lf 3473723))) (node (node (lf 88859811084653856798556166) (lf 5637619764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132676) (lf 124809334865934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114734831) (lf 855785093800067086) (lf 17114734831) (lf 17114734831)) (node (lf 3391851) (lf 990910677089189936) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 8191291218610912624696) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 8322187316) (lf 3825541157) (lf 3825541157)) (node (lf 16040845455) (lf 1022405086409916438) (lf 16040845455) (lf 16040845455)) (node (lf 141303419314385) (lf 6789077440436839301140) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11476787339) (lf 1080963973643681797) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 9372026953419035902006) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 118211661586583) (lf 1022413883576811558) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798329) (lf 1153018271696814102) (lf 16577798329) (lf 16577798329))) (node (node (lf 83572884127876) (lf 1035945570965700694) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 1026932871938179148) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332689952801) (lf 140752723837016) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293453) (lf 1153035864151556122) (lf 3293453) (lf 3293453))) (node (node (lf 6375612443) (lf 819750796135940142) (lf 6375612443) (lf 6375612443)) (node (lf 14027399367) (lf 1144039658134208608) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 140752253452300) (lf 893003) (lf 893003)) (node (lf 3375437) (lf 1153049058693939232) (lf 3375437) (lf 3375437)))) (node (node (node (lf 106501) (lf 95666437521454) (lf 8560181070686570725444) (lf 106501)) (node (lf 3154468899) (lf 1144039658134208564) (lf 3154468899) (lf 3154468899)) (node (lf 101553901350691461164236816) (lf 1022405086678351898) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 990882087907393556) (lf 811059) (lf 811059))) (node (node (lf 3154239499) (lf 8321974277) (lf 3154239499) (lf 3154239499)) (node (lf 3959857203) (lf 131948912214074) (lf 3959857203) (lf 3959857203)) (node (lf 12691760790363645214744) (lf 1022439173015715888) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153055660596461752) (lf 7969876227838769135638) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 3825410071) (lf 1080983766396960858) (lf 3825410071) (lf 3825410071)) (node (lf 1597507) (lf 1080983764853276756) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 5903624713299868942348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490079) (lf 7305658338692754096160) (lf 3490079) (lf 3490079))) (node (node (lf 6509830169) (lf 8043699246124900122670) (lf 6509830169) (lf 6509830169)) (node (lf 13758980235) (lf 1022399588180606988) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 8191029986742780477454) (lf 1958059) (lf 1958059)) (node (lf 3227993) (lf 1153018272770555942) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1630343) (lf 1035923580733145134) (lf 140752253927494) (lf 1630343)) (node (lf 11879620749) (lf 8043699250522946633782) (lf 11879620749) (lf 11879620749)) (node (lf 14698602707) (lf 1022407286104293408) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 140752253517844) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 1035940073407561804) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 125351037239354) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 124809066823768) (lf 121510733439179) (lf 121510733439179)) (node (lf 1720444884832141422) (lf 1153049058022850582) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14563942553) (lf 9060712544) (lf 14563942553) (lf 14563942553)) (node (lf 125907840311491) (lf 981902372954128470) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427989127239) (lf 6493974566855176880140) (lf 65427989127239) (lf 65427989127239)) (node (lf 3309873) (lf 8560118000500578123808) (lf 3309873) (lf 3309873))) (node (node (lf 10773348921001831055364) (lf 1026916379263762478) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082885) (lf 1044959917515800588) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974509) (lf 7231844330904412749838) (lf 1974509) (lf 1974509)) (node (lf 3391845) (lf 972881984928546864) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253521) (lf 125353251864628) (lf 1044957174105440350) (lf 1253521)) (node (lf 11142328842320922066958) (lf 8412697182392592056374) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 48934106488855) (lf 1130525562998865952) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 7231844335302459260950) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 9060483156) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1035940071327039564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 1044959921408114758) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227907) (lf 8191147086930162090010) (lf 3227907) (lf 3227907))) (node (node (lf 1269901) (lf 1144040758250029158) (lf 1269901) (lf 1269901)) (node (lf 15503777987) (lf 1026940568519573594) (lf 15503777987) (lf 15503777987)) (node (lf 13282128667113555558440) (lf 990893082486964236) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375425) (lf 1153029267484344352) (lf 3375425) (lf 3375425))) (node (node (lf 127005875314855) (lf 125351036928052) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854107422429315212) (lf 1022405086275698708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958119) (lf 120959030902798) (lf 1958119) (lf 1958119)) (node (lf 3375473) (lf 1044956071641022512) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 999920075904106552) (lf 1138823)) (node (lf 7046897705) (lf 117656066375732) (lf 7046897705) (lf 7046897705)) (node (lf 1071978771065159822) (lf 124807321665558) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9445818464107210014928) (lf 1153006176934510612) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7453250302387237781643) (lf 100064484622390) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703081) (lf 981896874993221690) (lf 7583703081) (lf 7583703081)) (node (lf 8191327264458147414166) (lf 1022431475763118118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443580633) (lf 990893083158052886) (lf 16443580633) (lf 16443580633))) (node (node (lf 5838921751) (lf 117656066375685) (lf 5838921751) (lf 5838921751)) (node (lf 139650796011694) (lf 1144026463994642508) (lf 139650796011694) (lf 139650796011694)) (node (lf 1585320401457250336) (lf 127558584336488) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293455) (lf 140752253567002) (lf 3293455) (lf 3293455))) (node (node (lf 1812127759) (lf 918829986595946542) (lf 1812127759) (lf 1812127759)) (node (lf 14564270277) (lf 131949717749856) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 8191020979543525720078) (lf 909355) (lf 909355)) (node (lf 3244369) (lf 8560081973902582349860) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1155205) (lf 918829990421299246) (lf 8560226106682844512324) (lf 1155205)) (node (lf 3959775243) (lf 139646433460276) (lf 3959775243) (lf 3959775243)) (node (lf 16174948553) (lf 1022418280818081818) (lf 16174948553) (lf 16174948553)) (node (lf 2056437) (lf 1153018271562596372) (lf 2056437) (lf 2056437))) (node (node (lf 11745222795) (lf 139646432919557) (lf 11745222795) (lf 11745222795)) (node (lf 100067571941522) (lf 117654187327546) (lf 100067571941522) (lf 100067571941522)) (node (lf 14564384921) (lf 124807321944120) (lf 14564384921) (lf 14564384921)) (node (lf 1007707) (lf 8191246163922941165590) (lf 1007707) (lf 1007707))) (node (node (lf 5972893717) (lf 119855828140122) (lf 5972893717) (lf 5972893717)) (node (lf 13356277955) (lf 126450683084884) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 7674512144379207122956) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 855780696961450016) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 95663954755630) (lf 2617548835) (lf 2617548835)) (node (lf 14698504387) (lf 1022408384273760268) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 6493947546356924235790) (lf 2056363) (lf 2056363)) (node (lf 3440987) (lf 882809991709884454) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598041) (lf 95665833492487) (lf 8191327260602071187536) (lf 598041)) (node (lf 15906250893) (lf 918834387863830582) (lf 15906250893) (lf 15906250893)) (node (lf 14698569875) (lf 124807321747488) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 6493947550754970746902) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940559) (lf 1080976069815566412) (lf 14026940559) (lf 14026940559)) (node (lf 135802505339063) (lf 139646433230906) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066907) (lf 17181925566) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358953151) (lf 855771900465643546) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3959644171) (lf 1035953267681312868) (lf 3959644171) (lf 3959644171)) (node (lf 1026932878448541828) (lf 981902374833176662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563297027211302) (lf 7674566187574735667212) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424567) (lf 936853186835775520) (lf 3424567) (lf 3424567))) (node (node (lf 15369281699) (lf 1144009971320225838) (lf 15369281699) (lf 15369281699)) (node (lf 121510062301381) (lf 1022405085873045518) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 990879888481452046) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 140750240481328) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646745) (lf 8926494772) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 9371927874227233570870) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151174) (lf 1022408385884373028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023639) (lf 990879889018322966) (lf 2023639) (lf 2023639))) (node (node (lf 12013707411) (lf 131950321729620) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 8043744298613848326220) (lf 3825655849) (lf 3825655849)) (node (lf 8523620447) (lf 1130522267685158992) (lf 8523620447) (lf 8523620447)) (node (lf 3514795) (lf 8191183115727181119514) (lf 3514795) (lf 3514795))) (node (node (lf 1319061) (lf 1144046255808168048) (lf 1319061) (lf 1319061)) (node (lf 1646665) (lf 1144034160576036954) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 7674728317161321299980) (lf 15638257893) (lf 15638257893)) (node (lf 3522881) (lf 990906277968871456) (lf 3522881) (lf 3522881))) (node (node (lf 127005875364007) (lf 112155823800372) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027415695) (lf 1022418280415428628) (lf 14027415695) (lf 14027415695)) (node (lf 1958063) (lf 8191237152325639897102) (lf 1958063) (lf 1958063)) (node (lf 3539313) (lf 936853188446388280) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 155655) (lf 3539315) (lf 140750240546872) (lf 155655)) (node (lf 8486322024707295297670) (lf 1080976068271767604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966988943) (lf 1130517865612050452) (lf 14966988943) (lf 14966988943)) (node (lf 13577312605488510795824) (lf 999920073085534222) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812045835) (lf 963870384741597238) (lf 1812045835) (lf 1812045835)) (node (lf 105015105904783) (lf 1144014369366736950) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441748119) (lf 1022425978070679588) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 8191102048734865047574) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 139646903238740) (lf 12013756563) (lf 12013756563)) (node (lf 12416639145) (lf 963882478765523020) (lf 12416639145) (lf 12416639145)) (node (lf 14967070935) (lf 1044959922079203408) (lf 14967070935) (lf 14967070935)) (node (lf 3227913) (lf 999903581216423962) (lf 3227913) (lf 3227913))) (node (node (lf 1220749) (lf 918829986595897390) (lf 1220749) (lf 1220749)) (node (lf 5436416069) (lf 9371981937213971415130) (lf 5436416069) (lf 5436416069)) (node (lf 15638241481) (lf 1153030365653811212) (lf 15638241481) (lf 15638241481)) (node (lf 3260741) (lf 8191327234213792120864) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3473791) (lf 972891881472720976) (lf 1335435)) (node (lf 12416524453) (lf 1080983764853276724) (lf 12416524453) (lf 12416524453)) (node (lf 62127843418185) (lf 972859989528608790) (lf 62127843418185) (lf 62127843418185)) (node (lf 958563) (lf 7674566191972782178324) (lf 958563) (lf 958563))) (node (node (lf 1207006482650996740) (lf 9060384826) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 16174686383) (lf 112158508154938) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 140754334040102) (lf 1777753) (lf 1777753)) (node (lf 17248755897) (lf 972881983183716374) (lf 17248755897) (lf 17248755897))) (node (node (lf 819738705199775878) (lf 119855693693018) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825606689) (lf 1144026463994871884) (lf 3825606689) (lf 3825606689)) (node (lf 811043) (lf 140754334498910) (lf 811043) (lf 811043)) (node (lf 3293461) (lf 6789140497428692369440) (lf 3293461) (lf 3293461))) (node (node (lf 1288081172622163990) (lf 1026916379263451182) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 1663051) (lf 1080990362728530022) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 6493929531958414721038) (lf 1941731) (lf 1941731)) (node (lf 3490133) (lf 1153029267752779812) (lf 3490133) (lf 3490133)))) (node (node (node (lf 122887) (lf 963865983540641799) (lf 1044956072983199812) (lf 122887)) (node (lf 11745452171) (lf 100062001053750) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 1130517866014703642) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 7969876226739257507860) (lf 2023651) (lf 2023651))) (node (node (lf 3288473615) (lf 963882476215304197) (lf 3288473615) (lf 3288473615)) (node (lf 11363716796102272647188) (lf 1144031961552699450) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844703002650) (lf 1022435875017654328) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1711436586065756268) (lf 1153035863883120662) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805780631) (lf 125351037239301) (lf 10805780631) (lf 10805780631)) (node (lf 8338874188302428700867) (lf 125352647884884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 990874390789013516) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309863) (lf 1153018272367902752) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 8855401021365870575662) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 1022425976460066828) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 8191048001141289992206) (lf 8389533805) (lf 8389533805)) (node (lf 3375457) (lf 8191291208715307974694) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253511) (lf 8925954100) (lf 1153043564356943952) (lf 1253511)) (node (lf 1433647) (lf 100063880314934) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623812) (lf 1022431475360464928) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852433461) (lf 8191048005539336503318) (lf 7852433461) (lf 7852433461))) (node (node (lf 14027071633) (lf 1144026464464650316) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 1144040757645852730) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1022439174357893188) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099734106334) (lf 8560009910810986151962) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14698111115) (lf 1144039658604183652) (lf 14698111115) (lf 14698111115)) (node (lf 12027664485213765386246) (lf 1144031961552781398) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076843046387410583718) (lf 1153011673955860492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359035) (lf 140750240350240) (lf 3359035) (lf 3359035))) (node (node (lf 56628003266595) (lf 100062001020980) (lf 56628003266595) (lf 56628003266595)) (node (lf 130306155323533) (lf 1022424877082640398) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 855780695753490446) (lf 7449927727) (lf 7449927727)) (node (lf 3260777) (lf 990906279042613296) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 7969885253729721565240) (lf 548875)) (node (lf 3825541159) (lf 6443139124) (lf 3825541159) (lf 3825541159)) (node (lf 14966939791) (lf 1044959918052671508) (lf 14966939791) (lf 14966939791)) (node (lf 132507192074417) (lf 1153043559927758862) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9597722763) (lf 1026920779524898870) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 8855473083357955145782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 1044959919126413348) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001689) (lf 7969786155846221561878) (lf 17249001689) (lf 17249001689))) (node (node (lf 46732801155093) (lf 981902375571374166) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414197357163462698) (lf 8855419052257054507084) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 139652943790294) (lf 1022439175700070488) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195149) (lf 1153030366593335322) (lf 3195149) (lf 3195149))) (node (node (lf 990879889287708812) (lf 95663954493486) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 7047094345) (lf 1035953265466703968) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 1153040261258608652) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227975) (lf 140752253616160) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 9060712453) (lf 17181671614) (lf 1597603)) (node (lf 15637881001) (lf 8322285620) (lf 15637881001) (lf 15637881001)) (node (lf 12396644407632368042000) (lf 1044959918186889238) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974931) (lf 8560009907512451268628) (lf 974931) (lf 974931))) (node (node (lf 1679501) (lf 125353251864634) (lf 1679501) (lf 1679501)) (node (lf 1080961229026295952) (lf 6443139130) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287332425) (lf 1022431476434206768) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153056760913395896) (lf 140750240268310) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1253401) (lf 1080983764853276677) (lf 1253401) (lf 1253401)) (node (lf 21475229728) (lf 1144031961552699476) (lf 21475229728) (lf 21475229728)) (node (lf 1859747) (lf 5903597691702104670220) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 1153011675298037792) (lf 3326231) (lf 3326231))) (node (node (lf 270361) (lf 1144009971319914542) (lf 270361) (lf 270361)) (node (lf 1679563) (lf 124807724097604) (lf 1679563) (lf 1679563)) (node (lf 1958115) (lf 7305586271203111387150) (lf 1958115) (lf 1958115)) (node (lf 3473751) (lf 6789194543922755797030) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1171591) (lf 95666437881902) (lf 1153035867104346182) (lf 1171591)) (node (lf 1400997) (lf 1144014369366425654) (lf 1400997) (lf 1400997)) (node (lf 5839151171) (lf 1044959918455324698) (lf 5839151171) (lf 5839151171)) (node (lf 2056403) (lf 990910675210141716) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 112159112298572) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968695334) (lf 1080983764853276730) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610379350227) (lf 140754334187576) (lf 122610379350227) (lf 122610379350227)) (node (lf 208915598835820) (lf 140752253534230) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12416393365) (lf 131950321729632) (lf 12416393365) (lf 12416393365)) (node (lf 55531042086981) (lf 131949717749844) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 5903651734897633214476) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211569) (lf 7969822190140798730272) (lf 3211569) (lf 3211569))) (node (node (lf 55528894275619) (lf 8855419035764380090414) (lf 55528894275619) (lf 55528894275619)) (node (lf 12249124497688531386380) (lf 138003474382860) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501005) (lf 6493974567954688507918) (lf 8389501005) (lf 8389501005)) (node (lf 3490145) (lf 8560118009296671146032) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253509) (lf 119855693643828) (lf 140752254074968) (lf 1253509)) (node (lf 25841409253391) (lf 8855401025763917086774) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232775721031) (lf 124809335013408) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 6493974572352735019030) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 119855693643860) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 963882476215369804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832845004) (lf 140754334285892) (lf 14832845004) (lf 14832845004)) (node (lf 17249059056) (lf 7231916395095520575514) (lf 17249059056) (lf 17249059056))) (node (node (lf 14832378011) (lf 126452763689062) (lf 14832378011) (lf 14832378011)) (node (lf 14430052551) (lf 1080981566635507798) (lf 14430052551) (lf 14430052551)) (node (lf 62129454243913) (lf 990888684440387596) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506491) (lf 990899680899006496) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120682653817520134) (lf 117653516009524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8117504253868195217548) (lf 1044959917650018318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974511) (lf 8191183109130111352846) (lf 1974511) (lf 1974511)) (node (lf 3457387) (lf 8191327243009885143088) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1153035866164822072) (lf 1138821)) (node (lf 7046766629) (lf 139646433132596) (lf 7046766629) (lf 7046766629)) (node (lf 1071978771065159878) (lf 1130491477466808342) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 141303419314353) (lf 7969669061156398088212) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13624270987) (lf 1080963975053443126) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1144014369366966326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976533143) (lf 124807321796646) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248985321) (lf 7305739397988488773654) (lf 17248985321) (lf 17248985321))) (node (node (lf 1237015) (lf 1035945571099918422) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 1035940071327137868) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287299617) (lf 140754334449752) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326221) (lf 1153040262198132762) (lf 3326221) (lf 3326221))) (node (node (lf 2214780943) (lf 8412535048407959912494) (lf 2214780943) (lf 2214780943)) (node (lf 14564270279) (lf 1080990361923141728) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 1153049057351761932) (lf 892971) (lf 892971)) (node (lf 3457357) (lf 855775199671664676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 172037) (lf 819750798753185838) (lf 1153030369411907652) (lf 172037)) (node (lf 3959808043) (lf 1080990361923141684) (lf 3959808043) (lf 3959808043)) (node (lf 14027432137) (lf 1130491477735243802) (lf 14027432137) (lf 14027432137)) (node (lf 679987) (lf 1153011674492731412) (lf 679987) (lf 679987))) (node (node (lf 9961448974183116652550) (lf 8926494778) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959873587) (lf 8322187322) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438467608) (lf 1044959919931719728) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056315) (lf 8191237156723686408214) (lf 2056315) (lf 2056315))) (node (node (lf 5972893719) (lf 119855089664005) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 119855089664084) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 6051198665889813790732) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522847) (lf 8191102054232423186464) (lf 3522847) (lf 3522847))) (node (node (lf 6509830161) (lf 918829987938271278) (lf 6509830161) (lf 6509830161)) (node (lf 1663171) (lf 1022401787203895308) (lf 1663171) (lf 1663171)) (node (lf 1859787) (lf 8559964868217642598414) (lf 1859787) (lf 1859787)) (node (lf 3277145) (lf 855785095410679846) (lf 3277145) (lf 3277145)))) (node (node (node (lf 204817) (lf 1080959577006932014) (lf 1153043563685855302) (lf 204817)) (node (lf 15906250917) (lf 918834385984782390) (lf 15906250917) (lf 15906250917)) (node (lf 14430134467) (lf 1022408385615937568) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 1153049057888632852) (lf 1728691) (lf 1728691))) (node (node (lf 9731956877) (lf 1035940073541779532) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 126450683084858) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 124809469476958) (lf 121510733439131) (lf 121510733439131)) (node (lf 1720444884832141406) (lf 6125039693076896153626) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 14564139161) (lf 139646903238752) (lf 14564139161) (lf 14564139161)) (node (lf 918844288368394372) (lf 8412697199984778100822) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 6789122472035066576908) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 1153022670414479392) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414891845003001860) (lf 1035923578652721198) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301387) (lf 140752723214348) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676941) (lf 7305631307199385174030) (lf 15906676941) (lf 15906676941)) (node (lf 3424613) (lf 120959031181360) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384593) (lf 125351036878855) (lf 140752388325470) (lf 1384593)) (node (lf 105015240155307) (lf 8486484158687564480566) (lf 105015240155307) (lf 105015240155307)) (node (lf 65426915254295) (lf 1044959918857977888) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 7305631311597431685142) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 125353251864660) (lf 5570256915) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 1080976068271833164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338139) (lf 140752723689542) (lf 6510338139) (lf 6510338139)) (node (lf 3260675) (lf 1153018271965249562) (lf 3260675) (lf 3260675))) (node (node (lf 14832328845) (lf 131950321827952) (lf 14832328845) (lf 14832328845)) (node (lf 127008023044291) (lf 1035947767908532314) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282160193960348811304) (lf 1153022669072302092) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3408193) (lf 8560181050895361425440) (lf 3408193) (lf 3408193))) (node (node (lf 100617059360931) (lf 131948912001076) (lf 100617059360931) (lf 100617059360931)) (node (lf 8707854109071898083468) (lf 1022407285298987028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 999903580411117582) (lf 16040911023) (lf 16040911023)) (node (lf 3408241) (lf 140752253747248) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1044956072177893432) (lf 1204359)) (node (lf 11342766245) (lf 1144031961552699444) (lf 11342766245) (lf 11342766245)) (node (lf 1071978771065127054) (lf 1022424877619511318) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9445818464107210014896) (lf 6493974571253223391252) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1155085) (lf 1144014369836744758) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 112156629106746) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061571222) (lf 1022435873809694758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443580601) (lf 8191183113528157863958) (lf 16443580601) (lf 16443580601))) (node (node (lf 84023517546404981246148614) (lf 117656670666838) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17047216310) (lf 8486529206778466173004) (lf 17047216310) (lf 17047216310)) (node (lf 1585320401054597152) (lf 17181671523) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 8560289133987883630618) (lf 3178773) (lf 3178773))) (node (node (lf 6375563287) (lf 95663149236270) (lf 6375563287) (lf 6375563287)) (node (lf 15638012101) (lf 1144046255204073568) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 1153002877996924942) (lf 811051) (lf 811051)) (node (lf 3342673) (lf 1153018272636338212) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1220741) (lf 918829990555516974) (lf 990910678431367236) (lf 1220741)) (node (lf 1433771) (lf 918834384642457654) (lf 1433771) (lf 1433771)) (node (lf 16174948497) (lf 124807321698330) (lf 16174948497) (lf 16174948497)) (node (lf 2007267) (lf 7969822183543728963604) (lf 2007267) (lf 2007267))) (node (node (lf 783705509597364358) (lf 139646903238714) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 29140480991253) (lf 1026938369496236090) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311374549144) (lf 1022424879901212728) (lf 119311374549144) (lf 119311374549144)) (node (lf 1007675) (lf 1153030366324899862) (lf 1007675) (lf 1007675))) (node (node (lf 3825475609) (lf 1144034160575987717) (lf 3825475609) (lf 3825475609)) (node (lf 13624713411) (lf 131948912312404) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 990873291277369356) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260709) (lf 7674638256163890004000) (lf 3260709) (lf 3260709))) (node (node (lf 87650737709102135901454371) (lf 1080959575597416494) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14698504331) (lf 1022413881831981068) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 6789095451536813932558) (lf 1663147) (lf 1663147)) (node (lf 3473755) (lf 140750240399398) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598057) (lf 95666572329006) (lf 8560262142076933308496) (lf 598057)) (node (lf 1351821) (lf 981884780365381686) (lf 1351821) (lf 1351821)) (node (lf 981902380672499858) (lf 138001461280800) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566549) (lf 855768601662275606) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805715085) (lf 112158508154885) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 125352647884858) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 1022425980218163268) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358887647) (lf 7305631313796454940698) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6107389979) (lf 1080989263820882020) (lf 6107389979) (lf 6107389979)) (node (lf 1026932878649892996) (lf 9371927891819419615318) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608413863) (lf 7969714092754625363980) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473719) (lf 972881983854805024) (lf 3473719) (lf 3473719))) (node (node (lf 15369314469) (lf 1080959576402952238) (lf 15369314469) (lf 15369314469)) (node (lf 130306155323589) (lf 1022407284896333838) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211047) (lf 8191075022739054264334) (lf 7584211047) (lf 7584211047)) (node (lf 3424615) (lf 990899681972748336) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646761) (lf 139646903238708) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 1026920777310273590) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151126) (lf 1022413883442593828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023607) (lf 8191075027137100775446) (lf 2023607) (lf 2023607))) (node (node (lf 14161191059) (lf 131950455947348) (lf 14161191059) (lf 14161191059)) (node (lf 3825655833) (lf 963882476886474828) (lf 3825655833) (lf 3825655833)) (node (lf 69825364451415) (lf 124809335406672) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 1153022670011826202) (lf 3547567) (lf 3547567))) (node (node (lf 14832378005) (lf 139646903238780) (lf 14832378005) (lf 14832378005)) (node (lf 4899528773) (lf 8855464095949909688410) (lf 4899528773) (lf 4899528773)) (node (lf 16175145191) (lf 990899679556829196) (lf 16175145191) (lf 16175145191)) (node (lf 3547567) (lf 8191291205416773091360) (lf 3547567) (lf 3547567))) (node (node (lf 6715398561535624495238) (lf 963882476215304244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14966988999) (lf 124807321649172) (lf 14966988999) (lf 14966988999)) (node (lf 1974385) (lf 1153030365788028942) (lf 1974385) (lf 1974385)) (node (lf 3359091) (lf 972881985465417784) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p29892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x345c58f8d230316304c2318cef00860f741af4b1f8d821adc5588b49168a42d489e47098e12044c3f98724886b12e403091070f6d0cce199818d1a450cce5d1873d0c32234c3548d171a160e3414c857f0b160be459086b70b7617fc5ec8035019e2c7c1af83c107e6468c32f835b0d920cf44098cf9102a01343bb83330282145c030843516472c8c38351a38782468c0c28c7aa3470e340a08517097210d48cfc7b5164720243ce4b1f97b2342c36085bb07e233bc1e48b1f1646421c89e48d39a1616ec021803d07e233bc5ec83c911a51cf632285b10c7a17fc30f861d0d5608ac07483a102ae34ac12c825317b2324c01a8217233e15e43f1880f0e7a07540de830b194e0b6466e519f870a0e2c67c8cef00aa010c040519d92ce25a40404ba38c9a16c431e85850c3e094c2a54b218d861b0435b86450b7618f45d28b8115be140c0af919f02ea05e48d186ad0d5e16342c5857f17461794336919d0db60fcc4118b21102a0eac3dd8769099a18dc18851a392ca258c66e86c10b7a16c4190831f060e0c2416c82a70c46187c148858b23430374040519f95be1b0c5c0815f18a5467633685e512ca258c21c843f17262c8404084f5075612f436d8b6b104644bc8bd5087a10e0caa8cdc1570101466615385f10525432e846865f2195465e1899191099944561dc9114a2e345c427485c108ba116c1219195848200c28c9c6bd056e057c85284c723231dc43bf87c2a31f1afc84150b98a3a1ee685c87b8a31b03940dc518b90161eb28c4c77f0ee11d7e3af91878ff61f828c2c4a920e1460e1bc8560903f207c3b386d58d761b54318830ea3031f2428d517fa17620428bec60505320a3a88cc6bf2231432635f815f21120c442d090c8a2f7113427984c4a2f31afc0af84f7099145de40a87c8a2eb1f248a651738cda179436951718b6e194c274516f8e0244b28b6c56d0c0945ae21c841aa2d30e7c0405167a20e01823b2c7c50ec94596226847ea2c7174c30e51618bc21b4a8afc7ef0b4545762f686e6a2b717548acc3b92281455e2f8828ea2ab1a0c37351538d7219bc36b46fb8df6204a891c6bd0756173c89151518eea0cba8a7c8210f7144b635e84c9098e166c89646d98d761b628a6c1b30a3943361bc907e8f9f204c40a87768e031ae440f88230e021bec40887bb21991bf637e87cea29704040965149895211fa8a3c5cf0d89128e3dc87010fea181a24ec4a30c9212728a2c5e922871aec33886d4a28317bc2e0513f87760edc01846c58d761b1488d913d8d7619b42f286d48abb148c2ae513b8a5617d41bc86870ad144e62e786cf8cbe1b3a89bc3190dd144d6112821f0a9544ce295852f04011fae38087eb0b4544c62d1881110421faa3e0c6fd0f8144be40a87baa16f1b4c85b87ba8fbf1f7c412512d8c5e1b4a895c52d0a5e00c23cbc7fb0f2d44a6211841ca24f204c40a87f6a24b42143fa512390461bec3dd881f0e0220443628629098944862f0911f8d761b5288ec0af04c9446e886881e8fbf202c3ef47ed8fda168a3d7c7e10ff61eba88cc2b7061d0c5e11b82b7062d445e0a58126a22b115427146d38d761b4a889cf3d22233a340c88eeca21f1ee4886c8211021442e3fd874ca21303e408a51078fe61c22882c2bb0cb2041417851038082087c0e081e0a2030b6c18540ff88aa139207ec0ff01fa196287fc1270d1604a283fc68920fd43f632586570935122e241848b0cb143ee01f814f010143e6029823f0482080287acf5b070a3d927c0d0f51ee60e1c7c050f78bae174c2c74f699ed23ddc1bf8f729ed30e141c58f68a1eb0e3c1c58f6aa1e70ebc2e050f180a6088c04050ef863617ec18f50ed847e176c1d985c0a1d7185422150e980aa0e6404050e79f2a18047c150e59f221b8c7ca50e39e5a1b8c79750e19c621b8c71650df9e8a1b8c7a350dd8a561b043408658a1b7203c39e50d7843e435a86cc1530371435e02981c1040543560298221040900060078005000201841b387030f1720343c550d38e02434640886cca19f1ae43b3876f0e021bf440887c1219b131c26486292197165436650c98c6e132a863c3a30101431686286cd10221c043b387ff061e167c31c50c58b26165c31c830f2187200c405876aa18301d425f50bf888e12a423e50bd8bfa108285dc8210ecd42e641087c6a16f1bec4115081a10213aa85ac81f10461c0437d88110ed21b24315909ea1670bec19650b18f7211241a787010f42119a857c4a90a3142b62948548a1571a2c32c50a98d860ecc274508f8d86423a3bec82b065e1bfe37f877ca14f0e7435550a582be0c5a851d0850f8d428608e81a6a13f1b2c2cb830e97531b0c22a85070772138a5d3c6c308aa141c1dc84ea946f2ea457184fd0d762e9c51b88110e021d9c40f86d70db218c42ce830e946f1aec3648661146d427635d909ca12f1aec84b87011022424c3b486fb1046427636b86d90c4a16443635093862218ac849509b9046426640a8768a12f1aec3b3881f062218c436b5095856a0c3a849c3130b2e1b1a848c6bb0f721eec38086fb1022208c36285910da5423e1dc845509d51fb640a87eca11b1af422484c4a1170cf41c9866906b5422635e815f0625421e3ba90859042207a841c6710dad420622d845d006141fe29585f703fa15a283ec6850dd5) (ReplayFast.packedGroup 6 0x216c290887d0cca00f402088b70d7e08dc15a830f0ece20843e9853b0b9a238430782650b7e06141fa460f80862c8c01e8619030a0fda29bc1e905f63eda194c85b164615fc4b785e70ad6010c2de89630a4221f4194889d0cea07a42ad875f23990ca602185bd12c621f4332885b16461e6c2b58521007a010445b86bf046e0ad4187876710421f4c19482650b7e06141fa88e10b9a389429c43298552216c45b86bf046e21f415a830f0eda1fec3f7874d0ece20843ba80430b7a258c0e88665164615fc4b785e700e2018c00d82010f3606b42b585210532183c30c90b504e60ca417c83031062470c29b91c89063216c45b86bf046e21f415a830f0ece20843e980430b7a258c3328b230ad61484418803f007a00cc34e8c630a72391c69d8e450b9a0e3406191bc8f371e6c68bc03d00820a9c11f82648f371e6c6318d16a39b0acc17d82cea39716d431151c98b460e9c8e3c24b0b814716885876c9c4b0d3c480479b8f36318e02185bd12c624041a788e117b3010c01e8803887247023cdc2a900e2018c591857f003608044b780430b7a258c8e28bd90f3617bc311479b90b60a64401879b0cca21f2401c043238e22723cdc56b0a4200fc021867f10fa470c8e48e2518c63d643cd90b5057e0b4c4bf87790cb219b440584451005470e33f86af0a4200f402191cb056222dc35f8237061e470c3b351cb80de0064031865905e6121c09450c3a18618e25ecc0430b7a258c43e866517b14716591869f10fa47148e4c1b312a52f66591856b008616f44b18521007a010430c8bd8a38f07a47e151c5807e010c71282c11e95470e41087d30a72173447091c1875e0fc23a5c8210e952f661328233116e1afc15a830f0ece20843e985390b9a2f628dfc20b194546de8db8060964746ac59151bd80c246dc05351ab80de01b40dc50b585820ca268bc04100863e9a677c3fd0b812f6621c88e0969317b43744b239202010c2de89630bde187421c88e112a60d3c02181b31ee92c8601e80410c3e16d413249478be20a9c30f48d58bd6158a3cdc2f9063222dc42d887d0d7e08dc15a8329061e1ade85d87748b7b14a433485850a910cce0d98f92855316f44a382a9008200f41998b21007a010c2dd83f10f362382199c2a9007a010c4a3857f0ad60ccc36086b70b76172c32e8b2307e22d243cd86c511a92d2632e85cb0a42239c483834f0d9a1ed429c4b23855200f402089470b7a2c8630c8264906f1fec3ec479b9a1633bc1e48bd88e1f1b04383c27f064118f62f28558897320243838060886710cc220cb2300c10aa631e86451642251c2c685b10882188c1998b49106e15fc2ff8d0b18f612e435482a9010212f40a5815118261e6c67c8381006e30cc0248ccf027e342c06985b10c460a9c38781bb04a6324c10a82c10e7b018439e81d2974714ec36387b58fae202c40b479b86f600bc153870f8d821944322820105e646f2154c2a90d820c8466e44b99a1618f4322883718f6034c3578d17071a050428b84330f3a1e6c404880f0f6a1c3c25c84b708d62e8c1bd833d19de00ec1a784631826348c87d818901b62f645f9808501452e8e2dd85b119f211d461981490102036c20d484984f6080241bd0b5106e1aba394c80d0e5120de0a98ba290032054400863888830ccc4a38b210882191431e88370d5e18642bf858d0a6232ec68b8849010243ec097815302920c246098c7b186600dc07780d1009246fc8d58203220600bc649835b042633bc1c484630e131c2403051bf8d8246f618e8cdc9093345c65d864f0c8a16f42d88051009e014c02a8c3317e6329c1488cf9094209ac23a8848a37746ec08990d58f661c8640787208883110486a51bb871212e28dcc061014246de8838704a1ab1b0c86a48378c321aa441b80e7236b333c8da8cba8e3b1d543e2871c906f1aa430c858d199e32ec41b808102aa46d61938c7a906f16c402785bd00a60a4402886450ca20bcc6678cbb18662fcc65382cb04d620da8d9c2b5056e27a28d8c2d1104a1d76405875ca35f202c401c8030c7146b640487b48e33203438c51ab8d8216f42d8831f051d46a633685e5083a106c27883610db61f7c2ac51a7a30e1db23d7c67308fa1ebc2ac51a58d821b0c2874b498b7616c45a45107901e1c3a85ac155174703940404b49809e015420d494786662c8432686450b6218f430f861d0d5a251c11580e9174642d404090f100aa158c5a48970a16b01040218d2b192614d46774ba38532191432e85cb0c7a1ab417c86b706561f3c3634b499a56329c2ab8cf8964319142d8863d0b1618741d086aa928f191431e86ab11a7055c3564333969218f432283330d5a162c5d185ff199e42d48838d0b11a6034c8d2894716414696685863d0c8a1ab42c586af0a2a348c69384bf02f212348d1cc53032230ca883c619064e32ea85ac63d0c8a0ccc356858b0d5e2e8c36185ff00de05446098037216a10e486ac4ef1a4542d668580d31643348c68586c30b7613bc0bc83c1031a314c5ec83f1010e0d6c051833d0e1e33e440783810f3610c258fc06103aa1cf686d870486671cf42bf858b17460ccc58f8cbb0c32234c15382ad04a6324c1058ca721e20c2486a4b1f841a084c653910319250cce39e86a90afe162c5d18b2106662c7a5a4cc7b030a348a58fc5b10c46)) (q (ReplayFast.packedGroup 6 0x1312263c6bd098d132e35e84ca8a77148429d453d8a4214f23f2c5d50fc9445e028911680c71b040314b498d822d224b3c43912cd204e2e98812a22b1b0c88a510d847e4662884c6c122b943fe3609154a16b014487f508b8a5244d283ec03f2211412e028914a81ff1b0c07f41ff80a607fa100c0530401080e0298202840f014c103437b80aa0dea374c6c10dd11b9e36086e68dd71b043754fbf8d8241f2273c6c309cd139636184e489d71b0c27544e38d86138a274c6c309d1072e29781ca868f14b41a345698a5615a2094c051025104b6028812c8257014409540bf809e02fa08ac03f0229049e02881268a9714a42a5454d8a5215322b3c52b0acd159629585648ac714ac2b145618a5615820f0c04103c10d66021835886af010c1ab435d80860d721adc04306b50d7e021835e8a9f14a42a74e378d7238da433c04110cd16f62e885bc9a2f175468b48d580a644ca3f0c04321151eb62ec858e840b2a3c5378673152604ac46a85f9152a141489e882510161eb43f0856b0d66129c825812b151e29bc2fc87e10aae3efc03b82049f7f04ac53785f91f7e0c8c757819703723d9a7dfca950a0a0c8c81884151bf51f863f090b4840b08147df48d5951e2a4c84a90d3216a04ac53787e193322a542918673227a209c3fd87e11f4e07942f38559221a078c44b91771512162404091830646235406c91a783663d9a8c1c0c1113222541918eaf205204647e151778b961974362510d864640ca869c6c10cf20c6c37450d18a0a1b6a7dfc3231f7d1bc63788014a16b0c8c7ee50958ad6408a825c47d088e2992811c4bf0d653f0e1c084329dd702fc04a80970b8137967758f39032637921a1c37b0a5a0d0c32c4fb78cb2042c7db4fbd88ae11640184fb78b723eda3f7c13d00761fba7dbc5b7013a44aa7d3c5e50ab53e5e31f86470d551b3629581fd0d992c8633485290a961ab41138b209c9319a42c286aa9c8b13f42818b7a9c6f1af435d8b8c9c4b19f42f7852b0afe460a70ec05509391b6e2f3866d0db5367e29785b903c209923f2c2ad0fc9359e336866f16d923566fd826b1f7d22be18488ae87870f0c82545498cd2429c2a446b582462352359c6b30c761ad25d1c14b02921aba591c4bd09412c8635586ad02ae0c2a4b3c5ef12930ebc20e48d5897a1272457c3070101219e034802103c1207e7718e7d033a3772409c5ef0872188a3f2c5ef087e188a3ecc5ef0b1610f430e47698a46179c33a87688ee345dc409476983d2156a363c6b9103d183e32e85cb0d72434229bc65d0b960ca635c86c6863b14ac36640638cf22d2200dcd170652010c2de801b00c614ac037806d10ea172c32e81b90c1d018e00d806f00da018c0dc884f036631e2031c01b0b72010401e832904ca0a6433086b9008616f401f8c1119220b041958777102a204c3b486c70e9a172c457401b8652010c2de82a90a6e006c35c8875106a219c2e5865d1b3d006e031807100361f640ff86cd008616f43b8806300e2006c0ff80410086227c430896712e60c7445f85210bce19d40f48fbd1f2e08dc29a9119234e156a3ecc0430b7a21d443f85cb0cba1f648d5860e8fb317b433f915d0afe15841ff861c8c1f005c0368063017e20d435c801b00e2080443881b30d8e378c40988150eee3ce4135832e8a6f0ca402185bd00c6006c038860f03fe1b3429b86d100de01c4185831d0cc21f6417d90068fb3223c44885cb0d8914de03180710036183c0ff86cd00de0c2c1548771113e0c74430853712e51dc633c831b16911d9e11b91188d931ae4364474d846e4252366c57f0cf62352307d1ab0cfe0ca435c80430b7a0aa430788530ece259c45785e9008616f411b82b5061e1db43b887fb0efe1d34415913d12b615fc46a86cd03c60a6413847678d7200fc020915d169213c44578237056a0c3c3b388210eea25240d990e1065a0b0479746cd8afe17ac30f460f8652183c36685cb0a42198435c803f007a00cc02080430bfe1b147978fa71c6e359c36381390196206440987fb102a1f643bb853b0ad60e2c590829906560c042bb87e50fd220243e287110e16028400280608d9b0aa4194860f0cfe39148ae85cb0a42198435c86cd0ad62e8a366c5ed1642187412583fb0b81183e19482a90c1e19fc5a485cb0cc21ae43668b230afe25cc42a88b11b3f17a411b881f8d8e443440f4b23808640cc29a90228d9b19fc5a485cb0cc21b14722460f8652172c33086b9164615fc30788551c4a22c2307c0630652172c33f86610d7201b401f801705521b14722915d09e202fc72486cd1022204c41088150ece1ddc3078d9f1c3a064c870460f8d720b0415f860f1caf06cc1964e498032005c723c50b02d1183e455860f109d39162e58c638cc21ae445f8e2510c12c8e1948c630a6a2c8414c85cb007e198435c8b231cad389611b82b5061e434c3b34c6396420a642e5803f0086198435c8e4916471b1c1608831903a1bfc19547ef88c646ea1e3c4850cb10f0e7e18557206d0ca668b8329164615fc4b780430b7a258c43e885b0bce16dc2dc856b007a010402182650c320fc447088b70b9a199429086bf046e0ad418787670eda20843fd87d30fde14e42d183c707862f22194cd1706511e6e15e86588ebf1afc307c237061d0ca63cd8329008616f44b18b230ad6) (ReplayFast.packedGroup 6 0x1ec438651d983223aba8a5c569038e414e11281fe951f206c1944205a0a62a0c4cc8205151e08d454a917310461bec549907709da452a829ca79150626641028a8f046a2a548299172a3af0d443b98060840b2a4c1028a64a2ab3e247bc84751d0508165478a83040a29bc27884a922aa2a548b9882923ab1bf484045878952197c223847d06521bec3d5420589e20814547867d14ca197c2c383291022421428691731529161e2e185cb1512161c2a451d38d760ad4369880110450cce1a78332a39f024c05f51c98292049a829d053152508165418999239208145478235239d4746117858ea39313c41028a8f150647248e7ca9522e620ac37f82f91cad47268e4850b14f14726541850d14de2a4c27881b314ca470e2549181901246028dec22b061546ee382874703d546ae8c587bc9dd73f0c26447ad856a0c4211cc5cd04710cce7758fa6840b081454187ad14de46ac4cc8a65095241c40aa8332a3571eb45378a8323562a5428783b9152626645478a6522e620a437e88230df620943cf84a9088e42bc32f84230d8a119c88085c30692296c27683eca3571eb45378a8322aa2a4a404d12f0df620228d4c029017d469e1a784a9088e198c23347ad8f5a08128ccc11f232f1ca437b47ad8cfa01ec25e86b30f5a1aba8c1c23f0b8145ee2fd90d38cf21b9a102c2051506266454790d322f51f9e1d587e6a2f729bc5418a65097e46128a5ca5b2202197c532505390461bec897899920a5434e4cc823521a508168a58205152629bc2fe8a8313322a3c8aa8a950a1e45cc36183b910461bec8ae8a5b2202197454491718a5208fc8afc5d90b8145765378a8314ca12fc25484ed20dd45564cc850b14f2292c226815f098e433c8878804a2972a0c4cc8a8f0a1a434e54a9173104620a437d86fd0cfa29948698a92a26f14e489ac46722671e9c3ed51018b9e0ca2869c9990cbe0ca42e58a890cd21abc2539080840b0814541899989e213f427d8a95133229ba868c5cf212a3f0e8878328933317e487f4205840a08d47e1420595260814541842313322a3c8688a6f21a62a5436d88290dfa42bc53250d3840a101486950d18a1a141c5328a9514f2432e32f866d21221b142ca908ca12b11343d7c3ab0989081610287af21071a0c286909ea10306cc28d5023845a163a775c4670f3e1ef244dc45509d619642528107222d1ebe54a87af09fa2a0a44cc101024d225624e849b08b2049a3d7c20515262a3c4cc8a950db619f441486fd0f5e19a435784a71506146c0d690ca8f5f2a54547917715111eb6334858e8b47198c11cc34f0a7108165498a6f040a13c42828a95046b19e484f4205840a08d4811822d0f5908d635c8205151e29bc33989990bce148c44d88951132225c7758679213e17e4811850b0ad608b42c78a7915060204334844d0182036c35784a70f5e0d841b1836508360e9c1d787e714b61efc3de87c10b9e461c8c585a30ab6459411c823503ca420a775d09513322a5454786db104e461c1028a6f0ce6179c291889b112e156c2ac81e703ca0d8c1b28fc321024344040822d1a5634a44068eeaa1a32a5429180db1dd73bac1dc850ea10329bc0958999112a226420a90d11daa41a470881190236032405a9080a1a3225c44d822d0102039454190cb8646469a829c80914c902ce0599080883316cc20c4205913608127e4cfc90aae414a852c33d06f5427e2fc86e6a1271f0426250838232046c840c6f10ded3f0e19190309f4f0eac8464eeb8d7646a26cfc04d1f852c8e01a91bc90931b0c8b848218d7e465a40ac6b92189203e35c909e901b013c775480b8a52367a3d7c5230f5d202635c90ca900f1b0c84048058d72424a2a4c5290a911ffe35f90a48ff71aec86847f98a463e9a36dc6bb0db51fce36091368e9b1afc3a6463d8a4618f23f8c05310911fa633e8b228fcf1af48bd47d7829244023eac6bb21050c4e35f83128a73148429c4111806e04422acc5230ab1076601c81d883ab00e40ea41d78072075a0e9c03903a50d4e01d835286a300ec1a840a5806a0292050c0350141028e01a80a2814f00d4053411f8092047a05bc047016d07b602581ec83df012c0f741eb809607aa0edc03903b507c602581f0822700dc0894369809a0da21b5c04d06d50d9e026836686db01341b646d78d761b5a2adc5230ab51f4640a87d48e172084385433b90420cea3d4c8210f511cc64108730802b1fcc00a47878fe61e1a39fc7f30e7d1c4e3f987128f1f1fcc3f347538fe61d4a37ac8090de91e1640487848e472024391477f90121e3a39bc77f0e6d1ec63e887b08f4f1f443d347998fa21e6239ac7d10e691f163fd915e837f1fec0df47a38ff61fe23acc80b0eb11e7e40587a28f13202c3eb47738ee61e223c9c7730f3d1e0e3b987928f031f143f447558f8a1d523a3c7c50e8d1d063e287408de7203c3794743901e1e0a378c80d0de11ce640687428c73201c31c470d900a18e2385c7ff0c71168e3f885a286771e0419d41bf8e7206fa030c70d00c11c1638580608e071c1403046f78e06018200ac6f700291be637c80148deb1bd400a46f38de600523ddc50302be0c4431b86bb06261684318859d0da6208c40a87bb09990c3e35f830e86231afc18843158d7e0c52365c6b90d95132635e84c8899b1af426644c58d7a))) (q (q (ReplayFast.packedGroup 6 0x3d6e0eb92931ebd3cce2a2835a98bf100c6e9454187ba0d5a24ac0f10225075e1c18f5b00aa0e247ac838d1eba0e447b281c900b6100c6e981d707820f8421d8d5922d20214112822d1e663cf41359297253a028a0ebc3831eb60e247ac837d253507260eb8f5f07063d6c1c88f6503920e247ac838d1eba0df403a833d254a0f747b041c9892a075c7af83891eb20e0c7ad833d071a3d741c88f6500ce01bc1be8c5d18be42941fc83ff08020d5c1ad83e107be0f742a085c10cfa196424f81c9020605140188099031d125624a8e7303ae3d7c1c18f5b071a4a647ae44958c92195c0eb8f5f07123d641c18f5b07223d940a48495020a42942af82ef02594a96221857b06b14a7e390811283af017c1be814b02ae05447398f491c4612f494f8f5d07020e1c1c78f5b1eb23d9485283750abe154479982cb06b614c42a28f29058206f40eb81ef0e721cea951c7410e4d4a7e0a58e7325264a7a950c33d214a15f41ad529fa1ea4a661ff9298a53b441c38d529b867a0d5a94cc4031ec6068c6e95297810a02da94ac1a31ce54a4e3518f66a523441c05146d5a10a42ec36a528f8caa191c179528d8c5a18d4945d11f2513426c187528785660bec16152858cfe0bba903c4f5240d4a0e07290d8a2d3010c8b44433871a145c0698432a503115424f527f8b22447a861d0c30e9949f63da8538a4f718c41875279806e00ec01c8e32a4ef08340f85275871a341a939c0db04fe1c3c406527189da143a937c2db025549b638287810af149ae2268447167149a67a18fed0a2e3f9a933cfbd093d4996336913d0fbe18f2931c23704e5498604780bea14b0e4c852525f837a074a92ec6611445496e05783f0a4b306cc92bc6d92147428c28e5255828e04aa929c5f503f615a2928c19d1ba5493e3ac82c4a4130acc9044d578582355a8a4c6fd0a351ea625487a922914936254851aa433173490c524b80ea0aba924c3ab07a149168b39244a48f047433b923aa48b1edc25a524382be3812920c5cf0d9548fe08081288f53146c3d487c6a47b18bc2cd84c4a4770bec15982d0a47320a440d909c900b057c4025237846e42228f4c4a723d148ae3e187c1231220a491552358bea1a1c1bc8560a467168418a523182be486a917c82321321ffa916c15f24571b6436b859d0c620c52914c5e90db1489e32f86c88fe71a142fd87f2a44b0ae41005223846e1ffa910c5970651487e11f8292a43b032c053521b8892131a90cc34f0a79485e89f85c0a42b0ca488d86d6a4270ebc23ec5f508f948462e78b18a41f023c018520d8cf615a2905c145024d1da63ef8768a413148c33a91aea40f1c0436b52058b421322901c15f062a16848bc52018cc21b228ffc1911d4d47f638588108f631ec423f51fb823a19dc8a4c4472291459608e867722c9445615b83109c0b433c1884a79829604aa537c5a10999299603a84428b0f3b240cb8e04840b09842e041a7828e049a07fc1a714f22a4c5328587150608140d98f8b113605b407f8a6e840b13ec88a8a6e834f29e45498a650b0e081454186ef0cf2069c27d8a6f02f2423a0d3c3b90cbe1b2440d86fd10221cc40d9889b0a3629bc2538455093e13ac08b8159034d47e62ec854ea3e7175c1ad51f18cbe44048878fa694f329945498a790892197c54184f70d9220448a784c702be292a8f7c3b322b947ae33784a9152b1b5c851851a8b0f2a4c2c38205152a1bba8eac3b309da13a254ac4f10a1229bc54181b314ca226e32f84a90b471b243b8851a8b0f2a4c2c38a7909e2226c2d14441888210c24ccc3af22b9161e278899914f229945498a951506161c33691ef146d2666549889b94f22a0c8f58a648b47475454a45878892168a102c205152511f61bc8416840b11f42c3820523e22a5454189990cb619a454485cb0652204484291f30bea190431d83790ac21a7424d447d9526161c541899923f208142fa8d2723e22a5433d889b08f947d632f866f095247d428d51f994f22a0c4cc858714ca08148f88a95152647be33d84490b4647bc3378a8914de15f41bc908a91370ee4295845506f2226c24d51f786820d5a8f8c6810be61b9a8eac66923e229922c3ca931506161c32d84f10cd2299454485cb0652204484291d5152a47bc53c850723e729bc8f6c66f0dad4756278850d23aa29ba8aec5db015e0fca848c7c110521b5a52dc667235d168e32f88092122131441191f28b0f08142fa8a6523da141c2858a9509e22a4c23ec67b14de19bc5328a830cbe47d423e85cf2202161c40c8361106e168c2b0447d9506299453784a90a3642bc069867b0aa2296c276906f22ba2a242e5858708fa0e0419b843106d21dfc3ce515d8cf615f42eb86ad0a92055c8ae51f58f921f1c37d90850652164436951f38b361b4a8f6c2050bea2a0c53c91ed0a1e1a1c1bc8561152a13c42be91f195122a4c8f7c663089220242e58823065220448a784c50b361b628f6ca9323d713c42868a6f0366470a2d1c56b0afa168c54451e98ad61aaa23ec663088e119c3d287a1106e1ea429c847d0ad60d842b051e18f82131a845c5610ace16942fb908b23c207fa8f3d11b0651479640890850db1478e06e8292a3c307042a551df856a47728eac65b0cd229945498a890952172c8ea51dd8652476e8bf8310a3ab0ca48ea881a8f63) (ReplayFast.packedGroup 6 0xa32139c5e304e54fa629185df0fd54f9e2be8f5aa7cb20ac36c53e39046426488a51f3a3e60fca1f7c3ef07e6175c98b52d38b8a4b4a9f0c4550a12138a9efc64305e14f76121809ca7b7052416d8126a7b30d5c9dc833f082d4f5e88393b48e9302fc1338748a7ab1e042ba4727a7220dea084c1090e4d4f4604293d0a7a701ec03b81b8a7a3030c05153cf8bae152a9e6c1bd03d54f2e01d838722cd4f261cb8080a78f459c3db84b6a78b1e0c03043e187360f841ab53c38782028a9e0c6990d1e4b2a94fc087019e46dc9c5441f823e107c1b544b5896a4a7c3d953bf873e0d6a9dec39906f54eee98c81e0a7730cf41c98356a76f0e7425f538b819e4e2a9dac08701454ece341850d27054ec61c08366a75f08bc04053ad82aa4eae06c81b8a753088c18553a78b5610829d2c5850ba2187a9d1d2cb02514e8617282eb0cb1018e3768062a73f03e409442dd85ba0b4c32c539d845243a2953c04d254d4e6e00c801f01014e660e182bca72f005c00e8080a72b0cfc1ac53938cfa19ec1bd50eb874643aa9c8c5f50ac5125609c8494a71312349c4538f8742052c24684be9e670e7c7994709806e1c229c6c037027a0e34384538b8792028a9c4c14b247d4e1e1fe84090b814e161d08442a70717e437553818bfa4982843c67105f6421c88f4283881a104c2e0427984f20a0c2e0537f81e20b0408845438a86440a9bec14b091a04a286ac74703dd12ce08990d509654dee24981050251445e0809116a18301e4860537984024dde01380bea18f03a48634541873615029bacbc90a2e2f2a9b9ccd50a2e334a9b8c09322554dbe624851718894db60278065052e0aba9b5c0c517d54da65fa813d18d54d661e480cf014d1efe3d187bea37f042c8954d07a6b233ac1c38d0698fb31f48df8c8ea6cf050409c8c08a6cb1c94089536381ae49829b0c0cb26bf021c050535d8596279263ec217042231f29adc03b007232129acc38f071633829abc1bd0e794d5606580d317914cee1f5835ca67300dc01d8c00996f036c13f82ae9947180499c4c95992a32dc1068ca2992b086c1088c949a1f0e5c99d4d039a0631ac639851118cd340e6878cfb0a26340a687c5170a2a343a9a9cc090a2e30129a8c0f10fdd4d3e67f860119654d36294852f26551d5e85d8756a697330c65f83c917814d2629a8c60984301340248c20a68f191c32984a107fe127a9a2c6470caa14ac297820304020c64178534398de33fc28b8d0ca68314a4297822903c144de2e6834f226d4cfe630846318d54cf6294852d06b51e063c08704a67714ac296848906f54ce61358754a66f3454684851718f14cd61ee839b06b14cce411909906214cc66378cc9064e32ca95ec0e325794cbe32386550a5614bc03d8157265b0804179532b844e0782994cc79199a0c9c65c43a98b9a0d2c1d483d0a64f08bc18553258a5214ac991c07d00f6163a990c7c323120c4298fc16702ca00c2083c09b020e05a298ec1c705794c6e88193198bb242b298bc33d06b54c561dc841ca6274b2c09350b58446080a173d0b505ce049a83ec14520f9414e2b490530ac14c4607080e907e14c3e348869b0cb14c3606c91cea617113426652ed869e4bb2984c3b309c54c1e2f5857f0c3915ce10b8572a60b14243755303823a39fa980c14902554bfe40c87a30c054bf603a8126a5f7115424d52f986f21a1c24d52f784020bba97ac21b019a028415091070e9d420627b9080a5e7447c2ce830ea5e347dc1ab833d09354bbe41b87bea5db14e41e592eb8f321f6a853c35f073e429a974c39f06bd4b9e1a483caa5cb1f0440d86caa5c7057c3d652e1a3161f2c28c447f8c561894314865b0eba462c168847f05f2129c35752df8d6e0caa96ec5e10b9210a430152db838207fa96cc11d1d051f463e887f6a5af055496ac0e703714b4e2b68538a59f19243584a37946e2e5a349d2cf029604a488b848705ca1a4a968c44301ba1082967c103020a1a4e34e86930cb14b3616081d2a59704140818658a5930ebc2fe91829d7b3af437b529b82964a6a963c5a50b660fc2962d20d0b1d0fde1fb85ab07dd4b0e15c830aa58317642a547498aae07b41b687830e9143ce1ad83570bae43ca75ec73903d6099c05f4b1f8b5a16fc1f9441f8f061cba20cc419083d1dce02680491d791d563828755054115ce0258039037a2c7c0f687390e761bdc2b981d48e2f0d443b98716a57f01fc03e830aa0e703a42214fc99f9241ca95ec3e508854aee03f807b097d0f9e1f38442a49701ec92552b982aa06e295bc2af045608b435952b584560aba8f7c4ed23dd25262fc8948a56716942d983f2a307176c8c152b180fa06e2957d0bb255b1dd419652ab8c0241ea58fc0390ade15b458f43538ada0d4a954c0e5055e01ec0dc52a7870a12e2952c07f055d1f3e85987cf252b171c87ac66106513d6e34485f703fa158a62fc7a30ef50f9e1ec83e70b810bd610a8039009204d48b342ed85ea192c1764741827a03bc23a811e8e2b0ebc1f941d78bb60fd20e4c1d71ebe07241be8f5b1eca43d41c78f5d097e1c5462f4727820e196238ac1d71ebe122424792951ec5017e0e181e080bb017402d805f03a61d0439387150222002c050529b891e04a294cc5d7252719a42a5516988d612fa170c2e105ae1962173c2e70cb1)) (q (ReplayFast.packedGroup 6 0x545628190b7a16e3e9aa0ec57b283a42b2a89c15f0a0648ac26355118a0a2d52a87c7c11f4d543672a906f08c64122a85c5ef0872188231cc6bb0c715426a0c9432a9e31afc84c94f0aa0f17a488f52f38d8617c4876528d8ed64a3231cc59f0c7246bc8c4928d904a4bca2cfc59f25195416a11874caa070e7c99e54318be250c2a80c641094953fe7c79021064e3fdaa7ed3f1102553ee409827f12cd53e62858fbea54b01e495254f78d8217ec87654f58a16427aa79c50921fd53c6a6688008e2b174c21c87149d5337d475481971ec153be21c8998a0a7453ca73437786ee414aa76c1b3065d53ae084809902d148c62f98560a10313dc84087c9225e48c2a2ec29b28b91ff61ce835e8feb1e8c3e6474b8fee1fd43fe90990e9653a637f9492a9cb0a6ca7254e782be5192a72c5e30c0d538e02180410a9d538637e9080a9bf1a0c24d54dda1022b3aa6dc56b24690cce224833289470a6c2f184a2a9b30ecc1f954d784ce0c8a862c6b9056e19dc86254d58b6e1962a5ac2b70cbe52d2a63c5db015e531aa69c5f50ac1534632f86b9299f111ca4554cd8b3e18d418754b5888e52d2a65c5db015e5326943832b039a531e14c826489cf0ee427354c5807a00fc0c752cf8c824b3aa61c38f097153062fe841ca97f0e249e354bd8cf61582a5dc6430c961ac2a5cc19d1c0d52de32f94ab0d9152d633b8814a9670bec16254b18ad63d6a2b4c05300aa15a2a57c5bf04c9524e14d85e3293e524c93154ad865252ae8648810a953070410054a7864e3d82a52c037007611a2a45c5232915528e85d87fe8df31d1c37c54a182be51948c887ac8f3700b4017879aa26744cc29e53e9a7d21fd2a4fc237062552762318f84a937064416852eba5d64922386c4670f4e1c32a4cc4550cb143268a790bb2191525e0c8832ca92b0aec018549383260cbaa48c5fd07721702a47d05b07923632a46c5fd082d506ea0d9464a91719cc8d752df846e0a6c96f830ea91317cc3408562a90f043c1625485873a0d5a410c15f1041520e7c88de103463a02a40c24503f2072aa3fc3f707260fbaa27d44f02d13efe2fd83191f7d51f620e83a70f8951ee1a0839f06ad4a469488702a8f300b40b45477a0260f246ba54759e8a3b640cf8e6ea8e737540d18e749bb739ec0d18ddaa8e304049ed546f8536266aa0acddd1cfa068c7c54da99b523d4c73881a31ba136a6a0a8e9f033636a26cdce131c5a068c6cd546d8336369aa35cde7032e3a32a34c64909d5518e331834f28c651962249464a8cf19f424f54658756132a94ed29d252d518e977853ca8c30cfc1ae545f873a0d6aa2ec5e30c09516e2be867b0ac5516619f8356a8af152c2a68393067a175c1ab53d5871e4f52a2ac15102290dde02a83770061406e2fe828ea01f406c74d847b201d406680c8e4108c6402aa29c449099551461a2845ea89f00a422f544d9fda38ec2318fdea2a714148a9544b8a061b62a24c5d50c45511e0a48128a88b0734a1f54438ce2421485d911f0b3a4462a20c537102242ec842865d0b96477418986310b3a447aa1fc5cb0cba14eaa1ec19105994fae2f193eaa87750e498f84e509ce11741df8030a873116c1de84e283af0ecc05781d6a86b50d41945437846e14dca1ad17f223145f62fb8f5b03fa15ac8be54338652204485d8671223216748f3542190221674a105431847e17542e0542f8a06057c36c86d70b3a166c3178820a2db0a6c8b64eeb87563baa8f3d1e7223d50b687a917f0e990f9e07183e6813716ec04d44b5827a12d29b6c06926d9452e325914a8867050421951eb89f247aa1a1c05506854fae2e393eaa51b166494651c389e6470a199c6630665202e2d3880aa85717848a15413826e504a9bfc13b26fd4b3606680a2a54304e40894527842a4b32292c39f25410cee292833a837f149c0df53fd87464ff29cfc145273d497e105925ea65f052c9975429829e0452929c68924a54a5e0619296a4df052493747f98cda1fe231ec66d0c791fc611087f0862f1afc18b538181ae4e0296dc21f25b54c5e1c99316a84f0e7499e42a98b520aa204dc109013605a2a12c29b274950560cb81991bdd465614d883125292c865908b3f0b8e2d02590caaf0b8623d44798a0f056a2d042e58b3b282a1bb459044b3827a12ca424c0af0a520ecc42483f50b8205940b3835523294e9696f874c964317b433c85850cd215269d285490d5a2c8415688aea82b50545a15423a312207436451098cf24422a10d0bb061d507e1d984ed09cd5056a0c86710cda298459e86cd137a50545a0541da7721582a0dd191062950662c885972515505e3448568a82b17a411b86d5102214dc59d94150cda19bc59e8b290afa48d2a0ac5e9223e208c84c874d141d466e115919aa79f0d5c9e7835aa82711d407a811e8acf1a1c2b35411809204dc25c41d5842214d40de81d4a81f17bc157540d8bde1884a05c5ab083950262fe841aa80f1754310540580761e1425c800906a1500e06d91cea80316d42df8420a7ff0a1c2e053fd87be14fc1af53fb8cfa1292863c22d218d026604d80990b814fe61e093b8a7ef039c22153f58bde0ebc2e985c0a7e7173c1d583caa2131bb488453f18ba60ebc4b3827984f24fbe06d880ca7db449c30353eb8536181214ac6410c921aba146c2950b6a) (ReplayFast.packedGroup 6 0x535615a86611a3d44c636194d509d543ae223866f0c71296e1dc84e8859f19d416748158892296a31ac0db055d18ce29085cb226214da316c6330c4e18b431a881487a7038c87543cd87a616541e654338e9a557ca2e5289a2721ed490c512d8cba50ca363c6c7225a18ac944512da23e189436341e98ece07a48e28270a123453c842912c8123024401844c9a1221322a4cc6c32931508631b862f0c523a8ea0c953d28420ca2146d07f03fa10441464c5f98be0cba6f8cdf11d46065c7ab55bb80964d5aadcd4731ee1490e0af92429d971b8c76547ff82be1ffc31b84c6a23b176c88e55b78d6e395aadac0d50ea956ce7b08f8f0dc63e2a93ec5cb24fa14daad8d08115d956aead58238ab5b56b428e55af9fc214d47cf55ad8ee214daad5c7b5227156a641b8238ab4f0dcc20b55a593923d6c53855a389fa49eaad0c5e909fa1b62929d54306f211f49298125227d567e84687c1247149ee36c86d70b3a49eaacec537102e1e7c40c879708920d3c8f893f30a22119a921c4c70c6e490aacdc6fd0edd4ac603c92b0ab2f111cacb559988920d3c23455978952119a975c34f25d64862acac5e10db11b3e36795938ee249323d8c44709521ec2ac8c771215d1ec635f82b7023a19dc3d8557d8c0216841e555798ada08e2887d10f0d9d553e2b69312aa13142c82054fb8ce25422820c3b909d5201640d880495cf171c36745a38366168a572c04d00961572571c6cf09ee443a56bc1b3249926a627e89a8959b036405f4ac190321e8c9f54ab38b8e1d2ca2e44cd889a057c2664aa3869e41023c0c6690bda19e42a445778f0215da54ac16515c926a60d98a9487673e9c977921882cb2b5c1d9816509f613f4abc8ac082cb26a41d98ab3159a40c40b2908315ce489c408914f210a1b642cd85072b2105961d98ab315ae40bc0b28aa31582470cabe4acd959a2b9c4d486792a9d2b364d483b315662b5c0b28aa30da247d456092271022453c84286d90642166c2f0908d15c62b3428394faab234234566554f87662b5c559908329ea2b048e18acc935306cc56b47cb89da2ea21d9cad71566489c40d86fd0f962b040d98165154602bc4d48acd0766115427691ef2a9e138a4d4c1651546176c56b8ab3244e207437f881b0dfa2044842914f0f962b040d984f7211a14741d3859b08460fc4a258ae70d8214342fc86ed082e2b8c98b832f0a520a6c96489a8ab1f17e420b47cb95ae06cc55981651546197c22384a9249a470c3e58acd0f3e119c1a481d6ab1b161430e4165956644e4408914f02ca2b347d384f715ad4bf6282866f0da506961cb837a82cb2acc89c881b0dfa204439888190f46173c1e083b915ae06cc9268ac11752141c5d384552a5a05640b281772b1a13f457385f90d06563c28f84a729be127c1b781172212069457180b129ca4c544d484431f7e4bf2ac7d08315ae10a43768ae2ab1b0f0428e8d61084610a41e48ae31ee217bc9dc8416a49b13ec926558b8772142c27152078cfa1ac28b7c6fb220115262e885850a912a3e380916f240e1b643e086250b222a3aac4c1012b0f024c0b453af87464eba707ce0f032e3b4aac2c37b0841560e27c95818cde4582122c245292155fe1598667100155f62768accaaf70a6c1975579a1062b9a8cac2fb232955de2e98aa6aaeb19e4375535784164d5aa07c0db281e4fbaab9c12b024e19f49655571873a010c02780db233555be35084870cb155b67f88e3d08c63f82ab5cf751f12118c7184e9d833e3a72ab4c239069e4baaab3c3af2acb10e41f65163887217bc8b15563a36e4d82ab0c59b0ab1557e3d1876caabb03bc384555b87561f12910d0990df6488488c54918d86524290cc66324311576336855c9007174c40142398cc608e2aacc1c326553af60258ebc8e9308443a4555782721c22167c2b7059e1d9a918c68124614c4e2ef8602a1fb1b043418659094a43f40a59312a3b7476c36455438d0e550aa03c2a7280d0d6619e8358a46742648979232928f17544a355558bde106aaa9c6330f5d55462f08602aa9f108c278851ca1db1b0c29585f721d9485e2f79216a46748cc266554d823a2d72a17c5fd243d1eee3dd909b285d552e2828b5caa9308fc2f882a7051d551e8c4882b0ede1f0422684ff0da6166c26655458b7e0a42aa1c3790949542615b9508aa8308fc14842498492095c2e0553f8bd61592386c521069e1c32a9ed41923cd164e2248592aa7708dc68f5539971e0d3c58b55378bde53f2a34c50b077251a4a7a527f8baa187a68fc30f22fe0ca22ccc4ef1a3d164e93f85930b32479a5ecc5d317b154d62e38328aa670dcc1a3524fa49e205a1bbc68706ed422e85693b921154f169e293b0859f07a43b5875d059d54c6965812ca22f1a1c1bc92f9222e129293fc6b9100246bc411881724fd534e34494d2a51717a411b928aaa2b17a4a8a552f8bf21ba2a96cba902de2e9a984c4ed261154ae2ea8264aa5307dc17755278cae52541de84eaa4ff49fc19455258a0a27120b3c167077e13aa2aec5e50ab94f861d993e083af13b40eb51fd856a47f487a523782be433c91b510fa21e486aa91c5091f7d525615c9494aa4303748e7551f8d061962a8ec39b082d546e271817909d5546622a850909d5545e2859382a60b1a0c982546ba8d63cf2a0ec5eb2839)))) (q (q (q (ReplayFast.packedGroup 6 0xc8c025964f2ac61d060bc8ce48dcf338406780d32c790386070826bac3e0b6466840e184d62f1401e8c9901c2307c0989277006e012c3738703021a194c32a8cd12c9232ac06880c718c22f9c027808f02d646fa373cc1f06461b9c354964719d51b9e1be86470caa1934295863f0e82338a135cc9901c2307c0989277009600dc32386550c9a14ac31f86e704d601f40ab815319c63184065870306461d061c193472c691b9e060870306460374073964c8647535c670426b9932038460f813124ee012c01b826b19564d5c673819921fd09ae0708c1f2c923342070c7410e360524668826b064632ac070874f178a1b9c5f3827f017e0094093474f8646096465546e78e363344135832319561b9c1be81490e8232640258037018604ac25d8ce3027a58fa373c0e10456313a070c0db01c22f9c94b8bc4864716bc2dc829906460a4405d814923a23264106826b00961d3c01b933918c204e43738702a67305240dc51d18182034487fc1b918c10c8e19180c1019a031c5e2926117cd1b9e294852b06fa588467591d10bfe0a82191cc9919a205243a080370b5e4ce4675962126b604f467186a702560c8c24690fe84d705243a08c99009600dc13386e7195608341358be7024e009405f80c101b203746308ce102721c0ca6bc38d1a0e1aa467146e784ce33443a094d70dce1b8c67646e78456326401b86470b5e1b9c88486a52c8a1a9c1578ceb19c6030409e935aac9f0614672564b8c021a94675563fa4ee1c0a3a0c74105b6334293bc211267233aa3a0c2c91932012c3a2872b006e191c32a864d0a5618fc60f82f7026203bc08f846b2c9232ac106964b19ce1d049ab8079018258fc1a1870317ce337c135836324ed4d5e9ab81b92c9b2f9c0cb8c608e8304c4077811f08d6191c32a864d0a5618fc03e81570686338c3a08cdeac7f191c32a864d0a5618fc03c80c101ba0d0cb1f8702a6af06e463080d10e06101c670841126ad592e235852b0a5a11cc23d8ce3034a337ab24d64917ce036c13f91cf1882064486c8c60ac93065c9418c60a6b7012c1088702a6731a94676473b8e76463417c86470c7e46ee0aa86b08e77039439d8267045a33b430b82ae8e771cec097813f231a318239dc73b26725924107804b237609545e280350e061bdc883873903d6003600680a0a377012c642935b037a46ea99cd33905920b2c9058c1eac9314a4295837d19da58e4b228c1f19d6341cb23c38519be0ffc2018ce703462f9ab1fcce126af0e0466f533984a658fc1658c1f18023214160813b2672012c39d8ced26ae5916294852b06fa5884b1c8ceaac430df4b1083852c83582466f563f980204ec1078c85037a0b040f587390ec20c1239dc20f2c8232140de963f1956591439d8c610e7258cc0f58c1f05f6591c07c8101180231049bf87250e7e497ab23c2c90596069c60f473bac8a318439d9641190a06f4293817d1801591606582591789590e13f9260ac83094c655963f81a20334b1ecc612c7706045e25639845a185c2c75637864e32aab1ac34319bd58ce10782cb03d558ae3be913c97c703140688be297b758ac0c8819317b558c62018fb6a6e74dcc62e55ed8c8e14a4295863f2bda1ab2b17c52b0a5e0884101562d82aa4632b15cc15033a2f72b14c03f0a5e14b404980fb006138160af84f71c09589e295852f044a080a60eccbd192e0b2c60e5625ac4a319293ad27507220e3c67d5275a4ea344a99ac5290a5a4cd2b12cc570aae31dab11c3c106b9586eb0d8d28ac430e2c1c88ce2829f053c185561f8a5614bc85a4bf78a6a322c2318bf6ac3b2f145e584631765586e652855719ed4cfe99f8bf4ac3334a467685351921585e9a48c76abf757ec65853dba6a230ea627c14927364f6a617cc2f0322313ab0ac0e70c4530f661d8c3d064e30d2b09c5b90b4e0992b08c2250401583e0aa86aeac1b085410c8c7eac17191c31f86b10c2a1abab04c52b0a5a123c1bd560787364cf2418c8310a6d581632386550a5614bc17887f1251d4d269a48c54ac0716e42d38265054e0aac46a56018ce6156a9cec229273a57fe1d292c4abfb0ad416155fb97f6118c65555f98a5214acafbc07900ee163aafac601197157ce37786acabe3191c32a827f04fa0bba9a7d34f1a3957be646853519c9558e6308bc51882032c09c9562abdb1abc1d29022a6e304049b855eb874a163aaf4c5f506f2505aaf3c5ad0b6a187a8d0c3a1234157967c7906f0a2e4192a05c5a52815578e331823906522382af0c5d90afa4a4a855d4952155577e2c5858d01014e9e2d293a6abbb382c76781971f1d4fee02a805108aa4feaaedc68308aa5722369c3b90da557662fc83af0841575e8b98a94abab44bc37d87af0c524402ae9c06b00ce12fa8b5c5ef00aa013c1d7916a8be717cc3408568aba317d433d85688c3b17bc2d583fb0c39573e1cb83a1082d573614d8c5f29c9572e2bf94bca73b01049ce51cd8ce24732ae4c05100aa1292ae3c68b05721962a2dd45b0bb215f496d9292ab8b13c456c84fb1586570e22a95c18772546a905c0f924154f2602a93c8ab7f54642d99304a22f115488b5547836642ca0f4c5e703d11b1e2f486c69bef064c6fb46d38bf2108227fc4ff089a551c91983151046167436947dfa27a1f7c3fc55a9ab52209aadec39506f5) (ReplayFast.packedGroup 6 0x6de39d818b036e1b9c679814f000e1cec99a8cfb01a6344c294852d26ce302401b92a70e220d741e083eb18c22f2a0dbc14f0f2606dc0a78793178a001c39d933524ea1b9c61081410a5214b462780370e06018488387210f060d74003873b266a1b9c0a7851719e20f041f58bc90146002c00792a109520d9a627c14f0f26145c5e280070e764cd493a86e71842050417c85290a5a4cec1ae8c5d189e2f241e08c85a7ae1c0a3c9c0070a5214b4b11873b000e4cd493a8bc50dce1e4a630d21d029d1e4e610814f02820be40039335008614a4296933d06ba01ac1f59355189e1c0c03091070f2610bc6788bc9276a311405193d100022fac23a93711845313e01c8035189d30865f388d518411c26078870898bb30140b98c448dcf1b9c0034c558a5214acb05858e844716bc2dc852b0a5e088c100820321e20b6407491e2989f2eec9a68bc098830c9c663473b800e581c39d4c0181a2032c5df4be7809a012c64d473b8e76001a3a4c13f198d1d06069936a829f1d0460080070a5214b45ee93bf029d074e294852b2c71053eb038c7717ce315410b803918ce0e3c620942718d6053c62c80d503a6504462741d383a630d43888c6f0a5214b499d835d17720f0404392cc829f509c323863f0d623104027852d0a5e010c633814f019e2ee4047803101f23054a138c6b17ce31544338c57037a036c63b838f045643ec1c98c6508ea1d220a7cbe718aa219c62b81bd01b63104a138c6b03a631dc633838f042e00e402780430a5e14b462e8bb9011e00c407c8c15026e3af416482cb18b608ac0a74c5d98ae012c61a8c7718ce0e3c62a8217007214a4296808718ba1c0c88393c306b93176a138c6b026e313e83e8c14988331dc633838f17ea31045dc80cf189e317409d813d18b655c46354c5d97ce31544338c57009631dc10b80390a5214b4381910718ba30d4b1193b498bb036c1358c5c989f31045f39612988314b4294835d07d631ba5f3d34d17cd1cee2db873a9803001c2948c010e824c5c63247418e82001a60fc7130141300600396070b6e0d842d780b108352f9ea138bc58c8e18fc3584baf8262557230cc5290a56186481148d585be587a234c44708d11d06958933c8e77457439d473d8bfe163a39dc5290a5a0d72394cd292bea3422373c529262d18ce32e927c84db01440808090828b0e5cb0440e19622057c5534007800e3004070863308d61b9c671826d028a03e424b8cdf009a0e0c672817302fe06246208c61178a050401a80cb26c2049c38891ad097212dc28b8ce119da1d0465f934d05be1a9463e46e78c660384246826c8c67001c600939f04db307c6728007180205fc1368c608867013c90743c5874212fa191c61b20e509b60038c010322065c62081d317cd09a62db85a72ac903860708ce483a7013cb14410d8a5614b4ade40e199ce001c60080e1000e30040b98195188103860bf8c6080bb441c9af4007800e038465f8219042a32ac1298c84800f01740708cbf0276001c60f80ef03a62f1413481110dce0432134c0e1197e0b0412f8c8483a7001c60f80ef0092017467080e1197e04ec01b8baf0b5e14a42d380cf021a04441608c8504a6440c9a08cab19324a3c6758d070c420b2c3008b2315121d5454983c504da09a4319410d81de012467080e1197e04ec01b852b0a5a1c7c392872922ce0df4683838119be0dec235811f05920b2cb138c98800f017467080e1197e04ec01b810d06461c9439d800717ce011c38190db0866321416081110022074a048c52f0a5a00f4048443380ba338439d810d000e2f9c07082531956011c65f813b006e14a488193411932328c675400780ba338439d83230e4a043402880e1197e04ec01b852911aa32ac0038c8500824dc4620910326823264675825f26b62f148838432800f0c8c392805d19c21cec08680e1197e04ec01b82c10222001c008873c91ab01440708cbf0276094c64282c126fe044462080ed26e201bca0195f1024d1cee0708cbf0182035406480cf01a632ac5f38bc518c21cec0478c9904fa02fa191c05d0dce0c8a433c22104fa2352191c03700ba338408680e1197e04ec8b380050e263394050818d178904361be838d07025904671405d81c232fc1918c612c6e017462080f101c232fc09d810d02221c9439f8253190a14ac2978cd10fe2497c64c432381c232fc07383230e763264b1796050e9f051c0dc432380ba310407880e1197e04ec08681110e4a1c4c655818108662f12086c05d1882038465f87410276043401b86470ca6195432685290c7e0b04642804104a64d04433910304be32ac6758c99178a0334025935f0e2212e495396212c62337a02ec32300ba032c0628bc517ce00f4027840726e2339c0cc8c1e80bb038465f813b006e14ac297832719a232ac12981750fe232145e28c99058206f402e95ba8e8314a42958209043a08646758cab0c320e8c2c7432382da3182135c27f239d03863a0832318c203848838c4104d62f142199283195510ce066935e864731041358bc501c2441c9b0426b8302318462090ff18c231041358407032a339a135c323195609ac64c8037009608343a78c6119c2313c2198ce30d4e33b287fc19317cd313eb258cec8e9f038437391072c764d7c620816f19c90c8e12c803704d632649a68c850416)) (q (ReplayFast.packedGroup 6 0x254c32f953510224324455479180de01b40dc86ed007e010c3c8893112ee06cc27b918123861ec448c479180de01b403880730f22095427b8939111206cc3e7886e8f2301bc03681b9007e010c3c8893915ce06cc40d86fd249a146c48687b18a1a38b42318f708f2301bc03681b90f2206cc3d887c9225e486c0af88b68f631b04926851d123e10a428688e118e64b223c8c06f00da06e42e3910f02b25314277844915ce20448a784c5074e20243e480430366147421185db24b51d067b7949d1c550e4e483887f12fe01bc0368041008601c40398393233a1cbe33491f88727345c4bd92951022453c40c87a3047e00f40208741113e0e4c39795ab0532239c3b9c5db04c91d0668b897b252a204485d88190f2e171c11f803d00820bec418829904ca176c45f88e7223256ac1a7957c8e5f25ec2e3806f00da010c038807304aa0e4cad5860511ce166c0eb908d12810e4e2b58f5b07251b9e09f8e3e8c6b1a0c9404465823a00fc02184fb0952309c70b8eb508ca1ec22bad48f207d149e0d98ee888f706ccab544338cd210ca20fc663226d09f62eb827c872725ec2b6897284fb19a4a71425584aa020413e841f072510ce2ec94e2883f13c420f850509fa244422a8ba710e2199c2199309119d10ce4a981590b9e477c455441f89e23efc1dc895709f6248c209c4552a350e4e12a808109e23efc4838255010213f4479435d856a54f213ec255010213c47df827d128213f4493427d84aa0204281827c86b3447c142d11b244d09f62788fbf09ee255a12ac4f11f7e013c02a8255217a0ee44a284f712b109b6029804f0b7e16cc14b425580aa013c27890bd0772140c27e892884430cdc030878322d20d9a06bc2551a92035c0258e870ee6176c2ea85d904fa3b44142839504da3b1411088da850b035c2ec85db008e36d43b983591d6e0a142018ec4850b1dcc0258e8701ae17542ec827d1da2176c12a8d4904420f2446d427d844a0e642af858e84ab011c6da825526c509b61ca83931d8a0f2475b4255808e36d40258e8705123aaa0e2c39306b1035e0238db504aa02ec0238db504aa035c06d807700963a1c13681ff25b60714132426d808e36d412a80d91cfe036c749804b1d0e3aac16c83271d3d09560238db50ee630b4615825508262032110c2210c023a4a12ac0471b6a012c7438773185a30ac1428282844317fc0258e87008e36d40bfc27d044218d20bdc52725464dfa0b5c2bb0215016e0d9889a80af1734976401183aa004402b8c15030630a202bc01103aa015c0bd818918dd015e00881d500ae05ac0bb8c6e80af00440ea86530caa042c02b805b0ca619540858011030605fc0ce8c4a82ff060c02b8bec80b72f6c61a4057807a14bc2968432802307540bf80cd002231640c28cb280230d741369347021a07540608007069214a4295861908f60044164962f21b230546358c772c4a319423a8254802311ec0bf80c303aa0304008886721b22f72008c47b06ba18641369347021a075402b805b00b20304003857521b231ac62b962518ca0cdc23a836b083e1e4400890d48aeb11ec0ea80c121b2305223dc35d0c3209b45e2435d84da05fc06680c3019e0754060800718ce308c5f58caf19f6219c64e90d91986581416581b9029a3014129846319120b044f2426d86ba05fc06781d518ce0554136435d81824ae40bf80cd018607545ee8c59080e100c0ea861910ce589463b8c65182a001c1a486470ca614a42958c73094a11ec12acb6904a64d220bfc1d5177205fc12a8bc706ba2f445da81d5177215d45db816f179915d60ce841117610d7612a8bc7176a07545dc805b0182191c32984f106ba4ae424f435d976603bc00383490c8e1954326852b0c7e0d0c1cb961d179611cc25a4255976a09545d980ef06ba15d437381a317611b9e23d8007066e07545dc805700b6030498683670f062f0c3978289023e2ef416590d9178115d60cf8bb686bb09540ea8bb906ba2ec42ba8bc901aa2efc4338bbd0dce2ecc5da80070692054c0aa825317825814b0e8bbb05824d72373c1d504da2ee22bacbd106ba101c5d8435d83aa2ee406080c9018e2f245df81b90c32191c31f8153237509b606081b884ab07545dc817f82fe2f320eac0cb018a07549aa8bb104aa2ed4203819917a1095606581d506ba4d5430c8bd5018a2ec44338bbd08062f1c2ab826d009e4dc412a426d800e14a4295804112b614d45dd4255819607545db81d5019603145d89355080e06545e841d581a607541ae87410182590c66941d58a5e0d74062852b04da07543f88be483ab031413686e717d2001c1ae861917de09545ef853500b601645f085570aea1f8c86d81d48dcf0d74062826d072a2fb495e861b17e109b63738177080e09b461481991a311e4e33882b709fd1b9e1ae808f080e1b9c0608195187e1cee13f80be8dcf0d7406086e68c330e8c30c46e7817e09fc66b435d81a22f8c60080d3195e0d740cc840719690d7660d826d080e30ec0ca8cb4836f086c10e82170f2632a20a7c38122cd001e0039427000e540c0db835d04222f140a786e7036e0d7410b873b17891e4e9a68c7e8e77587c16c934d19051b9e3738c951832064461c819717c209ac64b46e791aa325c10487d686bb06dc5e2934d06b909ae06d826a86bb31f4b0f82d919b5) (ReplayFast.packedGroup 6 0x3cf46e790df1e4a068c1608e6f0fae3cea13ec019006609f42e39295103a1bfc19781b3109e50b4455427d8032198400d827d0036253c019806d00e20abc00c806f007e01040dc81b31c3e11861608f2484fb0cac418877722de09f200cc03d10fe17e400c8017006601b405f801b10f620d414d8071055e01bc0398871037206cc7a390df0dc613dc27d886f10da4c543e58442803300cc41a801700da02fc00d887b053601c4157803d10fe01bc00c8de7276604a4746819703723cf200dc03d08c2006c43f4469856a1d343ab82c288c300f4230801b12fd118600d803d00e201bc0368073008616f48ce85cb0066318a219c81121761d3445f401b8dda006a0f4c3b9088610720b2c3ab22f1043e11b81e8807b10cc0b2803300da0104038803d055e11847cf403d807a05944bb829b021d10ce01e816512ee043c14d8461007a05944bb803300da00fc020804300e20abc71e887d05820cac219877b12c61e8c2e295af111d11860b286d10ddd0afe15a928a82cb043c01e816510fa0ad4945866f0cda247c712896e82cb00f445b410f807a00cc42d403d82ca0ebc15f8165021e54d440c87a30b8e11842ed803d00860fc421194e488c300cc41a803310720afc94a881121760ad40b285db0bfe01b401e804100e20c3c1198460821f196c32f865d021e23da230c2af04c905960198165107a20e441a82b5057e00cc420865f0b8e1b148758855108a10cc42994db2b55059615f85c70a72118415f88a52272204484288190f46197c2e386c52242059433788a929b64faa230c2bf0b8e14e445042bf88d20afc43287730e5e173c19484611021219633088688ee70afc01988408e5f0afc2348bd911851b1e2f595ca8037175400d4539846e1b1a234c8fd057f0afc9138811210a197c019913d08c220e441a8855056a43ac712884488c3421489e85e92a0e19bc23082370da911864588e2511510afe01988570bd20afc408908521761b6443d874d2b8a512c49842bfa27214dc13ec95f04fa236212ad0bb210a568a087c0410086175c2a74033857e21d468b810f12ee00cc038806f00da01cc12a9595104e208c41b87a30df6171411f872f006600f4020890d111e1dccaf1410f857e21d40378071061623842348827104a208c41b87590eba227443e80330ce217142f0872f0cc6148435d8267007a010402182b305f64734abf82c508c2043c7d085391ae615cc066908688d300cca15889c857f1cbc43a86630066172c29b8811210a345c48088972856219415f86c511210afe01985e1047e14dc40c87a30b9600f40208043057e220c2ed82650532181c21191c0857f14dc40b879f0e5e198c29080330d760d3c94495ab0ad648d4443866f088e11a415f91ae912f1cbc019887b112e19c415994430b264854ae2893092032044842803300de01b4038807304aa24048b98911219a25aa488c03300e201bc036807304aa5652447c5e10c09222e2ed88ce90eb222c2198874911710cc445896300661784037806d00e201cc94a8811210a50ac44782550db124362b5856d1eb625ba0fec67f1eb641fc0fe86a925360bca480c07100de01b4039825500662044842917312025654366807100de01b40398255006647b448c49018066245468b958112d51cbe397890110d21984038806f00da01cc12a80331a2e23f4483c5e10b8e4794194431d83c60c72442c049175d1cbe442804100861cbc47b48f38cf615fc35548ef8cba4402442c885114a00cc68b88fd0b8a44b448048eb88c64112473c0492331238668b897691b710a497f48cf875e0fd2445cd1712bd222685c87e68ee70a643b9482d8b8e1b2a3ffd1790b421ffa3c8c5cf1dd518d60d0819d1cfd149e6ef819f1b45119676e86e31dc90e4e76e92511ce500ce1c9803308ca23bc31a88a502be006400b816900de01b40dc852711e518d6019846511de1bb447e88f31202171c27b88a525ca490a232c03308ca240437688fd11e606cc2858fbf110a1f3c434447b89f64c0a232c06f00da00cc2fd88f3036606e400c87f329e6221409392d911d500ce2fd806f00da00fc02180730f2206e4019846529e622ac25f847a88cb1bb445588b700de00642328fbf024e22cc0d98ae710361bf492688a908aa18d498484a7114210a428f44658a12489c40d86fd15ae22a2019c79104ce2224376888b29f2142c232806f00da06e401992271036207437e86ff03664934196888705f621b2019c06f0032049c376806d08aa18d498484a70d464e1401980430366489c7c0881b103a1bf437f851f065a0cbc10c80d5119e20b444b82ff0ea9233e3008f8d113f05e45d3446580de006409386ed00da06e4020804312ee06cc232850908aa18d498486a30d324e14470854d0852258c1a78f6a88cb01bc03984bf08c9222e4a789530b8e197c1948811103a42ec37f94f900de0064038812711164454a5a88710616244485982fb0a1206540c88e9e911301bc03685fb0f2206e403987f329e612fc4448953111652d44884889807e010c23d4465913a119448f47e382be1ec23c8c79100de01b43f181b922f613c4444865f007e010c0d985a3094e55aa444c79122f61fcc45b8939089213c40af87b1056e22723f1c79122f613c43f98927111622ac224815f056e1ec699084c68f231bb43c88927129e))) (q (q (ReplayFast.packedGroup 6 0xde491a81fb044a1be447b83bb08fa10841d180dd0d6a020237cd2352bd208940fd83790d1217d42b489230936550c092814b11ba2504210420b80961be4105497f8b8e1b2c4bdc8191022207488590bb29d125de852841a92e71af4aad496f8d1e253a1f5c035007200ec01b8e351a6e0fac719496b9b0a35a42ab8d92879b00d401d83cc92c719e4357495f9a9a363c23a8d8692b7089c1854957a23e208c84c880f8df61b24315880e92a75514a04494f81fa51521e6c42907991ed622494a48447172c29b87b5007200ec32e853c802f005c1114941802e468249cc0172bbd24c600b93c8924f005c8554923802e494a3c0c0170f01152600b8548923f005c90b4919802e525248ac0172a4d244600b943a921b005c8cd4849802e2122480c017263d23f600b926691ef005c7de480b802e202a470c0171f6d22be00b88ae91bb005c89f48d9802e44aa403c017100d230e00b90f0917f005c8744031802e00c2040c017010122ee6b78fe707923f7a110c37f044122de360951e9167194c324864f0c8254c2458c6632b3922ae33e956e829f01340a748158d7a2052454cbf7000d13fe33784fe90b3171442c48a787463152452c5cb2259228e33095fc914314bcae3489d8a0e445a44bc6632b3122462e69568910f173497548838a02459243fc5cd28c521d627c91f4801f04c40074071877601c239dc0db0e75082e10593cc88af115ca9946d38a161b4a06bc04901ad21c628495da8e1b198c38645938cbe164a42cc5df22d921062f793f0905f4cf487947fb8cc2541236dc5d12839159ea538fd6813716dc04d403380a64db2007c0ef022100161e494050e22028c002800f00650b7e16f91c8829f034c0a74377879210ca1b2cf672062066c6fd43638df6426415a90f50b2e0c3a08cc3190bf6487a082c66f1d4502d617b82ef020a511a059c04f00aa1064278887d016a046428783b9083650242f785f50166254442c891b146e1b6c41288230f3e1bec4bc83630cbe23fa1b1d10111ba0fb41a4959711fd02ce05a811900aa013c20c850f0772106c2fa940901660d8c4898851129a1fec41186fb2a6a25521b1c055009e106408c850f23de013c02a80b50832046428780b306ca13c48b988230df60ddc41486fd06c623921bbcae7220221c21b2c0b50232015402784190a1e0ee420d85f5122e0d94ac140b3816a046402a804f0832143c1dc841b0bea13c431280b322c20d9641186fb12e22b9c47d40b38166255432f88f4816702cc3128055009e106427880b522c2208c37d811912422b9c47640b380aa013c20c84f1016a046428783b928122664312916110521bf441186fb01662b9c4628363885221d2059c85f11ca20bc21480b2823747bc2874119933202d408c8ba911e2233433e893d0cbe451c49685f50ad104664cc8119175202d40278055083213c400f801d02d2046c1b2802300d60d5c1b14365875647c40f288a686c70eac45d890302be45e478690910f822044414834f227225942de856722c225e2137cecf033a382a0f3c1931b6507960af922b22f1046e451815f2a2648ac9028840823326645d480b5009e015420c84f11252234408c89510bde046c4a6866d0bca079208ccba91252013c02a841909e2178408c85fd0236253433681e5a16e23d208dc6870ad1046600b8ba91252014c00f801d0042214408c894d0bea57a41bb41198cda545447a40b5816a23a443f85b322b902d643f85f512ea17bc4be85fd10c620cc4ac842904de2ea449280b380aa014c022804f00a23b0c7e2904d1c02046408d81e703ca0d8c1b280b5016509be43f85ef12fa17244ac84290bea25d42fe88630bba013c02a8053128a1af41d58fc5209a38042ab826f27d2180a43fc04f00aa1064278841b075e0ee44748945130647c4485487d8b4a16ac20d487b8c7619042504875809e01447618e01032e1472438d1ef1189159e02a80530cde19b449089710afa159a437ce01032e3b0a436c06700ca06e2434cfa725de08e2432cae72236560a134d163102610e42e983af0bde14b42958647000e4ef41a484170836200c988826924c209fc5a4927090c3005c8b18813045a10e42f783af12ce105ca7e80db21d218fc3298647097a2e8c24f485b85ca196242bc24f04c221520bdc1bd02f5215620a840f0b81214e130824f0505213e2468a789097036486c484582924dec17081270256126496548418c5e18dc91786d6907b005c9d74839806a321241ac3870076034c09f8702906300d406186f68ef7013425884a927891dce33f86b085db0bb491282f08eaf13f40d990a32b291cbe348869b02110c8e1d083228867032c9da427d870e0e3c81a4247806e00d469a41e99ece0c9c80340ab818e033469940738bb6090c055826480e3091c05e809c80df005c040919b045a1ab2036c01701d2431c8cd86ac808717442c2929280830bc43f882f2807b197c7e19452806700ec1e4838723ad006e22290c480332b0494a4017802e00f400d897b0066006201fc1791fed00ce01e803310c225fc2199294802f00cc01f801910b6213c00d801700da02fc2fc804300e620e415a8e051096142c0eb81e8807f00fc14d801b1166006400d89770cc200cca828856807f09f4019801700da02fc00d8071055e0064037803f0082254c0dc81b31c3e) (ReplayFast.packedGroup 6 0x4d43008f6b270a03746ea80851ed20ffcadc4085810a00d48dc4d4d9a5e349269ec099006134c629786589a5f4c6c1064d25842a08747ce4d1b9c3e180471748319e7618047aa471990621c6494b4d19809a012c7424c858096011c6d24b15990a2c5268bcfa3042e407a688cd571aa5341606c874e9a033bb40ce8e8c99fb3d1c0c88e9499e3145428b8fee99df37ec7b381971d5d1b9e66f86e6826304ec09c81311ce1182630486e3119d33a609985729947013c6514717837a58ca1c9c3930e2d332e87793ff063533166629069070a413a662c38f0702416263acc750196034c6b64c759aaa033c79f4c7191ba42f2064cc7118ea033c0648d2e98eb35740618dd898e3032c06980c51a6131a67748de3033a3a0a627c197033237a2623ce03032e3b1a5e9cd9b17a636640cc8d9c986f04fc0998e14919f149c65f460b9b9e39bc0d18f448c130e4c65f45918c16164430445bb919e110a2d4c5a90b760fca616c17b1e7103ae05d80ea984b3c547c181911d8d305e80b83271f051efe5ef87bf0fcd2ed609c8bb4837706ec0f54c0d8d8204a436e92ca980f066c0cb8ed097a7066c0cb8e18976b04f40988e7a913b04cc0a08e16906b065c756478781ba1e4a384d3c10251191606e80be81c7038c22144338e4220d21cbc5d32acd0d462ec81898cd242b2004c139092a1c2439280090f0e0d420b9cc17113a062428a8d01180e05cc0ca8c468313227460b8d170c8a33c43618d05181a034c28b8d111a360e5c0a881731a32062462684ef097e2f4c35186a70782123c6928ccb0866035c09f8bb50e21227660b864519e222746128d050a2e1a9c6884c258a2614543538cfc913b305c44e8ccb0a2a331244ec6c30d82309462b8c25182e04e401b8d170c8a33c468280d30a2e344468d8397031a05e45e98c4d113a1c4425f86a30296349406b8bb4913b0ddc44e93f919d1309660b8d17184a341428b8d111a36123c616817903223132612c5130a2a33f424781991849305e3228c7518d231c46778d170d861b04627848f182e067c0bc8c369a0314546804d358bfe1bba68cc037006a30340c48bd29a2f16ec2d884168c8b191436186c118ae061468d4d1382aa4eda685c3c109dd341e36085b10b521bbc35186208c8b341c3278645028e055424f4d078b7616c49d5841c99e3342c63d85151a4d18d61c3929e824f18d40934cef98ea14446364ced85d2049a675c04d00963cd2673d01d0dc64082106cce719d6086c1068fb899d7339c7d782111f9d339e107821d04323eca672cfbb041a3f42671c5c109be53aa670c14b12612ed610e94c290b711245da48218756208238bce5f1dba065c6e043938726064c0c88daa8c6b121c42d4527802618d40c881951b69004e00986350a4d004e6dd8e5903463b92005c7ef08c6002c009871694df4364b0781b89283085410c8f9e800b0e1c002483d8bf21434ad347ed84721e2494647938736110a3c2c15f229e42ec53790888a9319a42a447818dda1e023b4c15f0f251cfe0a980e710790da6294915e83b71da48a241d98d7a10a41d586070fee44bcaa987ec80b3013c4a0400f866e1dfc3c2835306d1003600787250e261cfc0ed81d900b2003266fc13d0282050c7104cdb8b6e16bc20d42838496096c1414cd7804a02fa669c155097d334635c91fc820b0ad4330810499871fd428e4635832618d265fcdbd1db2065c72e4c95804e325265ac117103e06440cb8dc498570d0c615837a995f145c78a4cab93c60adc4f54c7f856a31fa651c0db0101315e6278c5716ce14045be4c9b993634f40698d349937033c0658e2699330ebc2fa841a992b009415e4c858ada2c5a63fc2b3148d31ce02982250101318e0e2951d06bd318633190b128c931762d585a5009e01542104a358cc6199c51a4c578a06544262acef71e2a18047914c4f89fa13ec27b8b5e987700ec01c80351ac930e67a48f290582388a615c02d005e0af2613ce67032e371a611c535071649b2430c28719dd13162ca8629098909a643082692a6d306e33094fa982b13f4aca4a8f89fa057c5474c09a55e1eb2602d4ab0d95300615a830e8ee314743b886ca97ef4f8ca154bf180ea0c2a400c2b30d7a113408e88010eb648ea5f7c8e912fa10a44ac4beb88920eac1a7921907662fac3ed85110f320f2a5f5c34f226a4862263c4f7098d2f9633882b72886506440886ca97c7199c15a90ea94cb01f45324be19d8e0f246a6487d90fa188a5efc5c908524c4a5eec5cf25ca1f9a5edc0bb054a55025ecd11f21361eb25eac34106b52f4601a80cd22cd2f2602494130706465a44ec0cf27691be622a8ba70a0e1be444e4717a7160f2438b4bc780a607044884bc38a06131a5dfc5290cd219625dac1e509ea47825d8c1e509ea543a5d7c4f503ca1b5c36c87c124792da643491e9066528de2ec929293cb00dc09c80d10ded248e0a893b683cb13d441486d709ea20a436c84f50b3620a48b995950da22da44f28a370bd219bc33881e512452da6414881b09ea42724f2cb69105213d44f24b6996d213d441495d693cb1b5c36c87d50cde27925b4c4f510521dbc91641e589ea0792560c637062127962f4857f1c4a5692491c9ab14964334561421f843e52a235bc32f0d6e1d3235ac3a325a115a61d1844288fb1a242fa85692bd2)) (q (ReplayFast.packedGroup 6 0x29e434785c09a970a6c1394d2f8bfe14ac29495eb0e5132fe65f8c69064e37c2689c04b1a6235c47f08fd11dee083c31a4cfd832606446dc4cbf997e33f40c981911b4d33f66e7819d1cdd32d606d806e982f305c7f5481f889a1f8a0f3ccfd1ded03be0778cb503ce207a688d0e71e8d33a678c81911d99338e98a809b083930362af82f2980f1804713496f90121f22491cf0903223ab246ccdb51e79233e1dc83af09dd0cfe603833f1b6d0ed61fb8029076a47ca405c4d309dd0fb62d385b707d91b762d385b707e91a3e32a86531b411826120880688c33a047c8819f1dcd0a5e4f5842913e509ee8e7841c813309ec15740338bfe026486086a300660a5c0579384852f09640c6934e806702642d7864700661bac295852d034a16dc2ff90c12576202c157810b84fe42f2019c099284e191c32985290c7e1b042ff90c125761a9c019817d031641f4405805f00224d141578267185232846468d1d19d231ba019d2bb0132509c2db85a700664e3c0a5938907e2202c8c68e17031d00ce35392bb21821b8c04c94270c8e16bc32985b90a5218fc36085ff268a202c02f8033055e099c00886a7021605b40bc8131194232342b98d1c821716e42d782970ca6195408580bd11b10f667df932c87630e74a2c433f83323832149c04d009239da127c03b006a352a077ccb51cc9026607781750d8203bc95d86990d1e1a8c86085ff0132093c2fd823f07624e1419f835105260f6412d949129d50f6634785fb0dd63efc11f86990d4638ccae7841d2b1e0a2436e43b18bf61b042ed94f729d5093e04c86c101de430435185ff049e176c2fc83af239e0814aec8a37262e05e46de424f8bfe4aec86082af01321a6434786c101de042435193850bf20cfc8e78351083a4c54127429384c2081402f84e129d5026607786990d1e1b8c36f8099047e1b04084850b2b0e487c12d8ce281331b7c34c868f0d8203bc08482930bb60264723429381de43042ff938525760abc371816d0d4e1a8c28583b0849f38cca28805e81df17e434c824f0bfe430407782510d82098c2e083d90302097c12c86a70d460a4c37188cf0c1206340c3828907b637542304609a182060435182590bfe0f6430448cf852603bc12886c104c6170486081810dc61a8c12c85ff07b24d8c304c6090025118671d8f9b1de63f340bd8fb0852703bc12886c104c617040c082592aea1184207829287b30f649c24461a6c60e4a1d8c4ef12460f6a077c5f90d321a3c35390c10d8217fc6c786eb181a03bc9c285db2592430495d85ff0742334c15783b10d82203446743b18d82203400940ef876239c434c868f1b1e1bac60686a307624aec86086c10bfe25bc6898e69031e13bc077825b0496524415740ef9cd21a9c35186991a5e03bc17acd5b1b921804088ce751ad903be63a8d1b1f02371c0988d311062366402480ef05ea12e439287110222118468893591aa939d60cc81911de939a686092b89a270d4495d90c10d82081402f8e6909aa344a6c7c3b1218217fc3718d8f0bb636f40c28e71271e101c1c94e718bb64702734c05f277600aca284dbd9b7a0fda6c7cd8f1c2f142c2774d4d84b6471a697cd4d1a5e3e6410b8fce9b1f430434c86c112de344e95c818e9247159c70b901287b7363c7be43b18d321a8c3608d1312460e7419f83db146e4f3c98b83b11cd2063c1ee84169cd31a8c353868f0d32344c491839d0d820cfc25f814b07b628dc98b9231279e4aec1d8918306821b8c176879a87b71b0410283db031d0cfe1ce87fd06ae28dc19f8204849f052c1274d0f80ee017a116c22d1945336e2fc92d12b1d30de6878cda84bb093412e85c0849f1b040948a790d0a4b2a101c2e9040504c661b8130840b093c1024c0d82963032733c5db07e539767ec83271ec539669cd939702d138fe46e841a9c6b28242148a2e9c6716aca574e2f85361ada3fac7f50c0d385e70b8fd69c4f3d747138fd29c2f180470b4e27864e3ff270fc259031d377e76c8e1f1e763c940bd8f3088c3387c2308f3a9b4b171c97f92949a77009c6d24d31806e00ec01a8d3a80bf4eec02f8d3098eb31d46ef4e21832e37ca098c1311c2604d47104e23809a012475d4e199fb6385e19390049c2b0decac74da39c2a368a6a6cd2f1a993856099813f1d1618047504d4b9a9635aa701c27f27de581418d4e01809601247364c7581a231d26efcc7501aa03346ae4d37806e00e401a8d369bb300a4a3c4dd59baa356a0e3d48921ba071c17182bc9bab18046e4cdc9032206547684dc99cd2066478f4dc79dc23dfc6cec19f1cf1182629386091b3a18046ad4dbd874216ea6ddc1690136024c20e4db59eca18047ae400d858200326d5c3af083509f61c0827c9a2f345c10a821d1f55369601581689b4704cc09f8e989b43042c46c479b8a5a1e6a6cecc071b91366e7df93628dbb1b0414794890dba30aa6adcd5b032206547624d999cde18047404d8f9e8618047c642f5826a4f2c17a8f2a990b01246424d81833636826bec5f91ae7107420c83b706f5356e78981991cc534660248d18919f356c4674d1b9a36389a6b6ce5d032a3a4a6b2c19103323c1a6adc3271b5130de09c8c369aaf084c10c8f269a5f086c10982191a5e3e926a5cd810c0235f26a2cd450c02352a6aac5ff1ab639d47b98f4b0092) (q (ReplayFast.packedGroup 6 0x36d40ca848d1b45341e17a811108c230de6748d2f0c023672093d2cb024d00160678004816b195c05a46e782721b9a293c1590a4d266661b8dd492630864692483d876e20f244ec139113921260a3918c83bf16240ef4457876e115a036c3a100d920e62ec88488197032c41c47ff89ee1ffa1aec66106b922ae63d8c53032a349a1adc199033636ca042c35b010a1a9c3548ba9133236da1adc0850d4e348404286a71a4612f496a80850d4e0d6c1ed86a19f1e41dc0cc8ece87b71a8425e88ab05ae55ca1adc0850d4e12f496a86a1108a082e20395dc810b2ea40428187010a0f6c0be9329010a0f6c498867d0976082c7068db68417082c2d48e0906b524c6683808507b605f40b889310d25341e83e8084926302140be83db02e212342038cbe87b702140b885ff02fa1bbc286907d19c102160428d0681c706540cd8dc4810b02140ba80e30d4624c4042818107b632640ca8df29a1f097c0e549319262341e042818129fd24c62ff850d0ddd02165d480e312624084042816d1aed02167fb90210432395409d8d951e3a02140c793ad0832123c13740859fee03348328489091a4154767804d070202140c88e0b275a3e3a66dc0710d1d24c60718d070bfe1a643518cdb0cfa1bbc9a7850d0bf224c468781091b75343e25e86a306a2341c33e8d55031e107420c81b91c6612146874cdb81c6336c2ed94d899b7038c95984bb19b64eb41d783ef0835336e07183f7163e16a495984bb105e37640c740e381c612f496a94fe81c712ec2ff80e319b5386625e8e1899b712f496a9331097a4b540c785ff0d3219f425d86ef1c5a110c06e8ba90a1a026c66d848f1b52182c19394149c5b12f496a85ff0cfa1bbc9f086990bfe1bbc0c785db0d8253ac37085678ace400270cc0512ae6121c4934e178b6e16bc70b88e09aef35dc7fb4e17891e1082706cd231c131a744a74e03a3ee4ee42524df3a0c63fcc30090749be318eca8041e983d23f721e3c419078e37562db85af083935660ba85ba839335640e48b229b93176c71983f4980f301c70c4da3a0ce4aac7fc45bf8b7e072c46e4d579aae3c9410a8f3a9b2f39748014d5b9dca3d4c7168f2d02f63cda6aad3ad031d326664c8f109a9f36243008d929a8716942d6828e9a5f3e447a286011efd33a676c8ee70c023b82418c8311e990a8e15282a30101326677986011e35026664c809899cf04e4720497787764f720efc1df146d02661d792b312ee0fda019c033013208d2670cce119d206540cc8e6499c33b8c73e819f1f15334e6a78d43033e3582349c26b1dd23a0c0cf8f9284d709ac0c881951da50d6e3499455005a0d6a627c19b033236e219fc33f29052f867418f930346378a430c861101911866e4846092631ff41d882052581234e5f08eb8911711243d847178b8e4fb4a9a460b8e2e182a437c3ab00791c5e627946d1d25102e1c58385206d09f609c813f1c8509ae73581991e4105468e2926282230444a3a40fb8d821b94a7540998132054407d9454838b07149ca841a82af055c25f409984d617fc04c83a101c702bc071426b82a205e42ff809921824e1413586c12592509c445426b8cf200cc2ff8099218217e4374850b270a0e8425f81510d820c6c99781791bb20e8425f815704fa1a74135427d8d5a19a4a2f888a8133142c04c426b8bb653aa04cc15102f219e401980990d3a054436085ff074a12fc992810919a64e24ac395dc813302640ba8150819319e4a97409982a202641d781791ccd02662858ce102a200cc33c88d31a62430495d86e51cd24e2436085ff02f224c431f86a11b6e04c4125826b055e094c12d80990192099c2e08c85081609f44378f7c84fb345c278827d0dee1ce46738ecf1f961c5c7d649318d5a026c0ab8931083609acac387290211311e6238f8299c319e4019952e998b01dc18546938cd203f4a1486ac82a31a4c05780330bfe430466283a1097e054466995d3080e4e3c34983af02ae4aec6aa8cbe998b1a4c05780330d2619e467085fb0dd21fcc53c90c125724aec66286a902ae24c46f0827f1b69331634990c1257200cc33c8ce10bf61ba43f98a7925760f042ff8dd51a5e31d467e84110512356c68c85d72bfe344462a8d97041a368c66288389bc30ebca044dd58d8257b49644ce180661a4c95d85ff21820abc69786c10bf233842ed880c99c30ebc86092bb2572106c6708cfc9b9f373c7fd4d77864e3e3a689cd13053a0c9c6bb900d0c6a3bfa689cd131f69238631f86550ca623826e7cfb50aae3f8a105c18707ed06f60de820a9b8f3c046f9819d1d4936f66f08ee7033a3a02469c39d06be12fc33488d29b6f13bc6b6426f84de3c726dacd1118aa064461281e70c023b526d3cda11ecd365e6b88d970c02362a6d0d1d91e1536660c98dfa8d2700cc33c8693031636640a886c10bfe12fc0be907d254a1fcc2fd91bd0dd2096c70180ee9b331a4c0a883c50d26054401984bf074a35b26c7c15f23b935b68328ff70c0241e267ecc6919fa372c0cb8e6a8d2700cc86094690d264ae42778e1e8d2700cca3484ef0d25356e2fc86c1081e20343f98cca8d2700cc95d85ff21824e1469786792a5e1b0495c818f1ab6419401986c101de1a4c6888c551fee18040c98e089ab74d8c131823f10a9355636082af04b6092c3f985fb013a) (ReplayFast.packedGroup 6 0x122428685070dde0c8413f8de109de5772083c061000217fc12586ef0dc2041c12d9272820f17fc030824b0dde1a0c36086e10d320004b168949262a10741e38259129e13bc083818e84970004b169083064209fc20c848f17c106dea2a818e810b09dc14085c080c34b5c2ff806127661bbc04281b7080e33ba0dbc5ff00024b5c03093b30dde02140db804f080637c4036c67d097a01b20dbd3b30bfe1bbc6774061810a17fc00083a120e606dc030807b02aa492c65b92c9186631ec0cb8bf2836f17fc00083a120e60ebc0db86ee80df50541ad8ecd032e381a030c08525ae17fc00083a1210641cc3e580e900c2101c202824b04de3964034806e84970e8483983af02f209ac8d18d4c80c301845f041c98b8e4fb441640618cfa03a41d0804f00c1021696b85ff0002123404293b30dde096c1258cdd270e0d92042c48f091a17fc00083a120e60ebc04281b78d82420c3708d4c810b042c190406f85460c82030c4031be201ba006c1a11ba500062ff8085001a169c32985b7284e06dc377800105261424a8d4001810a05e404281b70bfe1bbc00694270c8e194c000850d2b920c92000c085036e17fc00685b70dde54640c584ef0782061425d92bd097a1a9ca1386a3000e00ec2358145068e0164104800118b22ee463b8bf51ed2319462d80cd02760182000c00704420e2c61e8001064e2ff466081c9178100060ea8337000232b2110c1d5000e00ec6078cf5027208821a3c00d0bfe021425d92bd0c8e1234028818b0c9a385a149d25b09dd028e003838b01461c44391800f1982310c643937f1805005e1d086470c7e12f400b86ac836f02140068185036e05e46288c79032230c20dbc00d05261ca404281850bfe0e84003803b284e16bc2db846b091a05140c592d1078232e46948c79182233dc06881b7081604e403043258c8e194c32a863f22620c942774293810a05e414943258c8e16dc329864d0b4e12940c5818d24b6100c47042938bfe02140069325074a57e463985290b5e4e74354818b199a32946488c5102f63042006c085030a0032093cdfb1d5e067478540eb9a02379a053cf0f276a361a006c08502f202140068ba709dd0036042800d014e1a7435184bd02f203ac02c8127001a03ac053808502f21aa425e80590d4632fa075c085001a0f742ff80a7074a4af40c5817907ae0f8c34e86a90d4608a411280eb064a123c24683470526500404e4325994e314c6098ccf02f6324a149d387012a0d1a075c0a70d460034042817907c603ac67e41318262375c73b819d1dbd04c60988dc3032e3982098c193032236ba009c5270026309c0cc8d8081d701dc33e84070812100c252864f25922032006c00d014e0e942ff83250b1e03ac246921281d702140c580a70d5204c4192818d18ea05e400683c10d4617fc612869303ce33f424480eb048e3d5c6b18ee91ef20a4c10c93b5070246da075c3a5097a013c04086a30d2612242c7869d1b42468c245913b0bea03ac171914a864b029c0068085031a01dc192848d091e10641d78417258e17f48d493be864b021405381790d4633f40538225045202140c681790316003435486a3182e1a4c24483251c623d5c7748c2d1e5d0c96349822907d6089403b8da1064a0fa49df8029017e0a1c8d18854864b34640988d1284fb057c445400d814e0e9425e86a30d521a742c48085001a0f5c2eb83dd0a9e016421d808100a246d45f08405040907260268352801b02140c685d7014e1624298869d097a0e941d783f10a8a0d540068051091a123c0408417083202e42d88e18801b02140bc818d0316029c35486a319fa07247188f571ac63cbc0068e828393029c3519083010a05e40c6869d097a0e94027808101d602e46d086930906468c02789270649049e2468491115634ba053c085030a049c25d80850392123c13e82e70bfe344495e83c107ba3da46b18f951e8e3de47ba80cd001e1c440534337827204fc71c4061809a1c0c03087430f060cda1b5c217043a08348818f988003013469880010e06088488380a31ad50886026822084fb021413e82e7913e13ba13ec5ff0976021417392bd0392123c2468127031611ac1e083e307ba0e1413e845707b632ec7fc819b1bd60dac7ee44579a5641ec0cd8e1106d640ca1edc40b08ad09f609c827d18260f6a22bc21b01a2013469892a70dee1c0c388878b0e860cdc90e8d82870b33e482b819b1bfe40941b5c0dd081221821a9c139053a032a19bc33706a60daa173c085024e05e462a41c9810a05e409381c91a2209ae349840718d107260428127097617fc62a81c9032206640cb8dcb01ba101c20484431aca31341f18860839339ac0c9826b080e36e2093c085030a34d43608457010a063463a817903161a6435384bd0cfa0e14243848d091e049c9e082e72b7e083427783c1090a20c468d8ceb02760722242cd97180e065477643858262341c24486e30a1223642779111124612141e0860104363aec6a28e631c460e124bbc167122912168888923032218047804385870a032a22bc5ff0976021495e869902f234d4360850d174e17e49d984ef07c60f5c1ee843b0b82115c430940100aa12144bb92c9124e0c6a1a3c487091e0d1c70c410f8536043a5f0cbe1189e383a697c12706c934968048fc105963aca62acd1118aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230c393483181ce43623f8c57f2c211e9633f86af0c860bca3c5cfff1ebe0c9c7ea4085810a0c823c1c38b06fe41422d9c5b30e87359472f473b8b8e484234ac69f0d2a1962394c5ad0b6a1882391c19f1ce51c36348869b02924e8a30fcf0103223a92304c61b0ddd16ce0c88eaa8b631b0c1dc860907d516268ff8f028a9f1acc357866925d102661f780988a4f3fcc7f685131e8513162fe9170897b198432f8a16897719fc176408b811602243e244a585720bca248ca710952299a247c65f0cba1984508448b8b5a0a42244c2b529e1121eafb8568861b0c348d74457890e115c289851520b5121e7c28f8b0a223df2242c2171845120e120803088af418c28b906a88371b0c8ad440b8fce1f040f243eb8baa45021d2c5ab0b66188a1c2c5ef08720e944094337800e0d2405786dc85cf3b34a5c8f18855b3afc76a85571d110aae69d8dd9020234f212cc5ef084106de003838b06fe33d20a2c3630eee42ca030c8f512960d3c468405980b216dc17380610976016499e85b70b4e12f419b86ed028a58b430d82ab055a09641498e59273606da19bc0591a42018425d8059267a13bc0c6880280c3016403085b705cf141c209406180020e1400084a7066e0b9c03043db8a12442202cc01700b10e9613c841a81f7140c0ef405980b2143407d83eb00b20e9427880fb07b62554494916b23e223421f4d18927c9016602c962d07d20f6a1f5cb3116861eec55743e980a2013c00e801f02d2004a1edc4bb097a01641a383a487af013c02a8418878f07ec01843a581f600041c2cb79167e2b64a5b8b9c86cb381c0c98f188547237420e40fb81f60d4c07d86c100b212f425d836508aa1424438841302ce16cc1de82a3260a53cc18d8699124d0d9607d8001094e0b9c19b40fb81f6016425e84bb002e58b415582a7055a0d1c65183211cb201441c9435b9c4a2a521a3c2ab055a020207dc0590532000407d8b5101462ad207dc001094e005c03040a3836609548a8405981460d1c884848d0cfa1bb45a485ed29e612f42ea861f0c461a742c692d701f6016467e4347868e000459f8ad9173a52dc1ad8b7881df13bc077434781461b0425e867d0002129c1ad8347066e17b437691090baa123430f86230d3a163496b805929d633f219bcb4f156a0cdc59a435b81460d5628495c2868f028c1a383538dda420a1a3c0a300020b9e25383470cbe489c408881b0dfa5374173835301fe3efc27885a286a7489c40e86ff10224324aa38a2685cf42ec86482e6868f2ba45c48a3b09ee0ad413e42e7959e289c3a689ce802f1f2c00b426b836613f41ad40a3828a005c11080a283bf2024acf88230b36512a0a2c0a305ce05140ef8aaf0f762cc20efc4a703be2ab427e81b306a5077e3dd826b156d051617380a3068e077c5648b7b0cbe38940a285e516ed077e35d84bd0976129c11081de868f129c1a384fd03660d541adc51b0dfa48e21aac4fd094e2b441a9c2550f8e146a1a3c4a709ea08840d9908123022ec455342e7894e0b9c55c8b4316722d4c19bc4f71c0a18ac2d142e7814612ec173832597422b74a5b8b7c85cf129c1738b8d0366197c2f782210b46489c2778b1309e2206c37e851f08464f642de8b83069e56ac7b7856b25720364a0642e7894e0b9c91394e110350b9e25395b085031b2c26286c884ef1984507426b955a13d47128221152a2a64891917283bf11240ef865f244e205c408879f210a119c1a485bd227a3894a9c41df96362b6c4aa85ef1c4a2e6429185e50cda09ac5c985d10b0a077c310843f010109ae2248663069e1734630870d08ce0c344b987a48443204c3518106828b53ec53989570d9218c4336881116ee42ec366875f1399041e2e9950a814b15f41a840a3814a00042538017014502963e58001094e028e051806116a22cfc55a8a8f16690186051865f00c22e2c5bc84fd0b45018622480a52a262b640d98060814b2e7c8408aea81472e745a78ae921022e22036c823175d018655a8ad9244e206c37e851b2b8a13d4567401785ce2ea2007cc2f18ed0006000806104a6003c2db85a7000e0d2492d806d0a5214ac2ff84bb2046005c35380a31992347467f95ef13321434ac7886704b2123c6508bcd2c0a30a41e482cb14b1028e0bc951909dd01b62ff86ef002f191c31f84bb097a041c4cc400f800203a41d080610bfe001c1a485a7001e09642dd400f8002018412985ff097a03a41d086470ca6005c28695c9121a1864295852f27661fc463e90730782001c1a4864d030a05e40c5818d064a385c0a2873b00da020c1c58221014602940ea8711001e3192110cbc1176e2ecc5dd817b1779005e000806104a634d400b406d844231da00bc619000e0d24b0c86190a5214ac31f801700da0154b0d895c849737dc7834107809e32d2030c061020e4ecc2ff86ef0002092c20a840f04d605e46918d4c84d70004125962d020e17fc9d986ef00c21054207848d1a9a468c63d424b80c2123408393b30bfe1bbc000962d19dd018608393b30bfe1bbc0308179205d018608393b30bfe1bbc000962d0d262e9c1258107276617fc377800100c2123c13585fd082e0ebc277902e84d7036cb169363055e02fc12d81df00520eec83e945f0526063a125c10727660004b1685ff0dde0d92083c0012c5a01842ff8107091a) (ReplayFast.packedGroup 6 0x3e00580050d46003c295852d00b20694004800718f234246488c1118a2333410a843326fd003e00580050d464ca2005c179000a002c1d0805902ad002e00286a9044e1a9c295852d00b20694610818d2c26235463e8007007631e46848c1118a22f5c09c8634800b002c0b880048017003c002800b178a001c1a485a702f201849a1400f800a002c0bc8bc5000e0d242d3800f00c3229cb0583a300ee3562007c007069223841f68060800b002c5e28005001e14ac294960b066e121a007c00f000a085c70f4011a35a30c2007c00b178a16e42d3934104ca00149a18187189900265f4886717cd00160c5800b178a18fc32386af0b72169c00288a70c320f4c1148264800b18fc323800b0d5e2f1400383490b6e194c32a85a7052644c40c69341000a142c1bf4005801605040038c350e920024007801118ce32d40024011800e0d24115935326de04349a5937f0e4a1c4c9b04009801600440488c3511c2001c1a48c3d064e2ff4663934b08c600221bfc6170ddd08ae3a488e1000e0d249a9936f0012118c62095fa8017002c0b8800b042e062c0054217a0fa30a2086cc8b0a2e3222005c43506fe04340058c490d4a05d410b8227800e0d2432386530c9a14a431f822700bd085e00383490b6e169c1fa86a5179603a411586090c360abc83988c304ce0df41ca8fbf1842101c6468bcd1a3a2fb410b8718886b34841bfc179021b043470f8c6f021a3484352818f04be075400383490a5234346058c4b196634741c4846301e2323caf788f92aad04360058c49000e0d24294852b031a316430c825311aa3e5c63e861b0c1210d41e0810d06fe32d4b0b9625168904361158055021a32e49d9437f83aa001c01d834918420dfc3818b230e4258745d98495176d10d632386530caa18fc277850b226102465fd800680232fd4003400b800e0d24470800b07da4d0c00880619982001c2948061012203b43f78d0c80233134005c00b000e0d242db85a70022340c0bb83f110150dde00383490b6e169c14940118016001c1a485b70a52169c297852d02ee0fc4030890109dd002e005933718b208ac0c6800f00221f5c9b9401184a61a9446a8c7d11c23124003803b002230643819107000e4d7c9ac8c44801f4dd45dc400b997e1a9462c829911c2312400383490b6e14a42d38253031a496c5fc800b11aa2ef40308c7d00960ddc235800f24de316a007c8e117f2001c01d8c490e06441c1a485290a561a3c0078083086a5874454938b24da2e3c2c18b9298b306345e54c3583aa319c06a8c58979716e42d3934d04c90dfe1bf8006886b2384003803b0e0610d48838cfb27162f2a3f7c7ef18152fd66358bf526a230d25fdccb127b62fea640c5b904c91d26654960d042632020a0c1410e9231aa005c8e1000e31ac633800b17e92fa6026804717d123860038387071233ea46ac6470c9a014c43388d511c131269b3936897f3001c0ea8c9b18d6319c005c00b17712ef60038bbd193e32740058bf886ef001c01d8703297e441c67d8c4906ee2f2a660c0071a1a33fc605800b179932fe0c680071a2a0e240038d151a1230440058bd69973191c32687d7196e238265ac00706924cfa62dc00719aa2ffc9a88c3e985331bc625819118510f4e1f283d28283050c0a08c5a995358346544c198096012460c4c8f8436084c9a68c8e92a717f44a94caf80d601942214c1d806a354a103c0ff0a5614bc1038c1c874b0e94aaa4279881e17bc20382790c4532b68d28cac925324a46724cada2b2143a653c5ef0b8232961fd8622994322ac78b4c93804e00740128243123d18463088d4c906b37e441a8f64990f190c98c955886ff0dfc1c48cf2989f31843008c4e98ef00040194c73817e0e4a634d31723813196094812b0056040c97b4855850e21522d6c5ad2395318e2f7940b0c45253e2af9610913b227409f8ce6913b3d4409d8e2a84c722744a7425184a2098c2e04c0d981a1dca47ec49d00aa23f262fc29b18bd23ae72888eb20d5318682d8e4b08c640ea627ce5320da118c8234c4d800e302c62593511a192ed62888f40929f2ed44a781371c250e2e6278c4d20be0e2c81c4c5598aa3dec1c48f6a98ab0e341c38f6c989f0e3462746e78dce337c7a7813b027e38a2627c387071e410a626c389072240f2217c38d085e467c6184c438afa0622619c6712362450a47bc24111ed30c61c684b697e301dc5f8488989e610a444447f588521fd2617d09918011fd63fa851c985b0fa43af4c278ada2e0a2e8c5d12b190966027805504b130962b68bde984700bc1bd45838bbe07221e3c68929a64e441ba83c68b03557ca7243718bea0dc42c094bc83eb19ec2c181f4982708dc6a54c0fa8c2318a603c6bf056a199c8614c038ad60d425f9c3b92b1d192e32586ae97c319843c8426d877e0ef413680309783111c24444ff856a13fa5ddc66119a109de32f82768913199c2444ba9a6661b625a4c5cb28592846a2182fb255925ce023871883eb07d49c849318c3a55521b5c93106d63e941098fce8b6716cc7b1495d8e463b724a7c89d176a38a2494c20f04323ed2486c03511eb017438148d99dc24d7c6ae436b84360daa468ca6525a9230e95f8a65198a110a30fc61f1eb916262c48f5e915732bc774489f9ac6145c6c5488b80a20524457812a90e3)) (q (ReplayFast.packedGroup 6 0x214e1fa812c908b0f041a493b907960e9c3c3c4210f0e105a0a8c1510ebd006e00d8aae90831bb43f9401b941e2c845a090f5102250b44de88411686214c15a83630eee09dc8ee86790036545c0ca83191089214e598815f16421eb48c4881d21ea2d02422d0b314c121068429443227a454c53088411679006e590801b168614e484b87bb137a05645988ba70d860ee4594915310461bec29b84c51675006e00d8b210a163014598401b964221147df8a61056e214c59d865d23ba05640af8b31174e410400d8b2890a7298415b86c1164213141dc82771b1e2cc2422cb21137a50b45074785a176057c5608784908341fc1bc8b2890732abc2248ac8901b1974a9a4801a9622e6a3f7c2b50bc20beca218bf718661dd4a4b477382be11242819232878f534c02a83c6863b19843648671102e204440e875d210a1bfc91d87d5033242ca138c4fd04aa0d8c40888232139043e57f8271161227fc5838a9b021e0ad40d981451c0a294ca7c8afc85fb0c64a8b427193fe2c1c3308aff1536043c15a87ef1d460d8c336882316061b3460a8b04821f2a6c583810f160226cc2e5942d13fd043e583810f153626cc465867f0cd209c414d8b050f0227fc58482bf0cda1b6c581427185fa09c417c93a513fd0bf62b5858515662c12138c669046e1dcc17e8b090a72171c58282710e9a27fa138c5e90eda4624885882b227a09c418e8b0285fb232c3c080331609043e54d89b3046e232446588c714a60adc88c876d231242ec88587a310561dd44008b01228a2c243c08b050536178c2e392df021e55ec60993eb0c0e0bf409f80c527a9200652989b3286e2a6a3f7ca5317ca2c1a3c8c4a90f0719bc4d4477b856a198492792948e931a249c844838486120a1eac3df07aa0f62239c47508e640423a1d1f7177d1cbe92394b50eb62a7437d91388e4743443c8815f15551c8646e95a700611c66334857d0bb2422a389cafd2b562d5a386d5ab17051326281951302be0eac31784c88e1302a403847078a061c1c7d3403d82be197c15a8329007a20442d094a28e0f1f0441495948dbb274414d8b88800b001442a4279800a09e234ac00519251a3e0028cac8c2300143084659800a329a128c00504a116c600285b08cab001434a4653800a4e82042c00501091936002870c848b00141224385800a0e1212ec00504b9106e002841a87d700141f5464b800a4c3a155c0050555191e00293a28c870014430463f800a3532102c005040918d600287088c4700146654283800a0a0a30dc0051089186600288568b83001442945bb800a1cba124c00504910b8600282e08b73001445b45b7800a249a2d9c005293116be00295728b4f0014a074587800a53aa2c1c00521f914be002891e8a5b0014979452b800a53da294c00527dd13ae00292c8892b0014a484485800a50c221ac00527e910ce00288408213001408442dd800a0b721fac00525950f9e00283e687db001440640fd800a03f21f2c00522090f6600285c087a7001432c43c9824a23f21dec56b05f2481a1d0c5d3260d0e068648ab8854717e4151437f8be2501a198c029005e0ef4403424b84960cc21bbc97722610cde1dc948c86632dcc2808b8c86470a6c198428b8bc24794416424b8a06552a113c2270457376c0cd81991b61089e2c38f86842f0ee4a60421588c2004c65b811105ea30da103c2e92a820c820dbc5b3036e1d0c4ae400d840e08540068edc842b06540cd8dc0840f092c7b141d985160c820eac6430c95074e2f48c2c837b24c420c405f8d86017a0dbc1950e45069627d91fa816b192405a418787121e0a0abc3810ef5050634283d8826f17240ec410d8cee2002065c137179102463318bea80bf13b441c400f807206f2005c14725a9001e579917715e90016003886d0009001e00380591cd20012003c0050c8e18fc005800710621ac2003c0050016039c00383490b4e0e8c39f960b030a06042dd400b800a05f4005800f000a0614003834907da094c29481811a1a347467f8bcd181657bc1e4846315e5003e005863f0c8e003c35781d3000a01f48c6400f80164a0c002400b8b72169c00786470c7e1ac4113800a801f4d042dc85a7001709940c080048013142c3774005800e0d24005810d01220434295852d000a01640d2800f0012094c005818700be1a9c3518323036e05c40038c6f19fe332468b8bcd189604fc1e480ca821b002c295852d000a01640d2800f0012094c003803b00be1a9c3518c6f191a227468e81d5090a17fc63b86ee8123061c36e400f800a003c02fc00b1a41003e35393310017062c00286470c7e002c00783a100b2017c30c80e90d5a0c8c30d83e502f24aecae984bf055e052c66d405f800a016408686a301224aec00383490c8e194c32685290c7e017a086c00b2651003e00383490b6e194c2d381790282003c285837680c306cc59f400f80160184323863f001e1ab400286ef02f2063408682532c062ffc64b8c83187e05ec65e410d8e0e2662030c0050c8e18fc005800f0d5a016400383490b5e16dc32985290b4e18840bc80610122440c086814189d60a4a086c005006616bc2dc86550dc64a141478a79040d02462d3818d190101862d385af001e1884323863f001657ca007c0050d4601840bc800e80c316bc29485a70a56094c11486232bd5) (ReplayFast.packedGroup 6 0x19400f802300d6110c95e869507ba13c4ae9845f01861b0400f80210cf22efc33486e903aa0b7415e40c3aba602cc032806b08860f0402a805300d2163c0dd80c312a21e1c7e4896c8187574c061894d122604d44a540c38b8e013c07c805500a60144061891711da243c156819d221d030e02780f90166108c02a805112be00d406193d10e22061c49688fb12de42ba0c3c05500a601441e182ad1f9210640c38571282106eeae9805500a625544b88921120612a47e441358ada1062076c1bd1102260c059842300ca01ac3308135037625d4076844312fa0f74a9a85c70bbe20643d186030ad6175a076c13501da02cc10884ef07ba175a108c585026906ee02a8053037615eca9f41bb81660194035844307ba0f8c621413581da260c059842312d2172c29b88190f46342c474916b12fa553c3fa40d3826a034a076c983016606ec21c88e901da141c49284f112b2108c4859591227106f602780b300ce014496a95dc837703b428380b300ca01ac22184ed124a256448584a92ba641ba076c3b912b202cc032806b04b2110c48587cb124a574c47040b38dbe13440de80b301da06ec431804f00ce015402980511bc2254c5f7918d188d06ee02a804f042237840dd86df0ffd08460dd84d1037a1b7c05980ed10a2213441d8a8f10bd06ee26881bd0dbe02cc0dd80ed00aa013c8f7883f077250220ddc4d1037a1b7c05980ed00aa013c1dc940903762142059c97912fa019c0328053009e01441eb84f1016644ec283896d037224d48b9821119f902ce1eb806700ca013c02881b90166229c28746df89a2019c03281b9003e0074027805107ae142c0b48cfc88330154029805120b23f2423a82ac82df05bc81741bd80aa013c0de84f1083106f626886df009e0154aaa83b9037a15ac8b58585118e45ac027805509a217bc43e83d700ce01448c6876d1016577236fd16b00aa1b1c268804f037a55542b5858507721b7a402d1730dae19bc48b46df91921b7c46b88cd2196231236fc8cb224647c48b988fa89a30f5c36f86ef100a015402780b309a25552402d16b0ffd1b7e1eb86df0dc6019c03281b9009e01441c98ea9101601540278daa8fff13bc05947f580aa014c4ba85f524191e1e48d84a911fd04c602a804f00a204c23b6c04f00a21bb467e40ed8bfe01940348267053603b2099c2db26024724099831e89c70ee4271816f2081175e2eb81888eaf51cc0cd81991b591d1e7b38f0b032a40c2392c5111fe518ae85287868a2b14545da462786c2108cac74273853609ca2d8c3af0b610e9e6009119060909ce2e386bf0bc608dc13983290c4e18ac0a8875f01621db43d187c529ca0e9c8944273846e178c35f88191022442c3d190bb04e65394a6680b1084651f2382c0b10ca91c062ed824107b11a56027805507ae57646574655884625222d8c5db07b116062ed83d9048623da2a1c679246a00cc3584517a52a2632259c5810e99126633394ce8927108c1fa448d8dc64182217c5e925f910562ea86c30d2a16c21fac4fd24b10e0e285910885d720f41b995210da50b7e27694ee85af0b7435742cb8b92178c14d87f4855f1db4413927a84230564380420f82be080e27b90cf0ffe1f0440241979ee237f40cb8eb683e33d747108ea483d3086410e860483cf3ab40ce8df8837710a43ab414f9ece3664785413f9e7a379c0c98eec82671a0c1fa412d8b9e21ba07cc0f900a233f40bc8e0a81f3061470540ed855e00b2069c20f0596239a01fc38d02861c12016c02d007e3d1a062c059097d023e1cc894f0abe308a01fc1851fed00b601681ad007e079a016c8bf036604fc7f8808f08d6125c7f1907d1c7a00dc0628383009a04cc01693c6818b034c0628feb080e37aa016c13f011e12640168fd1125208744a08ffb0a861aba016c08f092600b465d91c905be0b5c7da82110caa3fea047c08f1fd6101c076408f805a04a4096813f011e00a401780ed1fe2145c0698149273e38f401b807500f604cc0d6840f017e17f4208907f01f2080c0f440f99fc6013483f82671fe20e341648cbb1f6a24a43828d9f0e8e17fc0f88dcf22e24c8a047cfdd027e3fc41c680d3005a04a40a4939f1c7a00dc03a812d0592014409982e91f6a24a4025870509721d1c388808f01db37ac0c9848c811f03b404780931ae24d7c77b40ed817e00c413381ba805b04fc7f88133005a009407680f902023bdc0c98deb1fba239420a840708223fac7f18517009a053c93784b302560bac21744b39c7a3fc465d807d00ea02fc144828712524e34417956c885f03e40168cbb07ea006cab68669277e1aca0a7cff1071a03e471e80ed005a32ec235849909660fd4ab6842f0cd2588a09fc133027e22fc7ee8fd127124df44278ef701f20ba40c98e3d125237ac01b8cbb082a101c208840f1fd63f8c0a7872526fe08147cf48e581a6101c7f548bf9ff20654246c03f1ded04fe7ee926f28e2123477b81951ff104ce09f813302723f4474a8e3d01f250a2117c22f117d11ce239900e91c313ec8c248d58b9e123c19448cb925624b447895a922e523264b28903127a21a447248c791d2242c4a2886912d122de762901505963f1a454d18b0349229e2698cfc913b0a9c36084850dda44242f68ca490cf29bc072961490c32e8c323485792f654d242ac0511c39))) (q (q (ReplayFast.packedGroup 6 0x30c1e08259148a2b24567811d036610a474188d11d8d096606186790d7a11340ef87bf212a291c08e87bd08fe090e90489f283bf19e456c8a4b0fce04743de847f21a22ba20eac4a700662b645258ac3159e220c8d587e6821b29344fc810d15a104965228a4106662922049c093135e04944d089ad134a06cc43a899e824b267c04989af03aa1be454a85e50cda04920eac093135e268c28181df135904961ac89ac81271b0433c8093134617e44d281d5276614344d6831b09ee06cc4cf880923e246043e4899d094e45341d785b1003a090c380849f0846049412c41d589e607544d544f38186269c3768093134626944d084f30bf21b044cf84a9066626742e9825d875e0e1440991630a4a097440140938a1644244d5809303ab26844d289ad0366267c080d59315cd024e33c86c10a1211541ed89ab0bf21be4a8b908320822a544d689a505d60c6c0d98985252a206440d88370dfa267c080849f094e1a6428f810901da2284211809303a904060808653054619a42d889a72af226722b2c07b00fa4b142b2458186423d9a2abc4f108fa315a170c63b27bd00361c9800d26f60b822a4c5fd17b514be331913308cd14660d988888a2b299422b4507962610a45be44d1885213dc8a684ad8f720592241d09303c9017602e87b286631eec1a34007800e2be20a2c67b0e31001e0038af900360d4c2e385ff153225fc4d88145180a0cc20a2ca9906a625fc4d881b313fa0514a7c8a5087c30374321435387c20d4c4d88af713fa2a643a69189103a2be429b848287c30f841a989b115f62bd42f3866d223e208c37d89fd24022be21a9caf915ee0d4c20cc23f08350d4e4fe84ad14a219841a98aef07c22bd42918418895b12b4003cafb000e2a62256c84115ed120e0618af286a7120c57d835315ed120e54c800715f10f861f08af6883304341a344159d4e3b2c76443e187c22bec3768af90d8e4ee42de8af30afe2a644fe85cb285a251c4d843e195f21b1c9dc85bd15e6172c32e801b1c4a043c33784f92429001e1f08823227a2bd40038af7082a1064579400787c2208c89e8af50fee001c9f59121285626c43378a51219a043a1bbc1e5175e1f04411909906ed001e2418af50cda001c57b912110461bec4fe929515f1001e2418415000e2be2241c4ad15e6120c57b8af9083322942e5853908322942241c4ad15e615ac2e28af9114a14e42418a50895b15ac57c841515ee19ec2e385390e32120e7ad89b088331b344d84415882a208c89e8af50cf619a436d441595f20f861b189fc86ef544c31b9202868f0ddc1a38b3887af06cc19683630eed0dde1bb8b35141a2cdc55686ed01862ccc2e5942d13761fcc1e14377966e2ab42ff83768787018c2ea889d06350dde4bf8331137506f62d681bd2bcd0d1e1a38aac8663006c0d9801b166a08fc36085fb0b620cc440e86ff0b8e0ddc3b884f11f7e297c8598a0c86ef10a42758af086630cc459b4347966e006c1388a0c8663490457842bd80b2052c31a42ad856a074a07ec0fd2851007600e85808557007420a42a3803a120a12cc01d0e41084600e837683f3007419841d5803a0a8a0dec01d0e7d06ee00e8e3e830f00741554169803a0d1a09ac01d0b7d04c600e854881f3007449c40ed803a16da061c01d0f0102ce00e852e8157007448c408b803a2452040c01d1221017e00e805e80d700744804069803a22ba033c01d11b9019600e8806806300740184055803a0202029ccf11fc901466788fe8809f007489d923506f20a240fc86a3093611646384045895a06d428d40239e8a145479f401f8b8a553a00ed5d1003a2554059806712e24b54029401d808a007400f8873063a223200fc06701664b5402a8045003a008c36880b3009e014418e8cfd00a61bbc00f889280ab019c05992d5003a008c368804f00a233f402986ef003e21e2022c0b300aa011454a806725aa22b4029c01d00461b440598053009e014467e813103661bbc30a8dbd0aae39b46e6819d1dad011602a801d0166108c022887310f217941fa40458cc20ad4022866d1d45015602a80530bea505a022c2711299008e03380650372008c2788159003a1b4402a804f00a201142698ea9063e0c8483f806909e200740598423036614743e38507210a2012034c01d115a425c4aa404580ce0194034806b1cb1008e027805110da00860bc806e803b011400e8959004202cc028806b18ba022c4a28023195e23a430a898317ba249433e8e0312160624458896880470114011805910a9008e00e80b30872022c4a287f512b2249427980228117011400e89590166019403593fb0772242c49295d304b212a422184ed09f641aa022c01d016601144c184f112b2108c8ba916b11d2173c37d86ca808b02cc00e87f509e22564032806b0886008e4c1801d12fa177c05984230b8e03b401189690186553a011c5c70d720f042ef8523003a20cc059842300aa014c0228023009e175c48583e107ba2b9c4b588191036022c3d186fd0c0e180c28c80ab0ade15c4258929081db00744be85c70166108c2b5860301871fdc37d8ae71215007e02a80530c2a54fa00ec0210dda019c0328055003e007402780510d2a1b4c371816903720e4a010c0ed037a02cc02a804f0da6008421c84ee8043015402786d3210617e40de85f30166) (ReplayFast.packedGroup 6 0xad43d840f38ba614c451a83c115da2b744fd88bd1182172c19481b3103220748c095ad106e1bfc25884af065e17fc14c80d50c4211042b581d1287d033e153823f2a5502860508aeb15da171407980cf014214c402b929510321e8c049919500322164a72856b0846293c54a85db015e31a4a6940f38142015c2758add0dde348c0c281b318f5033e4fd80a18a62022451a80a10b9652b2050c08900ae2eb40af80a109d61bbc62981791a4502860af8449014228f44f082b524461dbc3e084c7174102862e2815f15c628c45cf8ba10b8a00f2044cb531572285c2e582b50cca363a02ec2fb2991015e02b805d1571015e04481d500ba2bb402b88bd118204b2044caa900bb015c0ea866500ba14cc079881104ba03cc40887a10f2a015c02e853503aa07442998039056a199429883ab11aa2d4c2249249027a119c1e580cf07222604381910726be0284044941a81e7015c02e853503aa073c29980390a62453c07983ab022624240df8b5311aa2f843d7881902c2058c22882c2837f044c48481d500ae017407990bb0a6a073c2998039056a199429885210d7a09640df870b08a2114c2618b5307560ad446a8315103208f4161c7970dea0f2c1e88711019e02820dfc9090756453c3178b5311aa132c40c816102c61e5c1e583d1071e033c0df935e84b3044c48481d500ae017407983ab229e14d40e7853300720ad433285310a421af42268b530e16235423c84cb10320cec0b081630f2e1bd41e583d10e22033c9af41bf8e221dfc37a833b0aaa0db2089c1d500ae017482980f395f614cc12c405d83aa044c2cb805d04b22bea02ec1bf229e044c11d823d0b42165c0ea82b50cca14c402e8909120a2d4c46a8819102e20dc3ac853d058e0b0c1a5813b012203cc07884ca812300549b2405d8a421af4224834f012221fc90c888707661c2c29787db08e21e643d383cb027a033c02e8c308227044c22480070b9a0754a6a8b528227075415a86650a421af40df81130e1506fe29887d3102206fc90c88d516a506fe3078b2682270754199914f0cd6015c29086bd075617343f585530226539c5a941138b9a1af429083ab0fd617740ea914f056a015c2b586650a62235426582231032205c0b08163106e1d6490c853d058e0b0c4848b4d069604ec08985630e3e078c0df86f086672bec59382d18b9600f2158c34d0de104b61a785cd07561994194812d1032205c41b87970f3e48641e893f3027a0744043838f019e46e212ec329164d096601e8b2684871404266405783aa199402b80070b9a2d4c19483811021015e02b81d5164e172c01e8aa880af11241d5889110d20754332805704721f4c3ed841f071a14443d3914f28ca021c12c87b7027a090a12cc0cf183d090e28084b6827b11241a78897027a119a0efc537147907565058a17146222c451e41c38a0613f45bc4125875e43dc1ec40df95d244242858adb15a207548418ae90bda1b0406f8aa72aee097206fc1d521062b1457480c315be1f9c3de879f234e2ada052d14903c9013e06f81c31f7e29340278ac50cee090c092811d03661ea455b404f81be04940e186830bf61bac12180a504b2013c54a81df085217241d5914d0f9a1e5c3d183cb2a9e2f7c1a48c0315bd096606f81d50149090e0e180df024a13ec56284f703bf570c56841c381be02940e181d58dda2ba20e1c50b01be2b440e1850d1589070e28c812595b6037e1e080a5024a037c55e81d504ee1a0c2fd86eb1f7e291c35c804f152a006c89c8819102e461c0e184450485070e5238a950cea442456c85df0a46077c35186990b72160c158836106e646bc2ac88390ada423c56a806b0386515a0efd10915b2177ca6f8361277215642b5856d06a22b520eac12501be143455e4125814a1bb409284f703aa10a4ae28ace83ab04940d980df09e23efc0ea8ac314861f3c4f741d5824a029427886790bf655d42e7804f152a1b2c40c87a30f2e13dc27885cf108a07545678bdf2a9e15ac1a88aca83ab13c4ae1412581be0494285850d15862aec21481c5a29a57543e441259f7e173c0d9812524821dc440e84290dfe42cc4fb41258b9e292c086c4290ee1037e06f8bdd0bf61b04086913911de0d1c55883b922e1043605286ed01be206c37e810d15ae2ad2086c81b0dfa037c21481b309f6147206fc10d09e2037a086c125021a2b22092d1f10035043628580df80363efc89c8a47102e19dc08e875d247627ca052c0a50bf6434c285908301be2aec55f8abd158a22c455540df814a17ec869850b0fe60f040928a4515922b2c08e81b30a42037c32d810d13e21cbc1a340dfa10619e43f985fb0d820f044298e8314de037c03c80bb01ce071446941258fe619e42fd90d309e2142c0ea8125014a146456a8b69003507561e0859903a9049684185fb21a613c43f981df024a19e43608853089a23cc3558963152a162c99382f90ce630ac0a99155066604741ac82b305a209643ad4359836627ca199c1b3148d0496253844d014a17ec869850b09e21fcc09288830f56096689787ae83ab196c868810c814b17ec869850b210619e437484f10fe61b041e080c30cd2214c05281d50d5615f41cf853f214a161c0028cfd11a25164a0440a586a215ac0528a950cf21b043348853018609645618abd036610a46618bde84b3)) (q (ReplayFast.packedGroup 6 0xb4c36182dd08b61174151807100d6135c0b684e10396081437081d900dd01c605482d9060e1f5c34d869105a616cc35286c305ba116c35380fd006a01e43938d19015a11741518309283e47dc69884e7030a1354131801308c2042465180dd02220e2c10d80cd010600c40e582050dc2076201ac69b0d860b7416982d9060e0c24034837d0372116c22e82a3006a133c26e809d1a1e063a01ac6a704c6116c22e82a30d861a9401a809d0396098412f818f09c208143708495064100d622d845d054605e40c6801308c20e04088821b0212035c01a80cd010600c405f81cb04c201c206bc04b0092035c70081951cb504266698109032a0552084cd4903223542066c0cd237102a634d86910d861a9c07e86a517e24afc1a281090cae115422e864d0546054c4ad93a9061646f409e80a9279e49e468c8209013a01ac0eb8185031a133c0a4811104c654ac230831b1186099c1c58c750eaa1c0c17a8601220e23620a9c69b0d220d14084845d05461b0c22a864d0cae054c1ab806b09ae138426e847108364e0c3774471863e1b8418d820503960a24037435782a61b0c08484550c9a1a6c3488345257e03f43528149063e0c6c37686e30a56230c00982890e4e0cda0a4c6c3072606dc20784cf031e4e04128410997e21a6c34886c30d4a192c64a835702a60524084847108e60e4c0db850b080e0dfc3774473aa120c7a084cc95068a1b0c0848179263a0a8c23984752b160c7a23ad01b04b61252239c1790292054c5f8831b017e3aa21abc6a50d361a4495f86c30c960d5c6438c95068a2fc42d793a9237a0ee4a8d8473021205d4151952b001111cea8d84e9030a0634238823f019e099437786e31a8511c618d8c7284db1b0c11f826d0c7e0a3a045c2b92a36059c04084d901150d5e1a286c3279e0d5c9cc810923a90496308952a8153256c9d481ca813b116c22e82a300d6049401880a9031e212c04e446787c6230a1a2c6c308b61e6a148c3210be208fc14882d9063d04961a2845d0249114e78e90770342382a228c587002511060fb84a48843107c5d084fb16e5107e27e850516c910663f086b0812f190490386ed093a115468280970bf2106427786b508ad106604b801c881713dc3f140538606521a028c6712475008e01180510a26014a204c77d0dad0fde205834687e30134024848087df0b0c54f43df8bf216c21edcfe70e4a3fb2038c3b900e10c360d9830c87934ee462143bf8ada08e43e8801e876b003c2ad43b382be302216bc2d7063d0e7ea3b900a80cb06bc181832c805748fc9cf818e804b00ac012810900c90b5e33f82d6862f0c5c8c8930a871f199c8e9435f82be13fa186c2b7089a14040af92330e664282161c04f012509167a48ef9032637b2117c22f201e3a7c2378e96833709146df8efd03363b6a122c2451ba206546f74245832606847a9421d833e06846d942039df63a7480e41998bfe4a92028c0511e8905560cc8d4080e30914038825c829b3c2478086011dd904be4139120824b0efc01840f5951629fc07a814d14ea04bc536812507b62a220a6ca4902be080c53f40f581ea2a32097ca6314fe04bc0d98a7f11362a2a097c4fb14fd04960a68125151a04bc2858a74825f04bc545414d94fe2a2c0928a8d0b8e06cc0978a75029a14ac52c84290ee213ec00b8a6c829b0494546867906364e0a097c5c7180a2922092ca8b14fe03d6524812f14b203d4092412f951e29d427687cb14da53bc07f886514c504968808811210a13f454795a12b2a29d44cb8419151103d632f8a6281a745740578e328053148c2f2866d061a1f12002c185071e06740cf80051a6636442038d88800b06146ca8005071e067c0ce818502b2051c0a9814d02aa36440148d2d1a72103c37192cf09d2143c20887e8805305540c28d8d006e01ec0a98185071e01240ce80f5000a108c0978075071a35d46bc8d331b2608741c08d6f1a9e0354936938d0aee14c423185511afe0b0c98b896a800b108c1c7819f033a0614002807d076a4acc1fb8b1f0b5201d403d8d791a66364420780bf07e60fbc0928715051214fc2b24005871e03d40ce8185000a05546c68007071a054c0a6807500f601f469f8d751af234cc01b84631afe0e041af93b91ade15f46c280d5058611d40698d68800b06140a68d3f071e067c0ce81851b2205546c6815300ea01ec03e839f08c635fc6bc8d33179e0d7c1ab853f0052001405f439f9af20e3400d842b110a34cc1c08d75043235ba1c7c185028e351a1c0c70f196e09fc2ea85a686e70ae4a9441a39b8a068c732413b828604ec727436d8e860d7a1acc5a509150d3670d8ef108c63bba19dca1d0a0a28f2199d1cf2a4201e470a42eb8ba60fc20b4c16924fd0b46012802b0d160f22161c28926f10976267806481431b0c050425985d62e9a117c11708e50076327801c844b016497c41ffa46a44ec112837900b2127417485f508420a240ff8687112a01d49bb41df8cf6303204cc3af013107565d280571719074620483e0839f1b0420480dd0f260f7c1f041bf853a23d20b1d3d30fad05862ff8a64827b08bc438412d913236a2089c653063503ce94e93d08143115497d861b0941022618181b50659015e02b80a1087217bc04480f309ee28c45d082d115b903ce22480f302be486c3e0881b03be) (ReplayFast.packedGroup 6 0x205c218879f0f3a1ed425c8047a822011c0d541c59d9e41dc0cf8f1c83832074415909c836f1f0c40e82808347068c90041b5974e05648ed41a3903a1bfcaa341a1aa32056413b91dc833b10a427b81c4832f001c5738a0683131b04275416389d6024a075c0c301d500e601c8c1c82ab058c0a641539bea0684782414d85ce08740d140e381c63b8c6ee81a11f15038e07183648293111c3378505071d04f60808346821317a4084895710221894364413991b64402093c363104649ec8bf909c824b112427b9192821308dc2f486d481233004196823b036a0242081d12f0df60a0207ed26901e3513400d40498d36186a022c14f24aa049a001c4fb0366173c920862d0ee2206440b881110362074212842908561e5c8859187231642ec39886fd0dfe146c022832d065e0864078804908ee2eec07e80028093173c24081ab0c4a18c40238d1f0ebe16843aa897300760f42001c2190092047418287610ec61ce43a9916717a24f2c00183d103de16842cd8313033a09d415040fd8432173c339848107e2047418287630f1e459c5e893cb04460f442bc956081e318a431b846d23b61d7c0d5815d05421c7405b40eb8cc219744fa40d78ada2f7c89388ee81a319bc28286d6815b2a9c0568aa9153e13f40d980d1021e226c00340d1815a2aa427e80d1154a035c8b9835a81af2a9c06b88230df61b2206bc0cf154d03460038aa70cbe02b455495351022421460a8a9e819f197c00340ad953e02b40878aa7036603440678aa481a306cc056810f154e030c55085cb0d9e001a056c355153a143405691091549033e0808006815b2a7c55389eb252a001c40e86ff0366551cabd91c3147e024c087850d1f7d02a607292b6813f1ac400486aa80a728ac5c6805317164a5440b8759103220dc56980eb046e274c11d823d0b2e0ad4330893f128638dc04f80ad01524a1c4518a7d060601645af91dd01e2033c2b5943f17064f9c5c3948b29a2113c04840cf9c6e3d6c06b8b8681532e340298b8b252a20643d180eb0b3a165c11981cd015202b416081cd171a014c5c59295102242ec40b875d15a603ac11b89d3056a15ac51b8b830ada2e1c2fb867b1eb6158c53e81e3222a50f43e740ad971a014c5c59295102e1d6440c87a315a603ac11b89d30b3a165c11982b50cc202d41638a7d039a02b42b58f5b146e309c5c340ad971a02a66d2860505324474283409f971a014c5c59295102e1d6440c87a3106e2b4c075823713a608ec11e859d0b2e08cc15a8661127e250c8ee809f170e02b453e8f5b27ce15ac5c1815b1b4a1814319853b01aa0a6414e8387039a02a416283030dee1bc41a5911d162502a614e8da501aa4a5440e86ff058202a419640ad813e2e1c5c68ad3056a03ac2cb866100a647745c59295103a1bfc40b875d0eb208ec11e82370b3a24fc4a182fb250e02d43e7832b039a03c409c829f053a57845c180a90ae650f2054cda50c660e1c4f282b12aad027e5c68ad3056a03ac2cb866100a647745c59295102e1d7404f8a7d05f61f3c33a949a813f2e34569809f05f20f5c5be409f8cfe2e340298b8b252a206441b809f0dde2e3435786b30cd215aca1f8b82813f19fc5c680eb0b2e014c5c5929510321e8c2ce8233039a0d1c37786af0d6619a42b58b832b561814a638b1280a7027c1a38ad301d608dc4e982fb14fa1b345c38b8d0cc2165c194881710321e5c2d082b529a22d7c05681cd01522c4c02c805329dd02a62ea8b8d251202a45c1837f0312108c97340ad971a2b4c075823713a60bec53e86cd170e0ad433085970652205ca688b5f019e063402c80ac813f2e3433080eb0b2e0ca440b875910321e5c56983630eee0ad48ee85ff046e274c11d823d127e250c195832d11460b140688213039a03c415080cf00861d4404f80af17061bd41d48b1281d72b4c6008b8d0cc2508a06bd26b2915014e5c686610d92205c3ac82b5068e014c40890bb0e9a207437f8b7d0bfe24fc4a181b307ae0c3c197830104660a640578185087210d463a8c6d095e1d52056d4ef015a0d1a05ac2b3296502b65898b7d0cfa06cc5698b8d2272207437f8811217620643cb85cf0bfe02a4196832f05f21ac43348a2b17061fec3d694d52b560d3c0ae85a125ea0f42054cb8d0ad6161438640a1825204ac445810319ae07cc942409d89ee2e7a04ad06f1e3a395407890492a1a0e2425a407181d6371c30081e7029900d63ab819680131b0c348869b01520c241838035001201c404094392586090432585b30c9a02d45e381fb03ee139c0ba816d09c2049475483330ddd01c636186910d3606140bc8211036e11543264009806a02a4184869b0d221b0c35380fd0d4a186c038818502f213b40c684cf001a101c0b5864b05720b5404a800901b6027437785d50e521a3ca9580a12772321a04ec6912a2d0256aa4826d0bf61bba004c0bf012a106c00440718d361b0c30d803501520c2434880fd00e206040ba800d0292103c27440718d361b0c01a80a90d2203f403882d50c96117422d84db013a0a8c0e081252a2e1bba038c69b0d221b0c07e80a9006a186c17b8657015a1a94a8b8070815b05b452d40718d86063c26f86ef0c223aa42038729083500d605483070d361a4436180fd0fae0b6401a80710dc61524190407181520b6418387d70d36)))) (q (q (q (ReplayFast.packedGroup 6 0xd2e8848002868b10d400143418866000a199c5ff07cd0ca62ff92d0862b17fc839430b8bfe492a182c6cd00050bf6712800285ef1f9400142f59c92000a173c5bd0005018e031800285af1f6400142d592ce000a169c81300050aa61548002858f443400142c58af6000a15ec58500050ac62bf8002854f1bb400142818c2e000a13ac615000509ae309800284bb183400142478be2000a111c5ef000508662f580028427175400142078ba6000a0e2c58d0005070e2ff844283470a9c00141a1887e000a0cfc43d0005064e21c800280db13d40364153931e2624254898a8233263c4c9898d033a261a07fce91033e3bca06ac193032a37a2069c8cf20820f641f184ee807f0ebc01f40258d86009204ec4d704b9025e36083de812b1b4462b4061840e0c7a02ed1f10e4501363898b5c807f174c1c24003807e000c1118ab5041e006a001c003044600fc00d81a31425000e01f82230006013407f8a1300ba2d4400d82711569017601f8a130a123efc4df8ab50ff6088a001c003009901662fd863f0231013601f83468007013401f8b5116562ad400d80610d8617e428583b9000613b4135400389f6088c01f83530b9e000c3138770809b00fc5958223156a0414509403f809a00fc27882230cbe1b2440890bb034201640bc809500ba03fc7df8ba70426271a02ec22300ba068c5d38a1a812b016402686c100ba00fc27b84ef159e13ac11189cf0ff6289a02cc05d007e025402682230cbe1b2440890bb0366068404e809702b205c402c95c5222a1eb4a4f8f6101fe0c644c8405982b219e4360805d09ee13c40d98b5b00b217e422b874107364bc456783d504660c4a04bc05d0cf21b0427b84f10446197c364881d0dfe06cc67084e701c60af45ad832d1ec2115c2fc82f908060f8406e849b012e4b3c05f93fd1f7e482c3a0409d809a017401f867909ee13c40d0816d02fa06042738b5b01a601640a6849d08060dbc206947f0139034e01f805d034213c427384f716b605f402680950cf21b040058d05028e0af40a981b90dc201e420e83af013b13c402e8b0f25e231842888574812b00fc278809502da06140e28d0508a5025602e81a1007e13dc026809503663e3c0bc9468812b420c5ad404d80ba00fc27e84f103420274ae18b70807f01740d982230cbe1b2440e86ff007e0cb417c881b0dfa147419780d50432070c28d8423095e12c42538275012a06140bc818d0316091c870846301a6258c650956b1ac61f847bc804d1219034e21186e308ca35847b880d309de4ee45f940d38782507c9da8933236d025613a803f044601740d995b30cbe1b2440e86ff065a0be440d86fd0a3a0cbc06a82190532070c28d8423095e12c425381a102da05f40c080950dc623ac78c8d9105020d049678f3301a651ea140c6e309ca24cc48640958cf2129c1118963052a1acc72a80950cd215ac231854f0c6647545bf427580ba06cc111865f0d92207437f803f065a0be440d86fd0a3a0cbc06a82190a3612bc25884a70dde0a54359856b04ea348c7c7816d02fa060478e8e551b2a118c31982d7121a19a44b042758446017432f86c910361bf40d9851b094e207437f803f065a0be437782950a3a0cbc06a82190532108c25784b1030a05e40c6818b236a22ac44f956b121a0b5c02687e11ef100fe0e1822300ba197c364881b0dfa06cc28d851d007e1bbc7b38185205d00fe111805d0cbe1b2440e86ff03660cbc06a832d043212bc2588811217609b4499892f007e1d945678219074e08dc3aa426d8cf2545a0e1c22300ba06de32f86c910361bf40d9851b0962147440e86ff065e0cb410c80d5036d068602e822300b713ec02d403d82be00f415a85970b2a0c548c8945280bb088c56c805d13b21fec516405d95b2070c1119227102209b440e86ff2176205c3ac865f04ea2d8c284952308aa2a0c98482b72232445439d823302b2068427285ab145a063402e427595b2070c1119227102209b433c94b505fa2a0a136cad921922de20e1cad904462e7c5f28109244e2a0c4ec8811210a42ec93d913d09e22e5c9f38f5b172215aca2095ab02b22c64a0f81c284d71c04040422384462e24574815f04d62d3c90d87c323124b8c51d41a78a1a069a135c223171213dc5ce4223802e088a112c2b5103d088e5ce8223152608945d6826b17122ba40d9868516de2d3c51d95170632277c3a6959b249909ae5b78ae9169e092e2549080844b2e740d98b6f23d62d3a111c2c916de2e7427d80ff16de2e740d9811d0cee1ea45a7421d974210bc5b2417782ee4704277421394361d3456140db81b64ada108c1b315b505be0b78f6684130f8c0e841ff9ac235742888d5e83f3412c45990408117195c045409d838602745c540e789fa549206cc0e701b107de00485bb2b0d0396344856081b3039406c8c6283e713c4820824a834f08941bc913b00b207fc22c849d19da233c1d781a70a2907ae33c831b2a2d02d62b7857106ce07ac2ae409185f6024405a41ef89ea040c54788232bad01b6081806c83cf1904a8d41d98a820f740fc84ee808f207437f881b0dfa20443989085102e1e7c32f81b304d63054ad084fd03b20cb419784b1095e1b5c06a82190c5e0a84a528751008e1d520ecc1b309fa14720dbc4f702061f2428e838d036e1cdc32f922723e2) (ReplayFast.packedGroup 6 0x2c0b68181030a01e420e8949272a093c0f88c990276008445d83db162a3fd2010cd4f010e009a009c0210d360304183802519c6004c0c28154804b07dc425803b04290086a5d82f2800b19e49c185f90d820b64174802506e211f42a1923106ea07d40fd80330c8219a419e81e1000a00bc0108403042a05c40bc84570036313c07e40218042004a017c28300de18fa002cfbf034e0dac0d3816d030205f40c28c3b1b9205ac1c78031029a080c64c8083017204ec0dc8005004e03fc7f9402787160a6c62788430199009633c938305d20b64171909f00461b0401283d30d32127c02093d3005e009c0a040419f7e087c9c182e905b20b8c2fc80750026376469d817502820104719807f2b0901d67df821f05d205fc03a91cf017e01cc0e3407585d20b64171807701ba050469d8214805f3efc2fc93d3028200bc566807525aa06e403c8d7280eb01f41bd8d7d2bb20582012c67927060b6463b92ce8047142c7df83b900460094209867929ea00241dc850b0bf200cc9679509261248fc03a816104f5009633c83b90a16009401981e7013d00962858fbf0cf253d4360845528ce09640b3869901d9008e1dc850b0cf253d434b80250d4615ac0048fbf2a2e17e4360951b0116104c22d80f5082e10741cc83430a4a023c6cd81150afa077c9cf812900ea473c1f680bf283e170c13080831a0a34c437381a1105a20643d193eb0046006c4ea95ab136d008e3738d31036607fc0118c551aae356c06684fb108d068608081b303fe008c62a8d57053621740664101945e276ca198ada81eb0e8c1dc850b0cf253d434b80250d4600242fc86c10546025c1b4816106520f5432381de81af17e433c86c10786068406b81eb0a160ee4a7a9517020208e4351869701ea546c275823f098a081410b83a3070a0f54194855f0a91085e32b83b9042e115c05e82890396027207ac3b9004a15aca9684e30cae116c27584c507b203d410b8337101a02f41cc8343103200c441b9445290108e606b850b0772079c33c83c301ae31dc04f4101803604041e181a101ae07ac28586790a56295ca7a800907721b0426280f52b5615b454081e70a8504060d080d703d614ac52b9139103220dc1dc86c10ad608e426280f481af068406b8a4714e6036ea5b801a81af06841e186c1036604049d980db0636090453b84eb14aa035c41680f51032207433487a30dfe2f7c1968001077909060ce820f045b13ac056410183660404107813d14d104065218101148106865428a4d03420c6c0f593b3045906861e18a4d150a1b041208a7b077213ac26281a1150a297421486f90521068636083c3150a29341208a7b0772092428584eb098a17e40d08a7109f603d452e8a67181e1244551424189a20902124ca85149a19e484194f5045b29c41168a7a848313ac52e422d8496299a113c8211635086e26889b883e340641cf800683a302b415a8caa839f068caa041bda50606f20d0c0331a6901be467806e833f123ca9a4115845a09fc18540e983e251ac3008834818320c401dc03b0d4200ec0bc8692807700ec360831f1a6a067c0d08068807700ec06088310d360b7400480e9002607442ed81c681d300242dd944e8183030401d8257001234d42fc883106360454009827f039e0ff4311828701d24afc21583dd066637220e3c4ef19c1045618d86910d3600242dd81f71bb2026c85e839506f634d434d80090d4a117c0e340e990624cac1208097004e34ec1ee801306321912060c03b04ae1a4434d80090d4a34d42fc883101824c642fc81cf0a8e1142060c54b2bc2153494c85ab081900ee353849d0806100401d86910d36002441880130bb2161a01dc6a7093a1a4412b931708020dbc201946708b21a9491a846b0d36002469a883100260cfc11380350b0e34ec1c8803b04920b641848069190a045407480c104c62f4c10d84632489092618d90b504920a641ac429181ea2a4452e83bf14cd095e153819f034201a418f411184ae101c08886e31a6a0a4212bc40507f61824360863e822320c41c981791d5103a669a88310d821a449c180e90c1607dc08840e98d8203a4212831909d60f72124c8310bf21b049d9850d0266127420183f90c7e182a042c25704921b940424435974213dc5c644338cda155c5bb4419847e0f4219ec33d27261062218ca5d05f62822217ca2905f629ea0dbc4f7036d069e2ff92a881b717fc0d340d98bfe036a054c5ff0151000e06c8002832f17fc0cb40eb81d6000a148c291000510ae2ff846686ff0dfc001417f8bfe05fa212c5ff256906f60de800285d70bac001416982d2000a1c1c3830005073e2ff81ce8837210400143c38786000a206c5ff0c550aae155800285bf0b7c00143f190ce000a1d2c3a500050fae8ab800287cf17fc36e43a18742000a10ac5ff042909e613c800287c7196400143e18ba2000a1efc7f100050f762ff88c287b317fc46843d58bfe121a01fc03f00050f4620d800287530fac00143a7a4fe000a1cbd449000508861108002820f041c001438f8bfe4fda1c6c5ff27090e261cb8002826304c400143878bfe4c8a1c2c5ff0ad1010e021800281f303e4001437d8d8e000a1bcc61d00050d9e8b180028187030c00140b38166000a1b2d54900050d6e296800284d309a400143579006000a1a9c4850005)) (q (ReplayFast.packedGroup 6 0x9e00d8429000d00868628004803b391421a4019808e489a009c321048e068c03082c680170d3c1e540058d82035c002838306960a9c278850d0016037c0758013015a01745648abb00b60d1a009c19305a60d1401f83af0742093485282ea80170d2c278841b01860e0c005801b0026006415a827d139a2d245bd4019931e28bc91b8a20802727545c9923716e9002e0d9834b0a1a106c15383830bf219e4360821304f2002c00c80130ad60de431f83a680330bdc10982d700d239a49e9874f0d661e9415883df21f234ec1d488cf04dd004e15382f704260b5c034834b09e2106c0618063070617e43608f5721ca1a747c480131a76061c1ef87a480271b0410982790a1a13c41c18cfd1dd24e7c174815f1c6237941a3817b09523e3c871804d119e0214169400b90c20fc42c38cfc800b035c2fc8023000a15ac00580c92aea4ecc35184f1003200740108027002628a4559898c8027083c009402783660ad4717802b1c0a009a015c9d10b8e00aa010c56b00160324351801d036617e4aba84f12766008c36080210b8e083c275823f005a198494a836310221ddc3ee90bb065e300414c859d051a0a3c09c8b0d03c65804087402d8b8e043450040218ad6002c06486a3003a4ecc0118021002628a2010c00b0cf21b0406486a50d2e0f941b980670ad61a8c00e81b30bf255d42788023004213ac2628b11085218fc02c828d080e02ec1c381b91c4d00860af878525c61dd43b7832f0e6a0a640d480b1285d00760d993b300461b0400e8ad1158a222405684eb0366024c14d802d1ebe069c7ea401d836600e4360804f0459006606b8005001619e436080c90d4a1a5c1f285f92aea13c49d9856b004600744f98adb005e006427583ee803b00342e3801d1566008200ec373003a036c510401d80ce099c2e3866123be43d41b1815902be056c0ae881910221f743fb8b55106e42ec60082330b3a1314384917d16ea00c45bb853b066a19cc1da400d945e2dec5b292e3089a1dbc3e082430b42165411384eb0201002e2b580230bf20c64005800d0dc60074017803b13b628bc08085e305361d2c15a85c90b2205443828b1a8077171c1398020805f024c4f9801915b50076011856b0632002c00686e30366007401780398126317c9f5402f8b8e17e4139820f131a00ae33090f5102242ec60082330b3a025c09c89b4803b06cc011856b0632002c00686970dc617e433c86c1003a009427b84d1005600bc4dc8e2f141100be012815f142a4b8c717876f0e6a176c05781a90b0e03cc6a8402b82be134427b81b324361f0c8a7873723121f1c0d487ad229a02c432a8a08803b06cc011856b0632002c00686970dc61a8c2fc86790d822b4404984f7053600ac0168ac5059602b41d7801d0226127a016c4a9156d00ae7c381a71fdd00368418235006613c44b1865b0cd20032009ca1d04962852006c00d0036004ca9a88190f464fac04994b7139900360d9800d004e2b7c04985c518be5172013c1b3004a1e143ba957b1392092c4e0402587ce274435b8a28801b06cca9a88190f464fac049820f027a270a005c31900460be416d86a5210608d4278800b004a06cc006832d005a1ddc14d86fb0206145a012c0130b8e00b414d80930043263c4e6815f0cc2477a009cb65145e2b6c1128b7a801b06cc016829b07ce024c1d9899280171a9434f86a90bf219e436080d9015218fc1d7809b01dd001606b80230bf21b04002850d0066002c06486b30fe649bc00680d9015218fc46795dc801b49bc0068013004213bc1054021887610dc03440139b6a05e46b6400d906206146b6400b81ae00142868033004617e433c86c10dc6002c024869b00260034418884b02da01c2006c69b06120124088800d03ee03a2006d1130c3e00342c4829f053a1804208840f0c32248c128803919d23a040658f76802718fc941840f01360e4a005c0050dc6143401980230bf219e436094bb05e241f4005863f04b6212446781871c3d002e33c80050a1a00cca5d86e305de1ac4334910305e21b0483e836b002634143a7800b02da06040c2942f00f234dc04c836d03e23f5c64c813b0041004e0118679000a143401994bb05de1ac4334910305e21b0483e85f90f16004c01584eb0bb6061c012807f00ee01ec0508245027e0c9c14d8c3902a5009671985f90d8200940908026805713bc2b3402789d61c0403983c70401009628686790d8200ac27784eb0bb6319491883ff18d1004e0c68566800b00143a48fbf0bf21b0463b8013033218fc12d8253075e0edc1dd8529062a02ac6be82d10269004e63b80050e923efc33c909f2706008c2fc86c100260b6c17292cf0d6208345df907d005e00940138231040a098412f88cf030e063a017c67927061b046cd8d052b12063c27788cf0bb60824ac787e10525009e36086790bf2008c9c1909f000a31dc00982e505b64b3c83e86b10cb62efc10687491f7e00940138159030e05e42e193a70bb61f84017852701e100be14d80930232477c1f3821b13b5009e83e8c771f7e17e4360802701c613bc46780d303b210ec21b820504660154091802f0536024c01d815f068e27344e1805b07cd00ee14d83130ede46243e0881d033e0f9c4e089db09ee486a017cddf036603541a6801a804f17e420e88cf01c5009663b85f90e9e) (ReplayFast.packedGroup 6 0xbeca129247139100be008802f000200bc56d8ab7005e27e400282fb0d8213ac0d980050592024c18d832327661de44548ac4805f0014360802f000e00cc4f6865f2a6a207437f89f3036655ec0b140338cc24a548ca82fb102e207404987590dfe08fca65402f800a0f0416185e30536465414b81c88023004451e8aed00022e8415a85db036638bc4f0823f16a61254029843504f9004669a802f063e40bc0bc8185031a3c2c0a78f670e8e369c6bd81b3035e4d84203884f00362b745438711205240b4a5a8010805f00cc00385db097a54d440890bb005e006c5188add007a0ad442b830f00a6277401ac233092900be25e953510321e8c69a8007015e171c0d9802f23de075c2768423073600d45ea90a92612101c0b694e51bc603cc6b1402f836634d405785db0b8e014c416820f09ee20743b886ff075e108cabd83f3012606140174035815e176c8f784ed00be108c2da85dd0e2e0a6413281dd080a0202019c03300a6171c365881d0dfe206c37e8035036610a43b8851f09e2129c01c82f9065900e601980531a6a0a54ae040358b8e1b2c40c8837003628c456e827710ae53544ee8233006a00845ca4035ab560d3c96988008067171c36588112192067456e403189ea495a011c44909ea120a00ac59b0b420ad41f4830e801300241dc86c316e600041a98b5309520c840d9902b030a3d7a004caed000e2dcc5c687e70f8646245c6815f0f5a28f2000c009002a00040118007085200c469a81b320c20f647c4403196e612a45a94023802e002400a800715da13445c64001800e0054214800915da129c00081ad00462e34256851e80470004a968e68800300040048d3500120054011800708522bb42e48a3d0966278401886a906123d6c5d58b53018a0efc1ce8351174900c60188c1702c20f12018c253054a0e3483290171f52062c1608e4c8047002454b8007002a10a45b9842116a612a497081a4802b2e84004c02b00722a1400a8b65023a00c401180330d8217e428583b903f207ac11a9575001200ec02083d9006a0d84237822f02163a4c1938e7e808317e4285801b0772008c36080072b1e4ee4759834f22e22e4a01ac3d9098a006c0038b93181e0d3c01a84031d6100ee7648ec11d360f641158e7b04fe0c9c74740398062008c00a86c100720ee40b083d9025617e428581eb000a001c0d9847b165a45c45b58c0f077e0d3c5b6803506e202ec0e140398cf200c401180150d82001c136831b21de53d428583b9262a001400481f9066e0a249dc88b709f62cb48b88b6b069e3492018c01500622dec53d8b5d2a9a00ec0b0812b00722d7427d8033082900ee5bd8b5d09f6001c214803300764174246902680772d7401cc4a9068d00c600a80310a0213dc5b24031802a00c4562800709a22d92018c005000e00c416182b7000e0eac0af9321048500c60038031075600e456d815f062d00e62e4842909461f9a018c5e304ce2934542823728de04da00ac015276600ac18d4015802a14347df83550bf6001c0278031007210a471a8b7b2942009a018c68302c200c463b889480730d549d9850d21061a0c360803917e21a6c86c8133038e07dc671403989de404a018c3d902c20f74201812d0335005600282fb145e0d5400a40218bb2125200ac2fb0366001c21485c92b9a0b0c2688a28800f00540038b27000a0b242188007163602b400a8b27000a00840878e570eee426488a815901c20ee4a8c4021802a001c5938021015a11ac58d8005036613ec08e82c9061a2c440118031007239fc7bf8161025500e60188015000e2c9c01080ad163600141868b1100460b2408e84fb08d60f6492a8ec4806300540038b27015a2c6c002830d0a162c42010c0071636005459383831622001418680ac800f02b4018810f0042005400340318042005401880171625001e58e805b000d0086002802105920f0a010c0ad004200c6a5b80068043033c0568005056e171c91091dd0eee056401881b52a12043c222802080632c2caa38a00802b00c405680150382462493d880f104500c627e8039021e02b400a8031162e44f44118363140500c6278847d006100e62828015000e19bc14286d6806302b400a8031183600e4a1588230df6065a01cc0ad002a00c460d8a030ce200e417e837d021e0d8427c918f104a462c85f8006807302b400a8031183600e45008a05227a208c84c83d10466446201cc015006219c40e88593000d00c60e880ad13c6295c00a8105021e198454781b514a9005600a8a5d14122c6c05681b3142100560568015163613f42f08a09056a167c5d4815901c2001c0a48ba7021d005650482c91636238c46f84fd036602b4156859f04aa028c4dc8775060a02241968b25060244f42f2866d104620a45ec90990e6a056c0ae8c010476001c0a4848908961bd400a87510e5a0a8408f80c7035500be63d84ea805b0e8c39e402b85920012011c50b0772546c1c184230a1617e498a802b0d020ee4ac786410df200cc04f855f08ba195c1ba86c30546008c2e081ca8047108c1c1850b0bf24c54015802d0772139c04e80bd004607aa016c50b0772563c320868107061be401985f9013e157c1ba806b08ba195c36182050546072a015c02d0c8200aa016c50b2b8100ae211850b07060ee4ac7864908aa116c01993bd013d))) (q (q (ReplayFast.packedGroup 6 0x28c2016c00b0002086402f8a31000e198415a85cf2a7500ae00085e900560864109802d15aa0b1402f89f3063a291c1e480e4805b19742e591e70cde1be455e402b843214e42e7800703ae017c98b837c8053006c01389d70126263c00589dd1836049c082899509e211f44e2401b8036024c005801b004e277433685e506ba263a00dc021002e002c2f38523004e00a45b38add0ce6006c2238c07146100a6336911f10461bec913801a804f2b6c4ed80210016006c5d08a2f17c60afc5b2866d0df22e62012c21304460bdc16b80f902d10086000801f8042006c0058325003e2dec5b28adb06be28ba010c00b0036008400f8b7b003a009417e8b98804b2b6c0af844922e6208c8978bc2803f002c32f801f01f62b2418e82b52842049c53984330c71008600583250035007e51087bb13e5001600080050842007c003822103264aec08d82d506820e0466c401f9cd2000400283c1003e0b9c1ce9485097e052c01084ef0a1e376467040218002007c02183c105ce0ec411186c30409007e1e08001000a129c3fe801f17262dac3c18ba4803f0f040008005084239a4253834f003e0ee40108adb15da1e0c5624021869e1b0c0008005004206cc5d08b6517c628ba010cf5906a60c8200fc4ef0a1e4112008c31f00170004002c02b07850006008800b000a0004368801f0a0a13f469a80250042279c535866118fe06d2012c011003e000427e8505002e2af2010c4fd09e2022c13b9535103a1bfc2e385e123ce18c4362885723ba05640ca832d05f213c427e8505036a41040738b6108ba07f414a401f800a0a2c0004011801600140008011120e140c2e380110d8a241c04a84fd09e22ddc23e8a728023197c33083470f7627b2005c005000250ac41186fb10590016000800b000a2094411875d213200443618021000e176c01287cb09d6007c4c9876713f10096002882b0dfe208c84c8827221627a45269493180200d44cd402180160004368831f00422b6c51787ef1509008600086d11a6a0f040d984291ece0f64814401fa48e1fbc56240118002002c0028823213220943ae8011003e00844f492e314990086000800b000a20943ae8011003e008450e876913f10086000800b000a208c84c88250eba491c9718ac4803f29ecaa68051145100460088001001628a453d87ef15a1004600f800100160014411909925c620943ae8a4d0ce2473415981e322762a5429188150021007e000800b000a208c84c89f923661dcc008400d885e395c5bd400b80021aec164800b08d6003400f8827104a208c8c387a3213200845148ad1127624dc1a3866718021d343d685970b4208ec11e89d102b643345c2802908961bcc3c68745016a55449d892648043005c005401fab2a44f460a84f108fa2e62006c01f000e02bc2ed80010bc2512c41586ff1046426441387a30a06002c34586d11a6a00340d9832d05f2004442d8023014a00c40ac815f0b2a0eb42538143095e108c21688b9116a07a435784b92382055c3348711262e029a00fc0010bc2512c41190990e0e004655b92e31429003600087bb15b5002e00085e1083e1b644119099104e1e8c368800b0ad6004400f82991a6a00842878d27001a13ac003400d8bc21b6441387a325ba003456d40218ad6008400392dd145e009456d4021847e008488e40259802165caa8842323de001c013842917c62d92010c22923de43b40eb85450059007e2b585e1083e1b6441586ff1046426441387a3111e0cbc2cb81b3145e300456d40118016000400f829b00424494008401f9326024c00f89c88023000436883210ad6223c2c885c90846001c8f78001012a1b4469a850f2061002e000800b00220084411882b21321bfc3a682112af500863688c1504390046000800b0042359c008812e80430b247ad95a50126007e5f189c0802300040058d672242208c00f8011012627245e089c0803f359c54a8b6d17822d2a008c0010016359c890882b0dfe01944148735104642648c382c90bc21b445728011158a24745ec8c01047608f40ac815b165a1224222844b03e61bcc38d872b023e007cb1581ab053e02da00fc1b316c900460008d670016004400f800700422adc000800b1ace004400f8007066200865f1870715a1007e00085050da213ac8d28d351a4d004636184eb0f46001c36183b9098a004456f8c2515b50046890882317822d1c013801e8017178436889f9143a0cec3dd92fd055e28a4411882b22161e8c84c86ff2926264c7ad8a39001628cc00f842323de38d2005c23f00410016a158c15150900060088005005e0adc00085c70016198494a942d06c60bec3e791df286a205c3ad87770ef606bc0d881910466167411d8759065600dc166923b2bfa0a6414e804b0cea07342b981ed223a369439c8007084e1bda005c5c7000a0adc01280070d96301440890bb22320c442ce85a10016006c13b8a21296a06d450c400b8b8e1b2c40e86ff10361bf440c87a30f2e06cc21483cd1cae53b428f8603079e0f2c17f829f0ad60e441a481bf06a221dc005886a804b001436080330b8e0adc012885723ba057c275898c804b197c13b820f068d00060088005005e00040128a2f142a00cc51481250466025a019c005059214ac0f54025800a0beca12818913b606cc72b83b3004a1de427693e10eba) (ReplayFast.packedGroup 5 0x31ec02f8213047e0f8a014c0010366068c02f402580020bda001c00120e23e4c00192b88023059400840238002212424b8d05074900860008005003606cc27e83b90d860084a968023206205bc0128045042609e2012c00127a60ee436183d1004a0d4c0de81470051008e00086c306a60132010c001003606cc1dc86c306a6017a007c001001e001400d8053057a015c1078032802b00641a340119f4e2ada007c0010ad60a0415e82b104d6003c00d84f503de004451c8a95002a008c5a540118002006c158856b04ba0a0415e868d04d6003c27a86a5038a09d48b988271052461c39a87f903c61eec01d800106ca0084058823f036600440d5811708820bcc32882bb016500ee00d84f522e6209c8c387f903c618f41b088290e6a07bc04981db149a01340d982ed250a045c15c82bb035602c40dd400f803600f449b893b17022e145148ad10bca19b43ef913d24ca199415a82bf17b218e49468823105650644e8833901ee1e243ac90990dfe08fc29d830f039a0234132800f0076024201ec041007a44f48bb85971046288c6178aca808328941388a94807b19b42f291e722ee497201dcb81170a28a433680af15a2001c15a87ec8073005c004403780020e240c18356806b00040c982070cfa006c154803f05ea579413c8497262e05dc67e40098002014c00d8005041e06dc01740058002002401a82c504320014a2d81450346041a01ac039006e00d4020403780020014004804321ae00dc0d1801107d500d601a8005008e0bec167803a806f08fc0208035000200ec0048005008e01243338043039a0bec2344009800a00d401d801b008e0bec00495b71801002601d8061046e007c02040058092006c01e8005002e00da002c005001100f6000803706b600dc3e58037009a006c0d984ed007a19048ea816d1ec100f6000803d008200dc01d86bf0cfe00d415a874d0ed6126401c82b1000a027a01bc03b006e006c2248035056a102a005c00b097900260058008803b002c00e40538016014a030c00b03a9015e005805680bf002c2c0405d8016315a02cc00b121101560058ac680a3002c4e5404f8016287a026c00b0641012e005850e8093002c5a9404780162a5a020c00b13c100f60058b728077002c576403980162eaa01bc00b171900d60058a3c8067002c57040318016285a017c00b157100b60058b2e8057002c4824029801619fc000832109760b8415886ac8027002c0008cfd0026053a013c4ef20ed007e00084188037000400f84190035008612381ce803700a400d802700422a540058109173500860058029004e00840158add005a002c5ca85cb285a)) (q (ReplayFast.packedGroup 4 0x40018009001e006c0c98107009605cc1a040098002002416f80068013004c004800500364904408908504aa0344555401380122cb4000800501a2208c84c8009156e285415a830f04660f42004c009001700143c8801a80130014004801b09fa0012004c009143a002c00f89c880170ab4562400980360064002c0050036002c02d800b00720024027805500020014913881121761d3420c805080170014009802d005e002c01882b5036a00bc002801b041e014a009c03100020014330801b09f606cc02c802b005e0f5c180830306c61ddc3e4832f0b461fec28e84ab2b69000e00080030d860ee41a98001009a006c0018013036605bc15540138006007400084d30d86084c0c282790025007600e804d205d007600084190007000400d80030366088c00e8053041e13dc08187c90a3a108c1f08057006500760008223036613f40e086ff065e0a6416980070b9e1dc42118396800700041548003094e008400e836704d200fc15e804b006a4c5c01b401d8002008411180250cfa04c417e8007003a000c2538005003613bc83b81b31f1e009c5c08b85068e17941a783f52092108c98b90a7004621ea013c00509922ec455b40258042007402580268007008400e801b0366000c0128f89030a41ba012c01b0366009495c80290002) (q (ReplayFast.packedGroup 3 0x400d80050016001c12a877509fa46cc0e9800d001e006c00281b30005003e8d981d3003e264a001ca11003e266a000c0010016001c00d800509fa000c004800f14520ab44e88305170a1794249837e8013005c004400b800e002400b8ad0800f006c002806d003600141bb80010036001427e81e50f82004400380030982003c004821105fa041c54a82990cda1022004c00b0026001c0029241102242148a9800b000a006c036800b0012004c003924110224214002805d000248a48b987d5138600645ac400b8026001c00480050036002c5ae8bb11659002e00980070012001400d800b07ed00661828a688027) (ReplayFast.packedGroup 0 0x48001000e006c00a80048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29892 : (runProg 6 (evenMask 217) (s29892,get4 s29892 0) p29892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h46 h64 h78 h86 h94 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u86 (R u78 Z1534 78) 86) 94)
  have u90 := (R u94 (R u86 (R u78 Z1543 78) 86) 94)
  have u126 := (R u94 (R u86 (R u78 Z1546 78) 86) 94)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29892 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R (R Z7701 u31 31) u46 46),(R u1 Z4 1)⟩,⟨Z966,(R Z5355 u90 90),Z966,Z966⟩,⟨(R u103 Z2009 103),Z6138,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2878,(R Z7023 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z174 68),(R Z4312 u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1164,(R Z5489 u112 112),Z1164,Z1164⟩,⟨Z2215,Z6358,Z2215,Z2215⟩,⟨(R u121 Z3036 121),Z7200,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4582 u106 106) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1405 32),Z5674,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u15 Z2414 15),(R Z6660 u46 46),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3341,(R Z7364 u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4731 u126 126),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u4 Z1825 4),(R Z5826 u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2700 124),Z6861,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3621,Z7477,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R (R Z7729 u46 46) u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R (R Z5390 u90 90) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2029 103),Z6206,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2908,Z7071,Z2908,Z2908⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4374 u93 93),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R Z1205 u22 22),(R Z5526 u93 93),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2239,(R Z6434 u46 46),Z2239,Z2239⟩,⟨(R u124 Z3094 124),Z7246,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z522,(R Z4616 u126 126),Z522,Z522⟩,⟨(R (R (R Z1603 u79 79) u93 93) u96 96),(R Z5696 u126 126),(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6698 u46 46) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z7396 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z720 15),(R Z5226 u93 93),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1862 68),(R (R Z5852 u112 112) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z6901,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3707,Z7514,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4214 u106 106),Z7809,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5421 u93 93) u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2072,Z6262,Z2072,Z2072⟩,⟨(R u121 Z2933 121),(R Z7124 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z334,(R Z4419 u93 93),Z334,Z334⟩,⟨Z1302,(R Z5554 u93 93),Z1302,Z1302⟩,⟨Z2295,Z6506,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7278,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4646,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1694 65),(R (R (R Z5772 u106 106) u112 112) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2600,Z6748,Z2600,Z2600⟩,⟨Z3495,Z7429,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5275 u106 106) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨(R u117 Z2752 117),(R Z6923 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3739,Z7606,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4250,(R Z7836 u64 64),(R u4 Z158 4)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R (R Z5466 u106 106) u112 112),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2145,Z6318,Z2145,Z2145⟩,⟨(R u57 Z2953 57),Z7181,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4506 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1377,(R Z5576 u93 93),Z1377,Z1377⟩,⟨Z2339,Z6606,Z2339,Z2339⟩,⟨Z3246,Z7301,Z3246,Z3246⟩⟩,⟨⟨Z618,Z4679,Z618,Z618⟩,⟨Z1765,(R Z5797 u112 112),Z1765,Z1765⟩,⟨Z2660,Z6790,Z2660,Z2660⟩,⟨Z3581,(R (R Z7457 u31 31) u46 46),Z3581,Z3581⟩⟩,⟨⟨(R Z914 u90 90),(R Z5312 u126 126),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1963,Z6050,Z1963,Z1963⟩,⟨(R u53 Z2808 53),Z6944,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3789,(R Z7666 u64 64),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,Z7706,(R u1 Z11 1)⟩,⟨Z970,(R (R Z5361 u90 90) u126 126),Z970,Z970⟩,⟨(R u103 Z2013 103),Z6150,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2884 u64 64),(R Z7032 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z181 1),Z4338,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1172,Z5495,Z1172,Z1172⟩,⟨Z2220,Z6378,Z2220,Z2220⟩,⟨(R u121 Z3040 121),(R Z7226 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4587 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1430 124),Z5679,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2439,(R Z6670 u64 64),Z2439,Z2439⟩,⟨Z3355,(R Z7368 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5198 u90 90) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1833 4),(R Z5833 u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2707 124),(R Z6870 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3641,(R Z7482 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R (R Z7786 u31 31) u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R (R Z5395 u90 90) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2044,(R Z6218 u46 46),Z2044,Z2044⟩,⟨(R u57 Z2917 57),Z7077,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4386 u93 93),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1218,(R Z5531 u93 93),Z1218,Z1218⟩,⟨Z2243,Z6450,Z2243,Z2243⟩,⟨(R u124 Z3098 124),(R (R Z7261 u31 31) u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4624 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),(R (R Z5754 u106 106) u112 112),(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,(R Z7402 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R Z5230 u93 93),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u53 Z1877 53),Z5865,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2739 117),Z6906,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3716,(R Z7556 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4220,(R (R Z7814 u46 46) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1103 86),(R Z5425 u93 93),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u57 Z2089 57),Z6274,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),(R Z7151 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4479,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1341,(R (R Z5559 u93 93) u112 112),Z1341,Z1341⟩,⟨(R Z2319 u46 46),(R Z6518 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7284,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4650 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1712,(R Z5778 u106 106),Z1712,Z1712⟩,⟨Z2607,Z6761,Z2607,Z2607⟩,⟨Z3506,(R Z7435 u31 31),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z854 65),(R Z5283 u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨(R u53 Z2756 53),Z6930,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3759,(R Z7626 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4274 u90 90) u106 106),(R Z7842 u64 64),(R u68 Z162 68)⟩,⟨Z1130,Z5473,Z1130,Z1130⟩,⟨(R Z2161 u46 46),Z6328,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7186,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4512,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1384,(R (R Z5582 u93 93) u126 126),Z1384,Z1384⟩,⟨Z2346,Z6620,Z2346,Z2346⟩,⟨Z3259,(R Z7306 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4692,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1788 u39 39),Z5802,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2665,(R Z6814 u46 46),Z2665,Z2665⟩,⟨Z3591,Z7461,Z3591,Z3591⟩⟩,⟨⟨Z935,(R (R Z5325 u90 90) u126 126),Z935,Z935⟩,⟨Z1967,Z6074,Z1967,Z1967⟩,⟨(R u53 Z2821 53),Z6979,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3799,Z7675,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,Z7715,(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R (R Z5376 u90 90) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2021 103),(R Z6166 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2894,(R Z7036 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z206 65),Z4350,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,(R Z5501 u126 126),Z1178,Z1178⟩,⟨Z2225,(R Z6398 u64 64),Z2225,Z2225⟩,⟨(R u124 Z3085 124),(R Z7234 u46 46),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4594 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5685 u126 126),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2459,Z6680,Z2459,Z2459⟩,⟨Z3375,(R Z7384 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z706 15),(R Z5204 u90 90),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1838 4),(R Z5839 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),(R Z6878 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3649,Z7486,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3967 u126 126),(R (R Z7795 u31 31) u64 64),(R u65 Z34 65)⟩,⟨Z1018,(R (R Z5402 u90 90) u112 112),Z1018,Z1018⟩,⟨(R Z2053 u39 39),(R Z6230 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2922 57),(R Z7081 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z281,(R Z4402 u93 93),Z281,Z281⟩,⟨Z1235,(R (R Z5545 u93 93) u106 106),Z1235,Z1235⟩,⟨Z2255,Z6474,Z2255,Z2255⟩,⟨(R u124 Z3102 124),Z7265,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4634,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z5761 u106 106) u112 112),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2560,Z6725,Z2560,Z2560⟩,⟨Z3460,Z7411,Z3460,Z3460⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5248 u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u117 Z1903 117),Z5954,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),Z6912,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3722,(R Z7574 u46 46),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4228 u112 112),Z7825,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5444 u106 106),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u57 Z2100 57),(R Z6290 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),(R Z7167 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4488 u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1364 u31 31),(R (R Z5564 u93 93) u126 126),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2323,(R Z6570 u31 31),Z2323,Z2323⟩,⟨Z3211,Z7290,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z587 68),(R Z4660 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1734,(R Z5785 u106 106),Z1734,Z1734⟩,⟨Z2613,Z6776,Z2613,Z2613⟩,⟨Z3547,(R Z7440 u46 46),Z3547,Z3547⟩⟩,⟨⟨Z879,(R Z5290 u126 126),Z879,Z879⟩,⟨(R Z1949 u46 46),Z6018,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2780 117),Z6935,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3763,(R Z7642 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4286 u90 90) u112 112),(R Z7847 u64 64),(R u68 Z166 68)⟩,⟨(R Z1151 u31 31),(R Z5479 u126 126),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2195,(R Z6336 u46 46),Z2195,Z2195⟩,⟨(R u57 Z3012 57),Z7191,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4560 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,(R Z5664 u106 106),Z1390,Z1390⟩,⟨Z2401,Z6630,Z2401,Z2401⟩,⟨Z3317,Z7338,Z3317,Z3317⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4704 u126 126),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u103 Z1797 103),Z5813,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2673,(R Z6828 u64 64),Z2673,Z2673⟩,⟨Z3596,Z7465,Z3596,Z3596⟩⟩,⟨⟨Z942,(R (R Z5332 u90 90) u93 93),Z942,Z942⟩,⟨Z1973,(R Z6098 u64 64),Z1973,Z1973⟩,⟨(R u117 Z2836 117),(R Z6991 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3808,(R Z7681 u64 64),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R Z7723 u46 46),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R (R Z5383 u90 90) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2025 103),Z6182,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2904,Z7050,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z218 65),Z4355,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R (R Z5522 u93 93) u106 106),Z1182,Z1182⟩,⟨Z2234,Z6418,Z2234,Z2234⟩,⟨(R u124 Z3090 124),Z7242,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u15 Z500 15),Z4606,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1597,(R Z5689 u112 112),Z1597,Z1597⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6690 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3382,(R Z7392 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u15 Z712 15),Z5218,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1854 68),(R (R Z5845 u112 112) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z6884,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3677,Z7501,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4198 u93 93),Z7803,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),(R (R Z5410 u90 90) u126 126),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2059 103),Z6242,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2929 57),Z7107,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u103 Z311 103),(R (R Z4415 u93 93) u126 126),(R u103 Z311 103),(R u103 Z311 103)⟩,⟨(R u121 Z1276 121),(R (R Z5550 u93 93) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2268 u60 60),(R Z6490 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7271 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4642 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1674 1),(R Z5767 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2581,(R Z6739 u31 31),Z2581,Z2581⟩,⟨Z3483,(R Z7422 u64 64),Z3483,Z3483⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5256 u126 126),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5970,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2748 117),(R Z6916 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3733,Z7586,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4240,(R Z7832 u64 64),(R u4 Z153 4)⟩,⟨(R u94 (R u86 Z1116 86) 94),Z5448,(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,⟨(R u121 Z2125 121),Z6302,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),Z7173,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4498,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1372,(R (R Z5568 u93 93) u112 112),Z1372,Z1372⟩,⟨Z2330,(R Z6592 u31 31),Z2330,Z2330⟩,⟨(R (R Z3235 u31 31) u64 64),Z7295,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z599,(R Z4672 u112 112),Z599,Z599⟩,⟨Z1761,Z5791,Z1761,Z1761⟩,⟨Z2634,(R Z6784 u31 31),Z2634,Z2634⟩,⟨Z3566,(R Z7453 u31 31),Z3566,Z3566⟩⟩,⟨⟨(R Z889 u22 22),(R Z5294 u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1954,(R Z6028 u64 64),Z1954,Z1954⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6940,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3780,(R Z7657 u31 31),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4296 u90 90),(R (R Z7851 u46 46) u64 64),(R u68 Z170 68)⟩,⟨Z1158,Z5484,Z1158,Z1158⟩,⟨Z2206,(R Z6346 u64 64),Z2206,Z2206⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7196,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4567 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,(R (R Z5670 u106 106) u126 126),Z1394,Z1394⟩,⟨Z2407,(R Z6652 u64 64),Z2407,Z2407⟩,⟨Z3325,(R Z7344 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4716 u126 126),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u103 Z1808 103),(R Z5819 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2692 u60 60),(R (R Z6852 u31 31) u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3616,(R Z7473 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z956,(R (R (R Z5338 u90 90) u93 93) u126 126),Z956,Z956⟩,⟨(R u103 Z2004 103),Z6118,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7007 u31 31),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,⟨Z3829,(R Z7686 u64 64),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R Z7702 u31 31),(R u1 Z6 1)⟩,⟨Z967,(R (R Z5356 u90 90) u112 112),Z967,Z967⟩,⟨(R u103 Z2010 103),Z6142,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2880 u64 64),(R Z7026 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z175,Z4322,Z175,Z175⟩,⟨Z1165,(R Z5490 u112 112),Z1165,Z1165⟩,⟨Z2216,(R Z6366 u31 31),Z2216,Z2216⟩,⟨(R u121 Z3037 121),(R Z7201 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4584 u106 106) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1406 32),Z5675,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u15 Z2417 15),Z6662,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3351,(R Z7365 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z693 78),(R Z4732 u126 126),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1827 4),Z5827,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2701 124),(R Z6862 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3633,(R Z7478 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R (R Z7775 u31 31) u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R Z5391 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,Z6210,Z2030,Z2030⟩,⟨Z2909,(R Z7073 u31 31),Z2909,Z2909⟩⟩,⟨⟨(R Z250 u14 14),(R Z4376 u93 93),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1209 86),(R Z5527 u93 93),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2240,Z6442,Z2240,Z2240⟩,⟨(R u124 Z3095 124),(R Z7247 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z529,Z4618,Z529,Z529⟩,⟨(R (R Z1604 u79 79) u96 96),Z5697,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6700 u46 46) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R Z7397 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z723 15),(R Z5227 u93 93),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1863 68),(R Z5855 u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),Z6902,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3710,(R Z7518 u46 46),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4215 u106 106),Z7810,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5422 u93 93),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2082 u112 112),Z6266,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2934 121),(R Z7127 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4474 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1310 u30 30),(R Z5555 u93 93),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2308,Z6510,Z2308,Z2308⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7279 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4647,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),(R (R Z5773 u106 106) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,Z6749,Z2601,Z2601⟩,⟨Z3498,(R Z7430 u46 46),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),Z5277,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R Z5994 u31 31),Z1925,Z1925⟩,⟨Z2753,Z6925,Z2753,Z2753⟩,⟨Z3741,(R Z7611 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4252,(R Z7837 u46 46),(R u68 Z159 68)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z5467 u106 106),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2151,Z6319,Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z7182,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4507 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1378,(R Z5577 u93 93),Z1378,Z1378⟩,⟨Z2342,Z6610,Z2342,Z2342⟩,⟨Z3247,(R Z7303 u46 46),Z3247,Z3247⟩⟩,⟨⟨Z619,(R Z4686 u126 126),Z619,Z619⟩,⟨Z1773,(R Z5798 u112 112),Z1773,Z1773⟩,⟨Z2661,(R Z6792 u64 64),Z2661,Z2661⟩,⟨Z3585,(R Z7458 u31 31),Z3585,Z3585⟩⟩,⟨⟨Z917,(R Z5315 u90 90),Z917,Z917⟩,⟨Z1964,Z6054,Z1964,Z1964⟩,⟨(R u53 Z2810 53),(R Z6945 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3794,(R Z7672 u64 64),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R Z7708 u46 46),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R Z5362 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2014 103),(R Z6154 u46 46),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R Z2885 u64 64),(R (R Z7033 u46 46) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4342 u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1175,(R Z5497 u126 126),Z1175,Z1175⟩,⟨Z2221,Z6382,Z2221,Z2221⟩,⟨(R u121 Z3041 121),Z7227,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z436,(R Z4588 u106 106),Z436,Z436⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5680 u112 112),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u103 Z2441 103),(R Z6672 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3357,(R (R Z7369 u31 31) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z5199 u90 90),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u4 Z1834 4),Z5834,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2709 124),(R Z6873 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3642,(R Z7483 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R (R Z7787 u31 31) u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R Z5396 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2045,Z6222,Z2045,Z2045⟩,⟨(R u57 Z2918 57),(R Z7078 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4394 u93 93) u112 112),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1221 86),(R (R Z5542 u93 93) u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2247,Z6462,Z2247,Z2247⟩,⟨(R u124 Z3099 124),(R Z7262 u31 31),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z544 u79 79),Z4628,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5757 u106 106),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6712 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,Z7403,Z3424,Z3424⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z5231 u93 93),(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u53 Z1879 53),(R Z5868 u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),(R Z6908 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3718,(R Z7562 u46 46),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4222,(R Z7817 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u94 (R u86 Z1104 86) 94),(R Z5427 u93 93),(R u94 (R u86 Z1104 86) 94),(R u94 (R u86 Z1104 86) 94)⟩,⟨(R u57 Z2091 57),(R Z6278 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2938 121),(R Z7159 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4480,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,(R Z5560 u93 93),Z1349,Z1349⟩,⟨(R Z2320 u46 46),Z6524,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7286 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4652 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1718,(R (R Z5781 u106 106) u126 126),Z1718,Z1718⟩,⟨Z2608,Z6762,Z2608,Z2608⟩,⟨Z3536,Z7436,Z3536,Z3536⟩⟩,⟨⟨Z859,Z5284,Z859,Z859⟩,⟨(R Z1945 u46 46),Z6010,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2758 53),(R Z6931 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3760,(R (R Z7629 u46 46) u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4275 u90 90) u106 106),(R Z7843 u46 46),(R u68 Z163 68)⟩,⟨Z1135,(R Z5474 u112 112),Z1135,Z1135⟩,⟨Z2189,Z6330,Z2189,Z2189⟩,⟨Z2999,(R Z7187 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z384,(R Z4554 u106 106),Z384,Z384⟩,⟨Z1386,(R Z5583 u93 93),Z1386,Z1386⟩,⟨Z2347,Z6622,Z2347,Z2347⟩,⟨Z3263,(R Z7331 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z680 78),Z4694,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1789,(R Z5805 u126 126),Z1789,Z1789⟩,⟨Z2666,Z6821,Z2666,Z2666⟩,⟨Z3593,Z7462,Z3593,Z3593⟩⟩,⟨⟨Z938,(R (R Z5328 u90 90) u93 93),Z938,Z938⟩,⟨Z1968,Z6078,Z1968,Z1968⟩,⟨(R u117 Z2833 117),(R Z6981 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3801,(R Z7677 u64 64),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R Z7719 u46 46),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R (R Z5378 u90 90) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2022 103),(R Z6168 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2896,Z7038,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z212 65),Z4352,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1179,(R Z5504 u126 126),Z1179,Z1179⟩,⟨Z2228,(R Z6400 u64 64),Z2228,Z2228⟩,⟨(R u124 Z3086 124),Z7235,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4596 u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5686,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2461,Z6682,Z2461,Z2461⟩,⟨Z3376,Z7385,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5206 u90 90) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1848 68),(R (R Z5841 u112 112) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),(R Z6879 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,(R Z7487 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z3970,(R (R Z7796 u31 31) u64 64),Z35⟩,⟨Z1023,(R (R Z5406 u90 90) u126 126),Z1023,Z1023⟩,⟨(R Z2055 u39 39),(R Z6232 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2926 57),Z7087,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4406 u93 93),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u57 Z1239 57),(R (R Z5546 u93 93) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2264,(R Z6478 u46 46),Z2264,Z2264⟩,⟨(R u124 Z3103 124),Z7266,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4635,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5762 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2573,(R Z6727 u46 46),Z2573,Z2573⟩,⟨Z3462,(R Z7414 u31 31),Z3462,Z3462⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5249,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u117 Z1905 117),Z5958,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),(R Z6913 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3726,Z7576,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4230,(R Z7826 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u94 (R u86 Z1113 86) 94),Z5445,(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,⟨(R u57 Z2102 57),(R Z6292 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),(R Z7168 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4490,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1368,(R Z5565 u93 93),Z1368,Z1368⟩,⟨Z2325,(R Z6578 u31 31),Z2325,Z2325⟩,⟨(R Z3232 u64 64),(R Z7291 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4666 u112 112) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1735,(R (R Z5788 u106 106) u126 126),Z1735,Z1735⟩,⟨Z2618,Z6779,Z2618,Z2618⟩,⟨Z3548,Z7441,Z3548,Z3548⟩⟩,⟨⟨(R Z885 u22 22),Z5291,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1950 u46 46),Z6020,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2782 117),(R Z6937 u31 31),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3775,(R Z7654 u31 31),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4288 u90 90) u112 112),(R Z7848 u64 64),(R u68 Z167 68)⟩,⟨(R Z1153 u31 31),(R Z5481 u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2196,Z6338,Z2196,Z2196⟩,⟨(R u57 Z3013 57),(R Z7193 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4562 u106 106) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1391,(R Z5666 u106 106),Z1391,Z1391⟩,⟨Z2402,Z6634,Z2402,Z2402⟩,⟨Z3319,(R Z7339 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z685 78),Z4706,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u103 Z1802 103),(R Z5816 u126 126),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2678,Z6831,Z2678,Z2678⟩,⟨Z3613,Z7466,Z3613,Z3613⟩⟩,⟨⟨Z948,(R (R (R Z5333 u90 90) u93 93) u112 112),Z948,Z948⟩,⟨Z1974,(R Z6100 u64 64),Z1974,Z1974⟩,⟨(R u117 Z2843 117),(R Z7003 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3823,(R Z7682 u46 46),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,Z7724,(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z5386 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2026 103),Z6186,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2905,Z7056,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z219 65),Z4356,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1191 32),(R Z5523 u93 93),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,⟨(R u124 Z3091 124),Z7243,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u15 Z506 15),Z4608,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R Z5691 u112 112) u126 126),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6692 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3384,(R Z7393 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u15 Z714 15),(R Z5220 u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1857 68),(R Z5846 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z6886,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3690,(R Z7508 u46 46),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4200 u93 93),(R Z7804 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5413 u90 90) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2060 103),Z6246,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2930 121),(R Z7114 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4416 u93 93) u126 126),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1277 121),(R Z5551 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2276 124),(R Z6492 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7272,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4643 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1680,(R (R Z5768 u106 106) u112 112),Z1680,Z1680⟩,⟨Z2582,Z6740,Z2582,Z2582⟩,⟨Z3488,Z7423,Z3488,Z3488⟩⟩,⟨⟨Z811,(R Z5269 u106 106),Z811,Z811⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5974,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2749 117),Z6917,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3735,(R Z7587 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4246 u126 126),(R Z7833 u46 46),(R u4 Z154 4)⟩,⟨(R u94 (R u86 Z1117 86) 94),Z5450,(R u94 (R u86 Z1117 86) 94),(R u94 (R u86 Z1117 86) 94)⟩,⟨(R u121 Z2126 121),Z6306,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,Z7175,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z366 68),Z4499,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1373,(R (R (R Z5570 u93 93) u112 112) u126 126),Z1373,Z1373⟩,⟨Z2332,(R Z6594 u31 31),Z2332,Z2332⟩,⟨(R Z3237 u31 31),Z7296,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u15 Z611 15),Z4674,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1762 u106 106),Z5792,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,Z6785,Z2635,Z2635⟩,⟨Z3574,(R Z7454 u31 31),Z3574,Z3574⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z5296 u112 112) u126 126),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1955,Z6034,Z1955,Z1955⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6941,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3782,(R Z7658 u31 31),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4298 u90 90),(R Z7852 u64 64),(R u68 Z171 68)⟩,⟨Z1160,(R Z5486 u126 126),Z1160,Z1160⟩,⟨Z2207,(R Z6348 u64 64),Z2207,Z2207⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7197,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4572 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1395 32),(R Z5671 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u15 Z2408 15),Z6654,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3331,(R Z7349 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z689 78),Z4718,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1815,(R (R Z5821 u112 112) u126 126),Z1815,Z1815⟩,⟨Z2693,(R (R Z6855 u31 31) u64 64),Z2693,Z2693⟩,⟨Z3617,Z7474,Z3617,Z3617⟩⟩,⟨⟨Z958,(R (R Z5339 u90 90) u93 93),Z958,Z958⟩,⟨(R u103 Z2005 103),Z6122,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2847 117),(R (R Z7008 u31 31) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3830,(R Z7687 u64 64),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3840,(R Z7703 u31 31),(R u1 Z8 1)⟩,⟨Z968,(R Z5358 u90 90),Z968,Z968⟩,⟨(R u103 Z2011 103),Z6146,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2881 u64 64),Z7028,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4330 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1167,(R (R Z5492 u112 112) u126 126),Z1167,Z1167⟩,⟨Z2217,Z6370,Z2217,Z2217⟩,⟨(R u121 Z3038 121),Z7220,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4585 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1418 u60 60),Z5676,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u15 Z2420 15),Z6664,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3352,(R (R Z7366 u31 31) u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R (R Z5194 u90 90) u93 93),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u4 Z1828 4),(R Z5830 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2703 124),(R Z6865 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3635,(R Z7479 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R (R Z7781 u31 31) u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5392 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2041,Z6212,Z2041,Z2041⟩,⟨(R u57 Z2914 57),Z7074,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R (R Z4382 u93 93) u106 106),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1211 86),(R Z5528 u93 93),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2241,(R Z6446 u64 64),Z2241,Z2241⟩,⟨(R u124 Z3096 124),(R Z7259 u31 31),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z535,Z4620,Z535,Z535⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5700 u126 126),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6704,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,Z7399,Z3417,Z3417⟩⟩,⟨⟨(R (R u15 Z726 15) u31 31),(R (R Z5228 u93 93) u112 112),(R (R u15 Z726 15) u31 31),(R (R u15 Z726 15) u31 31)⟩,⟨(R u68 Z1864 68),(R Z5862 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6904,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3712,Z7520,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,Z4218,(R Z7812 u46 46),Z88⟩,⟨(R u117 Z1062 117),(R Z5423 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z7146,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4476 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1311 u30 30),(R (R Z5557 u93 93) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2316 u46 46),Z6512,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7280,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4648,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1703 65),(R Z5774 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,Z6758,Z2602,Z2602⟩,⟨Z3500,Z7431,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z849 65),(R Z5278 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z5998,Z1928,Z1928⟩,⟨(R u53 Z2754 53),(R Z6928 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3756,(R Z7619 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4254 u90 90),(R (R Z7839 u46 46) u64 64),(R u68 Z160 68)⟩,⟨(R u86 Z1125 86),(R Z5469 u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2156,Z6322,Z2156,Z2156⟩,⟨(R u57 Z2955 57),(R Z7184 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4508 u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1379,(R (R Z5579 u93 93) u126 126),Z1379,Z1379⟩,⟨Z2344,(R Z6614 u46 46),Z2344,Z2344⟩,⟨Z3257,Z7304,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z632 78),(R Z4688 u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1779,(R (R Z5800 u112 112) u126 126),Z1779,Z1779⟩,⟨Z2662,Z6798,Z2662,Z2662⟩,⟨Z3586,(R Z7459 u31 31),Z3586,Z3586⟩⟩,⟨⟨Z924,(R (R Z5317 u90 90) u106 106),Z924,Z924⟩,⟨Z1965,(R Z6066 u31 31),Z1965,Z1965⟩,⟨(R u53 Z2817 53),(R Z6970 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3795,Z7673,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R Z7711 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R (R Z5374 u90 90) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2016 103),Z6160,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2890,Z7034,Z2890,Z2890⟩⟩,⟨⟨(R u1 Z192 1),(R Z4344 u112 112),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1176,Z5498,Z1176,Z1176⟩,⟨Z2222,(R Z6386 u46 46),Z2222,Z2222⟩,⟨(R u124 Z3083 124),(R Z7229 u31 31),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z440,Z4590,Z440,Z440⟩,⟨Z1464,Z5682,Z1464,Z1464⟩,⟨(R u103 Z2444 103),(R Z6674 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3359,(R Z7373 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z5200 u90 90),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u4 Z1836 4),(R Z5837 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2710 124),(R Z6874 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3644,(R Z7484 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3959,(R (R Z7790 u31 31) u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R (R Z5399 u90 90) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2050,Z6224,Z2050,Z2050⟩,⟨(R u57 Z2920 57),Z7079,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z4396 u93 93) u112 112),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1224 86),(R (R Z5543 u93 93) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2249,Z6466,Z2249,Z2249⟩,⟨(R u124 Z3100 124),(R Z7263 u31 31),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z545 u79 79),Z4632,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R Z5759 u106 106) u126 126),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6713,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,Z7408,Z3427,Z3427⟩⟩,⟨⟨Z758,(R (R Z5233 u93 93) u126 126),Z758,Z758⟩,⟨(R u53 Z1888 53),(R Z5871 u126 126),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2741 117),Z6909,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3719,(R (R Z7563 u46 46) u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4224,(R Z7819 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1105 86),(R (R Z5429 u93 93) u126 126),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 Z2095 57),Z6284,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),(R Z7162 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4484,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1362 u31 31),(R Z5561 u93 93),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2321,(R Z6530 u64 64),Z2321,Z2321⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7287 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4656 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1720,(R Z5782 u106 106),Z1720,Z1720⟩,⟨Z2610,(R Z6763 u64 64),Z2610,Z2610⟩,⟨Z3540,Z7438,Z3540,Z3540⟩⟩,⟨⟨Z864,(R Z5285 u112 112),Z864,Z864⟩,⟨(R Z1946 u46 46),(R Z6014 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2759 53),Z6933,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3761,(R Z7639 u46 46),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4278 u90 90),(R Z7844 u46 46),(R u68 Z164 68)⟩,⟨Z1136,Z5475,Z1136,Z1136⟩,⟨Z2193,Z6332,Z2193,Z2193⟩,⟨(R u57 Z3010 57),Z7189,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z387,(R Z4556 u106 106),Z387,Z387⟩,⟨Z1388,(R (R Z5586 u93 93) u126 126),Z1388,Z1388⟩,⟨(R u78 Z2383 78),(R Z6626 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u124 Z3295 124),(R Z7334 u31 31),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4696,(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R Z1790 u39 39),(R Z5809 u126 126),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2667,Z6823,Z2667,Z2667⟩,⟨Z3594,Z7463,Z3594,Z3594⟩⟩,⟨⟨Z940,(R (R (R Z5330 u90 90) u93 93) u106 106),Z940,Z940⟩,⟨Z1971,(R Z6086 u46 46),Z1971,Z1971⟩,⟨(R u117 Z2834 117),(R Z6983 u31 31),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3803,(R Z7678 u46 46),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,Z7720,(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R (R (R Z5380 u90 90) u106 106) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2023 103),Z6174,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2902,Z7042,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z213 65),Z4353,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1180,Z5505,Z1180,Z1180⟩,⟨Z2230,Z6402,Z2230,Z2230⟩,⟨(R u124 Z3087 124),(R Z7237 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4602,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1472 u30 30),(R Z5687 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2463,(R Z6686 u64 64),Z2463,Z2463⟩,⟨Z3378,(R Z7387 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z709 15),(R Z5215 u112 112),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u68 Z1851 68),(R Z5842 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3671,(R Z7488 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4190 u90 90),Z7801,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5407 u90 90),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2056,Z6234,Z2056,Z2056⟩,⟨(R u57 Z2927 57),(R Z7091 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z295 15),(R (R Z4413 u93 93) u126 126),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u57 Z1242 57),(R (R Z5547 u93 93) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u60 60),Z6482,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3104 124),Z7267,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4636,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1659,(R Z5764 u106 106),Z1659,Z1659⟩,⟨Z2576,Z6733,Z2576,Z2576⟩,⟨Z3465,Z7416,Z3465,Z3465⟩⟩,⟨⟨(R u32 Z777 32),Z5250,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u117 Z1907 117),Z5962,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z6914,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3727,(R Z7577 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4234,(R (R Z7829 u46 46) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1114 86),Z5446,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2121 121),Z6294,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),(R (R Z7169 u46 46) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4494,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1369,(R (R Z5566 u93 93) u112 112),Z1369,Z1369⟩,⟨Z2326,(R Z6582 u31 31),Z2326,Z2326⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7292 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4668 u112 112) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1744,(R Z5789 u112 112),Z1744,Z1744⟩,⟨Z2621,Z6781,Z2621,Z2621⟩,⟨Z3550,Z7442,Z3550,Z3550⟩⟩,⟨⟨(R Z887 u22 22),(R Z5292 u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1951,Z6022,Z1951,Z1951⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6938,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3776,(R Z7655 u31 31),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4290 u90 90),(R Z7849 u46 46),(R u68 Z168 68)⟩,⟨(R Z1155 u31 31),Z5482,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2198,Z6340,Z2198,Z2198⟩,⟨(R u57 Z3014 57),Z7194,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4564 u106 106) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R Z5667 u106 106),Z1392,Z1392⟩,⟨Z2404,Z6646,Z2404,Z2404⟩,⟨Z3321,Z7340,Z3321,Z3321⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4708,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u103 Z1803 103),(R Z5817 u112 112),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2690 u60 60),(R Z6835 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3614,(R Z7467 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z952,(R (R Z5334 u90 90) u93 93),Z952,Z952⟩,⟨Z1975,Z6110,Z1975,Z1975⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7005 u31 31) u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,⟨Z3826,(R Z7683 u46 46),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R Z7727 u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R (R Z5388 u90 90) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2027 103),(R Z6198 u31 31),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2906,(R Z7067 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z225,(R Z4362 u126 126),Z225,Z225⟩,⟨(R u32 Z1200 32),(R Z5524 u93 93),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2237,Z6426,Z2237,Z2237⟩,⟨(R u124 Z3092 124),(R Z7244 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4613 u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5692 u112 112),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6694 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3388,(R (R Z7394 u46 46) u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u15 Z716 15),(R Z5223 u93 93),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1859 68),(R (R Z5848 u112 112) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z6898,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3691,Z7510,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4206,Z7806,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5417 u90 90) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2062 103),Z6250,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2931 121),(R Z7117 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4417 u93 93),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5552 u93 93) u112 112),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u124 Z2278 124),(R Z6498 u31 31),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7275,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4644 u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1689 65),(R (R Z5769 u106 106) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6742,Z2585,Z2585⟩,⟨Z3489,(R Z7425 u31 31),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5270 u106 106) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1914 117),Z5978,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),Z6920,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3737,(R Z7597 u31 31),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4247 u126 126),Z7834,(R u4 Z156 4)⟩,⟨(R u86 Z1118 86),(R Z5452 u126 126),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2128 121),(R Z6314 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),Z7176,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4500,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1374,(R (R Z5571 u93 93) u112 112),Z1374,Z1374⟩,⟨Z2334,(R (R Z6600 u31 31) u64 64),Z2334,Z2334⟩,⟨Z3244,(R Z7298 u31 31),Z3244,Z3244⟩⟩,⟨⟨(R u15 Z613 15),Z4676,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1763 u106 106),(R Z5794 u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2639,Z6787,Z2639,Z2639⟩,⟨Z3575,(R Z7455 u31 31),Z3575,Z3575⟩⟩,⟨⟨(R u86 Z897 86),(R Z5297 u112 112),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1961,Z6042,Z1961,Z1961⟩,⟨Z2806,(R Z6942 u46 46),Z2806,Z2806⟩,⟨Z3786,(R (R Z7659 u31 31) u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4306 u90 90) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,Z5487,Z1161,Z1161⟩,⟨Z2210,Z6350,Z2210,Z2210⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7198 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4574 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1399 32),Z5672,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u15 Z2411 15),Z6656,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3337,Z7350,Z3337,Z3337⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4720,(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1818,(R Z5822 u112 112),Z1818,Z1818⟩,⟨(R u124 Z2694 124),Z6857,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3619,(R Z7475 u46 46),Z3619,Z3619⟩⟩,⟨⟨Z961,(R (R Z5353 u90 90) u106 106),Z961,Z961⟩,⟨(R u103 Z2007 103),Z6126,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7013,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,⟨Z3832,(R Z7699 u31 31),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R (R Z7704 u31 31) u64 64),(R u1 Z9 1)⟩,⟨Z969,(R Z5359 u90 90),Z969,Z969⟩,⟨(R u103 Z2012 103),Z6148,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2883 u64 64),(R Z7031 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z4334,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1169,(R Z5493 u112 112),Z1169,Z1169⟩,⟨Z2219,Z6374,Z2219,Z2219⟩,⟨(R u121 Z3039 121),Z7224,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4586 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 Z1429 124),(R Z5678 u126 126),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u103 Z2438 103),Z6666,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3353,(R Z7367 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z5196 u90 90),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u4 Z1831 4),Z5831,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2706 124),(R Z6868 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3637,Z7480,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R Z7782 u31 31),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z5393 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2042,Z6213,Z2042,Z2042⟩,⟨(R u57 Z2916 57),Z7076,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z4384 u93 93) u106 106),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1212 86),(R (R Z5530 u93 93) u126 126),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2242,(R Z6448 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3097 124),(R Z7260 u31 31),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4622 u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1623 32),(R Z5707 u126 126),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6708 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3418,Z7400,Z3418,Z3418⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z5229 u93 93),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨Z1871,(R Z5864 u126 126),Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z6905,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3713,(R Z7545 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4219,(R Z7813 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5424 u93 93) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2086 57),Z6272,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),Z7147,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4477,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1313 u30 30),(R Z5558 u93 93),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2318 u46 46),Z6514,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7282 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4649 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1706,(R (R Z5777 u106 106) u126 126),Z1706,Z1706⟩,⟨Z2605,(R Z6760 u46 46),Z2605,Z2605⟩,⟨Z3505,(R Z7433 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),Z5281,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z6002,Z1931,Z1931⟩,⟨(R u53 Z2755 53),Z6929,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3758,Z7620,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4258 u90 90) u93 93),(R Z7841 u64 64),(R u68 Z161 68)⟩,⟨Z1129,(R (R Z5471 u106 106) u126 126),Z1129,Z1129⟩,⟨(R Z2157 u46 46),Z6326,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2956 57),Z7185,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4510,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1381,(R Z5580 u93 93),Z1381,Z1381⟩,⟨Z2345,Z6618,Z2345,Z2345⟩,⟨Z3258,Z7305,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z634 78),Z4690,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1787 u39 39),(R Z5801 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2663,(R Z6805 u64 64),Z2663,Z2663⟩,⟨Z3589,(R (R Z7460 u31 31) u64 64),Z3589,Z3589⟩⟩,⟨⟨Z930,(R (R Z5320 u90 90) u112 112),Z930,Z930⟩,⟨Z1966,Z6070,Z1966,Z1966⟩,⟨(R u53 Z2819 53),(R Z6973 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3797,(R Z7674 u46 46),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,Z7713,(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2018 103),Z6162,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2892,(R Z7035 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z202 65),Z4346,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,Z5499,Z1177,Z1177⟩,⟨Z2224,Z6394,Z2224,Z2224⟩,⟨(R u124 Z3084 124),Z7233,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z456,Z4592,Z456,Z456⟩,⟨(R (R Z1469 u30 30) u31 31),Z5683,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6678,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3373,(R Z7382 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z5201 u90 90) u112 112),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1837 4),(R Z5838 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,(R Z6877 u64 64),Z2715,Z2715⟩,⟨Z3645,(R (R Z7485 u46 46) u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3966 u126 126),(R (R (R Z7793 u31 31) u46 46) u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5401 u90 90) u112 112) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2052 u39 39),Z6226,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2921 57),Z7080,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4398 u93 93),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R Z1233 u96 96),(R (R (R Z5544 u93 93) u106 106) u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2253,Z6470,Z2253,Z2253⟩,⟨(R u124 Z3101 124),(R (R Z7264 u31 31) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z546,Z4633,Z546,Z546⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z5760 u106 106),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6716,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,(R Z7410 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5234 u93 93),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5923,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2742 117),Z6910,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3721,Z7567,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4226 u112 112),(R Z7822 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z5430 u93 93),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R u57 Z2097 57),Z6286,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2940 121),(R Z7163 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4486 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1363 u31 31),(R Z5562 u93 93),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2322,(R Z6532 u64 64),Z2322,Z2322⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7289 u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4658 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1729,(R (R Z5784 u106 106) u126 126),Z1729,Z1729⟩,⟨Z2611,Z6764,Z2611,Z2611⟩,⟨Z3546,Z7439,Z3546,Z3546⟩⟩,⟨⟨Z873,Z5288,Z873,Z873⟩,⟨(R Z1948 u46 46),(R Z6016 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2761 53),Z6934,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3762,Z7641,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4282 u90 90),(R (R Z7845 u46 46) u64 64),(R u68 Z165 68)⟩,⟨Z1141,Z5477,Z1141,Z1141⟩,⟨Z2194,(R Z6334 u46 46),Z2194,Z2194⟩,⟨(R u57 Z3011 57),Z7190,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4558 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,(R Z5663 u106 106),Z1389,Z1389⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z6628 u64 64),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),Z7335,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4702 u126 126),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u103 Z1796 103),(R Z5812 u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2672,(R Z6825 u46 46),Z2672,Z2672⟩,⟨Z3595,(R Z7464 u46 46),Z3595,Z3595⟩⟩,⟨⟨Z941,(R (R Z5331 u90 90) u93 93),Z941,Z941⟩,⟨Z1972,Z6094,Z1972,Z1972⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6989,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,⟨Z3806,Z7679,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R Z7722 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R (R Z5381 u90 90) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2024 103),Z6176,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2903,Z7048,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z214 65),Z4354,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1181,(R Z5508 u126 126),Z1181,Z1181⟩,⟨Z2233,(R Z6414 u31 31),Z2233,Z2233⟩,⟨(R u124 Z3089 124),Z7241,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z493,Z4604,Z493,Z493⟩,⟨(R Z1473 u31 31),(R Z5688 u112 112),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2472,(R Z6688 u64 64),Z2472,Z2472⟩,⟨Z3380,(R Z7391 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z710 15),Z5216,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1853 68),(R Z5843 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),(R Z6883 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3675,(R Z7492 u31 31),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4196,(R Z7802 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5408 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2057 103),Z6236,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2928 57),(R Z7094 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4414 u93 93) u126 126),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u57 Z1248 57),(R (R (R Z5549 u93 93) u106 106) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u60 60),Z6486,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3105,Z7269,Z3105,Z3105⟩⟩,⟨⟨(R u4 Z555 4),(R Z4641 u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),(R (R Z5766 u106 106) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,Z6734,Z2579,Z2579⟩,⟨Z3467,Z7420,Z3467,Z3467⟩⟩,⟨⟨(R u32 Z778 32),(R Z5251 u112 112),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5966,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2747 117),Z6915,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3729,(R Z7579 u31 31),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4238,(R Z7831 u64 64),(R u4 Z152 4)⟩,⟨(R u86 Z1115 86),(R Z5447 u112 112),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u121 Z2123 121),Z6298,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R Z7172 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4496,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1370,(R (R Z5567 u93 93) u112 112),Z1370,Z1370⟩,⟨Z2328,(R Z6590 u31 31),Z2328,Z2328⟩,⟨(R (R Z3234 u31 31) u64 64),Z7294,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4670 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1760 u106 106),Z5790,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,Z6782,Z2623,Z2623⟩,⟨Z3563,(R Z7443 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z888,(R Z5293 u112 112),Z888,Z888⟩,⟨Z1952,(R Z6026 u64 64),Z1952,Z1952⟩,⟨(R u117 Z2785 117),Z6939,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3778,(R (R Z7656 u31 31) u46 46),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4291 u90 90),(R (R Z7850 u46 46) u64 64),(R u68 Z169 68)⟩,⟨Z1157,Z5483,Z1157,Z1157⟩,⟨Z2199,Z6342,Z2199,Z2199⟩,⟨(R u57 Z3015 57),Z7195,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4566 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1393,(R Z5668 u106 106),Z1393,Z1393⟩,⟨(R u15 Z2405 15),(R Z6650 u64 64),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3323,(R Z7342 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z687 78),(R Z4714 u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1805,(R Z5818 u112 112),Z1805,Z1805⟩,⟨(R Z2691 u60 60),(R Z6838 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3615,Z7472,Z3615,Z3615⟩⟩,⟨⟨Z954,(R (R Z5336 u90 90) u93 93),Z954,Z954⟩,⟨Z1976,Z6114,Z1976,Z1976⟩,⟨(R u117 Z2845 117),(R Z7006 u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3827,(R (R Z7684 u46 46) u64 64),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R Z7728 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5389 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2028 103),Z6202,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2907,Z7070,Z2907,Z2907⟩⟩,⟨⟨Z228,Z4366,Z228,Z228⟩,⟨(R u32 Z1202 32),(R (R Z5525 u93 93) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2238,Z6430,Z2238,Z2238⟩,⟨(R u124 Z3093 124),Z7245,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z517,(R Z4614 u126 126),Z517,Z517⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),Z5693,(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6697 u46 46) u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3412,Z7395,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z5225 u93 93) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1860 68),(R Z5849 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),(R Z6900 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3696,(R Z7511 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4208,(R Z7808 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5419 u93 93),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2066 103),(R Z6258 u31 31),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2932 121),Z7123,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4418 u93 93),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1296,(R Z5553 u93 93),Z1296,Z1296⟩,⟨(R (R Z2290 u106 106) u112 112),Z6502,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7277 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4645,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1692 65),(R (R Z5770 u106 106) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,(R Z6744 u46 46),Z2598,Z2598⟩,⟨Z3493,Z7428,Z3493,Z3493⟩⟩,⟨⟨Z833,(R Z5273 u106 106),Z833,Z833⟩,⟨(R u117 Z1917 117),Z5982,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z6921,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3738,(R (R Z7604 u31 31) u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4248 u126 126),Z7835,(R u4 Z157 4)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R Z5465 u106 106),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R Z2131 u106 106),(R Z6316 u31 31),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2952 57),(R Z7179 u31 31),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4505 u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1375,(R (R Z5575 u93 93) u126 126),Z1375,Z1375⟩,⟨Z2336,Z6602,Z2336,Z2336⟩,⟨Z3245,Z7300,Z3245,Z3245⟩⟩,⟨⟨(R u15 Z615 15),Z4678,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1764 u106 106),Z5795,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2649,Z6788,Z2649,Z2649⟩,⟨Z3577,(R Z7456 u31 31),Z3577,Z3577⟩⟩,⟨⟨(R u86 Z903 86),(R Z5308 u126 126),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1962,Z6046,Z1962,Z1962⟩,⟨(R u53 Z2807 53),Z6943,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3787,(R Z7663 u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4310 u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,(R Z5488 u112 112),Z1163,Z1163⟩,⟨Z2212,Z6354,Z2212,Z2212⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7199,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4576 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1400 32),(R Z5673 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2413,(R Z6658 u46 46),Z2413,Z2413⟩,⟨Z3339,(R Z7352 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z691 78),(R Z4730 u126 126),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1822 4),Z5824,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2697 124),(R Z6859 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3620,Z7476,Z3620,Z3620⟩⟩,⟨⟨Z964,(R Z5354 u90 90),Z964,Z964⟩,⟨(R u103 Z2008 103),(R Z6134 u31 31),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2859,(R Z7021 u64 64),Z2859,Z2859⟩,⟨Z3833,(R Z7700 u31 31),Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29892 ok29892)
