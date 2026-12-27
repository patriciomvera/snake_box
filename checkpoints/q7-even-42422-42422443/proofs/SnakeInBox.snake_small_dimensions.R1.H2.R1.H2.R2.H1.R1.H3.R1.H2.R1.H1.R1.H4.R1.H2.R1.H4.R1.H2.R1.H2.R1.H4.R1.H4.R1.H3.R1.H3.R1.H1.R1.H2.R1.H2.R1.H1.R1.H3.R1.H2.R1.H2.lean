import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s32766 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 1135024762163740700) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1135024762163740726) (lf 15638012101) (lf 15638012101)) (node (lf 1941733) (lf 6493974566855176880140) (lf 1941733) (lf 1941733))) (node (node (lf 1138699) (lf 136350046150776) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 963882481047224396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079625) (lf 9298122895628379537484) (lf 16175079625) (lf 16175079625)) (node (lf 8389566565) (lf 7010501419716539875348) (lf 8389566565) (lf 8389566565))) (node (node (lf 83572884127876) (lf 1135009369000722437) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730989123407855638) (lf 7896125293534955274286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 9298276023513268551766) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 127554087092256) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819095695) (lf 123155906297884) (lf 12819095695) (lf 12819095695)) (node (lf 12685090993) (lf 9298086853637220974644) (lf 12685090993) (lf 12685090993)) (node (lf 1908841) (lf 10067140630) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 972886377472131142) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 1144046255204073500) (lf 12550758563) (lf 12550758563)) (node (lf 1663115) (lf 112162668904506) (lf 1663115) (lf 1663115)) (node (lf 17114734831) (lf 104463000387596) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887797112474236461060) (lf 1116988373152940037) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16174686377) (lf 16107421808) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587207) (lf 8412724217184495861838) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 108861583835156) (lf 8523800663) (lf 8523800663))) (node (node (lf 963857191810515078) (lf 15033491552) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16711622825) (lf 8855401021365870575662) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 9372026978707803340900) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 104464745218086) (lf 3293449) (lf 3293449))) (node (node (lf 1008894837821472912) (lf 12080021532) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161600707) (lf 8486511179185817124916) (lf 14161600707) (lf 14161600707)) (node (lf 136904835915945) (lf 1022420480512458788) (lf 136904835915945) (lf 136904835915945)) (lf 3293509))) (node (node (node (lf 122887) (lf 98965106622492) (lf 122887) (lf 122887)) (node (lf 846773498378748044) (lf 837768497341087796) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14832738445) (lf 139650460008506) (lf 14832738445) (lf 14832738445)) (node (lf 16175194345) (lf 82472901722126) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973581) (lf 1035926879268028468) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 1117019162029260902) (lf 33538930286613) (lf 33538930286613)) (node (lf 972895731106496662) (lf 138552827412566) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905775456441) (lf 101165136543766) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805780629) (lf 17046683655) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860085) (lf 9372080992216517935150) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 1022407284762116108) (lf 1876195) (lf 1876195)) (node (lf 3227927) (lf 7010609525898806263864) (lf 3227927) (lf 3227927))) (node (node (lf 125906229436579) (lf 139646432886812) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151028807) (lf 927843783054671926) (lf 56630151028807) (lf 56630151028807)) (node (lf 893003) (lf 1022421581634715708) (lf 893003) (lf 893003)) (lf 3227993))) (node (node (node (lf 1106053) (lf 95668115906606) (lf 1106053) (lf 1106053)) (node (lf 97318524510351) (lf 126454441230390) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040714383) (lf 9372062984415078187066) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395718072385586) (lf 104463134605326) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 131950321729590) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 11677384750) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509769) (lf 139653412798566) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050675347548) (lf 8117360113933724549152) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 33537319477269) (lf 1135033558861054054) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216672815) (lf 9150422829054728552500) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 1022413882368851988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162407) (lf 118759872987196) (lf 3162407) (lf 3162407))) (node (node (lf 1035923583015338118) (lf 13825064988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 1035941170838618166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 1859678) (lf 1859755) (lf 1859755)) (lf 3359079)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 15637815465) (lf 1144037459110920220) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 1135030259721961526) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 87970325725196) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 95666437537838) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 13825720398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080977173958426768) (lf 9372062994310682837068) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16712114405) (lf 8117360107336654782484) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 1144016568860000314) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 8486430111093989425198) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718491165) (lf 8855464099248444571744) (lf 68725718491165) (lf 68725718491165)) (node (lf 17114775742) (lf 101166076067876) (lf 17114775742) (lf 17114775742))) (node (node (lf 53328528777233) (lf 136350046027804) (lf 53328528777233) (lf 53328528777233)) (node (lf 855787295642878112) (lf 125356405981236) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 66528037642343) (lf 1022418281220735008) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227961) (lf 127556637229126) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 12684976293) (lf 810743601041932334) (lf 12684976293) (lf 12684976293)) (node (lf 12249124504285601153092) (lf 113262180548666) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911055) (lf 108861046964236) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 1135002772669693998) (lf 1171471) (lf 1171471)) (node (lf 3959857203) (lf 1008923974879150166) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 9298185947122674466894) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 120956211920916) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410071) (lf 15436128358) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 8412724199592309817390) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555800609) (lf 9298240003512342544486) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260685) (lf 120957419880486) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 1144013269854748700) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 8486529193584326639668) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899593) (lf 1022425978204897318) (lf 136904835899593) (lf 136904835899593)) (lf 3260743))) (node (node (node (lf 1171591) (lf 102263641554972) (lf 1171591) (lf 1171591)) (node (lf 1062952877562298508) (lf 963869286907691060) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707854107422429315212) (lf 9298122885732774887482) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145137) (lf 87970459942926) (lf 16175145137) (lf 16175145137))) (node (node (lf 3288473613) (lf 1135006071204577332) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 1144050655398183032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 131956428636256) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641107641) (lf 846759199626461206) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563942553) (lf 1035945571099918422) (lf 14563942553) (lf 14563942553)) (node (lf 1548475) (lf 963869282075590708) (lf 1548475) (lf 1548475)) (node (lf 1876069) (lf 1022438071088152588) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 118759604551736) (lf 3375389) (lf 3375389))) (node (node (lf 8412526037914533249156) (lf 963872580610506780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 1026922976333217846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 15235268670) (lf 909355) (lf 909355)) (lf 3277151))) (node (node (node (lf 1646727) (lf 98966650806324) (lf 1646727) (lf 1646727)) (node (lf 105015240155279) (lf 139648580960310) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174932173) (lf 123158993305676) (lf 16174932173) (lf 16174932173)) (node (lf 2007219) (lf 120955809267726) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 139646903238710) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1116988373153005614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043033) (lf 138555109113976) (lf 136903762043033) (lf 136903762043033)) (node (lf 114852565098911132447113276) (lf 101165807632416) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384602653) (lf 1135039056419192944) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819226783) (lf 112162266251316) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 1022435872601735188) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408175) (lf 127555966140476) (lf 3408175) (lf 3408175))) (node (node (lf 3825541159) (lf 1135020364117164060) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 14362001462) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 7969633027961332547596) (lf 7584194661) (lf 7584194661)) (lf 3506535)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 1135032458745249820) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 1117019159478976566) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 96766418878476) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 918829990421299246) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 1035941174596911182) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 126457662455886) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 101165002326036) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256777044238889312262) (lf 963882479503720524) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11511025036863824265240) (lf 123156980039726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103322218701) (lf 9298194964217533874272) (lf 139103322218701) (lf 139103322218701)) (node (lf 3482023) (lf 120957285662756) (lf 3482023) (lf 3482023))) (node (node (lf 1297089471455658000) (lf 837765192095219740) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 104465954111648) (lf 139650057355316) (lf 104465954111648) (lf 104465954111648)) (node (lf 66528037642281) (lf 1022435873407041568) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 14764720220) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106501) (lf 3473791) (lf 106501) (lf 106501)) (node (lf 11879620749) (lf 927837191353778222) (lf 11879620749) (lf 11879620749)) (node (lf 12249124504285601103884) (lf 9298086856935755857978) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040714415) (lf 9396011020) (lf 16040714415) (lf 16040714415))) (node (node (lf 96217938927759) (lf 837768495663366196) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170915) (lf 1117010365936238678) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 9298276019115222040654) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 8117288050842128351254) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893717) (lf 16644087928) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909034) (lf 9371954891426951331886) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401323098144) (lf 9372081023002843512934) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260687) (lf 103365904662576) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 442396) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 8855473082258443518004) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579048063176) (lf 1022420481317765168) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408207))) (node (node (node (lf 139271) (lf 117656804573212) (lf 139271) (lf 139271)) (node (lf 34637904994343) (lf 1144013272002838580) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920488879339946054) (lf 9298167921729048674362) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 958547) (lf 91268994875406) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 102263507337270) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 98967723868206) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348761) (lf 126459138850916) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521802424) (lf 108861718052886) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302675) (lf 1080989263820882020) (lf 1302675) (lf 1302675)) (node (lf 16980091067) (lf 1144013269854765108) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132933) (lf 1022405085873045518) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244321) (lf 7305766440476973973564) (lf 3244321) (lf 3244321))) (node (node (lf 88859811084653856798556166) (lf 1135009369000722460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486189767) (lf 1144016568389681206) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958125) (lf 124807858077766) (lf 1958125) (lf 1958125)) (lf 3408225))) (node (node (node (lf 1646725) (lf 112160790339660) (lf 1646725) (lf 1646725)) (node (lf 105015105904783) (lf 963872585442574394) (lf 105015105904783) (lf 105015105904783)) (node (lf 16175079631) (lf 136353133035596) (lf 16175079631) (lf 16175079631)) (node (lf 1859795) (lf 6789077440436839301140) (lf 1859795) (lf 1859795))) (node (node (lf 1466515) (lf 12483338298) (lf 1466515) (lf 1466515)) (node (lf 9002857885867424645268) (lf 102266258800686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008925627905540248) (lf 8855446079352376918102) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104597278908) (lf 855771896439357472) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 51131384569869) (lf 1144052852743716988) (lf 51131384569869) (lf 51131384569869)) (node (lf 140200551768223) (lf 8855355988668131672116) (lf 140200551768223) (lf 140200551768223)) (node (lf 135805324288167) (lf 1022405086409916438) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178801) (lf 118760007204926) (lf 3178801) (lf 3178801))) (node (node (lf 7046766629) (lf 15301640220) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 16107044918) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 5903624713299868942348) (lf 7315693645) (lf 7315693645)) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 1532075) (lf 1135033558256893980) (lf 1532075) (lf 1532075)) (node (lf 13893198019) (lf 1144046255204073526) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 8117414146134136815628) (lf 8523735119) (lf 8523735119))) (node (node (lf 42333143965709) (lf 963865986829303854) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450153) (lf 14362591318) (lf 1450153) (lf 1450153)) (node (lf 1728707) (lf 139651802185806) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 103364025614356) (lf 8121147495) (lf 8121147495))) (node (node (lf 711652314142883974) (lf 1135020364721520718) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622745) (lf 136351119769646) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701903) (lf 9372081019704308629600) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178761) (lf 6936804525309719674918) (lf 3178761) (lf 3178761))) (node (node (lf 10805829777) (lf 1135002771930857500) (lf 10805829777) (lf 10805829777)) (node (lf 5570601027) (lf 9150548929844295155764) (lf 5570601027) (lf 5570601027)) (node (lf 136905372803303) (lf 15235022880) (lf 136905372803303) (lf 136905372803303)) (lf 3350935))) (node (node (node (lf 1155205) (lf 10604306460) (lf 1155205) (lf 1155205)) (node (lf 15906250893) (lf 1116988375703683118) (lf 15906250893) (lf 15906250893)) (node (lf 14832738501) (lf 126456320278586) (lf 14832738501) (lf 14832738501)) (node (lf 13577312605488510992432) (lf 8559955861018387841038) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842263877932630150) (lf 12080021511) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837768498751226002) (lf 1144037461258649696) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 125358687682646) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 91269531746326) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893333) (lf 16912449543) (lf 10268893333) (lf 10268893333)) (node (lf 12819325099) (lf 9298239972726016966702) (lf 12819325099) (lf 12819325099)) (node (lf 15101272225) (lf 1022395190134030348) (lf 15101272225) (lf 15101272225)) (node (lf 3277077) (lf 118759067680816) (lf 3277077) (lf 3277077))) (node (node (lf 10773348921001831055364) (lf 126450682740764) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026932878448541828) (lf 9372026952319524274228) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9150666052579047833768) (lf 15235153968) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424599))) (node (node (node (lf 335889) (lf 136348368306204) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 1294390) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893198023) (lf 9371972912422530613306) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 101164599672846) (lf 974899) (lf 974899))) (node (node (lf 1187981) (lf 1105974) (lf 1187981) (lf 1187981)) (node (lf 103916265447573) (lf 9150395804158429397038) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769369) (lf 139653278580836) (lf 66526963769369) (lf 66526963769369)) (node (lf 1024123) (lf 127553416003606) (lf 1024123) (lf 1024123))) (node (node (lf 1532051) (lf 1144039658604183652) (lf 1532051) (lf 1532051)) (node (lf 1564735) (lf 7896044232040197341236) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 1022435872199081998) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178789) (lf 7969885255928744820796) (lf 3178789) (lf 3178789))) (node (node (lf 783718705347707014) (lf 1026932871938015260) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023044291) (lf 1135019264605519926) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958115) (lf 1044959922616074328) (lf 1958115) (lf 1958115)) (lf 3375461))) (node (node (node (lf 1384601) (lf 117658348077063) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 1116994972773449786) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174915785) (lf 8412679180088710447180) (lf 16174915785) (lf 16174915785)) (node (lf 2007157) (lf 6936696429023057936404) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 1026922978548154426) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772698647) (lf 9150422825756193669166) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454455960) (lf 9371972927815693402198) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 69826438225983) (lf 118757993938976) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819112095) (lf 10603642908) (lf 12819112095) (lf 12819112095)) (node (lf 12819341473) (lf 7896134304032744914996) (lf 12819341473) (lf 12819341473)) (node (lf 9076870068535266394310) (lf 1022425977131155478) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 127556100358206) (lf 3309873) (lf 3309873))) (node (node (lf 11342766245) (lf 16912449564) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 1008923970718318646) (lf 14564270279) (lf 14564270279)) (node (lf 16175177933) (lf 8117234002149041668108) (lf 16175177933) (lf 16175177933)) (lf 3408241))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (node (lf 12416524453) (lf 1144031961552699420) (lf 12416524453) (lf 12416524453)) (node (lf 1777865) (lf 1144031961552699446) (lf 1777865) (lf 1777865)) (node (lf 16980484301) (lf 6936696424625011425292) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 138549069389948) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 1026932875830526028) (lf 1450033) (lf 1450033)) (node (lf 16175079569) (lf 9371909871923351961676) (lf 16175079569) (lf 16175079569)) (node (lf 8389566517) (lf 90169885884436) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 1135009369605242938) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104703966975552176150) (lf 9298077843139431333934) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 68725987057741) (lf 9372062999808240975958) (lf 68725987057741) (lf 68725987057741)) (node (lf 115457101795695841518534718) (lf 91270471270436) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 855771900802154638) (lf 125354929586204) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12685090977) (lf 9371873829932193398836) (lf 12685090977) (lf 12685090977)) (node (lf 62129454243941) (lf 15234940950) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522871) (lf 118760544075846) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 11879669925) (lf 1135043453861691420) (lf 11879669925) (lf 11879669925)) (node (lf 1679437) (lf 7896125300132025040954) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 7969876222341210996748) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758472331) (lf 1116988374025961518) (lf 13758472331) (lf 13758472331)) (node (lf 16174686353) (lf 16644292728) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587159) (lf 8855446074954330406990) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800631) (lf 972858889681436692) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 15301910628) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9150548926545760272430) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051161) (lf 9298276031209849946212) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326217) (lf 8117459196424061763622) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 1008905279020367900) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 8855446060660679245876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803301) (lf 15235055652) (lf 136905372803301) (lf 136905372803301)) (lf 3342661))) (node (node (node (lf 188423) (lf 8925921308) (lf 188423) (lf 188423)) (node (lf 1062952877965000868) (lf 918833290633904180) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 15906480269) (lf 8265105217603160948794) (lf 15906480269) (lf 15906480269)) (node (lf 16175194289) (lf 6493974567954688507918) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214731791) (lf 1080962875541815348) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 1135033560538775654) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068054) (lf 139652339056726) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775325369) (lf 7010609507207108591638) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416393365) (lf 17046757502) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 837768490630168628) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892579) (lf 1022408384273760268) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 103366441533496) (lf 3277079) (lf 3277079))) (node (node (lf 12148088997) (lf 918836583665713180) (lf 12148088997) (lf 12148088997)) (node (lf 56630687899719) (lf 12482723894) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 1044959920737026108) (lf 892971) (lf 892971)) (lf 3277145))) (node (node (node (lf 1187975) (lf 95668115193863) (lf 1187975) (lf 1187975)) (node (lf 105015240155303) (lf 131951999451190) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071970524325265550) (lf 9372080998813587701818) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023669) (lf 107761669537806) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 136348368306230) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 963865983540707374) (lf 103915996881045) (lf 103915996881045)) (node (lf 136904298930391) (lf 136355548954736) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020088513050675347516) (lf 96767761055776) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 51129505521685) (lf 1135033558995271782) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819325103) (lf 9297996781644673400884) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 1022418280415428628) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 990895278423507004) (lf 3227943) (lf 3227943))) (node (node (lf 1384489) (lf 1008919572671741980) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 1080977167783411766) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1663147) (lf 15571116136) (lf 1663147) (lf 1663147)) (lf 3408231)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 1035953265466703900) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 1144037459110920246) (lf 5302231115) (lf 5302231115)) (node (lf 7584211047) (lf 8117315066942334484492) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624254603) (lf 95666571755566) (lf 13624254603) (lf 13624254603)) (node (lf 1369155862660448272) (lf 963883580558852174) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1080987069697327248) (lf 9372081008709192351820) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16712114357) (lf 96766955749396) (lf 16712114357) (lf 16712114357))) (node (node (lf 10256632912558071889926) (lf 1144016568994218042) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 66524279136297) (lf 9298086850338686091310) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305037) (lf 9298185957018279116896) (lf 15101305037) (lf 15101305037)) (node (lf 17114710206) (lf 7010609514903689986084) (lf 17114710206) (lf 17114710206))) (node (node (lf 1297054836503805968) (lf 138549069316124) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 104466222612656) (lf 131953475846196) (lf 104466222612656) (lf 104466222612656)) (node (lf 66528037642341) (lf 1022420480244023328) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 120960775323736) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 11476967565) (lf 95668115259438) (lf 11476967565) (lf 11476967565)) (node (lf 12249052438445024641036) (lf 7896134307331279798330) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911023) (lf 118756651761676) (lf 16040911023) (lf 16040911023))) (node (node (lf 43433863553039) (lf 1144009971790233646) (lf 43433863553039) (lf 43433863553039)) (node (lf 3557187603) (lf 1026938373388664918) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 9298194954321929224270) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 9932881940) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893719) (lf 15436144742) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751533025091634) (lf 8486511175887282241582) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1585320401457348696) (lf 9372026979807314968678) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162383) (lf 11140841510) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 102258474139676) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 8855464075059188760628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899561) (lf 1022435873809694758) (lf 136904835899561) (lf 136904835899561)) (lf 3293511))) (node (node (node (lf 1237127) (lf 229381) (lf 1237127) (lf 1237127)) (node (lf 1062952877964951692) (lf 1035926880945750068) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1695823) (lf 9371909862027747311674) (lf 1695823) (lf 1695823)) (node (lf 1085498367919587504) (lf 8560027918612425900046) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288604689) (lf 1144013269854748677) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 1144052854421438588) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 136354475212896) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 103364159832086) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139161) (lf 1117010364392734806) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 1008905279020384308) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 124803965763596) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473693) (lf 120958627840056) (lf 3473693) (lf 3473693))) (node (node (lf 1368103) (lf 1008908577555300380) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 1080966172666970166) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811051) (lf 15235317828) (lf 811051) (lf 811051)) (lf 3318163))) (node (node (node (lf 1187973) (lf 10604290102) (lf 1187973) (lf 1187973)) (node (lf 131403519221903) (lf 918836589168787514) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893214353) (lf 125358016593996) (lf 13893214353) (lf 13893214353)) (node (lf 2023651) (lf 9530228750) (lf 2023651) (lf 2023651))) (node (node (lf 1237139) (lf 139647037456438) (lf 1237139) (lf 1237139)) (node (lf 9002857885867424759956) (lf 1135002771930923054) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930377) (lf 139654620758136) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104127525053) (lf 8117414157129253093408) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537050976269) (lf 1144046255808168048) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325167) (lf 7896125296833490157620) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 1022438071625023508) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 891817186132803646) (lf 3440943) (lf 3440943))) (node (node (lf 7046766631) (lf 1144027563506122780) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 15033172022) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 8117206980551277395980) (lf 8389533805) (lf 8389533805)) (lf 3539303)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 3959775267) (lf 1144039658134208540) (lf 3959775267) (lf 3959775267)) (node (lf 13758980291) (lf 1135033558256894006) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 7231952416195958210572) (lf 8523735143) (lf 8523735143))) (node (node (lf 1400971) (lf 927837189676056622) (lf 1400971) (lf 1400971)) (node (lf 11879702697) (lf 1117005967889727566) (lf 11879702697) (lf 11879702697)) (node (lf 1761491) (lf 131955220676686) (lf 1761491) (lf 1761491)) (node (lf 1135043461982748852) (lf 7010609506107596963860) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 118207768879251) (lf 1144026464464650316) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511308765289750265880) (lf 125356003328046) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138553499295948) (lf 9371981940512506298464) (lf 138553499295948) (lf 138553499295948)) (node (lf 3514795) (lf 11006623780) (lf 3514795) (lf 3514795))) (node (node (lf 1297089471455625232) (lf 11677319196) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103366442483872) (lf 8412679166894570913844) (lf 103366442483872) (lf 103366442483872)) (node (lf 108807456308923179341512744) (lf 1022438072430329888) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440955) (lf 127558113624156) (lf 3440955) (lf 3440955)))) (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (node (lf 15906250917) (lf 11678236718) (lf 15906250917) (lf 15906250917)) (node (lf 14832738507) (lf 117660227125306) (lf 14832738507) (lf 14832738507)) (node (lf 9372026984762097385646) (lf 127552744914956) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113811198828687) (lf 927840488210939956) (lf 113811198828687) (lf 113811198828687)) (node (lf 12148170899) (lf 1135024764445753430) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 9372062995410194464846) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 87970996813846) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825475609) (lf 16643981319) (lf 3825475609) (lf 3825475609)) (node (lf 12819341499) (lf 9371972905825460846638) (lf 12819341499) (lf 12819341499)) (node (lf 15101305049) (lf 9298276037806919712880) (lf 15101305049) (lf 15101305049)) (node (lf 3326223) (lf 104465416306736) (lf 3326223) (lf 3326223))) (node (node (lf 8338730055520019054755) (lf 117653515976732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 9298194940028278063156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9150666052579048063144) (lf 1022425978875985968) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440975))) (node (node (node (lf 204807) (lf 125353386082332) (lf 204807) (lf 204807)) (node (lf 26941189316623) (lf 102265185058870) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 9371954898024021098554) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958515) (lf 8560081961807954444302) (lf 958515) (lf 958515))) (node (node (lf 1187983) (lf 112159112134710) (lf 1187983) (lf 1187983)) (node (lf 103915996995749) (lf 7896017207143898185774) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882121) (lf 131956697071716) (lf 66526426882121) (lf 66526426882121)) (node (lf 9187586568371679461560) (lf 118757322850326) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550660235) (lf 1117018060839911524) (lf 12550660235) (lf 12550660235)) (node (lf 1548469) (lf 7527109350565335220276) (lf 1548469) (lf 1548469)) (node (lf 134705812644037) (lf 1022413881966198798) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277089) (lf 855787289602146364) (lf 3277089) (lf 3277089))) (node (node (lf 88859811120682653817520134) (lf 1144016568389681180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 13690830902) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941731) (lf 15235334214) (lf 1941731) (lf 1941731)) (lf 3473761))) (node (node (node (lf 1253521) (lf 113260301967438) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 1026922980225876026) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101190289) (lf 138552156323916) (lf 15101190289) (lf 15101190289)) (node (lf 1859763) (lf 82473304375316) (lf 1859763) (lf 1859763))) (node (node (lf 1728659) (lf 12483354682) (lf 1728659) (lf 1728659)) (node (lf 31339772796967) (lf 7896044228741662457902) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454570648) (lf 9298167937122211463254) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139104060407996) (lf 104464342564896) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 10478164998020239958028) (lf 1144052852877934716) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1144019321196232862) (lf 9150503893848021368884) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108608413863) (lf 1022413882503069718) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211569) (lf 990896377935134782) (lf 3211569) (lf 3211569))) (node (node (lf 3825606697) (lf 15435874332) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 16643981366) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 6493920523659648335884) (lf 8389501005) (lf 8389501005)) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 1400971) (lf 1144040757645852700) (lf 1400971) (lf 1400971)) (node (lf 1695947) (lf 1135043453861691446) (lf 1695947) (lf 1695947)) (node (lf 8523735087) (lf 846753702068322316) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887580933094851559428) (lf 1026916381478387758) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16174686377) (lf 15033679968) (lf 16174686377) (lf 16174686377)) (node (lf 1728659) (lf 9150548944137946316878) (lf 1728659) (lf 1728659)) (node (lf 8121147479) (lf 855765299369590804) (lf 8121147479) (lf 8121147479))) (node (node (lf 7895918115861830975622) (lf 1135020364855738446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 138550143057966) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418639) (lf 9298194966416557129828) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211529) (lf 101166210285606) (lf 3211529) (lf 3211529))) (node (node (lf 15100813471) (lf 1144009971319816220) (lf 15100813471) (lf 15100813471)) (node (lf 13356277955) (lf 9298122882434240004148) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404873) (lf 1022408385884373028) (lf 132506789404873) (lf 132506789404873)) (lf 3547567))) (node (node (node (lf 1220741) (lf 95666437472284) (lf 1220741) (lf 1220741)) (node (lf 12684927117) (lf 1135002774213197870) (lf 12684927117) (lf 12684927117)) (node (lf 15906480325) (lf 131953878499386) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662171696) (lf 81373390077966) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7600842271574581174406) (lf 12080701492) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1482805) (lf 1035953269224816740) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 126458199326806) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 96767089967126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805780631) (lf 16912539772) (lf 10805780631) (lf 10805780631)) (node (lf 855787295844221098) (lf 9372026949020989390894) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709823844512) (lf 1022398488668962828) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326229) (lf 120958090969136) (lf 3326229) (lf 3326229))) (node (node (lf 11342749859) (lf 131948911968284) (lf 11342749859) (lf 11342749859)) (node (lf 1026932878649892996) (lf 9298276004821570879540) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150666052578913616040) (lf 1022420481854636088) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473751))) (node (node (node (lf 598033) (lf 136348502523932) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 117658348077110) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893197967) (lf 9298239979323086733370) (lf 13893197967) (lf 13893197967)) (node (lf 811091) (lf 8560136005003482988558) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 123154228576310) (lf 11879587985) (lf 11879587985)) (node (lf 134702859493557) (lf 9297969756748374245422) (lf 134702859493557) (lf 134702859493557)) (node (lf 12691792317210438467608) (lf 131956831289446) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1040507) (lf 90170691190816) (lf 1040507) (lf 1040507))) (node (node (lf 1532043) (lf 1144039658738401380) (lf 1532043) (lf 1532043)) (node (lf 34638576148527) (lf 8264979113515059462196) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229092) (lf 15234875406) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195173) (lf 891816086621175868) (lf 3195173) (lf 3195173))) (node (node (lf 8486285992611741450374) (lf 1080976068271767580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 13825065014) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958091) (lf 15235481688) (lf 1958091) (lf 1958091)) (lf 3391845))) (node (node (node (lf 1646745) (lf 117658348478550) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 1135009371282964538) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16175079629) (lf 8486466156383682871372) (lf 16175079629) (lf 16175079629)) (node (lf 8389599349) (lf 8117288049742616723476) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182728842672787832836) (lf 1035930177802911802) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638307581975) (lf 9297996778346138517550) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810643) (lf 9298194958719975735382) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 990879885260718112) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105014166282391) (lf 102265185058844) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819308721) (lf 8486430114392524308532) (lf 12819308721) (lf 12819308721)) (node (lf 9076870068535266394278) (lf 1022435872735952918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 108864805060676) (lf 3424565) (lf 3424565))) (node (node (lf 11879653543) (lf 17046683676) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 1035945568885194806) (lf 15638012103) (lf 15638012103)) (node (lf 1974509) (lf 666609716973174796) (lf 1974509) (lf 1974509)) (lf 3441009))))) (node (node (node (node (node (lf 90119) (lf 3424627) (lf 90119) (lf 90119)) (node (lf 15637749925) (lf 1026943867054456860) (lf 15637749925) (lf 15637749925)) (node (lf 1908937) (lf 1035951066443415606) (lf 1908937) (lf 1908937)) (node (lf 2072813) (lf 8117288045344570212364) (lf 2072813) (lf 2072813))) (node (node (lf 9597722763) (lf 138549069406332) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688721) (lf 1035940075085283404) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080987069697327304) (lf 9150611993433217990732) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 7852564533) (lf 8117315071340380995604) (lf 7852564533) (lf 7852564533))) (node (node (lf 98966046916740) (lf 1135009369000722439) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104730988573316399126) (lf 113261375242286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555702301) (lf 9372081014206750490710) (lf 53332555702301) (lf 53332555702301)) (node (lf 17114775790) (lf 96768029491236) (lf 17114775790) (lf 17114775790))) (node (node (lf 1318945) (lf 126454441230364) (lf 1318945) (lf 1318945)) (node (lf 12685025441) (lf 117659824472116) (lf 12685025441) (lf 12685025441)) (node (lf 66527500755045) (lf 1022408385615937568) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178809) (lf 120959567364166) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 12685025451) (lf 1144050653250650140) (lf 12685025451) (lf 12685025451)) (node (lf 51132458688581) (lf 9298077849736501100602) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194287) (lf 8560172032700990390284) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758505101) (lf 1116988374160179246) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 16912728188) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 9298167932724164952142) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 118757188632596) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 15301640199) (lf 1677910037) (lf 1677910037)) (node (lf 1116994424494424216) (lf 9298122879135705120814) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690051105) (lf 9372063007504822370404) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195149) (lf 108862791794726) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 1080962874132037660) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 9298167918430513791028) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 1022418281623388198) (lf 132506789388489) (lf 132506789388489)) (lf 3162439))) (node (node (node (lf 319495) (lf 9060139036) (lf 319495) (lf 319495)) (node (lf 1062946280492531852) (lf 927840489888661556) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 121509793800333) (lf 8855401027962940342330) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177961) (lf 7969714093854136991758) (lf 16175177961) (lf 16175177961))) (node (node (lf 3288473615) (lf 1116991672560844852) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 1135039058096914544) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 125359358771296) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641238745) (lf 7305757412386998288406) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563877013) (lf 1008923973335646294) (lf 14563877013) (lf 14563877013)) (node (lf 68723570810909) (lf 918833285130797108) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859779) (lf 1022420478901846028) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 104465953177656) (lf 3293463) (lf 3293463))) (node (node (lf 15369314469) (lf 927843783054671900) (lf 15369314469) (lf 15369314469)) (node (lf 56630687948871) (lf 963872580610506806) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 15235252284) (lf 909411) (lf 909411)) (lf 3342681))) (node (node (node (lf 1253511) (lf 95668115922990) (lf 1253511) (lf 1253511)) (node (lf 97318524477583) (lf 136350046027830) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893214409) (lf 113263388508236) (lf 13893214409) (lf 13893214409)) (node (lf 2007267) (lf 108861181181966) (lf 2007267) (lf 2007267))) (node (node (lf 1220755) (lf 138547391594550) (lf 1220755) (lf 1220755)) (node (lf 134702322458773) (lf 1008901980485500974) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509721) (lf 138554572243056) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020088513050675216444) (lf 7969822190140798730272) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 33537319477261) (lf 1144040758115811430) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325087) (lf 9371783757939645825076) (lf 12819325087) (lf 12819325087)) (node (lf 57731273252903) (lf 1022420479438716948) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260711) (lf 120958896275516) (lf 3260711) (lf 3260711))) (node (node (lf 2751782949) (lf 1080977167783411740) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 1117005965339246646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071986468854513834) (lf 5903597691702104670220) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3424615)))) (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 8560118009301034123428) (lf 1080989262411497500) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167996939) (lf 1135032458745249846) (lf 5167996939) (lf 5167996939)) (node (lf 8523751535) (lf 91268860657676) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171595) (lf 837765197128482862) (lf 1171595) (lf 1171595)) (node (lf 1450159) (lf 1008919576832639054) (lf 1450159) (lf 1450159)) (node (lf 1080987069697294480) (lf 117661569302606) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16980549861) (lf 7010591491709087449108) (lf 16980549861) (lf 16980549861))) (node (node (lf 10256777027746147745798) (lf 13691297868) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66524279136281) (lf 9371873826633658515502) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 9371972933313251541088) (lf 16980386013) (lf 16980386013)) (node (lf 140204243271870) (lf 103365099356196) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10625756950164750401552) (lf 139648580960284) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 104466222612640) (lf 136351522422836) (lf 104466222612640) (lf 104466222612640)) (node (lf 66527500738601) (lf 1022421579755667488) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309881) (lf 1044953867785846872) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 12684976269) (lf 837765198806204462) (lf 12684976269) (lf 12684976269)) (node (lf 12249124496039062568972) (lf 8265069188806141919290) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 990868890144440332) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961448974183116652550) (lf 1144009971924451374) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959873587) (lf 1035945572643422294) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 9371981930616901648462) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 127553281785876) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797333) (lf 16107217008) (lf 2214797333) (lf 2214797333)) (node (lf 11585104751533025091626) (lf 8855446057362144362542) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1585320401457348640) (lf 9298276032309361573990) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211535) (lf 127554489745446) (lf 3211535) (lf 3211535))) (node (node (lf 11476983971) (lf 112155286749212) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 9298185932829023305780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803273) (lf 15235072038) (lf 136905372803273) (lf 136905372803273)) (lf 3342663))) (node (node (node (lf 1368199) (lf 1089564) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 1116991674238566452) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 8412724206189379584058) (lf 43435743043599) (lf 43435743043599)) (node (lf 974965) (lf 90169483231246) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 1144013270325116980) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447603) (lf 6862999539014284247086) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332287348809) (lf 138553498501216) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121531563521933528) (lf 104463671476246) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7969822190145161576596) (lf 1135024762902249558) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107381) (lf 1080962874132054068) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280644) (lf 1044959917515800588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178785) (lf 12348801080) (lf 3178785) (lf 3178785))) (node (node (lf 56628540203047) (lf 1080966172666970140) (lf 56628540203047) (lf 56628540203047)) (node (lf 113812943986883) (lf 1116994970222805046) (lf 113812943986883) (lf 113812943986883)) (node (lf 614443) (lf 1022435875957178438) (lf 614443) (lf 614443)) (lf 3342687))) (node (node (node (lf 1253509) (lf 10604306486) (lf 1253509) (lf 1253509)) (node (lf 105015105904807) (lf 927843788423544890) (lf 105015105904807) (lf 105015105904807)) (node (lf 15101190345) (lf 126457528238156) (lf 15101190345) (lf 15101190345)) (node (lf 2023635) (lf 127552879132686) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 918836587491065914) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1144009971319881774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930329) (lf 139654889193596) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104597410012) (lf 846764697184600096) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 51129237020685) (lf 1135043454465704056) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325151) (lf 8412634130898297126964) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 124804502634516) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457327) (lf 108864402407486) (lf 3457327) (lf 3457327))) (node (node (lf 3288670245) (lf 14362001436) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 15301640246) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 78074720927756) (lf 7584194637) (lf 7584194637)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 1433771) (lf 1080990361923141660) (lf 1433771) (lf 1433771)) (node (lf 1679563) (lf 1144040757645852726) (lf 1679563) (lf 1679563)) (node (lf 7449927759) (lf 7969822179145682452492) (lf 7449927759) (lf 7449927759))) (node (node (lf 1663115) (lf 11678031918) (lf 1663115) (lf 1663115)) (node (lf 11879702673) (lf 1135020366399242318) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 136353267253326) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 8117414150532183326740) (lf 2023543) (lf 2023543))) (node (node (lf 118208171548823) (lf 13825531982) (lf 118208171548823) (lf 118208171548823)) (node (lf 11511308765289616048152) (lf 126455514972206) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690001999) (lf 9298240000213807661152) (lf 53332690001999) (lf 53332690001999)) (node (lf 3547567) (lf 127554355527716) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164750401552) (lf 1008901980485435420) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1597507) (lf 8486466143189543338036) (lf 1597507) (lf 1597507)) (node (lf 132506789404901) (lf 124805307940896) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473723) (lf 15570108510) (lf 3473723) (lf 3473723)))) (node (node (node (lf 303109) (lf 3539327) (lf 303109) (lf 303109)) (node (lf 12685025421) (lf 963865988372807726) (lf 12685025421) (lf 12685025421)) (node (lf 13758980237) (lf 123157785346106) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 7969660050658608447502) (lf 1974385) (lf 1974385))) (node (node (lf 6420178585566483398790) (lf 927840488345157684) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550824099) (lf 1144031963700510806) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 9372081009808703979598) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 90170020102166) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972959257) (lf 16644104312) (lf 5972959257) (lf 5972959257)) (node (lf 12685107379) (lf 9298194936729743179822) (lf 12685107379) (lf 12685107379)) (node (lf 123709890961569) (lf 9372081028500401651824) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195157) (lf 107763951239216) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 123151745204252) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9371981916323250487348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 1022435874480783408) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457359))) (node (node (node (lf 598023) (lf 126452897726492) (lf 598023) (lf 598023)) (node (lf 34637904994319) (lf 112160789856310) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920488879339945998) (lf 9150611983537613340730) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 974947) (lf 96766553096206) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 112159246352438) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 8264952088618760306734) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882073) (lf 136354743648356) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531562716496056) (lf 120956346138646) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1302667) (lf 1117018059967332359) (lf 1302667) (lf 1302667)) (node (lf 16980091061) (lf 7600896326860307644468) (lf 16980091061) (lf 16980091061)) (node (lf 134705812644005) (lf 1022420479036063758) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293473) (lf 104466221613116) (lf 3293473) (lf 3293473))) (node (node (lf 127005338443943) (lf 13690830876) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393151171) (lf 963882476215304246) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941707) (lf 1022438076188426328) (lf 1941707) (lf 1941707)) (lf 3490145))) (node (node (node (lf 1384593) (lf 1294471) (lf 1384593) (lf 1384593)) (node (lf 131404458746023) (lf 1035930179480633402) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174932113) (lf 139651667968076) (lf 16174932113) (lf 16174932113)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 1008908580038639674) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 8264979110216524578862) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117012018962432152) (lf 9371954913417183887446) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1139544861982818492) (lf 107762877497376) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10805829783) (lf 95668115193884) (lf 10805829783) (lf 10805829783)) (node (lf 12819341497) (lf 9371864822732938641460) (lf 12819341497) (lf 12819341497)) (node (lf 131407143297191) (lf 1022418280549646358) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244337) (lf 120959030493246) (lf 3244337) (lf 3244337))) (node (node (lf 7046832169) (lf 16107044892) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 16912449590) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 6936642381429482881036) (lf 16175177957) (lf 16175177957)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 1117024657037197340) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 1144050653250650166) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 103363488743436) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 1035923580733145134) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450129) (lf 15302115428) (lf 1450129) (lf 1450129)) (node (lf 1761367) (lf 9298122896727891165262) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 104463537258516) (lf 8121147447) (lf 8121147447))) (node (node (lf 963853893275631750) (lf 14362402902) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136901614280873) (lf 139649654702126) (lf 136901614280873) (lf 136901614280873)) (node (lf 1576312652513853518) (lf 9371981942711529554020) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3227913) (lf 7010609516003201613862) (lf 3227913) (lf 3227913))) (node (node (lf 15100813465) (lf 98959670804508) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 9371909858729212428340) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404841) (lf 1022413883442593828) (lf 132506789404841) (lf 132506789404841)) (lf 3195205))) (node (node (node (lf 1351813) (lf 95666571690012) (lf 1351813) (lf 1351813)) (node (lf 15906349221) (lf 1144009973467955246) (lf 15906349221) (lf 15906349221)) (node (lf 13758931085) (lf 136351925076026) (lf 13758931085) (lf 13758931085)) (node (lf 1657386792662138928) (lf 5903633721598635327502) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7600842271574514024582) (lf 1026919680013271092) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661834773) (lf 1117018062517633124) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 131955757547606) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 6936804516513626652694) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393367) (lf 17046683653) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 9298276001523035996206) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 1022399588180606988) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 11811930160) (lf 3162391) (lf 3162391))) (node (node (lf 12148056227) (lf 136347495350300) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 9372062981116543303732) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 1022421581366280248) (lf 909421) (lf 909421)) (lf 3178841))) (node (node (node (lf 598057) (lf 138547525812252) (lf 598057) (lf 598057)) (node (lf 91277957943849737030778894) (lf 123155906297910) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040714439) (lf 9372026955618059157562) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 103363622961166) (lf 811059) (lf 811059))) (node (node (lf 1319057) (lf 125353251864630) (lf 1319057) (lf 1319057)) (node (lf 101716973625493) (lf 9371756733043346669614) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495359512) (lf 136354877866086) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007675) (lf 8117315077937450762272) (lf 1007675) (lf 1007675))) (node (node (lf 102265185779850) (lf 1080990363332509798) (lf 102265185779850) (lf 102265185779850)) (node (lf 69823216705591) (lf 8412553066105004310580) (lf 69823216705591) (lf 69823216705591)) (node (lf 8707908163813707907236) (lf 1022405086275698708) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260709) (lf 108864268189756) (lf 3260709) (lf 3260709))) (node (node (lf 1035920284480454790) (lf 1117004865827602460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7896134315035445444742) (lf 963883575726948406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958059) (lf 15235514460) (lf 1958059) (lf 1958059)) (lf 3424613))) (node (node (node (lf 1646761) (lf 125354929872996) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 1144016570537721914) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101173905) (lf 8855401037858544992332) (lf 15101173905) (lf 15101173905)) (node (lf 8121131109) (lf 720657310548230164) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182836929063844724740) (lf 1080966174076698682) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424633159703) (lf 9371783754641110941742) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 9298239994716249522262) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529086) (lf 120957017227296) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671546511) (lf 112160789856284) (lf 10671546511) (lf 10671546511)) (node (lf 12819308705) (lf 8855364995867386429492) (lf 12819308705) (lf 12819308705)) (node (lf 9076843046387410583718) (lf 1022438071759241238) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408183) (lf 13154107460) (lf 3408183) (lf 3408183))) (node (node (lf 12416524455) (lf 1008923970718318620) (lf 12416524455) (lf 12416524455)) (node (lf 1646789) (lf 1080981565829988406) (lf 1646789) (lf 1646789)) (node (lf 16980484325) (lf 81373255860236) (lf 16980484325) (lf 16980484325)) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 1135030259721961500) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 1080987063388209206) (lf 15638143177) (lf 15638143177)) (node (lf 1941709) (lf 720652912501719052) (lf 1941709) (lf 1941709))) (node (node (lf 1155211) (lf 810743599364210734) (lf 1155211) (lf 1155211)) (node (lf 1369121227842846736) (lf 1080976071359070284) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1008919579920498832) (lf 9298276018015710412876) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16980582645) (lf 91269397528596) (lf 16980582645) (lf 16980582645))) (node (node (lf 98966248267908) (lf 1135009369739460666) (lf 98966248267908) (lf 98966248267908)) (node (lf 1515577) (lf 8265069182209072152622) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 8486529217773582450784) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204243271870) (lf 7010591500505180471332) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 53328528777241) (lf 131951999451164) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416589985) (lf 123157382692916) (lf 12416589985) (lf 12416589985)) (node (lf 57731273498697) (lf 1022413883174158368) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211577) (lf 13288325190) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 11879669901) (lf 1144052852273938460) (lf 11879669901) (lf 11879669901)) (node (lf 51132458639373) (lf 9371864826031473524794) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718439) (lf 107761535320076) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 1135002772535476270) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 17046945918) (lf 3691421747) (lf 3691421747)) (node (lf 65427317923927) (lf 9371954909019137376334) (lf 65427317923927) (lf 65427317923927)) (node (lf 7986798647) (lf 990873288190951444) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797335) (lf 15301927012) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 9371909855430677545006) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 9372081021903331885156) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244301) (lf 118758396592166) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 1116991671687872540) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 9371954894725486215220) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789388457) (lf 1022420480646676518) (lf 132506789388457) (lf 132506789388457)) (lf 3211591))) (node (node (node (lf 581639) (lf 102263507337244) (lf 581639) (lf 581639)) (node (lf 1062952877965000844) (lf 12080889908) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 130306960629901) (lf 9150548933142830039098) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177905) (lf 8117288046444081840142) (lf 16175177905) (lf 16175177905))) (node (node (lf 2214731789) (lf 1135006071070359604) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 1144046257351671920) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108004270018969750) (lf 126458870415456) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905641238713) (lf 7969840199041750106134) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416458905) (lf 1026938371845161046) (lf 12416458905) (lf 12416458905)) (node (lf 12685107381) (lf 927840484519755828) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 1022425976460066828) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 108863999754296) (lf 3326231) (lf 3326231))) (node (node (lf 15369412773) (lf 12482723868) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 1008908577555300406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 1044959920871243838) (lf 909387) (lf 909387)) (lf 3162463))) (node (node (node (lf 1384583) (lf 98966650789940) (lf 1384583) (lf 1384583)) (node (lf 131403519221927) (lf 138549069316150) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101190349) (lf 117661435084876) (lf 15101190349) (lf 15101190349)) (node (lf 2007251) (lf 118756785979406) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 138547525812278) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1080959575597170734) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136903762043081) (lf 139654083887216) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088513050138345532) (lf 8117396142730743578656) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 51129505521677) (lf 1144040758250029158) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325179) (lf 7600977391653600460852) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 1022425976996937748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 12617236540) (lf 3309863) (lf 3309863))) (node (node (lf 3288670247) (lf 1117005965339246620) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1135020364117164086) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 6493893502061884063756) (lf 1941613) (lf 1941613)) (lf 3457383)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1117018059967332380) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 1144039658134208566) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 8117360102938608271372) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 837765197262700590) (lf 11476787339) (lf 11476787339)) (node (lf 11879702673) (lf 1026933975342153806) (lf 11879702673) (lf 11879702673)) (node (lf 1080987069563076752) (lf 123159127523406) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16980549813) (lf 7969822183543728963604) (lf 16980549813) (lf 16980549813))) (node (node (lf 84023517546404981246148614) (lf 13691314252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279119913) (lf 117659421818926) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353229) (lf 8855473106447699329120) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 104464611000356) (lf 3416479) (lf 3416479))) (node (node (lf 1297089471455658008) (lf 95661135872028) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 104466222547104) (lf 138550545711156) (lf 104466222547104) (lf 104466222547104)) (node (lf 66528037642313) (lf 1022425977802244128) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 14496284760) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685025445) (lf 918829992099020846) (lf 12685025445) (lf 12685025445)) (node (lf 12249124504285601153036) (lf 9150512904345811009594) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17114718383) (lf 120955675049996) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961593089371192508422) (lf 98964972421172) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550840499) (lf 1080981568917209174) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 9298239990318203011150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 6789122477532624715798) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410069) (lf 16107233392) (lf 3825410069) (lf 3825410069)) (node (lf 11585104750433446281258) (lf 9298167915131978907694) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1585320401457315872) (lf 9372063008604333998182) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244303) (lf 101166881374256) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 113254932594716) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 9371972909123995729972) (lf 125907840311491) (lf 125907840311491)) (node (lf 136905372803241) (lf 1022418282294476848) (lf 136905372803241) (lf 136905372803241)) (lf 3457357))) (node (node (node (lf 1630343) (lf 229383) (lf 1630343) (lf 1630343)) (node (lf 26941189349391) (lf 1135006072748081204) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 8855446063959214129210) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 8560036925811680657422) (lf 958563) (lf 958563))) (node (node (lf 10805715087) (lf 1144013270459334708) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 7527082325669036064814) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769431) (lf 139653010145376) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 107762206408726) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550660243) (lf 1035953267547095140) (lf 12550660243) (lf 12550660243)) (node (lf 139100906021045) (lf 1135006070465806388) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 15234859020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 127555697705016) (lf 3211553) (lf 3211553))) (node (node (lf 88858040197222780681601030) (lf 1116994970222805020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393167559) (lf 1135009369000722486) (lf 118211393167559) (lf 118211393167559)) (node (lf 109412288176133264657432618) (lf 1022438074980466758) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375457))) (node (node (node (lf 1384581) (lf 102265185689658) (lf 1384581) (lf 1384581)) (node (lf 96218744414351) (lf 12483543098) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174932169) (lf 131955086458956) (lf 16174932169) (lf 16174932169)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 927843786745823290) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 7600896323561772761134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867454570696) (lf 8486511197877514797142) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104597409980) (lf 103364830920736) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 51131384569877) (lf 1135043454599921784) (lf 51131384569877) (lf 51131384569877)) (node (lf 140200551866527) (lf 8486421107193269551156) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777063) (lf 15234924564) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522863) (lf 972881979425620030) (lf 3522863) (lf 3522863))) (node (node (lf 3825541157) (lf 15033171996) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 15435874358) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 5534689831825006821388) (lf 8389501029) (lf 8389501029)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 1117019159478976540) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 1135039055815114806) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 101164465455116) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 11678048302) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 1144027565653999694) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 138552290541646) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 846758100114833428) (lf 8523817079) (lf 8523817079))) (node (node (lf 118208171532435) (lf 963883579015348302) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622761) (lf 131953073193006) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 9372026976508780085344) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 96768163708966) (lf 3383707) (lf 3383707))) (node (node (lf 10805829785) (lf 1116988373152940060) (lf 10805829785) (lf 10805829785)) (node (lf 4765294659) (lf 8855401024664405458996) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 1044959918857977888) (lf 136904835916005) (lf 136904835916005)) (lf 3522875))) (node (node (node (lf 565253) (lf 1089543) (lf 565253) (lf 565253)) (node (lf 15906349233) (lf 1035923582410866734) (lf 15906349233) (lf 15906349233)) (node (lf 121509793849485) (lf 125356808634426) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662171752) (lf 8117234003248553295886) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7600770206283894702214) (lf 12080685108) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824083) (lf 1080987066475348064) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 123159664394326) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 6936723451720333836310) (lf 2039929) (lf 2039929))) (node (node (lf 5973155865) (lf 16912523388) (lf 5973155865) (lf 5973155865)) (node (lf 12685107371) (lf 9371981913024715604014) (lf 12685107371) (lf 12685107371)) (node (lf 15101304993) (lf 9372081032898448162936) (lf 15101304993) (lf 15101304993)) (node (lf 3227925) (lf 108863462883376) (lf 3227925) (lf 3227925))) (node (node (lf 10773132748219717271556) (lf 125351036895260) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026930679425286276) (lf 9298239976024551850036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150634525732254580904) (lf 1022438073504071728) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490127))) (node (node (node (lf 204817) (lf 131950455947292) (lf 204817) (lf 204817)) (node (lf 34637770743823) (lf 113260301500470) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920488879339913230) (lf 9298185936127558189114) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 974931) (lf 8560117990604973473806) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1089590) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447589) (lf 8855247898978539700270) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769417) (lf 138553766936676) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121530463204868280) (lf 10067099670) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1532063) (lf 1135032459349426276) (lf 1532063) (lf 1532063)) (node (lf 2072765) (lf 102266661453876) (lf 2072765) (lf 2072765)) (node (lf 128108474179749) (lf 1022425976594284558) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326241) (lf 107764756545596) (lf 3326241) (lf 3326241))) (node (node (lf 127005338427555) (lf 963882476215304220) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486173379) (lf 1035940071326974006) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941675) (lf 124809066037336) (lf 1941675) (lf 1941675)) (lf 3514795))) (node (node (node (lf 1646737) (lf 117658348077061) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 1080966175754420282) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101173961) (lf 8265105227498765598796) (lf 15101173961) (lf 15101173961)) (node (lf 1108019663920054450) (lf 6789122476433113088020) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 29139004465171) (lf 1008908580172857402) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638441930775) (lf 8855274920576303972398) (lf 34638441930775) (lf 34638441930775)) (node (lf 9150593986187843141784) (lf 9298185951520720978006) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089087) (lf 108862389141536) (lf 2089087) (lf 2089087))) (node (node (lf 10805829775) (lf 98966650126364) (lf 10805829775) (lf 10805829775)) (node (lf 12819341489) (lf 113261777895476) (lf 12819341489) (lf 12819341489)) (node (lf 135805189808295) (lf 1022420479572934678) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260721) (lf 12751454270) (lf 3260721) (lf 3260721))) (node (node (lf 7046897705) (lf 16643981340) (lf 7046897705) (lf 7046897705)) (node (lf 1646791) (lf 17046683702) (lf 1646791) (lf 1646791)) (node (lf 16980517101) (lf 7231790286609372577804) (lf 16980517101) (lf 16980517101)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 1135039055815114780) (lf 12550791339) (lf 12550791339)) (node (lf 1663171) (lf 1144052852273938486) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 855760901323079692) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797105876965343236) (lf 1080959577006932014) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1974449) (lf 15436333158) (lf 1974449) (lf 1974449)) (node (lf 52232775721043) (lf 9371909873022863589454) (lf 52232775721043) (lf 52232775721043)) (node (lf 8523800679) (lf 107762072190996) (lf 8523800679) (lf 8523800679))) (node (node (lf 963857191877664902) (lf 15033475168) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 136901614280857) (lf 8265105211006091182126) (lf 136901614280857) (lf 136901614280857)) (node (lf 1576329145255452758) (lf 9298240002412830916708) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3260681) (lf 103365233573926) (lf 3260681) (lf 3260681))) (node (node (lf 15100813457) (lf 837768490630152220) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 8412724202890844700724) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915977) (lf 1022418281489170468) (lf 136904835915977) (lf 136904835915977)) (lf 3260741))) (node (node (node (lf 1613957) (lf 98964972404764) (lf 1613957) (lf 1613957)) (node (lf 15906349197) (lf 98966650142772) (lf 15906349197) (lf 15906349197)) (node (lf 15906611405) (lf 138550948364346) (lf 15906611405) (lf 15906611405)) (node (lf 1657386792527921200) (lf 6124994650483552600078) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1187857) (lf 1026919677798285319) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 1135032461027147876) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270019068102) (lf 136353804124246) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872496543863466033208) (lf 7010591492808599076886) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877015) (lf 17046741118) (lf 14563877015) (lf 14563877015)) (node (lf 33539064504349) (lf 9372062977818008420398) (lf 33539064504349) (lf 33539064504349)) (node (lf 843875) (lf 1022405085738827788) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 127555160834096) (lf 3211543) (lf 3211543))) (node (node (lf 15369281699) (lf 138546787041308) (lf 15369281699) (lf 15369281699)) (node (lf 47834058006599) (lf 9372080995515052818484) (lf 47834058006599) (lf 47834058006599)) (node (lf 893027) (lf 15235219512) (lf 893027) (lf 893027)) (lf 3211609))) (node (node (node (lf 79791760605869320014184452) (lf 139647037456412) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510375) (lf 125354929586230) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893165199) (lf 9298276008120105762874) (lf 13893165199) (lf 13893165199)) (node (lf 679987) (lf 8560145012202737745934) (lf 679987) (lf 679987))) (node (node (lf 1450129) (lf 126452763508790) (lf 1450129) (lf 1450129)) (node (lf 134702591025317) (lf 927837185984872494) (lf 134702591025317) (lf 134702591025317)) (node (lf 103972048137830297584074776) (lf 138553901154406) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 91270202834976) (lf 2072701) (lf 2072701))) (node (node (lf 18143888187405) (lf 1117019160351539302) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705583) (lf 8855274923874838855732) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003056068993060733092) (lf 1022407285298987028) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309861) (lf 972880879913992252) (lf 3309861) (lf 3309861))) (node (node (lf 1035923583082487942) (lf 1144026463994478620) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486430125394151096454) (lf 1008919572671742006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859787) (lf 127558583386206) (lf 1859787) (lf 1859787)) (lf 3457381))) (node (node (node (lf 7379454317793767374980) (lf 126454441500774) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 13691502668) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174915729) (lf 9150548943038434689100) (lf 16174915729) (lf 16174915729)) (node (lf 8121131061) (lf 87970862596116) (lf 8121131061) (lf 8121131061))) (node (node (lf 810731505810817156) (lf 1116994971095728186) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 112161863598126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14765670602) (lf 9372026971011221946454) (lf 14765670602) (lf 14765670602)) (node (lf 14093884496544902398014) (lf 10738188320) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095703) (lf 1294364) (lf 12819095703) (lf 12819095703)) (node (lf 12819243169) (lf 9150512901047276126260) (lf 12819243169) (lf 12819243169)) (node (lf 9076870067985174806694) (lf 124804636852246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424567) (lf 127556503011396) (lf 3424567) (lf 3424567))) (node (node (lf 15637749927) (lf 1117010363385823260) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 1117010363385823286) (lf 14564270277) (lf 14564270277)) (node (lf 15906676941) (lf 82472767504396) (lf 15906676941) (lf 15906676941)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p32766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192a87acf0d1d320b0c7a148db9086141c46d46e58db21b927d3c2111f4d43562cc86ad21a943ce2248890a1e308942f250ef8506096a815c599203f187c32548298dc6407c41447b58ffe1ed2489c5ef0a7a1a0c36c8039007e242481588ab04220aa419484090f1e20ac3ec881b0a9a1ba428084250892244a38bc7170f1d12c62588676a0572424455821105520ca430b902aa1db0ae433b50eb8dba08441ad8328a1d320d482950d9a1b2439e01c803d0522085412250d9914e00ec01e90d9118e439618d90e386a60b9a86cd0d90b32258430b8581007e1f944ab853d007200f414f82450496083c10c833d12061b7415488e50d4e07341ad8569216e0ca2870d01d0f29437e3108706a1bb00e401e864b0bba091286cd0d921b70a7c32550d9807200f42ee829f0489435e310836d0e0d435630f857aa1a71abc27186cca1a3189414b864a8fcb150486847b38fca20443d950d18d12168c2ac47df8ffe1f7a057c041015d433e30985668e3b202438e805ea19b1f744088820a19704f403f47c183261f0426f47bd8f7a1cf640b873ca19313b403f4803903e200c33050b9a1721d023dfc7bf0e6b206439a50c78ee60a2a0cac75103294316070810ca02704fc08c4725a0261c92861c3e108c5430627690bf890601fa856cbcf215a307a85ec2a9055a2d3a3bfc8110efd201640888050cc11cae40b872aa17706343e0c7c1217320243a850b7a1121e5285ac35b183d1eee35284af0f76159a859c8190e4942c60a480db00fd42be1ae90ad86be2baa855c4030d9942a606e807ea14f0d641c8477d9f521df2852c3810c95256e4ac895b00fd428e069807ea143052c03f509f85460a8403f509d8522189413e509b89260e841ee50998c5a106c38690978cda13fa84ac6b10faf189c38347d58dba0d743ea4213842606da3dcc8110f711ede3eb87b6a127052c103909181be01fa847c79b0f2d42361468278a1171e04844c7ff0fcd40ae2e7902b0f2940a636e835d205120a6414878f0dfb1b6c37e86590651421e7e8881aa10b411c2f25083903e1f42816c53f2059420634f86130df541fe1e285669f933f2419d507d8bee1bba83dc40100fd41e63a9871f8e3e017a83bc7510f1320243c4478d8f961e3283ac5730b6d41ce30686faa0e31fcc2e7506f8c421c12378c50d0de21754379506d8bf6106c82c46f18a1a1bc4835c66709fd41a635987048e1f1c3c40e47178e2e206c371506786764196337870c8e031b6c380506380ee01ec0d050618c321c0280bc6210e151f5635186fe8e271c4c3ea44f380be405c18a412181d60482277c4ef00f613ca82fc6b320bb0d9c38444c7850618ea260c4c70cda130282dc61b0db61a8c1b086fca0b3188c2f25057883a106401750558db61b843b790538db61a7c30986fc8ad714fc2b5505183fe07e42ad504f8a86151c0ed47ef8e2e1fbc2e7504d8dd2173c40d882b0fdd412e14b838e882f105c209802ea09340cc41750478a8a151c01750458d42146c37d47af8ffe1eba821c5112083180c379503f8c7240f640e881f0ff140ee7cc87f6a073181c80450378c1a1fc636d86fc8f233bcc74e815f1c411dbe80f88288e2314fc2e787f10e1e1da43f1882d04ba15ac2278702889b14fc3c887950e1e1c443b487e30fe609742b5844d0b9d1c5638a876ea06b1dac819c8110fc940c6108825aa05f0d5c7f1502d878a15aa3ddc7e70ffe1eea815c7ff0fe540a61568328a04f170c2e6863b049e1152812c211055a0cc2811c49309fd1bee36d86faa043124c264501f9056206a80ec7ff0ed9406e0ec862b03b9406602681d90c563fb280bc78b0e3f1fd438f456f87360f7a133c04d0ade099c0ed42f1807a07e40d381c885cf0b9c33482f084c701340fd826303b1405639a901390321d3a074c0c70315039e07480e70ced4046157833aa01f19bc33a84be9ff715cc1fd8ffaa01b013c1cf841107b9402e0268215042e076a804c2190bc9401e31484110bc93fe610a8ff89ff701347fd5005809a07f403f500383e60c4207fc0e5028603fa800c0a71fff08543038ffd882a17927fdc1dd005a0f827fcc62b04f53fde02783fb00fd3fd607282dd01fd3fce053860704853fc6199815c9fdf0df41c38f328eb720643ad4fed83f201340d381dc9fd7098c7f4c04d03f6077a000c00f000a000402f83c70e321e9640b87a49fcf1aac7f2447788ee01fa7f2c62f06d61c1a7f1c5fd0d1a1bba7f0c321064601fa7efc40500fd3f767ee86e910361c5c3c788010652172c3304fdd8b7e170c3308329100a20443c94fdb81c604127ecc07309e13f5e31884629fab05440aa802e9fa7107c1ef4fd190561e3a7e7c6db055a1a8c1988fab0df9122e7db852a890b121403b848a9f9b102c2174fcb8c0a3f0a7e4c6690ddd3f1e3028357048d3f1636d835f0c3608443808fab06593f0e1ab86ee9f830abc1774fbf8a8215627dec74110121cba7ddc31b05d53ee61ff86cc9f6f3e643e74fb58d0e18143774fb38dce170c1944fb1875e00ba7d7c4931f5b106c27f4fa58656194c7d24fab905a3ea640f87909f4f0aa41944fa5865a170c3714fa384860dec1744fa18cf617cc3714f9f86da1c2a7cec2ad065d3e6e1cd83f50d120eda7ccc82b10513e5e1cf83e48b67145420583c508a116c62d8807d0b65) (ReplayFast.packedGroup 6 0x1c12226c61d08993f7630e90269f9f1b647ee4fb38db23eca4acc04921850a3e147895891db1504476484380ca210a20ec01b08391eee29f87ba9f4f12048604fa5807240027cec0391fe538b636c8fa48ab315042ac48d38d4a41fa415c35d1f9d16ce30a85b2903f14fc71648198cda234a40bc6dd1f4d204602190c4901f14fc86748098bf6440a403c5fb21f5084e01a821290030d6c81247ff82863fd23fac0871fe10cb636e832c8a9b14f42a640f9806603e22b3c53f0acd06e601a81b8836f00d40db43ab806e0eaa1d4c03707510eb601b83ac813f00c404f409b8062026a04ec0310139028601880a0821f010c087410d80860432088c0430221042e021810a81fb00cc07e40ad808202b20e8c04503a1074e02281d2839f01140e740fb806603ea3f0c6dd1f390f2602383c8878f011c1e343cb808e0f2a37fc6db0dfd15a629f85688fb7207c3ed472390561c8a3d4c82b0fc11e7e3fa879e8ecb1fd43b2475d8fea1d72394c7f50e511dde3fa87768e631fd4398479b8fea1ea23b1c8090ec51d0640487408e6f202439b47838f361e0a3fec7ff20e11f763ff87fc8f9b2044407477b90221dea3e5c8110fb91e663cc87cc8f471e643d147c58f321f123d6c7990f591de63e587788ecf1f2c3b3475f8f961d7a3cec8190f391f1e40b87c68ec3205c3b04661900e1982391c8010cc1017e391805e8e431c8402f471b8e36017a38cc71900bd418636d906086531b7419443318dba0cc2195c6dd06550cbe36e832e8dc31b6437046e98db21ba2373c6d90dcd3e8636c8fa08e071b6c381454f8a7a153a7e9c04f1fa511660278458a027012c809509b809e426a84ec2152139099e0fd8266a03307e480c501b809a406a828c54120a115be027856e8243012c09050458c32411207fc03b01fd3fee0ff8ffa83b301340ec41db809a076a0eec04d03b9078602681e087c3013c1f043e5809e0f921efc04f07bd0f7602783dc87c7013c1f14f97809e3e5a0efc04d03bd029e01c80a68367151c0d943a38a8a0e8a082c03b0209040601d81008173012405c40bd809202f22bfc5430afd3f6e01d8fda8237012c08d411d8096047208fc04b023d02ee02480ba816b012405a40b7809202da081c03b020504660258118820f00ec083455b8a82156a2afc5410abd15f62a1857c8af7150c2bd45798a8615e20e4c03d03910ed601f83b4876700fc1d943b9807e0ee21dbc03f076d0eee01f83ba8abb15042ae45618a821582484c04912111e3e01e878e8fcb17d43f250d98bf6439a827c04d209d3e6e01f8f9aa193106c2f250c3816a023c04885e4a10707342c48f2c9f733cfc79c86b91e5d3a9e24a8497005d38b630985689213034c22d890892b3085406980d904f6244e7f6824488b311647e94909812202da47dc049009a09ea47ac6890b461b3236bc6d711df013c26048ed8a8e17840e4824491b714f429f8d1a917b102c22a48b38d3e1a8467d48b19cc2094c79048899112146428b8c9c9113329428d8cf28ab31a247dc8558908f1abc26186670da1210e08a84e910851076013841d21851b5e35784c10dae130a421c6af0982130c1fb86d787420f7a36ac6d50cc61b5a3f3c4eb21911e5e3cb816302ce37ea3cbcea702be38b23c7c067003e0722030d0e700c11c5e3cb879b21d1173e36c871680c300ec01e90e500c1109629f86170d4e23d2030d0d9220200fc3f291050b9e43e40308887117a22c446685ef0d02084421240618b9e43648828060884b0d7c46d4061a1f2440436c803f0fca018444d88f912b20a7c86e835f0c3640ac2c08fa7129e1e5429f869f0ffe1f9c2b481cd11b9018634190f9220200e40308019007a01bc2f7878f03b24354212888d1156227414f824506ba184c1078828884b4404212835b06c22422212c06100de00640ec90d50bde14f434191010db200e401e84248f1f1e3c444481d8a621fce841881c8f1f43e4880878f11a20d7c474478f8bde1a0c87c9101007200f4489861b053e09141078829220223423b6c19b0721173e86c9101220a1b6401f87e500c2006403783591086076486a85cf110e22f445888c10a7a17bc10882ad0652073435386170f2a11343ff876d1165173e86c91050b9e210a3b6c76d0fce188c12d90f70ad11c462c0864a8b9f0184037801903b243541ac91010db200fc3f285cf113623e44a78fa7053e14fc0e686a70c2e1e5486e87ff0b021f9c2b445cf854e1a0c1ac91010db200e401e803f0bde173c446829f048a083c2f1883b06521e3c415881b0dd2140428490f28b9f17bc29e868300c201bc00c81d921aa0d6488086d9007200f488384259226186c14f90dd048a1604107884708f611c43888fa70f1e1e5441587ff0fb2206c3f9854d0dd2173c212890c8e23186c35188fb11da23bc0e6840b0e21211e30d85ef0d0620a442348f5839a15a2423c8fb11ea211c2839054a20f1aac8375105807200f419e9103853e092a46dc61b10531b644144843a202210a469c66709661b42421c8af06b21b6401f87e50d06234446e88891f4e17bc3c7882b1036210c374850911a6236a489c03f0fca256414f90dd205616044898964a20300f401c90faa1ff40d412d48d388f6234a87ec6810bde1b8e36c86e2a1ab150c86a50fb853e086412250f98d56437a87bc5810506)) (q (ReplayFast.packedGroup 6 0x17ac58c867b25321b82898d1310bd62bc49528992a55317fc2248fbf01b216ac2d4807ea54f092c12381bd043600ba952c50706861b9a951c7dd0c714a8633686d2a26317ac94c86e70dc219e4340868316262b44157833d063644c294fc68306821b8a94ed03b0df54a6e2498676a36b18048da52998a0e264a94bcaf1252b0d7457052938a023eba948d03b0c6d4a3e242848f01a6118a946c48d0b320f8a90fc0dd0a720682089c0290046044c90f528b81ce4a02944c2c3036d03b607780ed0ced4a1e04280cd014e48cc05a9267882218c493347338f5a1cca942c15d043e02d2941c13f096e046a8e0c0e101f9111e2da91c10b7510de22384370bc94a060a08100a4ff15940e8527d827a15460fe83248877154421d83b4a4f7057c05052798c8a19042f2527785ba040a93ac7ad0e8d49ce06f848ea4e31104247526f81b21232936c10b0022073a935c3fb07c549a631783710e15499e30391d8a4cb12b47695263829213da930c07d00ea123292fc6cb0b71404e0759012a4bb484408084f90d16039a81fc5eb207d496e21a84430bc949660f78035008604a438f52578416101c36585baa4ab117c05c52538aae0eda928c0f10ced493e07080faa49b03ec9028810a49706ac0e452498a6613c2923c555039149160fc81d8a48703e4005809aa48312dc08e523f81ca040291ec4e3023948ee04380a68eb31d843ac5239810602bc04e872da1661cb291bc0f9240a043291ac6b30e0d48ce04280cd016d1bf67cc8fd10df948c632a865d245f1fc4916cfab065148ae044922981b2029a901c201039140fe81f86e0a0af415c901507b807e41ea913c5570775489624984c2a4471f3435e4dab9b9a36ac2b28dd8a44333ac33f8b90a43f3a9c261521d8d3e414c824880ea43719bc33a84c29fe70fd47f95219842e179290bc7cd105d48567df83b11fe5484e3409054a4230514083520f829213c403b81a0a41b1dbc373520b8ede1b92904cf5506fa3d0a903c0f9240b1cd439f52038c521792900c61b0e0547fe0f8871ea3fb19ec37251f98e3e47e28fdc61b165947e63e184dca3ef32f42678ce2a3eb17cc37351f38d2e47328f8c1b50a9d47be31486b507b615e28f6c53d100947ae32c8702a3d30d0440b51e7869246028f2c68f0ddd464e1b3834b2322464c37751e38d3220128f0c68f06aa1bba8efc5c30dd1477610a8246a3b7085413e51d9842a17928ebc1c705dd475619a8676a3a7415c2f251d18eea1e2418a51cf8d2244c28e6c6e10ede1bfa8e5c249088a15828e4c28d06e5471e27191bca10b1c24385866f2109471635a8676a2c71a248b151c38d561c228e0c6ad0afd12be34484aea37f1ab48dc421f86c6087a8dec6af2371454e34191529f47071c7d1833aa3771aac8dcc68b06361b428dbc139023146d60e3855aa367412421251b18d6a15ea8d7c6a7039a1094845d08b05fd46b629f86a7100946ae2c0857a843f087c8b851a9868a1a0c37251a78cf6338a391c723103541e683c818aa34b01f403c84f8a34719ec88d4fbb8d163eea8d0c5e3048d467e156832aa33b04fc08f519ba3362edc19f8c5aa3370d141a18b5ea33307f40ef519780ea01e40d051958b02156a8c9c5d10bae419a8c8c6630cd21c1c842c5dd06750ce60ad8159067242128c7c71310294636039848ea3170abc175423d847a17928c4c13b0231461e0e391858c0215828c1c2a9065d460610c833aa2ff0abc33b517d905a1c3c370517b8bde1a043705179811e02f28bbc21922e145d60de8242a2e7051c03f50f9882a43e28b1c6ad22c545c61a39010a2df165c366516d873a0eca8b5c6b10c4e1c1289bc363226d45a618d86cea2cf1f443e7870f1f321b842de86faa2cb16041de8578a2c7165c8adc5790afa1744315905122b607628b0c58109961aea8afc76f0dc545763158578895f1ab42cb86cd0d9e132c19084af077a15e42be85d12036456e0d3855aa2b30e6c1ee51018a06446c8808824a2531b8c843832a8a231444894515789d6167c366515583fe07628a9c3450dd11e8e1d487a300bd45462fe868d0dd9453e46986bb10171ea4405514d9df23bdc2558eb28ab316a42ac43b18bfe0ec47df514b860e0ba2895c5fd2255452604680b4a28f1c3c406504d881641328a2c0eb228704f408c5141841616d289fc67d0b0a1af289ec27d04fe08740ee513b8ef21c8289cc143020544de10f833aa26b0ae4012815ca2673c0477c86b91dd10a263908779051144c60e382e8a25f3fd47ca512d8e7a1c62895c68d1f7d4306357807909d21b5486086d0a253180c3765127811a02da892c0eb02b9448e3558704852b1a944189123105d0a4e14a829300fd448e84487b9101e12bc890c58109961b5288fc36b223b18bc385511b8a0644662f986e0a22f180c28786eca22b1acc7f2511184224442889c34b1fc544461a186e9221f421c196510d8c061bba885c62d20d144262678f8ea20703740d051018e2614aa87dcfa9102d43e628584fea09b1b641088343209943de0c28390a1e708242da50e9853a0a6403f50e780560462867c0eb0231431639087790515430e2f9850320a9125e26084bf092e0462860c6890b6941fe2f786e8a0e3133c35d502784220cc2812c2090b7140063558ff09feb3d3435c8f8e9fe70e6c1f04ff18c5a) (ReplayFast.packedGroup 6 0x35740988d90a69716246685349858204bc07c5347824a4d16070810aa68700440db4d69826a04b46b45341819a021405a533f807a00e41244da18bc219cc2a085470cca091c12188bf1b41480e2a0854724054cf60a284f89b430bac0e44d658272038c0804d5f9b42359415f8d5e9b430b041618da0a667110405352438e6a490a6a2d3331a8a057c6b2533382c24cca99dc01b00c6029a99cc2dd26494cde33286eea66b021405c533382ca34ea998c743021942ae8558de2a56f17a495b50ab8a82150c855532f8282041a996ccd50b0633723dec10d0f7a136a98bc0e5020942ae8559317265716242c58a0aa6532eac2c28bb0a64f030438f53258a82151c49c4d0fa64a341c2c58d0ea64b16142c48d08a647049c0865321808e010c6bc531f8cd619c4261531d9bc6376c35c8dbea62f15042a18a15942a161450653158a86151c0ee53138a82151c10281c8a4e315042a283b6a48301ac03a80d901be23b241fc83f108201fa8dac29b0416192a89dc2f91ae122fe01d88bea15715042a18a1d941e28742c18a16a0eb0ff406c843d091d3fce7d4832a9ad715042a1806900ce16d238bc35f0e2e205a6a4cff31a92057c6b54ff382c6059c69d4f9b81b249c2733c71d2645375e89d82869ba303642434d7f8cd6199420290aa951b146c546495582aa0544823493984060722492c6850a960b1a155cdd11bae12ac6bf40f781ee0aac16448bf81ca021c82348b98a82150c41bc07b00f216d23cfcd4f02be35ba39dc4050c921bd606f848c8aef1a3437a45538c1a1a5c3f844bb8d2246d2003c043000e3902172c5d10bae09f20fcc79b0f8501561618053820638ea028c6011f7d002609f9240800f01440238e65097612dc7338925000e398c7cd89330d22154c2bb8e6c800f0b9471d8925008e399425d84b71cce39ac24e8051008a394441b80071172002445f854905e239342a582c31cda3964363927c8013012c2938e490276037403f900503f239641618e4c800f1274004800700a6015415d868f01fa24e439c873b0f3e1f141d484db0846140c29085131cd10b9649280471cca12ec25b8e6700a201147288fdb05ca0b8434586911c9a39644998e6312aa39b40ff907492ab1ae42a5895492670e6c1db4925808e0fdc73248bf8012014c02a84db075a1f063cf87c2897712ec03d857581d6047225dc4bb1cce011c73280451ca23fec7368575023a04f472c86d5263d15d602880471cca00ac01483e10aea15dc34883b71cc624cc49286b90a96396416f8e4c8aef0114728927d264115d60238e65008a39442ba86630d163e6c34493131cc64c7472644bb808e39940228e511ff639b4028813f07f2047427a80e30d163e6c36486891c76398c72c82f11c9a0b0c2a588be80a3011472880471cca356c028813f096e0fe408e802b01da15dc1f04051808a394402881fd03fe1b5472c8e67263e39b2028cd5b008e39940228e5100a2392409d84bb023a00a4076857703b912ee09d80471cca356c25e80ed02ea0462077c4bb097a19da028c185008a39440238e651ab603bc25d84bd0cee03b40d7805103ba078403c81fb03fa04641b4839080a3011c7328d5b097a12ec33b849d1cce4c540228e51000e01440298573262e39b43e086b91cb249f415d82cd05a2397471d819302c21d3c39a80f88f83014402980550f8103be73380451ca2011c7328ff30ae615dc98b80ef1cd94c8e3a8819281df356c0228e5101de4c8672c931f8d7224ca077c13d24fa047415980ef0ced3fce0228e51008e39947f98e631fda3fec726855f1cda4c762a58924a63707f40ee531981c604e408e53178ae615dc36653158a4e39aa989c1c905e208142bd5311856a088419d530f8afe45542bc530d8ac208147df530b8bfe0ebc2b053098c0e092296cc6ab25b14c1e06e80df071d4c160679148a607191c32185e4a603055c4ba52ff86ce405a97ecfe100fe16bc36a52fb8d461fc297cc02903914bde14f902aa5eb188496c51e5869e4792979d15f0df54bc629f88d2a5df1b84976d1470d754bae3598708a29f183c29f8589229d4ba609e811ea5cf1ea440d52e590464b8e3ee8636a5c3124c25f52af837a4aba96fc3db0d6a12fa0cac71d03294b763008246a5b7162c35d50078a86401a96cc3670e0d4b5e84788350fe14b5635d880b0acd4b4e28692d186ae181437952cf8fe2172419452cd8d7a4b2e3e687faa5931ad42bc52c78c4241a2962c5970da54b0e1e290450a3620c43da8450a58318342f68636a57f180c8f052bd8b024aee1418638a57341440d381d8a56f183434b858b25221fc2959c24304920a740535131883e0ed283dd07b21fa0d0c89852a9840a16d28a5c831105e1f7c3e6854f0d7a06d48a5513195e2055c519507ba26217ac95992b70a0214245898b1115e22bfc1a1929f0dc62b4433c867b16324ae420a8895112e0c6c95d84ed25521b3c2d5847d20f54aee8dc92b98cda43e295bc6e706862bc295ac66f05d14a8e9518830a56717ac959833d0dc61a0c1a38ad0a56717ac95986e30cf21a0c5688b1302b2071c957c2af255d4ace1a28ad116263e8e15786911f454ac60ac92af9f820ba40a18100a55b071c30082429f4708643008fa2a5571f6c3fc5223a44620ba94cc58b0a9e1af43ed880ca3e31f7c8f85131a262))) (q (q (ReplayFast.packedGroup 6 0x244e95c8ccd0bd6332414f8913285a30d4a159431286650a43518beaa8670d641af8b110c4a085413c5431855a2faaa15c34313dd4ae6805902f1989402e2f385f10bde31a466683570a1e1bca489c913199a402c66285e928563322805c913205e3332489c5e70bd617bc2f98cc9198a31a42a0829f2572333c310864b03fe1654805925b12254ae695c8beaa85316f42e1922ea57317bc66285eb1992179ca1894291996168c344941521a24ae2a18c35d285f30d4a16c157153550a65f586a30b7a50a43f8542b8bce47841ab86f31fc6331417885f110121104634542983962fac418882f21121dfca148b87054e0c2417f5429839616f4a148ccd0bd617bc6648cc5097616042ca8569198d50a62f391e0a84f101c27c5425882a408aa11c425198d428610390a0a843101432482090b75507e25c811ca6a3050c9a853c987664f241db541d880613d23f6c79d0fd94d469a882de83f307e426d541b8d6a15f2a0cc04302561c72a0bc1eb0a9606940dc54158d12156a913c401244d504e2ab81c8a82304dc38e540f8bba178c23153fd8e760f6c9fe528d80e613a4946540d81b2110491d540b8ba2177412154098516501e3bb8752a80b1abc264540381a602e29abc20926ad025604a80930bc9500606e848ea7ff15b422e83dea7fb192481253c181b24f029fdc2b1005d49160d39244a6a70e6c9a953f981a6121a9fbc5f90bc942a60ac802e8efb04ec8544305855a0c143be83288f831f041d453f58c5e0dc438353f384c203444ac53f1881610a29f7d03d0c754fb63438510a7d7199c33686d0903313043578819097d4fa62a285430ce219ac25f93e787ee0f7a9f2c2030706090213fc72b0e7a02bc005810a84ef09fc2ee82768aef17f42bb53e3906a1c029f0c82d1f52467a9efc68325e54f6e15783471f754f5e2cc86d4a7a3126c27f528b837e06ca8d6c0cf224d4426283897e923f050491f47d7804e00ac0ae43b18fae066c0cb850122124f549eb8155082a13fc336817903360ec43848cce8763066c4f7841502f213fc490891f02ae30d41a18499093600bc8118cb70cce065c0cc91ad199619ec9458831105e20b484487dd0f9a1c3c9e890fd0dc633141d8807f0376179c2ad53d1999619ec35085810d7a0c1c9e8864908d24f6c30c8c8ea7b716041c58469067a323c87e92f1198a165466353d1999619ec66485eb0c1a18e43718283067a0e2a945c415204632dc8228c8f02ae30d42348cc927b6154a8d6c19b082a408c65b86a109fe19c43368667251619d4248817927a246b48228c8f02ae30d42348cc90c1a1fc49edc35d17d546b60cd93db123e248436c8199105e1b441c18fe126222fac2cf8c35055a46b466353dd8bd64a7a9edc6830d022e1c662831b03820bb29ecc67b25e54f5e28093d5082a408c9e753d593de4f4e2848c68a213066c6664fdf842220aa751c8891a311f5e0cd81970a021f5c2828507126e24ec639841502f2408c66084ff0cce19b4338849b09324a2c0aa802f279e19b433a8507127624dc0cb81991d46325c9b591091fbe4f42884cced0a2e44246744ea38a0e14549e993d119d2133c7518f8d02de3d7c1c18ff4a7a719d449d8937032e06647efcfdf040a07fc10b81b2a7a319b433386cca79f100c27847d78a0227e428189d5082a05e40cb84ff247e05d40ab866d0926271c4f693cf0fae27ec76b8f771d560d749a2c0e126891f5e9b591c30fae437c4f089f713e627d434d84cf0cf6453a9e7c5150a2e27849b589faa49f049492744df8e3e1f0c26f53cd8bea156a9bfc3dd26fe0f82928c0f324a14f2e04180c101394f262ff855aa78f0fc438f53c5a4b6029a9e1c3f900fd4f0621e80a6a77f18d4242533381b24cca9dec5350497052427c42418482175c12553bb85760c429dcc10f24eb49d41e453b782ee4a1a3e0c7c109b54ed62b981dca7670fec1f053b180a207229d7c14b0d96101c27a53ad81aa029a80ac0f9202a062a9d5c39b07ea0eca9d4c43d090d4e9e359936aa74b082c03f53a386264d763c68744a68b04949ae9344a743020c06080aea73f168c9cec5f50c9541de0c5907706254e6e1fc83dca733021406680a6a72f08147fb53958c5a1c2a9c9c4030a7213da9c8c0871f394e3e072935ea71b005c00e807ea71706ac15c5389802a006c03f42df81ce0402167c2df059e19da921d0b324854e1e039807709f14e16005809c8f47011c1cb87a2a7070b3c0e442d182060b441708676a70311cc3f3537f8c5215ea9bec2d922714dee16c80fe8117022404585e4a6f3155c1da52538802494a9bbc25901594dd63a8818aa6e7094c0565371830245229b7c03901aa01fa22dc45b08c217929b6c3e9072e0f1c1d4879d0f4d4dae316870c873b19ec371426b873a0ee2130c26104d617929b4c07900f615cc2dc45558aaa0bc29b3c7210f1a0c429b2c76703a51efe09880fb0f7e136a9b1c1ef05ee0c429b0c02701714d7e0a281009fb301dc7ec535da40a03ea733c0cb1ccd4d6e24684870bf211229acc163031a405407d535781be3f7a9aac03707de1c7a9a9c3fd08720eca9a8c2e101fd49ee347868d03913f0e30286651f851f6e2a787db0fc5377e063927a9bb337642938ddea69f02348234d9f8bc24d3a6b1cd5f1b3e36ec1628d62a69f09249018246a69b) (ReplayFast.packedGroup 6 0xe3aa89c0b30305544685c8110aa1f1774123550d8bea3efaa85c5fb048954261d783a2a8cf5194a3384feaa0f1724196481f8b0a207a8b0d1ef22c24b7aa82c5fb048d52a629f94a8aa070d7ca76510fa21e1b92a80c2a929ff08441974d078b16341aa7ec5012849402e1a0900a8e470aa4391929ea9f717a43fe54f9842a4322a7bd0230bb641a2a7ac6b30ced52be35990230bbe1084a5754f38bee1bb2169c2d30ced53c6249817f098553be01e803b05dd046e09c811a87770ff41dd5473842a17ec14894728b8b1b6c2e254ed8c361fc2554cf990aa52a365468aa8a9d718342f5915ea9d318947ff46618f2653a22e2c5c50cc2201484794e9905e4b3a2e2c5cb0b89539e306915ea9cb060c04680b8a017402c40b520ba4161fc2a71c0830182027aa2ac62528a953861ff84f8a9bf130c260849507bd53761548b4aa9b7056c0ac9046a9b318bc7ff54d79dfa3aa40af8e2e866f0cdc2f2535b80e200fc01c806b26b5481e0708125240d3bae7759351239d5356a40930ea3b318147e191d8a9a70ffc1dd54d18d664fd22b0c03f007a1582a67c1a70489478e29f91e2a99b08c417344df87e6137aa65c50b294953269fd8676a98f172c32e8328a98b138c3579224a98701ec24444a7894e2012a37c1d728dd48f6276923ca543199c95054c18d5a15e2826c5f30c3a4132a5fc04d009e15faa5ec5e3048952ee0e787650e8534ce3058d3298ab160425d8c54a973182c2c486990ad152de35992e0a96b171c21754b3806e00c421845ff8bfe3efa903d20702151e662c486990d791d5e3cc8756a963039c08250ed805600b487654afa4a20572a56c81321124bc2a55c53f0c2a1ff2a54c6150fdd432631890c8a94f01ec03c85baa94b51947ea54a38bd252862c58636a93f07f413b549d842a51d4a399019048540d612d90350ad146ae80e87dd04b618e40e591aaa937162468d54998b0212eaa30c2b128c1525e31386b10af552561ff83b2a92704c426f5461842e5182a48c5d50bc60922a47c03d007209028ebc1cb0af53ff68c384bb08020eca775c69123ad3a562fc8ffc9c333a5470c815f1dd552360b5816d1dd5522e0a1923ea913183c31d480b839a202a699c5890c71156e348855a9a5334cc68fcd1f0b0a34a2696c58b1a594a662f49298a90f022c05352b3a566021c12452aba55618e21dbc3ff076d3ec6356857a8ab717fc7df8fb10ab55216344859722c6520e2ad855f07ea0e6c2ff83b2a903013c1ec802ea8ff0f147c0547d8b0634c2a3dc7a90fed51e60eb802ea8ef162468e5475848e4e6413b5473848e4e648ed543f809601240c1530da61a16e47df5051a0a2076a405c6990c1616242b4880b0d793ec60e08fb0a5471a5c3508cbea3e3162c33e85e92546154c141883123e2090a3c0c211055a073417f825b203a1e0295ac663256945d610b9174a8734a8ca1c943ea8e30d7452c546f8c5609e495e857a8237038c08d546d8c4a0a442fd864b048616040da9468a8d710542fc8338a8d317bc340854ea8cf108401754658932107c27f5463882a40e2a30c1bd036511de23e8476a8bf17a42c592e2a8bb17ec10c8242a87f162c9118552a1ff073487f943ea8b7082c2dd52a38c1a17a42a9858b2545422e0e6908b28b3161421254578c4a085414885fb04f20bc41214913903617244895455842a17ec2f2545387f60f72a28c6850b1650d2a27c49321f15136308861b19cd512e2e886630e0d51262f885e918dd4b3696686389f93181410c8fc8a88f162c90b47db8bd2160c3ed943ea42f0d84a1a92170aa5457e8af87f0a17f120485f54458bd61a0c34b85530b1620c4417882d0fbe1f34387854f0d7a0afc37154438d4e0734845943ea8834a7c84391e8a87f160c212543d83360da41c7543b851a0a7c58b5439850650de183838aa697162c9a5543586121a7435e50578a86415a8bec5eb22f94ae62f592b8a39717fc8e55359825a4d62946c40325191f061f787c08f470fa43d142d182860b426d0c5d31b41453e352914ea5af1a8c96b53fd80e648fa9ecc3f727f94d8e0939362a5871a5c9ec411380da044a8dbc0e3236d48c630c92c2a42b17fc90a45c58b8a48c2860c07b218123b62e988eca5f7183497d477d80961df29f2c20727c941062879040a7a7141c9e951b58bf646d291cc0c12471487e0a0921ea83f04ac8e0527f83d649fa944c1ef2511497e105925ea2af1ab48ab513f8d3244faa09c13f283d4ffe10294128877101421d53b587f64ffa923c205248d4e4e0a49392a707080c9c1537988024de2980c1ff276949062e992409b3f174c6cf5277828649da978c61525e1207e34f881e90230494408480f8d3e203a400c6dd10011ffe01d87fe93234c044c840078082001a499c3f512654cd60669334a8670ffc93851878d22461a8acc3f522b111661fb8458a033069c80c456f87ea15baa18c63101660a0296bc35d25ae40a28bed17d25f54fee15993faa573457c97d506785224772805d08f104e1b92489cfd1065116fe95c8ccd0bd633244898ccf0c4216fc61a82190692234e1b390668b7f16fc3ca92b9199a17ac6648913199e170ca15943106520d6480b45bfa57233342f58cc9201633142f3829f1226333c310864b0b2a331c2f98c6908d2323c2c085bf0b7a422446992c7196d)) (q (ReplayFast.packedGroup 6 0x2684a32835d0aa620bc41887dd0c1a1a7431b85cb0b163ff44f84cab9f8e03dca118b8f195619f4ad9955f28db3f7c58d4cab9f8e0d742a9882f0c1a03dc34e8fdf1955508e7e389f906ba154c417860d01ee1a74156867f067e48bc655caa519562c6a54ac62521a2101406c85b70a862a528f2c53d0be250e2655c77f06ba0ab40cd83690b9655ba251d46d1f8e03dc1ae869d0946333466487670bea0d045c3829f29f212ec8f288310b02165458890892845128e2518fc72b6e56d2251c4231f8e03dc34e82ad2b6a17d4655876706860d044d081c7094532ae2fa854113f232ac2519455038e2c6caaa8b8ea8db51b47e395b52b6256de7e395b70ece0d0c23d89d4ab6f11ec63954f98fe2414cab08619198e2c44647854329f151b67e395b328da56c666695b113dd56d667295b113e951b62f8867d0a7a3f1c07b835d0d3a1b74ada8767068627d423889e10c32102c3f888310fbe1ff4a1c820f28da264aadac5f10a7a108c67285fb094611c40da8c970c32102c3f888310fbe50e42a7954f163556ce66b89f12b630d0c3b355ab8bb61122a1cc6dd0c3608443fe43018cfe50d20dcc82f0f9a1dfc3bd835d0d3a0ab4184867f067e50e416482ff060248bc0dc82c6aaab0cfc91752db8cfa4b6aa1cc35d0d3a0ab4184867f067e1afc3e68660a45314648304fc781ee41047f195ab06ba3f1c914848508365554aac80f71fc60d7437b869d064e2a847e5867923b20dcc7aa9439067e2e22aaac9f5256e27c2914cfc701ee1bdc35b832720fa19948209555245251541b94fc7aab23f1aad7c369162d3f1ead580f720823f1c242835d0d3a0ab4ad78553105a3ea4ad28801233e2b4419f8992ab5f27d45c595a5067e56b69178b169f8f1adc7e381792aa93f1e07b90410d6e17dc8f0907d053e128c1c995532b0e49ec0128217014e3f1aad5c0f70de156a617895171fd9569e0258115217d48a62fd829f0bc610849148246ab4319f42f8854eab2f0c6485f4cab8bf60a7c2f184211956091a915c5fb09470a7c120922b048503de251833d0ece0d5c07b959689470cf41ae82ad0d3a128c33087cd0efe1dec91783090cfe50d416482c706020bfc35f81eb0373133c0dc8745102103dead0833d06ba0ab434e84a30cc21f343bf877b0ece48bc1ab83532b4a266456d83090cfe50d416480f7058e0c0417f86bf03d6049426781b90e8a0432ad2c0b306d20a3431891da837306940dc55a3899e14aaad0c33d06ba1a743b38357192e18649f087f0a8f30a5c7d2c3690ed932be10a8625052209e2655c483014d128e1a984a28ecf1a743b344a386ae0cf434e84a3171e1d9e33d9578894719fc25141d18b124bc20dcc7670ebe074489f81b889470cf434e835d055a171433087cd0efe1dec184943505921afc18080e1024a0fcc25187bc952b022c7d2491b87b6132248cc5530fe2186465747d586ba1a7435b87f10faa414c30c8b0b111232ac48d8919052e2a541b49478ab3f17ec868559d8a3214aaacdc5f721a1566630c851b0e05565e1a98a4e9617186c5855579855a0d74a1486e32af255eaacace991cfe059491d8dfcab27085413d5591a83a052c29d558fa04656362ea85db0c95562e19f8adaab131ad4315857aab0f01d40398324a83b507429d5585844608cc2f24b0b8c322c2aa1ec28d2879166e1c98263071915e62cd86b50c3e0f4c2bc5583852e50f22e5c2ad0db643e424888050b9620aaab7c28d293a08541c485d104f20c1cab74fdf8c363f7a53aca6d23de29d296ec21925b9560635a84c2aaff146c4e243d989261ad48e283d9097d5536039954caafb144c27f557ba852457aabcc81b0b923f448145577842255ca8e2c5432389402627e9008888b071c8c3844504814b2631592c8a0d741ac3765569803a55a2abac5fb0c9555ce1949571a10e1ba2a8bc61f2a2d55be0e582feaadb2cc4a208ba6a573183495c51d78c4e1ac48eb535b88d24d6aab5c5eb0dc155a60328102a5630abc958556786320c5c23f807eaacb0f541d14ca38c1a18646515563828e0682ab0c36129d9557e14691e4aabb3efc9d5915aaab71c2433186ef0ba21c2aaacc60523c1555e302949c87b30ac41ec8fd4a38b124c8e2549d851a5272aaac5f723c20d5c14f838f0716051c19295538406502c8da5551839a1e4c3bf82feaa9f1604868554d822a065ca72554b805205728ecc63123b155262c4869d20661f34a5c82f50d794596205863722ca114288bc4150a1e41ac88b553580ea02c489e4191892654d20c7c18f00ae0642aa3c5430c563ffaa8fd1190ede4112a37c21d28dd51e631284930a86551c1ec951f0a2613fc2f1842102a251e413c551f8c4a3a54049821d2a3d551e35a8493099212fc2bc8115284d55169cc8244aa873ea438791df06515506868953f84ee07fc89e55178bea545aa9ec405090d45f6306917caa7708443f751e5842a4ab21a7c34f2022175c8f25539882a143c8115537a9321092a9ac6b507b64b7c80984c8aa671724198553183fe077aa97c1cd297154b62c48566aa571a5c83955299f56154aa93c5430b62378aa92c08727590b2e15482caaa470c1c1c8552185521a5c917c35f0c360844917551f82a200baa8ec09502b9546e2fb86f2aa3348d42ed9022aa2f165432547ef8c3a102c3f75515853e) (q (ReplayFast.packedGroup 6 0x2fca4ffc6a113fd583634589f68e030d7c38052b98d16332c1a992b90d16582c0cd8aa2ac171a4434586670cca198c2fd829f291e0e4c16783170632502c85f84810c9652fc2db4ae995d20d7457c560981ae48ea825c19b2095581e4cb905b1379565e14f83532b2d47ae23495ec8ffb1b6c30c840b0ffa1e5441891eb0651580e345868f19d157feb018c5eaae30d0c1ae9570a5734ae4afec68b187a055c55152b9abfa477c3458ce30d1e33a433c8bf32bfe4ae2afed1df0d162fcc1b0835d2bfa2c62b02c5831581580e1ae8c1aac030d648bb55ff868627daafec21f187957ee2c192f0a3bf477c3458aa2a09b142482655f981be1222afbc353048157ce34786672bdb144c7d655e78b0643aa80ac12d2029477e3458ceb0cc62aaa825c3692bda412a66acfa90e1e477c196470d8d161c343488cd4aaf31a8cabc470d8d222fb43868cd901ee30dc0ab8a9c8e1b1a44afb8cd3153a0db43488bed2be62c4caf386790cce198c38690950bb6334427f81cd0a024b9aafbc6630d22437c1b68a9cabe71a445f695f30cc63f92af9d5f319b157d61b590deabe703dc10f8c36a2c319e43339160abe30fec10285baa3230d9c1a39190abdf560caf6c2db052e1db2af5c6990bd6162497752e78bd652e497386e0abd31e2c18855e78d221a3c66b55e586de1c22911c697244654aa586c60f0c222c329a5ccd319c6161466d532da6964cb2af1cce519d2162c66b55e18b12160c69150938d1218843559092abbf122ca955125811a4492aeec3f907c1576e14f9504a12717d42d1939f11ea156484986cea74b10149d255d98836526aaebc62d1f3d575628b86a120e5574e2f5852b0fe61b82ae8c36d2385573e34b86faab9b0d5c83e55cb87460ff494755c99fae10fc864c21d219149b60a4840300fd3f5e059841b1faa0f547eb425f83f606b412f81d88ec71d043b1926cab8f020c05655c589f619da076c11f02321abc07655c38d0e1bb2ae0c6c9096619daadfc4cf220152d6a5a8636a19b51a4866917aaa8b189410a82912a8a09eaaccd2370dc5557e2c08300aaa70a6caa955278a82549aa46c15f2919044e0328112a7070d4caaf535b8d4256627e4c47b26b50d461a88fc8a4bf101c92f51e18bee47820d5c1ab2705452e33e914aaac30c5cab055bd8bf2192aaddc5851a4155c6ab8919e9df7539406881828f2f1e5c77d8e7d02da381aadcca95216e54baaa8c2ad2aa22a52adbc50d2b6e1bb483586630bb61c12adbc5d10baa425e84b8704ab6b0db4aad559787260c5cacb55b386da405aad8c66320dd412e1b4904aab13100c243556f8ba21bbaab0c20505cd50d603d9434aaab06b40f055378d623fc2a99c6630e0948e60af9238aa3308041c946f186aa1bc25d5c5890b0a2eaaa7cc50106d654629e0c795211254da2fec5fd0ac14ab614f8353230e071c956880904364f022cac5950ab9528e0398486a93702cc7eb546d8bd24b2e2c592db259644aaa1ac073091148de8438a94a257183c31b50eb8c1618da7fcc35b15b93f1e2fe91e09dd745ec97394589a3f0db484a4bad8d6619dc264900f027e03b408c4ac5874a16048954ac38d662aae1b68708952b0ab48754a1181c248da48dc211065124662f694888fab183ca5147678d6a246a2e5c21703b10ed61cd83b48b37133c66044a38bda18ea163c60d0c6d03de07b8eea837347bc55540f7842a1d9c25185211f8e0d7434e80f720a624642fd87d52b4a43242a18ac281ef03dc1468215058e1d9c7e3835d0d6e06e42cd860704862e3c0e195b323e22a54672459b90621f743b38fc70b36179c2fd8ce50c1a172c31b459b83720b1c5d6882f0efe20c43ef828d042a1d9c7e380f706ba0ab41219175036a166cad995a118e5166e1468215048e4e64121869d1422347c2a1862b1ff2022c0e580a705fe0354183859a9233154c56289189a3f347c8f8949a8b973f1c25182c70ece50d42c585cb257950d67e384a30ece4af4562d5a515894af6290848494234e64312827b01b23fb40538543011506e633f8309058e1d9c2518fc706ba1a74156882f0efe1f3417f94350d7e072c0f58581099e06e45008a112b1244fc50c42c7858e3bae3b38fc728d9293e28c852c858f03dcaaf82150c0215043b38fc706ba1a7486482c7170218643f888310fba293ca748fff176e18ac5d985891dd618da527ca4f29390b1e30082150a82432407b828d048606d43b38fc706ba1a7415683090cfe4af43bd82c7067e27e295ec82f0cc21fc419f861913d12eb63b38fc701ee0d745d692b7176e515c527c369149d32ae2f985ef13b11d9e156835d0d3a19ec3b38501195616f4775c5c3105532ae65586e08ecf19ec251835d0d3a0ab43b3911b1957206c7cc8fd125791d9e3b3834313aa53e407b84151956150427f86750cda3baa655c415195653e43b383430cf603dc34e86b7055a1b74a9989932ac213fc4178491100a14f44f85533853e181c10a824303862a52655ccab1f8e56d254ac607053e2a5412354f98ece0d041a189a0a847124427f52bdaa661fc28e9c62323a532ae3b3834106860d7430685530bd620c43ee92b70c6e16044d084bb13e1128e7e384a32b611ef609587bc957f12ec95e92ac8b97569455f44a386ba128c2a9882d0e1e32ac33d92b90bd645f494f83430a02) (ReplayFast.packedGroup 6 0x6d4a3487d90f525164670861f28d50e6616d89fb0d1e33b41cc8343188245dc1b28aa687331c34af182db0d1e33b487e88230fbe51a40da85ef0cf2153440d8fd110421f343ee83a718ea1b648ef853d0576199420a8bf70d3a1af435d858d07de41c4109cb1d043e3104156880507320ea43d0875f04261f82838cce7289a2a5431c8c4106a640e4141940a8e430b6c0ab8aa6874f0e9c39082db128624fc8f58aa69f271a6c83847218e1a19e416d868f19da333c88d88230f5e140c21185ef0cce1c8421784092af91c8616d868f19da578c6678503074e108c39085131e7619247c94721812e477caf1870d0cf20b6c3478ced199e446c41187df2b4206d414195f6874f0b6c3478ced19ce1c342f795e32bde14048bd88230f5e1f741d3863f019252d21d3c70d23be0b6c3478ced19ce57bc280917b10461f7c41087cd2bc619e42f787dd2c063264b06860b19c24584661869b0d7a1634b05944d0a9a0e9c4a0893d0e421de4143863eac1b0b6c386868f19da17bc3ee95e30c6d582e34d84d50d75580e30794a0abdf0b6c3478ced23be339c38685ef0cf2587c64c860f29421fe438791190a1227ea8b0c2db23be458434e8bf6a0cf17ec833553b8dba54eaaf1d1df0e1a162c16d8ce70e1a477c2c282db19c2187c2c095c98bf6436aa99d01d2061541e79a854b1e0951c677c81651c5546b60bb91aca28f451c1ce47678c4e54ca1edc62907b61d9c0be8462a8c703dc60052d581ee2f72949d60b187147ae0cd959694770d7c51d481f9046208484487cd103e0bd489f51cd94b6416c51a46ff8b0a4b5237ccf9920b50b6e16d86f90a2e1464290870d0d1e1bfc8f5929302ae1a3c333866511e62bc44788c29239a30ca949c68f0dfe1c3437c91eb28c658428f5d60314de206c10f8f9911b328cc82d8a588dff0b6c37c85170a32477c29080f70dfe29645f4868f0cce19945ed8ae111b2235c8e6d5ed2b923eb237fd1df01ee0b6c37c85170a321a5c386868f0cce186c1af87f1105a1c3c8e686ff17e947365528a8915324a4c8bd46ff8d2e186c8e6835f0fe11be637f86f923be47acb0c9463a3be1a5c38686670c36473482d87f106be586a8e6c5ef0a7a20c4416870f22f6140427f815708121054a1c91cd184147ae54d86ff0df21c3433390f914b228cc53f905b105a25fc387850922f51bfe8ef868f17ea03dc61f815715491be68ef868f0df2087ca3146f98df2477c10f904b23d6087c37f836914dd412e61a80f717d51bfe10f86790cce47ac5e186ff18523eb4280917d1876412c53746ff843e199c87c8c210c321bfa8f5d1df0e1a17bc34b867901ee47ac5ed86192c2e457a8f5d1df01ee1c342f786970cf2199c7d68501136245ec1a1881b22be3f44a8346f9a8e2477c10f91eb01ee0b6c37c83590e1a578c41187dd17d657bc5f885ef2941578e8ef80f70e1a585c87e5471843e51c48f5c2db0df20d643338c3521f2308437fca6f0e1a17bc8ef89c70a1245ec41187dd294257bc61d42db8cce0b6c87c91df2bc61bfc34b870d23d6186437d882d0e1e45ecb0781572c19583e8ef95e30e1a47ac30c85ef2c1e4b0ab0bc34313615836b068c34a3d7477caf1870d2c3a45ec40d8f992c2e03dca9586ff0d1e199c0ab8c2923d630eab0ec50123be585c07b86ff0cce3eb40ab8c28ac2f477caf1870d0bde585cb0e561f8cce3eb2b0ec2db17e211a45ed561b82ae2f0a2c6c58d03de51a2af1c6ff23be1a3caf1560b81ee304a8e6c509138d0b6e16d86ff239a412c8ef96190c361bfc8ef86970e1a1a3c33c95e30bde4bcc8e686ff03360b6c19e960aac332b8407b815715e158460ab8c3ea39b1bfc8ef868f239a578e0ab9462a84303dc5f451cda3be1c3437f868f0cce055caf691cd105a1c3c8bd93d313aa468c9ea529198ca468c64751cda3be1a5c37d86191feb30a4348c0f717b51a2e61880f717cd0b6e34582db23be1a5c3478c6f19ca33248d1881b1f321becb08821f187603dc5f8468ba3be1c34a9585e92521171e62d80f7182d0b8607b8bd885b71bfc0cd91df0e1a199caf185ef2c2e0b6c29984031f5a122403980d913ea48fc3cb42db8e1a477c37f819b2bc617bcb0b8eff0cce1a5c348868b0cf21994331853b0a0245ec8e688231042206c1ac87af0f9a3e6437d85c728423fd416d82e1059e3d9c7558f1302c2152c21489daa8431af47ca830728420e42b0bd52b252318342c59290abc7477c38686910d161a3ca248ce52bc654ac3069290ac2b0d844bc4aef8c32186c577557181ee26faa1dc40b23c91bfe38691df0d2e55c4a1d86ff2c1f0d0c07b89b0a87750ec53746ffa1fa206c7cc94710dfd55c634791df2876518e61f945f81ee2fd2a1dd5fd23be1a5c386943b22f6206c7cc86fb0c36583aa1dd1df0e1a55c434b821f068e45dc10c83590dfe20c4a318b11112e517c58b943b0bf65174123960b03860674240936ea8bf1834a2f5463a3be1a5c8bb83590dfe20c4844834728c625fcb09c50914fd518e8bb83590432477c38686650c0e518c8f88a5928b22a8430f8a9eac23183430d8b16ac1b141c4e3557194b255c4b06905b14de583e10f8a32ac1b1c34347882d0e1e580e552910922f557f63478aa4aae3477c95cc0f714b1477e33c95fd2c061c342f792b92c1a141c8ef95710d16))))) (q (q (q (ReplayFast.packedGroup 6 0x37166e29645a11a378cb20964506ea0e0484690a52c8658fe6d6963f1b91590e2a08543166e2cec2c18b32a1b7423433586650d9a436cb2156458bb217841c0837504f1436e84685d30bb2436ab21d5bb1bc5365e6cb8d8eab7734942a0854319c656ec6954d979b0a15946cb5047a08e378ab20c5430a8e4c6ab1ec9fb199e141c67650479b5a15946e94d27a71a04020a9c5410a86349a0a7c14f02a6411ab1dc5e10ba6090a7fccff916c958e660f8b5106822f42920cce1039a2fda846d63b0bb249042f085430a8e082c0ee908ca48358e436585430a8258ec18d8323080a4504b1e92412c823722920c8ab248159062a08543080a4504324963f84a236e2b1ec5430a8e082c0ee8dacac7758e42f085d306360dec1ba931304854906456924125f958e6105960cac6f4c941214ddfa166377a852c5d90ba64292b1ac5e10ba60a7c121563385ae091a8a3d1470d7958c60ff81daac5f1a04888562d83de07cc6ce562b8bb2174c32556298cd61994368562786a60e4ab12c1f301960a2ab11c5430a8a12dc1f0547d8a0631d214dc2910536413a693d47d1a4d2ed62a085431769111e1029397080e111ab10c6110c162cda5dacbaf0b062ed2b0fc60b0c1e32b2b0ecda31b7e0b0c6b7547783fe413a697c5410a8601dc03a85b49a4b150c692858b0b0634ba692c5410a8651dc692561b8b0a549ab0cc6d1080e43ca9a7c0eb269d585e20385b4ac234e1cb07c403091958362028828ac17175c2ee864aac07031c096815f031557f674e8e8b04aa38eaafad5f51cfe059c6fe55f582c657d2afbc403217e13e2851c403214557d60b68e08abe7353c6b7815f1b3157aeaf58e2ea25b0fc489647b38b661ecc97855f18be619ec2c492e5223157be2d685af00fd57ae77e815f247e3aa2af1c6630cce51b2a79c4890a6653caae7c67b2bd554362c0950cab97019403484f0a427106c90955a18c5a1044231557b881648c2aa8c6192b9d53f635b84f8a9f7160c61c54f98c4e1ac4a5f54c98b325302a5ac34520594e5e01e9396a9530fe400484b700560f72a36c04b009e132255bcaaf0a2e2adaa35caa102ae30eaa26c28d048950de3438fcaa55f411c109867709324abc01753c3894a12ac76b52cf814e17ec0455291809e4f0a91aca6506c228e2916c521089612121edc17f20250646249841b07b606427d1c6171f45193630d864ca42718b4231503186b60ab48188a9505fe0a0c19e9436a3d71e54329891aa3bf12641eb95caa3230fdc1f05161850609da469c6a511a5454e10985df08425322870c69f0e053f3e35395508cbb14f4a7d465b90361b9a327c5cf065d10c632d864f0caa19747e7442b8862170421548298a8615042db46f98df2206a326c8290c9a194c916464d8fe2193441450df86ba4bea838c3572b6940b62f586e29fff1a8c9674fa386b62a540e690e104b53bae2f594408ecf08543b3491384160c92469c61520591f8634f92f28fb3107c1d147a98c42234a3d0c5090be6454a3b3c62f21191c861a68fa28e1b021c01746ff8bde484a347d4292af6244c371454d84260ba49a882ee875315fcaf8857a874f148428942db8c4e41a2109c21305b62962109c2db0752084c33190d717e10b6e1d482db0426198c34783a721ae30ea1d3c68f074e153438685ef0cf20ab4390821106b61bfc1d482130cc6435c4fa47218d1e0ea4109866321ae4fd458b468f85b629bc1d48aa10d1e28cc33c870d04260e9c2a6866321be0d6415685ef042225fc37fc3430a0e55ca347c3a90426198cafa8aa08a9b084c2a683a91992198c86b8a9a8753084c1d4862f0cca3ffc37f87210d1e084c1d4862f074e477c386858b0bde19e43b388230fba44ac646836b24691d9e88d917b29f2319a390c68f07520e9c8ef870d0b16153410986790cca1a6c2678f9328da203438794d925211a3e2a683a90426198c9fa8a9a87530e9c8ef870d0b1617bc34787210c1e0ea49728415074e477c2a6870d0bde19e48bd90fd0a020d0c81189ef0b1644ac3fd87cd1f2627b21d4c70d23be0e9c2a6868f0e420ea42c585ef0db2084c6348aff0ece31b489582110d321fe43fb94a928da1c3c20484cf22f61d7c63343a98bde0ea4b018b110ff21c3c8d14721874e477c386858b0a9a17bc39084230f422c14948861125c91e862a695f28e430e9c8ef82130e1a199c3908c6515fe1d9c6368fad0a023bac5e9475f8a02408a37fc6670dfe3eb2390c4150cce13fc37fc5010e1a477c2c583a722f6208c3ef9469036a084c33186ff0cf2198c141903f0c121c1237fc35328161c12347c3a723be1c342c5854d0bde0b6c33c8c3515e2184431b858b0ff61fe43e6870f1f26446c8bd8c3329fa30822a6c2130cc641bc33182131fca15345558a328a9b198c1098ff115561534544458da10e43f22a6c66304262aac38683a70bde0b6c8ef8667154229bc1d490f914fd0ea629e953b0fee580a1d3c2130cc62aacafe43998d360f1430a86fe85b74644109c2db17ee1c3416d868f19da17bcaf1867923be0e9c63a89fb07320ea487e88230fbe1534a34881b1fa220843e686d90a7a0aec34e86bd0d7616341f7821323be1c3416d868f19da578c1d38c7513f60e641d490fd10363f4454a872118810ea64a1893f067a0d0c620821f22ee0a7c58e8bf728ba) (ReplayFast.packedGroup 6 0x232c3358d790cca1b4c98f8c0f263a0aac5ff48cb83ba232c5288d8305f236b2528c1dd06fe29420fccd3d1a9e03240608d53248234ec0a4840303f219ac33884c909e134f669d81f91a9e030469e92411ab534f61c38d79080619ac33886650d9e13249314d3b8a9636620fccd4f019203042a58dbb074a177c2e9854303f234ec29c8c0f0a6635c46a88d871b1e364c6ca8d79176a12b42138d97089231ea69dc66b0ce214e46a89241099107e633586710986353c06480c10a9636ec6078d3d1a8207e46b88537055634ec6be4d419b76150c6c88d591b6a14dc6bc8bb5055637546d5842718f534f66dd83a50bbe174c22485371b3107e629080c90182152c02b805b1b7634f46a88d871b1e35e45da83970956365c0fc83c89a7b36ec29b82ab1bba34ee2138c669a7305040d0454b80b6031c0618d61246634e46bc8bb51a9a350c9208d470aca152c69e8dbb2482351c1cb89651a76352c25692751021152e06392331ac235e46a680c31a722ed46a192411a8e15942a58049269d152e6dd85410a8600f44a7854b1a81490622f919ea46750346bb519f8a8615149f34d79880a35e289dc397078d436ea5d810a9ac3032c6dc48bf82c622fc6b0504f8e6a1d3c0c74d9d83ea07dc0f88d9d1b5d3ef61f6871e9b3b17842e98d9d2c664c926e5cfbd268d1c96068826881431c940504dc988fe34ba6dec9ed13e60f144f04da9a80e0a1a6d2c047008a36a2528cda514a236f26e3c9b301ee27223c5c78b199536ee6dd8dca9b8b212442d80f7108928460928a109ac7358c4204dc3a08e25226bcc5410a8635e26e0c5391b4d35ee1f594109af3192487942ab855635ec25284a91af135ee6e684ad1af51c3602580eb0e1936ee1fe92709b6335746c9816d1a7d369e0a481a09b1303540d04d778bbe19c427f472d8e5a026a6bac3f92c45357e33586711aab012c02784c49a4b0bec4454d21870658a2687c403267931662208512982b051420184f68f1715042a18d0e8ecb174c60a415382520be40a983130eca1e2a60ac6650dd925960248964981f150c2a2919084fb17642f085430a8e4c548cb817902ee09f40f0470d8a8e151401c870c976b07ec132904e96671d3c3ad8735025e07bc161934301f12bf61a993128b9f020c04d426984d24dc214dc20b0d9658320e7c6730cca08bc175920282a707a417c81ce827317642e9829b027251dc32541398232174c86881ff2c19046633586652c820464367408582a636fc09c808505ea150c2a38c59010a0d640a985cf1bc617642f085410a86046413c829712ce16c2528c2fb1ae904e6528808506b2150c2a3813903c258fc576413982a602141ac866b0bb217842e9866504f20464367864b027102160428bf6959708141214a5182a6294414f896694a30a7c09cc543182a1504607961b18390216042813906ee37224b3c66b0a82150c33296190d9d07762a1854703f60772465c9671b1104e609c88cb06d22b2a465c08511960d4c52848cb82722bf4465836906c629f257ec1391597173c57e49658076151c2a2808d01ca00ba465c2bb0bc2176409c8fc3010a0cf42a085d31196259457e836916664c4c08c944d04f64e64919846915961a0c8cf908f104e58f43748b378bd617bc6904b3382a619ac332962b0d9e549a57ec5d90bc209e408c8dc692cb173c09c48cb8272054c7d2813902a6232c15d89650b9e549a4b2c5d90ba6192c23d931302325512465c2bb0cd617642f085d30cca1b3c9898119289a09ec91984672731173e0a9866b0ba619942c090d10d9e56ea09ccfc3010a0cf4692854116662d0434085ef06a60d2456e8afd0b9e0a9c042833d065504662a1854703fe0772042cd25010a25946e081530ce6199409c8d7702320bac2c3c17f236d0a263a6818a8233046456e836914a104e608c81531b7619cc2a085430a8e199402182f90252369c0ee81e104e63fac7f681e303fe35546d882e91b8603144658baf176a161c144411982a6150c2a382bb0232369c0ee8fed00f2041c6b1411982a636ec15d85410a8e0be46bb80eb023201e409c81c91abd04660bf811892cb259469286731b8a2cdc89b908d9a562efc5b28343135134ae6958345067e318a695ca270682274a59bcb4115ba0d144cd49659a4a054c339866505d22cdc33281530ce60ba40da81c31b423f0c2a0854305060a3414f8b3316822cecb2185ef2c42259259bc5431fda17642f08049115a0a3413d4967a27636124b2d2ab28d102162a18dc51a62349459b8d2b0a86054c6dd896512ce17642f085d30a8e15141468243048e3fb46d3827b05f202146bb80eb005d34ae2a18673226e34ac61c4dc58ba64cda695c343143534962a192410a86151c1268c5983c236b20a9d08d1bc6591484685d90bc2174c0a98c5885470c6cb1b41538546054cb2283070bc219cc2a1828306f60cec14f8d2b18323174353861706b61e02151c1532c8a436c0a5908d0ce6174c3328d25040e371418d94ef2b7643441518403115a01fa6e2c20721b6052c1928dc5051a2cea6e2c6650ba6591437790db211a43441518061080622b47f04d258ba6591484685d90bc231662a085470c9656ec190831b0392090a0a9cd2506362ed42a385410642072433285d32c8a1bbc0a985e10ce6150cb1d837b067637141a094fb18b1)) (q (ReplayFast.packedGroup 6 0xd4ca4740b99126255c31a806f00e2005c2dd88931a7a229c308806112e2005400c806f1f82240c0ec88e504220d6ca4b90ff12c1005e6be80158b2a219c4498d3d007600f444a8861212a15840ed80b9002a229c44e85eb002e228c34c8ead1b523c520edc03d007e157ca25855c802b158400c806f1a7a1654430909503b6220c00a45618b2a218484a856100de01c444685b491073de412c8f2c817316544309095112a158446b801712be160c4a9401790c2470c2ca401590c200540358d3d002e02e472f801900de34f42ca8861212a076c00a806b002e02e4433803b007a393c7258e3904a20b141618e531cb60e0472b486b8d06227a430c86b0b2a0db41b38895110634f443048839126220c433888711e121ae2ca836d10d5227e1a09576912b1584496488d807a00fc03780711b0a18042dc855c90171a0cab540178b2a005c4058283007200f44464017abae005c00a815c910f17ac42cc35b2881202e43385611a7a221c42c880b113e0d9c47088fd06822434a9b895c9017400444385eb10b2219c69e889510160db4430480b8bd60d6434194410c2234f400c806f06ce076446883090d3a202c9668c390b02525a44ac3591a7a228ca20836711fd216601e803f26d6198c35580710ac201bc35885b90abe221c6c988670d06426428086e1104620843ee87cd112a338c470895110b20c0244acd3d0c7618fc30888d71145221e44388932002354a443c8930ac225a44498d3d114e1844316870b06b20d9c47289030f0245ac4b047818d4e1e02433c88700c223345558866910f15844618d3d110e0184466801900de01c435886ab03b6230446285b9210622ba2b0c561112648922b0c895124601842fa85612b6224fa44ac8950b2922ae0308d3d115616042c29497113922562a4806f00e217ec14f90dd22d616da449c3571f6a224c1ab803b007a225417388b6912b5564036806f0649224e1ab806d007a01bc15d89291126225478682c3064a3d0a44ac92905762252449c92905760d5c036803b00de224c74c49298b2a1aac1ab86870dde1744382490d84223e8a46bc8591b55231e0e688d290b3162c2c2895c8bfb17dc310864a8b2b24fc030c595286e235c46388c506ae181499f821911fe018419f885880c324a42ca943711ae0d5c302933f043223fc1af85fd12a6018467185e90bba083ca478283118e231430d8807102e1a5434f87952356257a46bc59521720d2c3029270918f55642cac595126d2256036806f112722541928892912b00ec01e82bf05823a0a449c03b007a3c241628e90900f0aa49174061807200f4404859506ae17ec403806112d9201e2ca8039007a224c403890291271a5c19e89290b2a48bc1548353118d22461a0864c8b2b34f444a88910b2a00e401e821906924c222cac893125216541b0815710d516564498fc1121a35cc45b86830b2a45f446b49299a7a2252449cd3d112a224647885950bd61934426c343109919361af864c911b0d24120483b8d42224a2cac92d248200e401e8595067a20222cac88d1076186c44885950be6457c35188d6911b1a0c45b483b9122165469e88870d0617ec2f98039007a201c14f9105111a0914154820f10761424ab94595a2d224b44868595112334f401c803d112a0d7c40388f08b2b17ec69e803d007e22442f78895124615742ca85811252414c4189089084a235a448c8b7007200f43418931112220b438786e10dc6140419e94911f9124c636f8697126149d630f94c8a4e3086499f49318bf601844985169a2d249061a992408c9b08443265241807200f44045169807600f41a988e105ce0c6c8b448938a2e1bea448cd3d29da1fc4448861908d2224a919c35f23d13f0601d803d04260d1c7e04595807a00fc2ca52258bf601828b4c213007600e401e916901ee0d4c7e0880911f945a601c803d19c60d4c4045147a0e643963b7956aa1c700ec87150d9842645a26eac60d0c7136462fb95c29b0b00f401f8d849a7b34f46c8803d007e36144914d738a1221326a0c681223534f66b98d411a7a0cf487e89369ae7206c7cc8d7311ae436449690df1ba936464988d731b2242e647880f711ad406e2f592f29f6f3e646d94dd59b2223c26dad59d1f6e55426d9c5192aa136ae2c4894e9b5319ec16282c3228d364e2f385ef0bd615844a84d91869235026c6c5eb0dcd34f61ab8d3c9b0b1a248c24d7d807600f48724d73a23e24fa6b8c51528fd3586059940f2861356635992249aa72394463830912d935461b593a69a9b020c060872d2b8d351e1ef84c89a87108c2894d41851a523a2fec68d0bf934f610a8605267d21ce43d851b10e534ee0698d3a87eb36a40c943b587ea0ed269dc3f708be12225ffc0d307ee117c9b083de94a300c402093269197406c8ed81d88f57484410982de84d342e40c541f9aae2288a02bcd3b00ae3f0c6bb853718b107761a1899c80af353c06481f9263e303c02b8db31ae603246da84ab019203046a9854b1b0e02fc6dd89ed01324db40bb844b224d015e6a780c10a9602fc465805703ba0e1c6b88d511b0a0bec1348d8c80af232c6a780c10a96015c5da83871aa1015e4658d7903f24c7c607854b00ae016c02c8dbb14a20e1c6c88d851b2e363c1cb84ab07924ee43d5801126c92946465854b070e35c2465c1f90a96) (q (ReplayFast.packedGroup 6 0x153e33e87cb0f9a153c35e81b5060e0ba28ebc3090d3a1afa287d2d123260d2c7f18cd90a1e475c10c8605286e0d4411091ff17ee33ac1ac92b3163a0a9c184869d12a606d4670861f127e339a8ffc3632939475e8c9955917210c1618284ad0ad5463603d918ca3a7081410582eca1d717b487551ab86b621aa872d0e52ba9462e10b928a9ff33fe41ae83611599172e10a85caa2ff081c1018240a2e70ba415881d891c323849ba422b81c24d22045c0d90456022c9e251698062032438f50db8a5204d43e04db58a3236d2194c34106511d8e2a086890ced02b63009414801b079c3b1872f015a002c00690daa2cb3f84a4f457f85ee04422bdc35f24010bfe1c5820105d10a06356830706460c8417f81cb0afe15ec140827901a2396a8a9c6ad0b2e452e34486cea1c30fdc22f93f89c4b1a8c60943b58c264382135c3b504d6534c25f45718ae23fb2711c199032e01fa709c031006e389470986b91c4544fe2f5920d2ba90b2e34182caa2771aac368510f8b4612ea824c5832091441606c8488a1ff021c0ae50e987fa1222216c031006e102c2f6842ca0934bc48249044a1bb11cc86e50e385063e9286ec46d016d435627190d49c970d8472550d58d5e4b82165c03500660d0416550cb8c0e10542859219201542fe01e85a3038a3c5480483230da9428e0ef81e100fa00b41ef4015802a428a85dc015269d053e00a814ea1730054afb50b1802a57ba854c015255d428600a9152a13f00549485093802a424a7ebc0151fad426e00a926ca1330054acb5091802a474a845c0152b4d420e00a94d487b300541ec507f802a559a7eac0151fa9415e00a9466a03f0054a65500d802a52022adc0150ab5402e00a94a488ef005423b5009802a42fa3bec0150ef9401600a93fa9fef00548544fe1802a42827e7c01527013f2600a93569f83005497e4955802a25527dac015254d3e9e00a90569d4f00547534293802a0a4a19cc015067123b600a88ec9f47005487447e7802a1f9a78ac0151f4d3c2600a909e882f005420b4e5f802a401272dc0151fed00be00a802e80ff005403f4e53842605e41bc837f06fa247c7dd8aab05ce19bc15991b90d9e052410285ad0bf6394c72bd38902b9394e00a806301aa1f5c9534e4b839a392a574cae906c20d7c5e64e4f8d0241fa40fc5ef0cfa45ec40f90549c97234c824935a900714f434282a7100538e624c849307c91bbe93d86ee9b57005420190909b5304a40854d93884648b26bdc6af2b812396472924491c30bec470486b855221aa4adc0471af5054e0f48152873319f41cc42219f86256a049c0930441361634194b49afb19ec9734d7386b63f3a07cc12501f122ae06988aa9aa70fa489d458d855e163269ec6ab2bc9125624a95648ecf0dac3b34b0d8c1a2c32599c0c12b8d2aae109918a92e3084c8bf42e984260ba2177c21305dd0bae10982ea8d27084c349496d82ee4c124b4c213248d258614f834928b9257e109914a92bb0854a3a495b8c0a40224abc67f242d254e353908a92a3084c958494f8d06402a49fc67d253124de33f9446926313b494647a3806e1e8a496c5ed27e124a600a8407041242c207cc0e101f1155610985549247049407084ad001e4cc2481c343221d0ca63878fa905524a7c2e183288df31be488c48fd809e012c24988fc91ff142488c48fd8d5e131247cc04f009623c6249940491d343e41fb909a8443005411090a891cb3fb42cc959e91c7051499e88e30d5e13c2471c14524b9238612881e70ec50bb610982ec91bf42ec26d48dd95362a6446bc4cf154523462fc927521aa150c815847904be403498140bb8b3a407a05bc0151fc1023e48480bb016e1234243808f0c4a4fda466c01527492316097815f166603a2007c7310f3602bc00783c6918717a42f58c0c918304bc1618310875b0e5c1f483ac916f080c16e92f924ed22be01880c10e3122ae22f80b6914f03ac0bf87f4914701dc03a85b8913f005433686cd27d6082c8b9489d8cf61a0c5c6489b806600c46f847ab828a1eaa44ac01529b64a6a449c5e90d36133c965488d8d36133c96d48838c1e1f743da916490cf1f343bf869d06120c0417f858123ad2186205860f08a121360f482f906270c4c404d35d02211e0614691db04ee4064a0545bb9d32057c70e458d84260d34174456181a649522afc6070436028c12241db82c24d2205cc0150cde19d4a369565005d01c60bf914480df00d48ff406da89e48ea035c12b021901863028241048e06a40e4403f802a037c9ab90a10d9d00f62fa85a3282900e600a804b2195006617b9346802f17442ee8248802b00f405c884d007a005418380390172018487e882110361f347e88017227e00fc00c916b11d1006601e8039017243f440d8fd1002e20843e68015060e01bc69e801903b21a0454a869d11561af201fcd3d113a2a5446f4017802e34f44518a9511c500f62af88f0802b005401e90e28077163454a40398abe005401f8039230e23e201cc01500c234f4036806b007600e400c803d007e01bc0388561230e256c1a981db03b22374173880905060d6c183831b28b62544a4b86110f02253a2caca95210e3e822b0c0151a7a00fc8c3889a8abf3f0400a40b98172076e0ed801481730054449803f230e02e414f89688173005405c828303b7) (ReplayFast.packedGroup 6 0x5bc77755a78186031c6f655978cca22e43675577a68a3a2aab7d56f071944d61a48353226955ce0af8e10801b3b8c72495451d66003476f556f846a0e42aa2cee91d660be476f4db78c0e08b42f24d87aa8a3cfa45fcd87117e36da4bac97712f625e44c5888712e937960658de4aacf181c123463f8c7e2872ab2c12702663b02aa2cf170aca3cdaa99c6072a23085c122550f8ba256aa2e5c5cb248a0912a83c0c5001953ee0628129001953d617d82f91e8953be7668eb905ea3b02a6dc31b05d153561608f4489ef01a403284f69dcf463427b4eb18702259a0a9cee11d62391c76e8ee704a6054aa65c21305b21b3aa64c1f320f152f6a838f3ea977100c2474e89a86e144a71bc129293938060bf919c8c7f18fc2838d1a9be73804744816702c637ca6f5cdeb1c6d3a26707815f1d1111262e985df089152d610b900aa95740141754bfb8d361a7434c8bfaa94b19ec8a7549fa8ca4e6aa4ec2f9001952363399584a34301f48d0532b85620bb203bc07700e613d28d0c07909e943c611b90f09cf7052c1924e79867e0d145e7481d9a3618fc2f5881d0dcd39d6300930c814302840744a079346281c1a089ca9cdf288c4e78341134d38067708e011ce913ce09984f29c3329842c18a5e8493174c2f082489c07089c11c85e49bf317548d04df58ba2543a6f8cdf51c0639bc6f881711cf537d66fa816502c205a46fc4df59c32058c0b38df49cdf05bca468e049c07380ca468e78943b18d450e4d079a0e39ba50ed32b143908f61fc83e2845308a411e4deb82be058c6f54f418aea060a700c16d1c01347629e853f1a393c66306961e9d7b3af47a082fb1e312eae2ea94bc975318d45d5858b1751523e0969078a49704fc2ba4d2d8bd64b9483b4d1babc234b468d50778d0640b2757c13320ed37de0198037006237da73bd3b12496523a737ceaf1cde04a473b4abd8296080c1924abba93a2af42c48abaa93b162cb0250ed8a8a43b271fc0431c7d341e0968d06a937049ca88818aa6ff4ec401681a726fd524604180310e3a1c9c04d548f8a8e19da71fc045008238fa71ec0431c79520602681fb00fd51fe30895329c7b010471e463f8c7e332a757c12f025a049475754779b7219da981c04926054d9e026807e9ce328f45764e4383860c5c1734de78402081c173463d8c7a390c0608e009a0f04cc0938e708c7f1624683463d818e030c6f345bd8c7e16f431e533185f24d9a8e8c1f323a204a499854758c5652fa8e8d1d1050d519e21e9378a8bb04b40c5472b809a1caa470c12711c1379606280c91bc91cb639693a0a8b70384087544b827a15d2395d005005e069c1774289815e1cac1444fbd808e3ef2a23c60128631a247df5415a1a20a5c17254118422193aa05c04300661c64a02c73d09e2127440853fb90224fe6902924e85ff0c5c17f42d584260b5433b53639e36079c7974263834e098a783c2c1058a3c1a0fcc1f913a14d0e0fd81d8821707bc17b93630f0a1e1c39e875b2686042a9fbcb59173a0d7c56953f5824a0bdc00c935da6ba0c429e2d13d13490036129800c9247113c491484d825221329dcc1ef03e63c129d4c0f714414e961d2842aa71319ec26795d28e0f19bc33483552ade1c1a9c0c11526094dd615789c70cde4dd41ac87088b5319bc33486cf0b5216ac03f537593620d744fd536b86360e3292ec97506b625e23ecc7d9005d489677e81711c113c5692e8db29007200c4164ac5a44a12042418f15016e0a841c844298bda1f743d78429158a18da9b2c14701ba23329b0c2150a8218042f24fff9fa23e64156835d1ffd0b4e10982d2a36746cc82d50978bc6177484b4015809200529abc12901c20b0407e513187fa49ca2abc59f00fd105e06c83fd2751100606f8649080a1222133c1a704ce013420085572b0a105c898534f81c24c8a9a4c14909e11c8e36c872283ff49140ff9172a27b298c1848ce2a24314ac89086369f4b0a4c7d246318c6244f299fc9ad13be0d744e1533786b62702998c12f026639ba993ced705ee3d32992c2a9055a2d4298ac07d091d4be615492f8a60b065c0a6530381a201fa94ac35f25294bf610892d6a5f30a9c5e352e7809a07fc03f513d816644f296dc60d0d4618ec81d9036a5970f3ca4d4b098c22183c3058b089cfb05ac0b28e7ca56706040bb838ea56311cc236807ea55f17542e88049009e118a955c53509e13bb618d92b505ce1eac8dc4e9786c2264270dce1b1d2e057c7764ca781660b925efcbdf06ba329a953ca3f06c228a294cd29918a6302c1ad8b30a5334a6457a8361178d4a661af835d15c928f61ae8a3ca5230d7c1ad8a68a51b3fa40d947fd8a321ff255cc21129552a365458a971572145455a4a8b951a146428b8a8aa51714ccac4527b80fa01e427847038c321c0c9ad83b50d462fea93bcbd1054e2d92138c27112121792938c6af178949b605b8390a4bb20cc3898a4ea4ab1a0c1a09578a48f0cfc4034f0b832e06648584e939e163d041618e92a4830d7c4a7522d8a72067c0ce84811f8148962418481016e1b543248390a43306c42f25217892653d23ddd14f0b1219443dd50a184220d7c196441f883e42823f9c52d0fe61b9a906d3e121bd478e35593f489431a6c81987cd23c6159c25086baa4030584704518f86ca0d3a3e5d18f0a55)))) (q (q (ReplayFast.packedGroup 6 0x3a7eb078635080600149c3848f09f204fc0a59611277a4cf47cd8e9f0bff10e421f8423082247bc2258ea10aba17fc3319021045311741144ea195763b647804e9f8806123c21f846104e20e426efc73d0e9a580a002d60f0c6a139c35784e9000a3e6c06e961b2802440c1c184390d9e1064af18fd5271a01fa6bdc811001e1d0a394c3830d9d0016b07849d000a12dc3948e89084610e46bd8eff1dee3924227936c9af718d4a87844b26d91e96b018ddf0e9d1ca631a84e72c1e3e6c00284b70d5e532c24e87292976121405f80d308963b3c000cd7b0002384479b8f350f4a39526bdce331f123dfc3d28e6c800337dc7bd81f51af600040968dfd1d3e38ec3d2cd5301061ccc0574001800e1c7400087190e5e1e940578d531cc535ee0038ea11c5235ec732812d29213b667198ead247239b2767c4b30d5e534c34487630d9e0b348ea95f68e5318d4273960f1f36001421f843928621ca2713ce2702be3a7a6bdcea102be38a2394c0eb09661abc39486c91af6475416681ab2a660ae2394c3db07210016b0786af2996139c31a849d000a3acc7cd8e89087201be44d80431c1239fc7808ee31dea049440881f5019244b2002d60f0c6a3a2421f84392862139c7cd86af299613a424e80050e52049c0218e8b1c223cfc79a8811018e057c1f887432b5601bca0582bb1e0a07ac1788f168e53139c35794cb09d212740658127084618d47cd87291c663ab40af96488e53032c09380430c6a3e6c21c8df7084607d43948ecf1bfa3a7c1f8871b0e3242cc39e810d0016027a767c127008620440af8743278e389a394c0cb024e18d47cd842308721ca4b248dfc8e5307d406581271022502c39e83f10e9a03a47134005a99657bc6ff8ebb018e532c31a8ed91bca07d4002875301d1001601887311f7a3b44002848521c2112c9d08e40800b1ca40188423087202747678005278d59260c593858e9a1d3c39e90b3270a0432b23c1270315532ea659210ac8b09a4086564394ae14645344ba59a3231445d287171a2111266dd83a524de11242425597a84a48ea3fac7f5072154264c4898d12f603dc4bc4c1d983a25faa79c0c3031940fe33d903ea61b466498653258cd6565a93bd32524ed28f61ad8a3c8aff049c2bf545b8bd644aa457c041115d23060f788c0a38304948e050bb824a516a721c3531c85104e2099508838b16ac0e24495809242ea20cc419092900fe201803e8a231444a79544d842a5132af8c60b2be1420e35a908287b3084c1ec564186660e42b1fcc390b06315a076c4e901d94db677b936d1de958ee20184f8ac67060ca1f80eb005d58ae34485ab0d9d588e10281b2ac430494a05561fa2da4eac264561b88060374246561983020e42b09d2e704f1583e31a8faf284a1212825cccb2096333ab02c17f072156ee7998ebb05ee3cbaad5cebb14223a2a851c5732145543e069960eaa0f0fe41ef54d7a9ae2042a71c8110e7a1d34a2e54d78e7e42cca71400d9dc63924062800c9d5f07cc75754c387da248aa03d23b261136de3358db6a0773b5c7558f4d1cd63ddc79e8f2b024a0bdca834c1dac262a92574cae9207631841ad8c1ca0772ba459f4dc59b8a217a6ead037207637529e8d40703254d062e885d704f14c3692281e105620ba20d8d38b057206c4121529d8d42201a0e2c1c50159467694e863a9f3b00940d68f9ca293034c8a443b7a71e0eda812c407261a16c223ec31b07250ede92583b6883b101c81243b7883a4f44a6193d1076e01dc91d441da7a20edc8b580d9080611f411e845d08be1074053846709dd11f620183b701b211f48b5911f2682467431694d6a33b100c1db80d908fa18d48ce8488a9af568420e80a6a7a340041db863527a21104af553d1a246176c1db91c308fa0d9c04393d102b94676043941d02ba10549e8447d876e11f41b69269272a4cd40c1514b86da0e42773cee72b7639fa773c1632b552566628833f174911f6ae88958876f0edc773919c876f452c23e83b72987142c277541d86ce0d24842514ba2960edc9c9930912fd452e1db926922960db49ca807729c94e360dd9532a61357d4a6b514b876e25660cd84ee88fb0edc4ac8ff10cda18d423e8fac92b30edc31a84ef00ee256423e94c3283925661db939284e309c44ac4ee7876e49a4277807706da4e540cd8e57a49653922ddc5bb1ddd11f620185331dcd0ede1db831b076e084c23e86ab22d618d417386cf040a101c0e385b49bcb37fc0af8e7292eb07bc0f48f0288fb0d4c1dbd00108fa470c1b6837b06ee0d9c31a912312ea37942ee86ab076e4c2223ec6352002448c4ba8de507fe58648a58393029613c48e1836d06ce11f41ff814b06424e3472b514b8c6a400489189751bca470c1ba836d06ce448c2ee85d10d5609141dbc7d7076e494c8a54de5aa1e14ccb02463d9bca18f2b0cc5392c0b3f64b07497592ea18d480095eaabef0ffc8b694d3292a1a2487655e582ca05846fe4975a38625d489185db20021aac1bd84ff0cce10043674975abca25d2af5c53309095796a1b85330a2525d68e190011fce0db41b395e5286e4efc27689752bea57aaaf7c12d024e39ca7bdc3f107da3deaaf2d1c3224617742e88379048d578609681331d214aa639092a90b19571e90c8676ab8338cc780815f1d5956ee0b48e98ab57) (ReplayFast.packedGroup 6 0x17842a3854509d2229c883829f002a09ec88183730721236e36590a491770ab460348a791f23f52224c1c90bb241a40e484e7114e3ebc22448a789ce0724758851306a623e445d85470a8a3f542a1800119b6021433286af0d9e229c6978da691770c8405b80a511d9229e75886710bc2174c33286af0d9e0e442c08afd06b2091445384c9077a4872176c2ed15fa1b3a458d08f27c507260e488f90e191ff628391a88fc31a0c5c3475f8be6457a38bc333030518fe31280b123b510862109333175517fe6288b2f1fbe302218ec31d00fd16a65378a4714fe28cc2f9886a8393072482f8ac322161abc27392eb22d61f5c1ed8ea083930d241a994370bfe144c0e486af0b521eac27484e7067a1d7c3f0871713de31a45c38c35124216fc662958f0f4242c429e863f103611d4588953b191d1c5e3f084e70d5e1d7ca1b851309d2563c2fd902b286e144c2c086cb0c7e1c5c2838ea91e9622c445d8ad10ffa2c4a45dc35f0c9a253c2f98b6891632d5c61b87fd858643323f0c4e70d5e1d7c2fd902b286e144c2748ccd18e630fc49d8cd711b6563c85885f10c7e11d458d8c9706be08443fe475f8d121f948b690ed292918fe2fd902b0c4a085447d88b1216117fe2d481c906a617e4815846909d21abc273833d099617fc31f958d2b3e11fc3af87170a0e249c3f086cf016e4a5445d894f112d1f8633c86890fc1249e26588f316ae01fc34181c50fc11c5e4d089c713e61c5c4c9475f970e30d458885bf06be1d7c43547e18fc2141c372881b104a3f44389852b0a3230a45bb923316091f864d089c713e2264c2f788908c7f17e481584690b4618fc4908915124e24ac30c85190bde1a043f045ff8bf240ac2349437199a2e3c61f8c971276337c15485190c7e1a7cacf85ff163523c67d5857a8f3f2e945974765a17a0d7c48d908f106a0ed4712857a8bff0d7c2bd8fab123507261a483530bfe16a427484e7067a17ec81589fb0eca1e7c0e485a31a3a31044a18b9118ea42c42f987a108ea22c440d8c992a762c720e4c5fb2c16192c31195891ba201d412287d707661f940e488b9804a552a458c5fb0c4a0a3a3cfd4370a2658f4ac785a30d96336462089431722393c78582a910360e447e8835906d2246c58e476589ce13a42d494372c7a17fc2fd86af1882250c5c8863f21a211fc58e80b700fe58ac66c85ef23562fda31fc47f216117fea1b8cec8b530d241a985a90bfe000419e8c3b17161a0cabc8bf08bff50dc0008ce48b530004673400598b60d7460b4001800217fc2a085430c6a0cf41c0838512ce549c00287650c7e3772002c5010c6a150c4b3841d0996100c7cd933d1f8615042a185a90f3e001244acde51d6520762f492cc8f4b17ac326472985ee3a42386c4e709d23e8a362c5eb27de3632343c68709f117fe36280010c6a100c37a8377070a1c3403c814509d23ebc11a863524e61bd4208843f032216e439485ff08c24fca394c18308c243c2386c40309f2000420186c50d5e40840278fa28d8b0004201813f00963e8a223ca3d06c228b2000c0011f86583c000866b088e100c36286351f3636ec2a085430cca140419e84cb0e1a378c6a78d9d07e21e9440e87291b311e966c180431ade015c6dd80372bde057c83c470d8c6a100c7cd85d90bbe35d424a928f08c6108cb0d8d4f1b321e946b746c5a9964cf22d4c5410a8618d450e9526888f18d400094330cca174c2a190250d6e22e42038d2f25ce15042ec84471ad6497c33585e10ce6151c2a2938f20d222547ea8da7048a0e44386805706e609346dc8dbf2c3a4742128d5fd004e3cbc2d480b985863c12013c8b104a209547284001ac1e009c0008149284e1b1436584070172213606e8da68b533cbc4ba875681731abca1b849324a223e494d8513082a18d40ba819902aa13242d4807f126602e23abcf2f1d763a2c9fa8f32817310fc05c9260804f000401394270c6a101c03c85b903225842037c9eb13ce271407b89ae804f009c03780010d9658121e4c39707d20f22169c2d327150cd60f9936280df583ca06806e812b1d5c28e406fac1e009c00086c50d5e101c31a806f0a261214249815102aa13f494d86eb0992587c05c406f8002009c19a8423271e127404a806e866b1b2cb0c4095ac1e0004365938f004e1b1404a80ed0196379421c8433087e341c35786b7093a0e441b49021030205440aa929b0172428c19a815f1c2e3834a4e8dec8173117490c80b8812b108c00086cb271e009c24e8d070722060431e809503150cd6748884d1d0d03b6ab98e8a812b1d343a7873d216602549e593851c8102566fe88111bfd009e0138e892c1d009e00086c50d5e101cb078635004e10fc47885b5066a02542b680ec91e3583c35780010d8a10fc31a9261066a025422e80eda02623c2013c0010d8a03b400086c5080e165c74f86af066a009c750c3df20410cd6928815d066a4a6a74fc0010b5613a42358e5b11e101be73f8e091d66535c7244005903a3c02000c0052c1e100c99e86351f3612749c39611277a13e42478065027e10fc21c84191d3e3a84767806f2a7218d42018f9b277a18f4b089387091e10e420c843f09f20194208844b267a1274349800109263f5425a845d2b8d3b3e2ae81bf1fa93a860028e9f2c1e100c27c814b277a5862037c06f1d65)) (q (ReplayFast.packedGroup 6 0x155a58fc14f1a962c7c68b8d15189e301c68486812af12c7e0ff8ccd029e352c5cf8b1f199d2e7e3408cc4963f183434285eb0d5a51d481689e322be4bcc411858127a21f748ae946f07ae3f524f1c60d0bd61966972902c8bff1a0c3408b9e83ff2c7c94c81ff0636256432c8d6c83ff4a64356814f1a9633c419e895904261b4c0ff94610bfe23de1a18c4f18a623dc5e38c4d0d02278c8be4cf199920c7c68c8c51165e302445392fc863f4a6418f9038963f33c46798cf51886498458f4d6d9a2e313c596929d1745352e3568689258933be3068d2c99ab10c48264cb78cf64bb48fe4ca1855250420a7c14f09dd323e54a8c0a98d33bcc7aa816302ce3a74710937b2add2c1e0b59200936b1aa41568804932b1a8434f8cee91e30d7c4788816917722ec91748a78c1a47ea1c4c33d12b20c6c1c447659c3a497c7b247038af63eac8b6414faba2053a1facd951ada057c6a542b19bf6386a119d4ed1f564282111c0ed1dc5054e77390b51ec9053e111829f13de4e7420195cb1fb202dc1c98353029e0da493d8223273a100cae58fd9016e0e4c1b294370bf640ac0ef833d09e2048c9c781811c020d6435b815102aa2554119900b0346085c0a984151d2a13fc32093bc82a7489491d88a7191e31a40a98df303ce094c1fa42338bf640acae585010a2613ec234823d04660c5401e8f7f186a335441685bf22220ac458f8b310a361c0a18ac4390fb10ac6583962f194108ce68c8b2f18a23a8c3b24223829e0d941b4939d1d62572c1bb837b06b250dc35b87251c02265465b938f27c63eec173840701e20ac411882330446071c8798fa7062a26d46fdce7d1c0e05846fd431585760c5265bc959196d0c567778f431cba559406181930ea21e2418a81e903de3c7c9228f0ca073363440d8f99199e3d4681b92fb0d422fe2758d39d1d620e4c0a593ce9d6350dc0a7836906ca0d6419e8353196f332432cc5ff196e17ac329865929ce49da65bc5ff063e33242f58cb68bff17fc68c4cb78dce206c7cc8fd10656314c62792fb178d278e280900a936b278c75183430821053e4da829f029d104662193c718a5053ea0589b5273a50fca1b840301be49cc05b8411279e04fc0a281832a26117c2308eb1196e053c81c4cb7a53232dc92e948d05cd3ac675890f0996f25647a98ec31ea212b465b540ba73a26d4925828d1df526d69ce89b502960c84504c0151397512c0c149b5a73a0e424caca09132a26d47ef89caa753388479980c9275138de0628e36a7df17646078462a7c7084c17593d58cde1b3a9e8cbdf18864f1e28d8c2c97bf2f7cabc851b17f14ef6333866d0d9d4ea67998ecd1cc23d1471b8f20a73b100c9a453878baa176c20a9486a70b07a40f98f1692d3569c0608e48835306a44b4536d9b1a2a829b4c3fb26d24b9a2cdc59b19d149469288c66a62b01ec039848ca59b30f42678c328b4f2e142678b8c8b4b169c2d2807ea5772424323864327e54a3e2cc9630877311a4311939d07711b0636386c10ced49462678c70a4470bdc6d4472d81061cb2395cd750e5650dc54d815720951cae3958d75285927f610c95da93c7278c504431fac7a0c7c61a49e393fa146c4f1472ba44605440aa900b28ca49441589461037a1caca4582e8a4a335d44ac931724a23d92911cd751535257e2c5895e8cfb19f42c5860d2a56488c41883070fba4aec1c44a07a86e412a4acca0712b2281c1a1834516b549861a187a4a4bf059c7774ed3826a3b4a92ecfbb2095494677389eea473345468889c50b06342a912d3d5199948661a087a4a3e71a0c8f7c2a90c9d3e2e7c589f6a3ab030c07091d1858240527c5c4cf13d93e167c58ed509563e126bdc4ab1af5028606380a0a2db0d7c813512d8a0e2a92876d22502ca05a471750b59dce3bf40b08ea8932349744c896151319429635086a3136539e620a841b090934ae6958b6506862efa5a1ce79168541662838b1aa04b141c67249a5a336269450f83411399408606c923a8513030c1444e719ce228b27c8d47d19d93e2658c84cf161d3dfe340868317113dee8c69587262a0c9277bd1b90cde3eea770c29f08f9201e95189931342271c1a0880684f70ff41fb83a283af075c13d4edd8c920e4a643cc2505c30b8464349e793a2279c5114a3b947629ea76cc67b23e53b3e62f8b3d1fbe306a4ccc9992b162bea750c36928ad3a7e3c987cd23ae307a6eecddd1bb614a46cc46858d421a8c5fc45c58d0a1712744ccc31d0b133c6754e058a0a32026bace051c1d00f60df803c9267106ca5a8d74863f16fc499431d863e0c7223fc47f08f201fa723c07b2945389610b802e9c1f3bf47c585271f21382e072951c9c0b3814705454d837a1532705ceff0a523e3a702c5230a4a3be26f5cccf0b7e30d44998ccc9b7317cc4484d758bf641626b5c0f719cd34be5a090b518c526ee4dd8ce29a3b3aac718815f1dfd335e2fc8215088209124ddc9cd275226ea647cdeb1c8d31a67058e8502be3b725d2d62501964f424f3d571144d23ee14f83690c7e0da447d49c5981234448d98b2e92671934588408f81a6023a169c2b905a65442493c6252a8123ee10a959f0c4a584a46dc62308c5229e4538ee101923812453c0cb018e383a224c3091ae50726a1b834908921abc0e4866511b61b3c2d781390bb2) (q (ReplayFast.packedGroup 6 0x41149618831105a0cf43ee870f0cfa55ac2848c3718422afc47985dd2195134e07b82ad06860d7467192fb1fe620b204cc961050202646768c3f01ee0d746588bbb26b60cfc9f0409992c20a042e28c41050225842e28ceb19ce19ec1a185eb205a208c410881b0f5e1f743e68fd1152a32645c8893d1282475c180865709aa134c2c08591013231d487c88e90cce19b48ad40998bd614242058919085e02646eb45c593c6281c822882d0e1e2b544d285c495ab36145ab4a079852278e1a1889d2af127165dd8b3d132b0cfc478496197ea0a045fb8bc317e20d0c2f5860d12c2146c5ed4961a5862fca32bc60f19d6528466c45c58d42227461486190a364bcc2f58c3a895f3e8c1c842818502194432b84af0b8a33b461f8995192d17160cd89610b89249eabc8925952a2c722e2c9270b8a21661a2880386862d5a2e2c6570ca2171461b8c41185217bc30c851b25e5171632f86510922066cabc8c9919ce2e4466c85eb0c1e40b487c88591046208463a8b1d0f5e1dec284892d051a34b41c88307124912be5fa8bdb17ee2f0c5f886190a360d0c80d4281895e0a042e291530636249a2e2c19b12c21aa42e289c518c61b6c40149c58d52171467689958a360d747bb42818336258414048c38d0230da140c4af0d5a066c2a1892711860a0419e834506860e345b29351139650f428d93351a390a061408c411efe1aa430c851b25e617bc61b42819efe1b6435482ad2af2339c8168281104247b45d742819efe55e42f582810a7a3362461cf7f10ce30a4abc8c9890071aa46318c5710062d8a2e2ccb518622e04654835d055a0cfc2e24867868a0d0c5aa4803900641123dcc35d1ffe31a440d8d8c895f1ab40cd8bdb10ce307c60b8bcf11ce1a84306851b208a3ddc418882f06be1f743dc8aeb095e18ac461866128de407c5ec486790ce25861a9936a90cf249c4b0886717e125861a18b42924f1ab434491630b2e52148a9915722b2080c9bf48679efe40b440d8f99208a2fda0eac9ef029f07540a7919310cd23dea3d8d3290cf0754ad98867029e075447b8ccb186a49a4ada833d19922c445f595b9198d23dea1b814e90cf347c0ea414f83aa56cc0a745bf854e219a0a7c157029d0bce3cc82f30941053e0ea814f199630d46648ccd068619ec81688230fba332c2df8cc91a3e331c45dc60b06e3162431b414f86e207540a791ba8fc351ec31b437183aa256447b8ccd170e1f8497c892706e2478c84a8ccb1992331c816860b11762082493ccc90fc240b4410836d2ba2425466589271176331a493c6110c162caa47bc6d90dba314245dc7cd0cfe162418084a117f1229e3148fb084670d7c11948838cde1b4208cc119195d1e7e4aa94e883ab07544f7472386ca45dc4b0829f0692479c1c7838b0cde065caa981ab11ea0c92342cf611d9612a47b341d582ae0752330c5ed1105075650381d48353188cae68fc306ae572491581a920d9184e93a859911a24384a0a45ff8166329c4934557852e234c97881cb0b024d0486843899e1649b20eacc35199a0754667431f8c4a0a5c9cf41d583aa0e241ac85ff132a155c8258369063d17fe1c483590686053c342904b237e1f84309438983aa053c1c485ff209619848df904a8cc30a5c312831b0daa0e440bb953e8c2755e4a6e868e8bff0d0c2ff45578fc20d0c2df868f22be0aa43098ba087130d0c6f5431f86860c7c57295790d02443c594431f868616fc32641d5829e075418f8d1918a60d0c1c48d1306d2345c68c85eb06b22cc4a208661174e34346058b3127822a521c4c3691a32345c2f58c5306860d645989441174e19846868389199619ec2ab902c8cc343f42abc81b1fa2323a18fcc35199a0d0c0ea8369063d10461af9529214107560ea904a8713084c356916e85031a0c39141d5999e198418d895903aa0a046798d1518a23024688879f0c1a4b5c31885cd114d0a063308685063625640ea82810c62328c1c48411189e2d6c2f593de8713155c1c44631864202cc31883871395155e3f085568cc3075433089591176314c1a18d18917722ec6798d1518a2302468890df1062422447b95a527063294afd8d0a91ef48e4a4c89c491770d0c6278c43187222ecad29383185a412462648bb868630e45e3833d25324c3457a94612366526447b466183aa19846798d191a2a31446048d110d52183415692d7245e173459795a5114f48c46524661999e07541408661189e301cabc86830d022e8c9c18d088cc3198445d858103aa0a0445389e2917707540a782810cc24a8461a8213114e278cabc8557180a5764af68583242a3312453d383173d198661a85ff8fc255e45f545578c1a17ac342915f17be4bca140d29905020c7c67a8c531a2e2cc46058d130d520ab41088611123607343ca908906a60c147a9431f8d0a0c7c62788bb16590a0694c8cc90bd60a04ab68c52850317ac34288a71ea2457c41686831f522d6c56a8a95169507fe0cc80b1139507560ff81d5063625641408d171a2a313c1c4cc0717461a0cabc42818636256431583891a32314460486850c1a42f41ae92d70cc2083c3bf82808713333c1c4859722c656948ac94468713183434285eb063625642ff915f25e656949e841d583fe18ac3569475029e2c7c4ac828d042a476c109838904f202c4369819703aa) (ReplayFast.packedGroup 6 0xd7c3dc413d807607440ea803b1866131c26a813d067a1534ad285748a9b2b54ab5867d0a0243e4a3288f312aa19d4336854d1fa915d6350881b1f32194481b413d89aa1a840cd860d0bd640b4a75882306b21f7431895130aea04f4871863a8c631354350865129d5131e263868311862d5c2a08926898f066c23386a1098e0cf41a2867d10363e6481b8359071a4dac32f8b430c623fe233ec8ff1841197e31486ad297e066c86e838c898f1a840cd860d0bd640b4a75882306b21f7432880b31396131a328cbc306c22bc22c8d0f1072107460ea8591033607422c8c6a12b4a1642263c4c70721164694a828089ab19ec61e444d8c161624a5c856703960ef46b04421a48e2e2a03bc2810b220aa45cb403b807656cc01d807703a90b8696a8c9a83ff18942fd8215195e476c9cc95a9048901de03b8c3f00ee33b4170807703fe1a3c03b82e103fe108426a4431a8be33a2210d583067a11345fa42e180ee33b403b8c3f08f6108426a82e10cfa196420586a10a3615ec41891e50ca20cfc21880f7138a4ab469146518a361a842bd882d1f5220c420586508cb32bac07b8b3c8ca323c454a91e508632d3c9568c0c884311ec0cd843106b2108464e8b251902300420582ad0ca20cf419f8ee1173519464a6891b0f2a479485f8cf6884310c41ac819b08420cf419f86510cbe146c23d819b053e196423e8cdf1c962b6a32fcee1169d194619e8ee11701108664b935b105a3ea458d8a9517e901de21080770336560ca3c81ff067a56442808c41186630a428d83051879108623d80771882108461085090ca1196630f85430bf60a7c91595170726022c45b82b08ca330f45788bc30cf61be2210cc33084230a2218c19b287e2b12210caf11786392c37e8c3880ef01dc2108cc303fe19f2210c07708f60d0c0cd947906d207fc218943f193231d42f995910a020a5c675867b0dd2208c844855719c2545c210862f862e0c648044421810a515465782f1084110c60ff8343033651e4ac885010862146c1828bf3089b0d749f0935a88631a4464a4305aaa20a563b791fc83ff18940cd947906d20c8c0ff943f2162572203bc295161e0a5423d8cc306860d7c6468c670be614242058077086250e48f54295860a0a5458e847b160a186428d834315fe17cc9618b18852b0c145828b1d08f60d0c57f85090dfa0f9428d8ae1162a4a5415683c5076a3dac7ad882d06ea550c3288294860b0c1423d844d0cb231d46758bf70cf60d6c03b444d8c5e3262182c34308f61bf4182865f04221b645fb8ce118ea1aa41ad8a95039a17cc226465f86861a841af851b26b623c44168fa9152a246ca63865f0ca641345eb8b45078a0c6c14a430599320d0c1af861b0d4208446488bdb039a40a43ca908f211220d4182857a8dfb187c2cc95c88cb30d0c28d8fc48c5f08441a186a10c360d7ca7686fd105a206c7d48e2c80ef0d0c2848cd48077075401d95d103363e7c1b686590c5e01dc72b465983363e7c1b6853b0c5e134e28581552806060ca1a857481332c5454a8bee8077026466180991982026401d8c33197632f434f834317d20d7426941d1868617ac3268b0f0f562fa204cc09919da00ec04c8ce7188223a467083430cb2281c411908903a233aa503c343205a19ec67546598bd63c646568cb30cf6162432c48e991d232624f1cf5b1eb212a476248e999c20f941a183c5010a2fdc47488d30fc61c3c9ee90fd1722249c66c48e9839a2c741b48f6d05ea0bec7a3944b1da102660ea803b013223a24b0c675231523a661f8c970a3623a44b0833d287a304c7ef8b3492c3325c822882d1f52146c609835d152a3ddc1b48b34924f0d4c0e38eec813300ec04c8c391852146c474c3c507ca3e1a04cc03b013207523dcc35d15cd1eae1b487b88133026464983e50a362fc466d835d078a392cad78f6a87cb0f947cb83e31c7209ea04cc3430336026428d90451dfe20b43878d8d0a02058c29d938f1d5502660cd83430d4202641b487b917b502661a185eb0c9a2b7c1ae8280807700ec04c468fa8c6340204cccc301323302345c5a12779026604c8cbc8cfb508465f465798fe03dc5ea409998662fa41ae86a301311716abc8bdc807700ec0ea44d58d1632c2269c5eb0c1a40dc8af882d0ca63fca04cc34327c240da01dc4d319da134c62084d301322fdc26a834306d200ec6738ceb163a17ac33d959880770c6c8a98b1d0076336226ac09909a62fdc1b48b9119ce221c58e44d381320da41ac84d30b8a30fc32b80f703363b3c7ef88a906a6135232bcb0b0d421fc44168fa9055a3f7c4cc832a8b8b0da41ac85c515de195c1b483590b8a30ec350835906d2171457787f1105a1c3c0cd85eb1852146c33e8c3d25863b640b48efe8cfb150c356831b237e454c3d58c371d5643f40b7917a8caf1a841ac87f1105a1c3c56a8c3a8b8b1a841568343050256b22c8c34305021a3c917868315ad134e5fa84d31785135610991bf22ae11f42768fa289a71a845f88281868617ac81b864d105a1c3c83d40998502258404c84d319da30fc0cd80f706ba32c428d8ef106a63d4c0b2816102d2387c74d8f732632142c9cc818289a7134c62084d319d6339c33d83430bd640b4411881b0fba3f444938c992706195a269c4d3187a30ec33d819b0a8617ac3068c290a36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc1ab83d10b4e2e3419683d70a0a2da2196c32d16bd0f4628b83d1099e3d7c19f84110a0a3082208cc3b081b133c1ebc5172bbd0f463508c3d248e2c6203bc76f02ae08a402895a507a20e9c1eb8b9917362d649fb869700ed0f5e1eb8697081a10421d3c507074d104662289a504662c82206c40d19022c0490c8c22881b103419f80f708222b8a206c67f030f061c62443d799c6311c680921916450f460ef876e879b2d845dd8ad9068608ca15cc9c518bd08a6114815700a21dbc5c882b919850ebe2828c748573106c8ec860518821b741548ce718ea2c7491080850a4218446758943057233842c484a10ff643aa15cc41b0c52179410b91df1fa908a60ab80512b4a34ac3b782291a0a22dc5ce8cff18962c9c2f58ca0845334ac1148c631a6e2efc5a082a9099e19fc74f94fe845308a45b2825d977a2dd456e859516a108a628391a90d06208440d87cd1fa208a415494ff167e133c8eb8aec84531a0c63084cf015f475c5e84051815e11a4a1b8229015e0144ad28157056209741a2834316b10ac65cd8b25129a3124923831511650976ad2815704ba2e5c5ac87a515a509760ab95a50ede141c8d4881b1fa2097434182b115e655e457142b18bd6141c8d4881b1f32055c326905b178908a6a1b876f00a2055cad281df83be08a4142c999068a0d0c5664229a0b22c6c89f8b1683bf1a8414281df0452200c5c742858a0e2e3c9238c3e8453077c5c786a1227e108461d41df8d42145c30d86fb105a1c3c92391a9187d02be3b78051015e50dc0ef841b038a25540ab84750c4617ec14f893320da5724237939f2056140410785811e1602dc76e8391067a0d640c088db077a08a4454921d120630e2114ccfb1802312440790b72051077e20d81c512aa145c23a86232b4a0a7c83695c908de085c785928f016e0e440c0817f1e7a3cac7a68e6b1c6e3b5a057d43700a21dbc0ab95a5015e077c5cd8b9716b2498456941df82ae1a8428b81df15b62d8c85e870283bf145c28381df23360d0caea90e516a620c441986810f5e1f743898b5d258214b4300858102ca4e94a1841df8d4244fc5af823315ad02be02881572b4a02bc0ef8c49164a3f7c60041df80a21dbc05795a50a0e0d1434191a910363f4411495a503bd09765909233188908a67ff923315c5077e0ab8c23030f2bcc37c8bc4815f56943b7815708961a8428b81df05721834aea883110661ebc80e87dd0e260e9c114833f1332309448089050bda4b04251852d0a5616040fa8285030e0594266871d085e10ac39785cd081a0e945a180af288e0d8412e963f0396229a114c76f02ae56940ef83a70d42145c15c95d510661c4c0aa815104523d8c290852d030a4ccc8c6810305610e9e2828c728573316c59c82a90e0508a63b781572b4a077c28b95d5106220b441987dd1f521c4c11482a90b420caa114c60d2b4a055c6128afb0bda2f3c1b0912106ea3dda0efc5170d42141c1a286832352439440d8f991fa21bec2e4861b23062bda0dfc4a5095a3b1a028d43700a102e605c8f2e80a3106c3b78051037e0716024804f11b506fe2908469010a144c499405182ae0f44ad2876f119e0f5c0e281df11e21dbc0ab95a5074e0f5c0e28689119e054420d808509f608a40df82b91faa0ebc209930b00a20f343608e2307261174ac2422982ae13ec1e895a50ede0e9c1eb81c503be1a24467808504523f548c5866f0ab108a620d841304524c2a2acc68902a257149c5843923090e9ead288cf0ede0e9c7d6889f0cda0f5c3008558874f0e9c3b743d18d5a0f4431494bf062a227e3b785211f22144c98b95ed113e383c7ec9406913f199c0cc9349113d233e485897312d6233c456888711d506fe10b81bf239523c67d6896120150f5e290963d11d231046768b91163a221c5fb43158c0e05540a89007042e402c7ea84fb07ae0c52474cd35166e317469a8bb9167646ac60c48c9a5461bea461c5330cf922de33d8683173122a6341868117250dc630783708f734e641788baa8f6319ecab547a18f621c3c3d047ab869254521d0c3a1273518c605386308edf055c01d46918c565302347cbbd0d0634da345d317247618c233ed2112611197e96981d4865b03dc5a6403b83aa4b4c01d413d81ee2d1a01dc13d007630fa10ed1b3179d00ee01d95d70076569419641d7843a075a318d595160e16ea2bac2130ae9167e7178f6502d63aa2196c32d027a10c467645919a3634a2196c1d5033604f40ea803b0b4211b423885910b3e18c436a85810cbe0e341c9817f12ce43cc4939317029a3f2445488c9067e0cb232fcb1b067a0cb6108832d0f2a42245fa842519bd18c618390dd063622a4473896311920cfc6b945a1a15e34ba2cfc4670a6613b47d6923f204237c42cf93bd06420dd4504459f8a6624ec805821708e613b423692e70a663eb433a900b2c463f3a1e8c62907a2167ca604591833618a435694bf0a86106c239846d016e18c48df86d50b4201fc98b930502fe164432f46318c521ab4a5f85331f9e1a2c7d6413d8076575c09e44c78cf61aea09ec03b027a11c40ea413d827a131c6734575863a1b42263c13d03aa00ec2638c408a9b0d4c7d1847c898f56945fb84c708ce31d2263c5090686363440d8fd1124904f601d813d187632f4ad286a106862fc415695ac83a3) (ReplayFast.packedGroup 6 0x56cc8e182292b46338a114d0950fba141c28a860f0bd6516cae9863b2b461fcc26684d103ea062466e828321121ed41e288d30452115c02281cb0e5e02a4129871d04ee2282114d0890f6a0f14469845108ae103c9b9411980a2325c01e80510d061dbc3fe88210f9a04641b695b3238608a208cc76f06da470c84a87fd10421f343418507192a133c8eb95cf17c100f6028876f007a04645bc8b9b173a141c28c83a702ae2d641a18305173209745cb88d1172a42044168fa90e1e104212ecb9b16b20d0c5ce850704ba36321d3c03d02322dac08c803d17361dbc5ce85f302ae2d641a192a504bb206c7ff8b48823300f45c7803d00a21dbc283811916ee0974822882d0e1e0e9c0ab8803113a1b921d3c1570a0e4114416870f22f63ea41d38b8b08220cf41a18b5d0fca168c14f95c9087a37d2208c6e50ca62d5c7bf8fb30b46567c94a43a78a0e200c89f425d807a2e4208cc0510ede141c01e841104ba14542109045106220b441987af0e1e1c4c08c8b730cf60c14872834316e20e9c5a944218a2a2dd45de867b2b7d09762838b8304ba2dfa208c76f0a0e10445c89045106220b441987af0e1e1c4c8bd811916da10842fa87e50b4645645a290d124ea2b3c7258b6e88431dbc2088b91208a20c43d7882d0e1e20cc38981190a0e055c5b88b5308270d0c89f41198a0e17cc08c44118ede2e0c5b385f308222d5443392a510363ffc5a344118ede104445a832c8823141c5be913f02ae219a08ccfcd23ea0594527403d80a200f408c84110ede32746828d011b6620bc3e68d010cfe166c8eb8c008823014401e811902ae330c3b787fd10363e64170851908210b861708c2a8823186446443d7852e0da41c8819711f50f362188c3e823301443b783cd023200f464b8ce90cfe411441787cd099e475c5fa43d18a0a36d21d3c365074d0f366768119807a01443b78683068a046435085170ffa208440d87cd1f323f4482286fb0b92055c1e684cf23ae460c5e043cd985e55e45f2422999c6133c8eb8be282331dbc01e87fd10421f343418ceb099e475c5fb403d80a21dbc2908157007a0464114888918920f3437e88b3132a2c94312829706d22534a9a81df2b910f3619f82a900a232743b78521111233f41e688b320e620b47d48c0106ba0caa1e6c61905520cfc1da8b2519fa1ab4600862b21be20c4aa3866119010ed61af88b112350e262c0945a845301443b7803d02ae046411487fd10363e6430c85190df61a8c5f44229868a1a0c2e28c2a83bf16b41c4411980a21dbc0ab803d07a2145c35082290c3230fc4ca81df07ae04642fc8cdf16360f141e68369052e189486887e92a7e1edc20841198ede145c350899507a20ed408c8b02876b046428b8b350b661ed441885a107690f5e3b7852116360da430941df99ca1dbc1eb95d510621f7484487b50c32145c66f81df078a48c4469836908ae17040e580a922c218ea1ebc3d70edd1046054845687af1ab4aea88310a2e077c31586612a8e31ca114c0510ede055c01e83d1192d04661b4811904510f461a287fd10363e648228683185255e45ed403d807a330a1e6c3690aad00f667681571a561dbc1e6803d07a108a614f83690c4a42746579455273e1ee201ec5150a0e310415486fd045233841e280850bf653a458e83d71c9e3364344803d0fca168c828921508722fdc0e68f2287af18541e2882310361ed48448fd111a6246c12c8456845333841148c7487a30f343b781571a56310467385150d06141c30785eb2ba61b143f98d2d127a25041eb84cd09a207d40c483d087af339c58e85eb042247ca1e8c24d1bad0f360288c98874f08641a487ab2a4a576a196c36504320d243d5829f0e46576c1c5819708060c849b742b98a0e0c12158c5811f2508a63d085b2841f466c5af8ad7169a2a5484391fc80a3575c02841c5899e573a0c3c67f23ad02be34b867b228d01de267959b0b021f2c7c9405180ee17ec31180511f860a7cae683570d1a5724234922b011608140304051815e01dc02884692b4a1dbc20d8157074e07144aa906d041e08a40c38b9b16b24fdc45b8902830f0ac434b867f030e0aa419f9247164a2c042f9864e830f19fc1d3818718450ac66238d0118fe36e4591422982ae5694350851704520f34158825d15b60ae42bd425d899e145c350867b04b90ac628b86a1159a186c15c86fa8453145c350841b038a2554836820f02ae569411482b105721bec30d83158cb22bea15cc4cf09150ac633f84cf0a2e1a8412ed1670a5508a615c83452352206c7cc8fd10df6186c8c18af8815f01dc0578469035102be03b805108d2055c69595a5015e34145ce8c8318962c9c45b85f3194102be3b781571a565694042906d074e02bc5b2825d177d02be1078229099e19fc05782a9065e1e4c84787cd104e475c3728c1e815f19fc6138c631f4220843e680ae8453322469b868f18c217cc8f7407780ee445c03b822900a21dbc0ab83152b4a0ac465e88b70a0e5694ab585eb103630cc1a18fff0c9a2b8a18ac51703be3784933422980ee014488b8ce70ede3a242908ceb2c7a33b44a195cf062a338203bc22900a21dbc20d815700ee476419683d117322d6407b8b4887a30f4434b841b23b20f5c9238b0e87af055c61943d1883647640ab8c4716464a8c923432d8a42)) (q (ReplayFast.packedGroup 6 0x1c6f2881102223a4475282f903e6137c74385591d59003601e849d0132103c290839102fe06043b993170956131426082230c7a341c44d8e3d1df20034774855903e6137c78044c58956230c20744ab807a103ca27902088233a2c77181631e75103e1c9833d07220da41b28099007a2b0c0bf818105164c5c825840f0002409404f440fa096124c68384c109861c0c33586b50a2613f4a06843f0446347410785e52aaa0034293840f1bc9083e22e8632813f10441074099813e02640ba8487853e0e4204cc29f013105ee26093050955026604f8099007a05ec1c843d78c960946311848683c3013c1fb8e2281330a7c04f8391007a0e2c26280990eda065cb1d4173804e3ccc78b82591ca9026604f803d09824c5c98287a103360ec404c95250a2605cc1c2859e82e7027c01e84c1262e4c143d0819b02ee026428983b103fe078437c4099853e055c04f838b067a00f42609317260a1e840bb84690bf2211c0cd819907620614027863515860f5c0f085790ade026423f81e31c7e412c9d4903b15d2184c33f86530a6213640b9939704a208365789295163905ce26b8fb9019203146f64099807a027c2609317260a1e842fc83d7071607842bc833d08d20ec40c2804f077a025c11d8173041a1d2c3a4858107f642247e88fd329be36dc34a86090ace026461c47a1809e0e4414b8efb079e3c223c9c075090d027e14f809f02f21d5e1ab8392881f3c9c24f8e37081d027e14f809e866b23e4250409f86d206040bf81790c6a00f40f0809f0a421d5c98b8d070c7a00341118193066a50223b9c4e3108d1d5e23d902083c30784a068723a84a408204fc03d02fe05e40c08635093a1a1c98b809e85170724423409fa612350c683863d001a088c6f2833505161dd43b9874121664c8c408800b013e37f2343c0d9247600f4a06942482f7065c0cd8fcb06ae0e2c0bd85c108061a1a1ebd0d1080a0f5a2bcc61f0af246c2106c20d08fd13160cd86af03924fac26286d5009e3c2a05cc75701723a2a381c53b1aea412a0f0c5fb0cc2172c05d81e08df33b547948f4b1e7638dc73444d79c263ee426b90c48d4b13ec261468f9d7a0bdc17a8eb68cc306b4a6743138d720c4a32fc1fd11950c5618a8b4082271abc08944b58d2e1a8c25a459d8d6a4b822bcc6b50af252fc2ce8e2289b304dc09584d915d23afa32cd155248a3e72329c7d10f9e1c3c7cc86e50c9f42b42d08d2f20b62bea309cff9168e14645a845c58bbe4e1a11fc22d047e17922e0c6630cce130a2d9c2150aae091225ac69f18210c4e17b8312894f034c0be84a6896312d425844a7894e13022d3c0d3094d15b68d28e7a89bf1ae426f410d806600c4001810d1bdd15669b485731145155e8ed901904ed12ae1e79302894f117c1da44a3a51a091224fcde9093e3912250c4e909ce01fa24fc15f1c69115e0338065064910c67838e81057e3a32215c1a71f390b867e182e0884315b4319420f976e083c6714411962e33948d4881b1fa2540461d440f9dca3a3c0af8e148227041c082921102250ed61fb848c85c308643028df51bf21792129cf5f09563b2209ec14b09e104661fb94008117127c25340778c4a51ca028c5071c0900f63b781192b6601dc01e9437027a01440ab8c4680a300f4a1b8077027a01442908d031936146401e943700ee2e64154833f00a2326c30c81190bee0ed45918625052e094c1ab8fc325a2419c0458cd684a7046401e85f721a210140288e4711f504f601e8157222e01dc028803d286e04f41708c9e827b00f4a1b852100ee13bc09e85191d12094c1ab8f60827b01dc01e8119027a50dc29084ef06ae3f8c750840f1d12094c7b0440f9b6620c441987130a5649449668f89287632e2129c50f173a0cfc62541198232094c01e413d8a0a319a03bc13d007a50dc03b8b8c827b046401e9437027a14841e8c4ef099e14547c74077807a41c401e811900ee094e0289117257901de0ab803d00ee094c30f85430bee0d5c14f8fe3245602ec0458060875f14141d78c71074f308407b8bd280ef00f4a1b8119027a01dc88b8cdd19c231b426783d080ef00f42fb9437023204f428a86a504a60e9c03b8e85259a49444ca87b32a9e3e2203bd43700ee30f462083d1184101de35285150bee50dc03b8ceb18e226543d9954f163101de35285150cfe01dc2078db50f660d5c2c28fe319b101de28a8076881f31d44ca8afe874f1404282915124a231c41cc8c6a84a7445c01e42298a2a568a09ec03d20e2055c01e8051045250dc5c18b7f027a2d52114c03d222e01446328051007a046428292bd286e32646148c950d42145c4ca867f00ee2c1208cc65f007b046401e8b84838b1624ab5903d28b500f608c803d00a21dbc0e28d1f17022ecc1e2851506da56cc8e18bb717760edc26785891f0249ac7c641c5823200f43b781c52ba208a4129425d8b0252b47c94253ab662e2a114c5150a0e4e245c641c580a21dbc2838119007a347c5bd836d2b66470c5be81c516fd046608c8cc1007a014408c8c8d0ede08a41b682532b662ff43fe88210f9a338c34191f723ad094e84a8cbb068a183c6968589197d08a6ae8803c823300f408c82292ba2347c12995b319c9094e3b78ce90cfe133c8a78cde84531dbc01e81190ffa20943898823068a1a0c283836d0a2a) (ReplayFast.packedGroup 6 0x1b3a02bc6530d0e100c0e482ed027a131411d95cb0bba22fc6dd85430a8a57741fa83e909e204fc9908057024636ec01b93250c6a04e40f690c487eb363c6b381631b9d0bb637c83f50bb2448c04286530d0e07242ef82ed029e255428b851900924fbc48b42ed8bb2448c04285430a8a194c34381c92bba100c33585df0ce619945458463009245240698703063a0bb2381c66b0ba6199405b944d26261b3a37cc6870d251a3e17482052c2d07b60f6868e8d9b0c6c07f46c78882036499d88cc8ca7177c338865309fd1a9628b8519122d194ea1b85410cd6199436685430da235fc8a0820b0d0e144c2348dc90ca51a4e7e18c588d1f58b46d746878bbe19c427f85330cfb19ac2a085430cca1b343688d7f0416450423884830ca74fa48cf80390556199433586d1123a02da0f6c1ed03ce366a327c37d067518ce0348063091d172e00e85ca8adb2a4c2b68a568c27036422092ce8287050c18b8d268bcf0fcca0c45dd846a13122ebc06900ce20a22e5c065020116ee922932b03b116ce90291c0838b19ec0e2459fa9de0bdc11b459d85ee3b522bcc12902663aca2b6ca6d01ee2a5a2b3c5dd0bae382a2afc4390a25156640490028aaf1764b1a829f262655d2298d38526c5147e310925a8a3b29942678a5a89cb139434e86a315911396532869714d1137e6a28d3f1b1605ac6ae44c59a9236c2257d0ed0ec9008e012801b0046086c84844a787ee0b9224fcf2129ea3b32192c07b00fa0c921e7d1f719910b962208dd085a70fa41f78dcc850f0d141a18a4084d7321c645422389de1caa106c73526ad074600083b68227036c69c410d81aa558a052ca33154e0d841af8a5280db2aec01ecce314c62b1c07b8a76801b00f40528113001a01b41c18199064204343438170821b05d419a84de814b00340368147064a1a1c9f2406d80da4b44036850d00da043400694370ad901b601e806d0226043427181c902a60434036803d09c6044c0e4809f007a043403684e3001a139c47c80b7014a144a0c9c2870eea1de43a0875505ca57bc0c9406d821a01b433e810d0a660742036c03d001a0744ac3806c83a300342b6810d801a00f410684a70d5e0c8c19094c50096422c86e8477021a57e41fb92e0821b00f4106853b094e0034a1b8321298a05fc1c7804b21ba4fa4845817d022e1abc28080ff15861a1c3c8822304d61b1c24990d52536055c2c0833d021a428c16980270bce18040e88b0d0c6e1fe43fb870f1f32363432741d191d2074457b426b8d0e003407f8223007a08342538323064253140bf879102fa001c68e863d009611dc35786b70a42127486995c10d1209ac0fa8df7079e055c1f8810d095e57f412a9493093d12be14387710f8e4a5c28f44a7801a03fc34384c5094e08340be803d0982117c1fb808d0ac2034c0c084af289e1222257c47b03fd129e00684e524fa05fc01e8115064a081c10181e300fa561c22b820d119a148407f8687093a0f5ca278489089618f468e8223004e147414387770f910f5eb05950a841b003407f8687261200f4106817d09820f5ca9c90e087af00f41068513011a05f42608049094e117c3cf9402841b003407f86872612055c1eb94370a2600f4006868701fe0f5c298817f095e0e0408683210c0e172c56187910446009c10644af801a1a1c25745318306137c1ba8df087af003407f86872612003401e958709ca0454192807d0416081c2988f7b0bf60f5a298c00d007a139408a83250416080c343817f040e10e421f807d022e561c22b82452a66157cb058ea70fb258cc1ea848c89cb003407f868703060dd404f44df8d5e1a92262c381013d12be07f809e89473f8c03043cf9c4e3bd211bc2fb1e3508967748f4302d23d2a0b8c59f044a05c40b78dfc844b38740b68e9882f7503404f40d18d1e3af476182f91e39026640c8e5b0da90036006803d0132066c0bd931701a208d4286930882f702640cd800d007a4c5c0688377287e05ec27084e51f4505ee98b938103360ddca1f8fc90daa08d4257828d044a08dc11783f707fa15748078693092605440aa91c509461f62068c19b013e035c036409f89b216ea04cc00d0532027c0cc803d01320cd400680990532027c0cc819709f201a484d4099801a027c0ba932f0332026401e84c1079e0ed204fc03d001a026498b80d102fe0e34ab7930902ae012c08a95f509fa0d5c19e803d1586144c7d18955051a43c40bd81c90002027a0bdc46507ee167431940d182ae4c5c26284d90b760d5c006803d01324c5c26284d90b760ddc0c180d1051657d414c828d29ca027c000817a89b35794704816b1cfd0f3e9c084c1009e0f3c7d144c5801a4c5c06b8235247611040a944abab4e25a4704440f9c56057c75242e59d66204473f400d801a103c1ab838a801b00340cd803d081e0e2c172817505150b9620782e5001a05d40bb84ab07623dd47548f3b1e963b5473481f305ee4fd416182551e22155c57044ab82ae00340bb840f09560554999810c8957103c1c58501001a05d40cd8099007a0cf40cc809f0a26055400084c1009e4ccc1da83cf07aa388c9c68fd4881f05e400642e5a65e0032086c2e50b6500363ab8391013200f424e840f0a4205fc0c08773262e341c255863d098a1304111800d03261d3439e810c89af228c244410d821a))) (q (q (ReplayFast.packedGroup 6 0x3f24407d6410725202e1b4829703fd00de4ef8a21144a57c450d4023806e008a309c0370c25202601b92788a3f00dc28f4567806e159a19bc037066d12c601b84b08d8300dc3604803806e4aea16ac03705a91fce01b90c88fd300dc70147d9806e41b23e5c0372a3909c601b82708f9300dc87847c7806e485a133c03704cd1ee601b8eec8f6f00dc9db47b3806e5612047c037011d1eae01b88e28f4b00dc96747a1806e4fca3cfc03725351e2e01b8bac8ef300dca584777806e53a23bac03729b11dce01b92668ee300dca2a4765806e25c222dc03708b5098601b826085bf00dc16f42cf806e0b3a168c03705a103be01b80ee8eaf00dc9434437806e10da073c03701cd179601b85e48cef00dc33b46938bd60b1a2bac6af0ae900e66b28693062e00e23aac6d5237e4aa23a5d58709111d2618b831925611cb64fd86718ce227da382c6e51b1a469a179ca9915462a8452c82f3153d13de37084f7234d1c0e2f585f313b51be64d680f713b91b361ae8e968d331a5c35189bc87eb47d41fa45dfaad623fc543407b80f6177c8dc831b06a6489c95a407b820a041c015807b07651a4e1a38aaa8d1f0a0c8534687a52634c210ec21d18c515062a089de8cfb175c50d42f38cf655ac41087cd0db2182c2c482f31af9194e34c86528ce7261c0ab89ba8ce326c407b89c68cd7273c1ae89bc8bbb262c4c4898509ee19ec82a85dd104119965f88d6b1875194e305952c8c57023494245e18c56087c551867b2ad6206c2f08f99239918fe95c8a6e8c57150c54c85e190363e648228a888a8736342a1956a8bbf1b3436a45d78aa6175c4dc45dd92f255244c245d9801a2a822ebd0df2a9230e22e9c6b528de403496445a1905a1c3c5528557913a55aa2a5c1f51bad151eabf89c88a8b01e491f4543868613522a0c9dd267e154a288c55320a64bec60844f7aad619ec4fb44df8d2e27fa262ca7906ba299224ac6970d422ac21facd8d13b50eb640589a0874b183430c89e485db19a4441423f806e08fa0a1c14301fd0a2e3b9828a85a70c9c2d040f181e244d2085c12702150aae9168ac4827301f409c4097812e25a2151c0c10e5909f6148863e8493032c47042478a66343a0ebc62b03ad081e1a489fc83db0abc85441cf826a237a09cc06722c904be201851082274d044ae405781963aba01fc34923fd00de2ef867109fe00dc02b86710cd6044c29a803f00d251b49314057806e015c0974113806e357c01f85d7009e01340258543022504be01f85d7009e0134025866b0ce215042a1946d09ee0aac4a58945128e25242c28dd91b2d044e1558dc2806f04bc01b80570226081c09c81cf006e015c01f940d098a07b2103c12f070a04bc1c08139039e015c01f81eda63a081c66541399af204ba089c955022504be01b812f028204e20e7c03700ae00fc335867109de4cf41fc8d65099104e691f8036825f07b401b8057007e17642e9864b1b32343c6f08de31bb6149c3c54037a81a04e401b8387039e0e141244037806e17842e9940d048d02161a1946a806f04e402b940d03da00fc6dd80370cd6176433886730ba61994382864b074a02146f094771ade378c6a78dbf07e236743c580c9025e146428b827d1b5a011438e871f0e5e1d0c9d088111ab612546c1413980ae04e4a0682d309be0a8c0f281cf04910b4e09c822f05a650346d18d991ade36fc4628d4e85a70e0409c42a393de081e6f08d990a4e376a09cc1ed00ae1a4caf9813883db00fcb068205281a152a0f2c0df08063f8209cc03f0bb2174c32590aa80af07b414f8207027214cc02b847127d2467c29b940d09be150c6de8dd2827307b402b8471233e0eb429982d30a6e148411a822f05da04e40f242078a1614cc2ec85df1aca4c7c6078965247e118ca1a41ed807e17642f085d300ae12043258829040a503412241e5abe6079202bc03f2a4e00fc2a08543265a015a0f2cdbb006e36640f2854480af00fc2a08543269500fe10381ed007e007494080570ce615041518fbb0f1e358a01fc1ed0ca6052415180dd080601fc10385d30cd61784332803f15961b3a151c1ed070e081c2f085d30545081e335866507ea081c36743f587ea101c6bb81c903da052495543f59a4207b2103c38303db07b42ab82070ce60fd417482310bc2576c4b343f58aae081c4b381ed240658d2103c5570a8e150c98d820707ea1b2c0a580570cd6199406f803f213e150c82388548aaf07b41c9831b03da174c2f0963683db07b46bb41c989c607220f6c66b0cca155c0f6866b0cca155c3678afd07ea50dc29985e10ba63164122455787ea0e04a0686cb074b0e942a5c5e10ba609122a2c54b03290fd61fa9628875b0eb45da8da4898b4ce412443a59b760e9433586710a82199410182d71ced0fd61fa8ddd0cfa1a4c18d83211b3e0e0447643f58cfa015c4f742d385a636ea0f2cda303ca36b21d6c0470082355a176cd692699015e343865300ae0524881800d0ce60bb418d8fbb0cd619941d686cf1e16007494043ad85da194c33586730a82150c332868f0d9d0bb632980570d0e07249ce40578ca64e3c02b429b8e361e741d640578ca60bb402b84df281a100c34385d90ce63ebc93783f505de0bac118829b2ae90fd602b855685db015c32984030d0e19ac33295cb24f604f46d081ed9af2) (ReplayFast.packedGroup 6 0xc6c03d43bb843638921d2c12b01c249321d1c67b25dd0dc61c6872507250bce0ab8aa085bf0b4c4cd933713a50b4e36689ab06be263a155ce71252229f2135c3b71541094e3408cd2848b14cc002421d839a3c9a0dfc6890b2e1804aae41b9892e0fdc9f390e729bd064e2c08a8f03722aea0a1cac324d2575ca1a836d02463d02048c0910bc900de37c89c2800b143400280372b66001401b926906da2b0c9ca84d282470234a01403993c606fc1294037800a00e401b911f0a161404a0e8123202e2a941ac90990b51048e8b59435219e35641798aa480730014552850b23860d9c1ac91bb223e14042d44037800a11b4239802da72a442c8b5911f06ce4dc43eb83e124250016002802d13f1001628580370a421dbc091800d07b2050c016815721321dbc1358ced001a0f64a1a940d247e00e41b48791000a57fc34385892b82101426b4143801a084c35790d310860b7c36886c70a8d048e01b800d0a421dbc016846d08e211cc2ba83d902ae09ac1fa803999da0c5401c85c70d0e17b42c4821d058e0b4c078caa90fed00e660d8fdf18bd00de552802d805a11ec01c9099101600dc016803901e2048c23884830902055c0a1806f0c3214040c9867b0d320a7c122867b08f61404a0682ab0dc244642e189ad1056270a155c307053e11c4410881b0f9a3e6435e87f10b020d641eb954d04064022122c39307220cf41ac920a8327055c23d89dd139e19ac2f9829f2132269c435899706d207fa0a1c0b71f824f5c421412393f603c601680392132003203dc29f2c4d00e6016803708e21204a0684fd040e1f5c3b88373053e0e441c7914501e213042e091c507bd00de0168501006e00e4290876f08f611c40ab89fb00de27dc33d8dc7208a20b4387911913a900e64bf8aa7006e00b42388481090600e40a1940d1a3a081c03d4039954e00dc016847b08e2120c091803900f72a6428d856c807313f440780390c86191c03d4123a81a2a8c8978d1d0c92191432080e5101e1f2a01cc80f068e190c3238339071900de01b802d0902120c28080b70daa166401c407b89fa0cdc34540378a421dbc016847b08e2120424180b71f820aac9eb86d527d60f8c32486450c82168c1dd82710f4a00dc2f1820706e6564c47282448073168c2c0847105563b741ac833d13f627844f6935b106220b4844870f25e2393c505403790120e8c09080930ace0532016c50b02461404016807b0072227438184f710363e6441088230fba00dc4fd83a50d321fc41b88699074a1fc41ac870302ae26ec0c9863b0d6a0a0c970839107ee1d2a1b8c359132254241d2832728d605640ad82c70bba16042e940378e0613dc40d8f991042124c96f8037081e055c1b8440f806e26ec2a085110cd657c42eb437189264b7c2ee85a080731c0c27b881b1f32208c3ee8821042600e44fd83a50d321fc49ba91c503260c9c0ab85dd28d5064e34c83a50fe226ec037866b06e219ec2eb40398e0613dc40d8f9910461f74249841b25be00dc3a48039137618342ab407b805a14044bf89fb02ae27d403d881b1f3201b64e390df136100b60918501092a124c0c9806d09b24c5ca06800d286a433c2ec840f0982170426195c107ee4eac35a848907be2aec03a802d2762520a26cd435281a48fc1a9809e80db12540c981230a0211b4239940d0a861a2c98b84d9001a01b42d0c5a119c501b624992df096a1c1441187dd113a00342f5860d0d8a53ac163828306b20e441a487d7076645142e08e7500d9168653180f728d5150e24992df083600e43a485430b1f199467145438bd618342a1882310361f747cc85578c761a3c2884547859a027a26fc0eb219e450c86042cd8d5e084c36882cd0f3d125667381230a02064c553800d07b231d467595f119c1064e09194c5237a00340c99435219d064e0c9812287eb0da423687492a2604547d2403988e611b43a482af00720d1c40782e909820eb622e87b2832746f400690d507ee5314249847325be02dc86090ce8247142c0c981230e0614041fa84f71046208440d87dd1f3219cc30682c70c760a0c4bf815709be40dc1ac839109be40dc1d685410cd6106c3a4867b2be219f42c588070c524d844f843f58e0627d44bf815700f6208c40d87dd1f320b1c2c086d521ba0eb630690a50df640dc2a3835d135e146c4d9407b875a0fd48bd833d13e23bdc03d9186832727ec091c8330a421dbc280812303262a8430684950bc2168437d82879512146c54c41938a420a1c5509435020e140420786d50a02103c3069435023e503441b809f1a3a1364ae0838106ea1b140fa863d0f222a2428d8a5b06c2064a207c5eb0b02101416391050ff213644334287a86a0c6c36a84050a99048e290876f10660a1c24a8501281a0484091889d262e17642ab8d1d09b22254306882129d61b143e6835905060e441838aa30d7e12a454c4123824211cc29087490246347444a8a990952103c77c4123a47e039455081230c5617ac3068aa3000e19ec2ef88230f5e1f74163863b14fe16040fa858f2966399c8994287906614042368473016e1b542c085210ede048455088290eaa17ac16382870ff2219e387936c906f034c89348338a421dbc553482988da11cc05b87550daa0bb48df8829029a474c95848298fae48fc7fe88368eab1b543aa9317029a)) (q (ReplayFast.packedGroup 6 0x204475d8071096e0e3c79b81c90666078c1058fbd1e7d0cce73d816684b7059c0a582bb01fe3a2c096810b28963aec0b483751e620b14782820304b60cae06180151ca905a60b3814b057603fc7458f3302d24d1c17d8f17065602fc2018e5e86573a2c096810b04b7096c0c542c38a7602f2116d2e90a7607520b4ce8b02164fe20b3cf3b21ee08b479e8f2f0266042c0c08e5509421d34061817f1d76059c15d836902d20be478b92451e0a0b0c98b8e8a845b0614407818502163cbc87b816707260cf41ac813312f60aa4195908f104e20d4968898b21fa4a7c83b89830be6261ca8b897d014226147089053045a147c4c641698e7a3cf413f81110896113c24e84a91e6e527c79c4167a1ee042c0c2880f0726059c8a5836913260d4c4cf89a91fbe26720b3c35312ed042e79d8185082205a40b38f311c224dec07287f5030a10440858d651d75042e0c284111e7605a4798937b001a0b8c78282bb02ce384408583331e7a1494391803a82173cbc0858f328a87049c0968ebb236e3a2a270d40d1e75136606c843d0f49008e9998f9b05ca17ec01144a18a4a53ca24bce311c12149c71544818c2216243f0952e883b56c483e419f833e067403f43db89c61abc1ed90d30cce355436a8481090602da1edc4e307b61074a6284a101d6125a250c4e308e216b42d785990a761df436b4497a312001220ec3db0b5e1664238884320110f6e27188fc84d726fc5138a0113d2392c50c425b8e9e1cd4927421d85f6372c9bb41dd880e558403f402d86fe0dec24b829d053200b480081dd09421b542a0873a83bb0db414f8aa106fe125c1db8541005a0dec1db86d520021cea016c29f005a13641b6836b06b2077410e910b04d50876519828315120dc430e8211039a096c3b48fa91001077626c836d06d628cc108802d092e0dfc141835922d63fac54f86a70c2e073410e825b0b021dac81985410ad60ef40ee94b711b90dc68b58a9e843b185c0e6903483bb525c10e8a9e8373394417c8e40805b125c1bd836d06fe00b4883900114c6150c2ab870d076d00b68b5849706f60ddc1b6836706fe06e401681dd0d662974249837f0a8213841ed87d71a8d077652e8541076e159a0dcc37b06ee0db41bf81b9005b18b420d837108c6037c1fb802c837314848b5836d03ba107435992c7262a06e220ec5210e760dec532912f14b6145452b41dd83ba084c29084ef06da45ac2a38283258e53dc83484930f16298c20e85010ba218242b78fbf14ca386481f41dd86d60db48b5854709b20dfc0ee8569258e53dc531850114ca15b652b81c514c115a629084ee83bb45ac1418d7503ba159e14f8a6283bb140458486c5068207722abc73b0da9151e14f836d0a8e50dc533454786da151cadb8a668a8f02f41b68a6306d60ddc26c85470bd2155c1b68a668a8f151c53385579fc6297a2a3ca6714ca298c515858b0a7a1b7414182110c2218e43fd87f70f9a223452d910b14ae1fbc8208a5489b30db41b384d914a5150e2a0851189c60eda26cc29f09b2125c1bd836d06ce0dfc14e82990a221f9c2a0451185320a743558543094214422a1c6ab14ee0edc288c6d51fe21cea26cc29f09b20db41b583670a211506002853a8a2329e42888a7687bf07ec1ef4511850628b42f5851111ee54ba26cc36709b214468b58c3889b30db41b58367145a0db41b38a7906ee0db41b3835914f63f8c5399559053e290453b8309054e510a24bc36d06ce21bc1bd837706da0dac1bf84d910da53e42888497068620e224bc92b112e08440e68617092e1dac819888511023f8ca2c887c8a2350dc442834313260d0c1a086ab0422144435381cd0c2e125c3b590330ad21604367821310d11446a7c885489b30db41b582830a221364432451186da21b226cd4f9121a21fa26bc5b31021125e1c6839306b243ba239c04b11dd02f605e942e864f0d2ca8d40bd864e02f45c3847319922fac24b8ccf209650dc66690df105a1c3c26b9383198a50ac87e44d7892e333c2398cc917d60c9c8259437199a0d74351828113dd125e54d8473199202f45c384971586134e1db91ba892f125c05e8b8706da1c1c6668beb08e6332466581d529a2347c5888cc7285656e224bc1d5017a2e1c24ac2130f8d11ce2398ccf15362b0c0ea44738dee0c9c8258473092a02f45c3821312421abc36786d10b5e128403d81991535125605e831b170d11ce0ea8a9a817b0aec05e8a9a88db1abc3cf40bd801a27ba028ca8100a214843b789d680a331dc4eb847319020144540800d02ae308c1a1846d19060db405e95b32ba242543728c7d18fe31ec41185eb0c16162497140bd88e6320433d868118fe31e405e91ba88db31dc540815708d911ce4eb9559001a2a02236c46d184502f64889093076e31f2048d179012202f2236cbd50cae1a8c1ae82ad286e32044eb834300a2103ea148fff0cb5018630f83571fc601821fac3f51a3e25fa1fac9f313620fd44c98fe50cc63f2a1fac40f055a0fd4a1b835b08da338c1ab8fcb2ab23f8c33c89a7143a283c21291af0fb61f8c15f90fa88db0d6c0e686170d4e0ab423694b90b121f8c3f591af1f521c543c1830920620db4aac897688db0fd44fa440fa326271a030d1e10bee0d5c968829f0176184c03043f5ab6625fa1f0c29f07150f7e922917287af) (q (ReplayFast.packedGroup 6 0x3c0be8e54801f011400780411d7605fc1c740419e7a003c0228ee300f201c49c78e8b0186002400980e101d2052c02084f90d921b2c3618f3f29863cdc9a98f3507e258840f881eb1e0a3c5c0d393b109f60b3a020c3e707f2248c79b400f81da12740228ee300f24e3c745804101863cf400794e31d75003e03c80ed039212740228ee3271e3a2c02080c3002604fc25b94e11e6e3cd422783e9001e1d4ca2e40ed9e7a004c0ea8079008a3b8c038938f1d160104a068e1101da112c22785150a323cdc501916b047903b6041812d051103a67988041008a3b8c06191d11e5d02ee134881080f33cf40228ee300823ce409a852729e61d3c859807101865034116404180823aec0228ee30216359405c4041808a3b8c08580411e5e50340ca4041808a3b8c093800d0576042c061804100f202ec9c78f39281a38440b28f3105c63c149dc95e924b24d541f58f3526a63cda05dc0451dc6042c05cd40d01d901e61838109001a0114771810b00120be4add8f1700f23a2c07685bb02c209d479884fd047d01e679e80451dc6004c9c78f3900bb149c05e40459e7a05e479981771caa011479c814902da3aec00480dd08064d9c03f8f1704ee0964692404582da3aec0bb8e55008a016402e80790282051c7458f2f0a62248c0fb93b91e6e3cfc0d39300808b05b475d84a9008a3cbc0a38079923e05e479981771caa05b475d84a90996002474580e101ba03f403f936708e63c5c13b8259113101160bc8f3302da3aec09582f702221d143c683110576003499795768013078c022830700123ce409b854500f23ccc05d816d1d763cf425480b906260b4205dc0792a46011203cc5451d1601140048f39026e05e40bf81811dc63aec79e80711caa12a429380c3269e1cf4a06874d01da0632004c079001248fc745400980f2004c004817902da3aec02281e300fa0384a7e80fe80133b8c0048ebb008a0c1c0b3938f1d1604cc03c807d0026503470880ed01f203a2004c0bb01d6002207fcebb02520c1c79995bb2746488a05dc13101763cdc03c8075002648ec70881391dc603fc1f583e907da3ce479a8f3f29c216aca6941399c223cf406380311d7601140f184ad0272060472a844f27421cbc3a0895b269e3ce49c78e8a8273011475d8129060e078c79995bb0afe526c3a2800d0f1a4eea098c16d008a0c1c0bf90f71dc502ee0228307017605b4b0240bb817604e40228ebb02523cdc18381771caa05e4add8f3d095a113c08887430e621e6c9d08d531c2205a479a40bb81763b8c2208e111e6e10e479a83e901ff01140b68ebb02520c1c0f1817702f23954add8f3d018222bc227827e8177110470880311e6e011c0f18079018e10e479a83e9247e3a2c076948e808b3cbc1058131066603fc77182031e0a00d403a807d00f2397c78b804503c6004c1d28f35297a0ee46e8926f05ca108c22186352b7a3cec05d8625266a3954061839727ce0f941ca849d0756436c3ce8f390e3612dc0938eba872f3cfc79b8d87072e164c3f683aa87733cbc1058131074a080c03e8075002603fc77183b9091e110c2ae8f9b02163ceca5e8f3d0a4a28121dcc62323690e96009841720ea188c26c43339e7e004c1f883ed1e6a3cdc20b907507360ee2098cf2f01fe06540988f3c832b384477180ed02ca4dec79841319e5e03fc7718e11018e080c782803500ea01f403c8e5f1e2e01141058f3f03c604c479c819507e20fb479a8f370736004c105820300f201f427c86c9279106560f18f2f00ea01f403c8e5f1e2e01141018f05006a03fc7718e11018e41e47718127025a3aec6b28e8a826304d41f98527032903fe0b68ebb04063c1403a807d00f2397c78b83831fde0c5c79882fb001a267416280ff1d1503f674583e708060ff41fb8f391e6a3cdc0988397089e12941e387a70e6a03ec07e832b85760032168c2051e7d096e25c84b305a1004e12d801302710c768098eba858710149734013802605b475d425b84b614cc79c425b80263aec02584cb000a05b607581752311004e290810900263b8c09c85331e7a3ce4254816d000a012400d8473266621ec708803b02ca1c5c798416d802604e42998f391e7a12a4002847310a1004e29085390a6e3cf479c8f3b025612a40b68f3507de1ef400987c10846109ca928e1082db3cf429c8f39095214dc79d891f1d1605a4708816d074905a621e9524827301c477140f9a80a1d32038cf3b00e2149479e40ef81c24052038c16704b6042c0b4807112ee0b0c79e407182ce096c085816702d203bc2088f3d058603e475d80eb00e2512c0be923d1e664bac4ce83332b0e26a409c86cc81f305a4085904f01f10b0e09680ef0806059c0a5816902160b0ca258ebb142203e425687351e6e1d3c027818d017e0cac18e91a08587084c24e82c28823268c0ea8213093a522c74582c394223aec03884b309723ccc9ba867681df059c0858f3901de3aec79e84a9074a096ea458e8a845b173c70840ef9e763ce4294816902ce042c0c28071045a3ccc24e825b04264dd40778f3707d60b0c29d898085873cec79c8529021605f472a80c3039d096e29d89a282d33cec0c281691e7214a4161416984b6031c0618e111caa1d5c0c0817d02d23aea12dc25b093a059c15d80ff1d1604b4019810b030a062c3a687530e7a) (ReplayFast.packedGroup 6 0x50dc0768885001a0d4c18d83d702f20e2a08ec067110a56cc08e897280cf478400d806725a20d5c14f9333094504ae306919c824f049c769411d91ce241c07b896e821b013c025810b9f1e4f0c7c340fd89161bea07ac53b00c603f407a86ed255e04ba084c04d00963b2c07fcf1f05f23d0a07ac06500d203d207ec06300d23644ae193ed255e122207cc04f00963e1207ad5e309e903be439944f10e103b6076885d01de0fd4a1b8dc481df055c41c40ed907203b40ab884881db03bc076885f0092211492a8fdf108220f41a9878081df03b442f836506d221244c98fdf108903b6076836d107103b6076901710ad03b602680ed0ece20f2076c0ed10b653e442a858900ce18d403485b9009a21140e68f2c81db18d4031806901da03bc42492d90c5a1232077d4f910aa3f9c4c98845039a03b40328063009a0d6c4438f2110820db401691bb0342074423e40ed81da212428886ab00ca018c03380691fce46e44228993110e20fa076cd3d107103ae360891281d3124c357876281cf1624329947b0b79038e25d8bc8819f48dc37240bf8426401433b40b98c0e085c2f240b58092013cad08632813b0d0c91b92a4811b084c10d83bb01ce52aa040c60b0b121f8422640798c1e22f2039c5f30c321b6428185192236208c40d87af0f6a3e647e688bd20c21bec6a682570caa1fba038c9a7001a293202ac3f724dd014e0e482cc80830cdc3e5401f868e0abca6d401983aa260200ac2b305d5004e071825b0239001e00980151cba001c72481610b9638ea003c0071cb20134728804b1c820e1c1be80091cc209dc0138d24802b004c0038e59070600547244013800e39640098e5d07060064724401380ca019c03180130036029c30380071cb2013c732804d1ca2012c720801d003e0cf40208103108238ec16282bd1c9a1e3c377885d0682212422b884522c60bec42a8e610aca46bc1b189928083001c72c804d1ca2012c72082bb108a0bec730837b06fa002472480cb0b9603bc71d40158026001c72c801d26fa38ec031801b014e058c2208e688027004c7248ded000e39640268e5100963904032801d002a040c71d815f1082006472e82c51c9a1e3c7f1885d0682212496e884506f60bec7304019800e39640268e51009639041ba83811cc2092400440159bda004c04b8e49000e39640258e410576005416c8e3b01c2057c80a4015800e396418d82bb009639040098e49024e37b404b804d1ca239740b2884510b60bec17e8e6106f600240f38241036a071c16e88531c7624fc92190c6802737b40038e59003a004c71d913905ba0b641c382408027001c72c804d07060e1c1be8e5d001209dc0b580271079001e00385cb1c76012c7208015009a06e485d81291ca207a49ae400780ca007415d80131c9a001c11d8e5d0582014a003c2bb003e004c7268015009a012c0dc8e5103d23904094804f1cca001c6f68031003238ec85d82c10e8639741178009019245a47de83e91cda4ffc73140138576004a00cc2bb2ad100560258e41009e39942568e6a8027019400e8054801f12742774009801e3b8c0098009002a3a2c9fe8d38802b003c77180130012005479c816d1d76006479880411c2205ac4c0824100e20b0479795631fde0df405f80cf1caa020c10e8f17034e197a038c0f512ee284477b84cf1311010600c8f310012003c7718013232e00540b68ebb01aa0434797838b00820be478b842b00e2076436a836306d654240b784e080e300240078ee300260434797816d1d760064798804105f23c5c1c580d500e21964136939080e300240078ee300260434797816d1d76005400c8f3100820be478b838b0aaa491480c857106c60dac13686d12a1205bc79d84372a4901060708da9041a1cfa00cc00f1dc605b475d80e107060de47978f332b76488c3a2878d11823c1411d800f1dc60e0c1bc816d2b763aec0708f2f1e66488c3a2878d11823c14708804100323952020c00f1dc605b475d80e11e5e3ccc91187430e62020c060821d16663c5c1269244803300240078ee300260e0c0b683792b76418c00a8f391d76023c22f8f3d098212a452d4015801e3b8c00480131099003e0078f3900120c74020800f1e724e3c74584030032384406380150012004c084945d0e9a1d3c07c873d216601cc0a593472796027479795bb1caa020417c80b504e63c5a020c00f1e724e3c74580191c22031c00a80090a86010472a808d11563cf479b80711d760384256964480e3002400790131e71010600c8e11002a003c79c80090a86020c0208ebb01d64a0c79e8f37089e0a22020c0191c22108c0078f39271e3a2c06380150012150c00980e100821274b2240418106100c2788e4708960a2200cd40d00e100560078f3902164e3c05c400f8026017479e400980260114771800f1caa010475d8043024e002479c80151c2200c4063808d00e23cf429384a9003243842d38561087e10cc21c86251e6a17941f7826f039e136c0ca87c30a621c7a00cc0091e72010475d8f3d095201147718527002a384406380131e6e13041f5814f039d00560078e5527320114771844100e100260228ee300823aec0078e55001200540a2814b1d163cbc07080791e6656ec00c87450e7e1cf43c687350e9a23040ed96031e0a3cc411d8e1080f3003c0c08e548083))))) (q (q (q (ReplayFast.packedGroup 6 0x183c4f782cd0aee140421488311b6627ea166c9ef13c227c43ea89fb1f6e1fda162c4852bd609ba15ed5d112fd0a4e0cd897e84eb066c11f853a84e70d944bf408da56a0232138c503015e17b430687cf0fee14ac296863b0c6e0fcc09a80cb03ea47e2137c537000900762c5801d258109b613692c1190909b62f482c684d319ec26785152201096e07a8c3884b30a144c9425782b60192027c0a3009d09267c580bc848b2ea4038414381a609c200fca7f03b6007c63a86350286007c63a95d7277e076a0a1c19b0285007e00f8aff048a31c4124821f074d0916a1b8c73048a095c12491c704b629fa122ca7f048a50dc639801f15fe076c10f8c2104b255ac40d8f9921be2f4a12cc01f15fe50dc6398681270631aa0dfc6890d5a455c8a990d3290a458c19093ab26fd007e124825904de31c40ed826d18e617ac0df8581049a007c61082690c99007e10986ad06361b4c157801f0eca4914453857d09620e82137c1db037e16042c58c6b09760922136c249037e076ca1b8c710b163f1c63541bf97a606fc610835f049a076c35180f718e250dc639828113a906fe136825903b618d41a382af17a61a8c82d882f0e4231aca24854f18e250dc00f8c73036a1ab482d88310fbe51a40df8c6a84db076c5b48bd312ae416c638882d286e1c3c6398d8513a90966636825904de31cc1368b6904e60d144ea427384de31cc1368b690d0631b40ed85eb0d3e18348af836117a509b663681db0b0631ac1368721184109b60ed826f18e617ac636889116d209cc2c0858304d909ce12c8c6c84df31b40ed943718e2162412cd1b317a5076e63781db23c209220edc26f04ea31d41398aff03b609646368a7f17a607341b08f211fd246643b6426f84ea31d41378c7114fe0d941d3427598de18847cf8a7e84e709cc88f8c7484e72f4c1378c7101ee308410f824884df29fc63781db07b6096e290876f13a9076e53f825b18de076c6108c7304922754289834327a60d4c7b2425b98e231bc53f95b304b631d2136c4bb18d5096612c8c6e84d30d0c4ea42598dfa31c412c8c7514fe096e0ab83a684b31ac486b8a7e84af4f4c4ea424993aa003453f4245801a275211fc19b15860edc002423d8c461c4211dc1eb2c1508be9359214845b055c4bf421d843a27ec111cac312fd0876271897f02ae19c210dc13f02c5085e30d8700817f02fc88f8a32817f0d5c8c98a6f2ab2291c1548aa31fc62a742c58fcb0cc61c241ac8a59061246bc1b84007800e02fa046c0070119077600381dc841b001c2a0419f800e067a105c0070c5d07c60038748800b001c00241ed800e09120f2c00703c907ae003936483cf001c11141df800e388a0edc00706590766003854c83a3001c0ef41cf800e16920d3c0070e550656003847e82f7001ca55416f800e4ac20b4c0072459059e0038f0a8127001c0494163800e36aa0b0c0071251057e00390b88273001c8584131800e07b208ec007083d0436003900a8213001c7eb40f9800e426207ac00707b103be003907e81db001c7ea40b7800e415a05ac0070ab501fe003847680d3001c8044065800e3fda031c0071f91013e0038fb4809b001c149404b800e0ce2024c0071f45011600387e6805f001c017403b800e01fa010c007016d00762a787fa800f001c00e803b004254e431940218076007401080f50a6611ca01dc875003a011400380ed001a00ec95f863280770034290834f0075007600e8874804f4b941ce401d804e0074003806300d21234024811d009501260278049242500761a4800700c601a42468045009a03b400e8066809b03b40328063009e01240d0800d281e45c200ec04500ca00748bb8102808b001c0318069008a1234319804d10e9019e0bd8152809b001c05a80ed001a055c08e92bf0097001c49780bd128603b448e893b11e6141c20940278a42001c076806300d2055c01340458a42001c076806300d221d41b28027807611cca2784930a663eb4244402181da013c02585210a7213043b7887480370df49f540078036001c23d806701da1424487401b800e0084076852107b61dbc00d85390a6e03e443d4021804204e4013800708e221cc00d887b27260432013c0070036013c025853909810086003819b0035001e076806500c6006c0d0800d06a60194031801b034204c402680490042001c1c3837d04ee011401388ad114a222c07b8157111d001e033806501da018c00d81a1009a012402583e106b20dfc1b28007008a23cc1a1810924123b2ca7d8f1e804303b4032806300360684006831b02f20f8200dc06701da008400d85070a1202f423d890e8043013c024812e803703b4031804f0096057c0b080210036513c26085cb25161e5a00dc1610a42057c076801d00361dbc103815c80430584290813901da00843b788728043058402790d5126a04e40b0804f0926012c26489150c321ad434a84c109960084034944f0766578c033816302ae21fc077886d0be6207c1d1950d10f9058e33d80ed003a006c0ae88f3287e0d0c07b83590ebe23520b0c15f027203b42e5811d1a3a1a9405e415f82be11ec99d415fa6765034a1280bd2b9635d209cc131128504de1a9800c8263007400d92ff2b66057208ec065009e012c03488f909f21302033c067023a055c442412fa81e1f6208ec29f023a) (ReplayFast.packedGroup 6 0x4e5426087a106262ad4557860327ea33bc559402380663974023852100323d840098ecb006a3a640708125004601747ae8f670d0a149c291806b1dde3d9439f87430e8e037425387350f8a4fec26b8e1d00ae137415d8a51061e0034ab18f4280bb00cc72e80191ec2004c76580351d320fac4918f66804700cc72e80191ec2004c76580351d32112c02e80231af63d72011c44b00663974023852100323d840098ecb006a3a6407083f71ece1a14291806b1eca1d0c39893a10046387202ec04700323d8401a8e99002603fc7654033808e148400c8f6101f600cc1f383eb059e023a019c0191ec2011c7b380d30a4e3bbc00986851d9600d474c80e1024a00cc02191ad0896117c7ae810f1aa63d5c066805c821f006400986851ec23b2c01a8e9901c21eb43a3806a81f700647b080130d0a3b2c01a8e9901c20494035873f0e6a507c19580fa819b0ff4066405780263b2c01a8e9901c2049402b80fa81ff133402b93fa819b078c13381470075011e00c80130d0a011c00c8f6100263b2c01a8e9901c21ef402bc0191ec2004c76580351d32038409283ef07e60fac1388f571ed23d7403381eb1e86015c087873f0e6a033487a91c0819b4de4a33843902e1015e0098ecb05f206b478f4047808e006400986848033006402b8eef019a14840098ecb006a3a64070853326b23d9202bc5390033100c01a801900ce052406e803b034205e40068de7062e0e2a00cc019093a011e0098ecb006a4fec74c4019806a006420180670292498c06e9103007600840bc800d1bce0e2a00cc23f0032503470e8f6701fe3d749a98f57281a387477780c7080600d474c80131d9607e4277813d0d6e3d0c08d8f69008e24c402b92070836117400487b321e9046e7a180351d32004c765804307e207dc13c40ff9dde004c76580351d3203842568ddf264500667b38f65047e3bbc2928018806b247c01a40958a6e440a02ec7190e7a01aa01aceef1ece00d429085271ec2100c3d54035a71e00d2023c0131d964ebc7fd80fe806b083405e401382da004c023803500ba046c04a8019006a05b41064095841a053a02ec16d00ce00d40b6820d008e004c00c404782da3bbc7b385271ec2100c009852105c500d692580139ece05b477780131ec2149c0c64013896e3d7425984b9027e025424e816d1dde3d9c01a812d031a14947b2840309f2404c02f801307d209947ab40138d6e011c09f816d1dde004c7b486cb00c63d0c00481f329920cac27940138806011c09f816d1dde01747a1801303ca3a64033800903ea523a02ec581060e017436782130019017e063829b1c3901760fb804700ba05b4777805f29921eb479883cb01be52042b28f1e831b025405e4035806600d41488e98812b05b4106816d1dde0334290816d027e063424e812d0129063691f8066825b04fc0b68eef026604b47a180131d31033606580c701860b447988e1d1cba119c066409580ba05b47778f67012a063202ec05d059a0b6202ec16d041a017216cc2d908963d9c25b8f5d089e20dc72e42d99aca05b4033897f00ba05b42258f6702fa39742278f5d07ee0f74106853328c9017602e82d903aa01740b68eef1ece149c7b0840305c704fc27842d99aca05b416ac06712fd01760b68eef1ece0b5402e8f6085ab0b542258f67096e3d742278e5d0806023a16ac16d1dde3d9c05e85271ec20b36166817d1cb90b4606580c701863cc470e8e5d27324cd421a844304c10b3e22f8f5c859b3d9c225844f29523d72133cf4303de099c78642919e1a0b547ed42658872534c7f18512834b3a64290853702e21efa066c0cd0462089c11c8f0d08b64cd4200824d052209947b490e91a763c7c7ab8f5d034a505c3ac927e8537032c0618f311cba4e643038435044e116c130933484f33bbc7a1813300661c743a8813f2c8e3b2a133cf4303d207cc0fb8f1f1e623da4133802b24a509d615982e884e30fac1f78f5d07363d5a127c3172a320ba211fc4030a724d220d6c39b276a10ec9808573035a11642f241f9880649220ebc5351b4d06fe6048343178d02be30c851908a901b656183b704e9006e166801b015e289c036822d03f102be4f085ed037e075c0578831105a1f7438787d50d2616044f884bb13424a7c11689c6815f02bc05e84230aa641144bf815713da0d6410e819b000a0b4c811810d2042085414685d50bb6198413c41d780da27da057c5190a0602ba0dfc01b13f501b600d806d13f503f60cd821d041901b636d897f059a2784205860f084627e403688310f6a1f740eb89ed0a3603f4abd823f017a27cc4c98fdd0cba06fc4f841d78bda183c41887dd0c760a0c3498581105a1c3c3da884f10961b6c205842304e2146405e90d5077a4eac2299447015227c48bd865d2bce140412789f3021a075c4c9406d82ae01b2138c49d0816183c4188f990f6a09c422880bd077a43520dfd1530b2e0c6c0df423f93c2102c30788310f6a1f742288693077a16043488dbc81fb17b428d86a10256411441887dd0d2607d4205860f0f6a11540628451077e011c3d7842d105a1c3c28180fd1a8224b4268829a80370b3400d84230a2608fc4bf401b85a20b3c4fb85112246470c2ed853b003613fa168c423277d0b3e2f6911f22d6264c4f9848113610b361fa943713ee4b4c1ab89e10816)) (q (ReplayFast.packedGroup 6 0x3a612092dd043206ac19d87ff06fa0d9404f897e81cf37d41b39065230103160ac815b0a26519427f802f0cce19b40de877902e208b2057c0dd1b8102b61e68cec815300b480b404189fa0102029c0a900a6039a054d43701fa27bc56180fb1342055c054835906d2264c056868301fe253c4e989ab22fa2732056ca2713a23f7c4df40a9a86e03f44f78ac301f6055c0568a1f144e27444df860d21be03147ef882b10620cf44c985cd0f6a1e04ad280a9015e27a2056d43701fa27bc56180fb02a226840ab868301fe053c4e99277211a270451080cf0dca17ac4c9882322521f74ad289eb003644ac99f85812a8e286c2c18a1301d24e2c05640ff8a02140ca12801e81f7124c07f80fa829f00344d089b124aa04f60ab89c682772adc5634139806e277a098c0132acd04b61ab802282370a7c0b485010a76120c08d412586420c8c034411b89da04e4ac6811b09d613fc01093bc823714d40f64107800a125c05e410386ba0ab4351840e81ff072435784c302ea08340bf8115053e0e441908053001a0724a1b89ef1aea065428940fba86e008c3578493067a039c00680fd01fe03ec2ea86072af903fe25f84c3022a05d40bf838f07ee012207dc4e709d2012407d838f008e0c840ef40fb89d2139c02480e702a2055c0bc839303621b2423640e78d5e05448dc90d926be139c274956103be0762071c31b053e0d4c1c98e53008d038602b84fe81b70a7c1a3847c81a319a49ea40cd8dba26d2062c35d24190306aac84a281330d5caab408f869a04c200cc0df0031018eaeb8a5880bf1884ae4405b82fa449202bc53304dd011e1c58013071900f619a8098806b04cc5d2401583723962009c37f006a42541c28013002a00f41c38283008e575c975908503aa017c006821301f60a7caac805b00ae305c6098c0117ce0f1407340578686141c61c8bc1038a2f2a023c035070a0dfc84280db007a34e401a8385070e0dfc02382eb0cde1c22023c035070a004c00a8057008d00d601a805f802a26c2023ca67147e0d045294035806a0e140098015007a036c1c3837f1a72018c047828d00be011ca6680c0811f018c01a80db007a34e41c28013002a0e1c1bf8aab051a03040478c1f068a2d42060cf451d3a0b0451f408f811e4a9a031c37f06a20e1401a80db007a34e4009837f051a029488b9525008d00d6066800d00c6556401a406386fe45da01ac0cd001a065c1c28013002a00f41c3837f037e0a3414c829f00c60d0c01a8bd080c742b40318163018a030402d40358026084c14183430a0e2bc45e5861b006a016c07f82e9239e06d45e490cd0d02160487292710d9d00d681f80350b02038a066c197002a0e1c1bf89c102ae0a3414c82d300c6058c06280c1137901ae4d5899d068226fa02ecaf106860c52014d3271eed0056066801502820e1c1bf8fdb020601ac014805c819b034406d803d002a05040d08385070e0dfc1d881011aca0334014827500d6144c9a195471fd9034600a9559265d03367ba859d1e95031603181630da901ae2cf849e802b0e1c1bf806b002a05b42cf401580d60e1400a837f04be0314070833b01a20a344c986cd019903860d7805c818b0e141c3800d051a0f7a035c385002600540cb80c501b60e1c1bf8f45058201ac0fd81751d9a3ddc0708a11001a533402340e1895212b47b8909f1ed903461bf9095051a3fa2035c38706fe05b424f4015870a0e1c1bf80e1002a4c440b6849f00bb0a349a14015851a0384062803d070a036c1c3837f002a3f8ca1b81a11b4e04ec7e58213053e529c060806b00e25354068405786fe0e14aad401581c20e1c1bf8f45070a008c07080c5070a0e1c1bf8057002a0b045204057818a015c070837f055a041c02e81cb248a4d0c787802903464624766811b0e721d74944405d82da017208dc2c1050608ac81383430f2a0a7ca3f8bb6820f03841c2838706fe005202bc0e1070a0e1c1bf81070236015c12c801587be005402e411b870a008c06282c11f96084c568410781c20e1c1bf8f4481c305b41bf8387070a03841468107023503ee35580fb2275046e11b8ec0821f29e4a1b8a7a820f4d0c7f49311212a111c15540ff85da19a433780fb82c21b3a070c28d018a0384160805681c30bd417b838506fe0384988934302da3ae2070c385070e0dfc07d835b147a42545148fe901c103ee1c2838706fe29041ef80e1802a53ba066c35b13a503160b6837f018a3a72035cfe3286e0bc403540c59ce60e1c394408f868a299a01ec299033a14dc03f803d020e066c1c2808e80bb017476640c19e8a3dc435c8f78811f25fca92817080d701c42188e92808f38840b58e9c807b0a340ce819b070a036c1c3837f002a48fc02386f1053e2aac175866f0e120f7c052897f154e2a94272803d05023b3479094f514a500568db80152311017e1558a3b088e0d0c529405d85f23c8202dcc1b06862f3202cc01b006d015e1c28022808f3bdc9f19561008900d62c5917b10461f7434940338d5e072436840238046004c02f8eee8033190c3d284350fd1004e01180331cba031479880c11c3a00640098ecb006a3a643428231070e43d426b40338f6e05dc0118e1d01923cc402d80191ec200d40098ecb1d32038434281a5070e3d0c02c812520c6200c047890906fe169ca0084611eaa) (q (ReplayFast.packedGroup 6 0x443400f8075017a029c01f801d0fee3e64b008552803b0d5401f80a704260abc8c7802501021464282840d0bda1a5c00e943725821c840c940818a0a103434b907310621f749608589153e471454c4075807e029ca1b91e1004a4afc05e86f70b1e007c282807501ee0204a9595df1062132c26787dd17d24b042c48a5901ea2fba040c0f70d2e145c28c8a5917d23fd40c88bef0b124b043fd87f720663e643299037077a576494a4075817a17b434b8bc300ea145c28c8a6f18663fd40c88c39090202045784075817a1414a9595df1062132c96687dd2582162412d8a6e80c34a543284037800213ba012d117006e029c01f8357053e00941c98075040e056c9d6403780c2276c3028357006e018405386f7007e50dc09c89ad0432444c36691f113b100de03080a7286e445c01b911706c6026203ac0a700c250dc01b4061807e029c7e580bf00c2143419389c701ee546c19e85f70426268434686690cce41ac20480751326566c4bf819b28f214ec0a580ea80eb0d7c40b879523ca2fb2030c0bf084606a405f803f1f961a3421180a7286e08b44e380d51326566c202953d00ea01842db40d58d2e186c1af87f110622784a1d89f0817f27d47e5868d042600fc05389a113e2162c96087fb0f9a51444d840a7817e029c4fd40bf814e143caac83570046310419f8b90814f0fd406a80db2b6e029c00683552b69029e05384230a92143c3eb8109017e298a084c5f70211038688f95d722161f5c8a491912425036e06a850f01b6003453780db001a143c05392d10a1a1f5c2a4842301c21bac08480bf154104268b594370c424b1c14f90170bfa4ecc20281430b6e04bc3c940e1855a00fca1b80db223e45ac006955b083a0d6405f8b8b227a336c4a98b16817f50dc05f40dba86e0d548f095b5017e2a8206ac0d506aa3f1cada8a9c81ab0fd406a902f17d90356817911f22d6143c01f8c3717123344589833f0891029e28780a701aa445c61340d5a22e03541aa95b514d503561fa9117001a29aa053c0a7222e55641fa80d5067e04b206ac00d1485029e88b8c7481030da4040403fa22e4b4c06a86df2ab2029c006810f25a2056c01f80db090900feaac83571fc64b443029437007e143c053800d246a08840d4862919c612d481b88310fba2aec13640d5814e50dc1ab955900460cfc03840a7a86e27da02cc05901c226ea02ec0a700ba05e4023405d8232029c009819703320df40a3805d001a154406a405d80462b0c8bb95590f0204240b9805d01a9042632f92450211051e0538013256504660bc80a7008e0c6c0068052814f0d5c009838302ea0a2c09b819b13de0de49758119028e055c4f3833d13f61a6428c806f1f5e14040538993046653b414a89ce828f0a2c4f792eb02ae0b7c0a38519014e01ba0a3d2eb13f50466009838302ea04dc1bc8009093a3b5c7bb8f4d0052046415d9345265e3aaa08cc2f702521562089c27705865052084c42b048103a61a98022814f042465387f281270edc106406982ae0abc03482eb05aa004c1be823b202101a62a28093028201a48814093814e08340ad8093014e069c06dd333040d030618c83170075024e157836725ea1ea402382ff260e19b42f18319007609ec04940a7855e029c7dd82af014e0bac0a582ef0406057a053c145014e057c1578157243e093a053c157243e036a044c145034d016602c89ba804b5564012829f004a0a0c4d08fe3060e27c433f869713ea18342c5881c804b0094302824104861bcc0449332804b3f8c10180c11272009435b95872082029a073c341138d038600d89de81ab09dc0b9899280ff051c03f40c5801a2682057c6352629025626b832b27f501fe00680951b125494057807e812b4cbc1c1800d012a05c2057c383004607f40069197040601d41c1837d22fe004ca9293910f6e410c10c821502e60a12032c06501aa086406280af06fa45dc55e9390815f011c1b280ae818b052403280d50432031419d8365272236240eb804528ca06ec12b40c5856a0adc33a80b700ca03540ab81d680cb03a407380e10432559c1708df90482055c908811309fe031403284eb0376067c6f8897e822703a407380e104325414ab392dd0482534c27d81130a6a0e4c8bf86c324ae1b2473b4113843209046fc82e12ace0312073c0e102261b5412092dd0432039c0d5864e81cf039c08c820d034d046610c956705c2001428941138482081420282192a0a039cab382e10226067ca004113841a144c0d340e981d22aac48f839281ff0464231848481c3086407f866f226e03a41c9896d0cda5414ab38df91bea044c23180e10231044e10c95052ace37e416284fe81ff044c98b80fe822709040de876500cb056c03284fb28c903fe12092dd1bea0864a8280e915560bc41d485b101fe3d3c07d80231c2e05ac74840ff84824b7410c80e915560bc4ab3811301d22aac96e82e10432559ca8280e704820bc46fa83a901fe00340a78ce314c644f45dc9329176246cc56b414f81d22aac12092dd1bea0864a8282f107520b840a78591048a0d14011414f81d22aac12092dd1bea0864a8282f1075216c40118e3302d63ab207fc9a101f6044c0a780ff2789053e1b2804682270d8c08940ff9322264c07f89bd144a46cc50b40ff861226fc4e09445136d03ee50e8a1519c5) (ReplayFast.packedGroup 6 0x13c017401b81f2271c92a89a106360d4c1ae86a1004e006c03a860d206e17ac418882f0fba028c04689ef0a2e1054350816113e2451c29e850128460332046c213038e2afc985808c8147142ca3281310c0e0c6c1a9828d23ba0e4c051891f02f501d607c89c724aa268407189f4803703e44e3925513420d7409e8993051a4e0c6558161003641548be89f300ea27d200dc01f06360d4c28189ef02361ee41c9801b038606740b741618d0227c209ecfdf138d04c618d8353008e1ee41b981bd033607b408640f9804e1cb205fc13d032502e60cd828d08f603e40ff40758d5a0082013c97f2ba20db4ad995d7093a04244f7802719c60f444f2402793ee01d42f5810913de4254aeb867b0d36133c01386e310421f3435d858913e501d6aeb816b06da042484a81732b6657440b083c50c2a27bc28a8193099e1eea01fc5eb007d008603a8021017225fc14f83692b3e09f40e840b9a20e056c0be86a3053e27bc4e3899312fe014c4f685170af620c42fd9089205605cc0dd823d0849008688389c70042264c16f80e313420ca441689fb20b626c2010c0b913da1894acf85ad0b5e16642fd8771051e11640108335103102e605c910713f502e624e910700ea27bc4e38517017204c44168fa90e1e02fc5f6831f0b46264c16f90d923d22682098d045042e26bc4c981d912fd02fe2f789c7253e038c4d040b9a4aa26848dc840326920f5a03ac3db08f627b400f8169053e04941c9833d090e0d6403a9107023605d42f989f10d021ba440d89fb1f324d6c23889e080eb1a243f285a311ea0ffc3678483004101b61b68108804f271c0ac84150cf6039c4d082130eea264c01387c720460a949ba85012ad6421c8134027804e27bc4f081590eea105433d80e713421adc4f682491126453c4f889f3230e189c358915901724c3a013c9c700da056407389a113f603dc01380752a8e0b7c05f406d80da056419e80930a1643e424d90ff212e04c205fc5eb017d056631a801b0d6e19c40ac89fa81cf039c0ba4159abae25fa09ec97f027a03dc0be402781ee26e40ac867b0f9a1e6418385890c1a17ac05f802706b20cf402341598b121fec34940ad815a27da0a7c63509ed02b655180ad029e04dc0ab820515e102b605681f32bae080c0c3818d06da04240ac8ccb06b6081c02e8cbf076e14540d78f6e840f0a0c006835306da0e3a101c0ad001a0a0c1a9836d071e02b40f9806d1996141c00683532bae061402e8cbf040608161a18022840717ac61785150a5a1f4c3e887dd0e1e44ac8bd8c54815b055c056800d06a6008c1a18c3c83fb0dec00441fbac0e2892087c1e9021d07e646e8aa1153e2a64544815f294a2a8a084d11d25d607e49ca819b041a048c0848f4083f3470c08c41f386de45dc00641eb8bd612020f2c34700d1078e029897e83b30a7c1b480b30bfe1664a0a41d78a320ae20dfc09d12fd02060a28162803b007404040ad803a02b2035c01d00d506ee00e826a837300744f341b5803a42320d9c01d0abd06c600e8c58835f00742cd41ad803a30720d5c01d1cdd06a600e8958834b0074b1c41a3803a2aca0d0c01d1939067e00e8a6683270074511418d803a32c20c3c01d18bd05f600e89be82eb00744fc4173803a28620b5c01d13d1058600e8a1e82bf0074552415b803a289a0acc01d1835053e00e8b3c829700746824147803a144a0a1c01d19c9050682d8a52827f00745378a59148e2a9492a8aa681130504044412f86da0dac519412d818a291a08ccaa302322a8400e8aa50bd645ac88f8a9f14b212045194119803a2a9423d8aa3003e4bfc5378a59223e28cc2ca8117868625fa087c04302524cc200ed2d30039042609f818281fb3dc47bb85271de503c6060804681d7141c373401b93ea006c00f40bf8c1a03c431b408f81ca021c336808f262d022e55380bf0115036e1a2897e817f2a8c27280bf0c7e183433d85eb0dbe25fc28380bd0132307454c8a5906c228cc10f8a47068a4bcc28d8467151102fe30684e5154619ec2f5915f0fe20cf405f897f068a291c157872112be2a72045c0bf154619ec2f586e110363e642a983592a5620843e688230fba18340ad81590116036c04c80bd1b66590c0759549043e2a44522955f0ba503ae52b905b1461036e33d85eb0dc2206c7cc82872a55022e551867b0bd61b8440d8f992a56208406d812111b2087c54c87cd0cf61b645238a59030e0a9c04584a91b01036e551867b0bd61b8440d8f9910461f740c880db01d6162416340eb94c2416c51b40db92fe2a8c33d85eb0dc2208c3ee821f1176292c06ac3450692008a05fc63f1545029e4bf834301d1024e04980998132029c02b80be814f14e405340bfa8ca3ebc249958127ce1302053d44f041a4e3c02b90212612087204cc09901fa015c811816d022e124c006811d2826083204cc16d20260832040d12d0179001e97083d50926055400340758b02162c25d8bec8097084ca57403f8bde2832013c5eb004d009616b91990365007600e803f001a009201fc04b014e18fc01f404b807e029c00e8025001a444c1a59041009617645238a59153a24dc95b8a3306b20262025c34b003a50dc0129317001a41040ad85f7053e0c9c27e804b2b0e01fc318404b808e203c02580dd20c6094200ec075231e4784550821306aa)))) (q (q (ReplayFast.packedGroup 6 0x641bb8023005a0dec39284ab000600a47048e490062020c151809b08961c9c39b87410456044473f849d00163c04008914d0842514c1cf87b28023101c030400b83ee179c0408ef88007010c11896470e9a1cf43b0800b1bda0054a4d8da904fe000c008844b008a12740f481d320f2158c1e183e707c638a200ac2f90089002e3a790b30e9a1cf404d800b010636a49228014808b49147064041800a08c4009800f0af200647598dff018e062c3a790b30136020c3928e408053098caa24027803225fa002c01904e60a3414c800f06ee008c1bd8013008200147598edb02520afc0f7802706221e143c3873d0eb606dc0088da8804f55148b98028800b011400780410e4a0a7c146829900320ddc016837b00aa001401340558266008c75a8e4d1e26030cb23874d0ea21e2402a89751e060be4a4d827f0622146c15d81a480ab03948b98104808b01043928019001e0ddc011837b05ce009c75a8e4d23aa3a0a020c28d005a05fc1b9400586ee0012013c00f06ee009c011402980463b6c013c2bf0259001601687b9000900660098377003208349c7809f02a6142cb04401986ee004c033829f005a0ddc1ac80130032009c01480230506010425780d7011e171427f4041a36e4e3ca06810728e205947598eff095204ec55a81a314b617ac96d4029804e46dc00c80e5053e0ddc011802d002643fc876938f020e51c40b2828d1d663bfc254813b156a068c53892611469009e00c8725001e0ddc011802d06f6004c1b4800d03aa05fc1ef802701120a640204027801a0aec0ea829f00264e3ca06802928e2125c0188165012e3acc77a8edf07de043a00cc29f06ee008c1bd8013003243b49c780df004e13f4022800d02fe130490d83b5075a0ba2022c02d2391009e009837b06ee006401190ed271e0d942c388470982041c55193d902ca44ca00cc37706f608c4013938f0031009e04380e502ba163498b4019801a4ad4a78400f86ee008c1bd80131dd2003c1128165281a385a007c37b00263ba40078e1701ae25fc1b2872502fe39647a695651d82030c0c5874d0e7a009c7a3801b2646002c144844b009e011410680190769011614f821d00a9009e061818b0e9a1cf422784ad0512002c991400f92fe0dec0098ee9001e063c3a790b31dd2031c022400f804e0dec0098ee9018e0ddc011816500b20a847a685210a4a149c7a58f49048e086c74895e11d82003c05d405981be14847a685250a4e3d2c7a482472976578421180a0804f0dec0098ee906ee008c0138e1702ca031c02c818b2bc23594ab240599dd2385c06381650e9e42cc022c09b01061c9472c4027853208c406b837706f6011402c8027299a0ba406882ed00c30514024404580260114106405984620dec1b283770046016417682e90351016606b833503a9009e006852106ca009c011802d1342271c027834100a606e2002c95100b206e40098061000a12bc0f380d72b2d0016030895100b206e400981b1000901864a88059037203340af405992a2016401183430e5901664a889c712a213542c78c4100b2140403a828d00c101662f58951187a2f0c34e821300260a0c257828d0472089c03091f11baa465461b4005813e008c6b2948b271e51c417480052436046c05e8343259901360238027072100ce02e804e805310e4898402786ee009c97580a9009a42549ca91c325d607e2013c29f00b200cc0908059017a00cc1c0837700260a0c01380dd0052067c5318a6914b617ac350812a81bb2a3409d852502be106c141833d0d8a18243e440b7833e29a489f8a5a804f3bcc7598ee9004e3bfa02cc033009b0d2409b804e8083058c6ba4033851a03cc2498377002600cc05e80e500823ebc6ba80b71df648441a388b8808300cc00980f301ca124c1bb938f0982560407e80df17fe060c14f820f091e10fc0204033817a03cc11a8033009a051c2118058809b004c11a9309284a01344bf403380660e0400980f3029a000411a837700260d4c1a4829f01ba1e444dd40fd87ee130202cc3810026341c1bb8349051a0d4c06e87911c420284779404d86ee055c019804d00020a7c4dd404d82ae004c6ba80fd09fa0b7c14b804d25960162079c0bd06920d4c1bb8013051a0a6406e821b01f9037616f800d014900ce249838106ee004c24386af039200cc25f86d50d120fec10485b503221bd2032c157009d00ee29c84ef00ca003401d938f033203741a9804681bb00ec0a4837903ba4f8a032c539241d00ee01d85350026066c1c18293271e01940b890ff2a4a03cc87c403b82920374201803b0642100c125411b835e02f203fc31b00fd00d608c811b0a4218d414f8169001207b477e8125006a3d2a08cc09902be04f4551847115122a640b08119154d058633d8423035a547a09ec47b003d01961a4806482630c6c1a38046823f45ac26f41038a42007203cc40b1046206c3d787b50fba3e649f8842f00f2218448c9061210209545998733079103e64bf80e38a0e0d0c08140d185da101c068401d803a25fa01cc20d0132470c8b586ab200246ec82e837906fa25fc08f86d510b249ac01c8a98819b148404c876e81474204416870f0ffa25fa046c00d009d01d66208bc322fa30ea027c01b13d9009e17b8a690a2e296a00dc01b004e27ea00dc175003626c2017c60722ea) (ReplayFast.packedGroup 6 0x31200cc3252b0e00f2007c6af0041002e0af80190bd6002c007810906d6507400f8539033a0de44bf802322d600e41a18aa31872294c2408af0803f00640078093001500761de93c324ca042a00cc035001d002e0af800f0016022c06f400b92fe057c00c800b01aa291a00cc13f12fe03a40af834314dd003e00c941d003a02f40af800f113a25fc2838859003e2a8c3d88821004e447c014909506b216fc5298eeb145500a6551815f0f6220843e6802900c615b2014caa30602162454f402782be1ec44119089283a28fc52080cf14520dac3b39095039652e4525401f82be2274a0e805f012e016402a911f0b020d6434a86e51042206c3e68fd1003e32dc35e8f930a3a0c24524401f82be01c453c91e91471003e05e815f0032030c2f591c3283a00740079001076e2a244bf885901d6008c41183750fba0e2436a401980322a9a00ec01f003a00640138a7d068e01a2013c0a702bd007e8b5801d009241a400f801d283a02f40af86d900962a2488f8057004e17cc8d1840b04d2208c5388aad157228d2013ca89223e0124385835900ae0284004941d004e29c443b8879155a014451a82ad0082020c0e680910b0249aca988e51235e3c94055830b061a0f04862402782be19ec02480a1099e00a45428a2f0732231c5419089007e204c158802680531454267815f0cf6012405080830b0200a47c9806d102a1c4c297818500f5015e061941d02be29e465f8ac11472231c3f18fa9022e2a52025d41d01c1007e00e80490186028405e815f14c2299433d804b00e6296c00f8f931512203402b870f23462952039c01d00b1012e2c08585004e00fc5f6401f82be030c532867b009202841348a5504ba020a00ec01d003e012c03c807300c60372039c04b003a2a8c03c8bfb003e057c05e80a311ae01cc88487b080e750740af8aa310421f34263858915764e0c03940a39546057c55681eb223e28d203cc04b003e507400e8aa3017a057c2f5909506d601e4544897f0a0e1ec44128713045229c452d809d146901e6a9b801e8097007c00e80bd05b65074551815f00f22a2488f80a3009601ca051d41d02be2984025c04b0a02071203cd41d02be2a8c9d38d5100c601cc0f5812e80e7057c2f58a37037e30e200fc15f0116007600c801d09a62a9a00ec019001e2a9a00cca59003202f407c815e8033296400c80bd02be29bc10f81031466416c416870f22f61c8454e401982be291c341801d017a029437288250e2620843bd88230fba028c37b801f24aa490416580190bd644fc05b819100e62a24aa385192b3a516ca44897f10c60fcc2968189026a152a039c15f0bd60644544851900f2295200cc0bd02be00745238683014a1b9440d8f990146006402180d700e606445448519060a1314914407382be291c00f925514b602f40af801d148e007c1548683014a1b9440d8fd11f3220ec2e4832e803f057c5238683003a02f405286e510363e6405185630032036c00f807301ca010c06b8a7903ae2a2420d819100c229c4578861b107503960af85f310461f7489f92c114e2160453a851900f1036e00c815f148e1a0c00e80a50dca206c7cc80a32a8e050457840a582be036c523407382be446c039881b15123e6420d819114e2575441d80610c362bc2051c0e502be291c05e80a3017a1464544851701ca00640af8a4712fe1ff440d8f9920a603bc5388faf017a006428c8a890dee051c3b980a481df057c52380bd12fe1ff440d8f9910421464544869f0a7e1a0c36c82a92a0620140778773146503be05e85191512106c248814709fd039600c815f148e30e492a8a608033057c52380d512fd004600c8010801f18d40074035806a004206fc119002102e605c801081bb18d40fc40218042004206bd2f7002101a6034801081a318d407f40c782260042061d107002102ee31a82c480bf017c008407b80f60042054c20b0021028614f801080ef01dc008409b8c6a169a04bd0170021023e0e78010811b18d473c4089832a0042043c167002102169e68010810756f40084081ab66004203accaf002101b6077801080d71ddc00840618ee2004202cd2c70021015e234801080ab41bc00840498c420042022c61f0021010e2fd8010808317e4008403f8bea004201ec635091900c623a8010805b11bc008402988f20042013c64b002100660f2800c802b015c0d94011802a0044179858f00da2a82008caa102ae2a8400a80bd00220f3c2778cbd19c6163caeb8c931b26076c1b69095009e336c00683991ae2084c1178cd2802b2a840ab8aa100222fc40a180150032574465e8c3b19ce1aa41569579245e094c9c18b168033004404640158022050c042804e80232fc45508157002202640a180bd19ce30ec2c780e300a50046561800f0286469c671905f18761acc7f28b1706b6026405e82111002423c41391a303b65094280890313e9003e8e1836720021aac08f84931ab245ac26487d72a0d0016002839280170d1c9ed81310006247c23e4005808e000e002800304c6080400c802d06f60d64141802706ca0a7414f804f022a00f4024800b038e26ec0dc803f13f61a646ea858101f60f4ca0d400b8006009c002837b06ee00641b2804f022a080414e803d004600b44e381b500d603dc0d5400380820014118829f051a004c00785790402)) (q (ReplayFast.packedGroup 5 0x5e400080a10032000c063807d00ba05b40c280bd075e00040ef81e1005a007465f805100363c5467c814b18962c9c60185f10139002600481550015002601980190002002401587d728ca06640cb808f016a051a004c0190426000400580ed0332065c0e0808f0109001e04386d4800300cc0008013004600040058177011a00240a8800d000e00bc24c827a801354940688013004637d2003c00b000205e40068003833203c2000c00b02ae002c00c80010006060400380d3024601340608465028d001e0019269016602c4014805b017a0004a06808d01364efc01a803d09820074211843904c2101400d8009003e008477f8f951efa3e1c09381f50f45000e0018001005200dc00a940d09fa054400c8587263203d401c8007083219bc25e80ed2bb2118ca07804d004a1ffc00b4003806e05440c180390006009a01bc02300cd00a69c7803f005200dc04f403fa81a000601f802900021c8c277403f9aea02f2000c0bd1aea00a42578001182a4c22014c023005100e60578100806b10fc05d4029806a001418d8028806b002c0bc807f008d009e01180048043145428c8cc2803730ac0d08bdd01c6327a007c00b0042003c01a81570035008601a8030801f009c0058157001600644e38035001e017405080390086008c010917513de04342808041008a012402580f7007e26e2025c039142e1bfc5074049888a051a022c03506b20b4c03580768083124c10980450d6a471408e82b302aa0184841403f938e00e407b867b0a0200d400780190dee430c37f8139088a2fb201cc035006227ea01ac035004f009c0274035806a088c0ad81e3017d00d601a802703c61cb201ac5eb222a507497594f7132600644e383590a02125410882a50662423c41382bd029d007600e810b1da212a47c140338132002c0668064806302040054029801a002a013c1570015008e1a98349003100861a980a90009000e001800a803f03240658e0880070df41ba8003003e0d941b48021063607f401180d908d6090416e809f02b202b2011c1f12bae03042018465028e069a010c3650031007e016803100160d9406080198032002a00dc00f03710066006804f00a60034027801f0066031419e8ac3003600844c995a506d2026400c804c803700844c995a506d2271c00d80b9001e01d44f781b900de072c011882110361dec3bf8f99004e27046d989bc804f1a0c1549579144a1a741848303012a0b22011c00f03721a0c4f7911b00d604e2010c9c7049a0b7c40b908f104e20d4010800f138e093416f8817211e20d40fd952113f5003e007804e804341dc0ad92fb02f9007e011800d01ce) (q (ReplayFast.packedGroup 1 0x1e0338003801600040018019032e247c72180888007000400c805d0076001c0cd8002800f0c6c0034003800200c4004802300ba08fc0bb81970332) (ReplayFast.packedGroup 0 0x780030002004400540038046000c003948b0009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32766 : (runProg 6 (evenMask 217) (s32766,get4 s32766 0) p32766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h64 h77 h78 h86 h91 h96 h104 h106 h109 h111 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s32766 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),(R Z4874 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),(R Z5479 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6781,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z175,(R Z4112 u15 15),Z175,Z175⟩,⟨Z1181,(R Z4993 u15 15),Z1181,Z1181⟩,⟨(R u104 Z2073 104),Z5678,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2951 57),Z7086,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4413,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1364,Z5249,Z1364,Z1364⟩,⟨Z2348,Z5814,Z2348,Z2348⟩,⟨(R Z3235 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z4744 u15 15) u78 78),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u96 Z1643 96),Z5371,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2666,(R (R Z6229 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3577,(R Z7824 u111 111),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),(R Z4900 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5522 u42 42) u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2834 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z254 u22 22),Z4241,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 Z1226 96),(R (R (R Z5017 u15 15) u42 42) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2191,Z5732,Z2191,Z2191⟩,⟨(R u57 Z3011 57),(R (R Z7157 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4564 u42 42) u106 106),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 Z1438 96),Z5281,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2454,Z5859,Z2454,Z2454⟩,⟨Z3357,(R (R Z7604 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4789 u42 42) u78 78) u106 106),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1700 65),Z5398,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2701,Z6362,Z2701,Z2701⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3988 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1123 86),(R Z4938 u15 15),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u104 Z1965 104),(R (R Z5550 u42 42) u106 106),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2891 104),(R (R Z6916 u64 64) u128 128),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u4 Z335 4),Z4294,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,(R Z5048 u15 15),Z1300,Z1300⟩,⟨(R Z2237 u111 111),(R (R Z5759 u42 42) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3087,(R (R Z7247 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4587 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1507,Z5312,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5974,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3425,Z7688,Z3425,Z3425⟩⟩,⟨⟨Z899,(R (R Z4812 u78 78) u91 91),Z899,Z899⟩,⟨Z1771,(R Z5420 u91 91),Z1771,Z1771⟩,⟨(R u53 Z2724 53),Z6534,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4054 u15 15),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1158,(R (R Z4961 u15 15) u91 91),Z1158,Z1158⟩,⟨(R u104 Z2013 104),Z5585,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u57 Z2929 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4354 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1330,(R (R (R Z5212 u42 42) u91 91) u106 106),Z1330,Z1330⟩,⟨Z2273,(R (R Z5782 u42 42) u106 106),Z2273,Z2273⟩,⟨(R Z3179 u64 64),Z7430,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z664,Z4702,Z664,Z664⟩,⟨Z1571,Z5337,Z1571,Z1571⟩,⟨Z2611,Z6122,Z2611,Z2611⟩,⟨Z3498,(R (R Z7762 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4849 u42 42) u78 78) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1815,(R Z5459 u91 91),Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),(R Z4888 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,(R Z5492 u91 91),Z1871,Z1871⟩,⟨Z2806,(R (R Z6792 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z207 65),(R Z4194 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z5002 u15 15) u42 42) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u104 Z2079 104),Z5706,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z2974 121),Z7114,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z493,Z4418,Z493,Z493⟩,⟨Z1398,Z5263,Z1398,Z1398⟩,⟨Z2368,Z5839,Z2368,Z2368⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7521 u64 64) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z773,(R (R Z4748 u15 15) u78 78),Z773,Z773⟩,⟨(R u96 Z1653 96),(R (R Z5376 u42 42) u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2671,Z6306,Z2671,Z2671⟩,⟨Z3583,(R (R Z7832 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1107 86),(R Z4921 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1945 u40 40),(R (R Z5532 u42 42) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2844 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z281,Z4248,Z281,Z281⟩,⟨(R u57 Z1242 57),(R Z5022 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z5741,Z2196,Z2196⟩,⟨(R u57 Z3015 57),(R (R Z7169 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4570 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1469,Z5292,Z1469,Z1469⟩,⟨Z2467,Z5864,Z2467,Z2467⟩,⟨Z3376,(R (R Z7629 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),(R Z4798 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u42 42),Z5403,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2706,Z6422,Z2706,Z2706⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3996 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1127 86),(R Z4943 u15 15),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1975,Z5557,Z1975,Z1975⟩,⟨(R u104 Z2904 104),(R (R Z6945 u64 64) u128 128),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u4 Z346 4),Z4308,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1311,(R Z5055 u15 15),Z1311,Z1311⟩,⟨(R Z2241 u111 111),(R (R Z5770 u42 42) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3094,(R Z7254 u111 111),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z590 68),Z4604,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5318 u91 91),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2560,Z6014,Z2560,Z2560⟩,⟨Z3451,(R (R Z7726 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z914,(R Z4817 u78 78),Z914,Z914⟩,⟨Z1789,(R Z5425 u91 91),Z1789,Z1789⟩,⟨(R u53 Z2729 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4060 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1163,(R (R Z4965 u15 15) u91 91),Z1163,Z1163⟩,⟨(R u104 Z2059 104),(R (R Z5665 u42 42) u106 106),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2934 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4366 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R Z5219 u91 91),Z1336,Z1336⟩,⟨Z2278,(R (R Z5786 u42 42) u106 106),Z2278,Z2278⟩,⟨Z3183,(R (R Z7443 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z668,Z4714,Z668,Z668⟩,⟨(R u96 Z1587 96),(R (R Z5353 u42 42) u106 106),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2635,Z6150,Z2635,Z2635⟩,⟨Z3538,(R (R Z7768 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z978 4),(R Z4857 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R (R (R Z5464 u42 42) u91 91) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),Z6726,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R Z4892 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),(R Z5500 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2810 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4206,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1212 86),(R Z5007 u15 15),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2083,(R (R Z5712 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u121 Z2981 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4480,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1415 u32 32),(R (R Z5270 u42 42) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2388,Z5845,Z2388,Z2388⟩,⟨Z3335,(R (R Z7563 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4770 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5381 u42 42) u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2684,Z6330,Z2684,Z2684⟩,⟨Z3591,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1114 86),(R Z4926 u15 15),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1950 u40 40),Z5540,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2848 117),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z315,Z4258,Z315,Z315⟩,⟨(R u121 Z1270 121),(R Z5026 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z5750,Z2217,Z2217⟩,⟨(R u121 Z3036 121),Z7198,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4578 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1473 u13 13),Z5297,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5868,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3386,(R (R Z7651 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4803 u42 42) u78 78) u91 91) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,Z5408,Z1750,Z1750⟩,⟨Z2713,Z6454,Z2713,Z2713⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4016 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1134,(R Z4951 u15 15),Z1134,Z1134⟩,⟨(R Z1998 u40 40),Z5570,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2917 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4314 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,(R (R Z5198 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2249,(R (R Z5774 u42 42) u106 106),Z2249,Z2249⟩,⟨(R Z3101 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),Z4678,(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨(R u86 Z1535 86),(R Z5326 u91 91),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2598,Z6042,Z2598,Z2598⟩,⟨Z3471,Z7734,Z3471,Z3471⟩⟩,⟨⟨Z940,(R Z4824 u78 78),Z940,Z940⟩,⟨Z1797,(R Z5430 u91 91),Z1797,Z1797⟩,⟨(R u117 Z2737 117),(R Z6642 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4076 u15 15),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1169,(R Z4970 u15 15),Z1169,Z1169⟩,⟨(R u104 Z2064 104),(R (R Z5669 u42 42) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2942 121),Z7042,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4382 u42 42) u106 106),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1340,(R (R Z5225 u42 42) u106 106),Z1340,Z1340⟩,⟨(R Z2290 u106 106),Z5798,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7458 u111 111),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z672,Z4730,Z672,Z672⟩,⟨Z1599,Z5359,Z1599,Z1599⟩,⟨Z2648,Z6174,Z2648,Z2648⟩,⟨Z3545,(R (R Z7790 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4862 u42 42) u78 78) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R (R (R Z5469 u42 42) u91 91) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),Z6733,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4896 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1909 117),(R Z5505 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),Z6844,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z243,Z4220,Z243,Z243⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R (R Z5012 u15 15) u42 42) u106 106),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5716 u42 42) u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3001 57),(R (R Z7136 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4546,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1432 96),(R (R Z5274 u42 42) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2409,Z5852,Z2409,Z2409⟩,⟨Z3351,Z7578,Z3351,Z3351⟩⟩,⟨⟨(R u96 Z792 96),(R Z4782 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u1 Z1668 1),Z5387,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2697,(R (R Z6346 u64 64) u128 128),Z2697,Z2697⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3976 u15 15) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1118 86),(R Z4934 u15 15),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u104 Z1961 104),(R (R Z5546 u42 42) u106 106),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2881 u64 64),Z6899,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z330,(R (R Z4275 u42 42) u106 106),Z330,Z330⟩,⟨(R Z1282 u91 91),(R Z5041 u15 15),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,(R (R Z5755 u42 42) u106 106),Z2225,Z2225⟩,⟨Z3072,(R (R Z7226 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4583 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u77 Z1487 77),Z5308,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u104 Z2498 104),Z5954,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3417,(R (R Z7681 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4808 u78 78) u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1763 u106 106),Z5414,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2717,(R (R Z6490 u64 64) u128 128),Z2717,Z2717⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4038 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,(R (R (R (R Z4956 u15 15) u42 42) u91 91) u106 106),Z1146,Z1146⟩,⟨(R u104 Z2004 104),Z5576,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u57 Z2922 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R (R Z4332 u42 42) u91 91) u106 106),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1326,Z5205,Z1326,Z1326⟩,⟨Z2261,(R (R Z5778 u42 42) u106 106),Z2261,Z2261⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7292 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z4690,(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨Z1553,Z5331,Z1553,Z1553⟩,⟨Z2607,Z6082,Z2607,Z2607⟩,⟨Z3488,Z7749,Z3488,Z3488⟩⟩,⟨⟨(R Z964 u91 91),(R Z4843 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1805,(R Z5452 u91 91),Z1805,Z1805⟩,⟨(R u117 Z2742 117),Z6682,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4087 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R Z4976 u15 15),Z1177,Z1177⟩,⟨(R u104 Z2068 104),Z5674,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2946,Z7072,Z2946,Z2946⟩⟩,⟨⟨Z461,Z4398,Z461,Z461⟩,⟨Z1349,Z5232,Z1349,Z1349⟩,⟨(R Z2294 u106 106),Z5806,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3231,(R (R Z7482 u64 64) u128 128),Z3231,Z3231⟩⟩,⟨⟨(R u77 Z734 77),(R (R (R Z4736 u15 15) u78 78) u91 91),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u96 Z1635 96),Z5364,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2660,Z6206,Z2660,Z2660⟩,⟨Z3550,(R (R Z7796 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4866 u42 42) u78 78) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R Z5474 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2782 117),Z6744,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),(R Z4875 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5480 u91 91),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2787 117),Z6783,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4114 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R Z4996 u15 15),Z1182,Z1182⟩,⟨(R u104 Z2076 104),Z5679,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2953 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4414,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1365,Z5256,Z1365,Z1365⟩,⟨Z2362,Z5815,Z2362,Z2362⟩,⟨Z3237,(R (R Z7500 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4745 u15 15) u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u96 Z1644 96),Z5372,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2667,(R (R Z6230 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3579,(R (R Z7826 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1103 86),(R Z4901 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1924,Z5523,Z1924,Z1924⟩,⟨(R u117 Z2835 117),Z6858,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4242,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 Z1228 96),(R (R (R Z5018 u15 15) u42 42) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2193,Z5734,Z2193,Z2193⟩,⟨(R u57 Z3012 57),(R Z7164 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z546,(R (R Z4566 u42 42) u106 106),Z546,Z546⟩,⟨(R u96 Z1439 96),Z5282,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2455,Z5860,Z2455,Z2455⟩,⟨Z3359,Z7614,Z3359,Z3359⟩⟩,⟨⟨Z811,(R Z4792 u78 78),Z811,Z811⟩,⟨Z1706,Z5399,Z1706,Z1706⟩,⟨Z2703,(R (R Z6398 u64 64) u128 128),Z2703,Z2703⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3990 u78 78) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1124 86),(R Z4940 u15 15),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u104 Z1966 104),Z5552,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2895 104),Z6934,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u4 Z339 4),Z4298,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z5049 u15 15),Z1302,Z1302⟩,⟨(R Z2238 u111 111),(R (R Z5760 u42 42) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3088,Z7248,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4588 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1510,(R Z5313 u91 91),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5978,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,(R (R Z7696 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u86 Z901 86),(R Z4814 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1773,(R (R (R Z5421 u42 42) u91 91) u106 106),Z1773,Z1773⟩,⟨(R u53 Z2725 53),Z6562,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4055 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1160,(R (R Z4962 u15 15) u91 91),Z1160,Z1160⟩,⟨(R Z2029 u111 111),Z5586,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2930 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4358 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R Z5213 u91 91),Z1331,Z1331⟩,⟨Z2274,(R (R Z5783 u42 42) u106 106),Z2274,Z2274⟩,⟨(R Z3180 u64 64),(R (R Z7433 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z665,Z4704,Z665,Z665⟩,⟨(R u96 Z1581 96),Z5338,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2613,Z6126,Z2613,Z2613⟩,⟨Z3501,(R Z7763 u111 111),Z3501,Z3501⟩⟩,⟨⟨Z970,(R Z4852 u78 78),Z970,Z970⟩,⟨Z1816,(R Z5460 u91 91),Z1816,Z1816⟩,⟨(R u117 Z2751 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R Z4889 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),(R Z5493 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2807 53),Z6814,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4196 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5003 u15 15),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u104 Z2080 104),Z5707,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z2976 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4420,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1403,Z5266,Z1403,Z1403⟩,⟨(R u109 Z2376 109),Z5841,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7522,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4749 u15 15) u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5378 u42 42) u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2677,Z6310,Z2677,Z2677⟩,⟨Z3585,(R (R Z7845 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1108 86),(R (R Z4922 u15 15) u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z1946 u40 40),Z5533,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2845 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z291,Z4250,Z291,Z291⟩,⟨(R u57 Z1245 57),(R Z5023 u15 15),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,Z5745,Z2198,Z2198⟩,⟨(R u121 Z3026 121),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4572 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1470 u13 13),Z5293,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5865,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3382,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4799 u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z5404,Z1735,Z1735⟩,⟨Z2707,Z6430,Z2707,Z2707⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4009 u42 42) u78 78) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1128 86),(R Z4947 u15 15),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1977,Z5558,Z1977,Z1977⟩,⟨(R Z2907 u128 128),Z6957,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4309,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1313,(R Z5056 u15 15),Z1313,Z1313⟩,⟨Z2242,(R (R Z5771 u42 42) u106 106),Z2242,Z2242⟩,⟨Z3098,(R (R Z7256 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z592 68),Z4612,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1530 96),(R Z5320 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2576,(R Z6018 u111 111),Z2576,Z2576⟩,⟨Z3455,(R (R Z7729 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z917,(R Z4819 u78 78),Z917,Z917⟩,⟨Z1790,(R Z5427 u91 91),Z1790,Z1790⟩,⟨(R u53 Z2732 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4062 u15 15) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1165,(R Z4967 u15 15),Z1165,Z1165⟩,⟨(R u104 Z2060 104),(R (R Z5666 u42 42) u106 106),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u121 Z2936 121),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4368 u91 91),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1337,(R Z5220 u91 91),Z1337,Z1337⟩,⟨Z2285,(R (R Z5787 u42 42) u106 106),Z2285,Z2285⟩,⟨Z3204,Z7449,Z3204,Z3204⟩⟩,⟨⟨Z669,Z4720,Z669,Z669⟩,⟨(R u96 Z1588 96),Z5354,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2639,Z6154,Z2639,Z2639⟩,⟨Z3539,(R Z7779 u111 111),Z3539,Z3539⟩⟩,⟨⟨(R u4 Z980 4),(R Z4858 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),(R (R (R Z5466 u42 42) u91 91) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),Z6727,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1041 53),(R Z4893 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1903 117),(R Z5501 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),Z6831,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z4210,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u96 Z1213 96),(R Z5009 u15 15),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5713 u42 42) u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2998 u106 106),Z7128,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z523,Z4510,Z523,Z523⟩,⟨(R Z1419 u32 32),(R (R Z5271 u42 42) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5846,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3337,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4774 u42 42) u78 78) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5384,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2689,Z6334,Z2689,Z2689⟩,⟨Z3593,(R (R Z7851 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3885,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1115 86),(R (R (R Z4927 u15 15) u42 42) u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u104 Z1952 104),(R (R Z5542 u42 42) u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2857,(R (R Z6883 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z327,Z4270,Z327,Z327⟩,⟨(R u121 Z1271 121),(R Z5027 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z5751,Z2219,Z2219⟩,⟨(R u121 Z3037 121),(R (R Z7201 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4579 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u77 Z1476 77),Z5302,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u104 Z2491 104),Z5869,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3390,(R (R Z7659 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z859,(R (R Z4804 u78 78) u91 91),Z859,Z859⟩,⟨(R Z1760 u106 106),Z5410,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2714,Z6466,Z2714,Z2714⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4028 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1135,(R (R Z4952 u15 15) u91 91),Z1135,Z1135⟩,⟨(R Z2000 u40 40),Z5571,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z2918 57),Z6980,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4322 u91 91),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1319,Z5199,Z1319,Z1319⟩,⟨Z2250,(R (R Z5775 u42 42) u106 106),Z2250,Z2250⟩,⟨Z3102,(R (R Z7286 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u77 Z639 77),Z4682,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5328,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2600,Z6054,Z2600,Z2600⟩,⟨Z3472,(R Z7738 u111 111),Z3472,Z3472⟩⟩,⟨⟨Z941,(R Z4825 u78 78),Z941,Z941⟩,⟨Z1799,(R (R (R Z5444 u42 42) u91 91) u106 106),Z1799,Z1799⟩,⟨(R u117 Z2738 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4080 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,(R Z4973 u15 15),Z1172,Z1172⟩,⟨(R u104 Z2065 104),(R (R Z5670 u42 42) u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u121 Z2943 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4384 u42 42) u106 106),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1343,Z5226,Z1343,Z1343⟩,⟨(R Z2291 u106 106),Z5800,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7460 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R Z676 u13 13),Z4732,(R Z676 u13 13),(R Z676 u13 13)⟩,⟨(R Z1605 u91 91),Z5360,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2649,Z6186,Z2649,Z2649⟩,⟨Z3546,(R Z7791 u111 111),Z3546,Z3546⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4863 u42 42) u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),(R (R (R Z5470 u42 42) u91 91) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),Z6736,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4897 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5506 u91 91),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2821 53),(R Z6845 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z249 u22 22),Z4230,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u86 Z1221 86),(R (R (R Z5014 u15 15) u42 42) u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5722,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3002 57),(R Z7142 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z541,Z4548,Z541,Z541⟩,⟨(R u96 Z1433 96),(R (R Z5275 u42 42) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2418,Z5855,Z2418,Z2418⟩,⟨Z3352,(R (R Z7587 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u96 Z794 96),(R Z4783 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u65 Z1689 65),Z5388,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2698,Z6350,Z2698,Z2698⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1119 86),(R Z4935 u15 15),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u104 Z1962 104),(R (R Z5547 u42 42) u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z332,(R (R Z4276 u42 42) u106 106),Z332,Z332⟩,⟨Z1288,(R Z5042 u15 15),Z1288,Z1288⟩,⟨Z2230,(R (R Z5756 u42 42) u106 106),Z2230,Z2230⟩,⟨(R Z3073 u64 64),(R (R Z7237 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4584 u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1495 u125 125),Z5309,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5958,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3420,(R (R Z7684 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u86 Z891 86),(R (R Z4809 u78 78) u91 91),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R Z1764 u106 106),Z5415,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2718,Z6494,Z2718,Z2718⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4040 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,(R (R Z4957 u15 15) u91 91),Z1151,Z1151⟩,⟨(R u104 Z2007 104),Z5582,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u57 Z2926 57),Z6999,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4342 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1327,Z5206,Z1327,Z1327⟩,⟨(R Z2264 u42 42),(R (R Z5779 u42 42) u106 106),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7410 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z4692,(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨Z1564,Z5333,Z1564,Z1564⟩,⟨Z2608,(R (R Z6098 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3489,(R Z7751 u111 111),Z3489,Z3489⟩⟩,⟨⟨Z966,(R Z4845 u78 78),Z966,Z966⟩,⟨Z1808,(R (R (R Z5454 u42 42) u91 91) u106 106),Z1808,Z1808⟩,⟨(R u117 Z2744 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4088 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,(R Z4977 u15 15),Z1178,Z1178⟩,⟨(R u104 Z2070 104),Z5675,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2947 57),Z7078,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4402,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1358,Z5233,Z1358,Z1358⟩,⟨(R u109 (R u77 Z2328 77) 109),Z5809,(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨(R Z3232 u64 64),(R Z7483 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z737,(R (R Z4737 u15 15) u78 78),Z737,Z737⟩,⟨(R u96 Z1637 96),Z5368,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2661,Z6214,Z2661,Z2661⟩,⟨Z3566,(R (R Z7802 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4867 u42 42) u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R Z5476 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6745 u111 111),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R Z4883 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5489 u91 91),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6789,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4116 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1192,(R Z4997 u15 15),Z1192,Z1192⟩,⟨(R u104 Z2077 104),Z5695,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u57 Z2955 57),Z7103,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4415,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1367,(R (R Z5258 u42 42) u106 106),Z1367,Z1367⟩,⟨Z2363,Z5816,Z2363,Z2363⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z7511 u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z758,(R (R Z4746 u15 15) u78 78),Z758,Z758⟩,⟨(R u96 Z1646 96),(R (R Z5373 u42 42) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2668,Z6298,Z2668,Z2668⟩,⟨Z3581,(R (R Z7829 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1104 86),(R Z4902 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1929,Z5530,Z1929,Z1929⟩,⟨(R u117 Z2836 117),Z6861,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u86 Z270 86),Z4244,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1235,(R (R (R Z5019 u15 15) u42 42) u106 106),Z1235,Z1235⟩,⟨Z2194,Z5736,Z2194,Z2194⟩,⟨(R u57 Z3013 57),(R (R Z7166 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4567 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1444 u91 91),Z5283,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2458,Z5861,Z2458,Z2458⟩,⟨Z3373,(R (R Z7617 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),(R Z4795 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5401,Z1712,Z1712⟩,⟨Z2704,Z6406,Z2704,Z2704⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3992 u78 78) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1125 86),(R Z4941 u15 15),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1968,Z5555,Z1968,Z1968⟩,⟨(R u104 Z2897 104),Z6941,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u4 Z340 4),Z4302,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,(R Z5052 u15 15),Z1305,Z1305⟩,⟨Z2239,(R (R Z5768 u42 42) u106 106),Z2239,Z2239⟩,⟨Z3092,Z7250,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z587 68),Z4596,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1519,(R Z5315 u91 91),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5990,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,(R (R Z7704 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u86 Z903 86),(R Z4815 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1782,(R Z5422 u91 91),Z1782,Z1782⟩,⟨(R u53 Z2726 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4056 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1161,(R (R Z4963 u15 15) u91 91),Z1161,Z1161⟩,⟨(R u104 Z2057 104),(R (R Z5653 u42 42) u106 106),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2932 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4362 u91 91),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1334,(R Z5215 u91 91),Z1334,Z1334⟩,⟨Z2275,(R (R Z5784 u42 42) u106 106),Z2275,Z2275⟩,⟨(R Z3181 u64 64),Z7439,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z666,Z4706,Z666,Z666⟩,⟨(R u96 Z1582 96),Z5339,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2623,Z6130,Z2623,Z2623⟩,⟨Z3503,(R (R Z7765 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z973 4),(R Z4855 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,(R Z5461 u91 91),Z1817,Z1817⟩,⟨(R (R u117 Z2752 117) u125 125),Z6716,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1018,(R Z4890 u78 78),Z1018,Z1018⟩,⟨(R u53 Z1881 53),(R Z5497 u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2808 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4198,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5005 u15 15),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u104 Z2081 104),(R (R Z5708 u42 42) u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2977 121),Z7119,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4474 u42 42) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1404,Z5267,Z1404,Z1404⟩,⟨(R u109 Z2377 109),Z5842,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7530 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4750 u15 15) u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5379 u42 42) u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2681,Z6314,Z2681,Z2681⟩,⟨Z3586,(R Z7846 u111 111),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1110 86),(R Z4923 u15 15),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z1947 u40 40),Z5535,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2846 117),(R Z6878 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4252,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1248 57),(R Z5024 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z5746,Z2207,Z2207⟩,⟨(R u121 Z3027 121),(R (R Z7172 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4574 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1471 u13 13),Z5294,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R (R Z2478 u40 40) u64 64),Z5866,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3384,(R (R Z7632 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4801 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),Z5406,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2709,(R (R Z6446 u64 64) u128 128),Z2709,Z2709⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4010 u42 42) u78 78) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R Z4949 u15 15),Z1129,Z1129⟩,⟨Z1990,Z5566,Z1990,Z1990⟩,⟨(R u57 Z2914 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4310,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1315,Z5194,Z1315,Z1315⟩,⟨Z2247,(R (R Z5772 u42 42) u106 106),Z2247,Z2247⟩,⟨(R Z3099 u128 128),(R (R Z7264 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z595,Z4616,Z595,Z595⟩,⟨(R u86 Z1531 86),(R Z5323 u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2581,Z6022,Z2581,Z2581⟩,⟨Z3469,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z935,(R Z4822 u78 78),Z935,Z935⟩,⟨Z1792,(R Z5428 u91 91),Z1792,Z1792⟩,⟨(R u53 Z2735 53),Z6634,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3757⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4064 u15 15) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1166,(R Z4968 u15 15),Z1166,Z1166⟩,⟨(R u104 Z2061 104),(R (R Z5667 u42 42) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2937 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4374,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z5221 u91 91),Z1338,Z1338⟩,⟨Z2287,(R (R Z5788 u42 42) u106 106),Z2287,Z2287⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7450 u111 111),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z670,Z4722,Z670,Z670⟩,⟨(R u96 Z1589 96),Z5357,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2645,(R Z6158 u111 111),Z2645,Z2645⟩,⟨Z3540,(R (R Z7781 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4859 u42 42) u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R (R (R Z5467 u42 42) u91 91) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4894 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5502 u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2818 53),Z6834,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4214 u42 42) u106 106),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R u96 Z1216 96),(R Z5010 u15 15),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2123 121),(R (R Z5714 u42 42) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,Z7133,Z2999,Z2999⟩⟩,⟨⟨Z526,(R (R Z4516 u42 42) u106 106),Z526,Z526⟩,⟨(R Z1420 u32 32),(R (R Z5272 u42 42) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2406,Z5848,Z2406,Z2406⟩,⟨Z3339,(R (R Z7566 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R Z784 u32 32),(R Z4777 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1659,Z5385,Z1659,Z1659⟩,⟨Z2693,(R Z6338 u111 111),Z2693,Z2693⟩,⟨Z3594,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3886,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1116 86),(R Z4928 u15 15),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u104 Z1954 104),(R (R Z5544 u42 42) u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2859,Z6896,Z2859,Z2859⟩⟩,⟨⟨Z328,Z4272,Z328,Z328⟩,⟨(R u121 Z1279 121),(R Z5028 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z5752,Z2223,Z2223⟩,⟨(R u121 Z3039 121),(R (R Z7214 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4580 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u77 Z1479 77),Z5305,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2493,Z5871,Z2493,Z2493⟩,⟨Z3413,(R (R Z7666 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z864,(R (R Z4806 u78 78) u91 91),Z864,Z864⟩,⟨Z1761,Z5411,Z1761,Z1761⟩,⟨Z2715,Z6474,Z2715,Z2715⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4032 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1137,(R (R Z4954 u15 15) u91 91),Z1137,Z1137⟩,⟨(R Z2001 u40 40),Z5574,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z2920 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4324 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1322,Z5201,Z1322,Z1322⟩,⟨Z2252,(R (R Z5776 u42 42) u106 106),Z2252,Z2252⟩,⟨(R Z3103 u128 128),(R (R Z7289 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),Z4683,(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨(R u96 Z1539 96),Z5329,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2601,Z6062,Z2601,Z2601⟩,⟨Z3473,(R (R Z7740 u64 64) u128 128),Z3473,Z3473⟩⟩,⟨⟨Z950,(R (R (R Z4839 u42 42) u78 78) u106 106),Z950,Z950⟩,⟨Z1802,(R Z5445 u91 91),Z1802,Z1802⟩,⟨(R u117 Z2740 117),Z6674,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4084 u15 15) u42 42) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1173,(R Z4974 u15 15),Z1173,Z1173⟩,⟨(R u104 Z2066 104),(R (R Z5671 u42 42) u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u121 Z2944 121),Z7070,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z440,Z4394,Z440,Z440⟩,⟨Z1346,Z5228,Z1346,Z1346⟩,⟨(R Z2292 u106 106),Z5801,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3209 u125 125),(R (R Z7467 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4734 u15 15) u78 78),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u96 Z1633 96),Z5362,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2658,Z6190,Z2658,Z2658⟩,⟨Z3547,(R (R Z7793 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4864 u42 42) u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),(R (R (R Z5471 u42 42) u91 91) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2780 117),Z6738,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R Z4898 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),(R Z5507 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z250,Z4234,Z250,Z250⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R (R Z5015 u15 15) u42 42) u106 106),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨(R u57 Z3003 57),(R (R Z7144 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4556 u42 42) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1435,(R (R Z5276 u42 42) u106 106),Z1435,Z1435⟩,⟨(R (R Z2423 u15 15) u45 45),Z5856,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3353,Z7588,Z3353,Z3353⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4784 u78 78) u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1694 65),Z5389,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2699,Z6354,Z2699,Z2699⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3984 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1120 86),(R Z4936 u15 15),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u104 Z1963 104),(R (R Z5548 u42 42) u106 106),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2884 u40 40) u64 64),Z6902,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z333,Z4290,Z333,Z333⟩,⟨Z1294,(R Z5044 u15 15),Z1294,Z1294⟩,⟨Z2235,(R (R Z5757 u42 42) u106 106),Z2235,Z2235⟩,⟨(R Z3074 u64 64),Z7238,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4585 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,Z5310,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5962,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z4810 u78 78) u91 91),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1765,Z5416,Z1765,Z1765⟩,⟨(R u53 Z2721 53),Z6498,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4044 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1155,(R (R Z4959 u15 15) u91 91),Z1155,Z1155⟩,⟨(R u104 Z2009 104),Z5583,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u57 Z2927 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4346 u91 91),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1328,Z5207,Z1328,Z1328⟩,⟨(R Z2266 u42 42),(R (R Z5780 u42 42) u106 106),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7419,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4694,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1566,Z5334,Z1566,Z1566⟩,⟨Z2609,Z6110,Z2609,Z2609⟩,⟨Z3493,(R (R Z7753 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R Z967 u91 91),(R Z4846 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1813,(R Z5455 u91 91),Z1813,Z1813⟩,⟨(R u117 Z2745 117),(R (R Z6698 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4100 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R Z4978 u15 15),Z1179,Z1179⟩,⟨(R u104 Z2071 104),Z5676,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2948 57),(R Z7079 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4406,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1361,Z5234,Z1361,Z1361⟩,⟨(R u109 (R u77 Z2330 77) 109),Z5812,(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨(R Z3233 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4739 u15 15) u78 78),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u96 Z1638 96),Z5369,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2663,Z6218,Z2663,Z2663⟩,⟨Z3574,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4869 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5477 u91 91),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2784 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R Z4887 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),(R Z5490 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6790 u111 111),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4190,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4998 u15 15),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u104 Z2078 104),Z5705,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2973 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4416,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1394,Z5261,Z1394,Z1394⟩,⟨Z2364,Z5838,Z2364,Z2364⟩,⟨(R (R Z3259 u125 125) u128 128),Z7513,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z771,(R (R Z4747 u15 15) u78 78),Z771,Z771⟩,⟨(R u96 Z1649 96),(R (R Z5375 u42 42) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2669,Z6302,Z2669,Z2669⟩,⟨Z3582,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1105 86),(R Z4903 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1942,Z5531,Z1942,Z1942⟩,⟨(R u117 Z2843 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4246,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1239 57),(R (R (R Z5020 u15 15) u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2195,Z5737,Z2195,Z2195⟩,⟨(R u57 Z3014 57),(R Z7167 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4568 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5284,Z1447,Z1447⟩,⟨Z2461,Z5862,Z2461,Z2461⟩,⟨Z3375,(R (R Z7626 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),(R Z4796 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z5402,Z1724,Z1724⟩,⟨Z2705,Z6410,Z2705,Z2705⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3994 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1126 86),(R (R (R Z4942 u15 15) u42 42) u106 106),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1970,Z5556,Z1970,Z1970⟩,⟨(R u104 Z2901 104),Z6942,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u4 Z345 4),Z4306,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1310,(R Z5053 u15 15),Z1310,Z1310⟩,⟨(R Z2240 u111 111),(R (R Z5769 u42 42) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3093,Z7252,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z589 68),Z4600,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1527 96),(R Z5316 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6002,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,(R (R Z7717 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u86 Z908 86),(R (R (R Z4816 u42 42) u78 78) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1787,(R Z5424 u91 91),Z1787,Z1787⟩,⟨(R u53 Z2728 53),Z6594,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4058 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1162,(R (R Z4964 u15 15) u91 91),Z1162,Z1162⟩,⟨(R u104 Z2058 104),(R (R Z5663 u42 42) u106 106),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2933 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4364 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,(R Z5218 u91 91),Z1335,Z1335⟩,⟨Z2276,(R (R Z5785 u42 42) u106 106),Z2276,Z2276⟩,⟨(R Z3182 u64 64),Z7440,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z667,Z4708,Z667,Z667⟩,⟨(R u96 Z1583 96),Z5352,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2634,Z6142,Z2634,Z2634⟩,⟨Z3505,(R (R (R Z7767 u64 64) u111 111) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z976 4),(R Z4856 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R Z5462 u91 91),Z1818,Z1818⟩,⟨Z2753,Z6719,Z2753,Z2753⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z4891 u78 78),Z1023,Z1023⟩,⟨(R u53 Z1887 53),(R Z5498 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2809 53),Z6825,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4200,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1211 86),(R Z5006 u15 15),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u104 Z2082 104),(R (R Z5710 u42 42) u106 106),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u121 Z2979 121),Z7123,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z517,(R (R Z4476 u42 42) u106 106),Z517,Z517⟩,⟨Z1409,(R (R Z5268 u42 42) u106 106),Z1409,Z1409⟩,⟨(R u109 Z2382 109),Z5843,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3331,(R (R Z7538 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4769 u78 78) u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5380 u42 42) u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2683,Z6322,Z2683,Z2683⟩,⟨Z3589,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1113 86),(R Z4925 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z1948 u40 40),Z5539,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2847 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4254 u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1268 121),(R Z5025 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z5748,Z2210,Z2210⟩,⟨(R u121 Z3028 121),Z7191,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4576 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1472 u13 13),Z5296,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5867,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3385,(R (R Z7642 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4802 u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z5407,Z1744,Z1744⟩,⟨Z2710,Z6450,Z2710,Z2710⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4011 u42 42) u78 78) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,(R Z4950 u15 15),Z1132,Z1132⟩,⟨Z1995,Z5568,Z1995,Z1995⟩,⟨(R u57 Z2916 57),Z6969,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4312,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,Z5196,Z1316,Z1316⟩,⟨Z2248,(R (R Z5773 u42 42) u106 106),Z2248,Z2248⟩,⟨(R Z3100 u128 128),(R (R Z7271 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u77 Z637 77),Z4674,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1533,(R Z5325 u91 91),Z1533,Z1533⟩,⟨Z2582,(R (R Z6026 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3470,(R (R Z7732 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z938,(R Z4823 u78 78),Z938,Z938⟩,⟨Z1796,(R Z5429 u91 91),Z1796,Z1796⟩,⟨(R u53 Z2736 53),Z6638,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4068 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1167,(R (R (R Z4969 u15 15) u42 42) u106 106),Z1167,Z1167⟩,⟨(R u104 Z2062 104),(R (R Z5668 u42 42) u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u121 Z2938 121),Z7038,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4378,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,Z5224,Z1339,Z1339⟩,⟨(R Z2289 u106 106),Z5797,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7452 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z671,Z4724,Z671,Z671⟩,⟨Z1595,Z5358,Z1595,Z1595⟩,⟨Z2646,(R (R Z6166 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3543,(R Z7788 u111 111),Z3543,Z3543⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4861 u42 42) u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),(R (R (R Z5468 u42 42) u91 91) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),Z6731,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4895 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1907 117),(R Z5504 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z228,(R (R Z4216 u42 42) u106 106),Z228,Z228⟩,⟨(R u96 Z1217 96),(R Z5011 u15 15),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2125 121),(R (R Z5715 u42 42) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3000 57),(R Z7134 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z532,Z4520,Z532,Z532⟩,⟨(R u96 Z1431 96),(R (R Z5273 u42 42) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2407,Z5849,Z2407,Z2407⟩,⟨Z3341,(R (R Z7577 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u96 Z790 96),(R Z4781 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u1 Z1663 1),Z5386,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,Z6342,Z2694,Z2694⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3935 u42 42) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1117 86),(R Z4932 u15 15),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1959,(R (R Z5545 u42 42) u106 106),Z1959,Z1959⟩,⟨(R (R Z2880 u40 40) u64 64),Z6897,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z329,(R (R Z4274 u42 42) u106 106),Z329,Z329⟩,⟨(R u121 Z1280 121),(R Z5038 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R (R Z5754 u42 42) u106 106),Z2224,Z2224⟩,⟨Z3052,Z7217,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4582 u42 42) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u77 Z1481 77),Z5306,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u104 Z2495 104),Z5872,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3415,(R (R Z7672 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4807 u78 78) u91 91),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1762 u106 106),Z5413,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2716,Z6478,Z2716,Z2716⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4036 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1143,(R (R Z4955 u15 15) u91 91),Z1143,Z1143⟩,⟨(R Z2002 u40 40),Z5575,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u57 Z2921 57),Z6990,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4330 u42 42) u91 91) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1325,Z5204,Z1325,Z1325⟩,⟨Z2259,(R (R Z5777 u42 42) u106 106),Z2259,Z2259⟩,⟨(R Z3104 u128 128),(R (R (R Z7291 u64 64) u111 111) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),Z4686,(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z5330 u42 42) u106 106),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2602,Z6074,Z2602,Z2602⟩,⟨Z3475,(R (R Z7747 u64 64) u128 128),Z3475,Z3475⟩⟩,⟨⟨Z956,(R Z4840 u78 78),Z956,Z956⟩,⟨Z1803,(R Z5449 u91 91),Z1803,Z1803⟩,⟨(R u117 Z2741 117),(R Z6678 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4085 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,(R Z4975 u15 15),Z1176,Z1176⟩,⟨(R u104 Z2067 104),Z5673,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7071,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z446,Z4396,Z446,Z446⟩,⟨Z1347,Z5231,Z1347,Z1347⟩,⟨Z2293,Z5805,Z2293,Z2293⟩,⟨Z3211,(R (R Z7473 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z4735 u15 15) u78 78),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u96 Z1634 96),(R (R Z5363 u42 42) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2659,Z6194,Z2659,Z2659⟩,⟨Z3548,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4865 u42 42) u78 78) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R (R Z5472 u42 42) u91 91) u106 106),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2781 117),Z6740,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R Z4899 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5508 u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2833 117),(R Z6853 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z251 u22 22),Z4238,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R (R Z5016 u15 15) u42 42) u106 106),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2190,Z5724,Z2190,Z2190⟩,⟨(R u57 Z3010 57),(R (R Z7151 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4562 u42 42) u106 106),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1436,Z5278,Z1436,Z1436⟩,⟨(R (R Z2424 u15 15) u45 45),Z5858,(R (R Z2424 u15 15) u45 45),(R (R Z2424 u15 15) u45 45)⟩,⟨Z3355,(R (R Z7596 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u96 Z804 96),(R Z4785 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1698 65),Z5397,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2700,Z6358,Z2700,Z2700⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1122 86),(R (R Z4937 u15 15) u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u104 Z1964 104),(R (R Z5549 u42 42) u106 106),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R Z2885 u40 40) u64 64),Z6904,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z334,Z4291,Z334,Z334⟩,⟨Z1299,(R Z5045 u15 15),Z1299,Z1299⟩,⟨(R Z2236 u111 111),(R (R Z5758 u42 42) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3075 u64 64),Z7239,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4586 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1506,Z5311,Z1506,Z1506⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5970,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,(R (R Z7687 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u86 Z897 86),(R (R Z4811 u78 78) u91 91),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1770,Z5417,Z1770,Z1770⟩,⟨(R u53 Z2722 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4048 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1156,(R (R Z4960 u15 15) u91 91),Z1156,Z1156⟩,⟨(R u104 Z2010 104),Z5584,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u57 Z2928 57),Z7007,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4350 u91 91),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1329,(R Z5211 u91 91),Z1329,Z1329⟩,⟨Z2267,(R (R Z5781 u42 42) u106 106),Z2267,Z2267⟩,⟨Z3158,(R (R Z7422 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z663,Z4698,Z663,Z663⟩,⟨Z1568,Z5336,Z1568,Z1568⟩,⟨Z2610,Z6114,Z2610,Z2610⟩,⟨Z3495,(R Z7760 u111 111),Z3495,Z3495⟩⟩,⟨⟨(R Z968 u91 91),(R Z4848 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1814,(R Z5457 u91 91),Z1814,Z1814⟩,⟨(R u117 Z2747 117),(R Z6702 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4104 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,(R (R (R Z4992 u15 15) u42 42) u106 106),Z1180,Z1180⟩,⟨(R u104 Z2072 104),Z5677,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2950 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4410,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1363,(R (R Z5248 u42 42) u106 106),Z1363,Z1363⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5813,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3234 u64 64),(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u77 Z743 77),(R (R (R (R Z4741 u15 15) u42 42) u78 78) u106 106),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u96 Z1640 96),Z5370,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2665,(R Z6222 u111 111),Z2665,Z2665⟩,⟨Z3575,(R (R Z7817 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4873 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R Z5478 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2785 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32766 ok32766)
